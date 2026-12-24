import Common.Standard.Transform
import Rime.Model.HashBytes
import Rime.Proof.KeyGeneration.EndSpec
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
/-! # Rime: SHAKE128 under ExpandA

A random function from (ρ, row, column) to 8 blocks of 168 bytes stands for SHAKE128 at the 34-byte inputs that
ExpandA reads. Honest code and the final check compute A by RejNTTPoly and the inverse NTT, as FIPS 204 does. A stream
that holds fewer than 256 values under q gives zeros in their place, where FIPS 204 reads on; this happens with
probability under 2^-1400 for one stream. The adversary calls the function and does not get A by one call. -/
open Common.Hop
noncomputable section
namespace Rime.Wide
open Classical Finset Function Shared.Games Common Rime.Keygen
variable {I Q α Z : Type} {R : Q → Type} {V : Z → Type} {G : Setting} {T : Signer G}

abbrev Stream := B 1344
abbrev Poly := Fin 256 → Fq
abbrev Spot := Key × Fin 6 × Fin 5
def byte (x : Stream) (j : Fin 448) (e : Fin 3) : ℕ := (x ⟨3 * j + e, by omega⟩).val
def triple (x : Stream) (j : Fin 448) : ℕ := byte x j 0 + 2 ^ 8 * byte x j 1 + 2 ^ 16 * (byte x j 2 % 128)
def taken (x : Stream) : List (Fin 448) := (List.finRange 448).filter (triple x · < q)
def rej (x : Stream) : Poly := fun k => (Standard.accepted x)[k.val]?.getD 0
def brv (i : ℕ) : ℕ := Standards.Fips204.BitRev8 (.ofNat 256 i)
def zeta (i : Fin 256) : Fq := 1753 ^ (2 * brv i + 1)
def ntt (w : Poly) : Poly := Standard.ntt w
def intt (a : Poly) : Poly := Standard.intt a

/-! The same functions in closed form. Proofs unfold the names to these. -/
theorem rej_form (x : Stream) (k) : rej x k = (((taken x)[k.val]?.map (triple x)).getD 0 : ℕ) :=
  Standard.Transform.accepted_eq x (triple x) (fun _ => rfl) k
theorem brv_form (i : ℕ) : brv i = ∑ b ∈ range 8, if i.testBit b then 2 ^ (7 - b) else 0 :=
  (Standard.Transform.bitRev8_eq i).trans (Standard.Transform.brv_eq i)
theorem zeta_root (i : Fin 256) : zeta i = Standard.Transform.root i := by
  rw [zeta, brv, Standard.Transform.bitRev8_eq]; rfl
theorem ntt_form (w : Poly) (i) : ntt w i = ∑ j, w j * zeta i ^ j.val := by
  rw [ntt, Standard.Transform.ntt_eq, zeta_root]; rfl
theorem intt_form (a : Poly) (j) : intt a j = 8347681 * ∑ i, a i * zeta i ^ (512 - j.val) := by
  simp only [intt, Standard.Transform.intt_eq, zeta_root]
theorem rej_fun : rej = fun x k => ((((taken x)[k.val]?.map (triple x)).getD 0 : ℕ) : Fq) := funext₂ rej_form
theorem brv_fun : brv = fun i => ∑ b ∈ range 8, if i.testBit b then 2 ^ (7 - b) else 0 := funext brv_form
theorem ntt_fun : ntt = fun w i => ∑ j, w j * zeta i ^ j.val := funext₂ ntt_form
theorem intt_fun : intt = fun a j => 8347681 * ∑ i, a i * zeta i ^ (512 - j.val) := funext₂ intt_form
def expandA (read : Spot → Prog Z V Stream) (rho : Key) : Prog Z V Mat :=
  each 6 fun r => each 5 fun s => (fun x => intt (rej x)) <$> read (rho, r, s)
abbrev Full := {x : Stream // 256 ≤ (taken x).length}
instance : Nonempty Full := ⟨⟨0, by decide +kernel⟩⟩
def fill (a : Poly) (u : Stream) : Stream := fun i =>
  let j : Fin 448 := ⟨i / 3, by omega⟩; let k := (taken u).idxOf j
  if h : k < 256 ∧ triple u j < q then
    .ofNat 256 ((a ⟨k, h.1⟩).val / 256 ^ (i.val % 3) % 256 + if i.val % 3 = 2 then 128 * ((u i).val / 128) else 0)
  else u i

inductive Ask (ok : Q → Prop) | x (p : Spot) | send (c : Q) (h : ok c)
abbrev Ask.Reply (R : Q → Type) {ok : Q → Prop} : Ask ok → Type | x _ => Stream | send c _ => R c
def Ask.isOra (o : Q → Bool) {ok : Q → Prop} : Ask ok → Bool | x _ => true | send c _ => o c
abbrev With (V : Z → Type) : Spot ⊕ Z → Type := Two (fun _ => Stream) V
def shake (p : Spot) : Prog (Spot ⊕ Z) (With V) Stream := call (Sum.inl p)
def widen (Γ : Game I R α) (ok : Q → Prop) (τ : (z : Γ.Z) → Prog (Spot ⊕ Γ.Z) (With Γ.V) (Γ.V z)) :
    Game I (Ask.Reply R (ok := ok)) α :=
  .on (laws (fun _ => unif Stream) Γ.ν) ((raise (Γ.first ())).via τ)
    (fun | .x p, s => (·, s) <$> shake p | .send c _, s => (raise (Γ.host c s)).via τ) fun a s => (raise (Γ.last a s)).via τ
def Plain : Call T → Prop := fun c => ∀ rho, c ≠ .ora (.a rho)
def typed : (z : Ora T) → Prog (Spot ⊕ Ora T) (With Ora.Ans) z.Ans | .a rho => expandA shake rho | z => call (Sum.inr z)
abbrev Attacker (T : Signer G) := (Party G → Option G.W.identity.VK) → Prog (Ask (Plain (T := T))) (Ask.Reply Call.Reply) (Forgery G)
def game (l : Whole.Last T) := widen { Rime.game T .weak with last := l } Plain typed
def narrow (I : Type) (R : Q → Type) (α : Type) (ok : Q → Prop) (ask : Key → Q) (read : (rho : Key) → R (ask rho) → Mat) :
    Layer I (Ask.Reply R (ok := ok)) α I R α where
  σ := Unit
  Z := Spot
  V _ := Full
  ν _ := unif _
  first i := pure (i, ())
  host
    | .x p, s => .ask (.inl (ask p.1)) fun A => .ask (.inr p) fun u => .ret (fill (ntt (read p.1 A p.2.1 p.2.2)) u.1, s)
    | .send c _, s => .ask (.inl c) fun r => .ret (r, s)
  last a _ := pure a
abbrev toMat (T : Signer G) := narrow (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) Plain (.ora <| .a ·) fun _ A => A

abbrev Side (T : Signer G) : Spot ⊕ Empty ⊕ Ora T ⊕ Cell G → Type := Two (fun _ => Full) (Two Nothing (Below T))
def streamed (rho₀ : Key) : (z : Dealt.Call T ⊕ Empty ⊕ Ora T ⊕ Cell G) → Prog (Dealt.Call T ⊕ Spot ⊕ Empty ⊕ Ora T ⊕ Cell G)
    (Two Dealt.Call.Reply (Side T)) (Two Dealt.Call.Reply (Two Nothing (Below T)) z)
  | .inl y => .ask (.inl y) .ret
  | .inr (.inr (.inl (.a rho))) => if rho = rho₀ then .ask (.inr (.inr (.inr (.inl (.a rho))))) .ret
      else expandA (fun p => .ask (.inr (.inl p)) fun u => .ret u.1) rho
  | .inr z => .ask (.inr (.inr z)) .ret
abbrev Patch := Fin 6 → Fin 5 → Stream
def patch (rho : Key) (A : Mat) : Prog (Spot ⊕ Empty ⊕ Ora T ⊕ Cell G) (Side T) Patch :=
  each 6 fun r => each 5 fun s => .ask (.inl (rho, r, s)) fun u => .ret (fill (ntt (A r s)) u.1)
def planted (T : Signer G) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Layer (Party G → Option G.W.identity.VK)
    (Ask.Reply (Call.Reply (T := T)) (ok := Plain)) (Forgery G) (Dealt.Input G) (Dealt.Call.Reply (T := T)) Dealt.Output where
  σ := (toDealt T C' ld r).σ × Patch
  Z := Spot ⊕ Empty ⊕ Ora T ⊕ Cell G
  V := Side T
  ν := laws (fun _ => unif Full) (toDealt T C' ld r).ν
  first i := ((patch i.1 i.2.1).via fun z => .ask (.inr z) .ret) >>= fun P =>
    (fun y => (y.1, y.2, P)) <$> ((toDealt T C' ld r).first i).via (streamed i.1)
  host
    | .x p, s => if p.1 = s.1.2.1.rho₀ then .ret (s.2 p.2.1 p.2.2, s) else .ask (.inr (.inl p)) fun u => .ret (u.1, s)
    | .send c _, s => (fun y => (y.1, y.2, s.2)) <$> ((toDealt T C' ld r).host c s.1).via (streamed s.1.2.1.rho₀)
  last a s := ((toDealt T C' ld r).last a s.1).via (streamed s.1.2.1.rho₀)
def stored {C' : PieceSet G} {ld : Party G} {r : ℕ} (s : (planted T C' ld r).σ) : Data G × Patch := (s.1.2.1.data, s.2)

section
variable (C : Whole.Coding T)
def Bare : Whole.Ask C → Prop := fun c => ∀ rho, c ≠ .hash (.a rho)
def bytes : (z : Whole.Hash) → Prog (Spot ⊕ Whole.Hash) (With (Whole.Hash.Ans C.L)) (z.Ans C.L)
  | .a rho => expandA shake rho | .o y => .ask (.inr (.o y)) .ret
abbrev Both := (Party G → Option G.W.identity.VK) → Prog (Ask (Bare C)) (Ask.Reply Whole.Ask.Reply) (Forgery G)
def both (l : Whole.Last T) := widen (Whole.game C false l) (Bare C) (bytes C)
def toWide : Layer (Party G → Option G.W.identity.VK) (Ask.Reply Whole.Ask.Reply (ok := Bare C)) (Forgery G) (Party G → Option G.W.identity.VK)
    (Ask.Reply (Call.Reply (T := T)) (ok := Plain)) (Forgery G) where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first vk := pure (vk, ())
  host
    | .x p, s => .ask (.inl (.x p)) fun a => .ret (a, s)
    | .send (.hash (.o y)) _, s => .ask (.inl (.send (.ora (C.sort y)) fun _ e => by
        unfold Whole.Coding.sort at e; split_ifs at e with h _
        · have := h.choose_spec.1; injection e with e; rw [e] at this; exact this
        all_goals cases e)) fun a => .ret (C.fill _ a 0, s)
    | .send (.hash (.a rho)) h, _ => (h rho rfl).elim
    | .send (.send x h) _, s => .ask (.inl (.send x fun _ e => by subst e; exact h)) fun a => .ret (a, s)
  last f _ := pure f
end
end Rime.Wide
