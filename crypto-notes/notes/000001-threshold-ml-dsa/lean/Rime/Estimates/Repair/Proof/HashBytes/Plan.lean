import Rime.Estimates.Proof.HashBytes.Plan
import Rime.Estimates.Repair.Proof.HashBytes.Base
import Rime.Estimates.Repair.Proof.HashBytes.Game
import Rime.Estimates.Repair.Proof.Recorded.Spec
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Whole
open Rime.Estimates.Whole
variable [M : Caps]
open Classical Finset Function Shared.Games Common Rime.Estimates.Repair.Encoding
variable {G : Setting} {T : Signer G} (C : Coding T)
structure Coding.Sound : Prop where
  one : Set.InjOn C.code {z | C.Own z}
  head : ∀ z, C.Own z → Headed (C.code z)
  fill : ∀ (z : Ora T) a r, (∀ rho, z ≠ .a rho) → C.reading (stream (C.fill z a r)) z = a
  rest : ∀ (z : Ora T) a, (∀ rho, z ≠ .a rho) → (C.packing z a).length ≤ C.L
  law : ∀ z : Ora T, (∀ rho, z ≠ .a rho) → (z.law.bind fun a => (unif (B C.L)).map (C.fill z a)) = unif (B C.L)
  count : ∀ x, Countable (T.A x)
def typed (l : Last T) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) := { Repair.game T .weak with last := l }
abbrev Both (C : Coding T) : Bytes ⊕ Ora T → Type := Two (fun _ => B C.L) Ora.Ans
def joined : (z : Hash) → Prog (Bytes ⊕ Ora T) (Both C) (z.Ans C.L)
  | .o y => .ask (.inr (C.sort y)) fun a => .ask (.inl y) fun r => .ret (C.fill _ a r)
  | .a rho => .ask (.inr (.a rho)) .ret
def mid (whole : Bool) (l : Last T) : Game (Party G → Option G.W.identity.VK) (Ask.Reply (C := C)) (Forgery G) :=
  .on (laws (fun _ => unif _) Ora.law) (((raise ((Repair.game T .weak).first ())).via C.text).via (joined C))
    (fun x s => (answer C whole x s).via (joined C)) fun f s => ((raise (l f s)).via C.text).via (joined C)

def Good (z : Ora T) : Prop := (∃ rho, z = .a rho) ∨ C.sort (C.code z) = z
def Rare : (z : Ora T) → z.Ans → Prop | .f _, o => Headed (B.bytes o) | _, _ => False
def fips : Ora T → Bool | .f _ => true | _ => false
export Rime.Estimates.Whole (Proper)
def Marked (s : State T) : Prop := ∃ a ∈ s.signers, Half a.1.rho
def found (f : Forgery G) (s : State T) : X T (Option (Group G)) := s.description.elim (pure none) fun p => (check p f.recoveryData).run
def halved (T : Signer G) := typed (T := T) fun f s =>
  lower ((fun g => decide (Marked s ∨ g.isSome ∧ Half f.recoveryData.publicValues.rho)) <$> found f s)
def rarely (l : Last T) := (typed l).logged Call.isOra fips fun _ _ log => ∃ a ∈ log, Rare a.1 a.2
structure Orderly (l : Last T) (Inv : State T → Prop) : Prop where
  first : Proper (Good C) Rare (raise ((Repair.game T .weak).first ())) fun r => Inv r.2
  host : ∀ x s, C.Fair x → Inv s → Proper (Good C) Rare (Repair.answer x s) fun r => Inv r.2 ∨ Marked r.2
  found : ∀ f s, Inv s → Proper (Good C) Rare (found f s) fun _ => True
  last : ∀ f s, Inv s → ¬ Half f.recoveryData.publicValues.rho → Proper (Good C) Rare (raise (l f s)) fun _ => True
  shape : ∀ f s, ∃ k, raise (l f s) = Whole.found f s >>= k ∧ k none = pure false
def GoodAsk : Rime.Ask G T.P → Prop | .h x => C.Own (.s x) | .f y => ¬ Headed y | _ => True
def RareAsk : (x : Rime.Ask G T.P) → x.Reply T.A → Prop | .f _, o => Headed (B.bytes o) | _, _ => False
def Plainly (l : List (Note G)) : Prop := ∀ ct pts, .answer ct pts ∈ l → ∀ x ∈ pts, ¬ Headed x.2
def Clean : Prop := (∀ sid, C.Own (.s (T.tag sid))) ∧ ∃ ok : T.Link → Prop, ok T.empty ∧ ∀ g a room x s, ¬ Half g.rho → ok s →
  Proper (GoodAsk C) RareAsk (T.step g a room x s) fun r => ok r.2.1 ∧ Plainly r.2.2
export Rime.Estimates.Whole (Sizes)
def Ending (l : Last T) : Prop := (∃ c, l = (Repair.game T c).last) ∨ ∃ E, l = (Recorded.game T E).last

def Sounds : Prop :=
  ∀ ρ ∈ rows, ∀ W (w : Wire (Masked.setting ρ W)), w.Fits → w.pre = "rime/flags-65/" → (codeFlags w).Sound
def Tabled : Prop := ∀ G (T : Signer G) (C : Coding T) whole l A, C.Sound → (game C whole l).chance A = (mid C whole l).chance A
def Strays : Prop := ∀ G (T : Signer G) (C : Coding T) whole l Inv A, C.Sound → Orderly C l Inv →
  let B := (toTyped C whole).run A
  (mid C whole l).chance A ≤ (typed l).chance B + (rarely l).chance B + (halved T).chance B
def Orders : Prop := ∀ G (T : Signer G) (C : Coding T) l, C.Sound → Sizes C.w → Clean C → Ending l → ∃ Inv, Orderly C l Inv
def Cleans : Prop := ∀ ρ ∈ rows, ∀ W (w : Wire (Masked.setting ρ W)), Clean (codeFlags w)
def Few (T : Signer G) (w : ℕ) : Prop := ∀ g a room x s, Leaves (fun r => (Recorded.points (r.2.2.map (a.i, ·))).length ≤ w) (T.step g a room x s)
def Rares : Prop := (∀ ρ W, Few (Masked.signer ρ W) ρ.K) ∧
  ∀ G (T : Signer G) C' ld w (l : Last T) (B : Repair.Attacker T) (v : Gains) N, Keygen.Fit T C' ld w → Few T w → Ending l → v.Bounds Call.isOra B →
    Sends Call.isOra B N → (rarely l).chance B ≤ max 0 (v.search 1 (2 * Keygen.calls G w N) (36 / 2 ^ 512))
def Halves : Prop := ∀ G (T : Signer G) C' ld w (B : Repair.Attacker T) (v : Gains) N, Keygen.Fit T C' ld w → Keygen.Pos v → v.Bounds Call.isOra B →
  Sends Call.isOra B N → let n := 2 * Keygen.calls G w N; let μ : ℝ := (G.n + M.devices) / 2 ^ 256
  (halved T).chance B ≤ (√(v.collide 1 n (1 / 2 ^ 512) + max 0 (v.search 1 n (36 / 2 ^ 256))
    + ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((toEufOpen T).run ((Moves.moves 0 T).run ((toRec T).run B))))
    + v.hideE 1 n μ + (G.n + M.devices) ^ 2 / (2 * 2 ^ 256)) + v.hideX 1 n μ) ^ 2
end Rime.Estimates.Repair.Whole
