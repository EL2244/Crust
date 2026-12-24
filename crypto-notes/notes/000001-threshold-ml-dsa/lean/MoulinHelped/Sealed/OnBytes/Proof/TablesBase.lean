import MoulinHelped.Sealed.OnBytes.Proof.Plan
import MoulinHelped.Sealed.Proof.Inner.Bound
/-! # The service as a few plain calls, and the hosts that hide keys level by level -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {V α β : Type}

/-- Calls of H by the adversary and by others, calls of the oracle, values under the key of an honest pair, nonces and seeds. -/
inductive Prim (G : Setup)
  | ora (z : Ora) | side (z : Ora) | ask (x : Point G) | eval (u : Keyed G) | nonce (i : Party G) (s : Source) | seeds (i : Party G) (s : Source) (th : Dig)
abbrev Prim.Ans : Prim G → Type | ora z => z.Ans | side z => z.Ans | ask x => x.Ans | eval u => u.Ans | nonce .. => Dig | seeds .. => Fin 64 → Dig
def Prim.marked : Prim G → Bool | ora _ | ask _ => true | _ => false
def Prim.draws : Prim G → Bool | nonce .. | seeds .. => true | _ => false
abbrev Prims (G : Setup) := Prog (Prim G) Prim.Ans
def Keyed.pair : Keyed G → Party G × Party G | .run _ p | .pad _ p => p | .echo a b .. | .mark _ a b _ => pairOf a b
def asking (x : Point G) : Prims G x.Ans := .ask (.ask x) .ret
def using' (K : Keys G) (u : Keyed G) : Prims G u.Ans := if Shut u.pair then .ask (.eval u) .ret else asking (.keyed (K.1 u.pair) u)
def Want.prim (i : Party G) (K : Keys G) : (x : Want G) → Prims G x.Ans
  | .ora z => .ask (.side z) .ret
  | .hash x => asking (.hash x.raw)
  | .pub x => asking x
  | .nonce s => .ask (.nonce i s) .ret
  | .seeds s th => .ask (.seeds i s th) .ret
  | .runKey j rid => using' K (.run rid (pairOf i j))
  | .tag j th e => using' K (.echo i j th e)
  | .check j th e y => (fun v => decide (y = v)) <$> using' K (.echo j i th e)
  | .close l v s last m => do
    let give ← (others s i).mapM fun j => using' K (.mark l i j v)
    let due ← (others s i).mapM fun j => using' K (.mark l j i v)
    let hashes ← if last then ((others s i).zip due).mapM fun x => asking (.markHash v x.1 i x.2) else pure []
    pure (give, hashes, under (← asking (.cover l (total due) v i)) (List.replicate 48 0 ++ m))
  | .due v s sum => (fun l => decide (sum = total l)) <$> (others s i).mapM fun j => using' K (.mark .view j i v)
  | .expects v j y => (fun w => decide (y = w)) <$> using' K (.mark .view j i v)
  | .deposit _ v s => padOf i s fun j => using' K (.pad v (pairOf i j))
  | .padded v s n own m => (fun y => leaves s n own i (m + y)) <$> padOf i s fun j => using' K (.pad v (pairOf i j))
  | .verdict v s n m y => (fun w => decide (∀ k, Owns s n i k → (y k).2 + ((m + w) k).2 = 0)) <$> padOf i s fun j => using' K (.pad v (pairOf i j))
def thinning : (x : Svc G) → Keys G → Prims G (x.Ans × Keys G)
  | .ora z, K => .ask (.ora z) fun y => .ret (y, K)
  | .side z, K => .ask (.side z) fun y => .ret (y, K)
  | .ask x, K => .ask (.ask x) fun y => .ret (y, K)
  | .key p, K => pure (if Shut p then 0 else K.1 p, K)
  | .hedge i, K => pure (if i ∈ G.corrupt then K.2 i else 0, K)
  | .want i x, K => (·, K) <$> x.prim i K
/-- The keys of corrupt parties are drawn here. -/
def thin (G : Setup) : Common.Layer Unit (Svc.Ans (G := G)) Bool Unit (Prim.Ans (G := G)) Bool where
  σ := Keys G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := .draw (unif (Keys G)) fun K => .ret ((), K)
  host x s := alone (thinning x s)
  last b _ := pure b

/-- The cells of the later games, with draws (false) and secrets (true). -/
abbrev Wide (G : Setup) : (Cell G ⊕ Ora) ⊕ Bool × Party G × Source → Type := Two (Below G) fun _ => Dig
def wideLaw (G : Setup) : (z : (Cell G ⊕ Ora) ⊕ Bool × Party G × Source) → PMF (Wide G z) := laws (belowLaw G) fun _ => unif Dig
def cellOf : (u : Keyed G) → Cell G | .run rid p => .key rid p | .echo a b v e => .echo a b v e | .mark l a b v => .mark l a b v | .pad v p => .pad v p
def cellAs : (u : Keyed G) → (cellOf u).Ans → u.Ans | .run .., y => y | .echo .., y => y | .mark .., y => y | .pad .., y => y
/-- At level 1 pair keys and hedges are hidden, at level 2 draws too, and at level 3 secrets too. -/
def priming (k : ℕ) : (x : Prim G) → Unit → Prog _ (Wide G) (x.Ans × Unit)
  | .ora z, s | .side z, s => .ask (.inl (.inr z)) fun y => .ret (y, s)
  | .ask x, s => .ask (.inl (.inl (.base x))) fun y => .ret (y, s)
  | .eval u, s => .ask (.inl (.inl (cellOf u))) fun y => .ret (cellAs u y, s)
  | .nonce i u, s => if k = 1 then .ask (.inr (false, i, u)) fun dr => .ask (.inl (.inl (.base (.nonce dr i (u.1 % 2 ^ 64))))) fun y => .ret (y, s)
      else .ask (.inl (.inl (.nonce i u))) fun y => .ret (y, s)
  | .seeds i u th, s => if k = 1 then .ask (.inr (false, i, u)) fun dr => .ask (.inl (.inl (.base (.secret dr i (u.1 % 2 ^ 64))))) fun sv =>
        .ask (.inl (.inl (.base (.seeds sv th i)))) fun y => .ret (y, s)
      else if k = 2 then .ask (.inr (true, i, u)) fun sv => .ask (.inl (.inl (.base (.seeds sv th i)))) fun y => .ret (y, s)
      else .ask (.inl (.inl (.seeds i u th))) fun y => .ret (y, s)
def primed (G : Setup) (k : ℕ) : Game Unit (Prim.Ans (G := G)) Bool := .on (wideLaw G) (pure ((), ())) (priming k) fun b _ => pure b
/-- Draws and secrets are hidden, for a caller with at most m calls for nonces and seeds. -/
def DrawsHidden : Prop := ∀ (G : Setup) (B : Caller (Prim.Ans (G := G))) (v : Gains) (m : ℕ), v.Bounds Prim.marked B → Law.Calls Prim.draws (B ()) m →
  ∀ k, k = 1 ∨ k = 2 → Near ((primed G k).chance B) ((primed G (k + 1)).chance B) (v.hideX 1 0 (m / 2 ^ 512)) (v.hideE 1 0 (m / 2 ^ 512) + m ^ 2 / 2 ^ 513)

/-! ## Counts -/
section
variable {I Q I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type}
/-- On each path the calls cost at most n in all. -/
def Weighs (cost : Q → ℕ) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw p k, n => ∀ b ∈ p.support, Weighs cost (k b) n
  | .ask x k, n => cost x ≤ n ∧ ∀ r, Weighs cost (k r) (n - cost x)
theorem Weighs.mono {cost : Q → ℕ} {p : Prog Q R α} {n m} (h : Weighs cost p n) (l : n ≤ m) : Weighs cost p m := by
  induction p generalizing n m with
  | ret a => trivial
  | draw q k ih => exact fun b u => ih b (h b u) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem weighs_zero (p : Prog Q R α) : Weighs (fun _ => 0) p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem weighs_of {cost : Q → ℕ} {c₁ c₂ c₃ bad : Q → Bool} {w₂ w₃ : ℕ}
    (h : ∀ x, ¬ bad x → cost x ≤ (c₁ x).toNat + w₂ * (c₂ x).toNat + w₃ * (c₃ x).toNat) (p : Prog Q R α) :
    ∀ a b c, Law.Calls c₁ p a → Law.Calls c₂ p b → Law.Calls c₃ p c → Law.Calls bad p 0 → Weighs cost p (a + w₂ * b + w₃ * c) := by
  induction p with
  | ret a => intros; trivial
  | draw q k ih => exact fun a b c u₁ u₂ u₃ u y m => ih y a b c (u₁ y m) (u₂ y m) (u₃ y m) (u y m)
  | ask x k ih =>
    intro a b c u₁ u₂ u₃ u
    have nb : ¬ bad x := by simpa using u.1
    have := h x nb
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le u₁.1
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le u₂.1
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le u₃.1
    refine ⟨by rw [mul_add, mul_add]; omega, fun r => (ih r a b c (by simpa using u₁.2 r) (by simpa using u₂.2 r) (by simpa using u₃.2 r)
      (by simpa using u.2 r)).mono (by rw [mul_add, mul_add]; omega)⟩
/-- A layer whose answer to a message makes at most its cost in calls. -/
theorem own_of_cost (L : Common.Layer I R α I' R' α') (o : Q → Bool) (c : Q' ⊕ L.Z → Bool) (cost : Q → ℕ) (bad : Q → Bool)
    (first : ∀ i, Upto c (L.first i) 0) (host : ∀ x s, ¬ o x → ¬ bad x → Upto c (L.host x s) (cost x)) (last : ∀ a s, Upto c (L.last a s) 0)
    (A : I → Prog Q R α) (n : ℕ) (h : ∀ i, Weighs cost (A i) n) (hb : ∀ i, Law.Calls bad (A i) 0) : L.Own o c A n := fun i => by
  refine (first i).spends (Nat.zero_le _) fun y m l => ?_
  have : ∀ (p : Prog Q R α) s m, Weighs cost p m → Law.Calls bad p 0 → L.Mine o c p s m := by
    intro p
    induction p with
    | ret a => exact fun s m _ _ => ((last a s).mono (Nat.zero_le _)).1
    | draw q k ih => exact fun s m u u' b hb => ih b s m (u b hb) (u' b hb)
    | ask x k ih =>
      intro s m u u'
      have nb : ¬ bad x := by simpa using u'.1
      rw [Common.Layer.Mine]
      split_ifs with e
      · exact fun r => ih r s m ((u.2 r).mono (Nat.sub_le ..)) (by simpa using u'.2 r)
      · exact (host x s e nb).spends u.1 fun y k' l => ih y.1 y.2 k' ((u.2 y.1).mono l) (by simpa using u'.2 y.1)
  exact this _ _ _ ((h y.1).mono (by simpa using l)) (hb y.1)
end
end MoulinHelped.Sealed.OnBytes
