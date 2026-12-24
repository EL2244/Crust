import LowerBounds.Generic.Outside.Proof.Tools
/-! # The replies under fixed records -/
noncomputable section
namespace LowerBounds.Generic.Outside.Form
open Classical Finset Function Common LowerBounds.Exact
open Graupel (Party Key)
open Graupel.Outside (Vouchers Member member G)
open scoped ENNReal
variable {S : Signer} {K : Type} {ρ : Params S K} {E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m} (Λ : Form ρ E) (A : Λ.Forger)
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

theorem passes_via (box : (c : Λ.Check) → Prog Q R c.Ans) (g : (x : Q) → Prog Q' R' (R x)) (i s words) :
    (Λ.passes box i s words).via g = Λ.passes (fun c => (box c).via g) i s words := by
  simp only [passes, via_bind, via_each, via_pure]
  congr 2
  funext e
  split
  · cases words e <;> rfl
  · rfl
theorem replies_via (box : (c : Λ.Check) → Prog Q R c.Ans) (part) (g : (x : Q) → Prog Q' R' (R x)) (d x n) :
    (Λ.replies A box part d x n).via g = Λ.replies A (fun c => (box c).via g) (fun i m v => (part i m v).via g) d x n := by
  cases x with
  | sign i msg v words =>
    simp only [replies]
    split
    · rfl
    split
    · rw [via_bind, passes_via]
      congr 1; funext ok
      split
      · exact via_map _ _ _
      · rfl
    · exact via_map _ _ _
  | evaluate e d' mu =>
    simp only [replies]
    split
    · exact via_map _ _ _
    · rfl
  | accuse j e mu h w =>
    simp only [replies]
    split
    · rw [via_bind]; rfl
    · rfl

/-- The voucher of `e` in the list passes. -/
def okAt (k : Λ.W.Dealt) (i : Party) (s : Vouched) (words : Member → Option Λ.W.Word) (e : Member) : Prop :=
  if e ∈ Λ.members then (words e).elim False fun w => Λ.W.test k.1 (k.2.2 i) e i s w else False
def Ok (k : Λ.W.Dealt) (i : Party) (s : Vouched) (words : Member → Option Λ.W.Word) : Prop :=
  Λ.n₁ ≤ #{e ∈ Λ.outside | Λ.okAt k i s words e} ∧ Λ.n₂ ≤ #{e ∈ Λ.inside | Λ.okAt k i s words e}
theorem passes_plain (k : Λ.W.Dealt) (i s words) :
    Λ.passes (Q := Q) (R := R) (fun c => pure (Λ.plain k c)) i s words = pure (Λ.Ok k i s words) := by
  have : (fun e => if e ∈ Λ.members then (words e).elim (pure False) fun w => (pure (Λ.plain k (.test e i s w)) : Prog Q R Prop)
      else pure False) = fun e => pure (Λ.okAt k i s words e) := by
    funext e
    unfold okAt
    split
    · cases words e <;> rfl
    · rfl
  simp only [passes]
  rw [this, each_pure]; rfl

variable [Fintype K] [Nonempty K]
/-- The run after all draws of the set-up. -/
def after (box : (c : Λ.Check) → Prog Q R c.Ans) (seen : Λ.W.Shown) (k : S.Γ.PK × S.Γ.SK) (pub : E.Pub) (ct : E.Ct)
    (sh : Fin ρ.N → Fin E.n → ZMod E.P) : Prog Q R Λ.Outcome :=
  (A.run ((k.1, pub, ct, fun j => if j ∈ A.corrupt then some (sh j) else none), seen)).serve
    (Λ.replies A box (fun i _ v => (partialOn ρ E v (sh i)).via (·.elim)) ⟨k.1, pub, ct, seen.1, Λ.rest⟩) ⟨[], [], [], []⟩ >>= fun r =>
  (S.Γ.verify k.1 r.1.1 r.1.2).via (·.elim) >>= fun ok => pure ⟨ok ∧ r.1.1 ∉ r.2.signed, ⟨k.1, pub, ct, seen.1, Λ.rest⟩, r.2⟩
/-- The draws of the set-up. -/
def setUp (ρ : Params S K) (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m) :
    Game ((S.Γ.PK × S.Γ.SK) × E.Pub × E.Ct × (Fin ρ.N → Fin E.n → ZMod E.P)) := do
  let k ← S.Γ.keygen
  let key ← sample (unif K)
  let pd ← sample E.keygen
  let ct ← sample (E.enc pd.1 (k.2, key))
  let sh ← sample (deal ρ E.n E.P pd.2)
  pure (k, pd.1, ct, sh)
theorem played_eq (seen : Λ.W.Shown) : Λ.played A seen =
    (setUp ρ E).via (·.elim) >>= fun u => Λ.after A call seen u.1 u.2.1 u.2.2.1 u.2.2.2 := by
  simp only [played, setUp, after, via_bind, via_sample, via_pure, prog_bind_assoc, prog_pure_bind]
omit [Fintype K] [Nonempty K] in
theorem after_via (box : (c : Λ.Check) → Prog Q R c.Ans) (g : (x : Q) → Prog Q' R' (R x)) (seen k pub ct sh) :
    (Λ.after A box seen k pub ct sh).via g = Λ.after A (fun c => (box c).via g) seen k pub ct sh := by
  simp only [after, via_bind, via_serve, via_pure, replies_via, via_closed _ _ g (·.elim)]
theorem game_eq (B : Generic.Forger ρ E) : game ρ E B = setUp ρ E >>= fun u =>
    (B.run (u.1.1, u.2.1, u.2.2.1, fun j => if j ∈ B.corrupt then some (u.2.2.2 j) else none)).serve
      (answer ρ E B.corrupt u.1.1 u.2.1 u.2.2.1 u.2.2.2) [] >>= fun r =>
    S.Γ.verify u.1.1 r.1.1 r.1.2 >>= fun ok => pure (ok ∧ r.1.1 ∉ r.2) := by
  simp only [game, setUp, prog_bind_assoc, prog_pure_bind]
theorem run_eq : Λ.run A = sample Λ.dealt >>= fun k => setUp ρ E >>= fun u =>
    Λ.after A (fun c => pure (Λ.plain k c)) (Λ.shown A k) u.1 u.2.1 u.2.2.1 u.2.2.2 := by
  simp only [run, played_eq, via_bind, after_via, via_call, via_closed _ _ _ (·.elim), via_same]

end LowerBounds.Generic.Outside.Form
