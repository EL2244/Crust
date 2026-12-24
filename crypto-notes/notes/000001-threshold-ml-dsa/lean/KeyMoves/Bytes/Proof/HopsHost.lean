import KeyMoves.Bytes.Statement.Claim
import Common.Tools.OracleTable

/-! # The answers to honest code as one host, and runs that go alike until one side has lost or the other has won -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open scoped ENNReal
open GyreHelped.Links (eachOf Nil)
open GyreHelped.Links.Kem (Ask)

section Until
variable {Q α β σ τ : Type} {R : Q → Type}
theorem coupled_left {Rel : α → β → Prop} {p : PMF α} (p' : PMF β) (h : ∀ a ∈ p.support, ∀ b, Rel a b) : Coupled Rel 1 0 p p' := fun F F' _ hF => by
  rw [one_mul, add_zero]
  exact mean_le p fun a ha => le_mean p' fun b _ => hF a b (h a ha b)
theorem coupled_maps {Rel : α → β → Prop} {γ : Type} (l : PMF γ) {f : γ → α} {g : γ → β} (h : ∀ c ∈ l.support, Rel (f c) (g c)) :
    Coupled Rel 1 0 (l.map f) (l.map g) := fun F F' _ hF => by
  rw [one_mul, add_zero, mean_map, mean_map]; exact mean_mono l fun c hc => hF _ _ (h c hc)
/-- Equal answers on related states, unless the left side has lost or the right side has won. -/
def Until (Rel : σ → τ → Prop) (Lost : σ → Prop) (Won : τ → Prop) (r : α × σ) (r' : α × τ) : Prop := (r.1 = r'.1 ∧ Rel r.2 r'.2) ∨ Lost r.2 ∨ Won r'.2
theorem until_run {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Rel : σ → τ → Prop} {Lost : σ → Prop} {Won : τ → Prop}
    (lost : ∀ x s, Lost s → ∀ r ∈ (h x s).support, Lost r.2) (won : ∀ x t, Won t → ∀ r ∈ (h' x t).support, Won r.2)
    (step : ∀ x s t, Rel s t → Coupled (Until Rel Lost Won) 1 0 (h x s) (h' x t)) (p : Prog Q R α) {s t} (hs : Rel s t) :
    Coupled (Until Rel Lost Won) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact .pure (.inl ⟨rfl, hs⟩)
  | draw l k ih =>
    simpa [lawWith] using (Coupled.refl l).bind (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t) fun b _ e => e ▸ ih b hs
  | ask x k ih =>
    simpa [lawWith] using (step x s t hs).bind (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
      rcases e with ⟨e, i⟩ | l | w
      · exact e ▸ ih r.1 i
      · exact coupled_left _ fun a ha _ => .inr (.inl (lawWith_inv lost _ l a ha))
      · exact .of_forall _ fun b hb _ => .inr (.inr (lawWith_inv won _ w b hb))
end Until

variable {T : Sorts} {F : Frame T} {Q τ α : Type} {R : Q → Type}
abbrev Sigs := List (Place × ℕ) × List (Place × ℕ × ℕ)
abbrev Tbl (F : Frame T) := Common.Tab (Table.Val F)
/-- The places under whose keys this signature is valid on a digest that they did not sign. -/
def forged (F : Frame T) (P : Public) (s : Sigs) (vk d σ : ℕ) : List (Place × ℕ × ℕ) :=
  ((List.range F.n).filter fun p => F.suite.verify vk (F.suite.message d) σ ∧ P.vk p = vk ∧ (p, d) ∉ s.1).map (·, d, σ)
variable (P : Public) (strict : Bool) (opens : F.Slot → Option F.suite.Coins)
/-- The answers, over signatures, the table and a state of what lies below. -/
def answers (kem : (a : Ask F.suite.capsule (Fin F.n) F.Slot) → τ → PMF (a.Reply × τ)) (sign : List (Place × ℕ × ℕ) → Place → ℕ → τ → PMF (ℕ × τ)) :
    (c : Call F) → Sigs × Tbl F × τ → PMF (c.Ans × Sigs × Tbl F × τ)
  | .val z, u => (ro (Table.law F) (.inl z) u.2.1).map fun r => (r.1, u.1, r.2, u.2.2)
  | .str o, u => (ro (Table.law F) (.inr (.inl o)) u.2.1).map fun r => (r.1, u.1, r.2, u.2.2)
  | .coins p K j n, u => (ro (Table.law F) (.inr (.inr (p, K, j, n))) u.2.1).map fun r => (r.1, u.1, r.2, u.2.2)
  | .kem a, u => (kem a u.2.2).map fun r => (r.1, u.1, u.2.1, r.2)
  | .opens x, u => .pure (opens x, u)
  | .sign p d, u => (sign u.1.2 p d u.2.2).map fun r => (r.1, ((p, d) :: u.1.1, u.1.2), u.2.1, r.2)
  | .check vk d σ, u => .pure (F.suite.verify vk (F.suite.message d) σ && (!strict || (forged F P u.1 vk d σ).isEmpty),
      (u.1.1, u.1.2 ++ forged F P u.1 vk d σ), u.2)

variable (g : (y : Q) → τ → PMF (R y × τ))
theorem keeps_table (z : @Table T) (u : Tbl F × τ) :
    under g (keeps (Table.law F)) (.inr z) u = (ro (Table.law F) z u.1).map fun r => (r.1, r.2, u.2) := by
  rcases h : u.1 z with _ | v
  · simp only [under, keeps, h, ro_none _ h, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · simp only [under, keeps, h, ro_some _ h, lawWith_pure, PMF.pure_map]
theorem keeps_out (x : Prog Q R α) (u : Tbl F × τ) :
    lawWith (under g (keeps (Table.law F))) (x.via fun z => call (R := Two R (Table.Val F)) (.inl z)) u = (lawWith g x u.2).map fun r => (r.1, u.1, r.2) := by
  induction x generalizing u with
  | ret a => simp only [Prog.via, lawWith, PMF.pure_map]
  | draw l k ih => simp only [Prog.via, lawWith, ih, PMF.map_bind]
  | ask y k ih =>
    show (under g (keeps (Table.law F)) (.inl y) u).bind _ = _
    simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp, PMF.bind_map, lawWith, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 (u.1, r.2))
theorem under_serve (kem sign) : under (under g (keeps (Table.law F))) (serve P strict opens kem sign) =
    answers P strict opens (fun a => lawWith g (kem a)) fun f p d => lawWith g (sign f p d) := by
  funext c u
  cases c <;> simp only [under.eq_1 (under g _), serve, answers, lawWith_map, lawWith_call, keeps_table, keeps_out, PMF.map_comp, lawWith_pure, PMF.pure_map] <;> rfl
theorem mean_aside (kem sign) (code : Prog (Call F) Call.Ans α) (t : τ) (φ : (α × Sigs) × τ → ℝ≥0∞) :
    mean (lawWith g (aside (Table.law F) (code.serve (serve P strict opens kem sign) ([], []))) t) φ =
      mean (lawWith (answers P strict opens (fun a => lawWith g (kem a)) fun f p d => lawWith g (sign f p d)) code (([], []), fun _ => none, t))
        fun r => φ ((r.1, r.2.1), r.2.2.2) := by
  rw [aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, under_serve]

end KeyMoves.Bytes
