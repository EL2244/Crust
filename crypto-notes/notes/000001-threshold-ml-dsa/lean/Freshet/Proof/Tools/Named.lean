import Freshet.Statement.Opened
import Common.Tools.Calls
/-! # Counting the values that calls name

Rules for `NamesAtMost` under binds and hosts. A host whose calls name only values over the value that the served call names, at most `k` over each,
multiplies the count by `k`. -/
noncomputable section
namespace Freshet
open Common Classical Finset Function

variable {Q Q' ι ι' α β σ : Type} {R : Q → Type} {R' : Q' → Type} [DecidableEq ι] [DecidableEq ι'] {name : Q → Option ι}
  {name' : Q' → Option ι'} {m : ℕ}
/-- The call names a value outside `B`. -/
def stray (name : Q → Option ι) (B : Finset ι) (x : Q) : Bool := decide (¬ (name x).toFinset ⊆ B)
theorem stray_none {B : Finset ι} {x : Q} (h : name x = none) : stray name B x = false := by simp [stray, h]
theorem stray_mem {B : Finset ι} {x : Q} {i : ι} (h : name x = some i) (hi : i ∈ B) : stray name B x = false := by simp [stray, h, hi]
theorem stray_mono {B B' : Finset ι} (h : B ⊆ B') (x : Q) : stray name B' x → stray name B x := by
  simp only [stray, decide_eq_true_eq]; exact fun c d => c (d.trans h)

namespace NamesAtMost
/-- A first part that stays inside `B`, and a rest that keeps the count from each part of `B`. -/
theorem inside {B : Finset ι} (hB : #B ≤ m) {p : Prog Q R α} {f : α → Prog Q R β} (hp : p.Calls (stray name B) 0)
    (hf : ∀ a, ∀ S ⊆ B, NamesAtMost name m (f a) S) : ∀ S ⊆ B, NamesAtMost name m (p >>= f) S := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun S hS b => ih b (hp b) S hS
  | ask x k ih =>
    intro S hS
    have sub : S ∪ (name x).toFinset ⊆ B := union_subset hS (by simpa [stray] using hp.1)
    exact ⟨(card_le_card sub).trans hB, fun r => ih r (by simpa using hp.2 r) _ sub⟩
/-- A rest that names nothing. -/
theorem andThen {p : Prog Q R α} {f : α → Prog Q R β} (hf : ∀ a, (f a).Calls (stray name ∅) 0) :
    ∀ S, #S ≤ m → NamesAtMost name m p S → NamesAtMost name m (p >>= f) S := by
  induction p with
  | ret a =>
    intro S hS _
    have := inside (name := name) (f := fun b => pure b) hS ((hf a).of_le (stray_mono (empty_subset S))) (fun _ _ _ => trivial) S Subset.rfl
    rwa [bind_pure] at this
  | draw l k ih => exact fun S hS h b => ih b S hS (h b)
  | ask x k ih => exact fun S _ h => ⟨h.1, fun r => ih r _ h.1 (h.2 r)⟩
theorem map {p : Prog Q R α} (f : α → β) (h : NamesAtMost name m p ∅) : NamesAtMost name m (f <$> p) ∅ := by
  rw [← bind_pure_comp]; exact andThen (fun _ => Prog.Calls.pure _ _) _ (Nat.zero_le _) h
/-- A first part that names nothing. -/
theorem after {p : Prog Q R α} {f : α → Prog Q R β} (hp : p.Calls (stray name ∅) 0) (hf : ∀ a, NamesAtMost name m (f a) ∅) :
    NamesAtMost name m (p >>= f) ∅ :=
  inside (B := ∅) (Nat.zero_le _) hp (fun a S hS => by rw [subset_empty.1 hS]; exact hf a) _ Subset.rfl
theorem serve_from (fib : ι → Finset ι') {k : ℕ} (hk : ∀ i, #(fib i) ≤ k) {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, (h x s).Calls (stray name' ((name x).toFinset.biUnion fib)) 0) {p : Prog Q R α} :
    ∀ S s, NamesAtMost name m p S → ∀ S' ⊆ S.biUnion fib, NamesAtMost name' (k * m) (p.serve h s) S' := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => trivial
  | draw l f ih => exact fun S s hp S' hS b => ih b S s (hp b) S' hS
  | ask x f ih =>
    intro S s hp S' hS
    refine inside (B := (S ∪ (name x).toFinset).biUnion fib) ?_ ((hh x s).of_le (stray_mono ?_))
      (fun r S'' h'' => ih r.1 _ r.2 (hp.2 r.1) S'' h'') S' (hS.trans ?_)
    · exact (card_biUnion_le_card_mul _ _ _ fun i _ => hk i).trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hp.1)
    · exact biUnion_subset_biUnion_of_subset_left _ subset_union_right
    · exact biUnion_subset_biUnion_of_subset_left _ subset_union_left
theorem serve (fib : ι → Finset ι') {k : ℕ} (hk : ∀ i, #(fib i) ≤ k) {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, (h x s).Calls (stray name' ((name x).toFinset.biUnion fib)) 0) {p : Prog Q R α} (hp : NamesAtMost name m p ∅) (s : σ) :
    NamesAtMost name' (k * m) (p.serve h s) ∅ := serve_from fib hk hh _ s hp _ (empty_subset _)
/-- A host whose calls name at most the value that the served call names. -/
theorem serve_same {name' : Q' → Option ι} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, (h x s).Calls (stray name' (name x).toFinset) 0) {p : Prog Q R α} (hp : NamesAtMost name m p ∅) (s : σ) :
    NamesAtMost name' m (p.serve h s) ∅ := by
  simpa using serve (fun i => {i}) (k := 1) (fun _ => by simp) (fun x s => by simpa using hh x s) hp s
theorem of_map {p : Prog Q R α} {f : α → β} : ∀ S, NamesAtMost name m (f <$> p) S → NamesAtMost name m p S := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw l k ih => exact fun S h b => ih b S (h b)
  | ask x k ih => exact fun S h => ⟨h.1, fun r => ih r _ (h.2 r)⟩
theorem via_same {name' : Q' → Option ι} {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, (g x).Calls (stray name' (name x).toFinset) 0)
    {p : Prog Q R α} (hp : NamesAtMost name m p ∅) : NamesAtMost name' m (p.via g) ∅ := by
  have := serve_same (h := fun x (s : Unit) => (·, s) <$> g x) (fun x _ => (hg x).map) hp ()
  rw [serve_still] at this
  exact of_map _ this
theorem all [Fintype ι] (p : Prog Q R α) : ∀ S, NamesAtMost name (Fintype.card ι) p S := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw l k ih => exact fun S b => ih b S
  | ask x k ih => exact fun S => ⟨card_le_univ _, fun r => ih r _⟩
theorem of_calls {o : Q → Bool} (ho : ∀ x, o x = false → name x = none) {p : Prog Q R α} :
    ∀ S n, p.Calls o n → #S + n ≤ m → NamesAtMost name m p S := by
  induction p with
  | ret a => exact fun _ _ _ _ => trivial
  | draw l k ih => exact fun S n h l b => ih b S n (h b) l
  | ask x k ih =>
    intro S n h l
    have c : #(S ∪ (name x).toFinset) ≤ #S + (o x).toNat := by
      cases e : o x
      · simp [ho x e]
      · refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
        cases name x <;> simp
    have := h.1
    exact ⟨by omega, fun r => ih r _ _ (h.2 r) (by omega)⟩
end NamesAtMost
end Freshet
