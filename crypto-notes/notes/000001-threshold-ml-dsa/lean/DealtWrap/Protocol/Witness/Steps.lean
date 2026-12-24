import DealtWrap.Protocol.Witness.Statement
import DealtWrap.Protocol.Proof.Keys
import Common.Tools.Law
import Common.Hops.Proof.LawVal
/-! # The parties' steps under a fixed function -/
noncomputable section
namespace DealtWrap.Protocol.Witness
open Common Finset Classical Function
open Common.Hop (fixed_bind fixed_map fixed_pure)
open scoped ENNReal
set_option synthInstance.maxSize 4096
attribute [local irreducible] lock check Test
variable (W : World) (ch : Change)

abbrev World.A := W.a₀.2
abbrev World.t := image W.a₀.2 W.s
def serve (x : Call five) (σ : State five) : PMF (x.Reply × State five) := fixed W.G (changed ch W.H W.a₀ W.s W.points x σ)
theorem fixed_serve {α : Type} (p : Caller α) (σ) :
    fixed W.G (p.serve (changed ch W.H W.a₀ W.s W.points) σ) = lawWith (serve W ch) p σ := by
  induction p generalizing σ with
  | ret a => rfl
  | draw q f ih => exact congrArg q.bind (funext fun b => ih b σ)
  | ask x f ih => exact (fixed_bind W.G _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem honest_eq : honest members = {2, 3} := by decide
theorem sum_honest {V : Type} [AddCommMonoid V] (f : Party five → V) : ∑ i ∈ honest members, f i = f 2 + f 3 := by
  rw [honest_eq, sum_pair (by decide)]
/-- A state with the one set. -/
abbrev St (g : Signers five) (E : Slot five → Option (Entry five)) (l : Log five) : State five := ⟨fun _ => some g, E, l⟩
variable {W ch} {g : Signers five} {E : Slot five → Option (Entry five)} {l : Log five} {e : Entry five} {i : Party five}

theorem on_ask (z : Oracle five) (σ) : serve W ch (.oracle z) σ = .pure (W.G z, σ) := rfl
theorem on_point (hi : i ∈ honest g.members) (hb : g.holds = false) : serve W ch (.point i 0) (St g E l) =
    .pure (some (weight g.members i • W.points i + (g.share i).1.2.2.1), St g E l) := by
  simp only [serve, changed, answer, fixed_pure, Option.filter, hi, hb, Bool.false_eq_true, not_false_eq_true, and_self, decide_true,
    if_true, Option.map_some]
theorem on_check (hi : i ∈ honest g.members) (hb : g.holds = false) {D} (h : l.Takes 0 i D) : serve W ch (.check i 0 D) (St g E l) =
    .pure (some (check W.A W.t D (g.share i)), St g E (l.hold 0 i D)) := by
  simp only [serve, changed, answer, fixed_pure, hi, hb, h, Bool.false_eq_true, not_false_eq_true, and_self, if_true]
theorem no_check {D} (h : ¬ ∀ j, 8 ≤ (D j).val) : serve W ch (.check i 0 D) (St g E l) = .pure (none, St g E l) := by
  simp only [serve, changed, answer, fixed_pure, if_neg fun c : _ ∧ _ ∧ l.Takes 0 i D => h c.2.2.1]
theorem on_ready {κ} (hv : l.vector 0 i ≠ none) (h : ch = .check ∨ W.G (.tag 0 κ) = g.dg) :
    serve W ch (.ready i 0 κ) (St g E l) = .pure (true, St g E (l.finish 0 i)) := by
  by_cases c : ch = .check
  · simp only [serve, changed, if_pos (And.intro c hv), fixed_pure]
  · simp only [serve, changed, if_neg fun x : ch = .check ∧ _ => c x.1, answer, if_pos hv]
    exact congrArg PMF.pure (if_pos (h.resolve_left c))
theorem no_ready {κ} (h : l.vector 0 i = none ∨ ¬ (ch = .check ∨ W.G (.tag 0 κ) = g.dg)) :
    serve W ch (.ready i 0 κ) (St g E l) = .pure (false, St g E l) := by
  rcases h with h | h
  · simp only [serve, changed, h, ne_eq, not_true_eq_false, and_false, if_false, answer, fixed_pure]
  · simp only [serve, changed, if_neg fun x : ch = .check ∧ _ => h (.inl x.1), answer]
    split_ifs
    · exact congrArg PMF.pure (if_neg fun x => h (.inr x))
    · rfl
/-- The log as step 1 reads it. -/
def wiped (ch : Change) (l : Log five) (i : Party five) : Log five :=
  if ch = .mark then { l with records := update l.records slot (update (l.records slot) i none) } else l
theorem wiped_eq (h : l.records slot i = none) : wiped ch l i = l := by
  unfold wiped
  split_ifs
  · rw [← h, update_eq_self, update_eq_self]
  · rfl
theorem serve_first (msg dg) : serve W ch (.first i ⟨msg, slot, dg⟩) (St g E l) =
    fixed W.G (answer W.H W.a₀ W.s W.points (.first i ⟨msg, slot, dg⟩) (St g E (wiped ch l i))) := by
  unfold serve wiped
  rw [changed]
  split_ifs <;> rfl
theorem on_first (he : E slot = some e) (hi : i ∈ honest g.members) (h : (wiped ch l i).Starts g.holds slot i) (msg dg) :
    serve W ch (.first i ⟨msg, slot, dg⟩) (St g E l) = .pure (some (e.share i).1.1,
      St g E ((wiped ch l i).put slot i ⟨⟨msg, slot, dg⟩, W.G (.request ⟨msg, slot, dg⟩), .opened⟩)) := by
  rw [serve_first]
  simp only [answer, he, if_pos (And.intro hi h)]; rfl
theorem no_first (he : E slot = some e) (h : ¬ (wiped ch l i).Starts g.holds slot i) (msg dg) :
    serve W ch (.first i ⟨msg, slot, dg⟩) (St g E l) = .pure (none, St g E (wiped ch l i)) := by
  rw [serve_first]
  simp only [answer, he, if_neg fun c : _ ∧ _ => h c.2]; rfl
theorem on_second (he : E slot = some e) {r rq} (hr : l.records slot i = some ⟨r, rq, .opened⟩) {k ctW dgV}
    (hd : W.G (.dig slot k ctW dgV) = r.dg) : let w1 : Vec 6 (ZMod 16) := fun j => (ctW - W.G (.padW slot k)).vals j
    let c := cOf W.H (muOf W.H W.a₀ W.t r.msg) w1
    serve W ch (.second i slot k ctW dgV) (St g E l) = .pure (some (response (l.vector 0 i) c (g.share i) (e.share i)),
      St g E (l.put slot i ⟨r, rq, .picked k dgV w1 c⟩)) := by
  simp only [serve, changed, answer, he, hr]
  refine (fixed_bind ..).trans ((PMF.pure_bind ..).trans ?_)
  rw [if_pos hd]; rfl
theorem no_second (h : ∀ r rq, l.records slot i ≠ some ⟨r, rq, .opened⟩) {k ctW dgV} :
    serve W ch (.second i slot k ctW dgV) (St g E l) = .pure (none, St g E l) := by
  simp only [serve, changed, answer]
  rcases E slot with _ | e; · rfl
  rcases hr : l.records slot i with _ | ⟨r, rq, _ | _ | _⟩ <;> first | rfl | exact (h _ _ hr).elim
theorem on_third (he : E slot = some e) {r rq k dgV w1 c} (hr : l.records slot i = some ⟨r, rq, .picked k dgV w1 c⟩) {psi ctV}
    (hd : W.G (.digV slot ctV) = dgV) : serve W ch (.third i slot psi ctV) (St g E l) =
      .pure (if ch = .test ∨ Test W.A W.t c w1 psi (ctV - W.G (.padV slot k)).vals then
        (some (lock (l.vector 0 i) rq r.dg c psi (g.share i) (e.share i)), St g E (l.put slot i ⟨r, rq, .locked c psi⟩))
      else (none, St g E l)) := by
  by_cases c : ch = .test
  · simp only [serve, changed, if_pos c, he, hr, if_pos (Or.inl c : _ ∨ _)]
    exact congrArg PMF.pure (if_pos hd)
  · simp only [serve, changed, if_neg c, answer, he, hr]
    exact congrArg PMF.pure (if_congr ((and_iff_right hd).trans (or_iff_right c).symm) rfl rfl)
theorem no_third (h : l.records slot i = none) {psi ctV} : serve W ch (.third i slot psi ctV) (St g E l) = .pure (none, St g E l) := by
  simp only [serve, changed, answer, h]
  split_ifs <;> rcases E slot with _ | e <;> rfl
theorem put_self (x) : (l.put slot i x).records slot i = some x := by simp only [Log.put, update_self]
theorem put_ne {i'} (h : i' ≠ i) (x) : (l.put slot i x).records slot i' = l.records slot i' := by
  simp only [Log.put, update_self, update_of_ne h]

theorem unchanged : Unchanged := by
  intro H a₀ s points
  funext x σ
  cases x with
  | set n members holds known =>
    rw [changed, answer]
    exact if_congr (by simp) rfl rfl
  | ready i n κ => rw [changed, if_neg fun c => nomatch c.1]
  | first i r => rw [changed, if_neg nofun]
  | third i a psi ctV => rw [changed, if_neg nofun]
  | _ => rfl
end DealtWrap.Protocol.Witness
