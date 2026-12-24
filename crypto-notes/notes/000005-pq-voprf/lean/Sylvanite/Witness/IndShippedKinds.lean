import Sylvanite.Witness.IndShippedKit
import Sylvanite.Spec.Ind.ShippedExchange
/-! The margin of the exchange, and what one new object shows to any simulator. -/
open Aeneas Aeneas.Std sylvanite_bridge Function
namespace Sylvanite.Ind.Shipped.Weak
open Final hiding Bytes
open Final.Model Tok Tok.Engine holder
variable {Q : Type} {R : Q → Type} {M : Model Q R} {X D Leak : Type} {g : Config}

/-- With limit ≤ burst no two clients are `Level`, so every request to hide is refused. `new` and `Hides` allow
burst = limit. -/
theorem never_level (h : g.limit.val ≤ g.burst.val) (v js x y) : ¬ Level g v js x y := fun l => by
  have := (l.2.1 x (by simp)).1; omega

/-- Equal counts of limit − burst or more are not `Level`. -/
theorem equal_not_level (v js) (x : Peek) (h : g.limit.val ≤ x.count + g.burst.val) : ¬ Level g v js x x := fun l => by
  have := (l.2.1 x (by simp)).1; omega

/-- With budget 0 (count 5 at limit 8, burst 2) any check of another object is refused. -/
theorem refused (bit) (w : Window) (u c y t e) (hu : u ≠ w.v) (hb : w.budget w.n = 0) :
    turned (M := M) g bit (.wire (.step w.n (.on u (.Finalize c y t) e))) (some w) = pure (none, some w) := by
  simp [turned, Window.has, hu, checks, hb]

/-- The host's faults go with the alias to the other device. -/
theorem faults_follow (w : Window) (c e) (h : ∀ j ∈ jobs c, j ∈ w.jobs) :
    turned (M := M) g true (.wire (.step w.n (.on w.v c e))) (some w) =
    (some ·, some w) <$> call (RG := Wire.Ans) (.step w.n' (.on w.v c e)) := by
  simp [turned, Window.has]; rw [if_pos h, Equiv.swap_apply_left]

def spare (x : Ideal g) : ℕ := min (g.limit.val - x.count.val) (g.burst.val + 1 - (((x.link 0).join.map (·.due)).getD 0))

structure Kind (x x' : Ideal g) : Prop where
  link : x.link 0 = x'.link 0
  job : x.job 0 = x'.job 0
  lens : ((x.inputs 0).getD []).map List.length = ((x'.inputs 0).getD []).map List.length
  period : x.period = x'.period
  now : ∀ k, x.link 0 = some (some k) → k.era = x.period ∧ k.due ≤ g.burst.val
  same : spare x = spare x'

theorem act_kind {x x' : Ideal g} (k e a o) {c} (hc : ∀ j ∈ jobNo c, j.val = 0) (hk : x.link 0 = some (some k)) (h : Kind x x') :
    x.see k c = x'.see k c ∧ (Barred x.job 0 c ↔ Barred x'.job 0 c) ∧ Kind (x.act 0 k e a o c) (x'.act 0 k e a o c) := by
  obtain ⟨l, j, s, p, n, r⟩ := h
  obtain ⟨n1, n2⟩ := n k hk
  have hk' : x'.link 0 = some (some k) := l ▸ hk
  have r0 := r
  simp only [spare, hk, hk', Option.join_some, Option.map_some, Option.getD_some] at r
  have u : x.count.val < g.limit.val ↔ x'.count.val < g.limit.val := by omega
  have lt : ¬ k.era < x.period := by omega
  have lt' : ¬ k.era < x'.period := by omega
  have n1' : k.era = x'.period := by omega
  have ag : aged x k e = k := by simp [aged, n1]
  have ag' : aged x' k e = k := by simp [aged, n1, p]
  have keep : Kind x x' := ⟨l, j, s, p, fun k' q => by rw [hk] at q; cases q; exact ⟨n1, n2⟩, r0⟩
  cases c <;> simp only [jobNo, Option.mem_def, Option.some.injEq, forall_eq'] at hc
  · exact ⟨rfl, .rfl, keep⟩
  · exact ⟨rfl, .rfl, keep⟩
  · refine ⟨by simp [Ideal.see, hc, s, p, u], by simp [Barred, hc, j], ?_⟩
    constructor <;> simp [Ideal.act, hc, j, s, p, spare, n1', n2, r]
  · refine ⟨by simp [Ideal.see, p, u], .rfl, ?_⟩
    rename_i c y m
    have jc : x'.job c.val = x.job c.val := by rw [hc, j]
    by_cases q : (∃ w r t, x.job c.val = .sent w r t) ∧ a = true ∧ e.read = true ∧ x.count.val < g.limit.val ∧ (aged x k e).due < g.burst.val
    · obtain ⟨⟨w, r₁, t, q⟩, rfl, z, u1, d⟩ := q
      by_cases hw : w = 0
      · subst hw
        rw [act_sent q u1 d z, act_sent (jc.trans q) (u.1 u1) (by rw [ag']; rwa [ag] at d) z]
        have := up_le e o
        rw [ag] at d
        refine ⟨by simp [ag, ag'], by simp [hc], s, p, ?_, ?_⟩
        · intro k' q; simp [ag] at q; subst q; exact ⟨n1, by dsimp only; omega⟩
        · simp [spare, ag, ag']; omega
      · rw [act_other q u1 d z hw, act_other (jc.trans q) (u.1 u1) (by rw [ag']; rwa [ag] at d) z hw]
        exact keep
    · rw [act_stays q, act_stays (by rw [jc, ag', ← u]; rwa [ag] at q), ag, ag']
      refine ⟨by simp, j, s, p, ?_, ?_⟩
      · intro k' q; simp at q; subst q; exact ⟨n1, n2⟩
      · simp [spare, r]
  · refine ⟨rfl, .rfl, ?_⟩
    constructor <;> simp [Ideal.act, hc, j, s, p, spare, n1', n2, r]

variable {shows : Bool} {one : D} {Y : Keeper M D Leak}

/-- For every simulator, calls on object 0 and job 0 give the same last answer at two clients that agree on the object, the
job, the input lengths, the period and `spare`. For a new object `spare` is min (limit − count, burst + 1), one of
burst + 2 values. -/
theorem kinds {ms : List In} (o : ∀ i ∈ ms, Here i) {n n' y} {d d' : ℕ → Ideal g} {z s}
    (h : Kind (d n) (d' n')) :
    Bis (fun a a' => a.1 = a'.1) (wrap (Ideal.world shows one Y) (script (ms.map (.step n)) y) (d, z, s))
      (wrap (Ideal.world shows one Y) (script (ms.map (.step n')) y) (d', z, s)) := by
  induction ms generalizing y d d' z s with
  | nil => exact Bis.pure rfl
  | cons i ms ih =>
    have a := o i (by simp)
    have t : ∀ i ∈ ms, Here i := fun i m => o i (by simp [m])
    simp only [List.map_cons, script, Move.run, wrap_bind]
    erw [wrap_call, wrap_call]
    cases i <;> simp only [Here] at a <;> simp only [Ideal.world]
    · subst a; rw [← h.link]
      split
      · rename_i e1 _
        rw [pure_bind, pure_bind]
        refine ih t ?_
        rw [update_self, update_self]
        have := h.same
        simp only [spare, e1, ← h.link] at this
        exact ⟨by simp [h.period], h.job, h.lens, h.period, by intro k q; simp at q; subst q; simp, by simpa [spare] using this⟩
      · rw [pure_bind, pure_bind]; exact ih t h
    · obtain ⟨rfl, a⟩ := a
      rw [← h.link]
      split
      · rw [pure_bind, pure_bind]; exact ih t h
      · rename_i c e _ k hk
        have x a' o := act_kind k e a' o a (Option.join_eq_some_iff.1 hk) h
        rw [← (x true true).1]
        by_cases b : Barred (d n).job 0 c
        · rw [if_pos b, if_pos ((x true true).2.1.1 b), pure_bind, pure_bind]; exact ih t h
        · rw [if_neg b, if_neg fun c => b ((x true true).2.1.2 c), bind_map_left, bind_map_left]
          refine Bis.bind (Bis.refl _) fun _ _ e => e ▸ ih t ?_
          rw [update_self, update_self]; exact (x _ _).2.2

end Sylvanite.Ind.Shipped.Weak
