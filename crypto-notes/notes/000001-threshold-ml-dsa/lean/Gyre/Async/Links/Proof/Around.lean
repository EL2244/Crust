import Gyre.Async.Links.Statement.Around
import Adaptive.Records.Proof.Base
import Quantum.Proof.BaseTop
/-! # Private oracles as coins of the adversary -/
noncomputable section
namespace Gyre.Async.Links
open Classical Common Function Quantum Adaptive.Records Adaptive.Records.Net
open scoped ENNReal
variable {I Q α I' Q' α' Z β γ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {S : Regs} {ν : (z : Z) → PMF (V z)}

/-- Each private call of the program is at a point that the table holds. -/
def Covered (T : Tab V) : Prog (Q ⊕ Z) (Two R V) β → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Covered T (k b)
  | .ask (.inl _) k => ∀ r, Covered T (k r)
  | .ask (.inr z) k => T z ≠ none ∧ ∀ r, Covered T (k r)
theorem Covered.bind {T : Tab V} {p : Prog (Q ⊕ Z) (Two R V) β} {f : β → Prog (Q ⊕ Z) (Two R V) γ} (h : Covered T p)
    (hf : ∀ b, Covered T (f b)) : Covered T (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => rcases x with x | z; exacts [fun r => ih r (h r), ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem covered_each {T : Tab V} {n} {F : Fin n → Prog (Q ⊕ Z) (Two R V) β} (h : ∀ i, Covered T (F i)) : Covered T (each n F) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem fixSide_bind (g : (z : Z) → V z) (p : Prog (Q ⊕ Z) (Two R V) β) (f : β → Prog (Q ⊕ Z) (Two R V) γ) :
    fixSide g (p >>= f) = fixSide g p >>= fun b => fixSide g (f b) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => rcases x with x | z; exacts [congrArg (Prog.ask x) (funext ih), ih _]
theorem fixSide_each (g : (z : Z) → V z) {n} (F : Fin n → Prog (Q ⊕ Z) (Two R V) β) :
    fixSide g (each n F) = each n fun i => fixSide g (F i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, fixSide_bind, ih]; rfl
variable {g : (x : Q) → τ → PMF (R x × τ)}
theorem ev_covered {T : Tab V} {p : Prog (Q ⊕ Z) (Two R V) β} (h : Covered T p) (e : τ) (F) :
    ev g ν p T e F = Common.mean (lawWith g (fixSide (total ν T) p) e) fun r => F r.1 T r.2 := by
  induction p generalizing e with
  | ret a => rw [ev_ret]; exact (mean_pure (a, e) fun r => F r.1 T r.2).symm
  | draw l k ih => exact (ev_draw ..).trans ((mean_congr _ fun b _ => ih b (h b) e).trans (mean_bind ..).symm)
  | ask x k ih =>
    rcases x with x | z
    · exact (ev_bind (call (Sum.inl x)) k F).trans ((ev_up x _).trans ((mean_congr _ fun r _ => ih r.1 (h _) r.2).trans (mean_bind ..).symm))
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h.1
      refine (ev_bind (cell z) k F).trans ((ev_some hv _).trans ((ih v (h.2 v) e).trans ?_))
      rw [fixSide, total, hv]; rfl
theorem covered_plain {o : Q ⊕ Z → Bool} {T : Tab V} {p : Prog (Q ⊕ Z) (Two R V) β} (h : Law.Plain o p 1)
    (hT : ∀ z, point p = some z → T z ≠ none) : Covered T p := by
  have zero {p : Prog (Q ⊕ Z) (Two R V) β} (h : Law.Plain o p 0) : Covered T p := by
    cases p with
    | ret a => trivial
    | draw => exact h.elim
    | ask => exact absurd h.2.1 (lt_irrefl 0)
  rcases p with a | _ | ⟨x | z, k⟩
  exacts [trivial, h.elim, fun r => zero (h.2.2 r), ⟨hT z rfl, fun r => zero (h.2.2 r)⟩]
theorem plain_fixSide {o : Q → Bool} (t : (z : Z) → V z) {p : Prog (Q ⊕ Z) (Two R V) β} {j}
    (h : Law.Plain (Sum.elim o fun _ => true) p j) : Law.Plain o (fixSide t p) j := by
  induction p generalizing j with
  | ret a => trivial
  | draw => exact h.elim
  | ask x k ih => rcases x with x | z; exacts [⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩, (ih _ (h.2.2 _)).mono (Nat.sub_le ..)]
theorem mean_fill (l : List Z) (T : Tab V) (k : Tab V → Tree S Q R α) (ψ) (e : τ) (φ) {f : Tab V → ℝ≥0∞} (early : Early ν f)
    (old : List Z) (ho : ∀ z ∈ old, T z ≠ none)
    (hk : ∀ T', (∀ z ∈ old ++ l, T' z ≠ none) → f T' = Common.mean (lawWith g ((k T').shadow ψ) e) φ) :
    f T = Common.mean (lawWith g ((fill ν l T k).shadow ψ) e) φ := by
  induction l generalizing T old with
  | nil => exact hk T (by simpa using ho)
  | cons z l ih =>
    have hk' (T') (h : ∀ y ∈ (old ++ [z]) ++ l, T' y ≠ none) := hk T' (by simpa using h)
    rw [fill]; split
    · next v e' => exact ih T (old ++ [z]) (by simpa [or_imp, forall_and, e'] using ho) hk'
    · next e' =>
      refine (early T z e').trans ((mean_congr _ fun v _ => ih _ (old ++ [z]) (fun y m => ?_) hk').trans (mean_bind ..).symm)
      by_cases y = z
      · subst y; simp
      · rw [update_of_ne ‹_›]; exact ho y ((List.mem_append.1 m).resolve_right fun a => ‹¬ y = z› (List.mem_singleton.1 a))
theorem ev_absorb {o c} {t : Tree S (Q ⊕ Z) (Two R V) α} {q d h} (ht : t.Caps c (Law.Plain o · 1) q d h) (ψ) (T : Tab V) (e : τ)
    (φ : α × τ → ℝ≥0∞) : ev g ν (t.shadow ψ) T e (fun a _ e => φ (a, e)) = Common.mean (lawWith g ((absorb ν t T).shadow ψ) e) φ := by
  induction t generalizing ψ T e q d h with
  | ret a => exact (ev_ret ..).trans (mean_pure ..).symm
  | draw l k ih => exact (ev_draw ..).trans ((mean_congr _ fun b m => ih b (ht b m) ψ T e).trans (mean_bind ..).symm)
  | ask x k ih =>
    rcases x with x | z
    · exact (ev_bind (call (Sum.inl x)) _ _).trans ((ev_up x _).trans
        ((mean_congr _ fun r _ => ih r.1 (ht.2 _) ψ T r.2).trans (mean_bind ..).symm))
    · refine (ev_bind (cell z) _ _).trans ?_
      rw [absorb]; split
      · next v e' => exact (ev_some e' _).trans (ih v (ht.2 _) ψ T e)
      · next e' => exact (ev_none e' _).trans ((mean_congr _ fun v _ => ih v (ht.2 _) ψ _ e).trans (mean_bind ..).symm)
  | act m op k ih => exact (ev_draw ..).trans ((mean_congr _ fun b _ => ih b (ht.2 b) _ T e).trans (mean_bind ..).symm)
  | layer l f k ih =>
    refine mean_fill _ T _ ψ e φ (ev_early (F := fun a _ e => φ (a, e)) _ (fun _ _ => early_const _) e) [] (by simp) fun T' hT => ?_
    have cov : Covered T' (every f) := Covered.bind (f := fun v => pure _) (covered_each fun i => covered_plain (ht.1 _) fun z e' =>
      hT z (List.mem_filterMap.2 ⟨_, by simp, e'⟩)) fun _ => trivial
    have fx : fixSide (total ν T') (every f) = every fun x => fixSide (total ν T') (f x) :=
      (fixSide_bind ..).trans (by rw [fixSide_each]; rfl)
    simp only [Tree.shadow]
    rw [ev_bind, ev_covered cov, fx, mean_lawWith_seq]
    exact mean_congr _ fun r _ => ih ht.2.2.2 _ T' r.2
theorem caps_fill {c ok q d h} {k : Tab V → Tree S Q R α} (hk : ∀ T, (k T).Caps c ok q d h) (l T) : (fill ν l T k).Caps c ok q d h := by
  induction l generalizing T with
  | nil => exact hk T
  | cons z l ih => rw [fill]; split; exacts [ih T, fun _ _ => ih _]
theorem caps_absorb {o} {t : Tree S (Q ⊕ Z) (Two R V) α} {q d}
    (ht : t.Caps (fun _ => false) (Law.Plain (Sum.elim o fun _ => true) · 1) q d 0) (T : Tab V) :
    (absorb ν t T).Caps (fun _ => false) (Law.Plain o · 1) q d 0 := by
  induction t generalizing T q d with
  | ret a => trivial
  | draw l k ih => exact fun b m => ih b (ht b m) T
  | ask x k ih =>
    rcases x with x | z
    · exact ⟨le_rfl, fun r => ih r (ht.2 r) T⟩
    · rw [absorb]; split
      exacts [ih _ (ht.2 _) T, fun v _ => ih v (ht.2 v) _]
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i) T⟩
  | layer l f k ih =>
    rw [absorb]
    refine caps_fill (fun T' => ?_) _ T
    exact ⟨fun x => plain_fixSide _ (ht.1 x), ht.2.1, ht.2.2.1, ih ht.2.2.2 T'⟩
/-- T' holds T, and more values that may be drawn. -/
def More (ν : (z : Z) → PMF (V z)) (T T' : Tab V) : Prop := ∀ z, T' z = T z ∨ T z = none ∧ ∃ v ∈ (ν z).support, T' z = some v
theorem More.both {T T' : Tab V} (h : More ν T T') (z v) : More ν (update T z v) (update T' z v) := fun y => by
  by_cases e : y = z
  · subst e; simp
  · simpa [e] using h y
theorem More.left {T T' : Tab V} (h : More ν T T') {z v} (e : T' z = some v) : More ν (update T z (some v)) T' := fun y => by
  by_cases e' : y = z
  · subst e'; simp [e]
  · simpa [e'] using h y
theorem More.right {T T' : Tab V} (h : More ν T T') {z v} (e : T' z = none) (m : v ∈ (ν z).support) :
    More ν T (update T' z (some v)) := fun y => by
  by_cases e' : y = z
  · subst e'; exact .inr ⟨(h y).elim (fun a => a ▸ e) (·.1), v, m, update_self ..⟩
  · simpa [e'] using h y
theorem calls_fill {c n} {k : Tab V → Tree S Q R α} {T : Tab V} (hk : ∀ T', More ν T T' → Law.Calls c (k T').skel n) (l) {T'}
    (h : More ν T T') : Law.Calls c (fill ν l T' k).skel n := by
  induction l generalizing T' with
  | nil => exact hk T' h
  | cons z l ih => rw [fill]; split; exacts [ih h, fun v m => ih (h.right ‹_› m)]
theorem calls_absorb {c} (t : Tree S (Q ⊕ Z) (Two R V) α) {n} {T T' : Tab V} (h : More ν T T')
    (ht : Law.Calls c (t.skel.serve (keeps ν) T) n) : Law.Calls c (absorb ν t T').skel n := by
  induction t generalizing T T' n with
  | ret a => trivial
  | draw l k ih => exact fun b m => ih b h (ht b m)
  | ask x k ih =>
    rcases x with x | z
    · exact ⟨ht.1, fun r => ih r h (ht.2 r)⟩
    · simp only [Tree.skel, Prog.serve, keeps] at ht
      rw [absorb]
      rcases h z with e | ⟨e, v, m, e'⟩
      · rw [e]
        rcases e' : T z with _ | v <;> rw [e'] at ht
        exacts [fun v m => ih v (h.both z _) (ht v m), ih v h ht]
      · rw [e] at ht; rw [e']; exact ih v (h.left e') (ht v m)
  | act m op k ih => exact fun b m => ih b h (ht b m)
  | layer l f k ih =>
    rw [absorb]
    refine calls_fill (fun T' h => ?_) _ h
    exact ih h ht
theorem through_same {L : Layer I R α I' R' α'} {A : Attacker I Q R α} {o o' c k q d h} (pw : Law.Pointwise o o' k L.host)
    (hA : A.Meets c (Law.Plain o · 1) q d h) (i) : Same (L.run A.shadow i) (aside L.ν ((through L A).shadow i)) := fun σ g s => by
  have al : Alike (L.first i >>= fun y => (A.shadow y.1).serve L.host y.2 >>= fun r => L.last r.1 r.2)
      ((L.first i).bind fun y => ((A.tree y.1).serve L.host L.last y.2).shadow A.start) :=
    Alike.bind_right _ fun y => shadow_serve _ (hA.2 _) (fun f u => stays_plain pw u) _ _
  rw [show (through L A).shadow i = _ from shadow_after (S := A.S) (L.first i) _ A.start]
  exact (Alike.aside L.ν al).lawWith_eq g s
theorem absorbs : Absorbs := by
  intro I Q α I' Q' α' R R' L A o o' c q d h pw hA
  have caps (i) : (after (L.first i) fun y => (A.tree y.1).serve L.host L.last y.2).Caps (fun _ => false)
      (Law.Plain (Sum.elim o' fun _ => true) · 1) q d 0 :=
    caps_after_none fun y => caps_serve _ (hA.2 _) (fun f s u => plain_served pw u s) _
  have one (i) : Same ((around L A).shadow i) (aside L.ν ((through L A).shadow i)) := fun σ g s => ext_mean fun φ => by
    rw [aside, mean_lawWith_map, mean_lawWith_serve]
    exact (ev_absorb (caps i) A.start _ s φ).symm
  refine ⟨fun i => ⟨fun σ g s => (one i σ g s).trans ?_, one i⟩, ⟨hA.1, fun i => caps_absorb (caps i) _⟩, ⟨hA.1, caps⟩,
    fun c' n i hc => calls_absorb _ (fun _ => .inl rfl) ?_⟩
  · exact (through_same pw hA i σ g s).symm
  · have e := skel_after (S := A.S) (L.first i) fun y => (A.tree y.1).serve L.host L.last y.2
    simp only [skel_served] at e
    exact (congrArg (fun t => Law.Calls c' (Prog.serve (keeps L.ν) t fun _ => none) n) e).mpr (Law.calls_map.1 hc)
end Gyre.Async.Links
