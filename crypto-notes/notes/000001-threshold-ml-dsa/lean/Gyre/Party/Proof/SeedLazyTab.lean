import Gyre.Party.Proof.SeedLazyRun
/-! # Lazily: the whole table as a lazy one -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Function
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
open scoped ENNReal
variable {p : Setup} (κ : Fixed) (g : Table) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (wide : Bool) (ids links : Fin p.N → Seed)

/-- The moves on a whole table `s`, with the places read so far. -/
def mid (s : Pt → Seed32) := both (σ := Lazy p) (fun x u => .pure (hashAt g (fill u.τ s) x u)) fun x u =>
  (unif (Seed × Draw p)).map (stepAt κ g H E Ends wide ids links (fill u.τ s) x u)
def Agree (A : Set Pt) (s s' : Pt → Seed32) : Prop := ∀ y ∈ A, s y = s' y
def dom (τ : Tab) : Set Pt := {y | τ y ≠ none}
theorem keep_dom (τ : Tab) (s : Pt → Seed32) (A : Set Pt) : dom τ ⊆ dom (keep τ s A) := fun y h => by
  simp only [dom, keep, Set.mem_ofPred_eq] at *; split <;> simp_all
theorem keep_dom_touch (τ : Tab) (s : Pt → Seed32) (x : Label × Input) : dom τ ⊆ dom (touch τ s x) := by
  unfold touch; cases tagOf x.1; exact fun _ h => h; exact keep_dom _ _ _
theorem keep_mem (τ : Tab) (s : Pt → Seed32) (A : Set Pt) : A ⊆ dom (keep τ s A) := fun y h => by simp [dom, keep, h]
theorem keep_congr {τ : Tab} {t t' : Pt → Seed32} {A : Set Pt} (h : Agree A t t') : keep τ t A = keep τ t' A := by
  funext y; simp only [keep]; split; rw [h y ‹_›]; rfl
theorem touch_congr {τ : Tab} {t t' : Pt → Seed32} (x : Label × Input) (h : Agree (dom (touch τ t x)) t t') : touch τ t x = touch τ t' x := by
  unfold touch; cases e : tagOf x.1 with
  | none => rfl
  | some tg =>
    have h' : Agree (dom (keep τ t {(tg, x.2, false), (tg, x.2, true)})) t t' := by simpa only [touch, e, Option.elim] using h
    simp only [Option.elim]; exact keep_congr fun y hy => h' y (keep_mem _ _ _ hy)
theorem merge_congr {τ : Tab} {t t' : Pt → Seed32} (x : Label × Input) (h : Agree (dom (touch τ t x)) t t') : merge g t x = merge g t' x := by
  obtain ⟨l, b⟩ := x
  have m (tg : Tag) (e : tagOf l = some tg) : t (tg, b, false) = t' (tg, b, false) ∧ t (tg, b, true) = t' (tg, b, true) := by
    simp only [touch, e, Option.elim] at h
    exact ⟨h _ (keep_mem _ _ _ (by simp)), h _ (keep_mem _ _ _ (by simp))⟩
  cases l <;> first | rfl | (obtain ⟨m1, m2⟩ := m _ rfl; simp only [merge, whole, m1, m2])
theorem hash_agree {τ : Tab} {s s' : Pt → Seed32} {x : Label × Input} {u : Lazy p} {r} (hr : hashAt g (fill τ s) x u = r)
    (h : Agree (dom r.2.τ) s s') (hτ : u.τ = τ) : hashAt g (fill τ s') x u = r := by
  subst hτ hr
  have a : Agree (dom (touch u.τ (fill u.τ s) x)) (fill u.τ s) (fill u.τ s') := fun y hy => by
    simp only [fill]; cases e : u.τ y; exact h y hy; rfl
  unfold hashAt; rw [merge_congr g x a, touch_congr x a]
theorem step_agree {τ : Tab} {s s' : Pt → Seed32} {x : Move} {u : Lazy p} {w} {r} (hτ : u.τ = τ)
    (hr : stepAt κ g H E Ends wide ids links (fill τ s) x u w = r) (h : Agree (dom r.2.τ) s s') :
    stepAt κ g H E Ends wide ids links (fill τ s') x u w = r := by
  subst hτ hr
  have S := staged κ g wide ids links x u w.1
  obtain ⟨d, hd⟩ : ∃ d, taken κ g wide ids links (fill u.τ s) x u.st u.gh w.1 w.2 = d := ⟨_, rfl⟩
  have hτ' : (stepAt κ g H E Ends wide ids links (fill u.τ s) x u w).2.τ = keep u.τ (fill u.τ s) (placed κ g wide ids links x u w.1 d) := by
    rw [← hd]; rfl
  rw [hτ'] at h
  have a : Agree (dom (keep u.τ (fill u.τ s) (placed κ g wide ids links x u w.1 d))) (fill u.τ s) (fill u.τ s') := fun y hy => by
    simp only [fill]; cases e : u.τ y; exact h y hy; rfl
  have a' : Agree (placed κ g wide ids links x u w.1 d) (fill u.τ s') (fill u.τ s) := fun y hy => (a y (keep_mem _ _ _ hy)).symm
  have fx : Fix (place κ g wide ids links x u.st u.gh w.1) w.2 (fill u.τ s) d := hd ▸ S.fix (fill u.τ s) w.2
  have e : taken κ g wide ids links (fill u.τ s') x u.st u.gh w.1 w.2 = d := S.uniq _ _ _ _ (S.fix _ _) fun j => by
    rw [fx j]
    cases hq : place κ g wide ids links x u.st u.gh w.1 d j with
    | none => rfl
    | some y => exact (a' y ⟨j, hq⟩).symm
  have : stepAt κ g H E Ends wide ids links (fill u.τ s') x u w = stepAt κ g H E Ends wide ids links (fill u.τ s) x u w := by
    unfold stepAt; simp only [e, keep_congr a', hd]
  exact this
theorem map_agree {β γ : Type} (l : PMF β) {f f' : β → γ} {r : γ} (h : ∀ b, f b = r → f' b = r) (h' : ∀ b, f' b = r → f b = r) :
    l.map f r = l.map f' r := by
  simp only [PMF.map_apply]; exact tsum_congr fun b => by
    by_cases e : r = f b
    · rw [if_pos e, if_pos (h b e.symm).symm]
    · rw [if_neg e, if_neg fun e' => e (h' b e'.symm).symm]
/-- Each move reads the whole table only where it marks it. -/
theorem mid_late {α} (𝒜 : Prog Move Move.Reply α) (u : Lazy p) (F : α × Lazy p → ℝ≥0∞) :
    mean (lawWith (mlazy κ g H E Ends wide ids links) 𝒜 u) F =
      mean (unif (Pt → Seed32)) fun s => mean (lawWith (mid κ g H E Ends wide ids links s) 𝒜 u) F := by
  refine Gyre.Links.drawn_late (fun s => mid κ g H E Ends wide ids links s) (fun u => dom u.τ) _ ?_ ?_ ?_ ?_ F 𝒜 u
  · intro s x v r hr
    cases x with
    | hash y => cases (PMF.mem_support_pure_iff ..).1 hr; exact keep_dom_touch _ _ _
    | _ => obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact keep_dom _ _ _
  · intro s s' x v e
    have f : fill v.τ s = fill v.τ s' := funext fun y => by
      simp only [fill]; cases h : v.τ y; exact e y (by simp [dom, h]); rfl
    cases x <;> simp only [mid, both, f]
  · intro s s' x v r e
    have ag (x : Move) (r : Except Abort Bytes × Lazy p) (e : Agree (dom r.2.τ) s s') :
        (unif (Seed × Draw p)).map (stepAt κ g H E Ends wide ids links (fill v.τ s) x v) r =
        (unif (Seed × Draw p)).map (stepAt κ g H E Ends wide ids links (fill v.τ s') x v) r :=
      map_agree _ (fun b h => step_agree κ g H E Ends wide ids links (x := x) (u := v) (w := b) rfl h e)
        (fun b h => step_agree κ g H E Ends wide ids links (x := x) (u := v) (w := b) rfl h fun y hy => (e y hy).symm)
    cases x with
    | hash y =>
      simp only [mid, both, PMF.pure_apply]
      congr 1; exact propext ⟨fun h => (hash_agree g h.symm e rfl).symm, fun h => (hash_agree g h.symm (fun y hy => (e y hy).symm) rfl).symm⟩
    | link i a => simp only [mid, both]; exact ag (.link i a) r e
    | record c => simp only [mid, both]; exact ag (.record c) r e
    | join i j => simp only [mid, both]; exact ag (.join i j) r e
    | deliver n b => simp only [mid, both]; exact ag (.deliver n b) r e
    | approve n c m => simp only [mid, both]; exact ag (.approve n c m) r e
    | endorse i n m => simp only [mid, both]; exact ag (.endorse i n m) r e
  · intro x v
    cases x with
    | hash y => simp only [mlazy, mid, both, hashStep, hashAt]; exact (PMF.bind_pure_comp _ _).symm
    | _ => simp only [mlazy, mid, both]
end Gyre.Party.Seeds
