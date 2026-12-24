import Common.Hops.Proof.Eval
import Common.Tools.Law
import MoulinHelped.Adaptive.Proof.MoreStories
/-! # The sum over stories, where calls that draw nothing may come at other times -/
noncomputable section
namespace MoulinHelped.Adaptive.More
open Classical Function Common Common.Hop
open scoped ENNReal
variable {C Q κ σ α β Ω : Type} {A : C → Type} {R : Q → Type} {B : (c : C) → κ → PMF (A c × κ)} {Quiet : C → Prop} {bare : κ → κ}

/-- Quiet calls draw nothing and keep the bare part of the host's state. The other calls act on the bare part alone. -/
structure Hush (B : (c : C) → κ → PMF (A c × κ)) (Quiet : C → Prop) (bare : κ → κ) : Prop where
  quiet : ∀ c l, Quiet c → ∃ r, B c l = PMF.pure r ∧ bare r.2 = bare l
  loud : ∀ c l, ¬ Quiet c → B c (bare l) = (B c l).map fun r => (r.1, bare r.2)
  back : ∀ c l, ¬ Quiet c → ∀ r ∈ (B c l).support, ∀ r' ∈ (B c l).support, r'.1 = r.1 → bare r'.2 = bare r.2 → r' = r
variable (Quiet bare) in
/-- The calls that are not quiet, with the bare parts of the states. -/
def Talk.seen (τ : Talk A κ) : Talk A κ := (τ.filter fun e => ¬ Quiet e.1).map fun e => ⟨e.1, e.2.1, bare e.2.2⟩
variable (Quiet bare) in
/-- The same for a story. -/
def Story.seen (H : Story R A κ) : Story R A κ := H.map fun e => ⟨e.1, e.2.1, Talk.seen Quiet bare e.2.2⟩
theorem Talk.seen_append (τ τ' : Talk A κ) : Talk.seen Quiet bare (τ ++ τ') = Talk.seen Quiet bare τ ++ Talk.seen Quiet bare τ' := by
  simp only [Talk.seen, List.filter_append, List.map_append]
theorem seen_quiet {c : C} (h : Quiet c) (y : A c × κ) (τ : Talk A κ) : Talk.seen Quiet bare (⟨c, y⟩ :: τ) = Talk.seen Quiet bare τ := by
  simp [Talk.seen, h]
theorem seen_loud {c : C} (h : ¬ Quiet c) (y : A c × κ) (τ : Talk A κ) :
    Talk.seen Quiet bare (⟨c, y⟩ :: τ) = ⟨c, y.1, bare y.2⟩ :: Talk.seen Quiet bare τ := by
  simp [Talk.seen, h]
theorem Hush.sure (hush : Hush B Quiet bare) {c l} (h : Quiet c) {r : A c × κ} (m : r ∈ (B c l).support) : B c l = PMF.pure r ∧ bare r.2 = bare l := by
  obtain ⟨r', e, b⟩ := hush.quiet c l h
  rw [e, PMF.mem_support_pure_iff] at m
  exact m ▸ ⟨e, b⟩
theorem Goes.seen_unique (hush : Hush B Quiet bare) {p : Prog C A β} {l τ τ' a a' l₁ l₁'} (h : Goes B p l τ a l₁) (h' : Goes B p l τ' a' l₁')
    (e : Talk.seen Quiet bare τ' = Talk.seen Quiet bare τ) : τ' = τ ∧ a' = a ∧ l₁' = l₁ := by
  induction h generalizing τ' with
  | ret => cases h'; exact ⟨rfl, rfl, rfl⟩
  | @ask c k l x l₂ τ b l₃ m _ ih =>
    cases h' with
    | @ask _ _ _ x' l₂' τ' _ _ m' h' =>
      have same : (x', l₂') = (x, l₂) ∧ Talk.seen Quiet bare τ' = Talk.seen Quiet bare τ := by
        by_cases q : Quiet c
        · rw [seen_quiet q, seen_quiet q] at e
          rw [(hush.sure q m).1, PMF.mem_support_pure_iff] at m'
          exact ⟨m', e⟩
        · rw [seen_loud q, seen_loud q] at e
          simp only [List.cons.injEq, Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at e
          exact ⟨hush.back c l q _ m _ m' e.1.1 e.1.2, e.2⟩
      obtain ⟨e₁, e₂⟩ := same
      cases e₁
      obtain ⟨rfl, u⟩ := ih h' e₂
      exact ⟨rfl, u⟩
theorem Goes.law_quiet (hush : Hush B Quiet bare) {p : Prog C A β} {l τ a l₁} (h : Goes B p l τ a l₁) (e : Talk.seen Quiet bare τ = []) :
    lawWith B p l = PMF.pure (a, l₁) := by
  induction h with
  | ret => rfl
  | @ask c k l x l₂ τ b l₃ m _ ih =>
    have q : Quiet c := by_contra fun q => by rw [seen_loud q] at e; cases e
    rw [seen_quiet q] at e
    rw [lawWith, (hush.sure q m).1, PMF.pure_bind]
    exact ih e
theorem Goes.bare_quiet (hush : Hush B Quiet bare) {p : Prog C A β} {l τ a l₁} (h : Goes B p l τ a l₁) (e : Talk.seen Quiet bare τ = []) :
    bare l₁ = bare l := by
  induction h with
  | ret => rfl
  | @ask c k l x l₂ τ b l₃ m _ ih =>
    have q : Quiet c := by_contra fun q => by rw [seen_loud q] at e; cases e
    rw [seen_quiet q] at e
    exact (ih e).trans (hush.sure q m).2

/-! ## The quiet calls, made inside the program -/
/-- The replies with the next bare state. -/
abbrev Told' (A : C → Type) (κ : Type) (c : C) : Type := A c × κ
variable (B) in
/-- The host on bare states, which also tells its next state. -/
def telling (c : C) (l : κ) : PMF (Told' A κ c × κ) := (B c l).map fun r => (r, r.2)
variable (B bare) in
/-- The next state, from the reply and its bare part. -/
def dress (c : C) (l : κ) (r : A c × κ) : κ := if h : ∃ l', (r.1, l') ∈ (B c l).support ∧ bare l' = r.2 then h.choose else l
variable (B Quiet bare) in
/-- The program keeps the host's state and answers the quiet calls itself. -/
def hide : Prog C A β → κ → Prog C (Told' A κ) (β × κ)
  | .ret a, l => .ret (a, l)
  | .draw q k, l => .draw q fun b => hide (k b) l
  | .ask c k, l => if Quiet c then hide (k (B c l).support_nonempty.some.1) (B c l).support_nonempty.some.2
      else .ask c fun r => hide (k r.1) (dress B bare c l r)
/-- Calls in the form of this host. -/
def Talk.up (τ : Talk A κ) : Talk (Told' A κ) κ := τ.map fun e => ⟨e.1, e.2, e.2.2⟩
/-- The same for a story. -/
def Story.up (H : Story R A κ) : Story R (Told' A κ) κ := H.map fun e => ⟨e.1, e.2.1, Talk.up e.2.2⟩
section
variable (hush : Hush B Quiet bare)
include hush
theorem dress_eq {c l} (q : ¬ Quiet c) {r : A c × κ} (m : r ∈ (B c l).support) : dress B bare c l (r.1, bare r.2) = r.2 := by
  have h : ∃ l', (r.1, l') ∈ (B c l).support ∧ bare l' = bare r.2 := ⟨r.2, m, rfl⟩
  rw [dress, dif_pos h]
  exact congrArg Prod.snd (hush.back c l q r m _ h.choose_spec.1 rfl h.choose_spec.2)
theorem hide_quiet {c l} (q : Quiet c) {r : A c × κ} (m : r ∈ (B c l).support) (k : A c → Prog C A β) :
    hide B Quiet bare (.ask c k) l = hide B Quiet bare (k r.1) r.2 := by
  have e : (B c l).support_nonempty.some = r := by
    have := (B c l).support_nonempty.some_mem
    generalize (B c l).support_nonempty.some = y at this
    rwa [(hush.sure q m).1, PMF.mem_support_pure_iff] at this
  rw [hide, if_pos q, e]
theorem telling_loud {c} (q : ¬ Quiet c) (l : κ) : telling B c (bare l) = (B c l).map fun r => ((r.1, bare r.2), bare r.2) := by
  rw [telling, hush.loud c l q, PMF.map_comp]; rfl
theorem Goes.hide {p : Prog C A β} {l τ a l₁} (h : Goes B p l τ a l₁) :
    Goes (telling B) (hide B Quiet bare p l) (bare l) (Talk.up (Talk.seen Quiet bare τ)) (a, l₁) (bare l₁) := by
  induction h with
  | ret => exact .ret _ _
  | @ask c k l x l₂ τ b l₃ m _ ih =>
    by_cases q : Quiet c
    · rw [hide_quiet hush q m, seen_quiet q, ← (hush.sure q m).2]; exact ih
    · rw [More.hide, if_neg q, seen_loud q]
      refine .ask (by rw [telling_loud hush q, PMF.mem_support_map_iff]; exact ⟨_, m, rfl⟩) ?_
      rw [show dress B bare c l (x, bare l₂) = l₂ from dress_eq hush q m]
      exact ih
theorem Goes.of_hide {p : Prog C A β} {l τ y l₀} (h : Goes (telling B) (More.hide B Quiet bare p l) (bare l) τ y l₀) :
    ∃ τ', Goes B p l τ' y.1 y.2 ∧ τ = Talk.up (Talk.seen Quiet bare τ') ∧ l₀ = bare y.2 := by
  induction p generalizing l τ with
  | ret a => obtain ⟨rfl, rfl, rfl⟩ := goes_ret.1 h; exact ⟨[], .ret _ _, rfl, rfl⟩
  | draw => cases h
  | ask c k ih =>
    by_cases q : Quiet c
    · have m := (B c l).support_nonempty.some_mem
      rw [hide_quiet hush q m, ← (hush.sure q m).2] at h
      obtain ⟨τ', go, e⟩ := ih _ h
      exact ⟨_, .ask m go, by rwa [seen_quiet q]⟩
    · rw [More.hide, if_neg q] at h
      cases h with
      | ask m h =>
        rw [telling_loud hush q, PMF.mem_support_map_iff] at m
        obtain ⟨r, m, e⟩ := m
        cases e
        simp only [dress_eq hush q m] at h
        obtain ⟨τ', go, rfl, e⟩ := ih _ h
        exact ⟨_, .ask m go, by rw [seen_loud q]; rfl, e⟩
theorem avg_hide (p : Prog C A β) (l : κ) (F : (β × κ) × κ → ℝ≥0∞) :
    avg (lawWith (telling B) (hide B Quiet bare p l) (bare l)) F = avg (lawWith B p l) fun r => F (r, bare r.2) := by
  have same {γ : Type} {q : PMF γ} {Φ Ψ : γ → ℝ≥0∞} (h : ∀ a ∈ q.support, Φ a = Ψ a) : avg q Φ = avg q Ψ :=
    le_antisymm (avg_le_avg fun a m => (h a m).le) (avg_le_avg fun a m => (h a m).ge)
  induction p generalizing l with
  | ret a => rw [hide, lawWith, lawWith, avg_pure, avg_pure]
  | draw q k ih => rw [hide, lawWith, lawWith, avg_bind, avg_bind]; exact same fun b _ => ih b l
  | ask c k ih =>
    by_cases q : Quiet c
    · have m := (B c l).support_nonempty.some_mem
      generalize (B c l).support_nonempty.some = r at m
      rw [hide_quiet hush q m, ← (hush.sure q m).2, ih, lawWith, (hush.sure q m).1, PMF.pure_bind]
    · rw [hide, if_neg q, lawWith, lawWith, avg_bind, avg_bind, telling_loud hush q]
      refine (avg_map _ _ _).trans (same fun r m => ?_)
      simp only [Function.comp, dress_eq hush q m, ih]
end
theorem noDraw_hide {p : Prog C A β} (h : NoDraw p) (l : κ) : NoDraw (hide B Quiet bare p l) := by
  induction p generalizing l with
  | ret => trivial
  | draw => exact h.elim
  | ask c k ih =>
    rw [hide]
    split_ifs
    exacts [ih _ (h _) _, fun r => ih _ (h _) _]
variable (B Quiet bare) in
/-- The machine that keeps the host's state. -/
def hidden (M : Machine R A σ) : Machine R (Told' A κ) (σ × κ) :=
  fun x z => (fun r => (r.1.1, r.1.2, r.2)) <$> hide B Quiet bare (M x z.1) z.2
section
variable (hush : Hush B Quiet bare) {M : Machine R A σ}
include hush
theorem Runs.hide {z H z'} (h : Runs B M z H z') :
    Runs (telling B) (hidden B Quiet bare M) (z, bare z.2) (Story.up (Story.seen Quiet bare H)) (z', bare z'.2) := by
  induction h with
  | nil => exact .nil _
  | cons go _ ih => exact .cons ((go.hide hush).map _) ih
theorem Runs.of_hide {y H y'} (h : Runs (telling B) (hidden B Quiet bare M) y H y') (e : y.2 = bare y.1.2) :
    ∃ H', Runs B M y.1 H' y'.1 ∧ H = Story.up (Story.seen Quiet bare H') ∧ y'.2 = bare y'.1.2 := by
  induction h with
  | nil => exact ⟨[], .nil _, rfl, e⟩
  | @cons y x r τ s l H y' go _ ih =>
    obtain ⟨a, g₁, e'⟩ := goes_map.1 go
    clear go
    cases e'
    rw [e] at g₁
    obtain ⟨τ', g₂, rfl, rfl⟩ := g₁.of_hide hush
    obtain ⟨H', run, rfl, last⟩ := ih rfl
    exact ⟨_, .cons g₂ run, rfl, last⟩
theorem val_hide (fin : α → σ × κ → ℝ≥0∞) (p : Prog Q R α) (z : σ × κ) :
    val (beside (telling B) (hidden B Quiet bare M)) (fun a y => fin a y.1) p (z, bare z.2) = val (beside B M) fin p z := by
  induction p generalizing z with
  | ret a => rw [val_ret, val_ret]
  | draw q k ih => simp only [val_draw, ih]
  | ask x k ih =>
    rw [val_beside, val_beside, hidden, lawWith_map, avg_map, avg_hide hush]
    exact congrArg _ (funext fun r => ih _ (r.1.2, r.2))
end
/-- Two families of machines that draw nothing, up to a move that stop marks. It is enough to match each story of the left machine with a
story of the right one that shows the same, on draws of no less mass. K ties the draws, and the right side fixes the left draws. -/
theorem stories_seen (hush : Hush B Quiet bare) (law : PMF Ω) (L M : Ω → Machine R A σ) (fin fin' : α → σ × κ → ℝ≥0∞) (stop : Q → Prop)
    (z₀ : σ × κ) (K : Ω → Ω → σ × κ → Prop) (inj : ∀ ω₁ ω₂ ω' z', K ω₁ ω' z' → K ω₂ ω' z' → ω₁ = ω₂)
    (nodraw : ∀ ω x s, NoDraw (L ω x s))
    (early : ∀ ω H z a, Runs B (L ω) z₀ H z → (∀ e ∈ H, ¬ stop e.1) → fin a z = 0)
    (pair : ∀ ω H z x k, Runs B (L ω) z₀ H z → (∀ e ∈ H, ¬ stop e.1) → stop x → Hop.val (beside B (L ω)) fin (.ask x k) z ≠ 0 →
      ∃ ω' H' z', Runs B (M ω') z₀ H' z' ∧ Story.seen Quiet bare H' = Story.seen Quiet bare H ∧ K ω ω' z' ∧ law ω ≤ law ω' ∧
        Hop.val (beside B (L ω)) fin (.ask x k) z ≤ Hop.val (beside B (M ω')) fin' (.ask x k) z')
    (p : Prog Q R α) : avg law (fun ω => Hop.val (beside B (L ω)) fin p z₀) ≤ avg law fun ω => Hop.val (beside B (M ω)) fin' p z₀ := by
  have free {H : Story R A κ} (h : ∀ e ∈ Story.up (Story.seen Quiet bare H), ¬ stop e.1) : ∀ e ∈ H, ¬ stop e.1 := fun e he =>
    h _ (List.mem_map_of_mem (List.mem_map_of_mem he))
  simp only [← val_hide hush]
  refine stories (telling B) law (fun ω => hidden B Quiet bare (L ω)) (fun ω => hidden B Quiet bare (M ω)) _ _ stop _
    (fun ω' z' => if h : ∃ ω, K ω ω' z' then h.choose else ω') (fun ω x s => Hop.noDraw_map _ (noDraw_hide (nodraw ..) _))
    (fun ω H y a h fr => ?_) (fun ω H y x k h fr hs ne => ?_) p
  · obtain ⟨H', run, rfl, -⟩ := h.of_hide hush rfl
    exact early ω H' y.1 a run (free fr)
  obtain ⟨H', run, rfl, last⟩ := h.of_hide hush rfl
  obtain ⟨z, l⟩ := y
  obtain rfl : l = bare z.2 := last
  rw [val_hide hush] at ne ⊢
  obtain ⟨ω', H₂, z', run', e, tie, le, le'⟩ := pair ω H' z x k run (free fr) hs ne
  have r := run'.hide hush
  rw [e] at r
  have b : bare z'.2 = bare z.2 := r.last.trans h.last.symm
  have ex : ∃ ω, K ω ω' z' := ⟨ω, tie⟩
  refine ⟨ω', z', b ▸ r, by rw [dif_pos ex]; exact inj _ _ _ _ ex.choose_spec tie, le, ?_⟩
  show _ ≤ val _ _ _ (z', bare z.2)
  rwa [← b, val_hide hush]
end MoulinHelped.Adaptive.More
