import Cost.Proof.EachMore
import MoulinMajority.Counted.Proof.Programs.GameBKey
import MoulinMajority.Counted.Proof.Programs.GameKey
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

abbrev Found := ℕ × Option Pair
def Torn (l : List Found) : Prop := ∃ of, ¬ ∃ y, ∀ x ∈ l, x.1 = of → x.2 = some y
def tear (s : Prop × (ℕ → Option Pair)) (x : Found) : Prop × (ℕ → Option Pair) :=
  x.2.elim (True, s.2) fun y => (s.2 x.1).elim (s.1, update s.2 x.1 (some y)) fun y' => (s.1 ∨ ¬ y = y', s.2)
def Tracks (d : List Found) (s : Prop × (ℕ → Option Pair)) : Prop := (s.1 ↔ Torn d) ∧
  (¬ s.1 → ∀ of, (s.2 of).elim (∀ x ∈ d, x.1 ≠ of) fun y => (of, some y) ∈ d)
theorem Torn.more {d : List Found} (h : Torn d) (x) : Torn (d ++ [x]) :=
  let ⟨of, g⟩ := h; ⟨of, fun ⟨y, u⟩ => g ⟨y, fun z m => u z (by simp [m])⟩⟩
theorem Tracks.step {d s} (h : Tracks d s) (x : Found) : Tracks (d ++ [x]) (tear s x) := by
  obtain ⟨of, _ | y⟩ := x
  · exact ⟨⟨fun _ => ⟨of, fun ⟨y, u⟩ => by simpa using u (of, none) (by simp) rfl⟩, fun _ => trivial⟩, fun g => (g trivial).elim⟩
  by_cases e : s.1
  · have : (tear s (of, some y)).1 := by simp only [tear, Option.elim]; cases s.2 of <;> simp [e]
    exact ⟨⟨fun _ => (h.1.1 e).more _, fun _ => this⟩, fun g => (g this).elim⟩
  have g := h.2 e
  have whole : ∀ o, ∃ y, ∀ x ∈ d, x.1 = o → x.2 = some y := fun o => by_contra fun n => e (h.1.2 ⟨o, n⟩)
  have g₀ := g of
  simp only [Tracks, tear, Option.elim_some]
  cases e' : s.2 of with
  | none =>
    rw [e'] at g₀
    refine ⟨⟨fun u => (e u).elim, fun ⟨o, u⟩ => (u ?_).elim⟩, fun _ o => ?_⟩
    · by_cases q : o = of
      · exact ⟨y, fun x m r => by rcases List.mem_append.1 m with m | m; exacts [(g₀ x m (r.trans q)).elim, by simp_all]⟩
      · obtain ⟨z, hz⟩ := whole o
        exact ⟨z, fun x m r => by rcases List.mem_append.1 m with m | m; exacts [hz x m r, by simp_all]⟩
    · by_cases q : o = of
      · subst q; simp
      · have := g o
        simp only [Option.elim_none, update_of_ne q]
        revert this; cases s.2 o <;> simp +contextual [or_imp, Ne.symm q]
  | some y' =>
    rw [e'] at g₀
    refine ⟨⟨fun u => ⟨of, fun ⟨z, hz⟩ => u.elim e fun n => n ?_⟩, fun ⟨o, u⟩ => .inr fun q => u ?_⟩, fun _ o => ?_⟩
    · exact Option.some.inj ((hz (of, some y) (by simp) rfl).trans (hz (of, some y') (List.mem_append_left _ g₀) rfl).symm)
    · obtain ⟨z, hz⟩ := whole o
      refine ⟨z, fun x m r => ?_⟩
      rcases List.mem_append.1 m with m | m
      · exact hz x m r
      · obtain rfl := List.mem_singleton.1 m
        exact q ▸ hz (of, some y') g₀ r
    · have := g o
      simp only [Option.elim_some]
      revert this; cases e₂ : s.2 o
      · refine fun u x m => ?_
        rcases List.mem_append.1 m with m | m
        · exact u x m
        · obtain rfl := List.mem_singleton.1 m
          rintro rfl; rw [e'] at e₂; cases e₂
      · exact List.mem_append_left _
theorem tracks (l : List Found) : Tracks l (l.foldl tear (False, fun _ => none)) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨⟨False.elim, fun ⟨_, h⟩ => h ⟨0, by simp⟩⟩, fun _ _ => by simp⟩
  | append_singleton l x ih => rw [List.foldl_append]; exact ih.step x
abbrev found : _root_.Cost.Rep Found := _root_.Cost.both cnt (maybe (sized (2 ^ 18)))
abbrev torn : _root_.Cost.Rep (Prop × (ℕ → Option Pair)) := _root_.Cost.both (sized 2) (table (maybe (sized (2 ^ 18))))
theorem tear_made : Made (2 ^ 8) fun g => ∀ E (z : Held (_root_.Cost.both torn found)), Ev E z.w (tear z.a.1 z.a.2) torn g (2 ^ 20) :=
  ⟨_, fun E z => by
    have f₁ : Ev E z.w z.a.1 torn _ _ := inferInstance
    have f₂ : Ev E z.w z.a.2 found _ _ := inferInstance
    have f₃ : Ev E z.w z.a.1.1 (sized 2) _ _ := inferInstance
    have f₄ : Ev E z.w z.a.1.2 (table _) _ _ := inferInstance
    have f₅ : Ev E z.w z.a.2.1 cnt _ _ := inferInstance
    have e := Ev.caseOption (fun o : Option Pair => o.elim (True, z.a.1.2) fun y => (z.a.1.2 z.a.2.1).elim
        (z.a.1.1, update z.a.1.2 z.a.2.1 (some y)) fun y' => (z.a.1.1 ∨ ¬ y = y', z.a.1.2)) (r' := torn) (ev z.a.2.2)
      (ev_pair (ev_true trivial) f₄) fun y => Ev.caseOption (fun o : Option Pair => o.elim
        (z.a.1.1, update z.a.1.2 z.a.2.1 (some y.a)) fun y' => (z.a.1.1 ∨ ¬ y.a = y', z.a.1.2)) (table.get f₄ f₅).inRound
        (ev_pair f₃.inRound (table.put f₄.inRound f₅.inRound (ev_snd y.ok).some (update_self ..) fun _ e => update_of_ne e ..)) fun y' =>
          have g₁ := f₃.inRound (s := y.w).inRound (s := y'.w)
          ev_pair (ev (z.a.1.1 ∨ ¬ y.a = y'.a)) f₄.inRound.inRound
    exact e.le (by omega), Sized.out.trans (by decide +kernel)⟩

theorem broken_made : Made (2 ^ 22) fun c => ∀ E β π [Lends E G k β π] δ f n (s : State G) u ws, n < 2 ^ 299 →
    state β n s ws → _root_.Cost.Ex E δ (oraPort β f) (pair u ws) (broken' () s) (sized 2) c (2 ^ 20 + n * (202 * 2 ^ 38 + 515 * π + f)) := by
  apply Exists.intro; refine ⟨fun E β π L δ f n s u ws hn hs => ?_, ?_⟩
  · have : Has (state β n) s ws := ⟨hs⟩
    let ρ : _root_.Cost.Rep (KeyInfo × Mat) := fun x w => _root_.Cost.both record matrix x w ∧ (G.members x.1.committee).Nonempty
    have f₁ (z : Held (reported (G := G))) : _root_.Cost.Ex E δ (oraPort β f) (pair (pair u ws) z.w) ((z.a.2, ·) <$> call (Ora.a z.a.2.rho)) ρ _ _ :=
      have g : Ev E (pair (pair u ws) z.w) z.a.2 record (.comp .snd .snd) 3 := ⟨_, _, rfl, z.ok.1.2, le_rfl⟩
      exMap' (ex_matrix' (ev_recRho g)) fun A => (ev_pair g.inRound (ev_snd A.ok)).as fun _ p => ⟨p, z.ok.2⟩
    have f₂ : _root_.Cost.Ex E δ (oraPort β f) (pair u ws) (s.reports.mapM fun x => (x.2, ·) <$> call (Ora.a x.2.rho)) (many ρ n) _ _ :=
      Ex.mapM (s := fun _ => ρ) (s' := fun _ => many ρ n) (h := ev s.reports) (h' := f₁)
    have f₃ (l : Held (many ρ n)) : Ev E (pair (pair u ws) l.w) (decide (∃ of, ¬ ∃ y, ∀ x ∈ l.a, x.1.keyNo = of → Newest s x.2 x.1 y)) (sized 2) _ _ :=
      have g₁ (x : Held ρ) : Ev E (pair (pair (pair u ws) l.w) x.w) (x.a.1.keyNo, keyFound s x.a.2 x.a.1) found _ _ :=
        have a : Ev E (pair (pair (pair u ws) l.w) x.w) x.a.1 record (.comp .fst .snd) 3 := ⟨_, _, rfl, x.ok.1.1, le_rfl⟩
        have b : Ev E (pair (pair (pair u ws) l.w) x.w) x.a.2 mat (.comp .snd .snd) 3 := ⟨_, _, rfl, matrix_mat x.ok.1.2, le_rfl⟩
        ev_pair (ev_recOf a) (use3 (ev s.stored) a b fun _ _ _ p p' p'' => (keyFound_made k).spec E β π s _ _ _ _ _ p p' x.ok.2 p'')
      have g₂ := (ev_snd (E := E) (v := pair u ws) l.ok).revMap (f := fun x => (x.1.keyNo, keyFound s x.2 x.1)) g₁
      have g₃ := g₂.foldl (f := tear) (x := (False, fun _ => none)) torn (c' := .num 0) (m' := 1)
        ⟨_, _, rfl, ⟨⟨by simp [code, Val.fst], by decide⟩, fun _ => get_zero _⟩, le_rfl⟩ fun z => (ev_snd z.ok).once (f := fun z => tear z.1 z.2) (tear_made.spec E)
      have g₄ : Ev E (pair (pair u ws) l.w) _ (sized 2) (.comp .fst _) _ := g₃.comp fun _ p => ⟨_, 1, rfl, p.1, le_rfl⟩
      ev_decide (g₄.test ((tracks _).1.trans (exists_congr fun of => not_congr (exists_congr fun y => by
        simp only [List.mem_reverse, List.forall_mem_map]
        exact forall₂_congr fun x m => imp_congr_right fun _ => keyFound_eq (let ⟨_, p⟩ := many_mem l.ok x m; p.2)))))
    have f₄ := Ex.bind (k := fun l => pure (decide (∃ of, ¬ ∃ y, ∀ x ∈ l, x.1.keyNo = of → Newest s x.2 x.1 y))) (f := fun _ => sized 2)
      (r' := sized 2) (h := f₂) (h' := fun l => Ex.pure (h := f₃ l))
    refine f₄.mono (fun _ _ => id) ?_
    have := Nat.size_le.2 hn
    generalize n.size = j at *
    nlinarith [Nat.mul_le_mul_left n this]
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs
