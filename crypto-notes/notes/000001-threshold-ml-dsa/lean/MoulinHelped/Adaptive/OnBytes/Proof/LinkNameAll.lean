import MoulinHelped.Adaptive.OnBytes.Proof.LinkNameFall
/-! # The unseeded safe over the ideal ring is below level 2 -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Name
open Classical Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Name
open Shared.Gauss hiding Dig
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {s : Safe G} {ρ : Ring G} {t : HiddenStore G}
theorem input_source {z : StreamId} {y : String × List Bytes} (e : z.input = some y) : label y.1 ≠ label "source" := by
  obtain ⟨u, b, i, j⟩ := z
  cases u <;> cases b <;> cases e <;> dsimp only <;> exact label_ne (by decide) (by decide) (by decide)
variable {g : Log} (h : Sym s ρ t g.tried) {T : TL} {T' : TR} (u : Tabs s ρ t T T')
include h u
theorem step (x : SecretCall G) {F F'} (xt : Extra νR F') (w : ∀ b T b' T', Post k t g x b T b' T' → F (b, T) ≤ F' (b', T')) :
    avg (lazyT νL (left k x (s, ρ)) T) F ≤ avg (lazyT νR (level k 2 t x) T') F' := by
  have same {β : Type} {p : P β} {p' : Lv β} (a : Twins νL νR (Tabs s ρ t) p p') (f : β → x.Reply) (e : ∀ r, (g.note k t x r).tried = g.tried) :
      avg (lazyT νL ((f ·, s, ρ) <$> p) T) F ≤ avg (lazyT νR ((f ·, t) <$> p') T') F' :=
    (a.maps fun _ _ _ u => .inl ⟨rfl, (e _).symm ▸ h, u⟩) T T' F F' u w
  have echo : label "echo" ≠ label "pair" := label_ne (by decide) (by decide) (by decide)
  have pad : label "pad" ≠ label "pair" := label_ne (by decide) (by decide) (by decide)
  cases x with
  | ask f => rw [left_ask]; exact same (askT h f) id fun _ => rfl
  | hash y => exact same (pubT (f := .hash y) fun _ _ => nofun) List.ofFn fun _ => rfl
  | hedge y n =>
    rw [left_hedge, right_hedge, avg_lazy_pure, avg_lazy_pure]
    exact w _ _ _ _ (.inl ⟨rfl, { h with hedge := rfl }, u.same, u.nameNone, { u.know with }⟩)
  | source i =>
    rw [left_source, right_source, avg_lazy_pure, avg_lazy_pure]
    refine w _ _ _ _ (.inl ⟨rfl, { h with
      hedge := by simp only [HiddenStore.source, srcd, h.hedge], owner := rfl, pos := rfl, once := ⟨h.once.1, fun x m => ?_⟩
      last := fun _ => ⟨_, List.getLast?_concat .., rfl⟩ }, u.same, u.nameNone, { u.know with sources := snoc u.know.sources ⟨rfl, h.hedge, rfl, .nil⟩ }⟩)
    obtain ⟨y, my, c⟩ := h.once.2 x m
    exact ⟨y, by rw [Option.mem_def, srcd, List.getElem?_append_left (List.getElem?_eq_some_iff.1 my).1]; exact my, c⟩
  | nonce =>
    rw [left_nonce, right_nonce]
    exact ((show Twins νL νR (Tabs s ρ t) (fresh 64) (fresh 64) from (Twins.sample _).map List.ofFn).maps fun v T T' u =>
      .inl ⟨rfl, h.note (by decide) .., u.note h (by decide) rfl⟩) T T' F F' u w
  | seed => exact step_seed h u xt w
  | enc i => cases i; exacts [step_enc h u _ w, step_enc_key h u _ w]
  | pair i ct n x y => exact step_pair h u i ct n x y xt w
  | outside i ct y =>
    rw [left_outside, right_outside, kemAt_eq h, ← dec_eq h]
    exact ((readT _).maps fun v T T' u => .inl ⟨rfl, by rw [outside_tried]; exact h.try i ct, u.same, u.nameNone, { u.know with }⟩) T T' F F' u w
  | run n y => exact step_run h u n y xt w
  | tag n y =>
    rw [left_tag]
    exact ((pairT n echo _).maps fun m T T' u => .inl ⟨rfl, { h with }, u.same, u.nameNone, { u.know with }⟩) T T' F F' u w
  | check n y τ => rw [left_check]; exact same (pairT n echo _) (fun u => decide (τ = u.read 0 32)) fun _ => rfl
  | commitHash n key y =>
    rw [left_brief]; exact same (gT h n (by cases key <;> exact label_ne (by decide) (by decide) (by decide)) _) (·.read 0 192) fun _ => rfl
  | onlinePad n y c => rw [left_late]; exact same (pairT n pad _) (drawsOf c) fun _ => rfl
  | draws n z =>
    rw [left_draws]; unfold level; dsimp only
    cases e : z.input
    exacts [same (Twins.pure 0) id fun _ => rfl, same (gT h n (input_source e) _) (drawsOf z.2.1) fun _ => rfl]
  | dither n y r =>
    rw [left_dith]
    exact same (Twins.each fun j => gT h n (label_ne (by decide) (by decide) (by decide)) _) (fun v => ditherOf r (nth v)) fun _ => rfl
  | wide n =>
    rw [left_wide]
    exact same (Twins.each fun j => gT h n (label_ne (by decide) (by decide) (by decide)) _) MoulinHelped.wideOf fun _ => rfl
  | disclose n l =>
    rw [left_show]
    have a : Couples νL νR (Tabs s ρ t) (Post k t g (.disclose n l)) (pure (s.names.getD n [], s, ρ)) (pure (s.names.getD n [], t)) :=
      (Twins.pure ()).maps (f := fun _ => _) (f' := fun _ => _) fun _ _ _ u => .inl ⟨rfl, h, u⟩
    exact Couples.known_right (f := fun b => pure (b, t)) _ (nameK n) a T T' F F' u w
  | refused n z =>
    rcases z with z | ⟨y, c⟩
    · rw [left_marks]; unfold level; dsimp only
      cases e : z.input
      exacts [same (Twins.pure []) id fun _ => rfl, same (gT h n (input_source e) _) (·.refused (modulus z.2.1)) fun _ => rfl]
    · rw [left_marks']; exact same (pairT n pad _) (·.refused (modulus c)) fun _ => rfl
  | fall i a b => exact step_fall h u i a b w
end MoulinHelped.Adaptive.OnBytes.Linking.Name
namespace MoulinHelped.Adaptive.OnBytes.Linking
open Classical Function Shared.Games Common MoulinHelped.Linking.Name MoulinHelped.Adaptive.OnBytes.Linking.Name
theorem named : Named := fun G k C => by
  rw [chance_left]
  refine on_le_extra (fun σ T τ T' => Name.Sym σ.1 σ.2 τ.1 τ.2.tried ∧ Tabs σ.1 σ.2 τ.1 T T') (fun σ => ¬ Apart0 σ.2) (fun τ => τ.2.bad = true)
    (left_lost k) (fun a σ u => by simp only [u, decide_false, Bool.and_false]) (won k 2) (fun a τ u => by simp [Log.verdict, u]) (fun F F' w => ?_)
    (fun x σ T τ T' F F' u _ xt w => ?_) (fun a σ T τ T' u l => ?_) C
  · unfold first0 begin HiddenStore.first
    rw [avg_lazy_map, avg_lazy_map, avg_lazy_map, sample, sample, avg_lazy_draw, avg_lazy_draw]
    refine avg_le_avg fun x _ => ?_
    rw [lazyT_ret, lazyT_ret, avg_pure, avg_pure]
    exact w _ _ _ _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨.nil, nofun⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨.nil, nofun⟩,
      fun q => (lt_irrefl _ q).elim, .nil, rfl, by simp, nofun, rfl, nofun⟩,
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl, nofun, nofun, .nil, .nil, .nil⟩
  · unfold noted; rw [avg_lazy_map]
    refine Name.step u.1 u.2 x ⟨fun _ => xt.1 _, fun _ q b T => xt.2 _ q (b.1, b.2, τ.2.note k τ.1 x b.1) T⟩ fun b T b' T' p => w _ _ _ _ _ _ ?_
    exact p.imp (fun p => ⟨p.1, p.2⟩) id
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at l
    simp [Log.verdict, l.1, fine u.1]
end MoulinHelped.Adaptive.OnBytes.Linking
