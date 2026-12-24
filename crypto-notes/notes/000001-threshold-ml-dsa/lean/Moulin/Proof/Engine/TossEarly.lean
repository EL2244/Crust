import Moulin.Proof.Engine.TossEarlyToss
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine
open Classical Finset Function
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {ρ : Rules G} {s : Crs G} {w : World G}
  {cs : List (ℕ × Points G × Coin)} {o : Lot ρ → Option (Val G)} {H : Bytes → Out} {U : Upper F} {μ : Mode F}
  {c : ℕ} {a : Run G} {y : Halt G (Option (Kept G))}

theorem Early.fours_after : (w.after μ c a y).2.fours = w.fours := by
  rcases y with (_ | _) | ⟨m, k⟩
  · rfl
  · simp only [World.after]; split <;> rfl
  · rfl
theorem Early.tags_after : ∃ l, (w.after μ c a y).2.tags = l ++ w.tags ∧ ∀ τ ∈ l, τ.echo = .final ∧ τ.coin = none ∨
    ∃ m k, y = .inr (m, k) ∧ m.echo = some τ.echo ∧ τ.party = a.party ∧ τ.dg = a.dg ∧ τ.coin = m.coin := by
  rcases y with (_ | _) | ⟨m, k⟩
  · exact ⟨[], rfl, nofun⟩
  · simp only [World.after]; split
    · exact ⟨[], rfl, nofun⟩
    · exact ⟨[_], rfl, fun τ hτ => by cases List.mem_singleton.1 hτ; exact .inl ⟨rfl, rfl⟩⟩
  · refine ⟨_, rfl, fun τ hτ => .inr ⟨m, k, rfl, ?_⟩⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hτ
    exact ⟨(Option.mem_filter_iff.1 (Option.mem_toList.1 he)).1, rfl, rfl, rfl⟩
theorem Early.seen_recoin (v : Coins G) : (w.after μ c a (recoin v y)).1 = (w.after μ c a y).1 := by
  rcases y with (_ | _) | ⟨m, k⟩ <;> rfl
theorem Early.bare_recoin (v : Coins G) : (w.after μ c a (recoin v y)).2.bare = (w.after μ c a y).2.bare := by
  rcases y with (_ | _) | ⟨m, k⟩
  · rfl
  · rfl
  · simp only [World.after, recoin, World.bare, List.map_append, List.map_map, Function.comp_def]
theorem Drawn.after {w₁ : World G} (h : Drawn F ρ s w cs o) (ht : w₁.tags = w.tags) (hf : w₁.fours = w.fours)
    (hR : Reach ρ s (real (F := F) ρ s) (w₁.after μ c a y).2) {old n left p} (hs : Shaped old n left p) (hn : Next p y)
    (hno : ∀ m k, y = .inr (m, k) → a.Leads → ∀ e ∈ m.echo, ¬ e.Tossed) : Drawn F ρ s (w₁.after μ c a y).2 cs o := by
  obtain ⟨l, hl, hτ⟩ := Early.tags_after (w := w₁) (μ := μ) (c := c) (a := a) (y := y)
  refine h.keep hR (Early.fours_after.trans hf) (fun τ h' => by rw [hl, ht]; exact List.mem_append_right _ h') fun τ h' => ?_
  rw [hl, ht] at h'
  refine (List.mem_append.1 h').symm.imp id fun h' => ?_
  rcases hτ τ h' with ⟨h1, h2⟩ | ⟨m, k, rfl, h1, h2, h3, h4⟩
  · exact ⟨fun _ => h2, fun h' => by rw [h1] at h'; rcases h'.2 with h' | h' | h' <;> cases h'⟩
  · obtain ⟨-, -, -, -, h5⟩ := hs.next hn
    refine ⟨fun h6 => h4.trans (Option.not_isSome_iff_eq_none.1 fun h7 => ?_), fun h6 => ?_⟩
    · obtain ⟨-, e, he, h8⟩ := h5.1 h7
      cases h1.symm.trans he; exact h6 h8
    · exact hno m k rfl (by rw [Run.Leads, ← h2, ← h3]; exact h6.1) _ h1 h6.2
theorem Drawn.replied (h : Drawn F ρ s w cs o) {e k r held off g} (ha : w.runs[c]? = some a) (hw : a.wait = some (e, k))
    (hr : w.Admits c a e r) (h4 : if e = some .four then w.Fourth a.dg g w else g = 0 ∧ w = w)
    (hn : Next (k (w.got (real (F := F) ρ s) a e r held off g)).run y) (Γ : Lots ρ → World G → ℝ≥0∞) (Δ : World G → ℝ≥0∞)
    (hg : ∀ w' o', Drawn F ρ s w' cs o' → mean (unif (Lots ρ)) (fun T => Γ (onto o' T) w'.bare) ≤ Δ w') :
    let after (y) := (w.after (real (F := F) ρ s) c (w.heard (real (F := F) ρ s) a e r off) y).2
    mean (unif (Lots ρ)) (fun T => Γ (onto o T) (after y).bare) ≤
      mean (unif (Coins G)) fun v => Δ (after (recoin v y)) := by
  intro after
  have hT := h.reach.tidy
  obtain ⟨left, -, hW, -⟩ := hT.waits a (List.mem_of_getElem? ha) e k hw
  have hs := hW.steps (w.got (real (F := F) ρ s) a e r held off g)
  have hR (v) : Reach ρ s (real (F := F) ρ s) (after (recoin v y)) :=
    h.reach.step (.reply ha hw hr h4 (hs.1.next_recoin hn v))
  have hb (v) : (after (recoin v y)).bare = (after y).bare := Early.bare_recoin v
  by_cases hy : ∃ m k', y = .inr (m, k') ∧ a.Leads ∧ ∃ e' ∈ m.echo, e'.Tossed
  · obtain ⟨m, k', rfl, hl, e', he, ht⟩ := hy
    have hk := hT.lot_new ha hw hr hn hl he ht
    have ho : a.party ∈ a.dg.1.old := (mem_sdiff.1 (mem_of_head_honest hl)).1
    obtain ⟨-, -, -, -, h5⟩ := hs.next hn
    obtain ⟨v₀, hv₀⟩ := Option.isSome_iff_exists.1 (h5.2 ⟨ho, e', he, ht⟩)
    have hse : a.party ∈ e'.senders a.dg.1 := by
      rcases ht with rfl | rfl | rfl
      exacts [mem_union_left _ ho, ho, ho]
    rw [Early.mean_onto o (h.unborn ht hk) fun T => Γ T (after (.inr (m, k'))).bare, mean_flat_prod]
    refine mean_mono _ fun v _ => mean_le _ fun z _ => ?_
    rw [← hb v]
    refine hg _ _ (h.birth (τ₀ := ⟨a.party, e', (a.dg.1, r :: a.dg.2), m.dealing, some v⟩) (v := (v, z)) (hR v) Early.fours_after ?_
      hl ht rfl hk)
    have he : m.echo = some e' := he
    simp only [after, World.after, recoin, World.heard, he, hv₀, Option.filter_some, hse, decide_true, if_true,
      Option.toList_some, List.map_cons, List.map_nil, Option.map_some, List.singleton_append]
  · refine le_mean _ fun v _ => ?_
    rw [← hb v]
    refine hg _ _ (h.after rfl rfl (hR v) hs (hs.1.next_recoin hn v) fun m k' hm hl e' he ht => hy ?_)
    rcases y with (_ | _) | ⟨m₀, k₀⟩ <;> cases hm
    exact ⟨m₀, _, rfl, hl, e', he, ht⟩

variable (w) in
def World.Ready (x : Move F) : Prop := ∀ d, w.aim x = some (.four, d) → w.Held .four d → (w.fours.lookup d.near).isSome
theorem Drawn.ideal_eq (hG : G.Ok) (h : Drawn F ρ s w cs o) {x : Move F} (hx : w.Ready x) (T : Lots ρ) :
    ideal ρ s (parts (onto o T)) x w.bare = clean ρ s x w := by
  refine ideal_eq_clean hG h.reach.tidy _ (fun ⟨e, d⟩ hy hh => ⟨fun h4 => ?_, fun ht => ?_⟩) fun e d _ he => h.coin_quiet he
  · cases h4
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (hx d hy hh)
    obtain ⟨-, v, hv, rfl⟩ := h.fours d g hg
    rw [hg, onto, hv]; rfl
  · obtain ⟨v, hv, hc⟩ := h.coin hh ht
    rw [hc, onto, hv]; rfl
theorem Drawn.moved {x : Move F} {w' : World G} (h : Drawn F ρ s w cs o) (hx : w.Ready x)
    (hn : ¬ ∃ c r held off a e k, x = .reply c r held off ∧ w.runs[c]? = some a ∧ a.wait = some (e, k) ∧ w.Admits c a e r)
    (hm : Moves ρ s (real ρ s) x w w') : Drawn F ρ s w' cs o := by
  have hR := h.reach.step hm
  cases hm with
  | stay => exact h
  | start h1 _ h2 =>
    refine h.after rfl rfl hR (shaped_steps ρ s _ _ (hR.ok _ h1.1) (mem_sdiff.1 h1.2.1).1) h2 fun m k hy _ e he _ => ?_
    subst hy
    obtain ⟨_, -, hW, -⟩ := (shaped_steps (F := F) ρ s _ _ (hR.ok _ h1.1) (mem_sdiff.1 h1.2.1).1).next h2
    exact absurd ((hW.late e he).2 fun h' => absurd (hW.one.1 (h' ▸ he)) nofun) nofun
  | reply h1 h2 h3 => exact absurd ⟨_, _, _, _, _, _, _, rfl, h1, h2, h3⟩ hn
  | refuse | audit | pass => exact h.keep hR rfl (fun _ => id) fun _ => .inl
  | four h0 h1 _ h3 =>
    rcases h3 with ⟨-, rfl⟩ | ⟨h3, -⟩
    · exact h
    · exact absurd (hx _ rfl ⟨nofun, h0, h1⟩) (by rw [h3]; nofun)
theorem Early.calls_of_map {Q' β γ : Type} {R : Q' → Type} {f : β → γ} {p : Coin.Prog Q' R β} {mark n} (h : (f <$> p).Calls mark n) :
    p.Calls mark n := by
  induction p generalizing n with
  | ret => trivial
  | coin _ _ ih => exact fun i => ih i (h i)
  | ask _ _ ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
section
variable {base coins takes lay} (hG : G.Ok) (hU : IdealRules H U base coins takes lay) {x : Move F}
  (g₁ : Lots ρ → x.Reply → World G → U.σ → ℝ≥0∞) (g₂ : x.Reply → World G → U.σ → ℝ≥0∞)
  (hg : ∀ r w cs o u, Drawn F ρ s w cs o →
    mean (unif (Lots ρ)) (fun T => g₁ (onto o T) r w.bare u) ≤ g₂ r w (coins u cs))
include hG hU hg
theorem Drawn.step_ready (h : Drawn F ρ s w cs o) (hx : w.Ready x) (u : U.σ) :
    mean (unif (Lots ρ)) (fun T => mean (lawU H U (ideal ρ s (parts (onto o T)) x w.bare) u)
      fun r => g₁ (onto o T) r.1.1 r.1.2 r.2) ≤
    mean (lawU H U (answer ρ s (real ρ s) x w) (coins u cs)) fun r => g₂ r.1.1 r.1.2 r.2 := by
  have hc : Calm (answer ρ s (real ρ s) x w) :=
    Early.calls_of_map (h.ideal_eq hG hx (fun _ => ((0, 0, 1, 0), 0)) ▸ calm_ideal _ : Calm (clean ρ s x w))
  have h1 (T) : mean (lawU H U (ideal ρ s (parts (onto o T)) x w.bare) u) (fun r => g₁ (onto o T) r.1.1 r.1.2 r.2) =
      mean (lawU H U (answer ρ s (real ρ s) x w) u) fun r => g₁ (onto o T) r.1.1 r.1.2.bare r.2 := by
    rw [h.ideal_eq hG hx, clean, lawU_map, mean_map]
  rw [funext h1, hc.lawU hU, mean_map, mean_comm]
  by_cases hn : ∃ c r held off a e k,
      x = .reply c r held off ∧ w.runs[c]? = some a ∧ a.wait = some (e, k) ∧ w.Admits c a e r
  · obtain ⟨c, r, held, off, a, e, k, rfl, ha, hw, hr⟩ := hn
    have hT := h.reach.tidy
    obtain ⟨g, h4, h5⟩ : ∃ g, (if e = some .four then w.Fourth a.dg g w else g = 0 ∧ w = w) ∧
        w.fourFor (real (F := F) ρ s) e a.dg = pure (g, w) := by
      by_cases he : e = some .four
      · subst he
        obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (hx _ (Early.aim_four ha hw)
          (hT.held hG (List.mem_of_getElem? ha) hw (.inl rfl) (hr.2 _ rfl)))
        exact ⟨g, by rw [if_pos rfl]; exact .inl ⟨hg, rfl⟩, by rw [World.fourFor, if_pos rfl, World.four, hg]⟩
      · exact ⟨0, by rw [if_neg he]; exact ⟨rfl, rfl⟩, by rw [World.fourFor, if_neg he]⟩
    obtain ⟨left, -, hW, -⟩ := hT.waits a (List.mem_of_getElem? ha) e k hw
    rw [answer_reply ρ s _ r held off ha hw, if_pos hr, h5, pure_bind, settle_eq, lawU_map, mean_map, mean_map]
    refine le_of_le_of_eq (mean_mono _ fun y hy => ?_) ((hW.steps _).1.mean_recoin H U _ u _).symm
    let z := (w.after (real (F := F) ρ s) c (w.heard (real (F := F) ρ s) a e r off) y.1).1
    have := h.replied ha hw hr h4 (next_of_leaf (leaf_of_lawU H U hy)) (fun T w' => g₁ T z w' y.2)
      (fun w' => g₂ z w' (coins y.2 cs)) fun w' o' h' => hg z w' cs o' y.2 h'
    simpa only [Early.seen_recoin] using this
  · exact mean_mono _ fun r hr => hg _ _ _ _ _ (h.moved hx hn (moves_of_law hr))
theorem Drawn.step (h : Drawn F ρ s w cs o) (u : U.σ) :
    mean (unif (Lots ρ)) (fun T => mean (lawU H U (ideal ρ s (parts (onto o T)) x w.bare) u)
      fun r => g₁ (onto o T) r.1.1 r.1.2 r.2) ≤
    mean (lawU H U (answer ρ s (real ρ s) x w) (coins u cs)) fun r => g₂ r.1.1 r.1.2 r.2 := by
  by_cases hx : w.Ready x
  · exact h.step_ready hG hU g₁ g₂ hg hx u
  obtain ⟨d, hd⟩ := not_forall.1 hx
  obtain ⟨ha, hd⟩ := Classical.not_imp.1 hd
  obtain ⟨hh, hn⟩ := Classical.not_imp.1 hd
  replace hn := Option.not_isSome_iff_eq_none.1 hn
  rw [h.mean_toss hG hU ha hh hn, Early.mean_onto o (h.unborn_four hG hh hn) fun T =>
    mean (lawU H U (ideal ρ s (parts T) x w.bare) u) fun r => g₁ T r.1.1 r.1.2 r.2, mean_flat_prod]
  refine mean_le _ fun v _ => mean_mono _ fun z _ => ?_
  refine (h.four hG hh hn (v, z) _).step_ready hG hU g₁ g₂ hg (fun d' ha' _ => ?_) u
  cases ha.symm.trans ha'
  rw [Early.lookup_withFour, if_pos rfl]; rfl
end

theorem Drawn.gain_le {base coins takes lay} (hG : G.Ok) (hU : IdealRules H U base coins takes lay) {pay : α → U.σ → ℝ≥0∞}
    (hp : ∀ f u c, pay f (coins u c) = pay f u) (A : Prog (Move F) Move.Reply α) (h : Drawn F ρ s w cs o) (u : U.σ) :
    mean (unif (Lots ρ)) (fun T => gain H U (ideal ρ s (parts (onto o T))) pay A w.bare u) ≤
      gain H U (answer ρ s (real ρ s)) pay A w (coins u cs) := by
  induction A generalizing w cs o u with
  | ret f => rw [funext fun T => gain_ret H U _ pay _ u f, mean_const, gain_ret, hp]
  | draw p k ih =>
    rw [funext fun T => gain_draw H U _ pay _ u p k, mean_comm, gain_draw]
    exact mean_mono _ fun i _ => ih i h u
  | ask x k ih =>
    rw [funext fun T => gain_ask H U _ pay _ u x k, gain_ask]
    exact h.step hG hU (fun T r w u => gain H U (ideal ρ s (parts T)) pay (k r) w u) _ (fun r _ _ _ u h' => ih r h' u) u
theorem early : Early := fun _ F _ _ ρ s _ _ _ _ _ _ A u hG hρ hU hp h0 => by
  have := (drawn_empty (F := F) (s := s) hρ).gain_le hG hU hp A u
  rwa [← h0, (hU.set u []).2.2.1] at this
end Moulin.Engine
