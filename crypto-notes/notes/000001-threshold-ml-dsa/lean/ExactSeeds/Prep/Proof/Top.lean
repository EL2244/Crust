import ExactSeeds.Prep.Proof.RealTop
import ExactSeeds.Prep.Proof.Computed
import ExactSeeds.Prep.Proof.Matching
import SeedEngine.Main
import SeedEngine.Plain.Main
/-! # The engine on the programs of a design realizes the preparation -/
noncomputable section
namespace ExactSeeds.Prep.Proof
open Classical Common Design
open SeedEngine.Setting (real idealBy conditioned sampler)

section
variable {N : ℕ} {D : Design N} {π : D.Picker} {X : D.setting.Profile}
theorem profile_ok (rules : Matched) (hD : D.Ok) (h : π.Serves X) : X.Ok π.matching := ⟨fun x z e => by
  obtain ⟨a, b, s, t⟩ := h.2.2.2 x z e
  obtain ⟨y, get⟩ := Option.ne_none_iff_exists'.1 b
  have p := (π.ok _ _ get).2
  refine ⟨?_, a⟩
  rw [Picker.matching, get, ← p]
  exact rules N D hD X y (p ▸ s) (p ▸ t), h.1, h.2.1, h.2.2.1⟩
theorem batch_sound (hD : D.Ok) : D.batch.Sound :=
  ⟨ExactSeeds.Proof.forms.1, ExactSeeds.Proof.forms.2.2.1 _ hD.most.1 hD.most.2.1, hD.cover⟩
/-- Under each draw, the world over the preparation is the ideal world of the engine. -/
theorem world_eq (h : D.Sound) (hD : D.Ok) (hX : π.Serves X) (d) {α : Type} (E : Prog _ _ α) :
    (π.world h X d).law E = (idealBy X π.matching d).law E := by
  rw [Picker.world, ← Env.law_serve, ← realizes _ X _ N _ _ _ _ D.A hD.setting (profile_ok matched hD hX) (batch_sound hD) rfl
    (fun x z e => computed N D h π hD X _ (hX.2.2.2 x z e).2.1 (hX.2.2.2 x z e).2.2.1), Env.law_serve]
  rfl
theorem tools_fit (y : D.Order) : (tools (program y)).Fit (program y) (layout y) where
  src a m := Prod.ext rfl (funext fun p => ite_congr rfl (fun _ => rfl) fun c => if_neg c)
  mask a m p c := if_pos c
  base a m := ⟨Prod.ext rfl (funext fun p => ite_congr rfl (fun _ => rfl) fun c => (if_neg c).trans (if_neg c)),
    fun p c _ => if_pos c⟩
end

theorem realized_of (rules : Matched) (values : Computed) (exact : Prep.Realizes) (engine : SeedEngine.Realizes) : Realized :=
  fun N D h π hD X two used rowed req k one small α E c bound => by
  have ok : X.Ok π.matching := profile_ok rules hD ⟨two, used, rowed, req⟩
  rw [← Env.law_serve, ← exact _ X _ N _ _ _ _ D.A hD.setting ok (batch_sound hD) rfl
    (fun x z e => values N D h π hD X _ (req x z e).2.1 (req x z e).2.2.1), Env.law_serve]
  exact engine _ hD.setting X _ ok k 1 one small (.inl rfl) α E c bound
theorem realized : Realized := realized_of matched computed realizes SeedEngine.realizes
theorem sampled : Sampled := fun N D h π hD X hX k one small α E c bound => by
  rw [world_eq h hD hX]
  refine SeedEngine.realizesSampled _ hD.setting X _ (profile_ok matched hD hX) tools (fun x z e _ => ?_) k 1 one small (.inl rfl)
    α E c bound
  obtain ⟨y, get⟩ := Option.ne_none_iff_exists'.1 (hX.2.2.2 x z e).2.1
  have p := (π.ok _ _ get).2
  refine ⟨layout y, gap y, p ▸ Rules.plain y hD.times, p ▸ tools_fit y, ?_⟩
  rw [Picker.matching, get, ← p]
  rfl
theorem atSize : AtSize := fun N D h π hD X hX l s r α E c bound cap d hd => by
  rcases hd with rfl | rfl
  · rw [world_eq h hD hX, SeedEngine.sameWorld]
    exact SeedEngine.atSizePaired _ hD.setting X _ (profile_ok matched hD hX) l s r α E c bound cap
  · exact (sampled N D h π hD X hX (SeedEngine.q ^ 11) (Nat.one_le_pow _ _ (by decide)) (SeedEngine.Proof.least_paired s r)
      α E c bound).trans_lt (SeedEngine.Proof.whole_paired s (SeedEngine.Proof.rings_mono hX.2.2.1 r) cap)
theorem carriedMade : Carried := fun _ _ _ _ _ _ _ _ _ _ _ _ fits reads outs => by
  obtain ⟨u, hu, tag⟩ := outs _ _ (fits.2.2.2.2.1 _ _ _ reads)
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hu
  exact Option.some.inj tag ▸ (Option.ite_none_right_eq_some.1 hw).1
theorem pages : Pages := fun _ _ _ _ _ K L A s rid R => opens_law K L A s rid R
end ExactSeeds.Prep.Proof
