import SeedEngine.Proof.Game.SwapTools
/-! Maps that are one to one on a class, and the laws of shown values. -/
noncomputable section
namespace SeedEngine.Proof.Game.Swap
open Common Finset Function Classical Setting
open scoped ENNReal
open Pingo.Engine.Proof
variable {Ω A D I : Type} {V : I → Type}

/-- On the class `K`, the values of `f` at the places `J` are one to one with the argument. -/
structure OneOne (K : A → Prop) (J : I → Prop) (f : A → ∀ i, V i) : Prop where
  inj : ∀ a a', K a → K a' → (∀ i, J i → f a i = f a' i) → a = a'
  surj : ∀ m : ∀ i, V i, ∃ a, K a ∧ ∀ i, J i → f a i = m i

/-- One coordinate of a hidden value. -/
structure Lens (Ω A : Type) where
  get : Ω → A
  set : Ω → A → Ω
  get_set : ∀ ω a, get (set ω a) = a
  set_get : ∀ ω, set ω (get ω) = ω
  set_set : ∀ ω a b, set (set ω a) b = set ω b

/-- The whole value. -/
def Lens.whole (A : Type) : Lens A A := ⟨id, fun _ a => a, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- The entries at the places `S`, and zero elsewhere. -/
def cutTo [∀ i, Zero (V i)] (S : I → Prop) (m : ∀ i, V i) : ∀ i, V i := fun i => if S i then m i else 0

variable [Fintype I] [∀ i, Fintype (V i)] {K : A → Prop} {J : I → Prop}

theorem OneOne.of_inj [Fintype A] {f g : A → ∀ i, V i} (h : OneOne K J f)
    (inj : ∀ a a', K a → K a' → (∀ i, J i → g a i = g a' i) → a = a') : OneOne K J g := by
  refine ⟨inj, fun m => ?_⟩
  let cut (f : A → ∀ i, V i) (a : {a // K a}) (i : {i // J i}) : V i := f a i
  have hf : Bijective (cut f) := by
    refine ⟨fun a a' e => Subtype.ext (h.inj _ _ a.2 a'.2 fun i hi => congrFun e ⟨i, hi⟩), fun n => ?_⟩
    obtain ⟨a, ha, e⟩ := h.surj fun i => if k : J i then n ⟨i, k⟩ else m i
    exact ⟨⟨a, ha⟩, funext fun i => (e i i.2).trans (dif_pos i.2)⟩
  have hg : Injective (cut g) := fun a a' e => Subtype.ext (inj _ _ a.2 a'.2 fun i hi => congrFun e ⟨i, hi⟩)
  obtain ⟨a, e⟩ := (Finite.injective_iff_surjective_of_equiv (Equiv.ofBijective _ hf)).1 hg fun i => m i
  exact ⟨a, a.2, fun i hi => congrFun e ⟨i, hi⟩⟩

variable [Fintype Ω] [Nonempty Ω]

/-- Values at places that no test reads are uniform. -/
theorem OneOne.law [∀ i, AddCommGroup (V i)] {f : A → ∀ i, V i} (h : OneOne K J f) (e : Lens Ω A) {L : Ω → Prop}
    (ne : ∃ ω, L ω) (hK : ∀ ω, L ω → K (e.get ω)) {S : I → Prop} (hS : ∀ i, S i → J i)
    (keeps : ∀ ω a, L ω → K a → (∀ i, J i → ¬ S i → f a i = f (e.get ω) i) → L (e.set ω a)) :
    (among L).map (fun ω => cutTo S (f (e.get ω))) = (unif (∀ i, V i)).map (cutTo S) := by
  choose pre hpre using h.surj
  let sh (δ : ∀ i, V i) (a : A) : A := if K a then pre fun i => if S i then δ i - f a i else f a i else a
  have k1 (δ a) (ha : K a) : K (sh δ a) := by simp only [sh, if_pos ha]; exact (hpre _).1
  have k2 (δ a) (ha : K a) (i) (hi : J i) : f (sh δ a) i = if S i then δ i - f a i else f a i := by
    simp only [sh, if_pos ha]; exact (hpre _).2 i hi
  have k3 (δ) : Involutive (sh δ) := fun a => by
    by_cases ha : K a
    · refine h.inj _ _ (k1 δ _ (k1 δ a ha)) ha fun i hi => ?_
      rw [k2 δ _ (k1 δ a ha) i hi, k2 δ a ha i hi]
      split_ifs
      · exact sub_sub_cancel _ _
      · rfl
    · simp only [sh, if_neg ha]
  refine on_shift ne _ (fun δ ω => e.set ω (sh δ (e.get ω))) (fun δ ω => ?_)
    (fun δ ω k => keeps ω _ k (k1 δ _ (hK ω k)) fun i hi n => by rw [k2 δ _ (hK ω k) i hi, if_neg n]) _ fun ω k => ?_
  · simp only [e.get_set, e.set_set, k3 δ (e.get ω), e.set_get]
  · refine ext_mean fun g => ?_
    rw [mean_map, mean_map, ← mean_unif_equiv (Equiv.subRight (f (e.get ω))) fun m => g (cutTo S m)]
    refine mean_congr _ fun δ _ => congrArg g (funext fun i => ?_)
    simp only [cutTo, e.get_set]
    split_ifs with s
    · rw [k2 δ _ (hK ω k) i (hS i s), if_pos s]; rfl
    · rfl

/-- A coordinate that no test reads is uniform. -/
theorem Lens.law [Fintype A] [Nonempty A] (e : Lens Ω A) {L : Ω → Prop} (ne : ∃ ω, L ω)
    (keeps : ∀ ω a, L ω → L (e.set ω a)) : (among L).map e.get = unif A := ext_mean fun g => by
  have inv : Involutive fun x : Ω × A => (e.set x.1 x.2, e.get x.1) := fun x => by
    simp only [e.get_set, e.set_set, e.set_get]
  have same (ω a) : L (e.set ω a) ↔ L ω := ⟨fun k => by simpa only [e.set_set, e.set_get] using keeps _ (e.get ω) k, keeps ω a⟩
  refine (ENNReal.mul_right_inj (on_ne ne) (event_ne_top _ _)).1 ?_
  have a := mean_unif_equiv inv.toPerm fun x : Ω × A => if L x.1 then g (e.get x.1) else 0
  rw [mean_unif_prod, mean_unif_prod] at a
  simp only [Involutive.coe_toPerm, e.get_set, same, mean_const] at a
  rw [mean_map, mul_mean_given, ← a, ← mean_ind, ← mean_mul_const]
  refine mean_congr _ fun ω _ => ?_
  by_cases k : L ω
  · simp only [if_pos k, ind_pos k, one_mul]
  · simp only [if_neg k, ind_neg k, zero_mul, mean_const]

theorem mean_unif_mix [∀ i, Nonempty (V i)] (T : I → Prop) (g : (∀ i, V i) → ℝ≥0∞) :
    mean (unif (∀ i, V i)) (fun a => mean (unif (∀ i, V i)) fun u => g fun i => if T i then a i else u i) =
      mean (unif (∀ i, V i)) g := by
  have inv : Involutive fun x : (∀ i, V i) × (∀ i, V i) =>
      ((fun i => if T i then x.1 i else x.2 i), fun i => if T i then x.2 i else x.1 i) := fun x =>
    Prod.ext (funext fun i => by by_cases k : T i <;> simp only [k, if_true, if_false])
      (funext fun i => by by_cases k : T i <;> simp only [k, if_true, if_false])
  have a := mean_unif_equiv inv.toPerm fun x => g x.1
  rw [mean_unif_prod, mean_unif_prod] at a
  simpa only [Involutive.coe_toPerm, mean_const] using a

/-- Values at the places `T` are shown, and the other places of `S` get fresh values. -/
theorem Draws.mix [∀ i, AddCommGroup (V i)] {L : Ω → Prop} (ne : ∃ ω, L ω) {S T : I → Prop} (hT : ∀ i, T i → S i)
    (φ : Ω → ∀ i, V i) (law : (among L).map (fun ω => cutTo T (φ ω)) = (unif (∀ i, V i)).map (cutTo T)) :
    Draws L (fun ω => (unif (∀ i, V i)).map fun u => cutTo S fun i => if T i then φ ω i else u i)
      ((unif (∀ i, V i)).map (cutTo S)) fun m ω => L ω ∧ ∀ i, T i → φ ω i = m i := by
  have same (a b : ∀ i, V i) : cutTo T a = cutTo T b ↔ ∀ i, T i → a i = b i :=
    ⟨fun e i hi => by simpa only [cutTo, if_pos hi] using congrFun e i, fun e => funext fun i => by
      simp only [cutTo]
      split_ifs with k
      · exact e i k
      · rfl⟩
  refine ⟨fun F => ?_, fun m hm => ?_⟩
  · have a := mean_on_split ne (fun ω => cutTo T (φ ω)) fun a ω =>
      mean (unif (∀ i, V i)) fun u => F (cutTo S fun i => if T i then a i else u i) ω
    have mix (a u : ∀ i, V i) : (fun i => if T i then cutTo T a i else u i) = fun i => if T i then a i else u i :=
      funext fun i => by by_cases k : T i <;> simp only [cutTo, k, if_true, if_false]
    rw [law, mean_map] at a
    simp only [mix] at a
    simp only [mean_map]
    rw [a]
    refine Eq.trans (mean_congr _ fun δ _ => ?_) (mean_unif_mix T _)
    rw [mean_comm]
    refine mean_congr _ fun u _ => ?_
    rw [on_congr (K' := fun ω => L ω ∧ ∀ i, T i → φ ω i = cutTo S (fun i => if T i then δ i else u i) i) fun ω => ?_]
    rw [same]
    exact and_congr_right fun _ => forall₂_congr fun i hi => by simp only [cutTo, if_pos hi, if_pos (hT i hi)]
  · obtain ⟨n, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hm
    have : cutTo T n ∈ ((among L).map fun ω => cutTo T (φ ω)).support :=
      law ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨n, PMF.mem_support_uniformOfFintype n, rfl⟩
    obtain ⟨ω, a, b⟩ := (PMF.mem_support_map_iff _ _ _).1 this
    exact ⟨ω, on_passes ne a, fun i hi => by rw [(same _ _).1 b i hi, cutTo, if_pos (hT i hi)]⟩

/-- A uniform member of the class of the hidden value is shown. -/
theorem Draws.member [Fintype A] [Nonempty A] {L : Ω → Prop} (ne : ∃ ω, L ω) {test : A → Prop} (ne' : ∃ a, test a)
    (φ : Ω → D) (ψ : A → D) (law : (among L).map φ = (among test).map ψ) {cls : Ω → A → Prop}
    (h : ∀ ω, L ω → ∀ a, cls ω a ↔ test a ∧ ψ a = φ ω) :
    Draws L (fun ω => among (cls ω)) (among test) fun a ω => L ω ∧ φ ω = ψ a := by
  refine ⟨fun F => ?_, fun a ha => ?_⟩
  · have a := mean_on_split ne φ fun d ω => mean (among fun a => test a ∧ ψ a = d) (F · ω)
    have b := mean_on_split ne' ψ fun d a => mean (among fun ω => L ω ∧ φ ω = d) (F a)
    rw [b, ← law]
    refine (mean_congr _ fun ω k => ?_).trans (a.trans (mean_congr _ fun d _ => mean_comm _ _ _))
    rw [among, on_congr (h ω (on_passes ne k))]
  · have : ψ a ∈ ((among L).map φ).support := law ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨a, ha, rfl⟩
    obtain ⟨ω, k, e⟩ := (PMF.mem_support_map_iff _ _ _).1 this
    exact ⟨ω, on_passes ne k, e⟩

end SeedEngine.Proof.Game.Swap
