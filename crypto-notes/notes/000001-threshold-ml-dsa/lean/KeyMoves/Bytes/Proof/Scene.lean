import KeyMoves.Bytes.Statement.Weight
import KeyMoves.Proof.Picks

/-! # Fixed keys, and the table game that belongs to them

An honest place keeps its number. A line that shows the two keys of an honest place reads as this place, and other keys read as named places. -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts}

/-- Distinct keys of the honest places, and numbers for words. -/
structure Scene (F : Frame T) where
  keys : Fin F.n → ℕ × F.suite.DK
  links : Fin F.n → ℕ × F.suite.SK
  num : Word (On T) → ℕ
  num_inj : Injective num
  ek_inj : Injective fun p => (keys p).1
  vk_inj : Injective fun p => (links p).1
namespace Scene
variable {F : Frame T} (G : Scene F)
def P : Public := ⟨spread F fun p => (G.keys p).1, spread F fun p => (G.links p).1⟩
/-- Names of words are odd. -/
def H (w : Word (On T)) : ℕ := 2 * G.num w + 1
/-- The word of a name. -/
def word (n : ℕ) : Option (Word (On T)) := if h : ∃ w, G.H w = n then some h.choose else none
/-- A KEM key, read alone. -/
def ekOf (a : ℕ) : Place := if h : ∃ p < F.n, G.P.ek p = a then h.choose else F.n + a
/-- A KEM key, read in a list. -/
def ekIn (K : Com (On T)) (a : ℕ) : Place := if h : ∃ p < F.n, G.P.ek p = a ∧ some (a, G.P.vk p) ∈ K.lines then h.choose else F.n + a
def lineIn (K : Com (On T)) (x : ℕ × ℕ) : Place × Place :=
  (G.ekIn K x.1, if h : ∃ p < F.n, x = (G.P.ek p, G.P.vk p) then h.choose else F.n + x.2)
def com (K : Com (On T)) : Com (On T) := { K with lines := K.lines.map (·.map (G.lineIn K)) }
def ekBack (p : Place) : ℕ := if p < F.n then G.P.ek p else p - F.n
def vkBack (p : Place) : ℕ := if p < F.n then G.P.vk p else p - F.n
def back (K : Com (On T)) : Com (On T) := { K with lines := K.lines.map (·.map fun x => (G.ekBack x.1, G.vkBack x.2)) }
def D : Design (On T) := ⟨G.H, F.rings, F.large, fun π K => F.layout π (G.back K), fun p => F.n ≤ p, F.home⟩
def picks (C : Picks (On T)) : Picks (On T) := let C₀ := (picksExist _ G.D).choose
  ⟨fun K => if G.com (G.back K) = K then C.plus (G.back K) else C₀.plus K, fun K => if G.com (G.back K) = K then C.own (G.back K) else C₀.own K⟩

variable {K K' : Com (On T)} {j p q a : ℕ} {C : Picks (On T)}
theorem H_inj : Injective G.H := fun _ _ h => G.num_inj (by simp only [H] at h; omega)
theorem H_ne (w : Word (On T)) (d : ℕ) : G.H w ≠ 2 * d := by simp only [H]; omega
@[simp] theorem D_H : G.D.H = G.H := rfl
@[simp] theorem D_named : G.D.named p = decide (F.n ≤ p) := rfl
@[simp] theorem D_home : G.D.home = F.home := rfl
@[simp] theorem D_at : G.D.at p = F.design.at p := rfl
@[simp] theorem word_H (w : Word (On T)) : G.word (G.H w) = some w := by
  have h : ∃ w', G.H w' = G.H w := ⟨w, rfl⟩
  rw [word, dif_pos h, G.H_inj h.choose_spec]
@[simp] theorem word_even (d : ℕ) : G.word (2 * d) = none := dif_neg fun ⟨w, h⟩ => G.H_ne w d h
theorem word_some {n w} (h : G.word n = some w) : n = G.H w := by
  unfold word at h; split at h
  · rename_i e; cases h; exact e.choose_spec.symm
  · cases h
theorem ek_eq (hp : p < F.n) (hq : q < F.n) (h : G.P.ek p = G.P.ek q) : p = q := by
  simp only [P, spread, dif_pos hp, dif_pos hq] at h; exact congrArg Fin.val (G.ek_inj h)
theorem vk_eq (hp : p < F.n) (hq : q < F.n) (h : G.P.vk p = G.P.vk q) : p = q := by
  simp only [P, spread, dif_pos hp, dif_pos hq] at h; exact congrArg Fin.val (G.vk_inj h)
theorem ekBack_lt (h : p < F.n) : G.ekBack p = G.P.ek p := if_pos h
theorem vkBack_lt (h : p < F.n) : G.vkBack p = G.P.vk p := if_pos h
@[simp] theorem ekBack_add : G.ekBack (F.n + a) = a := by simp [ekBack]
@[simp] theorem vkBack_add : G.vkBack (F.n + a) = a := by simp [vkBack]
@[simp] theorem back_ekOf : G.ekBack (G.ekOf a) = a := by
  unfold ekOf; split
  · rename_i h; rw [G.ekBack_lt h.choose_spec.1, h.choose_spec.2]
  · simp
@[simp] theorem back_ekIn : G.ekBack (G.ekIn K a) = a := by
  unfold ekIn; split
  · rename_i h; rw [G.ekBack_lt h.choose_spec.1, h.choose_spec.2.1]
  · simp
@[simp] theorem ekOf_ek (h : p < F.n) : G.ekOf (G.P.ek p) = p := by
  have e : ∃ q < F.n, G.P.ek q = G.P.ek p := ⟨p, h, rfl⟩
  rw [ekOf, dif_pos e]; exact G.ek_eq e.choose_spec.1 h e.choose_spec.2
theorem ekIn_inj : Injective (G.ekIn K) := LeftInverse.injective (g := G.ekBack) fun _ => G.back_ekIn
theorem ekOf_inj : Injective G.ekOf := LeftInverse.injective (g := G.ekBack) fun _ => G.back_ekOf
theorem ekIn_ek (h : p < F.n) (m : some (G.P.ek p, G.P.vk p) ∈ K.lines) : G.ekIn K (G.P.ek p) = p := by
  have e : ∃ q < F.n, G.P.ek q = G.P.ek p ∧ some (G.P.ek p, G.P.vk q) ∈ K.lines := ⟨p, h, rfl, m⟩
  rw [ekIn, dif_pos e]; exact G.ek_eq e.choose_spec.1 h e.choose_spec.2.1
/-- A line of the list reads as an honest place twice, or its second key reads as a named place. -/
theorem lineIn_cases {x} (m : some x ∈ K.lines) : (∃ p < F.n, x = (G.P.ek p, G.P.vk p) ∧ G.lineIn K x = (p, p)) ∨
    ((¬ ∃ p < F.n, x = (G.P.ek p, G.P.vk p)) ∧ (G.lineIn K x).2 = F.n + x.2) := by
  by_cases h : ∃ p < F.n, x = (G.P.ek p, G.P.vk p)
  · refine .inl ⟨h.choose, h.choose_spec.1, h.choose_spec.2, ?_⟩
    rw [lineIn, dif_pos h]
    refine Prod.ext ?_ rfl
    have e := h.choose_spec.2
    exact (congrArg (fun y => G.ekIn K y.1) e).trans (G.ekIn_ek h.choose_spec.1 (e ▸ m))
  · exact .inr ⟨h, dif_neg h⟩
theorem back_lineIn (x : ℕ × ℕ) : (G.ekBack (G.lineIn K x).1, G.vkBack (G.lineIn K x).2) = x := by
  refine Prod.ext G.back_ekIn ?_
  simp only [lineIn]; split
  · rename_i h; rw [G.vkBack_lt h.choose_spec.1]; exact (congrArg Prod.snd h.choose_spec.2).symm
  · simp
@[simp] theorem back_com (K : Com (On T)) : G.back (G.com K) = K := by
  cases K; simp [back, com, Function.comp_def, back_lineIn]
theorem com_inj : Injective G.com := LeftInverse.injective G.back_com
@[simp] theorem com_setting : (G.com K).setting = K.setting := rfl
@[simp] theorem com_epoch : (G.com K).epoch = K.epoch := rfl
@[simp] theorem com_N : (G.com K).N = K.N := List.length_map ..
@[simp] theorem com_threshold : (G.com K).threshold = K.threshold := by simp [Com.threshold]
@[simp] theorem com_f : (G.com K).f = K.f := by simp [Com.f]
@[simp] theorem com_all : (G.com K).all = K.all := by simp [Com.all]
@[simp] theorem com_line : (G.com K).line j = (K.line j).map (G.lineIn K) := by
  unfold Com.line; split
  · rfl
  · simp only [com, List.getElem?_map]; rcases K.lines[j - 1]? with _ | _ | x <;> rfl
theorem mem_of_line {x} (e : K.line j = some x) : some x ∈ K.lines := by
  unfold Com.line at e; split at e
  · cases e
  · rcases h : K.lines[j - 1]? with _ | _ | y <;> simp [h] at e
    exact e ▸ List.mem_of_getElem? h
theorem com_firsts : ((G.com K).lines.filterMap id).map Prod.fst = ((K.lines.filterMap id).map Prod.fst).map (G.ekIn K) := by
  simp only [com, List.filterMap_map, List.map_filterMap, Option.map_map, Function.comp_def, id, lineIn]
theorem com_ok : (G.com K).Ok G.D ↔ K.Ok F.design := by
  simp only [Com.Ok, com_N, com_f, com_setting, com_firsts, List.nodup_map_iff G.ekIn_inj]; rfl
theorem line_iff (h : p < F.n) : (G.com K).line j = some (p, p) ↔ K.line j = some (G.P.ek p, G.P.vk p) := by
  rw [com_line]; constructor
  · intro e
    obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 e
    have := G.back_lineIn (K := K) x
    rw [e, G.ekBack_lt h, G.vkBack_lt h] at this
    rw [hx, this]
  · intro e
    rcases G.lineIn_cases (mem_of_line e) with ⟨q, hq, a, b⟩ | ⟨a, -⟩
    · rw [e, Option.map_some, b, G.ek_eq h hq (congrArg Prod.fst a)]
    · exact (a ⟨p, h, rfl⟩).elim
theorem owner_eq {q : Fin F.n} : owner G.P F K j = some q ↔ K.line j = some (G.P.ek q, G.P.vk q) := by
  constructor
  · intro e; simpa using List.find?_some e
  · intro e
    rcases h : owner G.P F K j with _ | p
    · have := List.find?_eq_none.1 h q (List.mem_finRange q); simp [e] at this
    · have : K.line j = some (G.P.ek p, G.P.vk p) := by simpa using List.find?_some h
      rw [e] at this
      exact congrArg some (Fin.ext (G.ek_eq p.2 q.2 (congrArg Prod.fst (Option.some.inj this)).symm))
theorem owner_none : owner G.P F K j = none ↔ ¬ ∃ p < F.n, K.line j = some (G.P.ek p, G.P.vk p) := by
  rw [Option.eq_none_iff_forall_ne_some]
  exact ⟨fun h ⟨p, hp, e⟩ => h ⟨p, hp⟩ (G.owner_eq.2 e), fun h q e => h ⟨q, q.2, G.owner_eq.1 e⟩⟩
/-- A line has an honest owner just if it reads as this place twice. -/
theorem owner_iff {q : Fin F.n} : owner G.P F K j = some q ↔ (G.com K).line j = some (q.val, q.val) := G.owner_eq.trans (G.line_iff q.2).symm
@[simp] theorem com_bad : (G.com K).bad G.D = bad G.P F K := by
  simp only [Com.bad, bad, com_all]
  refine filter_congr fun j _ => ?_
  rw [G.owner_none, com_line]
  rcases e : K.line j with _ | x
  · simp
  simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left', D_named, decide_eq_true_eq, Option.isSome_some, true_and]
  rcases G.lineIn_cases (mem_of_line e) with ⟨q, hq, a, b⟩ | ⟨a, b⟩
  · rw [b]; exact iff_of_false (by simp; omega) fun h => h ⟨q, hq, a⟩
  · exact iff_of_true (or_iff_not_imp_left.2 fun c => by rw [not_not.1 c, b]; exact Nat.le_add_right ..) a
theorem com_admissible : (G.com K).Admissible G.D ↔ Admissible G.P F K := by
  simp only [Com.Admissible, Admissible, com_ok, com_bad, com_f]
@[simp] theorem com_forest (kind L) : G.D.forest (G.com K) kind L = F.design.forest K kind L := by
  show F.layout _ (G.back (G.com K)) kind L = _; rw [back_com]; rfl
theorem com_fits (y : Layout) (kind L) : y.Fits G.D L (G.com K) kind ↔ y.Fits F.design L K kind := by
  simp only [Layout.Fits, com_f, com_all, com_N, com_setting]; rfl
/-- In a committee both keys of a line with no owner read as named places. -/
theorem unowned (ok : K.Ok F.design) (h : owner G.P F K j = none) {x} (e : K.line j = some x) : G.lineIn K x = (F.n + x.1, F.n + x.2) := by
  rw [G.owner_none, e] at h
  refine Prod.ext (dif_neg fun ⟨p, hp, a, m⟩ => h ⟨p, hp, ?_⟩) (dif_neg fun ⟨p, hp, a⟩ => h ⟨p, hp, congrArg some a⟩)
  have one := List.inj_on_of_nodup_map ok.2.2.2.2.1 (x := x) (y := (x.1, G.P.vk p)) (by simpa using mem_of_line e) (by simpa using m) rfl
  rw [one, a]
@[simp] theorem picks_plus : (G.picks C).plus (G.com K) = C.plus K := by simp [picks]
@[simp] theorem picks_own : (G.picks C).own (G.com K) = C.own K := by simp [picks]
@[simp] theorem picks_star (kind L) : (G.picks C).star G.D (G.com K) kind L = C.star F.design K kind L := by
  cases kind <;> simp only [Picks.star, picks_plus, picks_own, com_setting]
  rfl
theorem picks_ok (h : PicksOk F G.P C) : (G.picks C).Ok G.D := by
  have h₀ := (picksExist _ G.D).choose_spec
  refine ⟨fun K ok => ?_, fun K L ok fits => ?_⟩ <;> by_cases e : G.com (G.back K) = K
  · rw [← e] at ok ⊢
    simpa using h.plus _ (G.com_admissible.1 ok)
  · simpa only [picks, if_neg e] using h₀.plus K ok
  · rw [← e] at ok fits ⊢
    rw [com_forest, com_fits] at fits
    simpa using h.own _ L (G.com_admissible.1 ok) fits
  · simpa only [picks, if_neg e] using h₀.own K L ok fits
theorem design_ok {e₁ e₂ e₃} (h : ∀ π, (F.rings π).Ok e₁ e₂ e₃) : G.D.Ok e₁ e₂ e₃ := ⟨G.H_inj, h⟩
end Scene

end KeyMoves.Bytes
