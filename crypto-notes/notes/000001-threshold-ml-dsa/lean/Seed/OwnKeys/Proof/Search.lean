import Seed.OwnKeys.Statement.Search
import Seed.OwnKeys.Proof.SearchTree
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.OwnKeys.Search
open Classical Common Finset Seed.Tree
open scoped ENNReal
variable {N : ℕ} {V W Sd EK DK C : Type} [Fintype V] [Fintype W] [Fintype Sd] [Nonempty V] [Nonempty W]
  [Nonempty Sd] (k : Kem Sd W EK DK C W)

def step : Call N V W → Option (Fin N → W) → Option (Fin N → W)
  | .commit a, s => s <|> some a
  | _, s => s
def st (xs : List (Call N V W)) : Option (Fin N → W) := after step none xs
def reply (d : Draws N V W Sd) : (u : Call N V W) → u.Reply Sd
  | .commit _ => d.1 | .announce y => d.2.1 y | .seed y => d.2.2.1 y | .expand y => d.2.2.2 y
def rep : Rep (Draws N V W Sd) (Call N V W) (Call.Reply Sd) := fun d _ u => reply d u
def Fails (s : Sd) (m : W) : Prop :=
  k.decaps (k.keygen s).2 (k.encaps (k.keygen s).1 m).1 ≠ (k.encaps (k.keygen s).1 m).2
abbrev Out (N : ℕ) (V W : Type) := Fin N × W × V
def Won (o : Out N V W) (d : Draws N V W Sd) (xs : List (Call N V W)) : Prop :=
  ∃ a ∈ st xs, d.2.1 (o.1, o.2.1) = a o.1 ∧ Fails k (d.2.2.1 (d.1, o.1, o.2.1)) ((d.2.2.2 o.2.2).2 o.1)
abbrev counted : Call N V W → Bool := fun u => !(u matches .commit _)
theorem win_eq (𝒜 : Prog (Call N V W) (Call.Reply Sd) (Out N V W)) : win k 𝒜 = (prob rep 𝒜 (Won k)).toReal := by
  refine .trans ?_ (chance_eq step none (fun (d : Draws N V W Sd) _ u => reply d u) 𝒜 fun o d s =>
    ∃ a ∈ s, d.2.1 (o.1, o.2.1) = a o.1 ∧ Fails k (d.2.2.1 (d.1, o.1, o.2.1)) ((d.2.2.2 o.2.2).2 o.1))
  unfold win
  congr 1
  funext d u s
  cases u <;> rfl

theorem st_mono {xs ys : List (Call N V W)} (h : ys <:+ xs) {a} (ha : st ys = some a) : st xs = some a := by
  obtain ⟨zs, rfl⟩ := h
  induction zs with
  | nil => exact ha
  | cons u zs ih =>
    show step u (st (zs ++ ys)) = _
    rw [ih]; cases u <;> rfl

theorem le_share {a b c m : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) (h : a * c ≤ m * b) : a ≤ m / c * b := by
  rw [div_eq_mul_inv, mul_right_comm]
  calc a = a * c * c⁻¹ := by rw [mul_assoc, ENNReal.mul_inv_cancel hc hc', mul_one]
    _ ≤ _ := by gcongr

theorem empty_le {Ω : Type} (A : Finset Ω) {P : Ω → Prop} {i : DecidablePred P} (h : ∀ ω, ¬ P ω) (c : ℝ≥0∞) :
    (#(@filter _ P i A) : ℝ≥0∞) ≤ c := by rw [filter_false_of_mem fun ω _ => h ω]; simp

/-! ## The salt is not met before the commit -/
def hitSalt (d : Draws N V W Sd) (xs : List (Call N V W)) : Call N V W → Prop
  | .seed y => st xs = none ∧ d.1 = y.1
  | _ => False
theorem badSalt (𝒜 : Prog (Call N V W) (Call.Reply Sd) (Out N V W)) (q : ℕ) (hq : 𝒜.Calls counted q) :
    prob rep 𝒜 (fun _ d xs => ∃ u ys, u :: ys <:+ xs ∧ hitSalt d ys u) ≤ q * (1 / Fintype.card W) := by
  have := hits_le rep (hitSalt (Sd := Sd)) (fun _ _ => False) (fun _ => 0) counted (1 / Fintype.card W)
    (fun xs u A hA => ?_) (fun xs A _ => by simp) 𝒜 q hq
  · simpa using this
  simp only [zero_mul, add_zero, zero_add]
  cases u with
  | seed y =>
    by_cases hs : st xs = none
    swap
    · rw [filter_false_of_mem fun d _ h => hs h.1]; simp
    have h := card_meets_le (fun d : Draws N V W Sd => d.1) (fun d a => (a, d.2)) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ _ _ => rfl) A (fun d hd a => hA d hd _ fun u ys hu => by
        cases u with
        | commit b =>
          have : st (.commit b :: ys) ≠ none := by
            show step (Call.commit b : Call N V W) (st ys) ≠ none
            cases st ys <;> simp [step]
          obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 this
          rw [st_mono hu hc] at hs; cases hs
        | _ => rfl) (fun _ => {y.1}) (fun _ _ _ => rfl) 1 (by simp)
    refine le_trans ?_ (le_trans (le_share (by simp) (by simp) h) (by simp))
    exact Nat.cast_le.2 (card_le_card fun d hd => mem_filter.2 ⟨(mem_filter.1 hd).1, mem_singleton.2 (mem_filter.1 hd).2.2⟩)
  | _ => exact empty_le A (fun _ h => h) _

/-! ## No two releases in play have one digest -/
def Call.touch : Call N V W → Option (Fin N × W)
  | .announce y => some y | .seed y => some y.2 | _ => none
def touched (xs : List (Call N V W)) : Finset (Fin N × W) := (xs.filterMap Call.touch).toFinset
theorem mem_touched {xs : List (Call N V W)} {p} : p ∈ touched xs ↔ ∃ u ∈ xs, u.touch = some p := by simp [touched]
theorem card_touched (xs : List (Call N V W)) : #(touched xs) ≤ xs.countP counted := by
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_filterMap_eq_countP]
  exact List.countP_mono_left fun u _ hu => by cases u <;> simp_all [Call.touch]
def hitPair (q : ℕ) (d : Draws N V W Sd) (xs : List (Call N V W)) (u : Call N V W) : Prop :=
  xs.countP counted ≤ q ∧ ∃ p ∈ u.touch, p ∉ touched xs ∧ d.2.1 p ∈ (touched xs).image d.2.1
theorem badPair (𝒜 : Prog (Call N V W) (Call.Reply Sd) (Out N V W)) (q n : ℕ) (hq : 𝒜.Calls counted n) :
    prob rep 𝒜 (fun _ d xs => ∃ u ys, u :: ys <:+ xs ∧ hitPair q d ys u) ≤ n * (q / Fintype.card W) := by
  have := hits_le rep (hitPair (Sd := Sd) q) (fun _ _ => False) (fun _ => 0) counted (q / Fintype.card W)
    (fun xs u A hA => ?_) (fun xs A _ => by simp) 𝒜 n hq
  · simpa using this
  simp only [zero_mul, add_zero, zero_add]
  by_cases hc : xs.countP counted ≤ q
  swap
  · rw [filter_false_of_mem fun d _ h => hc h.1]; simp
  cases hu : u.touch with
  | none => rw [filter_false_of_mem fun d _ ⟨_, p, hp, _⟩ => by rw [hu] at hp; cases hp]; simp
  | some p =>
    by_cases hp : p ∈ touched xs
    · rw [filter_false_of_mem fun d _ ⟨_, p', hp', h, _⟩ => h (Option.mem_unique hp' hu ▸ hp)]; simp
    have h := card_meets_le (fun d : Draws N V W Sd => d.2.1 p) (fun d a => (d.1, Function.update d.2.1 p a, d.2.2))
      (fun _ _ => by simp) (fun _ => by simp) (fun _ _ _ => by simp) A (fun d hd a => hA d hd _ fun u ys hu => by
        cases u with
        | announce y =>
          exact Function.update_of_ne (fun e : y = p => hp (mem_touched.2 ⟨_, hu.subset List.mem_cons_self, congrArg some e⟩)) _ _
        | _ => rfl) (fun d => (touched xs).image d.2.1)
      (fun d _ a => image_congr fun y hy => Function.update_of_ne (fun e : y = p => hp (e ▸ hy)) _ _) q
      fun d _ => card_image_le.trans ((card_touched xs).trans hc)
    have h1 : (counted u).toNat = 1 := by cases u <;> first | rfl | cases hu
    rw [h1, Nat.cast_one, one_mul]
    refine le_trans ?_ (le_share (by simp) (by simp) h)
    refine Nat.cast_le.2 (card_le_card fun d hd => mem_filter.2 ⟨(mem_filter.1 hd).1, ?_⟩)
    obtain ⟨_, p', hp', _, h⟩ := (mem_filter.1 hd).2
    exact Option.mem_unique hp' hu ▸ h
theorem pair_of (q : ℕ) (d : Draws N V W Sd) (zs : List (Call N V W)) (hz : zs.countP counted ≤ q + 1) {p p'}
    (h : p ∈ touched zs) (h' : p' ∈ touched zs) (hne : p ≠ p') (e : d.2.1 p = d.2.1 p') :
    ∃ u ys, u :: ys <:+ zs ∧ hitPair q d ys u := by
  induction zs with
  | nil => simp [touched] at h
  | cons u zs ih =>
    have cut : ∀ {y}, y ∈ touched (u :: zs) → y ∉ touched zs → u.touch = some y := fun hy hn => by
      obtain ⟨w, hw, e⟩ := mem_touched.1 hy
      rcases List.mem_cons.1 hw with rfl | hw
      exacts [e, absurd (mem_touched.2 ⟨w, hw, e⟩) hn]
    have cnt : ∀ {y}, u.touch = some y → zs.countP counted ≤ q := fun hy => by
      have : counted u = true := by cases u <;> first | rfl | cases hy
      rw [List.countP_cons, if_pos this] at hz; omega
    by_cases a : p ∈ touched zs <;> by_cases b : p' ∈ touched zs
    · obtain ⟨w, ys, h1, h2⟩ := ih (le_trans (by rw [List.countP_cons]; omega) hz) a b
      exact ⟨w, ys, h1.trans (List.suffix_cons _ _), h2⟩
    · exact ⟨u, zs, List.suffix_rfl, cnt (cut h' b), p', cut h' b, b, mem_image.2 ⟨p, a, e⟩⟩
    · exact ⟨u, zs, List.suffix_rfl, cnt (cut h a), p, cut h a, a, mem_image.2 ⟨p', b, e.symm⟩⟩
    · exact absurd (Option.some.inj ((cut h a).symm.trans (cut h' b))) hne

/-! ## One party and one place in the list of calls of expand -/
def Call.input : Call N V W → Option (V) | .expand y => some y | _ => none
/-- The place of the first call of expand at p, counted from the oldest. -/
def place (xs : List (Call N V W)) (p : V) : ℕ := (xs.filterMap Call.input).reverse.idxOf p
theorem place_le (xs : List (Call N V W)) (p) : place xs p ≤ xs.countP counted := by
  refine List.idxOf_le_length.trans ?_
  rw [List.length_reverse, List.length_filterMap_eq_countP]
  exact List.countP_mono_left fun u _ hu => by cases u <;> simp_all [Call.input]
theorem place_iff {xs ys : List (Call N V W)} {p} (h : .expand p :: ys <:+ xs) (p') :
    place (.expand p :: ys) p = place xs p' ↔ p = p' := by
  have hm : p ∈ ((Call.expand p :: ys).filterMap Call.input).reverse := by simp [Call.input]
  obtain ⟨zs, rfl⟩ := h
  have : place (zs ++ .expand p :: ys) p = place (.expand p :: ys) p := by
    unfold place
    rw [List.filterMap_append, List.reverse_append, List.idxOf_append_of_mem hm]
  rw [← this]
  exact List.idxOf_inj (by rw [List.filterMap_append, List.reverse_append]; exact List.mem_append_left _ hm)

abbrev Wide (N : ℕ) (V W Sd : Type) := Draws N V W Sd × Sd × W
def ideal (j : Fin N) (i : ℕ) : Rep (Wide N V W Sd) (Call N V W) (Call.Reply Sd) := fun ω ys => fun
  | .seed y => if y.1 = ω.1.1 ∧ y.2.1 = j ∧ ∃ a ∈ st ys, ω.1.2.1 y.2 = a j then ω.2.1 else ω.1.2.2.1 y
  | .expand p => if place (.expand p :: ys) p = i then ((ω.1.2.2.2 p).1, Function.update (ω.1.2.2.2 p).2 j ω.2.2)
      else ω.1.2.2.2 p
  | u => reply ω.1 u
def swap (o : Out N V W) (ω : Wide N V W Sd) : Wide N V W Sd :=
  ((ω.1.1, ω.1.2.1, Function.update ω.1.2.2.1 (ω.1.1, o.1, o.2.1) ω.2.1,
    Function.update ω.1.2.2.2 o.2.2 ((ω.1.2.2.2 o.2.2).1, Function.update (ω.1.2.2.2 o.2.2).2 o.1 ω.2.2)),
    ω.1.2.2.1 (ω.1.1, o.1, o.2.1), (ω.1.2.2.2 o.2.2).2 o.1)
theorem swap_swap (o : Out N V W) : Function.Involutive (swap (Sd := Sd) o) := fun ω => by simp [swap]
/-- A win in which each call of seed at the salt and the winner's party is marked exactly at the winner's release. -/
def Clean (o : Out N V W) (d : Draws N V W Sd) (xs : List (Call N V W)) : Prop := Won k o d xs ∧
  ∀ y ys, .seed y :: ys <:+ xs → ((y.1 = d.1 ∧ y.2.1 = o.1 ∧ ∃ a ∈ st ys, d.2.1 y.2 = a o.1) ↔ y = (d.1, o.1, o.2.1))
theorem one (𝒜 : Prog (Call N V W) (Call.Reply Sd) (Out N V W)) (j : Fin N) (i : ℕ) :
    (prob rep 𝒜 fun o d xs => Clean k o d xs ∧ o.1 = j ∧ place xs o.2.2 = i).toReal ≤ k.fails := by
  rw [← prob_comp (Equiv.refl (Wide N V W Sd))]
  refine le_of_le_of_eq (ENNReal.toReal_mono (prob_ne_top _ _ _) (le_of_swaps (ideal := ideal j i)
    (E' := fun _ ω _ => Fails k ω.2.1 ω.2.2) (fun o _ => swap o) (fun o _ => (swap_swap o).injective) ?_ 𝒜)) ?_
  · rintro o xs ω ⟨⟨⟨a, _, _, hf⟩, hc⟩, rfl, rfl⟩
    refine ⟨hf, fun u ys hu => ?_⟩
    cases u with
    | seed y =>
      show (if y.1 = ω.1.1 ∧ y.2.1 = o.1 ∧ ∃ a ∈ st ys, ω.1.2.1 y.2 = a o.1 then ω.1.2.2.1 (ω.1.1, o.1, o.2.1)
        else Function.update ω.1.2.2.1 (ω.1.1, o.1, o.2.1) ω.2.1 y) = ω.1.2.2.1 y
      split_ifs with h
      · exact congrArg _ ((hc y ys hu).1 h).symm
      · exact Function.update_of_ne (fun e => h ((hc y ys hu).2 e)) _ _
    | expand p =>
      show (if place (.expand p :: ys) p = place xs o.2.2 then (((swap o ω).1.2.2.2 p).1,
        Function.update ((swap o ω).1.2.2.2 p).2 o.1 (swap o ω).2.2) else (swap o ω).1.2.2.2 p) = ω.1.2.2.2 p
      split_ifs with h
      · rw [(place_iff hu _).1 h]; simp [swap]
      · exact Function.update_of_ne (fun e => h ((place_iff hu _).2 e)) _ _
    | _ => rfl
  · rw [prob_draws]
    exact share_snd fun z : Sd × W => Fails k z.1 z.2

theorem bound : Bound (N := N) (V := V) k := by
  intro 𝒜 q hq
  rw [win_eq]
  have h1 : prob rep 𝒜 (Won k) ≤ q * (1 / Fintype.card W) + ((q + 1 : ℕ) * (q / Fintype.card W) +
      ∑ z ∈ (univ : Finset (Fin N)) ×ˢ range (q + 1),
        prob rep 𝒜 fun o d xs => Clean k o d xs ∧ o.1 = z.1 ∧ place xs o.2.2 = z.2) := by
    refine le_trans (prob_mono_calls _ counted 𝒜 q hq (E' := fun o d xs => (∃ u ys, u :: ys <:+ xs ∧ hitSalt d ys u) ∨
      (∃ u ys, u :: ys <:+ .announce (o.1, o.2.1) :: xs ∧ hitPair q d ys u) ∨
      ∃ z ∈ (univ : Finset (Fin N)) ×ˢ range (q + 1), Clean k o d xs ∧ o.1 = z.1 ∧ place xs o.2.2 = z.2)
      fun o d xs hx hw => ?_) ?_
    · by_contra h
      push Not at h
      refine h.2.2 (o.1, place xs o.2.2) (by simpa using Nat.lt_succ_of_le ((place_le xs _).trans hx))
        ⟨hw, fun y ys hy => ⟨fun ⟨e1, e2, a, ha, e3⟩ => ?_, fun e => ?_⟩⟩ rfl rfl
      · obtain ⟨a', ha', e4, _⟩ := hw
        obtain rfl : a' = a := Option.mem_unique ha' (st_mono ((List.suffix_cons _ _).trans hy) ha)
        by_contra hne
        obtain ⟨u, zs, h2, h3⟩ := pair_of q d (.announce (o.1, o.2.1) :: xs) (by rw [List.countP_cons]; simpa using hx)
          (p := y.2) (p' := (o.1, o.2.1))
          (mem_touched.2 ⟨_, List.mem_cons_of_mem _ (hy.subset List.mem_cons_self), rfl⟩)
          (mem_touched.2 ⟨_, List.mem_cons_self, rfl⟩) (fun e => hne (Prod.ext e1 e)) (e3.trans e4.symm)
        exact h.2.1 u zs h2 h3
      · subst e
        refine ⟨rfl, rfl, ?_⟩
        cases hs : st ys with
        | none => exact absurd ⟨hs, rfl⟩ (h.1 _ ys hy)
        | some a =>
          obtain ⟨a', ha', e4, _⟩ := hw
          obtain rfl : a' = a := Option.mem_unique ha' (st_mono ((List.suffix_cons _ _).trans hy) hs)
          exact ⟨a', rfl, e4⟩
    · refine (prob_or_le _ _ _ _).trans (add_le_add (badSalt 𝒜 q hq) ((prob_or_le _ _ _ _).trans (add_le_add ?_
        (prob_union_le _ 𝒜 (fun (z : Fin N × ℕ) o d xs => Clean k o d xs ∧ o.1 = z.1 ∧ place xs o.2.2 = z.2) _))))
      rw [prob_snoc rep 𝒜 (fun o => .announce (o.1, o.2.1)) fun d xs => ∃ u ys, u :: ys <:+ xs ∧ hitPair q d ys u]
      exact badPair _ q (q + 1) (calls_snoc counted 𝒜 q hq _)
  have f1 : (q : ℝ≥0∞) * (1 / Fintype.card W) ≠ ∞ := ENNReal.mul_ne_top (by simp) (by simp)
  have f2 : ((q + 1 : ℕ) : ℝ≥0∞) * (q / Fintype.card W) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.div_ne_top (by simp) (by simp))
  have f3 : (∑ z ∈ (univ : Finset (Fin N)) ×ˢ range (q + 1),
      prob rep 𝒜 fun o d xs => Clean k o d xs ∧ o.1 = z.1 ∧ place xs o.2.2 = z.2) ≠ ∞ :=
    ENNReal.sum_ne_top.2 fun _ _ => prob_ne_top _ _ _
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f1, ENNReal.add_ne_top.2 ⟨f2, f3⟩⟩) h1).trans ?_
  rw [ENNReal.toReal_add f1 (ENNReal.add_ne_top.2 ⟨f2, f3⟩), ENNReal.toReal_add f2 f3,
    ENNReal.toReal_sum fun _ _ => prob_ne_top _ _ _]
  have h2 := sum_le_card_nsmul ((univ : Finset (Fin N)) ×ˢ range (q + 1)) _ k.fails fun z _ => one k 𝒜 z.1 z.2
  rw [card_product, card_univ, Fintype.card_fin, card_range, nsmul_eq_mul] at h2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_one]
  push_cast at h2 ⊢
  have h3 : (0 : ℝ) ≤ 1 / Fintype.card W := by positivity
  have h4 : ((q : ℝ) + 1) ^ 2 / Fintype.card W = q * (1 / Fintype.card W) + (q + 1) * (q / Fintype.card W) +
      1 / Fintype.card W := by ring
  linarith
end Seed.OwnKeys.Search
