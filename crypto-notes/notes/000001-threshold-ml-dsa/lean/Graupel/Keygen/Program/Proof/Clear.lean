import Graupel.Keygen.Program.Proof.Picks
import Graupel.Keygen.Program.Proof.Same
/-! # Each gadget is a linear form in places that earlier lines have fixed -/
noncomputable section
namespace Graupel.Keygen.Program
open Classical Finset Layout
open Moulin (Fp coords)
open Moulin.Proof (psi)
open MoulinUnaided.Box (root unity cubeRoot)
variable {ls ms : List Line} {V : ℕ → Fp} {l : Line} {i j k c a b : ℕ}

/-! ## Places -/
theorem Meets.mem (m : Meets a b) : (a / 16384, b / 16384) ∈ pairs ∧ a % 16384 = b % 16384 := by
  obtain ⟨j, hj, j1, -, e⟩ := m
  have : pairs.idxOf (a / 16384, b / 16384) = j := by unfold prod at e; omega
  exact ⟨List.idxOf_lt_length_iff.1 (by rw [this, pairs_len]; exact hj), j1.1⟩
theorem Meets.of_shown (m : Meets a b) (s : prod a b ∈ shown) : a = b ∧ Source a := by
  obtain ⟨x, hx, e⟩ := mem_shown'.1 s
  have same : pairs.idxOf (a / 16384, b / 16384) = pairs.idxOf (x / 16384, x / 16384) ∧ a % 16384 = x % 16384 := by
    unfold prod at e; omega
  have := Prod.mk.inj ((List.idxOf_inj m.mem.1).1 same.1)
  have := m.mem.2
  obtain rfl : a = x := by omega
  exact ⟨by omega, hx⟩
theorem Early.mono (sub : ls ⊆ ms) (h : Early ls a) : Early ms a := ⟨h.1, fun l hl i hi e => sub (h.2 l hl i hi e)⟩
theorem Early.all (h : a < 16384 * 95) : Early order a := ⟨h, fun _ hl _ _ _ => hl⟩
theorem Early.mask (sub : ls ⊆ order) (m : l ∈ ls) (hi : i < l.len) (e : l.mask i = some a) : Early ls a :=
  have ⟨lt, _, alone⟩ := once l (sub m) i hi a e
  ⟨lt, fun l' hl' i' hi' e' => (alone l' hl' i' hi' e').1 ▸ m⟩
theorem Early.source (s : Source a) : Early ls a := ⟨(meets_source s).2, fun l hl i hi e => absurd s (once l hl i hi a e).2.1⟩
/-- A place of kind k with the number x masks only openings of that kind and number. -/
theorem site_mask {x : ℕ} (hl : l ∈ order) (hi : i < l.len) (hk : k < 4) (hx : x < top k) (e : l.mask i = some (site k x)) :
    kind l = k ∧ number l i = x ∧ low l ≤ x ∧ x < low l + step l * l.len := by
  obtain ⟨k', e⟩ := mask_site e
  obtain ⟨c1, c2, -⟩ := spans l hl k'
  have b := number_lt hi c2
  have := site_inj hk k' hx (by omega) e
  omega
theorem Early.trit (hi : i < 5632) : Early ls (twin (153728 + i) 1) := by
  refine ⟨(twin_lt (by omega) (by omega)).trans (by norm_num), fun l hl n hn e => ?_⟩
  obtain ⟨k, no, lo, up⟩ := site_mask (k := 2) (x := 2 * (153728 + i) + 1) hl hn (by omega) (by unfold top; simp; omega)
    (e.trans (by simp [site, Nat.mul_add_div]))
  obtain rfl | h | h := apart l hl .trits (by decide) (by omega) k
  all_goals simp only [number, low, step, odd, Line.len] at *; omega
theorem Early.key (hj : j < 3) : Early ls (stack 0 j) := by
  refine ⟨(stack_lt (by omega) (by omega)).trans (by norm_num), fun l hl n hn e => ?_⟩
  obtain ⟨k, -, lo, -⟩ := site_mask (k := 0) (x := j) hl hn (by omega) (by unfold top; simp; omega)
    (e.trans (by simp [site, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]))
  cases l <;> simp only [kind, low, reduceCtorEq] at k lo
  omega
theorem not_source_trit (hi : i < 5632) : ¬ Source (twin (153728 + i) 1) := by
  rintro (⟨t, -, -, e⟩ | ⟨n, -, e⟩)
  · have := twin_inj (by omega) (by omega) e; omega
  · exact twin_ne_free (by omega) (by omega) e

/-- The linear forms in the known places other than the squares that the engine opened at once. -/
def Clear (ls : List Line) : Submodule Fp Val := .span Fp (cell '' (known ls \ {a | a ∈ shown}))
theorem known_mono (sub : ls ⊆ ms) : known ls ⊆ known ms := by
  rintro a (e | e | ⟨b, c, hb, hc, e⟩)
  exacts [.inl e, .inr (.inl (e.mono sub)), .inr (.inr ⟨b, c, hb.mono sub, hc.mono sub, e⟩)]
theorem Clear.mono (sub : ls ⊆ ms) : Clear ls ≤ Clear ms :=
  Submodule.span_mono (Set.image_mono (Set.sdiff_subset_sdiff_left (known_mono sub)))
theorem Clear.le : Clear ls ≤ On ls := Submodule.span_mono (Set.image_mono Set.sdiff_subset)
theorem unit_clear : unit ∈ Clear ls :=
  Submodule.subset_span ⟨one, ⟨.inl rfl, fun s => by have := shown_iff.1 s; unfold one at this; omega⟩, rfl⟩
theorem Early.clear (h : Early ls a) : cell a ∈ Clear ls :=
  Submodule.subset_span ⟨a, ⟨.inr (.inl h), fun s => by have := shown_iff.1 s; have := h.1; omega⟩, rfl⟩
theorem Meets.clear (m : Meets a b) (ha : Early ls a) (hb : Early ls b) (ne : a = b → ¬ Source a) : cell (prod a b) ∈ Clear ls :=
  Submodule.subset_span ⟨_, ⟨.inr (.inr ⟨a, b, ha, hb, m, rfl⟩), fun s => ne (m.of_shown s).1 (m.of_shown s).2⟩, rfl⟩
theorem twins_clear {t : ℕ} (ht : t < 343680) (h0 : Early ls (twin t 0)) (h1 : Early ls (twin t 1)) :
    cell (prod (twin t 0) (twin t 1)) ∈ Clear ls :=
  (meets_twin ht).clear h0 h1 fun e => by have := twin_inj (by omega) (by omega) e; omega
theorem trit_square_clear (hi : i < 5632) : cell (prod (twin (153728 + i) 1) (twin (153728 + i) 1)) ∈ Clear ls :=
  (meets_trit (by omega) (by omega)).clear (.trit hi) (.trit hi) fun _ => not_source_trit hi

/-! ## Maps and lists -/
section Maps
variable {S : Submodule Fp Val} {x : ℕ → Val} {N : ℕ}
theorem ntt_mem (e : ∀ n < 256 * N, x n ∈ S) (hi : i < 256 * N) : ntt x i ∈ S :=
  S.sum_mem fun j hj => S.smul_mem _ (e _ (by have := mem_range.1 hj; omega))
theorem intt_mem (e : ∀ n, x n ∈ S) (i) : intt x i ∈ S := S.sum_mem fun _ _ => S.smul_mem _ (e _)
theorem small_mem (e : ∀ n < 256 * 60, x n ∈ S) (i) : smallPoints x i ∈ S :=
  S.sum_mem fun j hj => S.smul_mem _ (ntt_mem e (by have := mem_range.1 hj; omega))
theorem main_mem (e : ∀ n < 256 * 240, x n ∈ S) (i) : mainPoints x i ∈ S :=
  S.sum_mem fun j hj => S.smul_mem _ (S.sum_mem fun a ha => S.smul_mem _
    (ntt_mem e (by have := mem_range.1 hj; have := mem_range.1 ha; omega)))
theorem fromSmall_mem (e : ∀ n < 30464, x n ∈ S) (i) : fromSmall x i ∈ S :=
  intt_mem (fun n => S.sum_mem fun k hk => S.smul_mem _ (e _ (by have := mem_range.1 hk; omega))) i
theorem fromMain_mem (e : ∀ n < 121856, x n ∈ S) (i) : fromMain x i ∈ S :=
  intt_mem (fun n => S.sum_mem fun r hr => S.smul_mem _ (S.sum_mem fun k hk => S.smul_mem _
    (e _ (by have := mem_range.1 hk; have := mem_range.1 hr; omega)))) i
theorem getD_of {α : Type} {P : α → Prop} {x : List α} {d : α} (z : P d) (h : ∀ y ∈ x, P y) (u : ℕ) : P (x.getD u d) := by
  rw [List.getD_eq_getElem?_getD]
  rcases e : x[u]? with _ | y
  exacts [z, h y (List.mem_of_getElem? e)]
/-- Both values of each segment lie in S. -/
def Within (S : Submodule Fp Val) (x : List (Val × Val)) : Prop := ∀ y ∈ x, y.1 ∈ S ∧ y.2 ∈ S
theorem Within.factors {x} (h : Within S x) (u : ℕ) : factors x u ∈ S := by
  have g := getD_of (d := 0) ⟨S.zero_mem, S.zero_mem⟩ h
  refine S.add_mem (g _).2 ?_
  split_ifs
  exacts [(g _).1, (g _).2]
theorem Within.less {x} (h : Within S x) : less x ∈ S := by
  cases x
  exacts [S.zero_mem, (h _ List.mem_cons_self).1]
end Maps

/-! ## Gadgets -/
open Submodule (smul_mem)
theorem bit_clear (s : Source a) : bit V a ∈ Clear ls := smul_mem _ _ (add_mem unit_clear (smul_mem _ _ (Early.source s).clear))
theorem half_clear {f n : ℕ} (hk : f + n + k < 163464) : half V f n k ∈ Clear ls :=
  sub_mem (add_mem (bit_clear (.inr ⟨f + k, by omega, rfl⟩)) (bit_clear (.inr ⟨f + n + k, hk, rfl⟩))) unit_clear
theorem okey_clear (hk : k < 15360) : okey V k ∈ Clear ls := half_clear (by omega)
theorem lockKey_clear (hk : k < 4800) : lockKey V k ∈ Clear ls := half_clear (by omega)
theorem spread_clear (hj : j < 5) (hi : i < 15360) : spread V j i ∈ Clear ls := by
  unfold spread
  split_ifs
  exacts [lockKey_clear (by omega), zero_mem _]
theorem trit_clear (hi : i < 5632) : trit V i ∈ Clear ls :=
  smul_mem _ _ (sub_mem (smul_mem _ _ (Early.trit hi).clear) (smul_mem _ _ (trit_square_clear hi)))
theorem signing_clear (hi : i < 2816) : signing V i ∈ Clear ls :=
  add_mem (trit_clear (by omega)) (smul_mem _ _ (trit_clear (by omega)))
theorem bitOf_clear (hc : c < 6) (hj : j < 44) : bitOf V c j ∈ Clear ls := bit_clear (.inr ⟨_, by omega, rfl⟩)

variable (sub : ls ⊆ order)
include sub
theorem square_clear (m : l ∈ ls) (s : l.Squares = true) (hi : i < l.len) : square V l i ∈ Clear ls := by
  have := blind_fits l (sub m) s
  have e := mask_of_squares s i
  have h := Early.mask sub m hi e
  exact add_mem (add_mem (smul_mem _ _ unit_clear) (smul_mem _ _ h.clear))
    ((meets_free (by omega)).clear h h fun _ => (once l (sub m) i hi _ e).2.1)
theorem both_clear {x y : Val} (m : l ∈ ls) (s : l.Squares = true) (hi : i < l.len) (hx : x ∈ Clear ls) (hy : y ∈ Clear ls) :
    both V l i x y ∈ Clear ls := smul_mem _ _ (sub_mem (sub_mem (square_clear sub m s hi) hx) hy)
theorem times_clear {t : ℕ} (m : l ∈ ls) (hi : 2 * i + 1 < l.len) (ht : t < 343680) (m0 : l.mask (2 * i) = some (twin t 0))
    (m1 : l.mask (2 * i + 1) = some (twin t 1)) : times V l t i ∈ Clear ls :=
  have h0 := Early.mask sub m (by omega) m0
  have h1 := Early.mask sub m hi m1
  add_mem (add_mem (add_mem (smul_mem _ _ unit_clear) (smul_mem _ _ h1.clear)) (smul_mem _ _ h0.clear)) (twins_clear ht h0 h1)
theorem sk_clear (hk : k < 61440) : ∀ s ≤ 3, (∀ j < s, .thin j ∈ ls) → sk V s k ∈ Clear ls
  | 0, _, _ => half_clear (by omega)
  | s + 1, hs, m =>
    have h0 : Early ls (twin (159360 + 61440 * s + k) 0) := .source (.inl ⟨_, by omega, by omega, rfl⟩)
    add_mem (smul_mem _ _ (sk_clear hk s (by omega) fun j hj => m j (by omega))) (smul_mem _ _ (smul_mem _ _
      (add_mem (smul_mem _ _ h0.clear) (twins_clear (by omega) h0 (.mask sub (m s (by omega)) hk rfl)))))
theorem lockOk_clear (hj : j < 5) (m : .lock j ∈ ls) (i) : lockOk V j i ∈ Clear ls :=
  fromSmall_mem (fun n hn => times_clear sub m (show _ < 60928 by omega) (by omega)
    (by simp only [Line.mask, show 2 * n / 2 = n by omega, show 2 * n % 2 = 0 by omega])
    (by simp only [Line.mask, show (2 * n + 1) / 2 = n by omega, show (2 * n + 1) % 2 = 1 by omega])) i
theorem skSquare_clear (m : .points ∈ ls) (i) : skSquare V i ∈ Clear ls := fromMain_mem (fun _ hn => square_clear sub m rfl hn) i
theorem cube_clear (m : .trits ∈ ls) (hi : i < 5632) : cube V i ∈ Clear ls :=
  add_mem (smul_mem _ _ (Early.trit hi).clear) (twins_clear (by omega) (.mask sub m hi rfl) (.trit hi))
theorem gram_clear (m : .mirror ∈ ls) (i) : gram V i ∈ Clear ls := by
  have one (n) (hn : n < 1408) : times V .mirror (152320 + n) n ∈ Clear ls := times_clear sub m (show _ < 2816 by omega) (by omega)
    (by simp only [Line.mask, show 2 * n / 2 = n by omega, show 2 * n % 2 = 0 by omega])
    (by simp only [Line.mask, show (2 * n + 1) / 2 = n by omega, show (2 * n + 1) % 2 = 1 by omega])
  exact intt_mem (fun n => sum_mem fun b hb => smul_mem _ _ (one _ (by have := mem_range.1 hb; split <;> omega))) i
theorem digits_clear (hc : c < 6) (m : .pairs c ∈ ls) (k) : Within (Clear ls) (digits V c k) := fun y hy => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
  have hi : i < 22 := by simpa using hi
  have u : bitOf V c (2 * i + 1) ∈ Clear ls := bitOf_clear hc (by omega)
  have v : bitOf V c (2 * i) ∈ Clear ls := bitOf_clear hc (by omega)
  have w : pair V c i ∈ Clear ls := both_clear sub m rfl hi u v
  have is := getD_of (P := (· ∈ Clear ls)) (zero_mem _) (List.forall_mem_cons.2 ⟨add_mem (sub_mem (sub_mem unit_clear u) v) w,
    List.forall_mem_cons.2 ⟨sub_mem v w, List.forall_mem_cons.2 ⟨sub_mem u w, List.forall_mem_singleton.2 w⟩⟩⟩)
  dsimp only
  exact ⟨sum_mem fun d _ => is d, is _⟩
theorem join_clear (m : l ∈ ls) (s : l.Squares = true) : ∀ (x : List (Val × Val)) (i : ℕ), i + x.length ≤ l.len + 1 →
    Within (Clear ls) x → Within (Clear ls) (join V l i x)
  | [], _, _, h => h
  | [_], _, _, h => by simpa only [join] using h
  | x :: y :: rest, i, hi, h => by
    simp only [List.length_cons] at hi
    have hx := h x (by simp); have hy := h y (by simp)
    rw [join]
    refine List.forall_mem_cons.2 ⟨⟨add_mem hx.1 (both_clear sub m s (by omega) hx.2 hy.1), ?_⟩,
      join_clear m s rest (i + 2) (by omega) fun z hz => h z (by simp [hz])⟩
    split_ifs with e
    exacts [zero_mem _, both_clear sub m s (by have := List.length_pos_iff.2 e; omega) hx.2 hy.2]
theorem segments_clear {L : ℕ → Line} {n : ℕ} (hc : c < n) (len : ∀ r, (L r).len = n * joins r) (s : ∀ r, (L r).Squares = true)
    {x : List (Val × Val)} (hx : x.length = 22) (h : Within (Clear ls) x) :
    ∀ r ≤ 5, (∀ j < r, L j ∈ ls) → Within (Clear ls) (segments V L c x r)
  | 0, _, _ => h
  | r + 1, hr, m => by
    have : joins r * (c + 1) ≤ joins r * n := Nat.mul_le_mul_left _ hc
    rw [Nat.mul_succ, Nat.mul_comm _ n] at this
    exact join_clear sub (m r (by omega)) (s r) _ _ (by rw [segments_len V L c hx r (by omega), len]; omega)
      (segments_clear hc len s hx h r (by omega) fun j hj => m j (by omega))
theorem ranges_clear (hc : c < 6) (p : .pairs c ∈ ls) {r : ℕ} (hr : r ≤ 5) (m : ∀ j < r, .range j ∈ ls) :
    Within (Clear ls) (ranges V c r) :=
  segments_clear sub hc (fun _ => rfl) (fun _ => rfl) (by simp [digits]) (digits_clear sub hc p _) r hr m
theorem ends_clear {e : ℕ} (he : e < 4) (p : ∀ c < 6, .pairs c ∈ ls) {r : ℕ} (hr : r ≤ 5) (m : ∀ j < r, .ends j ∈ ls) :
    Within (Clear ls) (ends V e r) :=
  segments_clear sub he (fun _ => rfl) (fun _ => rfl) (by simp [digits])
    (digits_clear sub (chosen_lt V _) (p _ (chosen_lt V _)) _) r hr m
theorem tested_clear (a : .mirror ∈ ls) (b : .norm ∈ ls) (d : .squares ∈ ls) (x) : tested V x ∈ Clear ls := by
  unfold tested
  split_ifs
  · exact sum_mem fun i hi => square_clear sub b rfl (mem_range.1 hi)
  · exact add_mem (smul_mem _ _ (gram_clear sub a 0)) (sum_mem fun i hi => square_clear sub d rfl (mem_range.1 hi))
theorem passes_clear {x : ℕ} (hx : x < 2) (p : ∀ c < 6, .pairs c ∈ ls) (m : ∀ j < 5, .ends j ∈ ls) : passes V x ∈ Clear ls := by
  refine add_mem (sub_mem (ends_clear sub (by omega) p le_rfl m).less (ends_clear sub (by omega) p le_rfl m).less) ?_
  split_ifs
  exacts [unit_clear, zero_mem _]
theorem value_clear (r : Reads ls l) (hi : i < l.len) : value V l i ∈ Clear ls := by
  cases l <;> simp only [value, Line.len, Reads] at r hi ⊢
  case links => exact (Early.key (by omega)).clear
  case trits => exact trit_square_clear hi
  case thin => exact sk_clear sub hi _ r.1 r.2
  case tie f c =>
    unfold secret
    rcases r with r | r | r | r | r | r | r <;> split_ifs <;> first | omega | skip
    · exact sk_clear sub ‹_› 3 le_rfl r.2
    · exact skSquare_clear sub r.2.2 _
    · exact okey_clear (by omega)
    · exact lockKey_clear (by omega)
    · exact lockOk_clear sub (by omega) (r.2.2 _ (by omega)) _
    · exact signing_clear (by omega)
    · exact gram_clear sub r.2.2 _
    · exact passes_clear sub (by omega) r.2.2.1 r.2.2.2.2.2
  case lock =>
    refine small_mem (fun n hn => ?_) _
    split_ifs
    exacts [spread_clear r hn, okey_clear hn]
  case pairs => exact add_mem (bitOf_clear r (by omega)) (bitOf_clear r (by omega))
  case cubes => exact cube_clear sub r hi
  case range => exact (ranges_clear sub (div_joins hi) (r.2.1 _ (div_joins hi)) r.1.le r.2.2).factors _
  case mirror => exact ntt_mem (N := 11) (fun n hn => signing_clear hn) (by split <;> omega)
  case points => exact main_mem (fun n hn => sk_clear sub hn 3 le_rfl r) _
  case squares => exact gram_clear sub r _
  case norm => exact skSquare_clear sub r _
  case good => exact (ranges_clear sub hi (r.1 _ hi) le_rfl r.2).less
  case masked =>
    exact add_mem (tested_clear sub r.1 r.2.1 r.2.2.1 _) (sum_mem fun j hj => smul_mem _ _ (bitOf_clear (chosen_lt V _) (mem_range.1 hj)))
  case ends => exact (ends_clear sub (div_joins hi) r.2.1 r.1.le r.2.2.2.2).factors _
end Graupel.Keygen.Program
