import Refine.NunatakCores.Proof.Keygen.Calls
/-! # The program of a key generation, call by call -/
noncomputable section
namespace Refine.NunatakCores.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Classical
open Refine.NunatakCores.Proof
open seed_engine (Abort)
open seed_engine.program (Plan Wire Public Form Family Program Parties)
open seed_engine.keys (Terms Keys)
open nunatak_cores.profile (Profile)
open Build hiding slotOf

variable {p : Profile} {t : Terms} {c : Program} {k : ℕ}

theorem Row.valid (h : Row p) (hs : Serves t p) : Valid t := by
  obtain ⟨a, b, d⟩ := hs
  have := h.f_le; have := h.holders; have := h.slots_le; have := h.slots
  unfold Valid; rw [a, b, d]; omega
/-- Each slot holds a place of a block. -/
theorem Row.words_pos (h : Row p) {s : ℕ} (hs : s < p.slots.val) : words p s < words p (s + 1) := by
  have b := h.block_eq
  have l := h.lines_le
  have : s * each p (block p) ∈ inSlot p (block p) s := by
    have big : (p.slots.val - 1) * (p.slots.val - 1) < groups p (block p) := by
      have f := h.f_le
      have g : 64 ≤ groups p (block p) := by unfold groups; rw [Nat.le_div_iff_mul_le (by omega)]; omega
      rcases h.slots with e | ⟨e, -⟩
      · rw [e]; omega
      · by_cases c : p.f.val = 8
        · have : lines p = 3 := by
            have := h.digits
            unfold lines chain; rw [if_neg (by omega), c, show decide (1 < p.slots.val) = true from decide_eq_true (by omega)]; rfl
          have g : 65 ≤ groups p (block p) := by unfold groups; rw [this, Nat.le_div_iff_mul_le (by omega)]; omega
          rw [e, c]; omega
        · rw [e, Nat.add_sub_cancel]; have : p.f.val * p.f.val ≤ 7 * 7 := Nat.mul_le_mul (by omega) (by omega); omega
    have one := h.slots_le
    obtain ⟨κ, e⟩ : ∃ κ, p.slots.val = κ + 1 := ⟨p.slots.val - 1, by omega⟩
    have lt : s * each p (block p) < groups p (block p) := by
      unfold each
      rw [e] at big hs ⊢
      have d := Nat.div_mul_le_self (groups p (block p) + (κ + 1) - 1) (κ + 1)
      generalize (groups p (block p) + (κ + 1) - 1) / (κ + 1) = x at *
      generalize groups p (block p) = g at *
      rw [Nat.add_sub_cancel] at big
      have d : x * (κ + 1) ≤ g + κ := by omega
      have : s * x ≤ κ * x := Nat.mul_le_mul_right _ (by omega)
      by_contra c
      nlinarith
    have pos : 0 < each p (block p) := by unfold each; exact Nat.div_pos (by omega) (by omega)
    have le : groups p (block p) ≤ block p := by unfold groups; exact Nat.div_le_of_le_mul (by
      obtain ⟨m, e⟩ : ∃ m, lines p = m + 1 := ⟨lines p - 1, by omega⟩
      rw [e]; have : m ≤ m * block p := Nat.le_mul_of_pos_right _ (by omega); rw [Nat.succ_mul]; omega)
    simp only [inSlot, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, by rw [slotOf, Nat.mod_eq_of_lt lt, Nat.mul_div_cancel _ pos]⟩
  have := List.length_pos_of_mem this
  have : 0 < p.stages.val * (inSlot p (block p) s).length := Nat.mul_pos (by omega) this
  rw [words_succ]; omega

theorem all_val (h : Row p) : (all p).val = 2 ^ p.n.val - 1 := low_val h.n_le.2
theorem one_slot (hs : Serves t p) : t.slots.val = 1 ∨ (parties p).folds = false := by
  rw [hs.2.2]; by_cases c : p.slots.val = 1
  · exact .inl c
  · exact .inr (by simp [parties, c])
theorem start (h : Row p) (hs : Serves t p) : St p t (begun p.sealed t (parties p) (all p)) 1 := by
  have n := h.n_le; have f := h.f_le
  have c1 : card (all p) = p.n.val := card_low n.2
  have c2 : card (first p) = p.f.val + 1 := card_low (by unfold T; omega)
  have c3 : p.f.val < card (few p) ∧ (few p).val < 2 ^ p.n.val := by
    have : 2 ^ T p ≤ 2 ^ p.n.val := Nat.pow_le_pow_right (by norm_num) (by unfold T; omega)
    have : 0 < 2 ^ T p := by positivity
    unfold few; split
    · rw [c1, all_val h]; omega
    · rw [c2, first, low_val (by unfold T; omega)]; omega
  refine ⟨(begun_built (Row.valid h hs) (one_slot hs)).mono (by norm_num) (by norm_num), begun_ok ?_ fun _ => ⟨Nat.and_self _, by rw [hs.2.1, c1]; omega⟩,
    ⟨rfl, rfl⟩, ⟨vec_nil, vec_nil⟩, fun s hs => ?_, fun s hs => ?_, by simp [begun, Build.new], rfl⟩
  · obtain ⟨a, b, d⟩ := hs
    simp only [Build.new, Bool.not_eq_false', decide_eq_true_eq, parties, a, b, d, c1, zero_val, Nat.or_zero, Nat.and_zero,
      Build.Within, Nat.and_self, all_val h, decide_eq_false_iff_not]
    have pos : 0 < 2 ^ p.n.val := by positivity
    refine ⟨by omega, trivial, trivial, ?_, n.1, c3.1, ?_, ?_⟩
    · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt c3.2]
    · rcases h.slots with e | e
      · exact .inl e
      · exact .inr (by omega)
    · rcases h.slots with e | e
      · exact .inl e
      · exact .inr trivial
  · simp [begun, Build.new] at hs
  · simp [begun, Build.new] at hs
theorem St.wide (g : St p t c k) (h : Row p) (hs : Serves t p) (x : Prop) :
    Panel c (all p) x ∧ (all p).val ≠ 0 ∧ Build.Within (all p) c.plan.parties.preparers := by
  have n := h.n_le
  have : 2 ^ 1 ≤ 2 ^ p.n.val := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨?_, by rw [all_val h]; omega, by rw [g.fixed.2]; exact Nat.and_self _⟩
  unfold Panel; rw [g.fixed.1, hs.2.1, show card (all p) = p.n.val from card_low n.2]; split_ifs <;> omega
theorem St.narrow (g : St p t c k) (h : Row p) (hs : Serves t p) (a : Wire) :
    Panel c (first p) ((linear a).products.val ≠ []) ∧ (first p).val ≠ 0 ∧ Build.Within (first p) c.plan.parties.preparers := by
  have n := h.n_le
  have e : (first p).val = 2 ^ T p - 1 := low_val (by unfold T; omega)
  have : 2 ^ 1 ≤ 2 ^ T p := Nat.pow_le_pow_right (by norm_num) (by unfold T; omega)
  have : 2 ^ T p ≤ 2 ^ p.n.val := Nat.pow_le_pow_right (by norm_num) (by unfold T; omega)
  refine ⟨?_, by rw [e]; omega, ?_⟩
  · unfold Panel
    rw [g.fixed.1, hs.2.1, show card (first p) = T p from card_low (by unfold T; omega), if_neg (by simp [linear])]
    unfold T; omega
  · rw [g.fixed.2]
    show _ &&& (all p).val = _
    rw [e, all_val h, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
theorem St.few (g : St p t c k) (h : Row p) (hs : Serves t p) (a : Wire) :
    Panel c (few p) ((linear a).products.val ≠ []) ∧ (few p).val ≠ 0 ∧ Build.Within (few p) c.plan.parties.preparers := by
  unfold Keygen.few; split
  exacts [g.wide h hs _, g.narrow h hs a]
theorem St.known (g : St p t c k) (h : Row p) {v : ℕ} (hv : v < p.n.val) :
    Admits c (.Known (word v) (set 0)) ∧ (knows c (.Known (word v) (set 0))).val = 2 ^ v := by
  have n := h.n_le
  have e : (word v).val = v := word_val (by omega)
  have : 2 ^ v < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  refine ⟨⟨by omega, ?_, by simp [Build.Within, zero_val], by simp [card, zero_val, members], by simp [zero_val]⟩, ?_⟩
  · rw [g.fixed.2, e]; show (all p).val.testBit v = true
    rw [all_val h, Nat.testBit_two_pow_sub_one]; simpa using hv
  · show (set _).val = _
    rw [e, Nat.mod_eq_of_lt (by omega), set_val this]

/-! ## The loops -/
def part (p : Profile) (v s : ℕ) : Makes Wire := do
  modify (turnTo (word s))
  source (.Known (word v) (set 0)) .K (word (words p (s + 1) - words p s))
def tag (p : Profile) (v : ℕ) : Makes (Wire × List Wire) := do
  let tag ← source (.Known (word v) (set 0)) .F (word 256)
  let parts ← (List.range p.slots.val).mapM (part p v)
  pure (tag, parts)
def sigma (p : Profile) (scaled : Wire) (x : Wire × List Wire) : Makes Wire := keep (product x.1 scaled) (all p) (word 0)
theorem part_run (v s : ℕ) : part p v s c = source (.Known (word v) (set 0)) .K (word (words p (s + 1) - words p s)) (turnTo (word s) c) := rfl
theorem tag_run (v : ℕ) : tag p v c = let a := source (.Known (word v) (set 0)) .F (word 256) c
    let b := (List.range p.slots.val).mapM (part p v) a.2; ((a.1, b.1), b.2) := rfl

def IsPart (p : Profile) (c : Program) (v : ℕ) (w : Wire × ℕ) : Prop :=
  Is c w.1 .K (words p (w.2 + 1) - words p w.2) 0 (2 ^ v) w.2 ∧ Sourced c w.1 (.Known (word v) (set 0))
def IsTag (p : Profile) (c : Program) (x : (Wire × List Wire) × ℕ) : Prop :=
  (Is c x.1.1 .F 256 0 (2 ^ x.2) 0 ∧ Sourced c x.1.1 (.Known (word x.2) (set 0))) ∧ x.1.2.length = p.slots.val ∧
    ∀ w ∈ x.1.2.zipIdx, IsPart p c x.2 w
theorem IsPart.mono {c'} (e : Extends c c') {v w} (h : IsPart p c v w) : IsPart p c' v w := ⟨h.1.mono e, h.2.mono e⟩
theorem IsTag.mono {c'} (e : Extends c c') {x} (h : IsTag p c x) : IsTag p c' x :=
  ⟨⟨h.1.1.mono e, h.1.2.mono e⟩, h.2.1, fun w hw => (h.2.2 w hw).mono e⟩
theorem mem_zipIdx_snoc {α : Type} {l : List α} {x : α} {w : α × ℕ} (h : w ∈ (l ++ [x]).zipIdx) : w ∈ l.zipIdx ∨ w = (x, l.length) := by
  simpa [List.zipIdx_append] using h

section
variable (h : Row p) (hs : Serves t p)
include h hs
theorem part_step (g : St p t c k) (hk : k + 1 < 2 ^ 15) {v s : ℕ} (hv : v < p.n.val) (hs' : s < p.slots.val) :
    May c (.turnTo (word s)) ∧ May (turnTo (word s) c) (.source (.Known (word v) (set 0)) .K (word (words p (s + 1) - words p s))) ∧
    St p t (part p v s c).2 (k + 2) ∧ Extends c (part p v s c).2 ∧ IsPart p (part p v s c).2 v ((part p v s c).1, s) := by
  have f := h.f_le; have := h.slots_le; have w := h.words_le; have := words_mono p (show s + 1 ≤ p.slots.val from hs')
  have pos := Row.words_pos h hs'
  obtain ⟨m, g1, e1, s1⟩ := g.turn (by omega) (s := s) (hs.2.2 ▸ hs') (by omega)
  obtain ⟨ad, kn⟩ := g1.known h hv
  obtain ⟨m2, g2, e2, -, i, o⟩ := g1.source hk (ring := .K) (n := words p (s + 1) - words p s) (.inr (.inr (.inl rfl))) (by omega)
    (by simp only [room]; omega) ad
  rw [kn, slotAt, if_neg (by simp), s1] at i
  exact ⟨m, m2, g2, e1.trans e2, i, o⟩
theorem parts_to (g : St p t c k) (hk : k + 40 < 2 ^ 15) {v : ℕ} (hv : v < p.n.val) : ∀ j ≤ p.slots.val,
    let r := (List.range j).mapM (part p v) c
    St p t r.2 (k + 2 * j) ∧ Extends c r.2 ∧ r.1.length = j ∧ ∀ w ∈ r.1.zipIdx, IsPart p r.2 v w := by
  have f := h.f_le; have := h.slots_le
  intro j hj
  induction j with
  | zero => exact ⟨g, .refl _, rfl, fun w hw => nomatch hw⟩
  | succ j ih =>
    obtain ⟨g1, e1, l1, a1⟩ := ih (by omega)
    obtain ⟨-, -, g2, e2, a2⟩ := part_step h hs g1 (by omega) hv (show j < _ from hj)
    rw [List.range_succ, mapM_snoc]
    refine ⟨g2, e1.trans e2, by simp [l1], fun w hw => ?_⟩
    rcases mem_zipIdx_snoc hw with y | rfl
    · exact (a1 w y).mono e2
    · rw [l1]; exact a2
theorem tag_step (g : St p t c k) (hk : k + 41 < 2 ^ 15) {v : ℕ} (hv : v < p.n.val) :
    May c (.source (.Known (word v) (set 0)) .F (word 256)) ∧ St p t (source (.Known (word v) (set 0)) .F (word 256) c).2 (k + 1) ∧
    St p t (tag p v c).2 (k + (1 + 2 * p.slots.val)) ∧ Extends c (tag p v c).2 ∧ IsTag p (tag p v c).2 ((tag p v c).1, v) := by
  obtain ⟨ad, kn⟩ := g.known h hv
  obtain ⟨m, g1, e1, -, i, o⟩ := g.source (by omega) (ring := .F) (n := 256) (.inr (.inr (.inr rfl))) (by norm_num) (by simp [room]) ad
  obtain ⟨g2, e2, l, a⟩ := parts_to h hs g1 (by omega) hv _ le_rfl
  rw [kn, slotAt, if_pos (by simp)] at i
  exact ⟨m, g1, by rw [← Nat.add_assoc]; exact g2, e1.trans e2, ⟨i.mono e2, o.mono e2⟩, l, a⟩
theorem tags_to (g : St p t c k) (hk : k ≤ 100) : ∀ j ≤ p.n.val, let r := (List.range j).mapM (tag p) c
    St p t r.2 (k + j * (1 + 2 * p.slots.val)) ∧ Extends c r.2 ∧ r.1.length = j ∧ ∀ x ∈ r.1.zipIdx, IsTag p r.2 x := by
  have f := h.f_le; have := h.slots_le; have := h.n_le
  intro j hj
  induction j with
  | zero => exact ⟨by rw [Nat.zero_mul]; exact g, .refl _, rfl, fun w hw => nomatch hw⟩
  | succ j ih =>
    obtain ⟨g1, e1, l1, a1⟩ := ih (by omega)
    obtain ⟨-, -, g2, e2, a2⟩ := tag_step h hs g1 (by nlinarith) (show j < _ from hj)
    rw [List.range_succ, mapM_snoc]
    refine ⟨by rw [Nat.succ_mul, ← Nat.add_assoc]; exact g2, e1.trans e2, by simp [l1], fun w hw => ?_⟩
    rcases mem_zipIdx_snoc hw with y | rfl
    · exact (a1 w y).mono e2
    · rw [l1]; exact a2
theorem sigma_step (g : St p t c k) (hk : k < 2 ^ 15) {scaled : Wire} {x : Wire × List Wire} {u : ℕ} (hx : Is c x.1 .F 256 0 u 0)
    (hy : Is c scaled .F 256 2 0 0) : May c (.keep (product x.1 scaled) (all p) (word 0)) ∧ St p t (sigma p scaled x c).2 (k + 1) ∧
    Extends c (sigma p scaled x c).2 ∧ (sigma p scaled x c).2.slot = c.slot ∧ Is (sigma p scaled x c).2 (sigma p scaled x c).1 .F 256 3 0 0 ∧
    OpIs (sigma p scaled x c).2 (sigma p scaled x c).1 .Shown :=
  g.keep hk (flat_product hx hy g.built.sound) (by simp [slotAt]) (by norm_num) (by simp [room]) (by norm_num) (g.wide h hs _)
theorem sigmas_to (g : St p t c k) {scaled : Wire} (hy : Is c scaled .F 256 2 0 0) (l : List (Wire × List Wire))
    (hk : k + l.length < 2 ^ 15) (hl : ∀ x ∈ l, ∃ u, Is c x.1 .F 256 0 u 0) : let r := l.mapM (sigma p scaled) c
    St p t r.2 (k + l.length) ∧ Extends c r.2 ∧ r.2.slot = c.slot ∧ r.1.length = l.length ∧
      ∀ w ∈ r.1, Is r.2 w .F 256 3 0 0 ∧ OpIs r.2 w .Shown := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨g, .refl _, rfl, rfl, fun w hw => nomatch hw⟩
  | append_singleton l x ih =>
    rw [List.length_append, List.length_singleton] at hk ⊢
    obtain ⟨g1, e1, s1, l1, a1⟩ := ih (by omega) fun y hy => hl y (List.mem_append_left _ hy)
    obtain ⟨u, hx⟩ := hl x (by simp)
    obtain ⟨-, g2, e2, s2, a2⟩ := sigma_step h hs g1 (by omega) (hx.mono e1) (hy.mono e1)
    rw [mapM_snoc]
    refine ⟨g2, e1.trans e2, s2.trans s1, by simp [l1], fun w hw => ?_⟩
    rcases List.mem_append.1 hw with y | y
    exacts [⟨(a1 w y).1.mono e2, (a1 w y).2.mono e2⟩, List.mem_singleton.1 y ▸ a2]
end

end Refine.NunatakCores.Keygen
