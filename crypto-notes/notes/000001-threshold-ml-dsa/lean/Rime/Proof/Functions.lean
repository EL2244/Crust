import Rime.Model.Functions
namespace Rime
open Finset Function
open Common (q Fq Vec Mat Pair unif)
variable {n : ℕ}

theorem unif_map_equiv {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (unif α).map e = unif β := by
  classical
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun a ha => if_neg fun h => ha (by rw [h, e.symm_apply_apply])]
  simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
theorem unif_map_invol {α : Type} [Fintype α] [Nonempty α] {f : α → α} (h : Involutive f) : (unif α).map f = unif α :=
  unif_map_equiv h.toPerm
theorem xor_comm (a b : B n) : xor a b = xor b a := funext fun _ => Fin.ext (Nat.xor_comm ..)
@[simp] theorem xor_xor (a b : B n) : xor (xor a b) b = a :=
  funext fun _ => Fin.ext (by simp [xor])
@[simp] theorem xor_xor_left (a b : B n) : xor a (xor a b) = b := by rw [xor_comm, xor_comm a b, xor_xor]
theorem xor_invol (b : B n) : Involutive (xor · b) := fun a => xor_xor a b
theorem xor_invol_left (a : B n) : Involutive (xor a) := fun b => xor_xor_left a b
theorem unif_xor_left (a : B n) : (unif (B n)).map (xor a) = unif (B n) := unif_map_invol (xor_invol_left a)
theorem Wide.xor_comm (a b : Wide) : a.xor b = b.xor a := funext fun _ => Fin.ext (Nat.xor_comm ..)
@[simp] theorem Wide.xor_xor (a b : Wide) : Wide.xor (Wide.xor a b) b = a :=
  funext fun _ => Fin.ext (by simp [Wide.xor])
@[simp] theorem Wide.xor_xor_left (a b : Wide) : Wide.xor a (Wide.xor a b) = b := by
  rw [Wide.xor_comm, Wide.xor_comm a b, Wide.xor_xor]

theorem val_lt_q (x : Fq) : x.val < q := ZMod.val_lt x
theorem Wide.of_val (v : Vec 6 Fq) (i) : (Wide.of v i).val = (v i).val :=
  Nat.mod_eq_of_lt ((val_lt_q _).trans (by norm_num [q]))
@[simp] theorem Wide.read_of (v : Vec 6 Fq) : Wide.read (Wide.of v) = some v := by
  unfold Wide.read
  rw [if_pos fun i => by rw [Wide.of_val]; exact val_lt_q _]
  exact congrArg some (funext fun i => by rw [Wide.of_val, ZMod.natCast_zmod_val])
theorem Wide.of_injective : Injective Wide.of := fun a b h => by simpa using congrArg Wide.read h
theorem le_bits (t : ℕ) : 1023 * t < 2 ^ bits t := Nat.lt_size_self _
theorem lt_pow_bits {t : ℕ} (ht : 0 < t) : 1024 ≤ 2 ^ bits t := by have := le_bits t; omega
theorem wrap_val {t : ℕ} (ht : 0 < t) (h : High) (i) : (High.wrap (t := t) h i).val = (h i).val :=
  ZMod.val_natCast_of_lt ((h i).2.trans_le (lt_pow_bits ht))
theorem unwrap_wrap {t : ℕ} (ht : 0 < t) (h : High) : unwrap (High.wrap (t := t) h) = some h := by
  unfold unwrap
  rw [if_pos fun i => by rw [wrap_val ht]; exact (h i).2]
  exact congrArg some (funext fun i => Fin.ext (by simp [wrap_val ht]))
theorem encodeHigh_val (w : Vec 6 Fq) (i) : (encodeHigh w i).val = (w i).val / 2 ^ 13 := by
  have := val_lt_q (w i)
  exact Nat.mod_eq_of_lt (by unfold q at this; omega)

section
variable (K : ℕ) (pick : Key)
theorem left_sublist : (left K pick).Sublist (List.finRange (K + 4)) := by
  simp only [left, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil]
  exact (List.eraseIdx_sublist ..).trans <| (List.eraseIdx_sublist ..).trans <| (List.eraseIdx_sublist ..).trans
    (List.eraseIdx_sublist ..)
theorem length_left : (left K pick).length = K := by
  have step : ∀ (l : List (Fin (K + 4))) (m x : ℕ), l.length = m + 1 → (l.eraseIdx (x % l.length)).length = m :=
    fun l m x h => by rw [List.length_eraseIdx_of_lt (Nat.mod_lt _ (by omega)), h]; rfl
  simp only [left, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil]
  exact step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ (List.length_finRange))))
theorem left_sorted : (left K pick).Pairwise (· < ·) := (List.pairwise_lt_finRange _).sublist (left_sublist K pick)
theorem live_eq (k : Fin K) : live K pick k = (left K pick)[k.val]'(by rw [length_left]; exact k.2) :=
  List.getD_eq_getElem ..
theorem live_strictMono : StrictMono (live K pick) := fun a b h => by
  rw [live_eq, live_eq]; exact List.pairwise_iff_getElem.1 (left_sorted K pick) _ _ _ _ h
theorem live_injective : Injective (live K pick) := (live_strictMono K pick).injective
theorem mem_left (i : Fin (K + 4)) : i ∈ left K pick ↔ ∃ k, live K pick k = i := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
    exact ⟨⟨k, by rwa [length_left] at hk⟩, live_eq ..⟩
  · rintro ⟨k, rfl⟩
    rw [live_eq]; exact List.getElem_mem _
theorem mem_audited (i : Fin (K + 4)) : i ∈ audited K pick ↔ ∀ k, live K pick k ≠ i := by
  simp [audited, mem_left]
theorem live_not_audited (k : Fin K) : live K pick k ∉ audited K pick := fun h => (mem_audited K pick _).1 h k rfl
theorem audited_sorted : (audited K pick).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange _).sublist List.filter_sublist
theorem length_audited : (audited K pick).length = 4 := by
  classical
  have h1 := (audited_sorted K pick).imp (fun h => ne_of_lt h)
  have e : (audited K pick).toFinset = univ \ univ.image (live K pick) := by
    ext i; simp [mem_audited]
  have := List.toFinset_card_of_nodup h1
  rw [e, card_univ_sdiff, card_image_of_injective _ (live_injective K pick)] at this
  simp at this; omega
end

section
variable {α : Type} (f : α → ℤ)
theorem least_foldl (l : List α) (b : α) : ∃ a, l.foldl (fun b a => some (b.elim a fun b => if f a < f b then a else b))
    (some b) = some a ∧ (a = b ∨ a ∈ l) ∧ f a ≤ f b ∧ ∀ x ∈ l, f a ≤ f x := by
  induction l generalizing b with
  | nil => exact ⟨b, rfl, .inl rfl, le_rfl, by simp⟩
  | cons x l ih =>
    obtain ⟨a, e, m, h, h'⟩ := ih (if f x < f b then x else b)
    refine ⟨a, e, ?_, ?_, ?_⟩
    · rcases m with m | m
      · split_ifs at m <;> simp [m]
      · simp [m]
    · split_ifs at h <;> omega
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · split_ifs at h <;> omega
      · exact h' y hy
theorem least_cons (x : α) (l : List α) : ∃ a, least (x :: l) f = some a ∧ a ∈ x :: l ∧ ∀ y ∈ x :: l, f a ≤ f y := by
  obtain ⟨a, e, m, h, h'⟩ := least_foldl f l x
  exact ⟨a, e, List.mem_cons.2 m, List.forall_mem_cons.2 ⟨h, h'⟩⟩
theorem least_spec {l : List α} {a : α} (h : least l f = some a) : a ∈ l ∧ ∀ y ∈ l, f a ≤ f y := by
  cases l with
  | nil => cases h
  | cons x l => obtain ⟨b, e, m⟩ := least_cons f x l; rw [e] at h; exact Option.some.inj h ▸ m
theorem least_eq_none {l : List α} : least l f = none ↔ l = [] := by
  cases l with
  | nil => simp [least]
  | cons x l => obtain ⟨b, e, -⟩ := least_cons f x l; simp [e]
end
theorem choose_admissible {hidden t C c m} (h : choose hidden t C c = some m) : admissible (c m) = true :=
  (List.mem_filter.1 (least_spec _ h).1).2
theorem choose_eq_none {hidden t C c} : choose hidden t C c = none ↔ ∀ m, admissible (c m) = false := by
  unfold choose; rw [least_eq_none]; simp [List.filter_eq_nil_iff]
theorem nearest_nodup (off : Vec 6 ℤ) : (nearest off).Nodup :=
  ((List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_finRange _)).sublist (List.take_sublist ..)
theorem length_nearest (off : Vec 6 ℤ) : (nearest off).length = 3 := by simp [nearest]
theorem flip_near {near : List (Fin (6 * 256))} (hn : near.Nodup) (off : Vec 6 ℤ) (m : Fin 8) (e : Fin 3)
    (he : e.val < near.length) :
    flip near off m near[e.val] = if m.val.testBit e then (if 0 ≤ off near[e.val] then 1 else -1) else 0 := by
  unfold flip
  congr 1
  refine propext ⟨fun ⟨e', h, h'⟩ => ?_, fun h => ⟨e, h, List.getElem?_eq_getElem he⟩⟩
  obtain ⟨he', h''⟩ := List.getElem?_eq_some_iff.1 h'
  rwa [← show e' = e from Fin.ext (hn.getElem_inj_iff.1 h'')]
theorem flip_cases (near off m p) : flip near off m p = 0 ∨ p ∈ near ∧ (flip near off m p = 1 ∨ flip near off m p = -1) := by
  unfold flip
  split_ifs with h h'
  · obtain ⟨e, -, h⟩ := h; exact .inr ⟨List.mem_of_getElem? h, .inl rfl⟩
  · obtain ⟨e, -, h⟩ := h; exact .inr ⟨List.mem_of_getElem? h, .inr rfl⟩
  · exact .inl rfl
theorem flips_injective (off : Vec 6 ℤ) (w : Vec 6 (ZMod 16)) :
    Injective fun (m : Fin 8) (p : Fin (6 * 256)) => w p + (flip (nearest off) off m p : ℤ) := by
  intro m m' h
  have bit : ∀ e : Fin 3, m.val.testBit e = m'.val.testBit e := fun e => by
    have he : e.val < (nearest off).length := by rw [length_nearest]; exact e.2
    have := add_left_cancel (congrFun h (nearest off)[e.val])
    rw [flip_near (nearest_nodup off) off m e he, flip_near (nearest_nodup off) off m' e he] at this
    revert this
    cases m.val.testBit e <;> cases m'.val.testBit e <;> split_ifs <;> simp_all <;> decide
  exact (by decide : ∀ m m' : Fin 8, (∀ e : Fin 3, m.val.testBit e = m'.val.testBit e) → m = m') m m' bit
theorem cells_injective (A : Mat) (hidden : ℕ) (W : Vec 6 Fq) : Injective (cells A hidden W).w1 :=
  flips_injective _ _
end Rime
