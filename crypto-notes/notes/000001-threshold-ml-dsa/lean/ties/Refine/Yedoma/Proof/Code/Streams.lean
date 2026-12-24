import Refine.Yedoma.Statement.Code
import Refine.SeedEngine.Proof.Plan.Facts
/-! # Draws from dense streams -/
noncomputable section
namespace Refine.Yedoma.Joined.Dry
open Aeneas Aeneas.Std Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (keys.Keys)
open seed_engine.program (Plan Step)
open Refine.Mldsa (read)
open Common (Bytes)
variable {t : Tape}

/-! ## Values in turn -/
/-- The draw from place i on ends within c bytes, if these lie under 2^56. -/
def Within {α : Type} (i c : ℕ) (a : Option (α × ℕ)) : Prop := ∃ x, a = some x ∧ (i + c ≤ 2 ^ 56 → x.2 ≤ i + c)
theorem Within.map {α β : Type} {i c c' : ℕ} {a : Option (α × ℕ)} (h : Within i c a) (f : α → β) (e : c ≤ c') :
    Within i c' (a.map fun r => (f r.1, r.2)) :=
  let ⟨y, a, b⟩ := h; ⟨_, by rw [a]; rfl, fun q => by have := b (by omega); dsimp only; omega⟩
theorem Within.isSome {α : Type} {i c} {a : Option (α × ℕ)} (h : Within i c a) : a.isSome := let ⟨_, e, _⟩ := h; by simp [e]
theorem Soon.within {i a} (h : Soon i a) : Within i 1024 a := let ⟨x, e, l⟩ := h; ⟨x, e, fun q => l (by omega)⟩
theorem many {g : ℕ} (one : ℕ → Option (ℕ × ℕ)) (all : ℕ → ℕ → Option (List ℕ × ℕ)) (h0 : ∀ i, all 0 i = some ([], i))
    (hs : ∀ n i, all (n + 1) i = (one i).bind fun a => (all n a.2).map fun b => (a.1 :: b.1, b.2)) (h : ∀ i, Within i g (one i)) (n i : ℕ) :
    Within i (g * n) (all n i) := by
  induction n generalizing i with
  | zero => exact ⟨_, h0 i, fun _ => le_rfl⟩
  | succ n ih =>
    obtain ⟨a, ea, la⟩ := h i
    obtain ⟨b, eb, lb⟩ := ih a.2
    refine ⟨_, by rw [hs, ea, Option.bind_some, eb]; rfl, fun q => ?_⟩
    rw [Nat.mul_succ] at q ⊢
    have := la (by omega)
    have := lb (by omega)
    dsimp only; omega
section
variable (h : DenseTape t) (n i : ℕ)
include h
theorem manyQ : Within i (1024 * n) (manyBelowQ t n i) := many _ _ (fun _ => rfl) (fun _ _ => rfl) (fun i => Soon.within (h i).1) n i
theorem manyWide : Within i (1024 * n) (manyBelowWide t n i) := many _ _ (fun _ => rfl) (fun _ _ => rfl) (fun i => Soon.within (h i).2.1) n i
theorem manyLarge : Within i (1024 * n) (Large.manyBelowP t n i) :=
  many _ _ (fun _ => rfl) (fun _ _ => rfl) (fun i => Soon.within (h i).2.2.1) n i
theorem manyShort : Within i (1024 * n) (manyBelowP t n i) := many _ _ (fun _ => rfl) (fun _ _ => rfl) (fun i => Soon.within (h i).2.2.2) n i
theorem next {ring : Batch.Ring} (hr : RingOk ring) : Within i (2 ^ 15 * n + 1) (nextVec t i ring n) := by
  rcases hr with (rfl | rfl | rfl | rfl) | (⟨m, rfl | rfl, -, hm⟩ | rfl | rfl | rfl | rfl) | rfl | rfl
  · exact ⟨_, rfl, fun _ => by dsimp only; omega⟩
  · exact (manyQ h n i).map _ (by omega)
  · exact ⟨_, rfl, fun _ => by dsimp only; omega⟩
  · exact (manyQ h (11 * n) i).map _ (by omega)
  · have := Nat.mul_le_mul_left n hm
    exact ⟨_, rfl, fun _ => by simp only [ringBytes]; omega⟩
  · have := Nat.mul_le_mul_right n hm
    exact ⟨_, rfl, fun _ => by simp only [ringBytes, Nat.mul_assoc]; omega⟩
  · exact (manyWide h n i).map (c' := 2 ^ 15 * n + 1) (fun l => Vec.big (l.map fun x => (x : SeedEngine.Fp))) (by omega)
  · exact (manyWide h (6 * n) i).map _ (by omega)
  · exact (manyLarge h n i).map (c' := 2 ^ 15 * n + 1) (fun l => Vec.large (l.map fun x => (x : Large.Fp))) (by omega)
  · exact (manyLarge h (6 * n) i).map _ (by omega)
  · exact (manyShort h n i).map (c' := 2 ^ 15 * n + 1) (fun l => Vec.ten (l.map fun x => (x : Fs))) (by omega)
  · exact (manyShort h (26 * n) i).map (c' := 2 ^ 15 * n + 1) (fun l => Vec.p26 (pList n l)) (by omega)
end

/-! ## Folds -/
theorem fold_some {α β : Type} (f : β → α → Option β) (l : List α) (h : ∀ b, ∀ a ∈ l, (f b a).isSome) (b : β) : (l.foldlM f b).isSome := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (h b a (by simp))
    rw [List.foldlM_cons, e]
    exact ih (fun b a m => h b a (by simp [m])) y
theorem mapM_some {α β : Type} (f : α → Option β) (l : List α) (h : ∀ a, (f a).isSome) : (l.mapM f).isSome := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (h a)
    obtain ⟨z, e'⟩ := Option.isSome_iff_exists.1 ih
    simp [List.mapM_cons, e, e']
theorem nextVecs_some (h : DenseTape t) (l : List Batch.Ring) (hl : ∀ r ∈ l, RingOk r) (i : ℕ) : (nextVecs t i l).isSome := by
  induction l generalizing i with
  | nil => rfl
  | cons r l ih =>
    obtain ⟨a, e, -⟩ := next h 1 i (hl r (by simp))
    simpa [nextVecs, e] using ih (fun r m => hl r (by simp [m])) a.2
theorem covered_some (D : Dense) (k : keys.Keys) {l : List Batch.Ring} (hl : ∀ r ∈ l, RingOk r) (u g ends v) : (covered k l u g ends v).isSome :=
  fold_some _ _ (fun _ _ _ => by rw [Option.isSome_map]; exact nextVecs_some (D _ _ _).1 _ hl 0) _
theorem padded_some (h : DenseTape t) (l : ℕ) (plus : Bool) : ∀ (steps : List Step) (v : List Vec) (i : ℕ), (∀ s ∈ steps, RingOk s.ring ∧ 0 < s.count.val) →
    i + 2 ^ 16 * (steps.map (·.count.val)).sum ≤ 2 ^ 56 → (Batch.Party.padded t l plus steps v i).isSome
  | [], _, _, _, _ => by simp [Batch.Party.padded]
  | _ :: _, [], _, _, _ => by simp [Batch.Party.padded]
  | s :: rest, v :: more, i, ok, le => by
    rw [List.map_cons, List.sum_cons] at le
    have c := (ok s (by simp)).2
    have tail (j : ℕ) (hj : j ≤ i + 2 ^ 16 * s.count.val) := padded_some h l plus rest more j (fun s m => ok s (by simp [m])) (by omega)
    unfold Batch.Party.padded
    split
    · obtain ⟨a, e, b⟩ := next h s.count.val i (ok s (by simp)).1
      have := b (by omega)
      rw [e, Option.filter_some, if_pos (by simp only [decide_eq_true_eq]; omega)]
      simpa using tail a.2 (by omega)
    · simpa using tail i (by omega)
theorem batch_some (h : DenseTape t) (P f m i) : (Batch.Check.batch P f m t i).isSome := by
  unfold Batch.Check.batch
  split <;> simp only [Option.isSome_map, Check.Side.batch, Check.Side.batchWhole, Check.checkK, Check.checkF, Check.checkSix, Check.checkLarge,
    Check.checkP, Option.isSome_some]
  exacts [(manyWide h ..).isSome, (manyShort h ..).isSome, (manyLarge h ..).isSome, (manyQ h ..).isSome]
theorem foldAt_some (h : DenseTape t) (P f m l i c) : (Batch.Check.foldAt P f m l t i c).isSome := by
  rcases c with σ | σ | ⟨n, σ⟩ | σ | σ | σ <;> simp only [Check.foldAt, Option.isSome_map, Check.Side.fold, Check.checkK, Check.checkF, Check.checkSix,
    Check.checkLarge, Check.checkP, Option.isSome_some]
  exacts [(manyQ h ..).isSome, (manyWide h ..).isSome, (manyShort h ..).isSome, (manyLarge h ..).isSome]

/-! ## The streams of the link -/
/-- The first good string of w bytes from place i on. -/
def first (w : ℕ) (good : Bytes → Prop) (value : Bytes → ℕ) (t : Tape) (i : ℕ) : Option (ℕ × ℕ) :=
  if h : ∃ k, good (read t (i + w * k) w) then some (value (read t (i + w * Nat.find h) w), i + w * Nat.find h + w) else none
/-- A stream of pages of 1,088 bytes has a good string early in the next page. -/
theorem paged {w : ℕ} (hw : w = 2 ∨ w = 3) {good value} (page : ℕ → Tape) (h : ∀ p o, Soon o (first w good value (page p) o)) (i : ℕ) :
    Within i 2200 (first w good value (fun j => page (j / 1088) (j % 1088)) i) := by
  obtain ⟨a, o, e, ho, ha⟩ : ∃ a o, i + w * a = 1088 * (i / 1088 + 1) + o ∧ o < 3 ∧ w * a ≤ 1091 := by
    rcases hw with rfl | rfl
    · exact ⟨(1088 * (i / 1088 + 1) - i + 1) / 2, (1088 * (i / 1088 + 1) - i) % 2, by omega⟩
    · exact ⟨(1088 * (i / 1088 + 1) - i + 2) / 3, 2 - (1088 * (i / 1088 + 1) - i + 2) % 3, by omega⟩
  obtain ⟨x, ex, lx⟩ := h (i / 1088 + 1) o
  unfold first at ex
  split at ex
  swap
  · cases ex
  rename_i c
  cases ex
  replace lx : o + w * Nat.find c + w ≤ o + 1024 := lx (by omega)
  have g : good (read (fun j => page (j / 1088) (j % 1088)) (i + w * (a + Nat.find c)) w) := by
    refine (congrArg good (congrArg List.ofFn (funext fun j => ?_))).mpr (Nat.find_spec c)
    have := j.isLt
    rw [Nat.mul_add w a]
    exact congrArg₂ page (by omega) (by omega)
  have c' : ∃ k, good (read (fun j => page (j / 1088) (j % 1088)) (i + w * k) w) := ⟨_, g⟩
  refine ⟨_, dif_pos c', fun _ => ?_⟩
  have := Nat.mul_le_mul_left w (Nat.find_min' c' g)
  rw [Nat.mul_add w a] at this
  dsimp only; omega
theorem firstQ (i : ℕ) : belowQ t i = first 3 (fun b => number b % 2 ^ 23 < q) (number · % 2 ^ 23) t i := by
  unfold belowQ first triple; congr!
theorem firstP (i : ℕ) : belowP t i = first 2 (fun b => number b % 2 ^ 10 < 1021) (number · % 2 ^ 10) t i := by
  unfold belowP first double; congr!
theorem pagedQ (page : ℕ → Tape) (h : ∀ p, DenseTape (page p)) (n : ℕ) :
    Within 0 (2200 * n) (manyBelowQ (fun j => page (j / 1088) (j % 1088)) n 0) := many _ _ (fun _ => rfl) (fun _ _ => rfl)
  (fun i => firstQ i ▸ paged (.inr rfl) page (fun p o => firstQ o ▸ (h p o).1) i) n 0
theorem pagedP (page : ℕ → Tape) (h : ∀ p, DenseTape (page p)) (n : ℕ) :
    Within 0 (2200 * n) (manyBelowP (fun j => page (j / 1088) (j % 1088)) n 0) := many _ _ (fun _ => rfl) (fun _ _ => rfl)
  (fun i => firstP i ▸ paged (.inl rfl) page (fun p o => firstP o ▸ (h p o).2.2.2) i) n 0
theorem tied_le (P : Plan) (m : ℕ) : allTied P m P.ties.val.length ≤ ((List.range P.ties.val.length).map (tied P)).sum :=
  (List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _
/-- The sum of all ties lies under the cap on the size of a program. -/
def Light (P : Plan) : Prop := ((List.range P.ties.val.length).map (tied P)).sum ≤ room
theorem weigh_some (D : Dense) {P : Plan} (h : Light P) (rid y x) : (linkWeigh P rid y x).isSome := by
  have a := (tied_le P 0).trans h
  have b := (tied_le P 1).trans h
  rw [room] at a b
  obtain ⟨u, eu, lu⟩ := pagedQ (fun p => oracle "seed-engine/long" (read (coinTape P rid x 0) (64 * 0) 64 ++ le 16 p)) (fun _ => (D [] _ _).2)
    (9 * allTied P 0 P.ties.val.length)
  obtain ⟨v, ev, lv⟩ := pagedP (fun p => oracle "seed-engine/long" (read (coinTape P rid x 0) (64 * 1) 64 ++ le 16 p)) (fun _ => (D [] _ _).2)
    (20 * allTied P 1 P.ties.val.length)
  have := lu (by omega)
  have := lv (by omega)
  rw [linkWeigh, weightTape, weightTape, longTape, longTape, eu, ev, Option.filter_some, Option.filter_some, if_pos (decide_eq_true (by omega)), if_pos (decide_eq_true (by omega))]
  rfl
theorem all_ones {x : Bytes} (h : number x + 1 = 256 ^ x.length) : ∀ a ∈ x, a.val = 255 := by
  induction x with
  | nil => simp
  | cons b x ih =>
    have := number_lt x
    have := b.isLt
    rw [number_cons, List.length_cons, pow_succ'] at h
    exact List.forall_mem_cons.2 ⟨by omega, ih (by omega)⟩
/-- A block with a good string of ten bits is not all ones. -/
theorem taken (h : DenseTape t) (i : ℕ) : ∃ j, i ≤ j ∧ Taken t j := by
  obtain ⟨x, ex, -⟩ := (h (32 * i)).2.2.2
  unfold belowP at ex
  split at ex
  swap
  · cases ex
  obtain ⟨k, hk⟩ := ‹∃ k, _›
  refine ⟨i + k / 16, by omega, fun c => ?_⟩
  have all := all_ones (x := read t (32 * (i + k / 16)) 32) (by rw [show number _ = _ from c]; simp [Mldsa.read])
  have one (a : ℕ) (ha : a < 2) : (t (32 * i + 2 * k + a)).val = 255 :=
    all _ (List.mem_ofFn.2 ⟨⟨2 * (k % 16) + a, by omega⟩, congrArg t (by dsimp only; omega)⟩)
  have a := one 0 (by omega)
  have b := one 1 (by omega)
  simp only [double, Mldsa.read, List.ofFn_succ, List.ofFn_zero, number_cons, Fin.val_zero, Fin.val_succ, Nat.zero_add, a, b] at hk
  simp [number] at hk
theorem prove_some (D : Dense) (P me rid g y x) : (linkProve P me rid g y x).isSome := by
  have inf : {i | Taken (coinTape P rid x 1) i}.Infinite := Set.infinite_of_forall_exists_gt fun i =>
    let ⟨j, a, b⟩ := taken (t := coinTape P rid x 1) (D [] _ _).2 (i + 1); ⟨j, b, a⟩
  rw [linkProve, if_pos ⟨_, (Nat.count_nth_of_infinite inf _).ge⟩]
  rfl

theorem zero_dense : DenseTape fun _ => 0 := fun i => by
  have z (j m : ℕ) : number (read (fun _ => 0) j m) = 0 := by
    rw [show read (fun _ => (0 : Fin 256)) j m = List.replicate m 0 by simp [Mldsa.read]]
    simp [number]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : ∃ k, triple (fun _ => 0) (i + 3 * k) < q := ⟨0, by simp [triple, z]⟩
    exact ⟨_, dif_pos h, fun _ => by rw [(Nat.find_eq_zero h).2 (by simp [triple, z])]; omega⟩
  · have h : ∃ k, number (read (fun _ => 0) (i + 8 * k) 8) < wideRoom := ⟨0, by rw [z]; decide⟩
    exact ⟨_, dif_pos h, fun _ => by rw [(Nat.find_eq_zero h).2 (by rw [z]; decide)]; omega⟩
  · have h : ∃ k, number (read (fun _ => 0) (i + 8 * k) 8) < Large.room Large.P := ⟨0, by rw [z]; decide⟩
    exact ⟨_, dif_pos h, fun _ => by rw [(Nat.find_eq_zero h).2 (by rw [z]; decide)]; omega⟩
  · have h : ∃ k, double (fun _ => 0) (i + 2 * k) < 1021 := ⟨0, by simp [double, z]⟩
    exact ⟨_, dif_pos h, fun _ => by rw [(Nat.find_eq_zero h).2 (by simp [double, z])]; omega⟩

end Refine.Yedoma.Joined.Dry
