import GyreHelped.Engine.Proof.Lazy.Near
import GyreHelped.Engine.Proof.Check.Reads
import GyreHelped.Engine.Proof.Shape
/-! # Dealings and plans read near places alone

A tape reads a stream at the number of a dealing, which is at most the tape's index; covers and what a dealer sends read a little
further, by the counts of the take. A batch reads its tapes below its caps. Along each path of a batch every dealing has small
counts and few shows are asked (`Fit`), so the covers that a round of shows uses have small indexes. -/
noncomputable section
namespace GyreHelped.Engine.Lazy
open Classical Finset Function Common Polynomial
variable {p : Setup} {L : Layer.LockField}

/-! ## Streams -/

theorem near_place {u : Deal.Use} {n : ℕ} (hu : u.tag ≤ p.M + 7) (hn : n < 2 ^ 30) : Near p (Deal.place u n) := by
  unfold Near Deal.place
  rw [Nat.unpair_pair]
  exact ⟨hu, hn⟩
/-- Two families of streams agree at the places of a batch's uses with numbers below `2^27`. -/
def LowStreams {M : ℕ} (st st' : Deal.Streams M) : Prop :=
  ∀ i j (u : Deal.Use) n, u.tag ≤ 2 → n < 2 ^ 27 → st i j (Deal.place u n) = st' i j (Deal.place u n)

section Deal
variable {g : Geometry} {st st' : Deal.Streams g.M}
theorem dealings_le (g : Geometry) (n : ℕ) : Deal.dealings g n ≤ n := by
  unfold Deal.dealings
  generalize g.M - g.h = d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [Nat.div_le_iff_le_mul_add_pred hd]
    have : n ≤ d * n := Nat.le_mul_of_pos_left n hd
    omega
variable (h : LowStreams st st')
include h
theorem LowStreams.randomPoly (i : Fin g.M) {u : ℕ} (hu : u < 2 ^ 27) : Deal.randomPoly g st i u = Deal.randomPoly g st' i u := by
  unfold Deal.randomPoly
  rw [show (fun j => st i j (Deal.place .random u)) = fun j => st' i j (Deal.place .random u) from
    funext fun j => h i j .random u (by decide) hu]
theorem LowStreams.coverPoly (i : Fin g.M) {u : ℕ} (hu : u < 2 ^ 27) : Deal.coverPoly g st i u = Deal.coverPoly g st' i u := by
  unfold Deal.coverPoly
  rw [show (fun j => st i j (Deal.place .cover u)) = fun j => st' i j (Deal.place .cover u) from
    funext fun j => h i j .cover u (by decide) hu]
theorem LowStreams.tape (got : Fin g.M → List Fq) (j : Fin g.M) {x : ℕ} (hx : x < 2 ^ 27) :
    Deal.tape g st got j x = Deal.tape g st' got j x := by
  have hu : x / (g.M - g.h) < 2 ^ 27 := (Nat.div_le_self _ _).trans_lt hx
  unfold Deal.tape Deal.extract
  refine sum_congr rfl fun i _ => ?_
  unfold Deal.takenRandom
  beta_reduce
  rw [h.randomPoly i hu, h i j .random _ (by decide) hu, h i j .pad _ (by decide) hu]
theorem LowStreams.covers {c : Deal.Count} (hc : c.random ≤ 2 ^ 24) (got : Fin g.M → List Fq) (j : Fin g.M) {x : ℕ} (hx : x < 2 ^ 26) :
    Deal.covers g c st got j x = Deal.covers g c st' got j x := by
  have hu : x / (g.M - g.h) < 2 ^ 26 := (Nat.div_le_self _ _).trans_lt hx
  have hd := dealings_le g c.random
  unfold Deal.covers Deal.extract
  refine sum_congr rfl fun i _ => ?_
  unfold Deal.takenCover
  beta_reduce
  rw [h.coverPoly i (u := x / (g.M - g.h)) (by omega), h i j .cover (x / (g.M - g.h)) (by decide) (by omega),
    h i j .pad ((if j ∈ Deal.seeded g i then 0 else Deal.dealings g c.random) + x / (g.M - g.h)) (by decide)
      (by split_ifs <;> omega)]
theorem LowStreams.sent {c : Deal.Count} (hr : c.random ≤ 2 ^ 24) (hc : c.cover ≤ 2 ^ 24) (i j : Fin g.M) :
    Deal.sent g c st i j = Deal.sent g c st' i j := by
  have hd := dealings_le g c.random
  have hd' := dealings_le g c.cover
  have e1 : ((List.range (Deal.dealings g c.random)).map fun u => (Deal.randomPoly g st i u).eval (helperPt j)) =
      (List.range (Deal.dealings g c.random)).map fun u => (Deal.randomPoly g st' i u).eval (helperPt j) :=
    List.map_congr_left fun u hu => by rw [h.randomPoly i (by have := List.mem_range.1 hu; omega)]
  have e2 : ((List.range (Deal.dealings g c.cover)).map fun u => (Deal.coverPoly g st i u).eval (helperPt j)) =
      (List.range (Deal.dealings g c.cover)).map fun u => (Deal.coverPoly g st' i u).eval (helperPt j) :=
    List.map_congr_left fun u hu => by rw [h.coverPoly i (by have := List.mem_range.1 hu; omega)]
  unfold Deal.sent
  rw [e1, e2]
  by_cases e : i = j
  · rw [if_pos e, if_pos e]
  rw [if_neg e, if_neg e]
  refine List.ext_getElem (by simp) fun x h1 h2 => ?_
  simp only [List.getElem_mapIdx]
  rw [h i j .pad x (by decide)]
  simp only [List.length_mapIdx, List.length_append] at h1
  split_ifs at h1 <;> simp only [List.length_map, List.length_range, List.length_nil] at h1 <;> omega
end Deal

section Proc
variable {κ : ℕ} {d : Dealing p} {ω ω' : Table p L} {x : Proc p κ} (h : LowDeal x.run d ω ω')
include h
theorem stream_near (k : ℕ) (a b : Fin p.M) {y : ℕ} (hy : Low y) :
    x.stream ω d k (.inl a) (.inl b) y = x.stream ω' d k (.inl a) (.inl b) y := by
  unfold Proc.stream
  split_ifs
  exacts [rfl, rfl, h k a b y hy]
theorem streams_low (k : ℕ) : LowStreams (x.streams ω d k) (x.streams ω' d k) :=
  fun i j _ _ hu hn => stream_near h k i j (by unfold Low Deal.place; rw [Nat.unpair_pair]; exact ⟨hu, hn⟩)
theorem held_tape_near (V : List (Input κ)) (k : ℕ) {i : ℕ} (hi : i < 2 ^ 27) : (x.held ω d V k).1 i = (x.held ω' d V k).1 i := by
  unfold Proc.held
  split
  · split_ifs
    · exact LowStreams.tape (g := ⟨p.M, p.h, κ⟩) (streams_low h k) _ _ hi
    · rfl
  · rfl
theorem held_covers_near (few : Few x) (V : List (Input κ)) (k : ℕ) {i : ℕ} (hi : i < 2 ^ 26) :
    (x.held ω d V k).2 i = (x.held ω' d V k).2 i := by
  have hc : (x.counts.getD k ⟨0, 0⟩).random ≤ 2 ^ 24 := by
    rw [List.getD_eq_getElem?_getD]
    cases e : x.counts[k]? with
    | none => exact Nat.zero_le _
    | some c => exact (few c (List.mem_of_getElem? e)).1
  unfold Proc.held
  split
  · split_ifs
    · exact LowStreams.covers (g := ⟨p.M, p.h, κ⟩) (streams_low h k) hc _ _ hi
    · rfl
  · rfl
/-- What a dealer sends, on the geometry with `κ'` lanes, with its named streams `nm` in place of the process's. -/
theorem sent_near (κ' : ℕ) (nm : List (Role p → ℕ → Fq)) (k : ℕ) {c : Deal.Count} (hr : c.random ≤ 2 ^ 24) (hc : c.cover ≤ 2 ^ 24)
    (j : Fin p.M) : Deal.sent ⟨p.M, p.h, κ'⟩ c (Proc.streams ω { x with dealNamed := nm } d k) j =
      Deal.sent ⟨p.M, p.h, κ'⟩ c (Proc.streams ω' { x with dealNamed := nm } d k) j :=
  funext fun i => LowStreams.sent (g := ⟨p.M, p.h, κ'⟩) (streams_low (x := { x with dealNamed := nm }) h k) hr hc j i
end Proc

/-! ## The counts of the check -/

theorem schedule_le : ∀ fuel len, (scheduleTo fuel len).length ≤ fuel ∧ ∀ K ∈ scheduleTo fuel len, K ≤ 16
  | 0, _ => ⟨le_rfl, by simp [scheduleTo]⟩
  | fuel + 1, len => by
    have := schedule_le fuel ((len + 15) / 16)
    unfold scheduleTo
    split_ifs with h
    · refine ⟨by simpa using this.1, fun K hK => ?_⟩
      rcases List.mem_cons.1 hK with rfl | hK
      exacts [le_rfl, this.2 K hK]
    · refine ⟨by simp, fun K hK => ?_⟩
      rw [List.mem_singleton.1 hK]
      omega
theorem coinShares_le (κ : ℕ) : coinShares κ ≤ 16 := by
  unfold coinShares
  rcases Nat.eq_zero_or_pos κ with rfl | hκ
  · simp
  · rw [Nat.div_le_iff_le_mul_add_pred hκ]
    omega
theorem checkCounts_le (κ pairs : ℕ) : (checkCounts κ pairs).1 ≤ 2 ^ 13 ∧ (checkCounts κ pairs).2 ≤ 2 ^ 13 := by
  obtain ⟨h1, h2⟩ := schedule_le 8 pairs
  have hc := coinShares_le κ
  have e1 : ((scheduleTo 8 pairs).dropLast.map fun K => 2 * K - 2).sum ≤ 8 * 30 := by
    refine (List.sum_le_card_nsmul _ 30 fun y hy => ?_).trans ?_
    · obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hy
      have := h2 K (List.mem_of_mem_dropLast hK)
      omega
    · simp only [List.length_map, List.length_dropLast, smul_eq_mul]
      omega
  have e2 : ((scheduleTo 8 pairs).getLast?.map (2 * ·)).getD 0 ≤ 32 := by
    cases e : (scheduleTo 8 pairs).getLast? with
    | none => simp
    | some K => have := h2 K (List.mem_of_getLast? e); simp; omega
  have e3 : ((scheduleTo 8 pairs).length + 1) * coinShares κ ≤ 9 * 16 := Nat.mul_le_mul (by omega) hc
  unfold checkCounts
  rw [schedule_min]
  dsimp only
  omega

/-! ## A batch reads its tapes below `2^24` -/

section Batch
variable {S α : Type} [AddCommGroup S] [Module Fq S]
theorem batch_near (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (n nC : ℕ) {τ₁ τ₂ τ'₁ τ'₂ : ℕ → S} {c₁ c₂ : Circ g.κ S α}
    (h : ∀ u < 2 ^ 24, τ₁ u = τ₂ u) (h' : ∀ u < 2 ^ 24, τ'₁ u = τ'₂ u) (hc : n ≤ 2 ^ 24 → c₁ = c₂) :
    batch g pub n nC τ₁ τ'₁ c₁ = batch g pub n nC τ₂ τ'₂ c₂ := by
  unfold batch
  split_ifs with hn
  · rfl
  · rw [hc (by omega)]
    congr 3
    funext a log
    exact Check.reads g pub n _ _ _ _ log _ (fun u hu => h u (by omega)) fun u hu =>
      h' u (by have := (checkCounts_le g.κ (log.map (·.1.pairs.length)).sum).1; omega)
end Batch

/-! ## Small dealings and few shows -/

section Fit
variable {κ : ℕ} {S α β : Type}
/-- Along each path every dealing has counts of at most `2^24`, and at most `n` shows are asked in all. -/
def Fit : Plan κ S α → ℕ → Prop
  | .deal r c k, n => r ≤ 2 ^ 24 ∧ c ≤ 2 ^ 24 ∧ Fit k n
  | .show v k, n => v.length ≤ n ∧ ∀ o, o.length = v.length → Fit (k o) (n - v.length)
  | .echo k, n => Fit k n
  | .take k, n => Fit k n
  | .list _ k, n => ∀ ps, Fit (k ps) n
  | .coin _ k, n => ∀ r, Fit (k r) n
  | .sealed _ k, n => ∀ ps, Fit (k ps) n
  | .pass _, _ => True
  | .stop, _ => True
theorem Fit.mono {c : Plan κ S α} {m m' : ℕ} (h : Fit c m) (hm : m ≤ m') : Fit c m' := by
  induction c generalizing m m' with
  | deal r c k ih => exact ⟨h.1, h.2.1, ih h.2.2 hm⟩
  | «show» v k ih => exact ⟨h.1.trans hm, fun o ho => ih o (h.2 o ho) (by omega)⟩
  | echo k ih => exact ih h hm
  | take k ih => exact ih h hm
  | list v k ih => exact fun o => ih o (h o) hm
  | coin t k ih => exact fun o => ih o (h o) hm
  | sealed v k ih => exact fun o => ih o (h o) hm
  | pass => trivial
  | stop => trivial
theorem Fit.bind {c : Plan κ S α} {k : α → Plan κ S β} {n m : ℕ} (h : Fit c n) (hk : ∀ a, Fit (k a) m) : Fit (c.bind k) (n + m) := by
  induction c generalizing n with
  | deal r c k ih => exact ⟨h.1, h.2.1, ih h.2.2⟩
  | «show» v k ih =>
    have := h.1
    exact ⟨by omega, fun o ho => (ih o (h.2 o ho)).mono (by omega)⟩
  | echo k ih => exact ih h
  | take k ih => exact ih h
  | list v k ih => exact fun o => ih o (h o)
  | coin t k ih => exact fun o => ih o (h o)
  | sealed v k ih => exact fun o => ih o (h o)
  | pass a => exact (hk a).mono (Nat.le_add_left _ _)
  | stop => trivial
theorem Fit.map {S' : Type} {c : Plan κ S α} (f : S → S') (g : α → β) {n : ℕ} (h : Fit c n) : Fit (c.map f g) n := by
  induction c generalizing n with
  | deal r c k ih => exact ⟨h.1, h.2.1, ih h.2.2⟩
  | «show» v k ih =>
    refine ⟨by simpa using h.1, fun o ho => ?_⟩
    rw [List.length_map] at ho ⊢
    exact ih o (h.2 o ho)
  | echo k ih => exact ih h
  | take k ih => exact ih h
  | list v k ih => exact fun o => ih o (h o)
  | coin t k ih => exact fun o => ih o (h o)
  | sealed v k ih => exact fun o => ih o (h o)
  | pass a => trivial
  | stop => trivial
/-- After an input the plan has stopped, or it fits what is left. -/
theorem Fit.after {c : Plan κ S α} {n : ℕ} (h : Fit c n) (e : Input κ) :
    c.after e = .stop ∨ (showCount [e] ≤ n ∧ Fit (c.after e) (n - showCount [e])) := by
  cases c <;> cases e <;> simp only [Plan.after] <;> first
    | exact .inl trivial
    | exact .inl rfl
    | exact .inr ⟨Nat.zero_le _, h⟩
    | exact .inr ⟨Nat.zero_le _, h.2.2⟩
    | exact .inr ⟨Nat.zero_le _, h _⟩
    | skip
  all_goals
    split_ifs with ho
    · first
        | exact .inr ⟨Nat.zero_le _, h _⟩
        | (refine .inr ?_
           simp only [showCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ho]
           exact ⟨h.1, h.2 _ ho⟩)
    · exact .inl rfl
theorem Fit.run' {c : Plan κ S α} {n : ℕ} (h : Fit c n) (V : List (Input κ)) :
    c.run V = .stop ∨ (showCount V ≤ n ∧ Fit (c.run V) (n - showCount V)) := by
  induction V generalizing c n with
  | nil => exact .inr ⟨Nat.zero_le _, h⟩
  | cons e V ih =>
    rw [Shape.run_cons]
    rcases h.after e with h0 | ⟨h1, h2⟩
    · rw [h0]; exact .inl (Shape.run_stop V)
    · have e1 : showCount (e :: V) = showCount [e] + showCount V := by simp [showCount]
      refine (ih h2).imp_right fun ⟨h3, h4⟩ => ⟨by omega, ?_⟩
      rwa [e1, ← Nat.sub_sub]
theorem Fit.run {c : Plan κ S α} {n : ℕ} (h : Fit c n) (V : List (Input κ)) : Fit (c.run V) n := by
  rcases h.run' V with h0 | ⟨-, h1⟩
  · rw [h0]; trivial
  · exact h1.mono (Nat.sub_le _ _)
theorem coversUsed_le (V : List (Input κ)) : coversUsed V ≤ showCount V := by
  unfold coversUsed showCount
  rw [← List.sum_reverse (V.map _), ← List.map_reverse]
  exact ((List.takeWhile_sublist _).map _).sum_le_sum (fun _ _ => Nat.zero_le _)
/-- The covers that a round of shows uses have indexes below the count of shows. -/
theorem Fit.shows {c : Plan κ S α} {n : ℕ} (h : Fit c n) {V : List (Input κ)} {v : List (Show S)}
    {k : List (Fin κ → Fq) → Plan κ S α} (hV : c.run V = .show v k) : coversUsed V + v.length ≤ n := by
  have := coversUsed_le V
  rcases h.run' V with h0 | ⟨h1, h2⟩
  · cases hV.symm.trans h0
  · rw [hV] at h2
    have := h2.1
    omega
/-- A dealing that the plan reaches has small counts. -/
theorem Fit.deals {c : Plan κ S α} {n : ℕ} (h : Fit c n) {V : List (Input κ)} {r m : ℕ} {k : Plan κ S α}
    (hV : c.run V = .deal r m k) : r ≤ 2 ^ 24 ∧ m ≤ 2 ^ 24 := by
  have := h.run V
  rw [hV] at this
  exact ⟨this.1, this.2.1⟩
theorem fit_circ {c : Circ κ S α} {k : α → List (Show S × (Fin κ → Fq)) → Plan κ S β} {n m : ℕ} (h : c.Asks n)
    (hk : ∀ a log, Fit (k a log) m) (log : List (Show S × (Fin κ → Fq))) : Fit (c.plan k log) (n + m) := by
  induction c generalizing n log with
  | ret a => exact (hk a log).mono (Nat.le_add_left _ _)
  | ask v f ih =>
    have := h.1
    exact ⟨by omega, fun o ho => (ih o (h.2 o ho) _).mono (by omega)⟩

variable [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S)
theorem fit_fold (τ' : ℕ → S) (f K lo : ℕ) (a b : Ext S) (i len : ℕ) (u v : ℕ → Ext S) (z : Ext S)
    (k : ℕ → Ext Fq → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan g.κ S α) {m : ℕ} (hK : K ≤ 16)
    (hk : ∀ i r u v z, Fit (k i r u v z) m) : Fit (fold g pub τ' f K lo a b i len u v z k) (528 + m) := by
  have hl : (Hide.foldShows τ' K lo a b i len u v).length ≤ 528 := by
    unfold Hide.foldShows
    rw [List.length_flatMap]
    refine (List.sum_le_card_nsmul _ 16 fun y hy => ?_).trans ?_
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy
      simp
    · have : (Hide.foldShown K lo).length ≤ 2 * K + 1 - 2 * lo :=
        (List.length_filter_le _ _).trans (by rw [List.length_range'])
      simp only [List.length_map, smul_eq_mul]
      omega
  rw [Hide.fold_eq]
  refine ⟨by omega, fun o _ _ r => ?_⟩
  dsimp only
  split_ifs
  · trivial
  · exact (hk _ _ _ _ _).mono (by omega)
theorem fit_folds (τ' : ℕ → S) (last : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α) {m : ℕ} (hl : ∀ i F G H, Fit (last i F G H) m)
    (fuel f i len : ℕ) (u v : ℕ → Ext S) (z : Ext S) : Fit (foldsTo g pub τ' last fuel f i len u v z) (528 * fuel + m) := by
  induction fuel generalizing f i len u v z with
  | zero => trivial
  | succ fuel ih =>
    unfold foldsTo
    split_ifs with h
    · exact (fit_fold g pub _ _ _ _ _ _ _ _ _ _ _ _ le_rfl fun _ _ _ _ _ => ih _ _ _ _ _ _).mono (by omega)
    · exact (fit_fold g pub _ _ _ _ _ _ _ _ _ _ _ _ (by omega) fun _ _ _ _ _ => hl _ _ _ _).mono (by omega)
theorem fit_check (n : ℕ) (τ τ' : ℕ → S) (log : List (Show S × (Fin g.κ → Fq))) {k : Plan g.κ S α} {m : ℕ} (hk : Fit k m) :
    Fit (check g pub n τ τ' log k) (2 ^ 13 + m) := by
  simp only [check_to]
  unfold checkTo
  dsimp only
  split_ifs
  · trivial
  · have := checkCounts_le g.κ (log.map (·.1.pairs.length)).sum
    have hl : ∀ i F G H, Fit (lastOpen g n τ τ' i F G H k) m := fun i F G H δ ps => by
      dsimp only
      split_ifs
      exacts [hk, trivial]
    exact ⟨by omega, by omega, fun _ γ => (fit_folds g pub τ' _ hl 8 _ _ _ _ _ _).mono (by omega)⟩
/-- **A batch fits**: its dealings are small, and it asks at most `2^25` shows, when its circuit asks the shows that it declares. -/
theorem fit_batch (n nC : ℕ) (τ τ' : ℕ → S) {c : Circ g.κ S α} (hc : c.Asks nC) : Fit (batch g pub n nC τ τ' c) (2 ^ 25) := by
  unfold batch
  split_ifs with h
  · trivial
  · exact ⟨by omega, by omega,
      (fit_circ hc (fun a log => fit_check g pub n τ τ' log (k := .pass a) (m := 0) trivial) []).mono (by omega)⟩
end Fit
end GyreHelped.Engine.Lazy
