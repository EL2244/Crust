import GyreHelped.Proof.Blame.SimSend
import GyreHelped.Proof.Blame.SimFree
import GyreHelped.Proof.Blame.SimBatch
/-! # Public blame, simulation: a sent message at its attempt and its batch

`SimSend` compares a sent message with the reduction's on one row. Here the comparison is lifted to the attempt and to the
batch: the true message from `kBat`'s draw has the law of the reduction's, and the batch after it is `kBat`'s draw from the
reduction's batch after its message. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open Layer (weight)
open Common.Subgaussian (pi)
open scoped BigOperators ENNReal

variable {N r : ℕ}

section Keys
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq)

theorem withKt_rho (B : Batch N r) (kt : Fin N → Fin 256 → (Fin N → Tag r) × Tag r) (i : Fin N) :
    ((withKt Γ sh B kt).sg i).rho = rhoOf Γ sh B i := by
  simp only [withKt, rhoOf]; split <;> rfl

theorem withKt_key (B : Batch N r) (kt : Fin N → Fin 256 → (Fin N → Tag r) × Tag r) (i : Fin N) :
    ((withKt Γ sh B kt).sg i).key = (B.sg i).key ∧ ((withKt Γ sh B kt).sg i).keyPads = (B.sg i).keyPads := by
  simp only [withKt]; split <;> exact ⟨rfl, rfl⟩

theorem withKt_corrupt (B : Batch N r) (kt : Fin N → Fin 256 → (Fin N → Tag r) × Tag r) {i : Fin N} (hi : i ∈ Γ.C) :
    (withKt Γ sh B kt).sg i = B.sg i := by
  simp only [withKt]; rw [if_neg fun h => (mem_sdiff.1 h).2 hi]

/-- **The drawn key tags pass the coordinator's corrections.** -/
theorem withKt_coord {B : Batch N r} {kt : Fin N → Fin 256 → (Fin N → Tag r) × Tag r}
    (hkt : kt ∈ (ktDraw Γ sh B).support) {j : Fin N} (hj : j ∈ B.S \ Γ.C) (k : Fin 256) :
    (((withKt Γ sh B kt).sg j).keyTags k).2 = mac (withKt Γ sh B kt).co.key (toRow (scale (Pi.single k 1)
      (weight (withKt Γ sh B kt).S j • ((withKt Γ sh B kt).sg j).rho))) +
      macTags (withKt Γ sh B kt).co.tagKey (withKt Γ sh B kt).S (((withKt Γ sh B kt).sg j).keyTags k).1 +
      (withKt Γ sh B kt).co.keyPads j k - (withKt Γ sh B kt).pub.keyCorr0 j k := by
  rw [ktDraw_eq, PMF.support_map] at hkt
  obtain ⟨y, -, rfl⟩ := hkt
  rw [withKt_rho]
  have e : macTags B.co.tagKey B.S (((withKt Γ sh B (ktFill Γ sh B y)).sg j).keyTags k).1 =
      macTags B.co.tagKey B.S (y j k) := macTags_congr _ fun i hi => by
    simp only [withKt, if_pos hj, if_pos hi, ktFill]
  show _ = mac B.co.key _ + macTags B.co.tagKey B.S _ + B.co.keyPads j k - B.pub.keyCorr0 j k
  rw [e]
  simp only [withKt, if_pos hj, ktFill, ktCo]

/-- **The drawn key tags have the sums that the signers' corrections fix.** -/
theorem withKt_sum (hN : N < q) {B : Batch N r} (hne : (B.S \ Γ.C).Nonempty)
    {kt : Fin N → Fin 256 → (Fin N → Tag r) × Tag r} (hkt : kt ∈ (ktDraw Γ sh B).support) :
    ∀ v ∈ (withKt Γ sh B kt).S, ∀ k, ∑ i ∈ (withKt Γ sh B kt).S, (((withKt Γ sh B kt).sg i).keyTags k).1 v =
      mac ((withKt Γ sh B kt).sg v).key (toRow (scale (Pi.single k 1)
        (∑ i ∈ (withKt Γ sh B kt).S, weight (withKt Γ sh B kt).S i • ((withKt Γ sh B kt).sg i).rho))) +
      ((withKt Γ sh B kt).sg v).keyPads k - (withKt Γ sh B kt).pub.keyCorr v k := by
  intro v hv k
  change v ∈ B.S at hv
  rw [ktDraw_eq, PMF.support_map] at hkt
  obtain ⟨y, hy, rfl⟩ := hkt
  have hs := congrFun (congrFun ((affU_support ((card_le_univ _).trans_lt (by simpa using hN)) hy).2 hne) k) v
  simp only [Finset.sum_apply, ktSum] at hs
  simp only [withKt_rho, (withKt_key Γ sh B _ v).1, (withKt_key Γ sh B _ v).2]
  show ∑ i ∈ B.S, _ = mac _ (toRow (scale _ (∑ i ∈ B.S, weight B.S i • rhoOf Γ sh B i))) + _ - B.pub.keyCorr v k
  rw [← sum_sdiff (inter_subset_left (s₁ := B.S) (s₂ := Γ.C)), sdiff_inter_self_left]
  have e1 : ∑ i ∈ B.S \ Γ.C, (((withKt Γ sh B (ktFill Γ sh B y)).sg i).keyTags k).1 v = ∑ i ∈ B.S \ Γ.C, y i k v :=
    sum_congr rfl fun i hi => by simp only [withKt, if_pos hi, if_pos hv, ktFill]
  have e2 : ∑ i ∈ B.S ∩ Γ.C, (((withKt Γ sh B (ktFill Γ sh B y)).sg i).keyTags k).1 v =
      ∑ i ∈ B.S ∩ Γ.C, ((B.sg i).keyTags k).1 v :=
    sum_congr rfl fun i hi => by rw [withKt_corrupt Γ sh B _ (mem_inter.1 hi).2]
  rw [e1, e2, hs]; abel

/-- The reduction's last message reads nothing that `withKt` sets. -/
theorem lastMsg_withKt (B : Batch N r) (kt : Fin N → Fin 256 → (Fin N → Tag r) × Tag r) (t : Attempt N r) (j : Fin N)
    (row : Row) (c : Fin 256 → ℤ) (X : Vec 6 Fq) :
    lastMsg Γ (withKt Γ sh B kt) t j row c X = lastMsg Γ B t j row c X := by
  have e : ∀ i, (if i ∈ Γ.C then message (withKt Γ sh B kt) t i row c else (t.sent i row).getD 0) =
      (if i ∈ Γ.C then message B t i row c else (t.sent i row).getD 0) := fun i => by
    split
    · rename_i hi; simp only [message, withKt_corrupt Γ sh B kt hi]; rfl
    · rfl
  have e' : ∀ v, sumTag (withKt Γ sh B kt) t v row c X = sumTag B t v row c X := fun v => by
    simp only [sumTag, (withKt_key Γ sh B kt v).1, (withKt_key Γ sh B kt v).2]; rfl
  simp only [lastMsg, e, e']; rfl
end Keys

section Att
variable (Γ : Setting N)

theorem rowDraw_send_other (B : Batch N r) (t : Attempt N r) (j : Fin N) {row row' : Row} (m : Msg N r) (h : row' ≠ row)
    (Y : Vec 6 Fq) : rowDraw Γ B (t.send j row m) Y row' = rowDraw Γ B t Y row' := by
  have hk : ∀ i, knownDealt Γ B (t.send j row m) i row' = knownDealt Γ B t i row' := fun i =>
    knownDealt_send_other Γ m (Or.inr h)
  simp only [rowDraw, hk, unsent_send_other Γ m h]
  rfl

theorem withDealt_normD (B : Batch N r) (t : Attempt N r) (y : Row → Fin N → Msg N r) (row : Row) (D : Fin N → Msg N r) :
    withDealt Γ.C B t (update y row (normD Γ B t row D)) = withDealt Γ.C B t (update y row D) := by
  unfold withDealt
  refine congrArg (fun s => ({ t with sg := s } : Attempt N r)) (funext fun j => ?_)
  by_cases hj : j ∈ B.S \ Γ.C
  · rw [if_pos hj, if_pos hj]
    refine congrArg (fun d => (⟨d, (t.sg j).pads⟩ : SignerAtt N r)) (funext fun row' => ?_)
    by_cases e : row' = row
    · subst e
      simp only [update_self, normD, if_pos hj]
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
      dsimp only; split <;> rfl
    · simp only [update_of_ne e]
  · rw [if_neg hj, if_neg hj]

theorem message_withDealt {B : Batch N r} (t : Attempt N r) (D : Row → Fin N → Msg N r) {j : Fin N} (hj : j ∈ B.S \ Γ.C)
    (row : Row) (c : Fin 256 → ℤ) : message B (withDealt Γ.C B t D) j row c = msgOf B j row c (D row j) := by
  rw [message_eq_msgOf]
  simp only [withDealt, if_pos hj, msgOf]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  dsimp only; split <;> rfl

/-- **A sent message at its attempt.** -/
theorem kAtt_send {B : Batch N r} {t : Attempt N r} {X : Row → Vec 6 Fq} {j : Fin N} (hj : j ∈ B.S \ Γ.C) {row : Row}
    {c : Fin 256 → ℤ} {μ : PMF (Msg N r)}
    (hrow : ∀ F : Msg N r → (Fin N → Msg N r) → ℝ≥0∞,
      mean (rowDraw Γ B t (X row) row) (fun D => F (msgOf B j row c (D j)) (normD Γ B t row D)) =
        mean μ fun m => mean (rowDraw Γ B (t.send j row m) (X row) row) fun D => F m (normD Γ B t row D))
    (G : Msg N r → Attempt N r → ℝ≥0∞) :
    mean (kAtt Γ B t X) (fun u => G (message B u j row c) (u.send j row (message B u j row c))) =
      mean μ fun m => mean (kAtt Γ B (t.send j row m) X) (G m) := by
  have hP : ∀ m, (fun row' => rowDraw Γ B (t.send j row m) (X row') row') =
      update (fun row' => rowDraw Γ B t (X row') row') row (rowDraw Γ B (t.send j row m) (X row) row) := fun m => by
    funext row'
    by_cases e : row' = row
    · subst e; rw [update_self]
    · rw [update_of_ne e, rowDraw_send_other Γ B t j m e]
  unfold kAtt
  rw [← Layer.pi_redraw (fun row' => rowDraw Γ B t (X row') row') row]
  simp only [hP, Layer.pi_update, mean_map, mean_bind]
  rw [mean_comm μ]
  refine mean_congr _ fun y _ => ?_
  have h := hrow fun m D => G m (withDealt Γ.C B (t.send j row m) (update y row D))
  have e : ∀ m D, withDealt Γ.C B (t.send j row m) (update y row (normD Γ B t row D)) =
      withDealt Γ.C B (t.send j row m) (update y row D) := fun m D => withDealt_normD Γ B (t.send j row m) y row D
  simp only [e] at h
  rw [← h]
  refine mean_congr _ fun D _ => ?_
  rw [message_withDealt Γ t _ hj, update_self]
  rfl
end Att

section Bat
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq)

theorem mapM_zipIdx_send {α β : Type} (F : α × ℕ → PMF α) (msg : α → β) (snd : α → β → α) (μ : PMF β) (t : α)
    (l : List α) (a n : ℕ) (ha : l[a]? = some t)
    (h : ∀ G : β → α → ℝ≥0∞, mean (F (t, n + a)) (fun u => G (msg u) (snd u (msg u))) =
      mean μ fun m => mean (F (snd t m, n + a)) (G m)) (G : β → List α → ℝ≥0∞) :
    mean ((l.zipIdx n).mapM F) (fun l' => G (msg (l'[a]?.getD t)) (l'.modify a (snd · (msg (l'[a]?.getD t))))) =
      mean μ fun m => mean (((l.modify a (snd · m)).zipIdx n).mapM F) (G m) := by
  induction l generalizing a n G with
  | nil => simp at ha
  | cons x l ih =>
    cases a with
    | zero =>
      obtain rfl : x = t := by simpa using ha
      simp only [List.modify_zero_cons, List.zipIdx_cons, Layer.mapM_cons', mean_bind, mean_map,
        List.getElem?_cons_zero, Option.getD_some]
      exact h fun m u => mean ((l.zipIdx (n + 1)).mapM F) fun ys => G m (u :: ys)
    | succ a =>
      simp only [List.modify_succ_cons, List.zipIdx_cons, Layer.mapM_cons', mean_bind, mean_map,
        List.getElem?_cons_succ]
      rw [mean_comm μ]
      refine mean_congr _ fun u _ => ?_
      exact ih a (n + 1) (by simpa using ha) (by rw [show n + 1 + a = n + (a + 1) by omega]; exact h)
        fun m ys => G m (u :: ys)

/-- **A sent message at its batch**: if, under every draw of the key tags, the row's comparison holds for the law `μ` of
the reduction's message, then the true message from `kBat`'s draw has the law `μ`, and the batch after it is `kBat`'s draw
from the batch after the reduction's message. -/
theorem kBat_send {B : Batch N r} {Xb : ℕ → Row → Vec 6 Fq} {a : ℕ} {t : Attempt N r} (ha : B.attempts[a]? = some t)
    {j : Fin N} (hj : j ∈ B.S \ Γ.C) {row : Row} {c : Fin 256 → ℤ} {μ : PMF (Msg N r)}
    (hrow : ∀ kt ∈ (ktDraw Γ sh B).support, ∀ F : Msg N r → (Fin N → Msg N r) → ℝ≥0∞,
      mean (rowDraw Γ (withKt Γ sh B kt) t (Xb a row) row)
          (fun D => F (msgOf (withKt Γ sh B kt) j row c (D j)) (normD Γ (withKt Γ sh B kt) t row D)) =
        mean μ fun m => mean (rowDraw Γ (withKt Γ sh B kt) (t.send j row m) (Xb a row) row)
          fun D => F m (normD Γ (withKt Γ sh B kt) t row D))
    (G : Msg N r → Batch N r → ℝ≥0∞) :
    mean (kBat Γ sh B Xb) (fun B' => G (message B' (B'.attempts[a]?.getD t) j row c)
        (modA a (·.send j row (message B' (B'.attempts[a]?.getD t) j row c)) B')) =
      mean μ fun m => mean (kBat Γ sh (modA a (·.send j row m) B) Xb) (G m) := by
  unfold kBat
  simp only [mean_bind, mean_map]
  have e1 : ∀ m, ktDraw Γ sh (modA a (·.send j row m) B) = ktDraw Γ sh B := fun m => ktDraw_congr Γ sh rfl rfl rfl rfl
  simp only [e1]
  rw [mean_comm μ]
  refine mean_congr _ fun kt hkt => ?_
  have e2 : ∀ m, (fun p : Attempt N r × ℕ => kAtt Γ (withKt Γ sh (modA a (·.send j row m) B) kt) p.1 (Xb p.2)) =
      fun p => kAtt Γ (withKt Γ sh B kt) p.1 (Xb p.2) := fun m => funext fun p =>
    kAtt_congr Γ (B := withKt Γ sh B kt) (B' := withKt Γ sh (modA a (·.send j row m) B) kt) rfl rfl rfl rfl _ _
  simp only [e2]
  exact mapM_zipIdx_send (fun p => kAtt Γ (withKt Γ sh B kt) p.1 (Xb p.2))
    (fun u => message (withKt Γ sh B kt) u j row c) (fun u m => u.send j row m) μ t B.attempts a 0 ha
    (fun G' => by rw [zero_add]; exact kAtt_send Γ (B := withKt Γ sh B kt) hj (hrow kt hkt) G')
    fun m atts => G m { withKt Γ sh B kt with attempts := atts }
end Bat

section Law
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq)

/-- The law of the reduction's message: the last of its row is made from the opened sum `Xo`, any other is uniform. -/
def hLaw (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) (c : Fin 256 → ℤ) (Xo : Vec 6 Fq) : PMF (Msg N r) :=
  if IsLast Γ B t j row then PMF.pure (finishMsg B t j row c (lastMsg Γ B t j row c Xo))
  else (unif (Vec 6 Fq × (Fin N → Tag r))).map (finishMsg B t j row c)

theorem isLast_iff {B : Batch N r} {t : Attempt N r} {j : Fin N} {row : Row} :
    IsLast Γ B t j row ↔ (unsent Γ B t row).erase j = ∅ := by
  unfold IsLast unsent
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro h i hi
    obtain ⟨h1, h2⟩ := mem_erase.1 hi
    obtain ⟨h3, h4⟩ := mem_filter.1 h2
    have := h i (mem_sdiff.2 ⟨mem_erase.2 ⟨h1, (mem_sdiff.1 h3).1⟩, (mem_sdiff.1 h3).2⟩)
    rw [h4] at this; cases this
  · intro h i hi
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hi
    obtain ⟨h3, h4⟩ := mem_erase.1 h1
    refine Option.isSome_iff_ne_none.2 fun e => h i (mem_erase.2 ⟨h3, mem_filter.2 ⟨mem_sdiff.2 ⟨h4, h2⟩, e⟩⟩)

/-- With the key masks of `withKt`, the loaded parts and the masks add up to the shares. -/
theorem sum_delta_rhoOf {B : Batch N r} (hd : ∀ i ∈ B.S ∩ Γ.C, B.pub.delta i = sh i - (B.sg i).rho) :
    ∑ i ∈ B.S, weight B.S i • (B.pub.delta i + rhoOf Γ sh B i) = ∑ i ∈ B.S, weight B.S i • sh i := by
  refine sum_congr rfl fun i hi => congrArg _ ?_
  unfold rhoOf
  split
  · abel
  · rename_i h
    rw [hd i (mem_inter.2 ⟨hi, by by_contra hC; exact h (mem_sdiff.2 ⟨hi, hC⟩)⟩)]; abel

/-- **A sent message at its batch, against the reduction's law.** If the message is the last of its row, the honest signers
share the row's challenge and the opened sum `Xo` is the row with the shares' part. -/
theorem kBat_send_hLaw (hN : N < q) {B : Batch N r} {Xb : ℕ → Row → Vec 6 Fq} {a : ℕ} {t : Attempt N r}
    (ha : B.attempts[a]? = some t) {j : Fin N} (hj : j ∈ B.S \ Γ.C) {row : Row} (hs : t.sent j row = none)
    {c : Fin 256 → ℤ} (hc : rowChal row (t.chalOf Γ j) = rowChal row c) {Xo : Vec 6 Fq}
    (hlast : IsLast Γ B t j row → (∀ i ∈ B.S \ Γ.C, rowChal row (t.chalOf Γ i) = rowChal row c) ∧
      Xo = Xb a row + toRow (8 • scale (rowChal row c) (∑ i ∈ B.S, weight B.S i • (B.pub.delta i + rhoOf Γ sh B i))))
    (G : Msg N r → Batch N r → ℝ≥0∞) :
    mean (kBat Γ sh B Xb) (fun B' => G (message B' (B'.attempts[a]?.getD t) j row c)
        (modA a (·.send j row (message B' (B'.attempts[a]?.getD t) j row c)) B')) =
      mean (hLaw Γ B t j row c Xo) fun m => mean (kBat Γ sh (modA a (·.send j row m) B) Xb) (G m) := by
  refine kBat_send Γ sh ha hj (fun kt hkt F => ?_) G
  have hU : j ∈ unsent Γ (withKt Γ sh B kt) t row := mem_filter.2 ⟨hj, hs⟩
  unfold hLaw
  by_cases hl : IsLast Γ B t j row
  · rw [if_pos hl, mean_pure, ← lastMsg_withKt Γ sh B kt]
    obtain ⟨hcs, hXo⟩ := hlast hl
    exact rowDraw_send_last Γ hN hU ((isLast_iff Γ (B := withKt Γ sh B kt)).1 hl) hc hcs
      (withKt_sum Γ sh hN ⟨j, hj⟩ hkt) (withKt_coord Γ sh hkt hj) (by simp only [withKt_rho]; exact hXo) F
  · rw [if_neg hl, mean_map]
    exact rowDraw_send_mid Γ hN hU (nonempty_iff_ne_empty.2 fun h => hl ((isLast_iff Γ (B := withKt Γ sh B kt)).2 h)) hc
      (withKt_coord Γ sh hkt hj) F

/-- `hEngine`'s send, as a law: the reduction's message, and the opened rows after it. -/
theorem law_hEngine_send (A : Mat) (s₁ : Vec 5 Fq) (id : ℕ × ℕ) (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row)
    (msg : Bytes) (c : Fin 256 → ℤ) (z : Hidden × Opened) :
    LowerBounds.Exact.law ((hEngine (Q := Empty) (R := fun _ => Unit) Γ A sh s₁).send id B t j row msg c z) =
      (hLaw Γ B t j row c ((openRow Γ s₁ id t.d c (z.1 id) z.2 row id row).getD 0)).map
        (·, (z.1, if IsLast Γ B t j row then openRow Γ s₁ id t.d c (z.1 id) z.2 row else z.2)) := by
  rw [hEngine_send]
  unfold sendWith hLaw
  by_cases hl : IsLast Γ B t j row
  · simp only [if_pos hl, LowerBounds.Exact.law_map, LowerBounds.Exact.law_pure, PMF.pure_map]
  · simp only [if_neg hl, LowerBounds.Exact.law_map, LowerBounds.Exact.law_sample, PMF.map_comp]; rfl
end Law

end GyreHelped.Blame
