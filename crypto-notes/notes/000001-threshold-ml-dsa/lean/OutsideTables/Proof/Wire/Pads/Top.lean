import OutsideTables.Proof.Wire.Pads.Split
import Common.Tools.Ring

/-! # A message is uniform, or completes the sum of the terms -/
noncomputable section
namespace OutsideTables.Wire
namespace Pads
open Common Common.KeyOnly SeedEngine Finset Function Classical
open Common.LowBits (fixed_bind fixed_call fixed_pure fixed_map fixed_each fixed_sample)
open MoulinCores (coupled_maps coupled_seq coupled_right coupled_unif)
open MoulinTables (Name)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) {α β : Type} (g : Fix R)
attribute [-instance] instDecidableEqSum

theorem fixed_serve {Q Z σ : Type} {A : Q → Type} {V : Z → Type} (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (A x × σ)) (q : Prog Q A α) (s : σ) :
    fixed g (q.serve h s) = lawWith (fun x s => fixed g (h x s)) q s := by
  induction q generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact (fixed_bind g (h x s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem coupled_each {n : ℕ} {d : Fin n → PMF α} {d' : Fin n → PMF β} {Rel : Fin n → α → β → Prop}
    (h : ∀ i, Coupled (Rel i) 1 0 (d i) (d' i)) : Coupled (fun v v' => ∀ i, Rel i (v i) (v' i)) 1 0 (each n d) (each n d') := by
  induction n with
  | zero => exact Coupled.pure fun i => i.elim0
  | succ n ih =>
    refine coupled_seq (h 0) fun a b r => coupled_seq (ih fun i => h i.succ) fun v v' r' => Coupled.pure fun i => ?_
    cases i using Fin.cases with
    | zero => exact r
    | succ i => exact r' i

/-- The sums of pads beside fixed cells. -/
def giver (x : Masked (places R C Cs) (Cell R)) (G : Given (places R C Cs)) := fixed g (giving (V := Cell.Val R) x G)
theorem law_raise (q : Work R α) (G : Given (places R C Cs)) : lawWith (giver C Cs g) (raise C Cs q) G = (fixed g q).map (·, G) := by
  induction q with
  | ret a => exact (PMF.pure_map (·, G) a).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    refine (lawWith_seq (giver C Cs g) (call (R := Masked.Val (places R C Cs) (Cell.Val R)) (.inl x)) _ G).trans ?_
    rw [lawWith_call]
    exact (PMF.pure_bind _ _).trans (ih _)
theorem law_mask (x : Mask (places R C Cs)) (G : Given (places R C Cs)) :
    lawWith (giver C Cs g) (call (R := Masked.Val (places R C Cs) (Cell.Val R)) (.inr x)) G = give x G := by
  rw [lawWith_call]; exact fixed_sample g _
/-- The law of a new sum among `R₂`. -/
def newSum (n : Name) (a : p.Helper) (G : p.Helper → Option (Vec 6 Fq)) : PMF (Vec 6 Fq) :=
  if a ∈ p.narrow n \ C then (unif (Vec 6 Fq)).map fun u =>
    if ∀ i ∈ (p.narrow n \ C).erase a, G i ≠ none then -∑ i ∈ (p.narrow n \ C).erase a, (G i).getD 0 else u
  else .pure 0
theorem gives {n : ℕ} (f : Fin n → Name) (inj : Injective f) (P : Fin n → Prop) [DecidablePred P] (a : p.Helper) (G : Given (places R C Cs))
    (new : ∀ i, G (.inr (f i)) a = none) :
    Coupled (fun r v => r.1 = v ∧ (∀ i, P i → a ∈ p.narrow (f i) \ C → r.2 (.inr (f i)) = update (G (.inr (f i))) a (some (v i))) ∧
        ∀ z, (∀ i, P i → a ∈ p.narrow (f i) \ C → z ≠ .inr (f i)) → r.2 z = G z) 1 0
      (lawWith (giver C Cs g) (each n fun i => if P i then maskN C Cs (f i) a else pure 0) G)
      (each n fun i => if P i then newSum C (f i) a (G (.inr (f i))) else pure 0) := by
  induction n generalizing G with
  | zero => exact Coupled.pure ⟨rfl, fun i => i.elim0, fun _ _ => rfl⟩
  | succ n ih =>
    have e : Coupled (fun (r : Vec 6 Fq × Given (places R C Cs)) v => r.1 = v ∧
          r.2 = if P 0 ∧ a ∈ p.narrow (f 0) \ C then G.put ⟨.inr (f 0), a⟩ v else G) 1 0
        (lawWith (giver C Cs g) (if P 0 then maskN C Cs (f 0) a else pure 0) G) (if P 0 then newSum C (f 0) a (G (.inr (f 0))) else pure 0) := by
      by_cases s : P 0
      · rw [if_pos s, if_pos s, maskN, law_mask, give, newSum]
        by_cases k : a ∈ p.narrow (f 0) \ C
        · rw [if_pos k, if_pos k]
          dsimp only
          rw [new 0]
          have sk : P 0 ∧ a ∈ p.narrow (f 0) \ C := ⟨s, k⟩
          by_cases all : ∀ i ∈ (p.narrow (f 0) \ C).erase a, G (.inr (f 0)) i ≠ none
          · simp only [if_pos all]; exact coupled_maps _ fun u _ => ⟨rfl, (if_pos sk).symm⟩
          · simp only [if_neg all]; exact coupled_maps _ fun u _ => ⟨rfl, (if_pos sk).symm⟩
        · rw [if_neg k, if_neg k]; exact Coupled.pure ⟨rfl, (if_neg fun h => k h.2).symm⟩
      · rw [if_neg s, if_neg s]; exact Coupled.pure ⟨rfl, (if_neg fun h => s h.1).symm⟩
    rw [each, each, lawWith_seq]
    refine coupled_seq e ?_
    rintro ⟨v, G'⟩ _ ⟨rfl, hG⟩
    dsimp only at hG
    have off (y) (hy : P 0 → a ∈ p.narrow (f 0) \ C → y ≠ .inr (f 0)) : G' y = G y := by
      rw [hG]; split_ifs with s
      · exact update_of_ne (hy s.1 s.2) _ _
      · rfl
    have ne (i : Fin n) : G' (.inr (f i.succ)) = G (.inr (f i.succ)) := off _ fun _ _ e => Fin.succ_ne_zero i (inj (Sum.inr.inj e))
    have := ih (fun i => f i.succ) (inj.comp (Fin.succ_injective _)) (fun i => P i.succ) G' fun i => by rw [ne]; exact new _
    simp only [ne] at this
    rw [lawWith_seq]
    refine coupled_seq this ?_
    rintro ⟨w, G''⟩ _ ⟨rfl, h1, h2⟩
    refine Coupled.pure ⟨rfl, fun i s k => ?_, fun y hy => (h2 y fun i s k => hy i.succ s k).trans (off y (hy 0))⟩
    cases i using Fin.cases with
    | zero =>
      refine (h2 _ fun i _ _ e => Fin.succ_ne_zero i (inj (Sum.inr.inj e)).symm).trans ?_
      rw [hG, if_pos ⟨s, k⟩]; exact update_self ..
    | succ i => exact h1 i s k

/-! ## The invariant -/
/-- The helper has sent its term for the attempt. -/
def Sent (B : Board R) (n : Name) (a : p.Helper) : Prop :=
  (a, n.unpair.1) ∈ B.handed ∧ a ∈ p.narrow n \ C ∧ ∃ J ∈ B.jobs n.unpair.1, n.unpair.2 < J.order.attempts
/-- The sums that were given are the messages less the terms. `X` holds the terms `d_a` that were sent. -/
structure Facts (B : Board R) (X : Name → p.Helper → Vec 6 Fq) (G : Given (places R C Cs)) : Prop where
  labels : ∀ l j, G (.inl l) j = if j ∈ B.who l then some (B.sent l j - termAt C (tabOf g) j l) else none
  makers : ∀ n a, G (.inr n) a = if Sent C B n a then some (X n a - image B.matrix (B.noise n a)) else none
  handed : ∀ a b, (a, b) ∈ B.handed → B.jobs b ≠ none
  jobs : ∀ b J, B.jobs b = some J → B.key ≠ none ∧ J.Fine C ∧ ∀ n : Name, n.unpair.1 = b → B.image n = image B.matrix (∑ a, J.noise n a)
def withD (B : Board R) (X : Name → p.Helper → Vec 6 Fq) : Board R := { B with terms := X }
def Inv (u : Board R × Given (places R C Cs)) (B' : Board R) : Prop := ∃ X, B' = withD u.1 X ∧ Facts C Cs g u.1 X u.2
theorem allows_withD (B : Board R) (X) (x : Post R) : (withD B X).Allows C Cs cap x ↔ B.Allows C Cs cap x := by
  rcases x with _ | _ | _ | _ | _ | ⟨_, l⟩ | _ | _
  case send => cases l <;> rfl
  all_goals rfl
variable {C Cs g cap}
theorem Facts.withJob {B : Board R} {X G} (h : Facts C Cs g B X G) {a b J} (ok : B.Allows C Cs cap (.hand a b J)) :
    Facts C Cs g (B.withJob b J) X G ∧ (B.withJob b J).jobs b = some J ∧ (B.withJob b J).handed = B.handed := by
  obtain ⟨-, key, -, -, fine, e | ⟨e, -⟩⟩ := ok
  · rw [Board.withJob, if_neg (by simp [e])]; exact ⟨h, e, rfl⟩
  rw [Board.withJob, if_pos e]
  refine ⟨⟨h.labels, fun n a' => ?_, fun a' b' k => ?_, fun b' J' k => ?_⟩, update_self .., rfl⟩
  · rw [h.makers]
    by_cases k : n.unpair.1 = b
    · rw [if_neg fun s => h.handed _ _ s.1 (k ▸ e), if_neg fun s => h.handed _ _ s.1 (k ▸ e)]
    · have e : update B.jobs b (some J) n.unpair.1 = B.jobs n.unpair.1 := update_of_ne k _ _
      refine if_congr (by simp only [Sent, e]) (by simp only [Board.noise, e]; rfl) rfl
  · by_cases k' : b' = b
    · subst k'; simp
    · dsimp only; rw [update_of_ne k']; exact h.handed _ _ k
  · by_cases k' : b' = b
    · subst k'
      simp only [update_self, Option.some.injEq] at k
      subst k
      exact ⟨key, fine, fun n hn => if_pos hn⟩
    · dsimp only at k; rw [update_of_ne k'] at k
      obtain ⟨a₁, a₂, a₃⟩ := h.jobs b' J' k
      exact ⟨a₁, a₂, fun n hn => (if_neg (hn ▸ k')).trans (a₃ n hn)⟩
theorem withJob_withD (B : Board R) (X b J) : (withD B X).withJob b J = withD (B.withJob b J) X := by
  unfold Board.withJob
  by_cases e : B.jobs b = none
  · rw [if_pos e, if_pos (show (withD B X).jobs b = none from e)]; rfl
  · rw [if_neg e, if_neg (show ¬ (withD B X).jobs b = none from e)]
theorem Facts.note {B : Board R} {X G} (h : Facts C Cs g B X G) (j l) (v : l.Msg) :
    Facts C Cs g (B.note j l (termAt C (tabOf g) j l + v)) X (G.put ⟨.inl l, j⟩ v) := by
  refine ⟨fun l' i => ?_, fun n a => ?_, h.handed, h.jobs⟩
  · by_cases k : l' = l
    · subst k
      simp only [Given.put, Board.note, update_self]
      by_cases e : i = j
      · subst e; simp
      · rw [update_of_ne e, update_of_ne e, h.labels]; simp [e]
    · simp only [Given.put, Board.note, update_of_ne k]
      rw [update_of_ne (by simpa using k)]; exact h.labels l' i
  · simp only [Given.put]; rw [update_of_ne (by simp)]; exact h.makers n a
theorem sum_noise (ok : p.Ok) {J : Job R} (fine : J.Fine C) (A : Mat) (n : Name) :
    image A (∑ a, J.noise n a) = ∑ a ∈ p.narrow n \ C, image A (J.noise n a) := by
  rw [image_sum]
  refine (sum_subset (subset_univ _) fun a _ ha => ?_).symm
  have : J.noise n a = 0 := Prod.ext ((fine.2 n a).1 fun k => ha (sdiff_subset_sdiff (ok.nested n) Subset.rfl k)) ((fine.2 n a).2 ha)
  rw [this, image_zero]

theorem send_sim {B : Board R} {X G} (h : Facts C Cs g B X G) (j l) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv C Cs g r.2 r'.2) 1 0 (under (giver C Cs g) (asking C C' Cs cap) (.send j l) (B, G))
      (fixed g (board C Cs cap (padForm C C' Cs) (.send j l) (withD B X))) := by
  simp only [under, asking, board, allows_withD]
  by_cases ok : B.Allows C Cs cap (.send j l)
  swap
  · rw [if_neg ok, if_neg ok, lawWith_pure, PMF.pure_map]
    exact Coupled.pure ⟨by cases l <;> rfl, X, rfl, h⟩
  rw [if_pos ok, if_pos ok, lawWith_seq, law_raise, fixed_termW, PMF.pure_map, PMF.pure_bind, lawWith_seq, maskL, law_mask, give,
    if_pos (show j ∈ (places R C Cs).O (.inl l) from ok.1)]
  simp only [padForm, sendBy]
  have hj := h.labels l j
  by_cases w : j ∈ B.who l
  · rw [if_pos w] at hj
    rw [if_pos (show j ∈ (withD B X).who l from w), hj]
    dsimp only
    rw [PMF.pure_bind, lawWith_pure, PMF.pure_map, add_sub_cancel]
    refine Coupled.pure ⟨rfl, X, ?_, ?_⟩
    · simp only [Board.note, insert_eq_of_mem w, update_eq_self]
    · simpa only [Board.note, insert_eq_of_mem w, update_eq_self] using h
  rw [if_neg w] at hj
  rw [if_neg (show j ∉ (withD B X).who l from w), hj]
  dsimp only
  rw [PMF.bind_map, PMF.map_bind, fixed_bind, fixed_sample]
  refine coupled_seq ((coupled_unif (Equiv.addLeft (termAt C (tabOf g) j l))).mono (Rel' := fun a b => termAt C (tabOf g) j l + a = b)
    (fun _ _ e => e) le_rfl le_rfl) ?_
  rintro u _ rfl
  have all : (∀ i ∈ (l.listing.signers \ Cs).erase j, G (.inl l) i ≠ none) ↔ (l.listing.signers \ Cs).erase j ⊆ B.who l :=
    forall₂_congr fun i _ => by rw [h.labels]; simp
  simp only [comp, lawWith_pure, PMF.pure_map, fixed_bind, fixed_ite, fixed_map, fixed_each, fixed_tab, fixed_pure, each_pure', PMF.pure_bind, ite_pure]
  by_cases k : (l.listing.signers \ Cs).erase j ⊆ B.who l
  · have got : ∑ i ∈ (l.listing.signers \ Cs).erase j, (G (.inl l) i).getD 0 =
        ∑ i ∈ (l.listing.signers \ Cs).erase j, (B.sent l i - termAt C (tabOf g) i l) :=
      sum_congr rfl fun i hi => by rw [h.labels, if_pos (k hi), Option.getD_some]
    have e : termAt C (tabOf g) j l + -∑ i ∈ (l.listing.signers \ Cs).erase j, (G (.inl l) i).getD 0 =
        ∑ i ∈ l.listing.signers \ Cs, termAt C (tabOf g) i l - ∑ i ∈ (l.listing.signers \ Cs).erase j, B.sent l i := by
      rw [← add_sum_erase _ _ ok.1, got, sum_sub_distrib]; abel
    simp only [if_pos (all.2 k), if_pos (show (l.listing.signers \ Cs).erase j ⊆ (withD B X).who l from k)]
    exact Coupled.pure ⟨e, X, congrArg (fun m => (withD B X).note j l m) e.symm, h.note j l _⟩
  · simp only [if_neg (mt all.1 k), if_neg (show ¬ (l.listing.signers \ Cs).erase j ⊆ (withD B X).who l from k)]
    exact Coupled.pure ⟨rfl, X, rfl, h.note j l _⟩

theorem hand_sim (hp : p.Ok) {B : Board R} {X G} (h : Facts C Cs g B X G) (a b J) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv C Cs g r.2 r'.2) 1 0 (under (giver C Cs g) (asking C C' Cs cap) (.hand a b J) (B, G))
      (fixed g (board C Cs cap (padForm C C' Cs) (.hand a b J) (withD B X))) := by
  simp only [under, asking, board, allows_withD, withJob_withD]
  by_cases ok : B.Allows C Cs cap (.hand a b J)
  swap
  · rw [if_neg ok, if_neg ok, lawWith_pure, PMF.pure_map]
    exact Coupled.pure ⟨rfl, X, rfl, h⟩
  obtain ⟨h, job, handed⟩ := h.withJob ok
  have new : (a, b) ∉ (B.withJob b J).handed := handed ▸ ok.2.2.2.1
  have fits := ok.2.2.1
  have ha := ok.1
  rw [if_pos ok, if_pos ok]
  clear handed ok
  generalize B.withJob b J = B at *
  obtain ⟨-, fine, img⟩ := h.jobs b J job
  have noise (n : Name) (hn : n.unpair.1 = b) : B.noise n = J.noise n := by simp [Board.noise, hn, job]
  have sent (n : Name) (hn : n.unpair.1 = b) (hi : n.unpair.2 < J.order.attempts) (l) (hl : l ∈ p.narrow n \ C) : Sent C B n l ↔ (l, b) ∈ B.handed := by
    simp only [Sent, hn, hl, job, true_and]; exact and_iff_left ⟨J, rfl, hi⟩
  let τ := tabOf g; let m := pointsAt C' τ B b a; let ν := B.desk.naming b
  let dOf (i : Fin p.most) (u : Vec 6 Fq) : Vec 6 Fq := let n := nameOf b i
    if a ∉ p.narrow n then 0 else if ∀ l ∈ (p.narrow n \ C).erase a, (l, b) ∈ B.handed then B.image n - ∑ l ∈ (p.narrow n \ C).erase a, X n l else u
  have right : fixed g ((padForm C C' Cs).hand a b J (withD B X)) =
      (each p.most fun i => if i.val < J.order.attempts then (unif (Vec 6 Fq)).map fun u =>
        giftAt C Cs τ m ν a J.order.signers (nameOf b i) (J.noise (nameOf b i) a) (dOf i u) else .pure 0).map fun y =>
      (handFrom Cs τ m ν a b J.order y, withD B fun n => if n.unpair.1 = b then update (X n) a (beyond (y · |>.1.2.1) n.unpair.2) else X n) := by
    simp only [padForm, handBy, fixed_bind, fixed_points, PMF.pure_bind, fixed_each, fixed_ite, fixed_lift, fixed_gift, fixed_sealing, fixed_sample,
      fixed_map, fixed_tab, fixed_mine, fixed_pure, PMF.pure_map, ite_pure, each_pure', giftAt_set]
    rfl
  rw [fixed_map, right, PMF.map_comp, lawWith_seq, PMF.map_bind, PMF.map]
  have left := gives C Cs g (fun i : Fin p.most => nameOf b i) (fun i j e => Fin.ext (Nat.pair_eq_pair.1 e).2) (fun i => i.val < J.order.attempts) a G
    fun i => by rw [h.makers, if_neg fun s => new (by simpa using s.1)]
  let d (v : Fin p.most → Vec 6 Fq) (i : Fin p.most) : Vec 6 Fq :=
    if a ∈ p.narrow (nameOf b i) then image B.matrix (J.noise (nameOf b i) a) + v i else 0
  have mid : Coupled (fun v y => ∀ i, y i = gifts C Cs τ m ν a (J.noise · a) b J.order (d v) i) 1 0
      (each p.most fun i => if i.val < J.order.attempts then newSum C (nameOf b i) a (G (.inr (nameOf b i))) else pure 0)
      (each p.most fun i => if i.val < J.order.attempts then (unif (Vec 6 Fq)).map fun u =>
        giftAt C Cs τ m ν a J.order.signers (nameOf b i) (J.noise (nameOf b i) a) (dOf i u) else .pure 0) := by
    refine coupled_each (Rel := fun i v y => y = gifts C Cs τ m ν a (J.noise · a) b J.order (d fun _ => v) i) fun i => ?_
    have hn : (nameOf b i).unpair.1 = b := by simp
    unfold gifts
    by_cases hi : i.val < J.order.attempts
    swap
    · simp only [if_neg hi]; exact Coupled.pure rfl
    simp only [if_pos hi, newSum]
    by_cases k : a ∈ p.narrow (nameOf b i)
    swap
    · rw [if_neg fun s => k (mem_sdiff.1 s).1]
      exact coupled_right _ fun u _ => Coupled.pure (by simp only [dOf, d, k, not_false_eq_true, if_true, if_false])
    have k' : a ∈ p.narrow (nameOf b i) \ C := mem_sdiff.2 ⟨k, ha⟩
    rw [if_pos k']
    refine Coupled.map ((coupled_unif (Equiv.addLeft (image B.matrix (J.noise (nameOf b i) a)))).mono (fun u u' e => ?_) le_rfl le_rfl)
    refine congrArg _ ?_
    have each (l) (hl : l ∈ (p.narrow (nameOf b i) \ C).erase a) := sent _ hn (by simpa using hi) l (mem_of_mem_erase hl)
    have all : (∀ l ∈ (p.narrow (nameOf b i) \ C).erase a, G (.inr (nameOf b i)) l ≠ none) ↔
        ∀ l ∈ (p.narrow (nameOf b i) \ C).erase a, (l, b) ∈ B.handed := forall₂_congr fun l hl => by rw [h.makers, ← each l hl]; simp
    simp only [dOf, d, k, not_true_eq_false, if_true, if_false]
    by_cases s : ∀ l ∈ (p.narrow (nameOf b i) \ C).erase a, (l, b) ∈ B.handed
    · have got : ∑ l ∈ (p.narrow (nameOf b i) \ C).erase a, (G (.inr (nameOf b i)) l).getD 0 =
          ∑ l ∈ (p.narrow (nameOf b i) \ C).erase a, (X (nameOf b i) l - image B.matrix (J.noise (nameOf b i) l)) :=
        sum_congr rfl fun l hl => by rw [h.makers, if_pos ((each l hl).2 (s l hl)), Option.getD_some, noise _ hn]
      rw [if_pos s, if_pos (all.2 s), img _ hn, sum_noise hp fine, ← add_sum_erase _ _ k', got, sum_sub_distrib]
      abel
    · rw [if_neg s, if_neg (mt all.1 s)]; exact e.symm
  have both := left.trans mid
  rw [one_mul, mul_zero, add_zero] at both
  refine coupled_seq both ?_
  rintro ⟨v, G'⟩ y ⟨_, ⟨rfl, h1, h2⟩, hy⟩
  obtain rfl : y = gifts C Cs τ m ν a (J.noise · a) b J.order (d v) := funext hy
  dsimp only at h1 h2
  rw [lawWith_seq, law_raise, fixed_realHand, PMF.pure_map, PMF.pure_bind, lawWith_pure, PMF.pure_map, withTerms_from]
  refine Coupled.pure ⟨rfl, _, rfl, fun l j => ?_, fun n l => ?_, fun l b' k => ?_, h.jobs⟩
  · exact (congrFun (h2 (.inl l) (by simp)) j).trans (h.labels l j)
  · show G' (.inr n) l = if Sent C { B with handed := insert (a, b) B.handed } n l then some ((if n.unpair.1 = b then
      update (X n) a (beyond (fun i => (gifts C Cs τ m ν a (J.noise · a) b J.order (d v) i).1.2.1) n.unpair.2) else X n) l - image B.matrix (B.noise n l)) else none
    have old (k : l ≠ a ∨ n.unpair.1 ≠ b) (e : G' (.inr n) l = G (.inr n) l) : G' (.inr n) l = if Sent C { B with handed := insert (a, b) B.handed } n l then
        some ((if n.unpair.1 = b then update (X n) a (beyond (fun i => (gifts C Cs τ m ν a (J.noise · a) b J.order (d v) i).1.2.1) n.unpair.2)
          else X n) l - image B.matrix (B.noise n l)) else none := by
      have s : Sent C { B with handed := insert (a, b) B.handed } n l ↔ Sent C B n l :=
        and_congr_left' (by simp only [Set.mem_insert_iff, Prod.mk.injEq]; tauto)
      rw [e, h.makers, s]
      rcases k with k | k
      · split_ifs <;> simp [update_of_ne k]
      · rw [if_neg k]
    by_cases k : n.unpair.1 = b ∧ n.unpair.2 < J.order.attempts ∧ a ∈ p.narrow n \ C
    · obtain ⟨k₁, k₂, k₃⟩ := k
      have lt : n.unpair.2 < p.most := k₂.trans_le fits.2.1
      have en : nameOf b (⟨_, lt⟩ : Fin p.most) = n := by rw [← k₁]; exact Nat.pair_unpair n
      have up := h1 ⟨_, lt⟩ k₂ (en.symm ▸ k₃)
      rw [en] at up
      by_cases e : l = a
      · subst e
        rw [up, update_self, if_pos ⟨by simp [k₁], k₃, J, by simp [k₁, job], k₂⟩, if_pos k₁, update_self, beyond, dif_pos lt, gifts, if_pos k₂, giftAt_d,
          noise n k₁]
        simp only [d, en, (mem_sdiff.1 k₃).1, if_true, add_sub_cancel_left]
      · exact old (.inl e) (by rw [up, update_of_ne e])
    · have same : G' (.inr n) = G (.inr n) := h2 _ fun i hi hm e => k (by cases e; simpa using ⟨hi, by simpa using hm⟩)
      by_cases e : l ≠ a ∨ n.unpair.1 ≠ b
      · exact old e (congrFun same l)
      · push Not at e
        obtain ⟨rfl, e⟩ := e
        rw [same, h.makers, if_neg fun s => new (e ▸ s.1), if_neg]
        rintro ⟨-, s, J', j', lt⟩
        obtain rfl : J = J' := by simpa [e, job] using j'
        exact k ⟨e, lt, s⟩
  · rcases k with k | k
    · obtain ⟨-, rfl⟩ := Prod.mk.inj k; simp [handedOff, job]
    · exact h.handed l b' k

theorem sim (hp : p.Ok) : MoulinCores.Sim (Inv C Cs g) (under (giver C Cs g) (asking C C' Cs cap))
    fun x B => fixed g (board C Cs cap (padForm C C' Cs) x B) := by
  rintro x ⟨B, G⟩ _ ⟨X, rfl, h⟩
  dsimp only at h ⊢
  have quiet (x : Post R) (e : asking C C' Cs cap x B = raise C Cs (board C Cs cap (realForm C C' Cs) x B))
      (c : B.Allows C Cs cap x → ∃ r B₁, fixed g (board C Cs cap (realForm C C' Cs) x B) = .pure (r, B₁) ∧
        fixed g (board C Cs cap (padForm C C' Cs) x (withD B X)) = .pure (r, withD B₁ X) ∧ Facts C Cs g B₁ X G) :
      Coupled (fun r r' => r.1 = r'.1 ∧ Inv C Cs g r.2 r'.2) 1 0 (under (giver C Cs g) (asking C C' Cs cap) x (B, G))
        (fixed g (board C Cs cap (padForm C C' Cs) x (withD B X))) := by
    rw [under, e, law_raise]
    by_cases ok : B.Allows C Cs cap x
    · obtain ⟨r, B₁, a₁, a₂, a₃⟩ := c ok
      rw [a₁, a₂, PMF.pure_map, PMF.pure_map]; exact Coupled.pure ⟨rfl, X, rfl, a₃⟩
    · rw [board.eq_def, board.eq_def]
      dsimp only
      rw [if_neg ok, if_neg ((allows_withD ..).not.2 ok), fixed_pure, fixed_pure, PMF.pure_map, PMF.pure_map]
      exact Coupled.pure ⟨rfl, X, rfl, h⟩
  cases x with
  | send j l => exact send_sim C' h j l
  | hand a b J => exact hand_sim C' hp h a b J
  | oracle z =>
    refine quiet _ rfl fun ok => ⟨(B.set z).getD (g (.inr (.oracle z))), { B with toNotes := B.hear z ((B.set z).getD (g (.inr (.oracle z)))) }, ?_, ?_, ?_⟩
    · simp only [board, if_pos ok, fixed_map, fixed_read', PMF.pure_map]
    · simp only [board, if_pos ((allows_withD ..).2 ok), fixed_map, fixed_read', PMF.pure_map]; cases z <;> rfl
    · cases z <;> exact ⟨h.labels, h.makers, h.handed, h.jobs⟩
  | mac b a j s =>
    refine quiet _ rfl fun ok => ⟨g (.inr (.mac b a j s)), B, ?_, ?_, h⟩
    · simp only [board, if_pos ok, fixed_map, fixed_mine, PMF.pure_map]
    · simp only [board, if_pos ((allows_withD ..).2 ok), fixed_map, fixed_mine, PMF.pure_map]
  | key K =>
    have none' (ok : B.key = none) (b) : B.jobs b = none := by
      rcases e : B.jobs b with _ | J
      exacts [rfl, ((h.jobs b J e).1 ok).elim]
    refine quiet _ rfl fun ok => ⟨(), { B with key := some K }, ?_, ?_, h.labels, fun n a => ?_, h.handed, fun b J e => ?_⟩
    · simp only [board, if_pos ok, fixed_pure]
    · simp only [board, if_pos ((allows_withD ..).2 ok), fixed_pure]; rfl
    · rw [h.makers, if_neg fun s => h.handed _ _ s.1 (none' ok _), if_neg fun s => h.handed _ _ s.1 (none' ok _)]
    · rw [show B.jobs b = none from none' ok b] at e; cases e
  | enrol a S =>
    refine quiet _ rfl fun ok => ⟨(pointsAt C' (tabOf g) B 0 a).rows 0 (.enrol S) a (S \ Cs) (tabOf g (.rows (.enrol S))), B, ?_, ?_, h⟩
    · simp only [board, if_pos ok, realForm, fixed_map, fixed_bind, fixed_points, PMF.pure_bind, fixed_lift, enrol, fixed_look, PMF.pure_map]
    · simp only [board, if_pos ((allows_withD ..).2 ok), padForm, realForm, fixed_map, fixed_bind, fixed_points, PMF.pure_bind, fixed_lift, enrol,
        fixed_look, PMF.pure_map]
      rfl
  | seeds j l e =>
    let c (t : p.Place) : Long := (B.set (.commit l.coin (p.keeper (.coin l.coin) t) (e t))).getD
      (g (.inr (.oracle (.commit l.coin (p.keeper (.coin l.coin) t) (e t)))))
    refine quiet _ rfl fun ok => ⟨c = l.sealed ∧ (False → B.settled l = some e),
      { B with log := B.log.notes l.coin (p.keeper (.coin l.coin)) e c (List.finRange _) }, ?_, ?_, ⟨h.labels, h.makers, h.handed, h.jobs⟩⟩
    · simp only [board, if_pos ok, Notes.reads, fixed_map, fixed_each, fixed_read', each_pure', PMF.pure_map, fold_hears]; rfl
    · simp only [board, if_pos ((allows_withD ..).2 ok), Notes.reads, fixed_map, fixed_each, fixed_read', each_pure', PMF.pure_map, fold_hears]; rfl
  | «show» j l i b κ c =>
    refine quiet _ rfl fun ok => ⟨_, B, by simp only [board, if_pos ok, fixed_map, fixed_each, fixed_read', each_pure', PMF.pure_map]; rfl, ?_, h⟩
    simp only [board, if_pos ((allows_withD ..).2 ok), fixed_map, fixed_each, fixed_read', each_pure', PMF.pure_map]
    rfl

instance (c : Cell R) : Countable (c.Val R) := by
  rcases c with (c | c) | c
  · cases c <;> infer_instance
  · rcases c with z | _ | _ | _ | _ | _ | _ | _ | _
    · cases z <;> infer_instance
    all_goals infer_instance
  · rcases c with z | _ | _ | _ | _ | _
    · cases z <;> infer_instance
    all_goals infer_instance
/-- A bound under all fixed cells holds under drawn ones. -/
theorem lazy_le {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (q q' : Prog Z V Prop)
    (h : ∀ g, fixed g q True ≤ fixed g q' True) : lazy ν q (fun _ => none) True ≤ lazy ν q' (fun _ => none) True := by
  have z : PMF.pure False True = 0 := by simp
  have := Whole.lift ν q q' (pure False) (pure False) 1 0 fun g => by simpa [fixed_pure, z] using h g
  simpa [show lazy ν (pure False : Prog Z V Prop) (fun _ => none) = PMF.pure False from rfl, z] using this
end Pads

open Common Common.LowBits Pads in
theorem stepPads : StepPads := fun p R C C' Cs cap ε ε' E g u fine _ => by
  rw [add_zero]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((lazy_split C Cs _).trans ?_)
  have : ∀ y, Countable (V' (places R C Cs) (Cell.Val R) y) := by
    rintro (c | ⟨z, s⟩)
    · exact inferInstanceAs (Countable (c.Val R))
    · exact @Finite.to_countable _ (@Finite.of_fintype _ ((places R C Cs).vals z))
  refine (lazy_le _ _ ((Prod.fst <$> E.serve (asking C C' Cs cap) {}).via few) fun g => le_of_eq ?_).trans ((masks _ _).trans (lazy_le _ _ _ fun g => ?_))
  · rw [Pads.fixed_via (fixed_split C Cs g), Pads.fixed_via (fixed_few g), fixed_map, fixed_map, fixed_serve, fixed_serve]
    exact congrArg (fun h => (lawWith h E {}).map Prod.fst True) (funext fun x => funext fun B => fixed_asking C C' Cs cap g x B)
  · have := (sim (C := C) (Cs := Cs) (g := g) (cap := cap) C' fine.ok).under (s := ({}, fun _ _ => none)) (t := {})
      ⟨0, rfl, fun _ _ => (if_neg (by simp)).symm, fun _ _ => (if_neg fun s => s.1).symm, fun _ _ k => k.elim, fun _ _ e => by cases e⟩ Prop E ind ind_le_one
    rw [← mean_ind_true, ← mean_ind_true, fixed_map, fixed_map, fixed_serve, fixed_serve, Common.mean_map, Common.mean_map]
    refine le_of_eq_of_le ?_ this
    exact (mean_lawWith_map (h := giver C Cs g) _ _ _ _).trans (mean_lawWith_serve (giver C Cs g) _ E _ _ fun r => ind r.1.1)

end OutsideTables.Wire
