import Nunatak.Engine.Proof.Delivers.Counts
import Nunatak.Engine.Proof.Check.Complete
import Nunatak.Engine.Proof.Check.HidesTop
/-! # The exchange of two honest signers

Two signers send their bodies in turn (`Ex.tr`). When their parts are those of an honest dealer (`Ex.Honest`), each list of
halves, coins and levels that a signer sent is a prefix of one list of true values (`Ex.Good`), and each signer takes each
body of the other (`Ex.takes`). -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol
open Nunatak.Adder (Bit)

/-- The plain facts of one batch that the proofs below read. -/
structure Known : Prop where
  (sizes : Facts.Sizes) (lanes : Facts.Lanes) (causal : Facts.Causal) (sameTables : Facts.SameTables)
  (restrict : Facts.Restrict) (sameCoins : Facts.SameCoins) (sameTags : Facts.SameTags) (dealerHolds : Facts.DealerHolds)
  (signerHolds : Facts.SignerHolds) (rounds : Facts.Rounds)

/-- The check over the engine's field is complete at the engine's sizes. -/
theorem field_complete (hS : Facts.Sizes) (F : Field₂) (pr : List ℕ) (hpr : pr.sum ≤ Facts.maxSlots) (u v l₁ l₂ : ℕ → Bit)
    (h : Check.Holds pr u v l₁ l₂) (w : ℕ → F.E) (st₁ : Stream F) (pv : F.E) (pts : Fin 5 → F.E) :
    Check.Field.test F (Check.Field.pair₁ F pr u l₁ w st₁ pts)
      (Check.Field.pair₂ F pr v l₂ w (Check.Field.level F pr u v l₁ l₂ w st₁ pv pts) pv pts) := by
  obtain ⟨-, -, h3, h4, -, -, h7⟩ := hS
  obtain ⟨e1, e2⟩ := h4 F pr u v l₁ l₂ w st₁ pv pts hpr
  unfold Check.Field.test Check.Field.pair₂
  rw [e2, funext e1]
  exact Check.complete _ _ (h7 F) pr (h3 _ hpr).2.1 u v l₁ l₂ h w _ pv pts
theorem field_levelReads (F : Field₂) (pr : List ℕ) (u v l₁ l₂ : ℕ → Bit) (w : ℕ → F.E) (st₁ : Stream F) (pv : F.E)
    (pts pts' : Fin 5 → F.E) (i : Fin 5) (h : ∀ k, k < i → pts k = pts' k) :
    Check.Field.level F pr u v l₁ l₂ w st₁ pv pts i = Check.Field.level F pr u v l₁ l₂ w st₁ pv pts' i := by
  unfold Check.Field.level
  rw [Check.levelReads _ _ pr u v l₁ l₂ w _ pv pts pts' i h]

/-- The data of an exchange: the matrix, the request and its name, the seeds, the roundings that each signer kept, and each
signer's part. -/
structure Ex (F : Field₂) (M : EtaMac) where
  (A : Mat) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) (g : Signer → ℕ → Vec 5 (ZMod 8))
  (P : Signer → Part F M)

/-- The sender of body `k` of the exchange. -/
def who : ℕ → Signer
  | 0 => 0
  | k + 1 => 1 - who k
theorem other_other (j : Signer) : 1 - (1 - j) = j := sub_sub_cancel 1 j
theorem signer_cases (j : Signer) : j = 0 ∨ j = 1 := by revert j; decide
theorem other_ne (j : Signer) : 1 - j ≠ j := by revert j; decide
theorem who_eq (k : ℕ) : who k = if k % 2 = 0 then 0 else 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [who, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h, Nat.add_mod]

variable {F : Field₂} {M : EtaMac} (o : (x : Call F M) → Call.Reply F M x)
namespace Ex
variable (e : Ex F M)
/-- The inputs of signer `j`. -/
def I (j : Signer) : Inputs F M := ⟨e.A, e.rq, e.sd, j, e.seed (pieceOf j), e.seed 2, e.g j⟩
/-- The count of openings. -/
def T : ℕ := (e.I 0).total
theorem total_eq (j : Signer) : (e.I j).total = e.T := rfl
/-- The state of signer `j` that sent `X` and took `Y`. -/
def at' (j : Signer) (X Y : List (Body F)) : RunState F M := ⟨some (e.P j), X, Y, false⟩
/-- The bodies before body `k`: those of its sender, and those of its receiver. -/
def tr : ℕ → List (Body F) × List (Body F)
  | 0 => ([], [])
  | k + 1 => ((tr k).2, (tr k).1 ++ [next o (e.I (who k)) (e.P (who k)) (e.at' (who k) (tr k).1 (tr k).2)])
/-- Body `k` of the exchange. -/
def body (k : ℕ) : Body F := next o (e.I (who k)) (e.P (who k)) (e.at' (who k) (e.tr o k).1 (e.tr o k).2)
theorem tr_succ (k : ℕ) : e.tr o (k + 1) = ((e.tr o k).2, (e.tr o k).1 ++ [e.body o k]) := rfl
theorem cnt_tr (k : ℕ) : (cnt (e.tr o k).1, cnt (e.tr o k).2) = turn e.T k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [turn, ← ih]
    exact Prod.ext rfl (cnt_next o (e.I (who k)) (e.P (who k)) (e.at' (who k) (e.tr o k).1 (e.tr o k).2))
theorem cnt_tr₁ (k : ℕ) : cnt (e.tr o k).1 = (turn e.T k).1 := congrArg Prod.fst (e.cnt_tr o k)
theorem cnt_tr₂ (k : ℕ) : cnt (e.tr o k).2 = (turn e.T k).2 := congrArg Prod.snd (e.cnt_tr o k)
theorem turn_at {k : ℕ} (hk : k ≤ e.T + 11) : Turn e.T k := turn_ok (e.I 0) hk

/-! ## True values -/
/-- A state with the halves `a` sent and `b` received. -/
def only (a b : List (Opening .commit)) : RunState F M :=
  ⟨none, [⟨none, a, none, none, none⟩], [⟨none, b, none, none, none⟩], false⟩
theorem only_true (a b : List (Opening .commit)) : Inputs.halvesOf (only (F := F) (M := M) a b) true = a := by
  simp [Inputs.halvesOf, only]
theorem only_false (a b : List (Opening .commit)) : Inputs.halvesOf (only (F := F) (M := M) a b) false = b := by
  simp [Inputs.halvesOf, only]
/-- The first `n` halves of each signer when both follow the adder. -/
def hs : ℕ → Signer → List (Opening .commit)
  | 0, _ => []
  | n + 1, j => hs n j ++ [(e.I j).myHalf (e.P j) (only (hs n j) (hs n (1 - j))) n]
/-- Half `n` of signer `j`. -/
def half (j : Signer) (n : ℕ) : Opening .commit := (e.I j).myHalf (e.P j) (only (e.hs n j) (e.hs n (1 - j))) n
theorem hs_eq (n : ℕ) (j : Signer) : e.hs n j = (List.range n).map (e.half j) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, ← ih]; rfl
theorem hs_getD {n x : ℕ} (h : x < n) (j : Signer) : (e.hs n j).getD x 0 = e.half j x := by
  simp [hs_eq, List.getD_eq_getElem?_getD, h]
theorem length_hs (n : ℕ) (j : Signer) : (e.hs n j).length = n := by simp [hs_eq]
theorem myHalf_eq (hC : Facts.Causal) {j : Signer} {st : RunState F M} {m t x : ℕ}
    (h1 : Inputs.halvesOf st true = e.hs m j) (h2 : Inputs.halvesOf st false = e.hs t (1 - j)) (hm : x ≤ m) (ht : x ≤ t) :
    (e.I j).myHalf (e.P j) st x = e.half j x := by
  refine hC.1 F M _ _ _ _ x fun y hy => ?_
  unfold Inputs.opened
  rw [h1, h2, only_true, only_false, e.hs_getD (by omega), e.hs_getD (by omega), e.hs_getD hy, e.hs_getD hy]
theorem halves_with (st : RunState F M) (a : List (Opening .commit)) :
    Inputs.halvesOf (withHalves st a) true = Inputs.halvesOf st true ++ a := by simp [Inputs.halvesOf, withHalves]
theorem fold_halves (hC : Facts.Causal) {j : Signer} {st : RunState F M} {m t : ℕ}
    (h1 : Inputs.halvesOf st true = e.hs m j) (h2 : Inputs.halvesOf st false = e.hs t (1 - j)) (d : ℕ) (hd : m + d ≤ t + 1) :
    e.hs m j ++ (List.range' m d).foldl (fun acc x => acc ++ [(e.I j).myHalf (e.P j) (withHalves st acc) x]) [] =
      e.hs (m + d) j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, one_mul, ← List.append_assoc,
      ih (by omega), e.myHalf_eq hC (st := withHalves st _) (m := m + d) (t := t) (by rw [halves_with, h1, ih (by omega)]) h2 le_rfl (by omega)]
    rfl
/-- The state of signer `j` with all halves of both signers. -/
def full (j : Signer) : RunState F M := only (e.hs e.T j) (e.hs e.T (1 - j))
/-- The coins of signer `j`'s proof. -/
def coins (j : Signer) : Coins F := (e.seed (pieceOf (1 - j)) e.sd).coins j
/-- Coin `k` that signer `j` shows, with its tag. -/
def coin (j : Signer) (k : ℕ) : F.E × F.E :=
  (shown ((e.seed (pieceOf j) e.sd).coins (1 - j)) (five k), (Inputs.otherFromPart (e.P j)).2 (five k))
/-- The tables of signer `j`'s proof at its first verifier. -/
def u (j : Signer) := (e.I j).firstTables (e.P j) (e.full j)
/-- The tables of signer `j`'s proof at its second verifier. -/
def v (j : Signer) := (e.I j).secondTables (e.full j) j
/-- Level `i` of signer `j`'s proof. -/
def level (j : Signer) (i : Fin 5) : LevelVals F :=
  Check.Field.level F (e.u j).1 (e.u j).2.1 (e.v j).2.1 (e.u j).2.2 (e.v j).2.2 (ev o (weightsOf (e.coins j).1))
    ((e.seed (pieceOf j) e.sd).proof j) ((e.seed 2 e.sd).proof j 0) (points (e.coins j)) i
/-- The bodies `X` of signer `j` hold true values alone. -/
structure Good (j : Signer) (X : List (Body F)) : Prop where
  halves : X.flatMap (·.halves) = e.hs (cnt X).h j
  coins : X.filterMap (·.coin) = (List.range (cnt X).c).map (e.coin j)
  levels : X.filterMap (·.level) = (List.range (cnt X).l).map fun i => e.level o j (five i)

/-- The parts are those of an honest dealer, as far as the exchange reads them. -/
structure Honest : Prop where
  ok : e.rq.plan.Ok
  old : ∀ n, e.rq.plan.fresh ≤ n → e.g 0 n = e.g 1 n
  gs : ev o ((e.I 0).digests (e.P 0)) = ev o ((e.I 1).digests (e.P 1))
  point : ∀ st st', (ev o ((e.I 0).firstPart (e.P 0) st)).1 = (ev o ((e.I 1).firstPart (e.P 1) st')).1
  test : ∀ st st', Check.Field.test F (ev o ((e.I 0).firstPart (e.P 0) st)).2 (ev o ((e.I 1).firstPart (e.P 1) st')).2
  tags : ∀ j, (Inputs.otherFromPart (e.P (1 - j))).2 = coinTags ((e.seed (pieceOf j) e.sd).coinKeys j) (e.coins j)
  pair : ∀ j, (Inputs.otherFromPart (e.P (1 - j))).1 = Check.Field.pair₁ F (e.u j).1 (e.u j).2.1 (e.u j).2.2
    (ev o (weightsOf (e.coins j).1)) ((e.seed (pieceOf j) e.sd).proof j) (points (e.coins j))

variable {e o}
theorem second_full (hC : Facts.Causal) (old : ∀ n, e.rq.plan.fresh ≤ n → e.g 0 n = e.g 1 n) (i j : Signer)
    {st : RunState F M} (h1 : Inputs.halvesOf st true = e.hs e.T i) (h2 : Inputs.halvesOf st false = e.hs e.T (1 - i)) :
    (e.I i).secondTables st j = e.v j := by
  have hij : i = j ∨ i = 1 - j := by clear h1 h2; revert i j; decide
  refine hC.2.1 F M (e.I i) (e.I j) st (e.full j) j rfl rfl rfl rfl (fun n hn => ?_) (fun x _ => ?_) fun x _ => ?_
  · have := old n hn
    show e.g i n = e.g j n
    revert i j; intro i j _ _ _
    fin_cases i <;> fin_cases j <;> simp [this]
  · show (Inputs.halvesOf st (decide (j = i))).getD x 0 = (Inputs.halvesOf (e.full j) (decide (j = j))).getD x 0
    rw [decide_eq_true (rfl : j = j), full, only_true]
    rcases hij with rfl | rfl
    · rw [decide_eq_true rfl, h1]
    · rw [decide_eq_false (other_ne j).symm, h2, other_other]
  · unfold Inputs.opened
    rw [h1, h2, full, only_true, only_false]
    rcases hij with rfl | rfl
    · rfl
    · rw [other_other]; funext k c; exact add_comm _ _
theorem holds_own (K : Known) (j : Signer) : Facts.HoldsOn (e.u j) (e.v j) := by
  refine K.signerHolds F M (e.I j) (e.P j) (e.full j) fun x hx => ?_
  change x < e.T at hx
  rw [full, only_true, e.hs_getD hx, e.myHalf_eq K.causal (only_true _ _) (only_false _ _) hx.le hx.le]
theorem shape_u (K : Known) (j : Signer) :
    (e.u j).1 = Facts.laneShape e.rq.plan.fresh e.rq.plan.attempts.length Facts.signerShape :=
  K.lanes.1 e.rq _ _ (K.sizes.1 ((e.I j).loc (e.P j) (e.full j)) j 0 0 0).2.2.1
theorem shape_v (K : Known) (j : Signer) :
    (e.v j).1 = Facts.laneShape e.rq.plan.fresh e.rq.plan.attempts.length Facts.signerShape :=
  K.lanes.1 e.rq _ _ (K.sizes.1 ((e.I j).loc (e.P j) (e.full j)) j (fun s k c => ((e.I j).indices (e.full j) s k c).2)
    ((e.I j).openedOn (e.full j)) ((e.I j).sentOn (e.full j) (decide (j = (e.I j).me)))).2.2.2

theorem getD_map_range {α : Type} (f : ℕ → α) {n k : ℕ} (h : k < n) (d : α) : ((List.range n).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, h]
theorem filterMap_concat_ite {α β : Type} (f : α → Option β) (l : List α) (a : α) (c : Prop) [Decidable c] (v : β)
    (h : f a = if c then some v else none) : (l ++ [a]).filterMap f = l.filterMap f ++ if c then [v] else [] := by
  rw [List.filterMap_append]
  split <;> simp_all
theorem five_val {k : ℕ} (h : k < 5) : (five k).val = k := Nat.mod_eq_of_lt h

/-- The next body keeps the values true. -/
theorem Good.next (K : Known) (H : e.Honest o) {j : Signer} {X Y : List (Body F)} (gx : e.Good o j X)
    (gy : e.Good o (1 - j) Y)
    (h3 : Cnt.Level (cnt X) (cnt Y) → (cnt X).h + Cnt.halves e.T (cnt X) (cnt Y) = e.T ∧ (cnt Y).h = e.T) :
    e.Good o j (X ++ [next o (e.I j) (e.P j) (e.at' j X Y)]) := by
  have hc := cnt_next o (e.I j) (e.P j) (e.at' j X Y)
  have hh : e.hs (cnt X).h j ++ newHalves (e.I j) (e.P j) (e.at' j X Y) =
      e.hs ((cnt X).h + Cnt.halves e.T (cnt X) (cnt Y)) j := by
    by_cases h0 : Cnt.halves e.T (cnt X) (cnt Y) = 0
    · have := length_newHalves (e.I j) (e.P j) (e.at' j X Y)
      rw [List.length_eq_zero_iff.1 (this.trans h0), h0]; simp
    · unfold newHalves
      rw [opens_eq]
      exact e.fold_halves K.causal (st := e.at' j X Y) (m := (cnt X).h) (t := (cnt Y).h) gx.halves gy.halves
        (Cnt.halves e.T (cnt X) (cnt Y)) (by unfold Cnt.halves at h0 ⊢; omega)
  change cnt (X ++ [_]) = Cnt.next e.T (cnt X) (cnt Y) at hc
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, List.flatMap_append, gx.halves]
    simpa [next_halves, Cnt.next] using hh
  · rw [hc, filterMap_concat_ite _ _ _ _ _ (next_coin o _ _ _), gx.coins]
    by_cases hl : Cnt.Coin e.T (cnt X) (cnt Y)
    · rw [if_pos ((sendsCoin_iff (e.I j) (e.at' j X Y)).2 hl)]
      simp only [Cnt.next, if_pos hl]
      rw [List.range_succ, List.map_append]; rfl
    · rw [if_neg (mt (sendsCoin_iff (e.I j) (e.at' j X Y)).1 hl)]
      simp [Cnt.next, if_neg hl]
  · rw [hc, filterMap_concat_ite _ _ _ _ _ (next_level o _ _ _), gx.levels]
    by_cases hl : Cnt.Level (cnt X) (cnt Y)
    swap
    · rw [if_neg (mt (sendsLevel_iff (e.at' j X Y)).1 hl)]
      simp [Cnt.next, if_neg hl]
    · rw [if_pos ((sendsLevel_iff (e.at' j X Y)).2 hl)]
      simp only [Cnt.next, if_pos hl]
      rw [List.range_succ, List.map_append, List.map_singleton]
      refine congrArg (fun x => _ ++ [x]) ?_
      obtain ⟨e1, e2⟩ := h3 hl
      have hcs : Inputs.coinsIn (withHalves (e.at' j X Y) (newHalves (e.I j) (e.P j) (e.at' j X Y))) =
        (List.range (cnt Y).c).map (e.coin (1 - j)) := gy.coins
      have hl2 : (cnt X).l + 1 ≤ (cnt Y).c := hl.2
      unfold Inputs.myLevel
      simp only [ev_bind, ev_pure, hcs]
      rw [second_full K.causal H.old j (e.I j).me (by rw [halves_with, ← e1, ← hh]; exact congrArg (· ++ _) gx.halves)
        (by rw [← e2]; exact gy.halves), (K.causal.2.2 F M (e.I j) (e.P j) _ (e.full j)).2.1,
        getD_map_range _ (by omega)]
      have e0 : (e.coin (1 - j) 0).1 = (e.coins j).1 := by simp only [coin, coins, other_other]; rfl
      rw [e0]
      refine field_levelReads F _ _ _ _ _ _ _ _ _ _ _ fun k hk => ?_
      have hk' : k.val < (cnt X).l := by
        have : k.val < (five (cnt X).l).val := hk
        rwa [five_val hl.1] at this
      have hl1 : (cnt X).l < 5 := hl.1
      rw [getD_map_range _ (by omega)]
      simp only [coin, coins, other_other, shown, points]
      rw [if_neg (by intro e5; have := congrArg Fin.val e5; rw [five_val (by omega)] at this; simp at this)]
      refine congrArg (fun x => (((e.seed (pieceOf (1 - j)) e.sd).coins j).2 x).1) (Fin.ext ?_)
      show (five (k.val + 1)).val - 1 = k.val
      rw [five_val (by omega)]; rfl

/-- A signer takes the next body of the other, if the test of the other's proof passes at the fifth level. -/
theorem takes_of (H : e.Honest o) {j : Signer} {X Y : List (Body F)}
    (h1 : (cnt X).n = 0 ∨ Cnt.halves e.T (cnt X) (cnt Y) ≠ 0 ∨ Cnt.Coin e.T (cnt X) (cnt Y) ∨ Cnt.Level (cnt X) (cnt Y) ∨
      Cnt.End (cnt X) (cnt Y)) (h2 : (cnt X).h + Cnt.halves e.T (cnt X) (cnt Y) ≤ e.T)
    (pass : (cnt X).l = 4 → ∀ lv, (next o (e.I j) (e.P j) (e.at' j X Y)).level = some lv →
      ev o ((e.I (1 - j)).otherPasses (e.P (1 - j)) (e.at' (1 - j) Y X) (Inputs.levelsIn (e.at' (1 - j) Y X) ++ [lv]))) :
    Takes o (e.I (1 - j)) (e.P (1 - j)) (e.at' (1 - j) Y X) (next o (e.I j) (e.P j) (e.at' j X Y)) := by
  have hlen := length_newHalves (e.I j) (e.P j) (e.at' j X Y)
  refine ⟨next_ne_empty o (e.I j) (e.P j) (e.at' j X Y) h1, fun h => ?_, fun x h => ?_, ?_, fun x h => ?_,
    fun lv h => ?_, fun t h => ?_⟩
  · rw [next_first] at h
    intro (hX : X = [])
    rw [if_pos (show (e.at' j X Y).mine = [] from hX)] at h
    exact Option.some_ne_none _ h
  · rw [next_first] at h
    split at h
    swap
    · exact absurd h (by simp)
    next hX =>
    obtain rfl := Option.some.inj h
    refine ⟨hX, ?_⟩
    rcases signer_cases j with rfl | rfl
    · rw [sub_zero, if_neg (show ¬ (e.I 1).me = 0 from one_ne_zero)]
      exact ⟨H.point _ _, H.test _ _⟩
    · rw [sub_self, if_pos (show (e.I 0).me = 0 from rfl)]
      exact ⟨(H.point _ _).symm, H.test _ _⟩
  · rw [next_halves, hlen]; exact h2
  · rw [next_coin] at h
    split at h
    swap
    · exact absurd h (by simp)
    next hc =>
    obtain rfl := Option.some.inj h
    rw [sendsCoin_iff] at hc
    obtain ⟨c1, c2, c3, c4⟩ := hc
    change (cnt X).c < 5 at c3
    refine ⟨c3, ?_, ?_⟩
    · change if (cnt X).c = 0 then _ else _
      split
      · rw [next_halves, hlen]; exact c2
      · next h0 =>
        refine ⟨c4.resolve_left h0, fun i => ?_⟩
        simp only [shown]
        rw [if_neg (by
          intro e5; have := congrArg Fin.val e5
          rw [show Inputs.coinsOut (e.at' j X Y) = (cnt X).c from rfl, five_val c3] at this; exact h0 this)]
        exact Subtype.property (p := fun x => ∀ i, x ≠ F.nd i) _ i
    · have := H.tags (1 - j)
      rw [other_other] at this
      simp only [this, coinTags, coins, other_other]
      rfl
  · rw [next_level] at h
    split at h
    swap
    · exact absurd h (by simp)
    next hl =>
    refine ⟨hl.1, hl.2, fun h5 => ?_⟩
    exact pass h5 lv ((if_pos hl).trans h)
  · rw [next_fin] at h
    split at h
    swap
    · exact absurd h (by simp)
    next hf =>
    obtain rfl := Option.some.inj h
    refine ⟨List.length_eq_zero_iff.1 (Nat.eq_zero_of_not_pos hf.1), ?_⟩
    have g1 : ev o ((e.I (1 - j)).digests (e.P (1 - j))) = ev o ((e.I j).digests (e.P j)) := by
      rcases signer_cases j with rfl | rfl
      · rw [sub_zero, H.gs]
      · rw [sub_self, H.gs]
    have g2 (gs) : (e.I (1 - j)).transcript gs Y X = (e.I j).transcript gs X Y := by
      rcases signer_cases j with rfl | rfl
      · rw [sub_zero]; rfl
      · rw [sub_self]; rfl
    have ho : (e.I (1 - j)).other = j := other_other j
    rw [ho, g1]
    exact congrArg (fun T => endOf o (e.I j) j T (plain o (e.I j) (e.P j) (e.at' j X Y))) (g2 _).symm

/-- A signer takes the next body of the other. -/
theorem takes (K : Known) (H : e.Honest o) {j : Signer} {X Y : List (Body F)} (gx : e.Good o j X)
    (gy : e.Good o (1 - j) Y)
    (h1 : (cnt X).n = 0 ∨ Cnt.halves e.T (cnt X) (cnt Y) ≠ 0 ∨ Cnt.Coin e.T (cnt X) (cnt Y) ∨ Cnt.Level (cnt X) (cnt Y) ∨
      Cnt.End (cnt X) (cnt Y)) (h2 : (cnt X).h + Cnt.halves e.T (cnt X) (cnt Y) ≤ e.T)
    (h3 : Cnt.Level (cnt X) (cnt Y) → (cnt X).h + Cnt.halves e.T (cnt X) (cnt Y) = e.T ∧ (cnt Y).h = e.T)
    (h4 : (cnt X).l = 4 → (cnt X).h = e.T ∧ (cnt Y).h = e.T) :
    Takes o (e.I (1 - j)) (e.P (1 - j)) (e.at' (1 - j) Y X) (next o (e.I j) (e.P j) (e.at' j X Y)) := by
  have gn := gx.next K H gy h3
  refine takes_of H h1 h2 fun h5 lv h => ?_
  rw [next_level] at h
  split at h
  swap
  · exact absurd h (by simp)
  rename_i hl
  obtain ⟨e1, e2⟩ := h4 h5
  have hlv : Inputs.levelsIn (e.at' (1 - j) Y X) ++ [lv] = (List.range 5).map fun i => e.level o j (five i) := by
    have := gn.levels
    have hc : cnt (X ++ [next o (e.I j) (e.P j) (e.at' j X Y)]) = Cnt.next e.T (cnt X) (cnt Y) :=
      cnt_next o (e.I j) (e.P j) (e.at' j X Y)
    have hl' : Cnt.Level (cnt X) (cnt Y) := (sendsLevel_iff _).1 hl
    rw [filterMap_concat_ite _ _ _ _ _ (next_level o _ _ _), if_pos hl, Option.some.inj h, hc] at this
    simp only [Cnt.next, if_pos hl', h5] at this
    exact this
  unfold Inputs.otherPasses
  simp only [ev_bind, ev_pure, hlv]
  have ho : (e.I (1 - j)).other = j := other_other j
  rw [ho, second_full K.causal H.old (1 - j) j (by rw [← e2]; exact gy.halves)
    (by rw [other_other, ← e1]; exact gx.halves), H.pair j]
  have e3 : (fun i : Fin 5 => ((List.range 5).map fun i => e.level o j (five i)).getD i 0) = e.level o j := by
    funext i
    rw [getD_map_range _ i.isLt]
    congr 1
    exact Fin.ext (five_val i.isLt)
  rw [e3, shape_v K j, ← shape_u K j]
  exact field_complete K.sizes F _ (by rw [shape_u K j]; exact (K.sizes.2.1 _ _ H.ok.1 H.ok.2.2.1).2) _ _ _ _
    (holds_own K j) _ _ _ _

/-- Along the exchange both lists of bodies hold true values. -/
theorem good_tr (K : Known) (H : e.Honest o) {k : ℕ} (hk : k ≤ e.T + 12) :
    e.Good o (who k) (e.tr o k).1 ∧ e.Good o (1 - who k) (e.tr o k).2 := by
  induction k with
  | zero => exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  | succ k ih =>
    obtain ⟨gx, gy⟩ := ih (by omega)
    have ht := e.turn_at (k := k) (by omega)
    refine ⟨gy, ?_⟩
    rw [who, other_other]
    refine gx.next K H gy ?_
    rw [cnt_tr₁, cnt_tr₂]
    exact ht.2.2.1
/-- Each body of the exchange is taken. -/
theorem takes_body (K : Known) (H : e.Honest o) {k : ℕ} (hk : k ≤ e.T + 11) :
    Takes o (e.I (who (k + 1))) (e.P (who (k + 1))) (e.at' (who (k + 1)) (e.tr o k).2 (e.tr o k).1) (e.body o k) := by
  obtain ⟨gx, gy⟩ := good_tr K H (k := k) (by omega)
  have ht := e.turn_at hk
  refine takes K H gx gy ?_ ?_ ?_ ?_ <;> rw [cnt_tr₁, cnt_tr₂]
  exacts [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1]
end Ex
end Nunatak.Engine.Delivery
