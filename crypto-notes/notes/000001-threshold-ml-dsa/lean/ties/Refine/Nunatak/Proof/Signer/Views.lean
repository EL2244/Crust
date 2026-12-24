import Refine.Nunatak.Proof.Signer.Mid
import Refine.Nunatak.Proof.AdderPlanes
/-! # What the model's functions read of a state -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}
open _root_.Nunatak.Adder (Bit Local bit)

/-- The two states hold the same halves of the first n openings. -/
def Agree (n : ℕ) (st st' : St) : Prop := ∀ j < n, ∀ m, (halvesOf st m).getD j 0 = (halvesOf st' m).getD j 0
theorem Agree.mono {n m} (h : Agree n st st') (l : m ≤ n) : Agree m st st' := fun j hj => h j (hj.trans_le l)
theorem Agree.of_eq (h : halvesOf st = halvesOf st') (n) : Agree n st st' := fun _ _ _ => by rw [h]
theorem loc_eq (st st' : St) : I.loc P st = I.loc P st' := by
  funext s k c
  have e : (I.indices st s k c).1 = (I.indices st' s k c).1 := by
    cases s
    · rfl
    · exact Eq.trans (b := commitIndex I.A (pieceOf I.me) 0 (noncePiece I.seedD I.sid I.rq.plan (I.rq.plan.placeOf k))
        ((I.seedD I.sid).attempt k) ((I.seedD I.sid).eta k) c) rfl rfl
  rw [Inputs.loc, Inputs.loc, e]
theorem ownLocals_eq (st st' : St) (side) : ownLocals I P st side = ownLocals I P st' side := by
  funext c
  cases side
  exacts [congrFun (congrFun (congrFun (loc_eq st st') .nonce) _) _, congrFun (congrFun (congrFun (loc_eq st st') .commit) _) _, rfl, rfl]
theorem Agree.openedOn {n} (h : Agree n st st') (s k c p) (l : I.openingOf s p < n) :
    I.openedOn st s k c p = I.openedOn st' s k c p := by
  simp only [Inputs.openedOn, Inputs.opened, h _ l]
theorem outputOf_congr (S : Adder.Shape) {e e' : ℕ → Bit} (h : ∀ p < S.n, e p = e' p) : outputOf S e = outputOf S e' :=
  Finset.sum_congr rfl fun p hp => by rw [h p (Finset.mem_range.1 hp)]
theorem Agree.gAt (h : Agree I.nonceOpenings st st') : I.gAt st = I.gAt st' := by
  funext j
  unfold Inputs.gAt
  split
  · rename_i l
    funext c
    refine congrArg Nat.cast (outputOf_congr _ fun p hp => h.openedOn _ _ _ _ ?_)
    have : p < 19 := hp
    simp only [Inputs.openingOf, Inputs.nonceOpenings, if_pos (show 0 < I.rq.plan.fresh by omega)]; omega
  · rfl
theorem Agree.indices (h : Agree I.nonceOpenings st st') : I.indices st = I.indices st' := by
  funext s k c; cases s
  · rfl
  · simp only [Inputs.indices, h.gAt]
theorem shareAt_congr {S : Adder.Shape} (L : Adder.Local S.n) (r) {e e' : ℕ → Bit} (p) (h : ∀ q, S.w ≤ q → q < p → e q = e' q) :
    shareAt S L r e p = shareAt S L r e' p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [shareAt]
    split
    · rfl
    · rw [h p (by omega) (by omega), ih fun q a b => h q a (by omega)]
theorem Agree.myHalf {o} (h : Agree o st st') : I.myHalf P st o = I.myHalf P st' o := by
  funext k c
  unfold Inputs.myHalf
  refine if_congr Iff.rfl rfl ?_
  by_cases l : o < I.nonceOpenings
  · rw [if_pos l, if_pos l]
    refine dite_congr rfl (fun g => ?_) fun _ => rfl
    refine congrArg (Adder.Local.sends _ _ _ _) (shareAt_congr _ _ _ fun q a b => h.openedOn _ _ _ _ ?_)
    simp only [Inputs.openingOf, Side.shape] at *; omega
  · rw [if_neg l, if_neg l, (h.mono (Nat.le_of_not_lt l)).indices, loc_eq st st']
    refine congrArg (Adder.Local.sends _ _ _ _) (shareAt_congr _ _ _ fun q a b => h.openedOn _ _ _ _ ?_)
    simp only [Inputs.openingOf, Side.shape] at *; omega
/-- The first opening of a side. -/
def base (I : In) : nunatak.adder.Side → ℕ | .Nonce | .BandNonce => 0 | .Commit | .BandCommit => I.nonceOpenings
theorem openingOf_base (side j) : I.openingOf (modelSide side) (3 + j) = base I side + j := by
  cases side <;> simp [Inputs.openingOf, modelSide, base]
theorem Agree.rBits {n side} (h : Agree n st st') (l : base I side ≤ n) :
    rBits I st (modelSide side) = rBits I st' (modelSide side) := by
  cases side
  · rfl
  · funext c; simp only [Exchange.rBits, (h.mono l).indices]
  · rfl
  · funext c; simp only [Exchange.rBits, (h.mono l).indices]
theorem Agree.eBits {n side} (h : Agree n st st') (c) {j} (l : base I side + j < n) :
    eBits I st (modelSide side) c (3 + j) = eBits I st' (modelSide side) c (3 + j) :=
  h.openedOn _ _ _ _ (by rw [openingOf_base]; exact l)
theorem shape_w (side) : (shape side).w = 3 := by cases side <;> rfl
theorem Agree.share {n side d} (h : Agree n st st') (l : base I side + d ≤ n) (c) :
    shareAt (shape side) (ownLocals I P st side c) (Exchange.rBits I st (modelSide side) c) (Exchange.eBits I st (modelSide side) c) (3 + d) =
    shareAt (shape side) (ownLocals I P st' side c) (Exchange.rBits I st' (modelSide side) c)
      (Exchange.eBits I st' (modelSide side) c) (3 + d) := by
  rw [ownLocals_eq st st', h.rBits (by omega)]
  refine shareAt_congr _ _ _ fun q a b => ?_
  rw [shape_w] at a
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le a
  exact h.eBits c (by omega)
theorem EvalAt.agree {n side e d} (v : EvalAt I P st side e d) (h : Agree n st st') (l : base I side + d ≤ n) :
    EvalAt I P st' side e d := by
  obtain ⟨⟨r, a, b⟩, c, f, g⟩ := v
  refine ⟨⟨r, by rw [← h.rBits (by omega)]; exact a, by rw [← ownLocals_eq st st']; exact b⟩, c, f, fun y hy => ?_⟩
  exact ⟨(g y hy).1.trans (h.share l y), fun j hj => ((g y hy).2 j hj).trans (h.eBits y (by omega))⟩
theorem GotAt.agree {n side planes d} (v : GotAt I st (modelSide side) planes d) (h : Agree n st st')
    (l : ∀ j < d, base I side + j < n) : GotAt I st' (modelSide side) planes d := by
  refine ⟨v.1, fun c hc j hj => (v.2 c hc j hj).trans ?_⟩
  simp only [gotBits, Inputs.sentOn, openingOf_base, h _ (l j (by omega))]

theorem Adding.congr (a : Adding I P st x) (h : halvesOf st = halvesOf st') : Adding I P st' x := by
  have m : mineN st' = mineN st := by rw [mineN, ← h]; rfl
  have t : theirsN st' = theirsN st := by rw [theirsN, ← h]; rfl
  refine ⟨by rw [m, t]; exact a.counts, fun o y hy => (a.honest o y (by rw [h]; exact hy)).trans (Agree.of_eq h o).myHalf, ?_, ?_, ?_⟩
  · have := a.nonce
    cases e : x.nonce <;> rw [e] at this
    exacts [this, ⟨this.1, t ▸ this.2.agree (.of_eq h _) le_rfl⟩]
  · have := a.commit
    cases e : x.commit <;> rw [e] at this
    · rw [m, t, ownLocals_eq st' st]; exact this
    · exact ⟨t ▸ this.1, t ▸ this.2.agree (.of_eq h _) le_rfl⟩
  · rw [t]
    exact ⟨GotAt.agree (side := .Nonce) a.got.1 (.of_eq h (theirsN st)) fun j l => by simpa [base] using l,
      GotAt.agree (side := .Commit) a.got.2 (.of_eq h (base I .Commit + theirsN st)) fun j l => by omega⟩
theorem firstTables_eq (st st' : St) : I.firstTables P st = I.firstTables P st' := by
  simp only [Inputs.firstTables, loc_eq st st']
theorem secondTables_eq (h : halvesOf st = halvesOf st') (j) : I.secondTables st j = I.secondTables st' j := by
  have a : I.openedOn st = I.openedOn st' := by
    funext s k c p; exact (Agree.of_eq h (I.openingOf s p + 1)).openedOn _ _ _ _ (Nat.lt_succ_self _)
  have b : I.sentOn st = I.sentOn st' := by funext m s k c p; simp only [Inputs.sentOn, h]
  simp only [Inputs.secondTables, a, b, (Agree.of_eq h _).indices]
theorem halves_of_view (h : view st = view st') : halvesOf st = halvesOf st' := by
  funext m; cases m
  exacts [congrArg Seen.theirs h, congrArg Seen.mine h]
theorem Proving.congr (a : Proving S I P st x) (h : view st = view st') : Proving S I P st' x := by
  have e := halves_of_view h
  have m : mineN st' = mineN st := by rw [mineN, ← e]; rfl
  have t : theirsN st' = theirsN st := by rw [theirsN, ← e]; rfl
  have c : coinsIn st' = coinsIn st := (congrArg Seen.coins h).symm
  have l : levelsIn st' = levelsIn st := (congrArg Seen.levels h).symm
  have co : coinsOut st' = coinsOut st := (congrArg Seen.shown h).symm
  have lo : levelsOut st' = levelsOut st := (congrArg Seen.sent h).symm
  have o : ownCoins S I st' = ownCoins S I st := by simp only [ownCoins, c]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [m, t, c, l, co, lo]; exact a.counts
  · rw [c]; exact a.coins
  · rw [t, co, lo, o, firstTables_eq st' st, ← secondTables_eq e]; exact a.prover
  · rw [l, ← secondTables_eq e]; exact a.verifier
  · rw [l, lo]; exact a.streams
theorem Core.at (h : Core S I P st x) : CoreAt S I P (view st) x := fun _ e =>
  ⟨h.fixed, h.adding.congr (halves_of_view e.symm), h.proving.congr e.symm⟩
theorem firstPart_eq (ans : Replies) (st st' : St) : val ans (I.firstPart P st) = val ans (I.firstPart P st') := by
  simp only [Inputs.firstPart, Inputs.dealerTables, loc_eq st st']

/-! ## States with one more half -/

def addMine (st : St) (hs : List (Opening .commit)) : St := { st with mine := st.mine ++ [⟨none, hs, none, none, none⟩] }
def addTheirs (st : St) (g : Opening .commit) : St := { st with theirs := st.theirs ++ [⟨none, [g], none, none, none⟩] }
theorem view_addMine (hs) : view (addMine st hs) = { view st with mine := (view st).mine ++ hs } := by
  simp [view, addMine, halvesOf, coinsIn, levelsIn, coinsOut, levelsOut]
theorem view_addTheirs (g) : view (addTheirs st g) = { view st with theirs := (view st).theirs ++ [g] } := by
  simp [view, addTheirs, halvesOf, coinsIn, levelsIn, coinsOut, levelsOut]
theorem addMine_true (hs) : halvesOf (addMine st hs) true = halvesOf st true ++ hs := congrArg Seen.mine (view_addMine hs)
theorem addMine_false (hs) : halvesOf (addMine st hs) false = halvesOf st false := rfl
theorem addTheirs_true (g) : halvesOf (addTheirs st g) true = halvesOf st true := rfl
theorem addTheirs_false (g) : halvesOf (addTheirs st g) false = halvesOf st false ++ [g] :=
  congrArg Seen.theirs (view_addTheirs g)
theorem agree_addMine (hs) : Agree (mineN st) st (addMine st hs) := fun j hj m => by
  cases m
  · rfl
  · rw [addMine_true, List.getD_append _ _ _ _ hj]
theorem agree_addTheirs (g) : Agree (theirsN st) st (addTheirs st g) := fun j hj m => by
  cases m
  · rw [addTheirs_false, List.getD_append _ _ _ _ hj]
  · rfl
/-- The halves that a signer has formed are those of the model's next body. -/
theorem nextHalves_eq {hs} (a : Adding I P st' x) (m : halvesOf st' true = halvesOf st true ++ hs)
    (t : halvesOf st' false = halvesOf st false) (e : mineN st' = min (theirsN st + 1) I.total) : hs = nextHalves I P st := by
  have len : mineN st + hs.length = min (theirsN st + 1) I.total := by rw [← e, mineN, mineN, m, List.length_append]
  have os : ((List.range I.total).filter fun o => mineN st ≤ o ∧ o ≤ theirsN st) = List.range' (mineN st) hs.length := by
    refine List.Perm.eq_of_pairwise' (r := (· < ·)) (List.Pairwise.filter _ List.pairwise_lt_range)
      (List.pairwise_lt_range' ..) ((List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (List.nodup_range' ..)).2 fun o => ?_)
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_range'_1]; omega
  have key (k : ℕ) (hk : k ≤ hs.length) : (List.range' (mineN st) k).foldl
      (fun acc o => acc ++ [I.myHalf P (addMine st acc) o]) [] = hs.take k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range'_concat, List.foldl_concat, ih (by omega), List.take_add_one, List.getElem?_eq_getElem (by omega), one_mul]
      congr 2
      rw [a.honest (mineN st + k) hs[k] (by rw [m, mineN, List.getElem?_append_right (by omega)]; simp)]
      refine Agree.myHalf fun j hj b => ?_
      cases b
      · rw [addMine_false, t]
      · rw [addMine_true, m, ← List.take_append_drop k hs, ← List.append_assoc, List.take_append_drop,
          List.getD_append (_ ++ _) (hs.drop k) _ _ (by simp [mineN] at hj ⊢; omega)]
  rw [nextHalves, os]
  exact (List.take_length.symm.trans (key _ le_rfl).symm)

/-! ## Halves as words -/

/-- The words v hold the half h on the coordinates of a side. -/
def Lane (s : Side) (n : ℕ) (v : List U64) (h : Opening .commit) : Prop :=
  ∀ c < 64 * (n * itemWords s), laneAt v c = h (split s c).1 (wide s (split s c).2)
theorem coords_eq (s : Side) : s.coords = 64 * itemWords s := by cases s <;> rfl
theorem itemWords_pos (s : Side) : 0 < itemWords s ∧ itemWords s ≤ 24 := by cases s <;> decide
theorem word_split (s : Side) (w b : ℕ) (hb : b < 64) : (64 * w + b) / s.coords = w / itemWords s ∧
    (64 * w + b) % s.coords = 64 * (w % itemWords s) + b := by
  cases s <;> simp only [Side.coords, itemWords] <;> omega
theorem Lane.bytes {p : Plan} {o v h} (l : Lane (sideAt p o) (p.items (sideAt p o)) v h) (n : v.length = halfWords p o) :
    (v.flatMap fun z => le 8 z.val) = halfBytes p o h := by
  have e : v.map (·.val) = (List.range (halfWords p o)).map (wordOf p o h) := by
    refine List.ext_getElem (by simp [n]) fun w a b => ?_
    have hw : w < v.length := by simpa using a
    rw [List.getElem_map, List.getElem_map, List.getElem_range, ← Nat.mod_eq_of_lt (show v[w].val < 2 ^ 64 from v[w].hBounds),
      ← Adder.sum_bits]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht := Finset.mem_range.1 ht
    have := l (64 * w + t) (by rw [n, halfWords] at hw; omega)
    rw [laneAt, show (64 * w + t) / 64 = w by omega, show (64 * w + t) % 64 = t by omega, getElem!_pos v w hw] at this
    rw [this]
    obtain ⟨x₁, x₂⟩ := word_split (sideAt p o) w t ht
    have := itemWords_pos (sideAt p o)
    have := Nat.mod_lt w this.1
    congr 3
    · simp only [split, x₁]
    · exact Fin.ext (by simp only [wide, split, x₂]; omega)
  rw [halfBytes, ← List.flatMap_map (wordOf p o h), ← e, List.flatMap_map]
theorem lane_from {p : Plan} {o} {v : List U64} {y : Bytes} (cap : p.items (sideAt p o) ≤ 64)
    (h : ∀ w < halfWords p o, (v[w]!).val = number ((y.drop (8 * w)).take 8)) :
    Lane (sideAt p o) (p.items (sideAt p o)) v (halfFrom p o y) := by
  intro c hc
  have pos := itemWords_pos (sideAt p o)
  have q : c / (sideAt p o).coords < p.items (sideAt p o) := by
    rw [coords_eq]; exact Nat.div_lt_of_lt_mul (by nlinarith)
  have k : (split (sideAt p o) c).1.val = c / (sideAt p o).coords := Nat.mod_eq_of_lt (q.trans_le cap)
  have hw : c / 64 < halfWords p o := by rw [halfWords]; omega
  obtain ⟨x₁, x₂⟩ := word_split (sideAt p o) (c / 64) (c % 64) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at x₁ x₂
  have m : (wide (sideAt p o) (split (sideAt p o) c).2).val = 64 * (c / 64 % itemWords (sideAt p o)) + c % 64 := x₂
  simp only [halfFrom, halfOf, k, m]
  rw [if_pos ⟨q, by rw [← x₂]; exact (split _ c).2.isLt⟩, x₁,
    show (64 * (c / 64 % itemWords (sideAt p o)) + c % 64) / 64 = c / 64 % itemWords (sideAt p o) by omega,
    show (64 * (c / 64 % itemWords (sideAt p o)) + c % 64) % 64 = c % 64 by omega, Nat.div_add_mod', laneAt, h _ hw]
  simp [List.getD_eq_getElem?_getD, hw]

end Refine.Nunatak.Engine.Exchange
