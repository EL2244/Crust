import Refine.Nunatak.Proof.Signer.Mid
/-! # The view of a state after a body -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer} {own : Bytes}

theorem view_take (b : Body gfField) : view { st with theirs := st.theirs ++ [b] } = { view st with
    theirs := (view st).theirs ++ b.halves, coins := (view st).coins ++ b.coin.toList,
    levels := (view st).levels ++ b.level.toList } := by
  simp only [view, halvesOf, coinsIn, levelsIn, coinsOut, levelsOut, if_true, Bool.false_eq_true, if_false,
    List.flatMap_append, List.filterMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  cases h : b.coin <;> cases h' : b.level <;> simp [h, h']
theorem view_send (b : Body gfField) : view { st with mine := st.mine ++ [b] } = { view st with
    mine := (view st).mine ++ b.halves, shown := (view st).shown + b.coin.toList.length,
    sent := (view st).sent + b.level.toList.length } := by
  simp only [view, halvesOf, coinsIn, levelsIn, coinsOut, levelsOut, if_true, Bool.false_eq_true, if_false,
    List.flatMap_append, List.filterMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
  cases h : b.coin <;> cases h' : b.level <;> simp [h, h']
theorem exists_view (v : Seen) : ∃ st, view st = v := by
  refine ⟨⟨none, ⟨none, v.mine, none, none, none⟩ :: (List.replicate v.shown ⟨none, [], some 0, none, none⟩ ++
    List.replicate v.sent ⟨none, [], none, some 0, none⟩), ⟨none, v.theirs, none, none, none⟩ ::
    (v.coins.map (⟨none, [], some ·, none, none⟩) ++ v.levels.map (⟨none, [], none, some ·, none⟩)), false⟩, ?_⟩
  ext1 <;> simp [view, halvesOf, coinsIn, levelsIn, coinsOut, levelsOut, List.flatMap_map, List.filterMap_map,
    List.filterMap_replicate, List.flatMap_replicate, Function.comp_def]
theorem CoreAt.get {v} (h : CoreAt S I P v x) : ∃ st, view st = v ∧ Core S I P st x :=
  (exists_view v).imp fun _ e => ⟨e, h _ e⟩
theorem view_parts {v} (e : view st = v) : halvesOf st true = v.mine ∧ halvesOf st false = v.theirs ∧ coinsIn st = v.coins ∧
    levelsIn st = v.levels ∧ coinsOut st = v.shown ∧ levelsOut st = v.sent ∧ mineN st = v.mine.length ∧
    theirsN st = v.theirs.length := by subst e; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem secondTables_same (a : halvesOf st true = halvesOf st' true) (b : halvesOf st false = halvesOf st' false) (j) :
    I.secondTables st j = I.secondTables st' j := by
  have h (m) : halvesOf st m = halvesOf st' m := by cases m; exacts [b, a]
  have o : Nunatak.Engine.Inputs.opened st = Nunatak.Engine.Inputs.opened st' := by
    funext o k c; simp only [Nunatak.Engine.Inputs.opened, h]
  have e : I.openedOn st = I.openedOn st' := by funext s k c p; simp only [Nunatak.Engine.Inputs.openedOn, o]
  have g : I.gAt st = I.gAt st' := by
    funext n; unfold Nunatak.Engine.Inputs.gAt Nunatak.Engine.Inputs.gFresh; rw [e]
  have i : I.indices st = I.indices st' := by
    funext s k c; cases s <;> simp only [Nunatak.Engine.Inputs.indices, g]
  have s : I.sentOn st = I.sentOn st' := by funext m s k c p; simp only [Nunatak.Engine.Inputs.sentOn, h]
  simp only [Nunatak.Engine.Inputs.secondTables, e, i, s]
theorem readCoin_eq (a : coinsIn st = coinsIn st') (b : levelsOut st = levelsOut st') (n) :
    readCoin I st n = readCoin I st' n := by simp only [readCoin, a, b]
theorem readLevel_eq (a : levelsIn st = levelsIn st') (b : coinsOut st = coinsOut st')
    (h : 0 < coinsOut st → halvesOf st true = halvesOf st' true ∧ halvesOf st false = halvesOf st' false) :
    readLevel S I P st = readLevel S I P st' := by
  by_cases z : 0 < coinsOut st
  · simp only [readLevel, a, b, Nunatak.Engine.Inputs.otherPasses, secondTables_same (h z).1 (h z).2]
  · have r : 5 ≤ (levelsIn st').length ∨ coinsOut st' ≤ (levelsIn st').length := .inr (by omega)
    funext y
    simp only [readLevel, a, b, refuse, if_pos r]
    exact (rfl : (Except.error Abort.Order : Except _ _) = .error .Order)

variable (S I P st) in
/-- A body up to its end. -/
def readOpen : Reader (Body gfField) := do
  let has ← flagged
  refuse (has ≠ decide (st.theirs = [])) .Malformed
  let first ← if has then some <$> readFirst S I P st else pure none
  let count := number (← cut 1)
  let halves ← (List.range count).mapM fun i => readHalf I (theirsN st + i)
  let coin ← optional (readCoin I st (max (mineN st) (theirsN st + count)))
  let level ← optional (readLevel S I P st)
  pure ⟨first, halves, coin, level, none⟩
variable (S I P st) in
/-- The end of a body and the test of its length. -/
def readClose (o : Body gfField) : Reader (Body gfField) := do
  let fin ← optional (readEnd S I P st o)
  refuse ((← get) ≠ [] ∨ Bare { o with fin := fin }) .Malformed
  pure { o with fin := fin }
theorem readBody_eq : readBody S I P st = readOpen S I P st >>= readClose S I P st := by
  simp only [readBody, readOpen, readClose, bind_assoc, pure_bind]
  congr 1; funext has; congr 1; funext _; split <;> simp only [bind_assoc, pure_bind] <;> rfl
/-- The fields of the link may change. -/
theorem Core.relink (h : Core S I P st x) (a b c d e f g k) : Core S I P st { x with
    transcript := a, count_sent := b, count_got := c, swapped := d, ended := e, peer_ended := f, tags := g, failed := k } :=
  ⟨⟨h.fixed.me, h.fixed.sid, h.fixed.plan, h.fixed.common, h.fixed.matrix, h.fixed.old, h.fixed.swap, h.fixed.peer,
    h.fixed.keys, h.fixed.coins, h.fixed.sizes⟩, ⟨h.adding.counts, h.adding.honest, h.adding.nonce, h.adding.commit, h.adding.got⟩,
    h.proving.counts, h.proving.coins, h.proving.prover, h.proving.verifier, h.proving.streams⟩
theorem CoreAt.relink {v} (h : CoreAt S I P v x) (a b c d e f g k) : CoreAt S I P v { x with
    transcript := a, count_sent := b, count_got := c, swapped := d, ended := e, peer_ended := f, tags := g, failed := k } :=
  fun st e' => (h st e').relink ..
theorem room64 (w : Words64) : Usize.max = 2 ^ 64 - 1 := by
  have := Usize.max_def; unfold Words64 at w; simp_all [Usize.numBits]
@[simp] theorem res_branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) = ok (.Continue v) := rfl
@[simp] theorem res_branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) = ok (.Break (.Err e)) := rfl
@[simp] theorem res_back {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame E)
      (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem IsHalves.nil {p o} : IsHalves p o [] [] := ⟨rfl, fun _ _ h => by cases h⟩
theorem IsHalves.append {p o v w hs ks} (a : IsHalves p o v hs) (b : IsHalves p (o + hs.length) w ks) :
    IsHalves p o (v ++ w) (hs ++ ks) := by
  refine ⟨by simp [a.1, b.1], fun i y hy h hh => ?_⟩
  by_cases l : i < hs.length
  · rw [Option.mem_def, List.getElem?_append_left (a.1 ▸ l)] at hy
    rw [Option.mem_def, List.getElem?_append_left l] at hh
    exact a.2 i y hy h hh
  · rw [Option.mem_def, List.getElem?_append_right (by have := a.1; omega), a.1] at hy
    rw [Option.mem_def, List.getElem?_append_right (by omega)] at hh
    have := b.2 _ y hy h hh
    rwa [show o + hs.length + (i - hs.length) = o + i by omega] at this

end Refine.Nunatak.Engine.Exchange
