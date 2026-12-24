import Refine.ChainLocked.Proof.Boards.Parts
import Refine.ChainLocked.Proof.Session.Marks
import Refine.Freshet.Proof.Holding
import Refine.Freshet.Proof.Stored
/-! # The session, and the node's own row and share -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open Refine.Freshet hiding Runs
open Refine.Freshet.Spec (Oracles Setting Holding Table mark readClaim)
open Refine.RangeKeys (Wide zref)
open Refine.RangeKeys.Spec (zeros)
open Refine.Chain (dig)
variable {S : _root_.Consensus.Suite} {O : Oracles} {R : Relay}

theorem arc_eq {T : Type} (a : alloc.sync.Arc T) : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a = ok a.val := rfl
theorem ok_pair {α β : Type} {a : α} {b : β} {P : α → β → Prop} (h : P a b) : (ok (a, b) : Result _) ⦃ r z => P r z ⦄ :=
  (spec_ok _).2 h
theorem owned_eq (a b : alloc.vec.Vec U8) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b ⦃ r => r = true ↔ ownedOf a = ownedOf b ⦄ := by
  have e : alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.deref b.deref := by
    simp [alloc.vec.partial_eq.PartialEqVec.eq, core.slice.cmp.PartialEqSlice.eq, UScalar.eq_equiv]
  rw [e, slice_eq]
  simp [ownedOf]

section
variable [Lock] [X : Ext]
theorem session_new_spec (U : Runs X S O R) {y s k} (table) (stored : Option (Usize × zeroize.Zeroizing (alloc.vec.Vec U8)))
    (hy : SettingIs y s) (hk : CardedGood s k) (hT : ∀ T ∈ table, TableGood T.val ∧ (T.val.tab = k.tab → (tableOf T.val).s = s))
    (hi : ∀ b ∈ stored, b.1.val < 2 ^ 32) : session.Session.new y k table stored ⦃ x => SessionGood x ∧
      sessionOf x = .new O s (cardedOf k) (table.map (tableOf ·.val)) (stored.map fun b => (b.1.val, ownedOf b.2.val)) ⦄ := by
  have es : (⟨y.n.val⟩ : Setting) = s := by rw [hy.n]
  have base {t h} (a : ∀ T ∈ t, TableGood T.val ∧ (tableOf T.val).s = s ∧ T.val.tab = k.tab)
      (b : ∀ z ∈ h, ∃ T ∈ t, z.val.tab = T.val.tab ∧ HoldingGood (tableOf T.val) z.val) : SessionGood ⟨y, k, t, h⟩ := by
    subst es; exact ⟨hy, hk, a, b⟩
  unfold session.Session.new session.fitting Session.new sessionOf
  rcases table with _ | T
  · simp only [branch_none, bind_tc_ok, from_residual_eq, session.loaded]
    exact (spec_ok _).2 ⟨base nofun nofun, by simp [es]⟩
  simp only [branch_some, bind_tc_ok, arc_eq, array_eq]
  have same : (tableOf T.val).tab = (cardedOf k).tab ↔ T.val.tab = k.tab :=
    bytes_inj.trans ⟨Std.Array.ext _ _, congrArg _⟩
  by_cases c : T.val.tab = k.tab
  swap
  · rw [if_neg (by simpa using c)]
    simp only [bind_tc_ok, session.loaded]
    exact (spec_ok _).2 ⟨base nofun nofun, by simp [es, Option.filter, mt same.1 c]⟩
  have good : ∀ Z ∈ some T, TableGood Z.val ∧ (tableOf Z.val).s = s ∧ Z.val.tab = k.tab := by
    rintro _ ⟨⟩; exact ⟨(hT _ rfl).1, (hT _ rfl).2 c, c⟩
  rw [if_pos (decide_eq_true c)]
  simp only [bind_tc_ok, session.loaded]
  rcases stored with _ | ⟨i, b⟩
  · simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨base good nofun, by simp [es, Option.filter, same.2 c]⟩
  simp only [uncurry_apply_pair, arc_eq, zref, bind_tc_ok, LawfulMonad.bind_assoc]
  have small : i.val < 2 ^ 32 := hi _ rfl
  have wide := U.wide
  unfold Wide at wide
  refine spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega)) fun m hm => ?_
  replace hm : m.val = i.val + 1 := hm
  refine spec_bind ((stores O U.wide U.locks).2 T.val m b.val.deref (hT _ rfl).1) ?_
  rw [deref_val, hm]
  rintro (h | e) hr
  · simp only [result_ok, branch_some, bind_tc_ok, ext.guard]
    have tab : bytes h.tab.val = bytes T.val.tab.val := by
      have := hr.1
      unfold loadStored at this
      split_ifs at this
      replace this := (loadAs_ok this).1
      unfold Refine.Freshet.Spec.load at this
      split_ifs at this
      exact (congrArg Holding.tab (Except.ok.inj this)).symm
    refine (spec_ok _).2 ⟨base good ?_, by simp [es, Option.filter, same.2 c, ownedOf, hr.1, Except.toOption]⟩
    rintro _ ⟨⟩
    exact ⟨T, rfl, Std.Array.ext _ _ (bytes_injective tab), hr.2⟩
  · simp only [result_err, branch_none, bind_tc_ok, from_residual_eq]
    have : loadStored O (tableOf T.val) (i.val + 1) (bytes b.val.val) = .error e := hr
    exact (spec_ok _).2 ⟨base good nofun, by simp [es, Option.filter, same.2 c, ownedOf, this, Except.toOption]⟩

omit [Lock] in
theorem scope_new_spec (x : session.Session) (d e coins forms) : held.Scope.new ⟨x⟩ d e coins forms ⦃ r =>
    r = if (sessionOf x).card.terms.note = note (dig d) e.val then some ⟨⟨x⟩, d, e, coins, forms⟩ else none ⦄ := by
  unfold held.Scope.new
  simp only [arc_eq, bind_tc_ok]
  refine spec_bind (note_spec d e) fun v ⟨hv, _⟩ => spec_bind (owned_eq _ v) fun b hb => ?_
  rw [hv] at hb
  split
  · exact (spec_ok _).2 (if_pos (hb.1 ‹_›)).symm
  · exact (spec_ok _).2 (if_neg (mt hb.2 ‹_›)).symm

omit [Lock] [X : Ext] in
/-- A plain vote after the mark. -/
theorem plainly_spec {T h} (o : Own T h) {call : Result (core.result.Result Unit freshet.Abort × freshet.holding.Holding)} {s}
    (hc : call ⦃ r y => Changes holdingOf (Own T) h r y s ⦄) :
    (do let (r, y) ← call; let q ← session.plain r; ok (q, y)) ⦃ r z => madeOf r z = plainly (holdingOf h) s ∧ Own T z ⦄ := by
  refine spec_bind hc ?_
  rintro ⟨_ | k, y⟩ hr <;> rcases s with k' | y' <;> simp only [Changes, Steps, Functor.map, Except.map] at hr
  · cases hr.1
  · cases hr.1
    simp only [session.plain, bind_tc_ok, uncurry_apply_pair]
    exact ok_pair ⟨rfl, hr.2⟩
  · obtain ⟨-, rfl⟩ := hr
    simp only [session.plain, bind_tc_ok, uncurry_apply_pair]
    exact ok_pair ⟨rfl, o⟩
  · cases hr.1
def gotOf : core.result.Result (alloc.vec.Vec U8) freshet.Abort → Option Bytes
  | .Ok v => some (ownedOf v)
  | .Err _ => none
def boxed : core.result.Result (alloc.vec.Vec U8) freshet.Abort → Option (zeroize.Zeroizing (alloc.vec.Vec U8))
  | .Ok v => some ⟨v⟩
  | .Err _ => none
omit [Lock] [X : Ext] in
theorem wiped_eq (r) : session.wiped r = ok (boxed r) := by
  cases r <;> simp only [session.wiped, Refine.RangeKeys.znew, bind_tc_ok, boxed]
omit [Lock] [X : Ext] in
theorem whole_eq (v : alloc.vec.Vec U8) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) v () = ok v.slice := rfl
omit [Lock] [X : Ext] in
theorem tried_of {T h r y s} (o : Own T h) (hr : Steps (fun v : alloc.vec.Vec U8 => bytes v.val) holdingOf (Own T) h r y s) :
    tried (holdingOf h) s = (gotOf r, holdingOf y) ∧ Own T y := by
  rcases r with v | k
  · rw [hr.1]; exact ⟨rfl, hr.2⟩
  · rw [hr.1, hr.2]; exact ⟨rfl, o⟩

omit [Lock] [X : Ext] in
theorem alike_spec (a b) : session.alike (boxed a) (boxed b) ⦃ r => ∀ z, madeOf r z =
    (if gotOf a ≠ gotOf b then none else some (gotOf a), holdingOf z) ⦄ := by
  unfold session.alike
  rcases a with v | k <;> rcases b with v' | k' <;> simp only [gotOf, boxed]
  · simp only [zref, whole_eq, slice_eq, to_vec_eq, bind_tc_ok, decide_eq_true_eq]
    have same : v.slice.val = v'.slice.val ↔ ownedOf v = ownedOf v' := by simp [ownedOf]; rfl
    split
    · exact (spec_ok _).2 fun z => by simp [madeOf, ← same.1 ‹_›, ownedOf]
    · exact (spec_ok _).2 fun z => by simp [madeOf, mt same.2 ‹_›]
  all_goals exact (spec_ok _).2 fun z => by simp [madeOf]

theorem row_spec (U : Runs X S O R) {T h} (hT : TableGood T) (o : Own T h) (i : Usize) (hi : i.val < 2 ^ 32) (locked view)
    (M : Slice U8) (hM : Short M.val) : session.row h T i locked view M ⦃ r z =>
      madeOf r z = row O (holdingOf h) (tableOf T) i.val locked view.val (bytesOf M) ∧ Own T z ⦄ := by
  have := max_eq U.wide
  have pass := plainly_spec o (pass_spec U.wide o view)
  unfold session.row row
  simp only [freshet.holding.Holding.impl.me, bind_tc_ok]
  step as ⟨j, hj⟩
  have me : h.me = j ↔ (holdingOf h).me = i.val + 1 := hj ▸ ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
  by_cases c : h.me = j
  swap
  · rw [if_neg c, if_neg fun k => c (me.2 k.1)]; exact pass
  rw [if_pos c]
  cases locked
  · rw [if_neg (by simp), if_neg (by simp)]; exact pass
  rw [if_pos rfl]
  refine spec_bind (table_place hT view) ?_
  rintro (p | k) hp
  · rw [hp.1, if_pos ⟨me.1 c, rfl, rfl⟩]
    simp only [core.result.Result.is_ok, bind_tc_ok, if_true]
    refine spec_bind (notarize_spec U.locks U.wide hT o M hM) fun ⟨r, y⟩ hr => ?_
    obtain ⟨e, oy⟩ := tried_of o hr
    simp only [uncurry_apply_pair, wiped_eq, bind_tc_ok]
    refine spec_bind (notarize_spec U.locks U.wide hT oy M hM) fun ⟨r', z⟩ h2 => ?_
    obtain ⟨e2, oz⟩ := tried_of oy h2
    have again : (gotOf r', holdingOf z) = (gotOf r, holdingOf y) := by
      rw [← e2]
      rcases r with v | k
      · rw [notarize_again hr.1]; rfl
      · rw [hr.2, hr.1]; rfl
    obtain ⟨a1, a2⟩ := Prod.mk.inj again
    rw [bytesOf, e]
    simp only [uncurry_apply_pair]
    refine spec_bind (alike_spec r r') fun q hq => ?_
    have hq := hq z
    rw [a1, if_neg (by simp), a2] at hq
    rcases q with (_ | x) | u <;> rcases r with v | k <;> simp [madeOf, gotOf] at hq <;>
      exact (spec_ok _).2 ⟨by simp [madeOf, gotOf, hq, a2], oz⟩
  · rw [show (tableOf T).place view.val = .error k from hp, if_neg (by simp [Except.toBool])]
    simpa only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false] using pass

theorem twice_spec (U : Runs X S O R) {x} (hx : SessionGood x) {T} (hT : T ∈ x.table) {h} (o : Own T.val h) (M head : Slice U8)
    (hM : Short M.val) (op) (hk : OpenedGood (sessionOf x).s.n op) : x.twice h T.val M head op ⦃ r z => Own T.val z ∧
      madeOf r z = match readClaim O (sessionOf x).s (bytesOf M) (bytesOf head) with
        | .error _ => (none, holdingOf h)
        | .ok c =>
          let one := tried (holdingOf h) ((holdingOf h).finalize O (tableOf T.val) (bytesOf M) (openedOf op))
          let two := tried one.2 (one.2.finalize O (tableOf T.val) (bytesOf M) c.accept)
          (if one.1 ≠ two.1 then none else some one.1, two.2) ⦄ := by
  obtain ⟨good, es, -⟩ := hx.table T hT
  unfold session.Session.twice
  refine spec_bind (claim_read_spec ⟨U.wide, U.locks, hx.setting⟩ M head hM) ?_
  rintro (cl | k) hr
  swap
  · rw [show readClaim O _ _ _ = .error k from hr]
    exact ok_pair ⟨o, rfl⟩
  rw [show readClaim O _ _ _ = _ from hr.1]
  simp only [freshet.notarization.Claim.accept, bind_tc_ok]
  refine spec_bind (finalize_spec U.locks U.wide good o M hM op (es ▸ hk.1)) fun ⟨r, y⟩ h1 => ?_
  obtain ⟨e1, oy⟩ := tried_of o h1
  rw [e1]
  simp only [uncurry_apply_pair, wiped_eq, bind_tc_ok]
  refine spec_bind (finalize_spec U.locks U.wide good oy M hM _ (es ▸ hr.2.2.2)) fun ⟨r', z⟩ h2 => ?_
  obtain ⟨e2, oz⟩ := tried_of oy h2
  rw [show tried (holdingOf y) ((holdingOf y).finalize O _ _ (claimOf cl).accept) = _ from e2]
  exact spec_bind (alike_spec r r') fun q hq => ok_pair ⟨oz, hq z⟩

theorem share_spec (U : Runs X S O R) {x} (hx : SessionGood x) {T} (hT : T ∈ x.table) {h} (o : Own T.val h) (i : Usize)
    (hi : i.val < 2 ^ 32) (view) (M : Slice U8) (hM : Short M.val) (known) (hk : ∀ k ∈ known, OpenedGood (sessionOf x).s.n k.2) :
    x.share h T.val i view M known ⦃ r z => Own T.val z ∧
      madeOf r z = share O (sessionOf x).s (holdingOf h) (tableOf T.val) i.val view.val (bytesOf M) (known.map pairOf) ⦄ := by
  have := max_eq U.wide
  have pass {z} (oz : Own T.val z) := spec_mono (plainly_spec oz (pass_final_spec U.wide oz view)) fun _ h => h.symm
  unfold session.Session.share share
  rcases known with _ | ⟨head, op⟩
  · exact pass o
  simp only [freshet.holding.Holding.impl.me, bind_tc_ok]
  step as ⟨j, hj⟩
  have me : h.me = j ↔ (holdingOf h).me = i.val + 1 := hj ▸ ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
  by_cases c : h.me = j
  swap
  · rw [if_neg c, Option.map_some, Option.filter, if_neg (by simpa using mt me.2 c)]; exact pass o
  rw [if_pos c, Option.map_some, Option.filter, if_pos (by simpa using me.1 c)]
  refine spec_bind (twice_spec U hx hT o M head.deref hM op (hk _ rfl)) fun ⟨r, z⟩ ⟨oz, e⟩ => ?_
  rw [show bytesOf head.deref = ownedOf head from congrArg bytes (deref_val head)] at e
  dsimp only [pairOf] at e ⊢
  generalize readClaim O _ _ _ = q at e ⊢
  have fails (e : r = .Err ()) {w} (ew : (none, holdingOf z) = w) : (do
      let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option (alloc.vec.Vec U8)) (core.convert.FromSame Unit) (.Err ())
      ok (r1, z)) ⦃ r z => Own T.val z ∧ madeOf r z = w ⦄ := by
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact ok_pair ⟨oz, ew⟩
  rcases r with (_ | v) | u <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair] <;>
    rcases q with k | cl <;> simp only [madeOf, Option.map_none, Option.map_some, Prod.mk.injEq] at e
  · cases e.1
  · obtain ⟨e1, e2⟩ := e
    split at e1 <;> simp only [Option.some.injEq, reduceCtorEq] at e1
    dsimp only
    rw [if_neg ‹_›, if_pos e1.symm, ← e2]
    exact pass oz
  · cases e.1
  · obtain ⟨e1, e2⟩ := e
    split at e1 <;> simp only [Option.some.injEq, reduceCtorEq] at e1
    dsimp only
    rw [if_neg ‹_›, if_neg (by rw [← e1]; simp), ← e1, ← e2]
    exact ok_pair ⟨oz, rfl⟩
  · exact fails rfl (by rw [e.2])
  · obtain ⟨e1, e2⟩ := e
    split at e1 <;> simp only [reduceCtorEq] at e1
    dsimp only
    rw [if_pos ‹_›]
    exact fails rfl (by rw [e2])
end

theorem casts [Lock] (S O R) : Casts S O R := fun U =>
  ⟨fun _ _ _ table stored hy hk hT hb => session_new_spec U table stored hy hk hT fun b e => (hb b e).1, fun x hx =>
    ⟨(spec_ok _).2 (by cases h : x.holding <;> simp [sessionOf, h]), (spec_ok _).2 rfl, scope_new_spec x,
      fun T hT _ i view M o hi hM => ⟨fun k => row_spec U (hx.table T hT).1 o i hi k view M hM, share_spec U hx hT o i hi view M hM⟩⟩⟩

end Refine.ChainLocked
