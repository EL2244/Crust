import Refine.Freshet.Proof.Prepare.Lot
import Refine.Freshet.Proof.Prepare.Vouch.Rows
import Refine.Freshet.Proof.Prepare.Vouch.Record
import Refine.Freshet.Proof.Card
import Refine.RangeKeys.Proof.SignerBase
/-! # Round 9 of a party -/
noncomputable section
namespace Refine.Freshet.Prepare
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare Vouch
open Refine.RangeKeys (fq AllRed rowsOf Gives A32 A64 Strings)
open Refine.RangeKeys (sfrom vempty zmut zref znew less times uadd umul dext rowsOf_row branch_ok branch_err residual_err)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem Vouch.seed_eq : shape.SEED_LEN = ok 51#usize := by
  refine Refine.RangeKeys.eq_ok ?_
  have : shape.SEED.val = 17 := by unfold shape.SEED; rfl
  unfold shape.SEED_LEN
  step as ⟨r, hr⟩
  scalar_tac

theorem vouch_spec [Lock] [X : Ext] (U : On X O grp g) (req : Slice U8) (x : party.Opened) (columns : Strings) (seed : A64) (lasting : A32)
    (own : Own g x.session.group (OpenedGood g x)) (hc : ∀ c ∈ columns.val, Short c.val) :
    x.vouch grp req columns seed lasting ⦃ r => Gives id finishedOf (TableGood ·.table) r
      ((openedOf x).vouch O g (bytes req.val) (owned columns.val) (bytes seed.val) (bytes lasting.val)) ⦄ := by
  have big := max_eq U.wide
  unfold party.Opened.vouch Opened.vouch Session.on
  dsimp only
  rw [Refine.RangeKeys.eq_ok (on_spec U.group U.fit x.session), bind_tc_ok]
  by_cases c0 : bytes x.session.group.val = g.mark
  swap
  · rw [if_neg c0, if_neg (show ¬ (openedOf x).session.group = _ from c0)]
    simp only [branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 rfl
  rw [if_pos c0, if_pos (show (openedOf x).session.group = _ from c0)]
  have hx := own c0
  obtain ⟨⟨⟨me, fit⟩, lk, pl, so, d1, d2, b1, b2, k1, -, c1, -, rs⟩, pr, kr, -, -, rr⟩ := id hx
  have hs := U.group.setting.ok.sizes
  obtain ⟨-, hv, -, -, -, hk, -⟩ := fit.sizes U.group.setting.ok
  generalize hsh : shapeOf x.session.shape = sh
  have esh : (openedOf x).session.shape = sh := hsh
  have ev : x.session.shape.views.val = sh.views := by rw [← hsh]; rfl
  have nl : x.session.shape.note.val.length ≤ 255 := by simpa [openedOf, sessionOf, shapeOf] using fit.2.2.1
  rw [esh] at fit pl so d2 k1 rs hv hk
  obtain ⟨m1, m2⟩ : 1 ≤ x.session.me.val ∧ x.session.me.val ≤ g.s.n := mem_parties.1 me
  have lm : x.plan.makers.val.length = g.s.f + 1 := by simpa [openedOf, planOf] using pl.1
  have lb : x.base.val.length = g.s.t := by simpa [openedOf] using b2
  have lc : x.columns.val.val.length = g.s.n := by simpa [openedOf, rowsOf] using c1
  have ly : x.keys.val.val.length = 256 * (g.s.groups * sh.keys) := by
    rw [← Nat.mul_assoc]; simpa [openedOf, Setting.width] using k1
  have gk : g.s.groups * sh.keys ≤ 3 * 16 := Nat.mul_le_mul (by omega) hk
  have ak : 51 * sh.keys * (g.s.f + 1) ≤ 51 * 16 * 43 := Nat.mul_le_mul (by omega) (by omega)
  have rl : g.s.recordLen * sh.views ≤ 16000 * 16384 := Nat.mul_le_mul (by
    have := U.group.setting.ok.2; unfold Setting.recordLen Setting.shareLen; omega) hv
  obtain ⟨i, e1, h1⟩ := spec_imp_exists (keys_spec U.wide U.group (hsh ▸ fit))
  rw [hsh] at h1
  obtain ⟨i2, e2, h2⟩ := times 51#usize 51 i (by omega)
  have l3 : x.plan.makers.len.val = g.s.f + 1 := by simpa using lm
  obtain ⟨a, e3, ha⟩ := spec_imp_exists (umul i2 x.plan.makers.len (by rw [h2, h1, l3]; omega))
  rw [h2, h1, l3] at ha
  obtain ⟨i6, e4, h6⟩ := times 774#usize 774 x.session.shape.views (by omega)
  obtain ⟨i7, e5, h7⟩ := spec_imp_exists (uadd a i6 (by omega))
  simp only [branch_ok, bind_tc_ok, e1, seed_eq, e2, e3, entry_len, e4, e5, ok_bind, esh, bytes_length]
  rw [show (openedOf x).plan.makers.length = _ from pl.1, ← ha]
  by_cases c1 : req.val.length ≠ a.val + 774 * sh.views
  · rw [if_pos (by scalar_tac), if_pos c1]
    exact (spec_ok _).2 rfl
  rw [if_neg (by scalar_tac), if_neg c1]
  rw [not_not] at c1
  apply spec_bind (plan_keys_spec U.at x.plan x.session.sid x.sorted.deref x.digests.deref req fit ⟨pl, pr⟩ (by rw [deref_val]; exact so)
    (by simpa [openedOf, owned] using d1) (by rw [deref_val]; exact d2) (by omega))
  rw [deref_val, deref_val]
  rintro (keys | k) hk' <;> simp only [Gives] at hk'
  swap
  · rw [show (openedOf x).plan.keys O g (openedOf x).session.sid (openedOf x).sorted (openedOf x).digests _ = _ from hk']
    exact (spec_ok _).2 rfl
  obtain ⟨y1, y2⟩ := hk'
  rw [show (openedOf x).plan.keys O g (openedOf x).session.sid (openedOf x).sorted (openedOf x).digests _ = _ from y1]
  simp only [Except.mapError, ok_bind]
  apply spec_bind (sfrom req a (by omega)); rintro s ⟨s1, s2⟩
  apply spec_bind (table_from_spec U.at x.session.shape x.digest keys x.base.deref s (by rw [deref_val]; omega))
  rw [deref_val, hsh, s1, bytes_drop]
  rintro (T | k) hT <;> simp only [Gives, id] at hT
  swap
  · rw [show tableFrom O g sh (openedOf x).digest _ (openedOf x).base _ = _ from hT]
    simp only [branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 rfl
  obtain ⟨t1, t2, -⟩ := hT
  rw [show tableFrom O g sh (openedOf x).digest _ (openedOf x).base _ = _ from t1]
  obtain ⟨-, tt, -⟩ := tableFrom_ok U.group.setting.ok fit (by simp) (by simpa using y2) b2 b1 t1
  have tv : T.terms.views.val = x.session.shape.views.val := ev ▸ congrArg Terms.views tt
  have tn : T.terms.note.val.length = x.session.shape.note.val.length := by
    simpa [tableOf, termsOf, Shape.terms, ← hsh, shapeOf] using congrArg (·.note.length) tt
  have tk : T.terms.keys.val.length = keys.val.length := by simpa [tableOf, termsOf, Shape.terms] using congrArg (·.keys.length) tt
  simp only [branch_ok, bind_tc_ok, ok_bind]
  apply spec_bind (exist_spec x.nonces t2 _ tv); intro ex hex
  have ln : (openedOf x).nonces.length = x.nonces.val.val.length := by simp [openedOf, rowsOf]
  rw [ln, ← ev]
  rcases ex with _ | _
  · rw [if_neg nofun, if_pos (by simpa [not_or] using mt hex.2 nofun)]
    exact (spec_ok _).2 rfl
  have hex := hex.1 rfl
  rw [if_pos rfl, if_neg fun ⟨v, h1, h2, h3⟩ => by have := hex v h1; omega]
  obtain ⟨o, e6, ho⟩ := spec_imp_exists (label_once_seed_spec U.runs U.wide seed lasting T.tab (UScalar.cast .U8 x.session.me))
  rw [show (UScalar.cast .U8 x.session.me).val = x.session.me.val by have := U.group.setting.ok.2; scalar_tac] at ho
  obtain ⟨j, e7, hj⟩ := less x.session.me (k := x.session.me.val - 1) (by omega)
  obtain ⟨hd, e8, p1, p2⟩ := spec_imp_exists (holding_head_spec U.wide x.session.me T.tab o x.keys.val.deref (by simpa using kr)
    (by rw [deref_val, ly]; exact Dvd.intro _ rfl) (by rw [deref_val]; omega))
  rw [deref_val] at p1 p2
  obtain ⟨n, e9, hn⟩ := spec_imp_exists (record_len_spec U.group.setting)
  obtain ⟨n1, e10, hn1⟩ := spec_imp_exists (umul n x.session.shape.views (by rw [hn, ev]; omega))
  rw [hn, ev] at hn1
  obtain ⟨n2, e11, -⟩ := spec_imp_exists (uadd hd.val.len n1 (by simp; omega))
  obtain ⟨w, e12, w1, w2⟩ := spec_imp_exists (dext (alloc.vec.Vec.with_capacity U8 n2) hd.val (by simp))
  simp only [with_capacity_val, List.length_nil, Nat.zero_add] at w1 w2
  obtain ⟨b, e13, q1, -⟩ := spec_imp_exists (vouch_body_spec U.wide grp.members T.tab T.terms (by omega))
  rw [U.group.members] at q1
  have eo : onceSeed O (bytes seed.val) (bytes lasting.val) (tableOf T).tab (openedOf x).session.me = bytes o.val := ho.symm
  have eh : holdingHead (openedOf x).session.me (tableOf T).tab (bytes o.val) (openedOf x).keys = bytes w.val := (w1.trans p1).symm
  have ec : (openedOf x).columns[(openedOf x).session.me - 1]! = [] ↔ x.columns.val.val[x.session.me.val - 1]!.val = [] := by
    rw [show (openedOf x).columns[_]! = _ from rowsOf_row x.columns.val.val _]
    exact List.map_eq_nil_iff
  simp only [lift, bind_tc_ok, e6, znew, zref, zmut, e7, Refine.RangeKeys.vget x.columns.val hj (by omega), vempty, e8, e9, e10, e11, e12,
    e13, uncurry_apply_pair, eo, eh, ← ec, decide_eq_true_eq]
  rw [← ev] at rs rl
  by_cases c2 : (openedOf x).columns[(openedOf x).session.me - 1]! = []
  · rw [if_pos c2] at rs
    rw [if_pos c2, if_pos c2]
    apply spec_bind (decode_rows_spec U x columns o lk (by omega) rr rs hc)
    rintro (z | k) hz <;> simp only [Gives, id] at hz
    swap
    · simp only [hz, branch_err, bind_tc_ok, residual_err]
      exact (spec_ok _).2 rfl
    simp only [hz.1, branch_ok, bind_tc_ok, ok_bind]
    unfold party.Opened.vouch_loop1
    apply spec_bind (records_loop U.group x z.val t2 hx hz.2.1 hz.2.2 tv hex w (by omega) _ ?_ ?_)
    · intro r hr
      exact (spec_ok _).2 ⟨by simp only [finishedOf, hr, q1]; rfl, t2⟩
    all_goals intros; unfold party.Opened.vouch_loop1.body; simp only [*, bind_tc_ok, zref, zmut, uncurry_apply_pair]
  · rw [if_neg c2] at rs
    rw [if_neg c2, if_neg c2]
    unfold party.Opened.vouch_loop2
    apply spec_bind (records_loop U.group x x.rows.val t2 hx rr rs tv hex w (by omega) _ ?_ ?_)
    · intro r hr
      exact (spec_ok _).2 ⟨by simp only [finishedOf, hr, q1]; rfl, t2⟩
    all_goals intros; unfold party.Opened.vouch_loop2.body; simp only [*, bind_tc_ok, zref, zmut, uncurry_apply_pair]

theorem vouches [Lock] (O : Oracles) (g : Group) : Vouches O g := fun _ U req =>
  ⟨vouch_spec U req, fun sh plan keys base h => spec_mono (table_from_spec U.at sh plan keys base req h) fun r hr => by
    cases r
    exacts [⟨hr.1, hr.2.1⟩, hr]⟩

end Refine.Freshet.Prepare
