import Refine.Freshet.Proof.Finalization.Shares
import Refine.Freshet.Proof.Finalization.Guess
import Refine.Freshet.Proof.Notarization
/-! # finalization.rs -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical ControlFlow
open Refine.Nilas (label first field Within modQ IsMat Words WordsK)
open Refine.RangeKeys (fq Red rowsOf arrays Wide Gives A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points numbers shuffled blend inner subVals)
open Refine.QuorumLock (Elem elem elemBytes Reduced AllReduced)
variable {O : Oracles} {s : Setting} {x : setting.Setting}
open Refine.RangeKeys (vto more yes no)

theorem digests_ne (a b : A64) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = ok (decide (bytes a.val ≠ bytes b.val)) := by
  rw [array_ne]
  exact congrArg _ (decide_eq_decide.2 (not_congr ⟨fun e => e ▸ rfl, fun e => Std.Array.ext _ _ (bytes_inj.1 e)⟩))
theorem clone_elem (a : Elem) : (core.clone.CloneArray 9#usize core.clone.CloneU32).clone a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 a fun _ _ => rfl)
  exact e

variable [Lock]
/-- The part of assemble after the first signature has failed. -/
def Spec.Shares.search (O : Oracles) (y : Shares) (k : Task) (P : List ℕ) : Option (Bytes × List ℕ) × Shares :=
  let r := y.guess O k 0 P
  let r := if r.made = none ∧ y.met < r.x.met then r.x.guess O k 1 P else r
  match r.made with
  | some σ => (some (σ, (r.x.inClear k.T.s).filter (· ∉ r.fit)), r.x)
  | none => (none, { r.x with spent := P.length })

theorem final_assemble_spec [X : Ext] (U : Under X O x s) {y : finalization.Shares} (hy : SharesGood O s y) {T : table.Table}
    (o : notarization.Opened) (coins : A32) (order : Slice Usize) (hT : TableGood T)
    (on : o.dig = y.dig → o.tab = T.tab → (tableOf T).s = s) (hM : Short o.message.val) (same : o.n.val = (tableOf T).s.n)
    (h1 : y.tally.tests.val < 2 ^ 61) (h2 : y.met.val < 2 ^ 61) (h3 : y.decodings.val < 2 ^ 61) :
    y.assemble T o coins order ⦃ r z => (r.map fun a => (bytes a.1.val, nats a.2.val), sharesOf z) =
      (sharesOf y).assemble O (tableOf T) (openedOf o) (bytes coins.val) (nats order.val) ∧ SharesGood O s z ⦄ := by
  have big := usize_big
  generalize hS : Shares.assemble O _ _ _ _ _ = S
  unfold Shares.assemble at hS
  unfold finalization.Shares.assemble
  simp only [digests_ne, bind_tc_ok]
  split
  · exact (spec_ok _).2 ⟨(yes hS (.inl (of_decide_eq_true ‹_›))).symm, hy⟩
  have c1 : ¬ bytes o.dig.val ≠ bytes y.dig.val := fun c => ‹¬ _ = true› (decide_eq_true c)
  split
  · exact (spec_ok _).2 ⟨(yes hS (.inr (of_decide_eq_true ‹_›))).symm, hy⟩
  have c2 : ¬ bytes o.tab.val ≠ bytes T.tab.val := fun c => ‹¬ _ = true› (decide_eq_true c)
  replace hS := no hS (not_or.2 ⟨c1, c2⟩)
  have es := on (Std.Array.ext _ _ (bytes_inj.1 (not_not.1 c1))) (Std.Array.ext _ _ (bytes_inj.1 (not_not.1 c2)))
  simp only [es] at hS
  have V : Under X O T.setting s := ⟨U.wide, U.runs, es ▸ hT.setting⟩
  have h := V.setting
  obtain ⟨-, f42, -, -, -, -, s5, -, d1, d2, -⟩ := h.ok.sizes
  have hd := h.degree
  apply spec_bind (tally_open_spec V hy.tally order h1)
  rintro ⟨r, t⟩ ⟨t1, t2, t3, t4⟩
  have good : SharesGood O s { y with tally := t } := ⟨t3 ▸ hy.lock, t2, hy.values,
    fun i v hv => ⟨(hy.shares i v hv).1, fun c => (hy.shares i v hv).2 ((has_congr (t1 ▸ open_ballots ..) _).1 c)⟩, hy.clear,
    fun i hi c => by have f := hy.fits i hi c; rwa [t1, open_keeps f.1], hy.failed, hy.count⟩
  have e1 : { sharesOf y with tally := (sharesOf y).tally.open O s (nats order.val) } = sharesOf { y with tally := t } := by
    simp only [sharesOf, t1]
  rw [e1, show (sharesOf y).tally.open O s (nats order.val) = tallyOf t from t1.symm] at hS
  have m0 : ({ y with tally := t } : finalization.Shares).spent.val = y.spent.val := rfl
  have m1 : ({ y with tally := t } : finalization.Shares).met = y.met := rfl
  have m2 : ({ y with tally := t } : finalization.Shares).decodings = y.decodings := rfl
  have m3 : ({ y with tally := t } : finalization.Shares).tally = t := rfl
  simp only [uncurry_apply_pair]
  generalize ({ y with tally := t } : finalization.Shares) = y1 at *
  have eo : (tallyOf t).opened = [] ↔ t.opened.val = [] := List.map_eq_nil_iff
  rcases r with _ | keys
  · have c : t.opened.val = [] := by by_contra c; simp [c] at t4
    simp only [branch_none, from_residual_eq, bind_tc_ok]
    exact (spec_ok _).2 ⟨(yes hS (eo.2 c)).symm, good⟩
  have c3 : t.opened.val ≠ [] := fun c => by simp [c] at t4
  have ek : keys.val = t.opened.val := by simpa [c3] using t4
  replace hS := no hS (eo.not.2 c3)
  simp only [branch_some, copy_vec _ clone_elem, bind_tc_ok]
  apply spec_bind (challenge_spec U.runs U.wide o hT hM same)
  rintro (ch | k) hch
  swap
  · rw [show Opened.challenge O _ _ = _ from hch] at hS
    exact (spec_ok _).2 ⟨hS, good⟩
  obtain ⟨ch1, ch2, ch3, -⟩ := hch
  have pT : Poised s T ch := ⟨hT, es, ch2, ch3⟩
  rw [ch1] at hS
  dsimp only at hS ⊢
  apply spec_bind (ranked_spec V good order)
  rintro ⟨P, y2⟩ ⟨p1, p2, p3, p4⟩
  have perm := p1 ▸ ranked_perm (O := O) (sharesOf y1) (by simpa [sharesOf, tallyOf] using good.tally.length) (nats order.val)
  rw [← p1, ← p2] at hS
  rw [← p2] at perm
  have m4 : y2.met.val = y.met.val := m1 ▸ congrArg Shares.met p2
  have m5 : y2.decodings.val = y.decodings.val := m2 ▸ congrArg Shares.decodings p2
  have nd : (nats P.val).Nodup := perm.nodup_iff.2 (nodup_parties.filter _)
  have fits (i : ℕ) (hi : i ∈ nats P.val) : (tallyOf y2.tally).Fits O i := of_decide_eq_true (List.mem_filter.1 (perm.subset hi)).2
  have lP : s.t ≤ P.val.length := by
    rw [← nats_length, perm.length_eq]
    exact (p3.tally.opened.resolve_left (by rwa [p4, m3])).2
  simp only [uncurry_apply_pair]
  rw [nats_length] at hS
  have sp : (sharesOf y).spent = y2.spent.val := m0.symm.trans (congrArg Shares.spent p2).symm
  split
  · exact (spec_ok _).2 ⟨(yes hS (show P.val.length = (sharesOf y).spent by scalar_tac)).symm, p3⟩
  replace hS := no hS (by scalar_tac)
  obtain ⟨d, ed, hd'⟩ := more T.setting.degree (by omega)
  rw [ed, bind_tc_ok]
  apply spec_bind (vto P d (by omega))
  rintro J ⟨j1, -⟩
  have eJ : nats J.val = (nats P.val).take (s.degree + 1) := by rw [j1, nats_take, hd', hd]
  have ek2 : (alloc.vec.Vec.deref ⟨keys⟩).val = y2.tally.opened.val := by rw [deref_val, vec_mk_val, ek, p4, m3]
  apply spec_bind (uncover_spec V p3 _ J ek2 (eJ ▸ fun i hi => fits i (List.mem_of_mem_take hi)))
  rintro y3 ⟨u1, u2, u3, u4, u5, -⟩
  rw [eJ] at u1
  rw [← u1] at hS
  apply spec_bind (final_sign_spec pT u2 o (bytes coins.val) P.deref (by rwa [deref_val])
    (by rw [deref_val, u3]; exact fun i hi => (fits i hi).has) (by rw [deref_val]; omega))
  rintro (_ | σ) hσ <;> rw [deref_val] at hσ <;> erw [← hσ] at hS
  swap
  · exact (spec_ok _).2 ⟨hS, u2⟩
  dsimp only
  apply spec_bind (uncover_spec V u2 _ P.deref (u3 ▸ ek2) (by rw [deref_val, u3]; exact fits))
  rintro y4 ⟨v1, v2, v3, v4, v5, v6⟩
  rw [deref_val] at v1 v6
  have m6 : y4.met.val = y.met.val := by rw [v4, u4, m4]
  have m7 : y4.decodings.val = y.decodings.val := by rw [v5, u5, m5]
  replace hS : (sharesOf y4).search O (taskOf T o ch (bytes coins.val)) (nats P.val) = S := by
    rw [← hS, v1, Shares.search, show (taskOf T o ch (bytes coins.val)).T.s = s from es, nats_length]; rfl
  unfold Shares.search at hS
  rw [show (taskOf T o ch (bytes coins.val)).T.s = s from es] at hS
  rw [clone_vec _ fun _ => rfl, bind_tc_ok]
  apply spec_bind (guess_spec U pT v2 o coins 0#u8 P nd v6 lP (by omega) (by omega))
  rintro ⟨_, y5⟩ ⟨made, fit, rfl, g1, g2, g3⟩
  rw [← show tryOf made fit.val y5 = Shares.guess O _ _ 0 _ from g1] at hS
  have m8 := g2.met
  have m9 := g2.decodings
  simp only [uncurry_apply_pair]
  apply spec_bind (Pₘ := fun u : finalization.Shares × Option (alloc.vec.Vec U8 × alloc.vec.Vec U32) => ∃ made' fit',
    u.2 = made'.map (·, fit') ∧ SharesGood O s u.1 ∧ (nats fit'.val).Sublist s.parties ∧ tryOf made' fit'.val u.1 =
      if (tryOf made fit.val y5).made = none ∧ (sharesOf y4).met < (tryOf made fit.val y5).x.met then
        (tryOf made fit.val y5).x.guess O (taskOf T o ch (bytes coins.val)) 1 (nats P.val) else tryOf made fit.val y5)
  · rcases made with _ | σ
    swap
    · exact (spec_ok _).2 ⟨_, _, rfl, g2.good, g3, (if_neg fun c => nomatch c.1).symm⟩
    simp only [Option.map_none, core.option.Option.is_none, Option.isNone_none, if_true]
    split
    swap
    · exact (spec_ok _).2 ⟨none, fit, rfl, g2.good, g3, (if_neg fun c => ‹¬ _› c.2).symm⟩
    apply spec_bind (guess_spec U pT g2.good o coins 1#u8 P nd (g2.inClear ▸ v6) lP (by omega) (by omega))
    rintro ⟨_, y6⟩ ⟨made', fit', rfl, q1, q2, q3⟩
    exact (spec_ok _).2 ⟨made', fit', rfl, q2.good, q3, q1.trans (if_pos ⟨rfl, ‹_›⟩).symm⟩
  rintro ⟨y6, _⟩ ⟨made', fit', rfl, q1, q2, q3⟩
  dsimp only at hS q1 q3
  rw [← q3] at hS
  rcases made' with _ | σ
  · refine (spec_ok _).2 ⟨?_, q1.lock, q1.tally, q1.values, q1.shares, q1.clear, q1.fits, q1.failed, q1.count⟩
    rw [← hS, nats_length, ← vec_len_val]; rfl
  simp only [uncurry_apply_pair, Option.map_some]
  apply spec_bind (outside_spec h.ok y6 q1.clear fit'.deref (by rw [deref_val]; exact q2.subset))
  intro l hl
  refine (spec_ok _).2 ⟨?_, q1⟩
  rw [← hS, Option.map_some, hl, deref_val]; rfl

theorem assembles (O : Oracles) (s : Setting) : Assembles O s := fun _ U =>
  ⟨shares_new_spec U, fun _ hy => ⟨shares_add_spec U.setting hy, fun _ o coins order => final_assemble_spec U hy o coins order⟩⟩

end Refine.Freshet
