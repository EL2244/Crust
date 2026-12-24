import Refine.SeedEngineFirm.Proof.Dispute.Start
import Refine.SeedEngineFirm.Proof.Dispute.Levels
import Refine.SeedEngineFirm.Proof.Dispute.Parts
import Refine.SeedEngineFirm.Proof.Dispute.Row
import Refine.SeedEngineFirm.Proof.Dispute.Pads
import Refine.SeedEngineFirm.Proof.Dispute.Ties
import Refine.SeedEngineFirm.Proof.Spot
import Refine.SeedEngine.Proof.Keys.Misses
import Refine.SeedEngine.Proof.Name
/-! # Step 6 of the search, and the answers to a question -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}
variable {a : walk.Walk T} {W : Walk R} {O : Type} {J : Outer O} {o : O} {d : walk.Desk} {x : Slice (Option (alloc.vec.Vec U8))} {y : List Bytes}

theorem namesTo_below {U n : ℕ} (h : U < 2 ^ n) (bad : ℕ → Prop) : ∀ k ≤ (listed U).length, namesTo U bad k < 2 ^ n
  | 0, _ => by simp [namesTo]
  | k + 1, hk => by
    have a := namesTo_lt bad k hk
    have lt : (listed U)[k] < n := by
      by_contra c
      have := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by omega) (not_lt.1 c)))
      rw [(mem_listed.1 (List.getElem_mem hk)).2] at this; cases this
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show (listed U)[k] + 1 ≤ n from lt)
    rw [namesTo_succ bad hk, pow_succ] at *
    split <;> omega
theorem card_below {U n : ℕ} (h : U < 2 ^ n) : (members U).card ≤ n := by
  refine (card_le_card fun j m => mem_range.2 ?_).trans (card_range n).le
  by_contra c
  have := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by omega) (not_lt.1 c)))
  rw [(mem_filter.1 m).2] at this; cases this
theorem mark_one {U : ℕ} {bad : ℕ → Prop} {k : ℕ} (h : k < (listed U).length) (hb : bad k) (j : Usize) (hj : j.val = (listed U)[k])
    (s : U32) (hs : s.val = namesTo U bad k) : (1#u32 <<< j : Result U32) ⦃ r => (s ||| r).val = namesTo U bad (k + 1) ⦄ :=
  mark h true (by simp [hb]) j hj s hs
theorem card_succ {U k : ℕ} {bad : ℕ → Prop} (h : k < (listed U).length) (hb : bad k) :
    (members (namesTo U bad (k + 1))).card = (members (namesTo U bad k)).card + 1 := by
  have lt := namesTo_lt bad k h
  have no : (listed U)[k] ∉ members (namesTo U bad k) := fun m => by
    have := (mem_filter.1 m).2
    rw [Nat.testBit_lt_two_pow lt] at this; cases this
  obtain ⟨e1, e2⟩ := members_add (mem_listed.1 (List.getElem_mem h)).1 no
  rw [namesTo_succ bad h, if_pos hb, e1, e2, card_insert_of_notMem no]

theorem missing_spec (U : U32) (x : Slice (Option (alloc.vec.Vec U8))) (hl : x.val.length = (members U.val).card) :
    walk.take.missing U x ⦃ r => r.val = names U.val ((x.val.map (·.map (bytes ·.val)))[·]! = none) ⦄ := by
  have ll := listed_length U.val
  unfold walk.take.missing walk.take.missing_loop
  refine spec_bind (members_spec _) fun l el => index_loop _ (fun k (s : U32) => s.val = namesTo U.val ((x.val.map (·.map (bytes ·.val)))[·]! = none) k)
    _ _ _ _ (by simp) rfl ?_ ?_
  · intro k it it' s hk e hs
    have hk : k.val < x.val.length := by simpa using hk
    simp only [walk.take.missing_loop.body, e, bind_tc_ok, lift]
    step as ⟨z, ez⟩
    refine spec_bind (listed_at el k (by omega)) fun j ej => spec_bind (mark (by omega) _ ?_ j ej s hs) fun i hi => (spec_ok _).2 ⟨_, rfl, hi⟩
    rw [getElem!_pos _ _ (by simpa using hk), List.getElem_map, ← ez]
    cases z <;> simp
  · intro it it' s e hs
    simp only [walk.take.missing_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs.trans (namesTo_all _ (by simp; omega))⟩

theorem on_key_spec (W64 : Words64) {t : keys.Terms} (ht : Valid t) (hn : t.n.val = 3 * t.f.val + 1) (setup : Array U8 64#usize) (q : firm.spot.Spot)
    (hq : Bounded (siteIn q)) (c : Slice firm.spot.Signed) {p p'} (hc : c.val.map entryIn = [p, p']) (hp : p.by' < 32 ∧ p'.by' < 32) (U : U32)
    (hU : U.val < 2 ^ t.n.val) (x : Slice (Option (alloc.vec.Vec U8))) (hl : x.val.length = (members U.val).card) (hv : v.P.terms = t) :
    walk.take.keyed (t, setup) q c U x ⦃ r => IsNext C (deg v.P) r (onKey v (bytes setup.val) (siteIn q) p p' U.val (x.val.map (·.map (bytes ·.val)))) ⦄ := by
  have ll := listed_length U.val
  have l32 := listed_le U.val
  generalize ey : x.val.map (·.map (bytes ·.val)) = y
  have ly : y.length = x.val.length := by simp [← ey]
  unfold walk.take.keyed walk.take.keyed_loop
  refine spec_bind (members_spec _) fun l el => ?_
  have le : l.val.length = (listed U.val).length := by rw [← show nats l.val = _ from el]; simp
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec (alloc.vec.Vec U8) × U32 × U32 × U32) =>
    s.1.val.map (bytes ·.val) = (y.take k).reduceOption.filter (·.length = 32) ∧ s.1.val.length = (members s.2.1.val).card ∧ s.1.val.length ≤ k ∧
    s.2.1.val = namesTo U.val (fun j => ∃ z ∈ y[j]!, z.length = 32) k ∧ s.2.2.1.val = namesTo U.val (fun j => ∃ z ∈ y[j]!, z.length ≠ 32) k ∧
    s.2.2.2.val = namesTo U.val (y[·]! = none) k) (fun s => s.1.val.map (bytes ·.val) = y.reduceOption.filter (·.length = 32) ∧
    s.1.val.length = (members s.2.1.val).card ∧ s.2.1.val < 2 ^ t.n.val ∧ s.2.1.val = names U.val (fun j => ∃ z ∈ y[j]!, z.length = 32) ∧
    s.2.2.1.val = names U.val (fun j => ∃ z ∈ y[j]!, z.length ≠ 32) ∧ s.2.2.2.val = names U.val (y[·]! = none)) _ _ _ (by simp)
    ⟨rfl, by simp [SeedEngine.members], by simp, rfl, rfl, rfl⟩ ?_ ?_) ?_
  · rintro k it it' ⟨pts, held, bad, late⟩ hk e ⟨h1, h2, h3, h4, h5, h6⟩
    dsimp only at h1 h2 h3 h4 h5 h6
    have hk : k.val < (listed U.val).length := by simpa [le] using hk
    have ky : k.val < y.length := by omega
    simp only [walk.take.keyed_loop.body, e, bind_tc_ok, lift]
    step as ⟨z, ez⟩
    have yk : y[k.val]! = z.map (bytes ·.val) := by rw [getElem!_pos y _ ky, ez]; simp [← ey]
    have tk : y.take (k.val + 1) = y.take k.val ++ [z.map (bytes ·.val)] := by
      rw [List.take_succ_eq_append_getElem ky, ← yk, getElem!_pos y _ ky]
    have stay : ∀ {p : ℕ → Prop}, ¬ p k.val → namesTo U.val p k.val = namesTo U.val p (k.val + 1) := fun h => by rw [namesTo_succ _ hk, if_neg h, add_zero]
    cases z with
    | none =>
      refine spec_bind (listed_at el k hk) fun j ej => spec_bind (mark_one hk yk j ej late h6) fun i hi => (spec_ok _).2 ⟨_, rfl, ?_, h2, h3.trans (Nat.le_succ _),
        h4.trans (stay (by simp [yk])), h5.trans (stay (by simp [yk])), hi⟩
      simp [tk, h1, List.reduceOption_append]
    | some z =>
      have lz : (bytes z.val).length = z.val.length := by simp [bytes]
      dsimp only
      split
      · next c =>
        have c : z.val.length = 32 := by simpa using congrArg UScalar.val c
        have good : ∃ w ∈ y[k.val]!, w.length = 32 := ⟨_, yk, lz.trans c⟩
        refine spec_bind (listed_at el k hk) fun j ej => spec_bind (mark_one (bad := fun j => ∃ z ∈ y[j]!, z.length = 32) hk good j ej held h4) fun i hi => ?_
        rw [vecClone_eq _ (fun _ => rfl), bind_tc_ok]
        step as ⟨pts', ep⟩
        refine ⟨_, rfl, by simp [tk, ep, h1, List.reduceOption_append, lz, c], ?_, by simp [ep]; omega, hi, h5.trans (stay (by simp [yk, lz, c])),
          h6.trans (stay (by simp [yk]))⟩
        rw [hi, card_succ hk good, ← h4, ← h2]; simp [ep]
      · next c =>
        have c : z.val.length ≠ 32 := fun e => c (by scalar_tac)
        refine spec_bind (listed_at el k hk) fun j ej => spec_bind (mark_one (bad := fun j => ∃ z ∈ y[j]!, z.length ≠ 32) hk ⟨_, yk, lz ▸ c⟩ j ej bad h5)
          fun i hi => (spec_ok _).2 ⟨_, rfl, by simp [tk, h1, List.reduceOption_append, lz, c], h2, h3.trans (Nat.le_succ _), h4.trans (stay (by simp [yk, lz, c])), hi,
            h6.trans (stay (by simp [yk]))⟩
  · rintro it it' ⟨pts, held, bad, late⟩ e ⟨h1, h2, -, h4, h5, h6⟩
    simp only [walk.take.keyed_loop.body, e, bind_tc_ok]
    simp only [vec_len_val, le] at h1 h4 h5 h6
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at h1, h2, h4 ▸ namesTo_below hU _ _ le_rfl,
      h4.trans (namesTo_all _ le_rfl), h5.trans (namesTo_all _ le_rfl), h6.trans (namesTo_all _ le_rfl)⟩
  rintro ⟨pts, held, bad, late⟩ ⟨h1, h2, h3, h4, h5, h6⟩
  dsimp only at h1 h2 h3 h4 h5 h6 ⊢
  refine spec_bind (((Proof.opensKeys_holds W64).1 t held pts.deref ht h3 (hn ▸ card_below h3) (by simpa using h2)).2 q setup c hq fun s m => ?_) fun r hr => ?_
  · have : entryIn s ∈ [p, p'] := hc ▸ List.mem_map_of_mem m
    rcases List.mem_pair.1 this with e | e
    exacts [(congrArg Entry.by' e).trans_lt hp.1, (congrArg Entry.by' e).trans_lt hp.2]
  rw [deref_val, h1, hc, h4] at hr
  simp only [onKey, hv, ← hr, ← h5, ← h6]
  cases r with
  | some s => simp only [lift, bind_tc_ok]; exact (spec_ok _).2 (UScalar.val_or ..)
  | none =>
    simp only [Option.map_none, bne_iff_ne, ne_eq, UScalar.eq_equiv, show (0#u32).val = 0 from rfl]
    split
    · exact (spec_ok _).2 rfl
    split
    · exact (spec_ok _).2 rfl
    · unfold walk.STUCK; exact (spec_ok _).2 trivial

theorem slice_vec_eq (u : Slice U8) (p : alloc.vec.Vec U8) :
    Slice.Insts.CoreCmpPartialEqVec.eq Global core.cmp.PartialEqU8 u p ⦃ b => (b = true ↔ u.val = p.val) ⦄ := by
  have : ∀ a b : List U8, core.cmp.listEq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := fun a => by
    induction a with
    | nil => rintro (_ | _) <;> simp [core.cmp.listEq]
    | cons x a ih =>
      rintro (_ | ⟨y, b⟩)
      · simp [core.cmp.listEq]
      · by_cases e : x = y <;> simp [core.cmp.listEq, ih, e]
  unfold Slice.Insts.CoreCmpPartialEqVec.eq core.cmp.sameList
  split
  · simp [this]
  · next c => exact (spec_ok _).2 (iff_of_false (by simp) fun e => c (by rw [e]))
theorem sworn_spec (W64 : Words64) {roster board} (hr : IsRoster roster board) (setup : Array U8 64#usize) (q : firm.spot.Spot) (hq : Bounded (siteIn q))
    (j : Usize) (p : alloc.vec.Vec U8) (s : Slice U8) : walk.take.sworn (roster, setup) q (j, p) s ⦃ e g => let n := valueBytes (siteIn q)
      e.«by» = j ∧ e.values = p ∧ e.signature.val.length ≤ s.val.length ∧ (g = true → bytes e.signature.val = (bytes s.val).drop n) ∧
      (g = true ↔ n < (bytes s.val).length ∧ (bytes s.val).take n = bytes p.val ∧
        Claimed board (bytes setup.val) (siteIn q) ⟨j.val, bytes p.val, (bytes s.val).drop n⟩) ⦄ := by
  obtain ⟨h1, -, h2⟩ := ((Proof.spots_holds W64).2.2.2 q setup).2.2.2 hq
  have ls : (bytes s.val).length = s.val.length := by simp [bytes]
  unfold walk.take.sworn
  simp only [uncurry_apply_pair]
  refine spec_bind h1 fun n en => ?_
  rw [← en]
  split
  swap; · next c => exact (spec_ok _).2 ⟨rfl, rfl, by simp, nofun, by simp [ls]; scalar_tac⟩
  next c =>
  have c : n.val < s.val.length := by scalar_tac
  step as ⟨u, eu⟩
  refine spec_bind (Pₘ := fun b => b = true ↔ u.val = p.val) (slice_vec_eq u p) fun b hb => ?_
  have eu : (bytes s.val).take n.val = bytes u.val := by simp [bytes, eu, List.slice, List.map_take]
  split
  swap; · next k => exact (spec_ok _).2 ⟨rfl, rfl, by simp, nofun, by simp only [Bool.false_eq_true, false_iff, eu]; exact fun h => k (hb.2 (bytes_injective h.2.1))⟩
  next k =>
  step as ⟨w, ew⟩
  step as ⟨z, ez⟩
  have ez : bytes z.val = (bytes s.val).drop n.val := by simp [bytes, ez, ew, List.map_drop]
  refine spec_bind (h2 roster board _ hr) fun g hg => (spec_ok _).2 ⟨rfl, rfl, by simpa [bytes] using (congrArg List.length ez).le.trans (by simp), fun _ => ez, ?_⟩
  rw [hg, eu, hb.1 k, ← ez]
  exact ⟨fun h => ⟨by omega, rfl, h⟩, fun h => h.2.2⟩

theorem signed_step (h : Turn C I d v a W cache x y) {roster board} (hr : IsRoster roster board) {q} {p p' : alloc.vec.Vec U8}
    (hw : W.wait = .claim (siteIn q) (bytes p.val) (bytes p'.val)) : walk.take.Walk.signed I a (roster, d.setup) (q, p, p') x ⦃ r a' =>
      Moves C v (onSworn W board (bytes d.setup.val) (siteIn q) (bytes p.val) (bytes p'.val) y) (either r) a' cache ⦄ := by
  have ok := h.ok.wait
  simp only [hw] at ok
  obtain ⟨two, bd, l1, l2⟩ := ok
  have ea : a.asked.val = W.asked := h.idle.1.2.2.2.2.2.1
  have ll := (listed_length W.asked).trans two
  have ly := h.answers.2.trans two
  have within : ∀ k (hk : k < (listed W.asked).length), (listed W.asked)[k] < v.P.terms.n.val := fun k hk => h.member (mem_listed.2
    ⟨(mem_listed.1 (List.getElem_mem hk)).1, by
      have := (mem_listed.1 (List.getElem_mem hk)).2
      have e := congrArg (·.testBit (listed W.asked)[k]) h.ok.ask.2.2
      simpa [Nat.testBit_and, this] using e⟩)
  unfold walk.take.Walk.signed
  simp only [uncurry_apply_pair, lift, bind_tc_ok]
  refine spec_bind (members_spec _) fun l el => ?_
  rw [ea] at el
  refine spec_bind (listed_at el 0#usize (by simp [ll])) fun i ei => spec_bind (h.answers.1.at 0#usize (by simp [ly])) fun z hz => spec_bind hz fun s ⟨es, ls⟩ => ?_
  refine spec_bind (sworn_spec h.words hr d.setup q bd i p s) ?_
  rintro ⟨e1, g1⟩ ⟨b1, v1, k1, s1, t1⟩
  refine spec_bind (listed_at el 1#usize (by simp [ll])) fun i' ei' => spec_bind (h.answers.1.at 1#usize (by simp [ly])) fun z' hz' =>
    spec_bind hz' fun s' ⟨es', ls'⟩ => spec_bind (sworn_spec h.words hr d.setup q bd i' p' s') ?_
  rintro ⟨e2, g2⟩ ⟨b2, v2, k2, s2, t2⟩
  simp only [uncurry_apply_pair]
  rw [es] at s1 t1
  rw [es'] at s2 t2
  have i0 : (listed W.asked)[0]! = i.val := by rw [ei, getElem!_pos (listed W.asked) _ (by omega)]; rfl
  have i1 : (listed W.asked)[1]! = i'.val := by rw [ei', getElem!_pos (listed W.asked) _ (by omega)]; rfl
  let bad (j : ℕ) : Prop := ¬ (valueBytes (siteIn q) < y[j]!.length ∧ y[j]!.take (valueBytes (siteIn q)) = (if j = 0 then bytes p.val else bytes p'.val) ∧
    Claimed board (bytes d.setup.val) (siteIn q) ⟨(listed W.asked)[j]!, if j = 0 then bytes p.val else bytes p'.val, y[j]!.drop (valueBytes (siteIn q))⟩)
  refine spec_bind (listed_at el 0#usize (by simp [ll])) fun j ej => spec_bind (mark (bad := bad) (k := 0) (by omega) _ (by
    simp only [bad, i0, if_true, decide_eq_true_eq]; exact not_congr t1) j ej 0#u32 rfl) fun m1 hm1 => ?_
  refine spec_bind (listed_at el 1#usize (by simp [ll])) fun j' ej' => spec_bind (mark (bad := bad) (k := 1) (by omega) _ (by
    simp only [bad, i1, one_ne_zero, if_false, decide_eq_true_eq]; exact not_congr t2) j' ej' m1 (by simpa using hm1)) fun m2 hm2 => ?_
  rw [namesTo_all _ (by omega)] at hm2
  refine spec_bind (named_spec _) ?_
  rintro _ rfl
  unfold onSworn naming
  simp only [hm2]
  by_cases z : names W.asked bad = 0
  · have c1 : g1 = true := t1.2 (by_contra fun c => names_pos (bad := bad) (j := 0) (by omega) (by simp only [bad, i0, if_true]; exact c) z)
    have c2 : g2 = true := t2.2 (by_contra fun c => names_pos (bad := bad) (j := 1) (by omega) (by simp only [bad, i1, one_ne_zero, if_false]; exact c) z)
    have f1 : entryIn e1 = ⟨(listed W.asked)[0]!, bytes p.val, y[0]!.drop (valueBytes (siteIn q))⟩ := by simp only [entryIn, b1, v1, s1 c1, i0]; rfl
    have f2 : entryIn e2 = ⟨(listed W.asked)[1]!, bytes p'.val, y[1]!.drop (valueBytes (siteIn q))⟩ := by simp only [entryIn, b2, v2, s2 c2, i1]; rfl
    rw [if_pos z, if_pos z]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind (((Proof.spots_holds h.words).2.2.2 q d.setup).2.2.1 _ ?_) fun out ho => (spec_ok _).2 ⟨?_, ?_, ⟨h.ok.factors, h.ok.ask, bd, ?_, ?_⟩, h.cache⟩
    · simp only [bytes, List.length_map] at l1 l2
      simp [Brief, Array.make, v1, v2]; omega
    · simpa [IsNext, either, Array.make, f1, f2] using ho
    · obtain ⟨⟨h1, h2, h3, h4, h5, h6, -⟩, -⟩ := h.idle
      exact ⟨h1, h2, h3, h4, h5, h6, rfl, by simp [Array.make, f1, f2]⟩
    · rw [getElem!_pos (listed W.asked) _ (by omega)]; exact within _ _
    · rw [getElem!_pos (listed W.asked) _ (by omega)]; exact within _ _
  · rw [if_neg z, if_neg z]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame]
    exact (spec_ok _).2 (h.idle.stop h.cache hm2)

/-- The step on all answers to the open question. -/
def onWait (C : Dead R T) (v : View R) (W : Walk R) (log : ℕ → ℕ → Bytes) (board : Board) (setup : Bytes) (y : List Bytes) : Wait R → Out R
  | .start => start C v W (revealed C v log) y
  | .levels left sums => onLevelsOf C v W left sums y
  | .sum before => onParts C v W before y
  | .term before => onRow C v W True before y
  | .part before => onRow C v W False before y
  | .pads terms => onPadsOf C v W log terms y
  | .ties gap => onTiesOf C v W log gap y
  | .claim s a b => onSworn W board setup s a b y
  | _ => stop W .order
theorem step_spec [X : Ext] {aes} (A : Aes X aes) (h : Turn C I d v a W cache x y) (ho : IsOuter J o v.toSeen) {roster board} (hr : IsRoster roster board)
    {w} (hw : IsWait C (IsWhole (step v.P W.ask.n[0]!).ring) w W.wait) : walk.take.Walk.step I J a (d, roster) cache o w x ⦃ r a' c =>
      Moves C v (onWait C v W (logOf ⟨d.log⟩) board (bytes d.setup.val) y W.wait) (either r) a' c ⦄ := by
  have et : a.ask.test.val = v.test := (congrArg Ask.test h.idle.1.2.2.2.2.1).trans h.ok.ask.1
  unfold walk.take.Walk.step
  simp only [uncurry_apply_pair, h.plan]
  refine spec_bind (tests_spec h.facts) fun s es => spec_bind (Pₘ := (· = v.t)) ?_ ?_
  · refine spec_mono (Slice.index_usize_spec s _ (by simpa [es, et] using h.test.test.1)) fun r er => ?_
    rw [View.t, getElem!_pos (tallies v.P)[0]!.tests.val v.test h.test.test.1]; simp only [er, es, et]
  rintro _ rfl
  cases w <;> cases e : W.wait <;> simp only [e, IsWait, onWait] at hw ⊢
  · exact start_step A h ho e
  · exact levels_step A h ho e hw.1 hw.2
  · next l _ => exact parts_step A h ho e (l := l.deref) (by rw [deref_val]; exact hw)
  · next l _ => simp only [lift, bind_tc_ok]; simpa only using row_step A h ho true (l := l.deref) (by rw [if_pos rfl, deref_val]; exact ⟨e, hw⟩)
  · next l _ =>
    simp only [lift, bind_tc_ok]
    simpa only [Bool.false_eq_true] using row_step A h ho false (p := l.deref) (by rw [if_neg nofun, deref_val]; exact ⟨e, hw⟩)
  · next l _ => exact spec_bind (pads_step h e (l := l.deref) (by rw [deref_val]; exact hw)) fun ⟨_, _⟩ k => (spec_ok _).2 k
  · exact ties_step A h ho e hw
  · obtain ⟨rfl, rfl, rfl⟩ := hw
    exact spec_bind (signed_step h hr e) fun ⟨_, _⟩ k => (spec_ok _).2 k
  all_goals exact (spec_ok _).2 (h.idle.stuck h.cache)

theorem take_spec [X : Ext] {aes} (A : Aes X aes) (h : OnTest C I d.v v) (ha : IsWalk C a v W) (ok : Walk.Ok C v W) (hc : IsCache cache v.toSeen)
    (hl : Full v.P ⟨d.log⟩) (ho : IsOuter J o v.toSeen) {roster board} (hr : IsRoster roster board) (U : U32)
    (hx : ∀ z, some z ∈ x.val → z.val.length < 2 ^ 56) : walk.take.Walk.take I J a (d, roster) cache o U x
      ⦃ r a1 c1 => Moves C v (take C v W (logOf ⟨d.log⟩) board (bytes d.setup.val) U.val (x.val.map (·.map (bytes ·.val)))) r a1 c1 ⦄ := by
  have idle : Idle C { a with wait := .Over } v W := ⟨⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, trivial⟩, ok.factors, ok.ask, trivial⟩
  have n31 := h.valid.2.2.1
  unfold walk.take.Walk.take take
  simp only [uncurry_apply_pair, core.mem.replace, lift, bind_tc_ok, h.plan, List.length_map]
  step as ⟨n, en⟩
  have := members_le U.val
  have ec : (UScalar.cast .Usize n).val = (members U.val).card := by rw [UScalar.cast_val_eq, en]; exact Nat.mod_eq_of_lt (by scalar_tac)
  split
  · next c => rw [if_pos (.inl (by rw [← ec]; scalar_tac))]; exact (spec_ok _).2 (idle.stuck hc)
  next c =>
  have lx : x.val.length = (members U.val).card := by rw [← ec]; scalar_tac
  step as ⟨m, em⟩
  rw [Nat.shiftRight_eq_div_pow] at em
  split
  · next c => rw [if_pos (.inr ((Nat.div_pos_iff.1 (by scalar_tac)).2))]; exact (spec_ok _).2 (idle.stuck hc)
  next c =>
  have hU : U.val < 2 ^ v.P.terms.n.val := (Nat.div_eq_zero_iff.1 (show _ = 0 by scalar_tac)).resolve_left (by positivity)
  rw [if_neg (by omega)]
  have go : ∀ w, IsWait C (IsWhole (step v.P W.ask.n[0]!).ring) w W.wait → walk.take.Walk.answered I J { a with wait := .Over } (d, roster) cache o (w, U) x
      ⦃ r a1 c1 => Moves C v (let y := x.val.map (·.map (bytes ·.val))
        if U.val ≠ W.asked then stop W .order else if none ∈ y then stop W (.late (names U.val (y[·]! = none)))
        else onWait C v W (logOf ⟨d.log⟩) board (bytes d.setup.val) y.reduceOption W.wait) r a1 c1 ⦄ := fun w hw => by
    have ea : a.asked.val = W.asked := ha.2.2.2.2.2.1
    unfold walk.take.Walk.answered
    simp only [uncurry_apply_pair]
    refine spec_bind (missing_spec U x lx) fun late el => ?_
    generalize ey : x.val.map (·.map (bytes ·.val)) = y at *
    have ly : y.length = (listed U.val).length := by rw [← ey, List.length_map, lx, listed_length]
    by_cases eU : U.val ≠ W.asked
    · rw [if_pos eU, if_pos (by rw [← ea] at eU; scalar_tac)]; exact (spec_ok _).2 (idle.stuck hc)
    rw [if_neg eU, if_neg (by rw [← ea] at eU; scalar_tac)]
    replace eU := not_not.1 eU
    have late0 : late.val = 0 ↔ none ∉ y := by
      refine ⟨fun z m => ?_, fun k => ?_⟩
      · obtain ⟨j, hj, e⟩ := List.getElem_of_mem m
        exact names_pos (bad := (y[·]! = none)) (ly ▸ hj) (by rw [getElem!_pos y _ hj, e]) (el ▸ z)
      · rw [el, names_congr (q := fun _ => False) fun j hj => iff_false_intro fun e => k (by
          rw [getElem!_pos y _ (ly ▸ hj)] at e; exact e ▸ List.getElem_mem _)]
        simp [names]
    by_cases no : none ∈ y
    · rw [if_pos no, if_pos (by have := mt late0.1 (not_not.2 no); scalar_tac)]; exact (spec_ok _).2 (idle.stop hc el)
    rw [if_neg no, if_neg (by have := late0.2 no; scalar_tac)]
    have all : y = y.reduceOption.map some := by
      clear * - no
      induction y with
      | nil => rfl
      | cons z l ih =>
        cases z with
        | none => simp at no
        | some z => rw [List.reduceOption_cons_of_some, List.map_cons, ← ih fun m => no (List.mem_cons_of_mem _ m)]
    refine spec_bind (step_spec A (y := y.reduceOption) { h with
      idle := idle, ok := ok, cache := hc, log := hl, answers := ⟨⟨ey.trans all, fun z m => ?_⟩, ?_⟩ } ho hr hw) ?_
    · obtain ⟨z', m', e⟩ := List.mem_map.1 (ey ▸ List.reduceOption_mem_iff.1 m)
      obtain ⟨z'', rfl, rfl⟩ := Option.map_eq_some_iff.1 e
      simpa [bytes] using hx _ m'
    · rw [← eU, ← listed_length, ← ly]; simpa using (congrArg List.length all).symm
    rintro ⟨r, a', c'⟩ k
    cases r <;> exact (spec_ok _).2 k
  have hw := ha.2.2.2.2.2.2
  have wok := ok.wait
  cases e' : a.wait <;> cases e : W.wait <;> simp only [e, e', IsWait] at hw wok ⊢
  case Key.key =>
    obtain ⟨rfl, hc'⟩ := hw
    exact spec_bind (on_key_spec h.words h.valid h.staffed.2.1 d.setup _ wok.1 _ (by simpa using hc') ⟨by omega, by omega⟩ U hU x lx rfl)
      fun r k => (spec_ok _).2 (idle.stop hc k)
  all_goals simpa only [e, onWait] using go _ (by rw [e]; exact hw)

end Refine.SeedEngineFirm.Dispute
