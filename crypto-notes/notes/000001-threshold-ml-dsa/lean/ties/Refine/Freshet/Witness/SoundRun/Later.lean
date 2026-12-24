import Refine.Freshet.Witness.SoundRun.Take
import Refine.Freshet.Proof.Bridge.Records
import Refine.Freshet.Witness.Host.Bytes
/-! # The steps after Check in the specification -/
noncomputable section
namespace Refine.Freshet.Whole.Trio
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label first drawnVec used padBytes)
open Refine.Nilas.Code (value value_ok)
open Refine.RangeKeys (Wide)
open Refine.RangeKeys.Spec (Vals cut zeros pack packedLen numbers Expands)
open Refine.RangeKeys.Witness (zeros_len cut_zeros take_zeros drop_zeros zeros_add cut_past keyOfParty Nil nil_nil nil_zeros nil_ofFn nil_flatten
  Reach reach_pure reach_sample slice_of)
open Refine.Freshet.Prepare.Witness (one)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
open Refine.RangeKeys (cut_length)
open Refine.RangeKeys.Witness (fit_zeros)
open Refine.Freshet.Prepare.Witness (planBytes ok1 ol numberAt_zeros)
variable {me : ℕ} {h : Held}

theorem rising3 : g0.s.Rising [1, 2, 3] := ⟨by decide, by show ∀ p ∈ [1, 2, 3], 1 ≤ p ∧ p ≤ 4; decide⟩
theorem Kept.hold (k : Kept me h) (hm : Honest me) (d : Bytes) : h.links.hold loud g0 d (zeros 128) = .ok () := by
  rw [Links.hold, if_neg (by exact not_not.2 (zeros_len 128)), if_pos]
  have two : ((List.range 3).filter (· + 1 ≠ me)).length = 2 := by rcases hm with rfl | rfl | rfl <;> rfl
  rw [gt, gn, show 3 = 1 + 2 from rfl, Nat.add_le_add_iff_left, ← two]
  refine le_of_eq_of_le (congrArg List.length (List.filter_eq_self.2 fun j hj => ?_).symm)
    ((List.filter_sublist.trans (List.range_sublist.2 (by omega))).filter _).length_le
  obtain ⟨a, b⟩ := List.mem_filter.1 hj
  have a := List.mem_range.1 a
  have b := of_decide_eq_true b
  exact decide_eq_true ⟨k.me' ▸ b, k.heard j a b, by rw [echoTag, bytes_mute "freshet/echo"]; exact cut_zeros (by omega)⟩
def echoed0 (me : ℕ) (h : Held) : DealEchoed := ⟨sess me, h, [1, 2, 3], d0⟩
theorem echo0 (k : Kept me h) : ∃ r, Checked.echo loud g0 ⟨sess me, h⟩ countReq = .ok (echoed0 me h, r) := by
  have S : numbers (countReq.drop 32) = [1, 2, 3] := by rw [countReq, List.drop_left' (zeros_len _)]; rfl
  rw [Checked.echo]
  simp only [on0, Bind.bind, Except.bind, S, dealDig, deal_loud]
  rw [if_neg (by simp [countReq]), if_neg (by
    rintro (c | c | ⟨i, hi, c⟩)
    · rw [gt] at c; simp at c
    · exact c rising3
    · have := (k.held (i - 1) (by simp at hi; omega)).1
      rw [c] at this; cases this)]
  exact ⟨_, rfl⟩
def sorted0 : List Sorted := sortAll loud g0 one d0 [1, 2, 3]
def spared0 (me : ℕ) (h : Held) : Spared := ⟨echoed0 me h, sorted0, [1, 2, 3]⟩
theorem spares0 (k : Kept me h) (hm : Honest me) : ∃ r, (echoed0 me h).spares loud g0 (zeros 128) = .ok (spared0 me h, r) := by
  rw [DealEchoed.spares, echoed0]
  simp only [on0, k.hold hm, Bind.bind, Except.bind, gt]
  exact ⟨_, rfl⟩
def π0 : Plan := ⟨[1, 2, 3], [1, 2], [0]⟩
def planned0 (me : ℕ) (h : Held) : PlanEchoed := ⟨spared0 me h, π0, p0⟩
theorem plan0 : ∃ r, (spared0 me h).echo loud g0 planBytes = .ok (planned0 me h, r) := by
  have e : readPlan g0 one [1, 2, 3] planBytes = .ok π0 := by
    have := Prepare.Witness.plan_ok (ρ := 0)
    simp only [readPlan, show (Prepare.Witness.grp 0).s = ⟨4⟩ from rfl, show g0.s = ⟨4⟩ from rfl] at this ⊢
    exact this
  rw [Spared.echo, spared0, echoed0]
  simp only [on0, Bind.bind, Except.bind, show (sess me).shape = one from rfl, e, planDig, plan_loud]
  exact ⟨_, rfl⟩
/-- What the vouch needs. -/
structure Ready (me : ℕ) (y : Prepare.Opened) : Prop where
  (session : y.session = sess me) (digests : ∀ i < 3, y.digests[i]! = zeros 64) (sorted : y.sorted = sorted0) (base : y.base = [1, 2, 3])
  (plan : y.plan = π0) (digest : y.digest = p0) (keys : y.keys.length = g0.s.width * one.keys) (nonces : y.nonces.length = 1)
  (wide : ∀ v ∈ y.nonces, v.length = g0.s.width) (columns : y.columns[me - 1]! ≠ []) (rows : y.rows.length = 2)
theorem open0 (k : Kept me h) (hm : Honest me) : ∃ y r, (planned0 me h).open loud g0 (zeros 128) = .ok (y, r) ∧ Ready me y := by
  have mem : me ∈ [1, 2, 3] := by simpa using hm
  rw [PlanEchoed.open, planned0, spared0, echoed0]
  simp only [on0, k.hold hm, Bind.bind, Except.bind]
  refine ⟨_, _, rfl, rfl, fun i hi => (k.held i hi).2.1, rfl, rfl, rfl, rfl, ?_, ?_, fun v hv => ?_, fun c => ?_, ?_⟩
  · simp only [sess, ok1, List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_ofFn, Spec.Setting.width]; omega
  · simp only [List.length_map, List.length_range, sess, Shape.nonces, okept, gf]; decide
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv
    rw [PlanEchoed.nonce, List.length_ofFn, Spec.Setting.width, Nat.mul_comm]
  · dsimp only at c
    rw [Spec.Setting.parties, Refine.RangeKeys.upto_get _ (by omega) (by rw [gn]; omega), if_pos mem] at c
    have := congrArg List.length c
    rw [cut_length, (k.held _ (by omega)).1, show (sess me).shape = one from rfl, olocks] at this
    cases this
  · exact (congrArg List.length (if_pos mem)).trans k.rows

def key0 : Bytes := .ofFn ρ0 ++ zeros 1920
theorem keys_ok (sid : Bytes) {ds : List Bytes} (hd : ∀ i < 3, ds[i]! = zeros 64) :
    π0.keys loud g0 sid sorted0 ds (zeros 876) = .ok key0 := by
  have cm : ∀ i a op, commit loud sid i a op = (zeros 64, 0) := fun _ _ _ => by
    simp only [commit, show ∀ l x, loud.gq l x = (fix 64 (said l x), 0) from fun _ _ => rfl, said_mute (s := "freshet/commit") (by decide)]
    rfl
  have so : ∀ i ∈ [1, 2], sorted0[i - 1]!.keys[0]! = 0 := fun i hi => by
    have : ∀ j, (sort loud g0 one d0 j).keys = [0] := fun j => by simp [sort, ol, show one.spareKeys = 0 from rfl, Nat.mod_one]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> simp [sorted0, sortAll, parties0, this]
  rw [Plan.keys, π0]
  simp only [cm]
  rw [List.filter_eq_nil_iff.2 fun x hx => by
    have hx : x < 2 := List.mem_range.1 hx
    have m : ([1, 2] : List ℕ)[x % 2]! ∈ [1, 2] := by interval_cases x <;> decide
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, decide_eq_true_eq, not_not, Nat.div_eq_of_lt hx, so _ m]
    rw [cut_zeros (by omega), hd _ (by interval_cases x <;> decide)]
    exact ⟨fit_zeros _, cut_zeros (by norm_num)⟩]
  have : (PK.of g0.a 0).encode = key0 := show (PK.of (ρ0, 0) 0).encode = _ from Prepare.Witness.key_zero
  simp [this]
def M0 : Bytes := zeros 8 ++ [1, 1]
theorem table0 : ∃ T, tableFrom loud g0 one p0 key0 [1, 2, 3] (zeros 774) = .ok T ∧ (T.entry 0).nonce = 0 ∧ T.tab = zeros 64 ∧
    T.terms = one.terms key0 := by
  have h : Expands key0 := seed_exists.choose_spec
  have kl : key0.length = 1952 := by simp [key0]
  generalize key0 = key at h kl
  have cnt : (one.terms key).count = 1 := by rw [Terms.count, Shape.terms, kl]
  have kc : keyCount ⟨4⟩ 0 1 1 = .ok 1 := by rw [keyCount, if_neg (by decide)]
  have ok : (one.terms key).Ok g0.s := ⟨le_rfl, show 1 ≤ 255 by norm_num, cnt ▸ kc, cnt ▸ kl⟩
  have tl : (one.terms key).bytes.length = 1968 := by rw [terms_length]; exact congrArg (16 + ·) kl
  have rd := readTerms_bytes ok gok p0 (Refine.Nilas.byteList [1, 2, 3] ++ zeros 774)
  rw [show p0.length = 64 from rfl, tl, ← List.append_assoc] at rd
  generalize hp : p0 ++ (one.terms key).bytes = p at rd
  have pl : p.length = 2032 := by rw [← hp, List.length_append, tl]; rfl
  have b : numbers (cut (p ++ Refine.Nilas.byteList [1, 2, 3] ++ zeros 774) (64 + 1968) 3) = [1, 2, 3] := by
    rw [List.append_assoc, cut_at (a := 64 + 1968) (n := 3) p _ _ pl rfl]; rfl
  have n : ∀ a m, a + m ≤ 774 → numberAt (p ++ Refine.Nilas.byteList [1, 2, 3] ++ zeros 774) (64 + 1968 + 3 + a) m = 0 := fun a m c => by
    rw [numberAt, cut_past (by simp [pl, Refine.Nilas.byteList]), ← numberAt, numberAt_zeros c]
  rw [tableFrom, hp, readTable, rd]
  simp only [Bind.bind, Except.bind, gt, b, bytes_mute "freshet/table"]
  rw [if_neg (by exact not_or.2 ⟨not_not.2 (by simp [pl, Refine.Nilas.byteList, Shape.terms, one]), not_not.2 rising3⟩), if_neg, if_neg]
  · exact ⟨_, rfl, n 0 4 (by norm_num), rfl, rfl⟩
  · refine not_not.2 fun k hk => ?_
    obtain rfl : k = 0 := by omega
    rwa [keyAt, Shape.terms, cut, mul_zero, List.drop_zero, List.take_of_length_le kl.le]
  · refine not_not.2 fun v hv _ => ?_
    obtain rfl : v = 0 := by have : v < 1 := hv; omega
    refine ⟨?_, ?_, fun u hu => absurd hu (by omega)⟩
    · rw [entryAt]; dsimp only; rw [n _ 4 (by norm_num)]
    · rw [entryAt]; dsimp only; rw [add_assoc _ _ 4, n _ 2 (by norm_num)]; norm_num

variable [Lock]
/-- What both votes need. -/
structure Voter (τ : Table) (h : Holding) : Prop where
  (tab : τ.tab = zeros 64) (terms : τ.terms = one.terms key0) (place : τ.placeOf M0 = .ok 0) (own : h.tab = τ.tab)
  (second : h.second[0]! = zeros 64) (parts : ∀ k n, k + n ≤ 4 → ∃ y, h.parts τ 0 k n = .ok y)
theorem vouch0 {x : Prepare.Opened} (k : Ready me x) (hm : Honest me) : ∃ y h, x.vouch loud g0 (zeros 876) [] (zeros 64) (zeros 32) = .ok y ∧
    load y.table y.holding = .ok h ∧ Voter y.table h ∧ h.first[0]! = zeros 64 := by
  obtain ⟨T, eT, nT, tT, mT⟩ := table0
  obtain ⟨y, e, yT⟩ : ∃ y, x.vouch loud g0 (zeros 876) [] (zeros 64) (zeros 32) = .ok y ∧ y.table = T := by
    rw [Opened.vouch]
    simp only [k.session, on0, Bind.bind, Except.bind, show (sess me).shape = one from rfl, show (sess me).me = me from rfl, k.plan, k.sorted,
      keys_ok _ k.digests, Except.mapError, k.digest, k.base, ok1, show π0.makers.length = 2 from rfl, drop_zeros, show one.views = 1 from rfl,
      Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, eT, if_neg k.columns, zeros_len, ne_eq, not_true_eq_false, if_false, Pure.pure, Except.pure]
    rw [if_neg (by
      rintro ⟨v, hv, -, c⟩
      obtain rfl : v = 0 := by omega
      have := k.nonces
      omega)]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨-, -, h, a, -, b⟩ := Laying.records loud g0 x _ _ _ _ y x.rows gok (k.session ▸ mem_parties.2 ⟨show 1 ≤ me by omega, show me ≤ 4 by omega⟩)
    (k.session ▸ fits0) e (if_neg (k.session ▸ k.columns)) (by rw [gf]; exact k.rows) (k.digest ▸ rfl) (by rw [k.plan, k.session]; exact ok1.symm)
    (by rw [k.base, gt]; rfl) (by rw [k.base]; decide) (k.session ▸ k.keys) k.wide
  have hv : h = ⟨y.holding[0]!.val, T.tab, y.holding, [zeros 64], [zeros 64]⟩ := by
    rw [load, yT, mT] at a
    split_ifs at a
    exact (Except.ok.inj a).symm
  refine ⟨y, h, e, a, ⟨yT ▸ tT, yT ▸ mT, ?_, by rw [hv, yT], by rw [hv]; rfl, fun i n c => ⟨_, (b 0 (k.session ▸ Nat.one_pos)).1 i n c⟩⟩,
    by rw [hv]; rfl⟩
  have v : (one.terms key0).viewOf M0 = .ok 0 := rfl
  have pl : (one.terms key0).place 0 = .ok 0 := rfl
  simp only [yT, Table.placeOf, Table.place, mT, v, pl, Bind.bind, Except.bind, nT]
  rfl
theorem notarize0 {τ : Table} {h : Holding} (k : Voter τ h) (f : h.first[0]! = zeros 64) :
    ∃ v h', h.notarize loud τ M0 = .ok (v, h') ∧ Voter τ h' := by
  obtain ⟨y, e⟩ := k.parts 0 3 (by omega)
  simp only [Holding.notarize, Holding.on, if_pos k.own, k.place, e, mark, f, ne_eq, not_true_eq_false, false_and, if_false, Bind.bind,
    Except.bind]
  exact ⟨_, _, rfl, k.tab, k.terms, k.place, k.own, k.second, k.parts⟩
/-- The notarization of the three honest parties. -/
def claim0 : Bytes := zeros 64 ++ encs [0, 0] ++ listHead ⟨4⟩ [1, 2, 3] ++ zeros (3309 * 3)
theorem finalize0 {τ : Table} {h : Holding} (k : Voter τ h) :
    ∃ y, checkClaim loud g0.s g0.m M0 claim0 >>= h.finalize loud τ M0 = .ok y := by
  obtain ⟨y, e⟩ := k.parts 3 1 (by omega)
  have c := Code.claim_passes loud (m := g0.m) keys0_length (fun _ _ _ _ c => verify_loud (by omega)) M0 (φ := [0, 0]) (zeros_len 64) rfl
    (zeros_len (3309 * 3))
  rw [claim0, show g0.s = ⟨4⟩ from rfl, c]
  simp only [Holding.finalize, Holding.on, k.own, if_true, Spec.Opened.challenge, k.tab, k.place, e, mark, k.second, ne_eq, not_true_eq_false,
    false_and, if_false, Bind.bind, Except.bind, Pure.pure, Except.pure]
  exact ⟨_, rfl⟩

end Refine.Freshet.Whole.Trio
