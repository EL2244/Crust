import Refine.Freshet.Witness.SoundRun.Duo.Join
import Refine.Freshet.Witness.SoundRun.Later
/-! # The steps after Deal in the specification -/
noncomputable section
namespace Refine.Freshet.Whole.Duo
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
open Refine.RangeKeys (get_set! cut_length)
open Refine.RangeKeys.Witness (fit_zeros)
open Refine.Freshet.Prepare.Witness (planBytes ok1 ol numberAt_zeros)
open Trio (ρ0 seed_exists keys0_length g0 gn gf gt gok okept olocks fits0 parties0 Honest rest mem_rest hd countReq rising3 π0 key0 M0 Voter claim0)
variable {κ : Fin 2} {me : ℕ} {z : ℕ → Dealt} {out : ℕ → Deal} {h : Held}

def head (κ : Fin 2) (out : ℕ → Deal) (i : ℕ) : String × Bytes := ("freshet/header", sid κ ++ le 1 i ++ (out i).front.take g0.headerLen)
/-- All strings that the parties hash for their decisions. -/
def strings (κ : Fin 2) (out : ℕ → Deal) : List (String × Bytes) := [head κ out 1, head κ out 2, head κ out 3, ("freshet/digests", zeros 64),
  ("freshet/deal", sid κ ++ countReq ++ (hd 1 ++ (hd 2 ++ hd 3))), ("freshet/plan", d0 κ ++ planBytes)]
/-- Strings of L with one digest are equal. -/
def Spread (L : List (String × Bytes)) : Prop := ∀ e ∈ L, ∀ e' ∈ L, bytesG loud e.1 e.2 64 = bytesG loud e'.1 e'.2 64 → e = e'
theorem spread (κ : Fin 2) (out : ℕ → Deal) : Spread (strings κ out) := fun e he e' he' h => by
  refine List.inj_on_of_nodup_map (f := fun e : String × Bytes => (bytesG loud e.1 e.2 64).take 2) ?_ he he' (congrArg (List.take 2) h)
  simp only [strings, head, List.map_cons, List.map_nil, header_loud, digests_loud, deal_loud, plan_loud, at64]
  clear he he'; revert κ; decide
/-- The dealings of the three honest parties. -/
def All (κ : Fin 2) (z : ℕ → Dealt) (out : ℕ → Deal) : Prop := ∀ i, Honest i → Made κ i (z i) (out i)
theorem front_fine (A : All κ z out) {i : ℕ} (h : Honest i) : frontStrings g0 (sid κ) i (out i).front ⊆ strings κ out := by
  rw [frontStrings, (A i h).digests]
  rcases h with rfl | rfl | rfl <;> simp [strings, head]
theorem take0 (A : All κ z out) {x : Dealt} {S : List ℕ} (hm : Honest me) (h : Took κ me x S) {i : ℕ} (hi : i ∈ rest me) (hn : i ∉ S) :
    ∃ y, x.take loud g0 i (out i).front (out i).parcels[me - 1]! = .ok (0, y) ∧ Took κ me y (i :: S) := by
  obtain ⟨h1, h2⟩ := mem_rest.1 hi
  have M := A i h1
  obtain ⟨a, b, r, c, d⟩ := M.parcel me (mem_rest.2 ⟨hm, h2.symm⟩) x.seeds[i - 1]!
  rw [Dealt.take, h.session, on0]
  simp only [Bind.bind, Except.bind]
  rw [if_neg (not_not.2 (mem_parties.2 ⟨by omega, by rw [gn]; omega⟩)), h.keys, cut_zeros (by omega), h.lives _ (by omega),
    if_neg (by exact not_not.2 ⟨h.fresh _ (by omega) (by omega) (by rwa [Nat.sub_add_cancel (by omega)]), M.size, a, b, M.sealed⟩)]
  simp only [sess, c]
  have l1 := h.low; have l2 := h.digests; have l3 := h.headers; have l4 := h.heard; have l5 := h.verdicts
  refine ⟨_, rfl, rfl, rfl, h.lives, h.me', by simp [l1], by simp [l2], by simp [l3], by simp [l4], by simp [l5], h.rows,
    fun j hj c1 c2 => ?_, fun j hj => ?_, fun j hj => ?_⟩ <;> dsimp only
  · rw [List.mem_cons, not_or] at c2
    rw [get_set! _ _ _ _ (by omega), if_neg (by omega)]
    exact h.fresh j hj c1 c2.2
  · rw [get_set! _ _ _ _ (by omega), get_set! _ _ _ _ (by omega), get_set! _ _ _ _ (by omega)]
    by_cases e : j = i - 1
    · rw [if_pos e, if_pos e, if_pos e, headerDig_loud, show j + 1 = i by omega]
      exact ⟨d, M.digests, rfl⟩
    · rw [if_neg e, if_neg e, if_neg e]
      exact h.held j (hj.imp_right fun c => (List.mem_cons.1 c).resolve_left (by omega))
  · rw [get_set! _ _ _ _ (by omega)]
    split
    · rfl
    · exact h.heard' j ((List.mem_cons.1 hj).resolve_left (by omega))
theorem hold0 (k : Trio.Kept me h) (hm : Honest me) (d : Bytes) : h.links.hold loud g0 d (zeros 128) = .ok () := by
  rw [Links.hold, if_neg (by exact not_not.2 (zeros_len 128)), if_pos]
  have two : ((List.range 3).filter (· + 1 ≠ me)).length = 2 := by rcases hm with rfl | rfl | rfl <;> rfl
  rw [gt, gn, show 3 = 1 + 2 from rfl, Nat.add_le_add_iff_left, ← two]
  refine le_of_eq_of_le (congrArg List.length (List.filter_eq_self.2 fun j hj => ?_).symm)
    ((List.filter_sublist.trans (List.range_sublist.2 (by omega))).filter _).length_le
  obtain ⟨a, b⟩ := List.mem_filter.1 hj
  have a := List.mem_range.1 a
  have b := of_decide_eq_true b
  exact decide_eq_true ⟨k.me' ▸ b, k.heard j a b, by rw [echoTag, bytes_mute "freshet/echo"]; exact cut_zeros (by omega)⟩
def echoed0 (κ : Fin 2) (me : ℕ) (h : Held) : DealEchoed := ⟨sess κ me, h, [1, 2, 3], d0 κ⟩
theorem echo0 (k : Trio.Kept me h) : ∃ r, Checked.echo loud g0 ⟨sess κ me, h⟩ countReq = .ok (echoed0 κ me h, r) := by
  have S : numbers (countReq.drop 32) = [1, 2, 3] := by rw [countReq, List.drop_left' (zeros_len _)]; rfl
  rw [Checked.echo]
  simp only [on0, Bind.bind, Except.bind, S, dealDig, show (sess κ me).sid = sid κ from rfl, deal_loud]
  rw [if_neg (by simp [countReq]), if_neg (by
    rintro (c | c | ⟨i, hi, c⟩)
    · rw [gt] at c; simp at c
    · exact c rising3
    · have := (k.held (i - 1) (by simp at hi; omega)).1
      rw [c] at this; cases this)]
  exact ⟨_, rfl⟩
def sorted0 (κ : Fin 2) : List Sorted := sortAll loud g0 one (d0 κ) [1, 2, 3]
def spared0 (κ : Fin 2) (me : ℕ) (h : Held) : Spared := ⟨echoed0 κ me h, sorted0 κ, [1, 2, 3]⟩
theorem spares0 (k : Trio.Kept me h) (hm : Honest me) : ∃ r, (echoed0 κ me h).spares loud g0 (zeros 128) = .ok (spared0 κ me h, r) := by
  rw [DealEchoed.spares, echoed0]
  simp only [on0, hold0 k hm, Bind.bind, Except.bind, gt]
  exact ⟨_, rfl⟩
def planned0 (κ : Fin 2) (me : ℕ) (h : Held) : PlanEchoed := ⟨spared0 κ me h, π0, p0 κ⟩
theorem plan0 : ∃ r, (spared0 κ me h).echo loud g0 planBytes = .ok (planned0 κ me h, r) := by
  have e : readPlan g0 one [1, 2, 3] planBytes = .ok π0 := by
    have := Prepare.Witness.plan_ok (ρ := 0)
    simp only [readPlan, show (Prepare.Witness.grp 0).s = ⟨4⟩ from rfl, show g0.s = ⟨4⟩ from rfl] at this ⊢
    exact this
  rw [Spared.echo, spared0, echoed0]
  simp only [on0, Bind.bind, Except.bind, show (sess κ me).shape = one from rfl, e, planDig, plan_loud]
  exact ⟨_, rfl⟩
/-- What the vouch needs. -/
structure Ready (κ : Fin 2) (me : ℕ) (y : Prepare.Opened) : Prop where
  (session : y.session = sess κ me) (digests : ∀ i < 3, y.digests[i]! = zeros 64) (sorted : y.sorted = sorted0 κ) (base : y.base = [1, 2, 3])
  (plan : y.plan = π0) (digest : y.digest = p0 κ) (keys : y.keys.length = g0.s.width * one.keys) (nonces : y.nonces.length = 1)
  (wide : ∀ v ∈ y.nonces, v.length = g0.s.width) (columns : y.columns[me - 1]! ≠ []) (rows : y.rows.length = 2)
theorem open0 (k : Trio.Kept me h) (hm : Honest me) : ∃ y r, (planned0 κ me h).open loud g0 (zeros 128) = .ok (y, r) ∧ Ready κ me y := by
  have mem : me ∈ [1, 2, 3] := by simpa using hm
  rw [PlanEchoed.open, planned0, spared0, echoed0]
  simp only [on0, hold0 k hm, Bind.bind, Except.bind]
  refine ⟨_, _, rfl, rfl, fun i hi => (k.held i hi).2.1, rfl, rfl, rfl, rfl, ?_, ?_, fun v hv => ?_, fun c => ?_, ?_⟩
  · simp only [sess, ok1, List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_ofFn, Spec.Setting.width]; omega
  · simp only [List.length_map, List.length_range, sess, Shape.nonces, okept, gf]; decide
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv
    rw [PlanEchoed.nonce, List.length_ofFn, Spec.Setting.width, Nat.mul_comm]
  · dsimp only at c
    rw [Spec.Setting.parties, Refine.RangeKeys.upto_get _ (by omega) (by rw [gn]; omega), if_pos mem] at c
    have := congrArg List.length c
    rw [cut_length, (k.held _ (by omega)).1, show (sess κ me).shape = one from rfl, olocks] at this
    cases this
  · exact (congrArg List.length (if_pos mem)).trans k.rows

theorem keys_ok (w : Bytes) {ds : List Bytes} (hd : ∀ i < 3, ds[i]! = zeros 64) :
    π0.keys loud g0 w (sorted0 κ) ds (zeros 876) = .ok key0 := by
  have cm : ∀ i a op, commit loud w i a op = (zeros 64, 0) := fun _ _ _ => by
    simp only [commit, show ∀ l x, loud.gq l x = (fix 64 (said l x), 0) from fun _ _ => rfl, said_mute (s := "freshet/commit") (by decide)]
    rfl
  have so : ∀ i ∈ [1, 2], (sorted0 κ)[i - 1]!.keys[0]! = 0 := fun i hi => by
    have : ∀ j, (sort loud g0 one (d0 κ) j).keys = [0] := fun j => by simp [sort, ol, show one.spareKeys = 0 from rfl, Nat.mod_one]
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
theorem table0 (κ : Fin 2) : ∃ T, tableFrom loud g0 one (p0 κ) key0 [1, 2, 3] (zeros 774) = .ok T ∧ (T.entry 0).nonce = 0 ∧ T.tab = zeros 64 ∧
    T.terms = one.terms key0 ∧ T.bytes.take 64 = p0 κ := by
  have h : Expands key0 := seed_exists.choose_spec
  have kl : key0.length = 1952 := by simp [key0]
  generalize key0 = key at h kl
  have cnt : (one.terms key).count = 1 := by rw [Terms.count, Shape.terms, kl]
  have kc : keyCount ⟨4⟩ 0 1 1 = .ok 1 := by rw [keyCount, if_neg (by decide)]
  have ok : (one.terms key).Ok g0.s := ⟨le_rfl, show 1 ≤ 255 by norm_num, cnt ▸ kc, cnt ▸ kl⟩
  have tl : (one.terms key).bytes.length = 1968 := by rw [terms_length]; exact congrArg (16 + ·) kl
  have rd := readTerms_bytes ok gok (p0 κ) (Refine.Nilas.byteList [1, 2, 3] ++ zeros 774)
  rw [show (p0 κ).length = 64 from rfl, tl, ← List.append_assoc] at rd
  generalize hp : p0 κ ++ (one.terms key).bytes = p at rd
  have pl : p.length = 2032 := by rw [← hp, List.length_append, tl]; rfl
  have b : numbers (cut (p ++ Refine.Nilas.byteList [1, 2, 3] ++ zeros 774) (64 + 1968) 3) = [1, 2, 3] := by
    rw [List.append_assoc, cut_at (a := 64 + 1968) (n := 3) p _ _ pl rfl]; rfl
  have n : ∀ a m, a + m ≤ 774 → numberAt (p ++ Refine.Nilas.byteList [1, 2, 3] ++ zeros 774) (64 + 1968 + 3 + a) m = 0 := fun a m c => by
    rw [numberAt, cut_past (by simp [pl, Refine.Nilas.byteList]), ← numberAt, numberAt_zeros c]
  rw [tableFrom, hp, readTable, rd]
  simp only [Bind.bind, Except.bind, gt, b, bytes_mute "freshet/table"]
  rw [if_neg (by exact not_or.2 ⟨not_not.2 (by simp [pl, Refine.Nilas.byteList, Shape.terms, one]), not_not.2 rising3⟩), if_neg, if_neg]
  · exact ⟨_, rfl, n 0 4 (by norm_num), rfl, rfl, by rw [← hp, List.append_assoc, List.append_assoc]; exact List.take_left' rfl⟩
  · refine not_not.2 fun k hk => ?_
    obtain rfl : k = 0 := by omega
    rwa [keyAt, Shape.terms, cut, mul_zero, List.drop_zero, List.take_of_length_le kl.le]
  · refine not_not.2 fun v hv _ => ?_
    obtain rfl : v = 0 := by have : v < 1 := hv; omega
    refine ⟨?_, ?_, fun u hu => absurd hu (by omega)⟩
    · rw [entryAt]; dsimp only; rw [n _ 4 (by norm_num)]
    · rw [entryAt]; dsimp only; rw [add_assoc _ _ 4, n _ 2 (by norm_num)]; norm_num

variable [Lock]
theorem vouch0 {x : Prepare.Opened} (k : Ready κ me x) (hm : Honest me) : ∃ y h, x.vouch loud g0 (zeros 876) [] (zeros 64) (zeros 32) = .ok y ∧
    load y.table y.holding = .ok h ∧ Voter y.table h ∧ h.first[0]! = zeros 64 ∧ y.table.bytes.take 64 = p0 κ := by
  obtain ⟨T, eT, nT, tT, mT, bT⟩ := table0 κ
  obtain ⟨y, e, yT⟩ : ∃ y, x.vouch loud g0 (zeros 876) [] (zeros 64) (zeros 32) = .ok y ∧ y.table = T := by
    rw [Opened.vouch]
    simp only [k.session, on0, Bind.bind, Except.bind, show (sess κ me).shape = one from rfl, show (sess κ me).me = me from rfl, k.plan, k.sorted,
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
    by rw [hv]; rfl, yT ▸ bT⟩
  have v : (one.terms key0).viewOf M0 = .ok 0 := rfl
  have pl : (one.terms key0).place 0 = .ok 0 := rfl
  simp only [yT, Table.placeOf, Table.place, mT, v, pl, Bind.bind, Except.bind, nT]
  rfl
omit [Lock] in
theorem view_more (K x : Bytes) : (one.terms K).viewOf (M0 ++ x) = .ok 0 := by
  rw [Terms.viewOf, if_neg (by
    rintro (c | c | c)
    · simp [M0, one, Shape.terms] at c; omega
    · exact c rfl
    · exact c rfl)]; rfl
theorem place_more {τ : Table} {h : Holding} (k : Voter τ h) (x : Bytes) : τ.placeOf (M0 ++ x) = .ok 0 := by
  have := k.place
  rw [Table.placeOf, k.terms] at this ⊢
  rw [view_more]; exact this
theorem notarize0 {τ : Table} {h : Holding} (k : Voter τ h) (f : h.first[0]! = zeros 64) (x : Bytes) :
    ∃ v h', h.notarize loud τ (M0 ++ x) = .ok (v, h') ∧ Voter τ h' := by
  obtain ⟨y, e⟩ := k.parts 0 3 (by omega)
  simp only [Holding.notarize, Holding.on, if_pos k.own, place_more k, e, mark, f, ne_eq, not_true_eq_false, false_and, if_false, Bind.bind,
    Except.bind]
  exact ⟨_, _, rfl, k.tab, k.terms, k.place, k.own, k.second, k.parts⟩
theorem claim_ok (M : Bytes) : ∃ a b, checkClaim loud g0.s g0.m M claim0 = .ok ⟨zeros 64, a, b, M⟩ :=
  ⟨_, _, Code.claim_passes loud (m := g0.m) keys0_length (fun _ _ _ _ c => verify_loud (by omega)) M (φ := [0, 0]) (zeros_len 64) rfl (zeros_len (3309 * 3))⟩
theorem finalize0 {τ : Table} {h : Holding} (k : Voter τ h) (x : Bytes) :
    ∃ y, checkClaim loud g0.s g0.m (M0 ++ x) claim0 >>= h.finalize loud τ (M0 ++ x) = .ok y := by
  obtain ⟨y, e⟩ := k.parts 3 1 (by omega)
  obtain ⟨_, _, c⟩ := claim_ok (M0 ++ x)
  rw [c]
  simp only [Holding.finalize, Holding.on, k.own, if_true, Spec.Opened.challenge, k.tab, place_more k, e, mark, k.second, ne_eq, not_true_eq_false,
    false_and, if_false, Bind.bind, Except.bind, Pure.pure, Except.pure]
  exact ⟨_, rfl⟩

end Refine.Freshet.Whole.Duo
