import Refine.FrazilRobust.Proof.Case.Plain
/-! # The values that the rows of a dispute draw -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof Refine.SeedEngineFirm.Proof Finset
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.mirror (Mirror)
open seed_engine.program (Wire Plan)
open seed_engine.store (Data)
open frazil_robust.story (Story Bunch)
open frazil.sources (Want)
variable {g : Group} {h : ℕ}

/-- What holds of a view that a holder reads. -/
structure Read (g : Group) (y : Tale) (h : ℕ) : Prop extends y.Told g h where
  firm : Robust g.profile
  exact : y.seats.length = y.masked ∧ y.steps.length < 256
theorem read_of (hp : Robust g.profile) {b y x} (e : taleIn g b = .ok (y, x)) : Read g y x.height := by
  refine ⟨(told_of_read e).1, hp, ?_⟩
  unfold taleIn at e
  iterate 3 obtain ⟨_, -, e⟩ := except_bind e
  iterate 4 obtain ⟨_, -, e⟩ := except_bind e
  cases e
  exact ⟨by simp [Tale.masked, Tale.maskedIn], by simp⟩
theorem Read.released {y} (R : Read g y h) : y.released ≤ y.seats.length ∧ y.seats.length ≤ 16 :=
  ⟨R.exact.1 ▸ released_le R.counts.2.1 _ le_rfl, R.exact.1 ▸ R.counts.2.2.1⟩
theorem Read.item {y} (R : Read g y h) {kind x} (e : y.Has kind x) (hk : kind < 3) : ∃ s, y.sources[x.1]? = some s ∧ IsSource g s ∧ x.2 < 512 ∧
    (kind = 1 → x.2 < s.order.kits.val) := by
  have := (has_lt R.toSized e hk).2
  obtain ⟨s, e1, e2⟩ := e
  exact ⟨s, e1, (R.signers.2.2 s (List.mem_of_getElem? e1)).1, by split at this <;> omega, fun c => by simpa [c] using e2⟩
theorem Read.kit {y} (R : Read g y h) {i} (hi : i < y.seats.length) : ∃ s, y.sources[y.seats[i]!.kit.1]? = some s ∧ IsSource g s ∧ y.seats[i]!.kit.2 < 512 ∧
    y.seats[i]!.kit.2 < s.order.kits.val ∧ y.slot i = slotOf s y.seats[i]!.kit.2 ∧ y.slot i < g.profile.slots.val := by
  obtain ⟨s, e1, e2, e3, e4⟩ := R.item (R.seats.2 _ (getElem!_pos y.seats i hi ▸ List.getElem_mem hi)).2 (by omega)
  have z := source_sizes R.firm e2
  have e : y.slot i = slotOf s y.seats[i]!.kit.2 := by rw [Tale.slot, e1]; rfl
  exact ⟨s, e1, e2, e3, e4 rfl, e, e ▸ (Nat.mod_lt _ z.1).trans_le z.2.1⟩
theorem Read.signed {y} (R : Read g y h) : y.signers < 2 ^ g.profile.n.val := by
  obtain ⟨s, e, -⟩ := R.counts.2.2.2.2
  obtain ⟨a, b⟩ := R.signers.2.2 s (List.mem_of_getElem? e)
  exact b ▸ Nat.and_le_right.trans_lt a.crew.1
/-- The kinds of groups, with their places and counts. -/
def Fine (y : Tale) (h : ℕ) (b : Sheaf) : Prop := b.count ≤ (rising y.signers).length ∧ (b.kind = 0 ∧ b.count = 2 ∨ b.kind = 1 ∨
  b.kind = 2 ∧ b.position < b.stop ∧ b.stop ≤ y.released ∨ b.kind = 3 ∧ b.position < h ∨ b.kind = 4 ∧ b.position < y.seats.length ∧ b.count = 1)
theorem Read.fine {y} (R : Read g y h) : (y.sheaves g.profile h).length ≤ 2 ^ 14 ∧ (rising y.signers).length ≤ 17 ∧ ∀ b ∈ y.sheaves g.profile h, Fine y h b := by
  have t := R.firm.numbers
  have c : (rising y.signers).length = g.profile.t.val := R.signers.1
  have z := R.released
  have each (s) (hs : s ∈ y.steps.zipIdx) : y.releasedIn s.2 + s.1.released ≤ y.released ∧ y.maskedIn s.2 + s.1.masked ≤ y.masked := by
    obtain ⟨-, lt, e⟩ := List.mem_zipIdx hs
    simp only [zero_add, Nat.sub_zero] at lt e
    rw [e, ← Proof.Tale.releasedIn_succ y lt, ← Proof.Tale.maskedIn_succ y lt]
    exact ⟨Proof.Tale.releasedIn_le .., Proof.Tale.maskedIn_le ..⟩
  refine ⟨?_, by omega, fun b hb => ?_⟩
  · have := length_flatMap_le y.steps.zipIdx (fun s => sheavesOf g.profile h (y.maskedIn s.2) (y.releasedIn s.2) s.1) 34 fun s hs => by
      have := sheavesOf_length g.profile h (y.maskedIn s.2) (y.releasedIn s.2) s.1
      have := each s hs
      have := R.exact.1
      omega
    have := R.exact.2
    rw [sheaves_eq, List.length_cons]
    simp only [List.length_zipIdx] at *; omega
  rcases List.mem_cons.1 hb with rfl | hb
  · exact ⟨by dsimp only; omega, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨s, hs, hb⟩ := List.mem_flatMap.1 hb
  have := each s hs
  have := R.exact.1
  simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton, List.mem_map, List.mem_range'_1] at hb
  obtain ((⟨-, rfl⟩ | ⟨_, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩ := hb <;> refine ⟨by dsimp only; omega, ?_⟩ <;> simp <;> omega
/-- The values that element l of a group draws, in K and modulo P. -/
def asksK (y : Tale) (b : Sheaf) (l : ℕ) : List (ℕ × Wish) := let j := (rising y.signers)[l]!; let kit := y.seats[b.position]!.kit
  if b.kind = 0 then [(y.coin.1, coinAt y.coin.2 + 2 * l, 0, 0)]
  else if b.kind = 1 then [(y.coin.1, coinKeyAt y.coin.2 j, 0, 2 ^ j), (y.coin.1, coinKeyAt y.coin.2 j + 2, 0, 0), (y.coin.1, coinKeyAt y.coin.2 j + 2 + 2, 0, 0)]
  else if b.kind = 3 then [(kit.1, seedAt kit.2 j, y.slot b.position, 2 ^ j), (kit.1, seedAt kit.2 j + 2, y.slot b.position, 2 ^ j)] else []
def asksP (y : Tale) (b : Sheaf) (l : ℕ) : List (ℕ × Wish) := let j := (rising y.signers)[l]!; let kit := y.seats[b.position]!.kit
  if b.kind = 2 then (kit.1, keeperKeyAt kit.2 j, 0, 2 ^ j) ::
    (List.range' b.position (b.stop - b.position)).map fun i => (y.seats[i]!.kit.1, keeperBlindAt y.seats[i]!.kit.2 j, 0, 0) else []
def asked (f : Sheaf → ℕ → List (ℕ × Wish)) (z : List Sheaf) : List (ℕ × Wish) := z.flatMap fun b => (List.range b.count).flatMap (f b)
theorem asks_le {y b} (R : Read g y h) (F : Fine y h b) (l) : (asksK y b l).length ≤ 3 ∧ (asksP y b l).length ≤ 17 := by
  have := R.released
  obtain ⟨-, F⟩ := F
  simp only [asksK, asksP]
  constructor <;> split_ifs <;> simp <;> omega
theorem asked_le {y z} (R : Read g y h) (F : ∀ b ∈ z, Fine y h b) : (asked (asksK y) z).length ≤ 17 * 17 * z.length ∧ (asked (asksP y) z).length ≤ 17 * 17 * z.length := by
  have one (f : Sheaf → ℕ → List (ℕ × Wish)) (hf : ∀ b ∈ z, ∀ l, (f b l).length ≤ 17) : (asked f z).length ≤ 17 * 17 * z.length :=
    length_flatMap_le _ _ _ fun b hb => (length_flatMap_le _ _ _ fun l _ => hf b hb l).trans (by have := (F b hb).1; have := R.fine.2.1; simp; omega)
  exact ⟨one _ fun b hb l => (asks_le R (F b hb) l).1.trans (by omega), one _ fun b hb l => (asks_le R (F b hb) l).2⟩
theorem asks_placed {y b} (R : Read g y h) (F : Fine y h b) {l} (hl : l < b.count) :
    ∀ x ∈ asksK y b l ++ asksP y b l, x.2.1 < 2 ^ 55 ∧ x.2.2.1 < g.profile.slots.val := by
  have z := R.released
  have := R.counts.2.2.2.1
  have t := R.firm.numbers
  have := R.fine.2.1
  have j : (rising y.signers)[l]! < 32 := by rw [getElem!_pos (rising y.signers) l (hl.trans_le F.1)]; exact (mem_rising.1 (List.getElem_mem _)).1
  obtain ⟨_, -, -, c, -⟩ := R.item R.counts.2.2.2.2 (by omega)
  obtain ⟨F1, F⟩ := F
  have kit (i) (hi : i < y.seats.length) : y.seats[i]!.kit.2 < 512 ∧ y.slot i < g.profile.slots.val := let ⟨_, _, _, a, _, _, b⟩ := R.kit hi; ⟨a, b⟩
  simp only [asksK, asksP]
  generalize (rising y.signers)[l]! = j' at j
  obtain ⟨e, _⟩ | e | ⟨e, _, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ := F <;>
    simp only [e, if_true, if_false, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, one_ne_zero, Nat.reduceEqDiff, List.append_nil,
      List.nil_append, List.forall_mem_cons, List.forall_mem_map, List.mem_range'_1, coinAt, coinKeyAt, seedAt, keeperKeyAt, keeperBlindAt, kitAt, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
  · omega
  · omega
  · exact ⟨by have := kit b.position (by omega); omega, fun i hi => by have := kit i (by omega); omega⟩
  · have := kit b.position (by omega); omega

theorem seat_at (s : Story) {i} (hi : i < s.positions.val.length) : (tale s).seats[i]! = seatOf s.positions.val[i] := by simp [tale_eq, hi]
theorem wishes_push {o o' : alloc.vec.Vec (Usize × Want)} {x} (e : o'.val = o.val ++ [x]) : wishes o'.val = wishes o.val ++ [(x.1.val, wish x.2)] := by simp [wishes, e]
theorem keeper_wants_spec (W : Words64) {s : Story} (R : Read g (tale s) h) (b : Bunch) (hb : b.position.val < b.end.val ∧ b.end.val ≤ (tale s).released) (j : Usize)
    (hj : j.val < 32) (o) (ho : o.val.length < 2 ^ 40) : let y := tale s; let kit := y.seats[b.position.val]!.kit
    case.keeper_wants s b j o ⦃ r => wishes r.val = wishes o.val ++ (kit.1, keeperKeyAt kit.2 j.val, 0, 2 ^ j.val) ::
      (List.range' b.position.val (b.end.val - b.position.val)).map fun i => (y.seats[i]!.kit.1, keeperBlindAt y.seats[i]!.kit.2 j.val, 0, 0) ⦄ := by
  intro y kit
  have := huge W
  have z := R.released
  have ls : (tale s).seats.length = s.positions.val.length := by simp [tale_eq]
  have lt (i) (hi : i < s.positions.val.length) : s.positions.val[i].kit.2.val < 2 ^ 32 := by
    obtain ⟨_, -, -, c, -⟩ := R.kit (ls ▸ hi)
    rw [seat_at s hi] at c
    exact c.trans (by norm_num)
  simp only [case.keeper_wants, vix, vat s.positions b.position (by omega), bind_tc_ok, case.keeper_wants_loop]
  refine spec_bind (Sources.keeper_key_spec W _ j (lt _ (by omega)) (by omega)) fun a ha => spec_bind (one_shift j hj) fun u hu => ?_
  step as ⟨o1, h1⟩
  refine index_loop _ (fun i (r : alloc.vec.Vec (Usize × Want)) => b.position.val ≤ i ∧ wishes r.val = wishes o1.val ++ (List.range' b.position.val (i - b.position.val)).map fun i =>
    (y.seats[i]!.kit.1, keeperBlindAt y.seats[i]!.kit.2 j.val, 0, 0)) _ _ _ _ hb.1.le (by simp) ?_ ?_
  · rintro i it it' r hi e ⟨h2, h3⟩
    have lr := congrArg List.length h3
    simp only [wishes, List.length_map, List.length_append, List.length_range', h1, List.length_singleton] at lr
    simp only [case.keeper_wants_loop.body, e, bind_tc_ok, uncurry_apply_pair, vix, vat s.positions i (by omega)]
    refine spec_bind (Sources.keeper_blind_spec W _ j (lt _ (by omega)) (by omega)) fun c hc => ?_
    step as ⟨r', hr⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [wishes_push hr, h3, show i.val + 1 - b.position.val = i.val - b.position.val + 1 by omega, List.range'_concat, List.map_append, List.append_assoc,
      List.map_singleton, show b.position.val + 1 * (i.val - b.position.val) = i.val by omega, seat_at s (by omega)]
    simp [wish, hc, seatOf, pairIn]
  · rintro it it' r e ⟨-, h3⟩
    simp only [case.keeper_wants_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [h3, wishes_push h1, List.append_assoc]
    simp [kit, y, seat_at s (show b.position.val < _ by omega), wish, ha, hu, seatOf, pairIn]
theorem want_spec (W : Words64) {s : Story} (R : Read g (tale s) h) (b : Bunch) (F : Fine (tale s) h (sheaf b)) (l j : Usize) (hl : l.val < b.count.val)
    (hj : j.val = (rising s.signers.val)[l.val]!) (o : rebuild.Wants) (ho : o.k.val.length + o.p.val.length < 2 ^ 40) : case.want s b (l, j) o ⦃ r =>
      wishes r.k.val = wishes o.k.val ++ asksK (tale s) (sheaf b) l.val ∧ wishes r.p.val = wishes o.p.val ++ asksP (tale s) (sheaf b) l.val ⦄ := by
  have := huge W
  have z := R.released
  have := R.counts.2.2.2.1
  have := R.fine.2.1
  have ls : (tale s).seats.length = s.positions.val.length := by simp [tale_eq]
  obtain ⟨F1, F⟩ := F
  have j32 : j.val < 32 := by rw [hj, getElem!_pos (rising s.signers.val) _ (hl.trans_le F1)]; exact (mem_rising.1 (List.getElem_mem _)).1
  obtain ⟨_, -, -, c, -⟩ := R.item R.counts.2.2.2.2 (by omega)
  replace c : s.coin.2.val < 512 := c
  simp only [sheaf] at F F1
  obtain ⟨c1, c2, ec⟩ : ∃ a b, s.coin = (a, b) := ⟨_, _, rfl⟩
  simp only [ec] at c
  simp only [case.want, asksK, asksP, sheaf, show (tale s).signers = s.signers.val from rfl, ← hj, show (tale s).coin = pairIn s.coin from rfl, pairIn, ec, uncurry_apply_pair,
    story.COIN, story.KEYS, story.BODY, story.KEEPERS, UScalar.eq_equiv]
  refine spec_bind (one_shift j j32) fun u hu => ?_
  obtain ⟨e, _⟩ | e | ⟨e, F⟩ | ⟨e, _⟩ | ⟨e, _⟩ := F <;> simp only [e, UScalar.ofNatCore_val_eq, if_true, if_false, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat,
    OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, one_ne_zero, Nat.reduceEqDiff, List.append_nil]
  · refine spec_bind (Sources.coin_spec W _ (by omega)) fun a ha => ?_
    have : a.val < 2 ^ 50 := by rw [ha, coinAt]; omega
    step as ⟨c1, e1⟩
    step as ⟨c2, e2⟩
    step as ⟨v, hv⟩
    simp [wishes_push hv, wish, e2, e1, ha]
  · refine spec_bind (Sources.coin_key_spec W _ j (by omega) (by omega)) fun a ha => ?_
    have : a.val < 2 ^ 50 := by rw [ha, coinKeyAt, coinAt]; omega
    step as ⟨v1, h1⟩
    step as ⟨c1, e1⟩
    refine spec_bind (alloc.vec.Vec.push_spec v1 _ (by simp [h1]; omega)) fun v2 h2 => ?_
    step as ⟨c2, e2⟩
    refine spec_bind (alloc.vec.Vec.push_spec v2 _ (by simp [h1, h2]; omega)) fun v3 h3 => ?_
    simp [wishes_push h3, wishes_push h2, wishes_push h1, wish, e2, e1, ha, hu]
  · exact spec_bind (keeper_wants_spec W R b F j j32 _ (by omega)) fun v hv => (spec_ok _).2 ⟨rfl, hv⟩
  · obtain ⟨src, e1, e2, e3, -, e4, -⟩ := R.kit (show b.position.val < _ by omega)
    rw [e4]
    simp only [seat_at s (show b.position.val < _ by omega), seatOf, pairIn] at e1 e3 ⊢
    obtain ⟨k1, k2, ek⟩ : ∃ u v, (s.positions.val[b.position.val]'(by omega)).kit = (u, v) := ⟨_, _, rfl⟩
    obtain ⟨lt, es⟩ := List.getElem?_eq_some_iff.1 (show s.sources.val[k1.val]? = some src by rwa [ek] at e1)
    simp only [vix, vat s.positions b.position (by omega), bind_tc_ok, ek, uncurry_apply_pair] at e3 ⊢
    refine spec_bind (Sources.seed_spec W _ j (by omega) (by omega)) fun a ha => ?_
    have : a.val < 2 ^ 50 := by rw [ha, seedAt, kitAt]; omega
    rw [vat s.sources _ lt, bind_tc_ok, es]
    refine spec_bind (slot_spec' _ _ (source_sizes R.firm e2).1) fun t ht => ?_
    step as ⟨v1, h1⟩
    step as ⟨c1, e1⟩
    refine spec_bind (alloc.vec.Vec.push_spec v1 _ (by simp [h1]; omega)) fun v2 h2 => ?_
    simp [wishes_push h2, wishes_push h1, wish, e1, ha, hu, ht, tale_eq]
  · simp
theorem wants_spec (W : Words64) {s : Story} (R : Read g (tale s) h) (z : Slice Bunch) (hz : z.val.map sheaf = (tale s).sheaves g.profile h) :
    case.wants s z ⦃ r => wishes r.k.val = asked (asksK (tale s)) (z.val.map sheaf) ∧ wishes r.p.val = asked (asksP (tale s)) (z.val.map sheaf) ⦄ := by
  obtain ⟨lz, l17, F⟩ := R.fine
  rw [← hz] at lz F
  unfold case.wants case.wants_loop
  refine spec_bind (rising_spec _) fun all ha => ?_
  simp only [rebuild.Wants.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  refine index_loop _ (fun i (r : rebuild.Wants) => wishes r.k.val = asked (asksK (tale s)) ((z.val.map sheaf).take i) ∧
    wishes r.p.val = asked (asksP (tale s)) ((z.val.map sheaf).take i)) _ _ _ _ (by simp) (by simp [wishes, asked]) ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < z.val.length := by simpa using hi
    have Fb := F _ (List.mem_map_of_mem (List.getElem_mem hi))
    obtain ⟨a1, a2⟩ := asked_le R fun b hb => F b (List.mem_of_mem_take (i := i.val) hb)
    rw [← h1] at a1
    rw [← h2] at a2
    simp only [wishes, List.length_map, List.length_take] at a1 a2 lz
    simp only [case.wants_loop.body, e, bind_tc_ok, uncurry_apply_pair, sat z i hi, case.want_all, case.want_all_loop]
    refine spec_bind (index_loop _ (fun l (r : rebuild.Wants) => wishes r.k.val = wishes o.k.val ++ (List.range l).flatMap (asksK (tale s) (sheaf z.val[i.val])) ∧
      wishes r.p.val = wishes o.p.val ++ (List.range l).flatMap (asksP (tale s) (sheaf z.val[i.val]))) (fun r => wishes r.k.val = wishes o.k.val ++
      (List.range z.val[i.val].count.val).flatMap (asksK (tale s) (sheaf z.val[i.val])) ∧ wishes r.p.val = wishes o.p.val ++
      (List.range z.val[i.val].count.val).flatMap (asksP (tale s) (sheaf z.val[i.val]))) _ _ _ (by simp) (by simp) ?_ ?_) fun r ⟨r1, r2⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · rintro l it it' r hl e ⟨r1, r2⟩
      have ll : l.val < all.deref.val.length := by rw [deref_val, ← nats_length, ha]; exact hl.trans_le Fb.1
      have b1 := length_flatMap_le (List.range l.val) _ _ fun u _ => (asks_le R Fb u).1
      have b2 := length_flatMap_le (List.range l.val) _ _ fun u _ => (asks_le R Fb u).2
      have c1 := congrArg List.length r1
      have c2 := congrArg List.length r2
      have := Fb.1
      simp only [wishes, List.length_map, List.length_append, List.length_range, sheaf] at b1 b2 c1 c2 this
      simp only [case.want_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, sat _ l ll]
      exact spec_bind (want_spec W R z.val[i.val] Fb l _ hl (by rw [← ha, ← deref_val all, nats_at ll]) r (by omega)) fun r' ⟨q1, q2⟩ =>
        (spec_ok _).2 ⟨_, rfl, by simp [q1, r1, List.range_succ], by simp [q2, r2, List.range_succ]⟩
    · rintro it it' r e q
      simp only [case.want_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, q⟩
    · rw [List.take_succ_eq_append_getElem (by simpa using hi), r1, r2, h1, h2]
      simp [asked, sheaf]
  · rintro it it' r e q
    simp only [case.wants_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at q⟩
theorem items_spec (s : Story) : case.items s ⦃ a b => a.val = s.positions.val.map (·.attempt) ∧ b.val = s.positions.val.map (·.kit) ⦄ := by
  have := s.positions.property
  unfold case.items case.items_loop
  refine index_loop _ (fun i (r : alloc.vec.Vec (Usize × Usize) × alloc.vec.Vec (Usize × Usize)) => r.1.val = (s.positions.val.take i).map (·.attempt) ∧
    r.2.val = (s.positions.val.take i).map (·.kit)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨h1, h2⟩
    have hi : i.val < s.positions.val.length := by simpa using hi
    have la : a.val.length = i.val := by simp [show a.val = _ from h1, hi.le]
    have lb : b.val.length = i.val := by simp [show b.val = _ from h2, hi.le]
    simp only [case.items_loop.body, e, bind_tc_ok, uncurry_apply_pair, vix, vat _ i hi, List.take_succ_eq_append_getElem hi, List.map_append, ← h1, ← h2]
    step as ⟨a', ha⟩
    step as ⟨b', hb⟩
    exact ⟨_, rfl, ha, hb⟩
  · rintro it it' ⟨a, b⟩ e q
    simp only [case.items_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using q⟩
theorem cells_spec {s : Story} (n : Usize) (R : Read g (tale s) n.val) : case.cells g.profile s n ⦃ r =>
    nats r.val = (List.range n.val).map ((tale s).cell g.profile) ∧ ∀ c ∈ r.val, c.val < 128 ⦄ := by
  have := R.released
  have := R.counts.2.2.2.1
  have ln : s.numbers.val.length = (tale s).released := by simpa [tale_eq] using R.numbers.1
  unfold case.cells case.cells_loop
  refine list_loop _ UScalar.val _ (·.val < 128) _ _ rfl ?_ ?_
  · intro i it it' x hi e lx
    have lt : i.val < s.numbers.val.length := by omega
    simp only [case.cells_loop.body, e, bind_tc_ok, uncurry_apply_pair, vix, vat _ i lt]
    refine spec_bind (first_cell_on _ R.firm.tabled (R.numbers.2 _ (List.mem_map_of_mem (List.getElem_mem lt)))) fun c ⟨c1, c2⟩ => ?_
    step as ⟨x', hx⟩
    exact ⟨_, _, rfl, hx, by rw [c1, Tale.cell, ← nats_at lt]; rfl, R.firm.cells ▸ c2⟩
  · intro it it' x e
    simp [case.cells_loop.body, e]

end Refine.FrazilRobust.Proof.Parts
