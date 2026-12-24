import Refine.SeedEngine.Proof.Link.Layout
import Refine.SeedEngine.Proof.Hash
import Refine.SeedEngine.Proof.Powers
import Refine.SeedEngine.Proof.Tree.Coins
import Refine.SeedEngine.Proof.Roots.Gamma
import Refine.SeedEngine.Proof.Wire.Copy
import Refine.SeedEngine.Proof.Short.Ring
/-! # The small calls of the link -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Rust.Scalar (Mask)
variable {P : Plan} {s : store.Store} {x : Mem} {d : Dealer} {y : Linked}

/-- The weights and factors of the code are those of y, and all are there. -/
def Known (P : Plan) (st : link.State) (y : Linked) : Prop :=
  nats3 st.weights = y.weights ∧ nats3 st.factors = y.factors ∧ Shaped P y ∧ Complete P y
/-- Dealer number p. -/
def dealerAt (P : Plan) (p : ℕ) : Dealer := (dealers P)[p]!
theorem dealerAt_mem {p : ℕ} (h : p < (dealers P).length) : dealerAt P p ∈ dealers P := by
  rw [dealerAt, getElem!_pos _ p h]; exact List.getElem_mem h
theorem dealerOk (h : LinkOk P) {p : ℕ} (hp : p < (dealers P).length) : DealerOk P (dealerAt P p) := h.dealers _ (dealerAt_mem hp)
/-- The steps of the first k dealers. -/
def upTo (P : Plan) (me : ℕ) (f : Mem → Dealer → Mem) (x : Mem) (k : ℕ) : Mem :=
  (((dealers P).take k).filter (·.owner.val = me)).foldl f x
theorem upTo_zero {me f} : upTo P me f x 0 = x := rfl
theorem upTo_succ {me f k} (h : k < (dealers P).length) : upTo P me f x (k + 1) =
    if (dealerAt P k).owner.val = me then f (upTo P me f x k) (dealerAt P k) else upTo P me f x k := by
  rw [upTo, List.take_add_one, List.getElem?_eq_getElem h, List.filter_append, List.foldl_append, dealerAt, getElem!_pos _ k h]
  split_ifs with c <;> simp [c, upTo]
theorem upTo_all {me f} : upTo P me f x (dealers P).length = asDealer P me f x := by rw [upTo, List.take_length, asDealer]
theorem lanes_val : link.powers.LANES.val = 64 := by simp [link.powers.LANES]
theorem lanes_eq : link.powers.LANES = 64#usize := by simp [link.powers.LANES]

theorem link_spec (h : LinkOk P) : link.link P ⦃ l => l.dealers.val = dealers P ∧ ∀ i, (l.coins.val[i]!).val = coinPlace P i ⦄ := by
  obtain ⟨l, e⟩ := Option.isSome_iff_exists.1 h.link.1
  unfold link.link
  simp [e, dealers, coinPlace]
theorem dealer_at {v : alloc.vec.Vec Dealer} (e : v.val = dealers P) (p : Usize) (h : p.val < (dealers P).length) :
    Proof.cell v p ⦃ r => r = dealerAt P p.val ⦄ := by
  exact spec_mono (cell_spec v p (e ▸ h)) fun r hr => by rw [hr, dealerAt, e]
theorem numAt_at (l : Usize) (h : l.val < d.numbers.val.length) : Proof.cell d.numbers l ⦃ r => r.val = numAt d l.val ⦄ := by
  exact spec_mono (cell_spec _ _ h) fun r hr => by rw [hr, numAt]
theorem numbers_at (n : Usize) (h : n.val < P.numbers.val.length) : Proof.cell P.numbers n ⦃ r => r = numbersAt P n.val ⦄ :=
  cell_spec _ _ h
theorem moduli_spec (i : Usize) (h : i.val ≤ 1) : Array.index_usize program.MODULI i
    ⦃ m => m.value = (if i.val = 0 then mldsa.ring.Q else fp.MOD) ∧ m.value.val = modValue i.val ∧ m.sums.val = sumCount i.val ∧
      m.bits.val = widthN i.val ∧ m.quotient.val = widthK i.val ⦄ := by
  step as ⟨m, hm⟩
  rcases two_cases h with c | c <;> simp [hm, c, program.MODULI, program.SUMS, program.SHORT_SUMS, program.QUOTIENT_BITS,
    program.SHORT_QUOTIENT_BITS, mldsa.ring.Q,
    fp.MOD, q, modValue, sumCount, widthN, widthK]
theorem isVec_short {a b c : ℕ} {r v} (h : IsVec a b .Short c r v) :
    (r = .None ∧ v = .none) ∨ ∃ l, r = .Residues l ∧ v = .ten (l.val.map resS) ∧ l.val.length = c ∧ RedS l.val := by
  unfold IsVec at h
  split at h <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨_, rfl, h.2.2.2 ▸ rfl, h.2.1, h.2.2.1⟩ | simp at h
/-- The words of a vector of residues under either modulus. -/
theorem tied_words {a b m c : ℕ} {r v} (h : IsVec a b (tieRing m) c r v) : nats (residuesIn r) = residues m v ∧
    (∀ z ∈ residuesIn r, z.val < modValue m) ∧ (v.There → (residuesIn r).length = c) := by
  unfold tieRing at h
  unfold residues modValue
  split at h <;> rename_i e
  · obtain ⟨h1, h2, h3⟩ := h.residuesIn
    rw [if_pos e, if_pos e, ← h1, List.map_map]
    exact ⟨List.map_congr_left fun z hz => (ZMod.val_cast_of_lt (h2 z hz)).symm, h2, h3⟩
  · rw [if_neg e, if_neg e]
    obtain ⟨rfl, rfl⟩ | ⟨l, rfl, rfl, h1, h2⟩ := isVec_short h
    · exact ⟨rfl, nofun, fun t => (t rfl).elim⟩
    · refine ⟨?_, h2, fun _ => h1⟩
      rw [Vec.ss, List.map_map]
      exact List.map_congr_left fun z hz => (ZMod.val_cast_of_lt (h2 z hz)).symm
theorem tied_word {a b m c : ℕ} {r v} (h : IsVec a b (tieRing m) c r v) (t : ℕ) : ((residuesIn r)[t]!).val = residue m v t := by
  rw [residue, ← (tied_words h).1]
  by_cases c : t < (residuesIn r).length <;> simp [nats, c]
theorem isVec_ofResidues {a b m c : ℕ} (l : alloc.vec.Vec U32) (hl : l.val.length = c) (h : ∀ z ∈ l.val, z.val < modValue m) :
    IsVec a b (tieRing m) c (.Residues l) (ofResidues m (nats l.val)) := by
  unfold tieRing ofResidues
  unfold modValue at h
  split <;> rename_i e
  · rw [if_pos e] at h
    exact ⟨rfl, hl, h, by rw [nats, List.map_map]; rfl⟩
  · rw [if_neg e] at h
    exact ⟨rfl, hl, h, by rw [nats, List.map_map]; rfl⟩
/-- What the calls on public values read. The store may hold no points. -/
structure Showing (P : Plan) (s : store.Store) (x : Mem) : Prop where
  words : Words64
  framed : Framed P
  link : LinkOk P
  shows : Shows P s.publics.val x.publics
theorem _root_.Refine.SeedEngine.Batch.Linking.showing (h : Linking P s x) : Showing P s x := ⟨h.words, h.framed, h.link, h.stands.publics⟩
theorem shown_is (h : Shows P s.publics.val x.publics) (p : Public) (hp : p.val < P.publics.val.length) (hn : ¬ IsPicks (shown P p.val)) :
    store.Store.public s p ⦃ r => IsVec (deg P) 1 (shown P p.val).ring (shown P p.val).count.val r (x.publics p.val) ⦄ :=
  spec_mono (public_spec s p (h.1 ▸ hp)) fun r hr => hr ▸ (h.2 _ (h.1 ▸ hp)).resolve_right fun e => hn e.1
theorem reply_is (h : Showing P s x) (p : Usize) {kind ring count} (hp : IsPlace P p.val kind ring count) (t : (replyAt P x p.val).There) :
    link.reply P s p ⦃ r => IsVec (deg P) 1 ring count r (replyAt P x p.val) ⦄ := by
  obtain ⟨hl, -, hr, hc⟩ := hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := h.framed.steps _ hl
  unfold link.reply
  step with step_at p hl as ⟨st, e⟩
  subst e
  unfold replyAt at *
  cases c : (step P p.val).public with
  | none => simp [c, Vec.There] at t
  | some u =>
    obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := hu u c
    have := shown_is h.shows u h1 h4
    rwa [h2, h3, hr, hc] at this
theorem list_wires (h : Framed P) (hd : DealerOk P d) : IsWire P (listMask P d) .K (d.depth.val * (d.depth.val + 1)) ∧
    IsWire P (listWire P d) .K (d.depth.val * (d.depth.val + 1)) ∧ (node P (listWire P d)).op = .Shown := by
  obtain ⟨hl, hk, hr, hc⟩ := hd.list
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hm, ho, -, -, -, -, hs⟩ := h.steps _ hl
  rw [hk] at hs
  obtain ⟨-, -, -, a, o, u, ea, eo, -, hop, -⟩ := hs
  have h1 := (hm a ea).1
  have h2 := ho o eo
  rw [hr, hc] at h1 h2
  simp only [listMask, listWire, ea, eo, Option.elim]
  exact ⟨h1, h2, hop⟩
theorem wires_spec (h : Framed P) (hd : DealerOk P d) : link.wires P d.list ⦃ a b => a.val = listMask P d ∧ b.val = listWire P d ⦄ := by
  obtain ⟨hl, hk, -, -⟩ := hd.list
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hs⟩ := h.steps _ hl
  rw [hk] at hs
  obtain ⟨-, -, -, a, o, u, ea, eo, -⟩ := hs
  unfold link.wires
  step with step_at d.list hl as ⟨s1, e1⟩
  step with step_at d.list hl as ⟨s2, e2⟩
  subst e1 e2
  simp [listMask, listWire, ea, eo]
theorem coin_spec (h : Showing P s x) (rid : Array U8 64#usize) (i : U8) {j : ℕ} (hj : j < 2) (hi : i.val = j + 1)
    (t : (replyAt P x (coinPlace P j)).There) : link.coin P rid s i ⦃ r => Gives r (coinTape P (bytes rid.val) x j) 0 ⦄ := by
  have big := @usize_big
  have hp := h.link.link.2 j hj
  unfold link.coin
  step with link_spec h.link as ⟨l, _, hl⟩
  step as ⟨a, ha⟩
  have ha : a.val = j + 1 := by rw [ha, ← hi]; scalar_tac
  step as ⟨b, hb⟩
  have hb : b.val = j := by omega
  step as ⟨p, ep⟩
  have ep : p.val = coinPlace P j := by rw [← hl j, ep, getElem!_pos l.coins.val j (by simp; omega)]; simp [hb]
  rw [← ep] at hp t
  step with reply_is h p hp t as ⟨r, hr⟩
  obtain ⟨e1, e2⟩ := hr.ksOf
  have e2 := e2 t
  step as ⟨v, hv⟩
  step as ⟨c, hc⟩
  step with encodeK_spec c (alloc.vec.Vec.with_capacity U8 32#usize) (by simp; omega) as ⟨o, ho⟩
  simp only [lift, bind_tc_ok]
  refine spec_mono (oracle_spec _ _ ⟨by decide, by decide⟩) fun z hz => ?_
  convert hz using 1
  have e3 : elK c = (replyAt P x (coinPlace P j)).ks.getD 0 0 := by
    rw [← ep, ← e1, ← hv, elsK_get (by rw [hv]; omega), hc, getElem!_pos v.val 0 (by rw [hv]; omega)]
  rw [coinTape, ← e3, ← hi, le_one]
  simp [joined, Rust.parts, ho]
theorem coins_spec (st : link.State) (g : Array U8 64#usize) (owner : Usize) (listed : ℕ → K × K) :
    link.State.coins st g owner ⦃ c => Chained c (bytes g.val) owner.val listed 0 ⦄ := by
  unfold link.State.coins
  have : rule.TREE_COINS ⦃ _ => True ⦄ := by unfold rule.TREE_COINS; step*
  step with this as ⟨i⟩
  step as ⟨b, hb⟩
  subst hb
  simpa using coins_holds.1 g owner listed
theorem weights_of_spec (n : Numbers) : link.weights_of n ⦃ r => r.val = n.bits.val.map (·.2) ⦄ := by
  unfold link.weights_of link.weights_of_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U32) => o.val = (n.bits.val.take k).map (·.2)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < n.bits.val.length := by simpa using hi
    unfold link.weights_of_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨a, b, hab⟩
    have hl : o.val.length < Usize.max := by have := n.bits.property; rw [ho]; simp; omega
    step as ⟨o1, h1⟩
    refine ⟨_, rfl, ?_⟩
    rw [h1, ho, List.take_add_one, List.getElem?_eq_getElem hi, ← hab]; simp
  · intro it it' o e ho
    unfold link.weights_of_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ho⟩
theorem added_spec (d : Dealer) (hd : d.sums.val.length ≤ 2) : link.added d ⦃ r => r.val.length = 2 * d.sums.val.length ∧
    ∀ j < 2 * d.sums.val.length, (r.val[j]!).1.val = moreWire d j ∧ (r.val[j]!).2.1 = (sumsAt d (j / 2)).modulus ∧ (r.val[j]!).2.2.val = j % 2 ⦄ := by
  unfold link.added link.added_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec (Wire × Usize × Usize)) => o.val.length = 2 * k ∧ ∀ j < 2 * k,
    (o.val[j]!).1.val = moreWire d j ∧ (o.val[j]!).2.1 = (sumsAt d (j / 2)).modulus ∧ (o.val[j]!).2.2.val = j % 2) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e ⟨lo, ho⟩
    have hi : i.val < d.sums.val.length := by simpa using hi
    have hb := @usize_big
    unfold link.added_loop.body
    simp only [e, bind_tc_ok]
    step with cell_spec d.sums i hi as ⟨a, ha⟩
    step with cell_spec d.sums i hi as ⟨b, hb⟩
    step as ⟨o1, e1⟩
    have l1 : o1.val.length = 2 * i.val + 1 := by simp [e1, lo]
    step with cell_spec d.sums i hi as ⟨c, hc⟩
    step with cell_spec d.sums i hi as ⟨f, hf⟩
    step as ⟨o2, e2⟩
    refine ⟨_, rfl, by simp [e2, l1]; omega, fun j hj => ?_⟩
    rw [e2, e1, ha, hb, hc, hf]
    rcases (show j < 2 * i.val ∨ j = 2 * i.val ∨ j = 2 * i.val + 1 by omega) with c | rfl | rfl
    · rw [List.append_assoc, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
      exact ho j c
    · simp [← lo, moreWire, sumsAt]; simp [lo]
    · have : (2 * i.val + 1) % 2 = 1 ∧ (2 * i.val + 1) / 2 = i.val := by omega
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by simp [lo])]
      simp [lo, moreWire, sumsAt, this]
  · intro it it' o e ho
    unfold link.added_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ho⟩
theorem starts_spec (W : Words64) (h : LinkOk P) (hd : DealerOk P d) : link.starts P d ⦃ r =>
    r.val.length = d.numbers.val.length + 2 * d.sums.val.length + 1 ∧ (∀ l ≤ d.numbers.val.length, (r.val[l]!).val = startAt P d l) ∧
    ∀ j ≤ 2 * d.sums.val.length, (r.val[d.numbers.val.length + j]!).val = moreAt P d j ⦄ := by
  have M := umax W
  obtain ⟨-, -, -, -, -, hw⟩ := depth_facts h hd
  have h11 := eleven_le h hd
  have ls := sums_length hd
  rw [leafWords_eq h hd] at hw h11
  have hc := hd.numbers.2.1
  rw [cap_eq] at hc
  unfold link.starts
  step as ⟨n, hn⟩
  step with added_spec d ls as ⟨more, lm, hm⟩
  have one : link.starts_loop0 ⟨0#usize, alloc.vec.Vec.len d.numbers⟩ P d.numbers (alloc.vec.Vec.with_capacity Usize n) 0#usize
      ⦃ P' o a => P' = P ∧ nats o.val = (List.range d.numbers.val.length).map (startAt P d) ∧ a.val = endN P d ⦄ := by
    unfold link.starts_loop0
    refine index_loop _ (fun k (z : alloc.vec.Vec Usize × Usize) => nats z.1.val = (List.range k).map (startAt P d) ∧ z.2.val = startAt P d k)
      _ _ _ _ (by simp) ⟨by simp [nats], startAt_zero.symm⟩ ?_ ?_
    · rintro i it it' ⟨o, a⟩ hi e ⟨ho, ha⟩
      have hi : i.val < d.numbers.val.length := by simpa using hi
      have lo : o.val.length = i.val := by simpa using congrArg List.length ho
      have hs := startAt_succ (P := P) hi
      have hb : startAt P d (i.val + 1) ≤ endN P d := startAt_mono hi
      simp only [link.starts_loop0.body, e, bind_tc_ok]
      dsimp only at ho ha
      step as ⟨o1, e1⟩
      step with numAt_at i hi as ⟨b, eb⟩
      step with numbers_at b (eb ▸ numAt_lt hd hi) as ⟨u, eu⟩
      step with core.num.Usize.div_ceil_spec u.count link.powers.LANES (by rw [lanes_val]; omega) as ⟨w, ew⟩
      step with numAt_at i hi as ⟨b', eb'⟩
      step with numbers_at b' (eb' ▸ numAt_lt hd hi) as ⟨u', eu'⟩
      have ew : w.val = wordsN P (numAt d i.val) := by rw [ew, lanes_val, eu, eb]; rfl
      have ev : (alloc.vec.Vec.len u'.bits).val = bitsN P (numAt d i.val) := by rw [eu', eb']; simp
      step with Usize.mul_spec (x := w) (y := alloc.vec.Vec.len u'.bits) (by rw [ew, ev]; omega) as ⟨t, et⟩
      rw [ew, ev] at et
      step as ⟨a1, ea⟩
      refine ⟨_, rfl, ?_, by dsimp only; omega⟩
      dsimp only
      rw [e1, nats_append, ho, List.range_succ, List.map_append]
      simp [nats, ha]
    · rintro it it' ⟨o, a⟩ e ⟨ho, ha⟩
      simp only [link.starts_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa using ho, by simpa using ha⟩
  step with one as ⟨P', o, a, eP, ho, ha⟩
  subst eP
  have lo : o.val.length = d.numbers.val.length := by simpa using congrArg List.length ho
  have two : link.starts_loop1 ⟨0#usize, alloc.vec.Vec.len more⟩ P' o a more
      ⦃ o' a' => nats o'.val = nats o.val ++ (List.range (2 * d.sums.val.length)).map (moreAt P' d) ∧
        a'.val = moreAt P' d (2 * d.sums.val.length) ⦄ := by
    unfold link.starts_loop1
    refine index_loop _ (fun k (z : alloc.vec.Vec Usize × Usize) => nats z.1.val = nats o.val ++ (List.range k).map (moreAt P' d) ∧
      z.2.val = moreAt P' d k) _ _ _ _ (by simp) ⟨by simp, ha⟩ ?_ ?_
    · rintro i it it' ⟨v, b⟩ hi e ⟨hv, hb⟩
      have hi : i.val < 2 * d.sums.val.length := by simpa [lm] using hi
      have lv : v.val.length = o.val.length + i.val := by simpa using congrArg List.length hv
      simp only [link.starts_loop1.body, e, bind_tc_ok]
      dsimp only at hv hb
      step as ⟨v1, e1⟩
      step with cell_spec more i (by omega) as ⟨w, w1, w2, ew⟩
      have hw' : IsWire P' w.val .Bit (moreCount d i.val) := by
        rw [show w = (more.val[i.val]!).1 from congrArg Prod.fst ew, (hm _ hi).1]; exact (more_is hd hi).1
      step with count_spec P' w hw'.1 as ⟨c, ec⟩
      step with core.num.Usize.div_ceil_spec c link.powers.LANES (by rw [lanes_val]; omega) as ⟨z, ez⟩
      rw [lanes_val, ec, hw'.2.2] at ez
      have up := moreAt_succ (P := P') (d := d) i.val
      have le := moreAt_mono (P := P') (d := d) (show i.val + 1 ≤ _ from hi)
      step as ⟨b1, eb⟩
      refine ⟨_, rfl, ?_, by dsimp only; omega⟩
      dsimp only
      rw [e1, nats_append, hv, List.range_succ, List.map_append, List.append_assoc]
      simp [nats, hb]
    · rintro it it' ⟨v, b⟩ e ⟨hv, hb⟩
      simp only [link.starts_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [lm] using hv, by simpa [lm] using hb⟩
  step with two as ⟨o2, a2, h2, e2⟩
  have l2 : o2.val.length = d.numbers.val.length + 2 * d.sums.val.length := by simpa [lo] using congrArg List.length h2
  step as ⟨r, hr⟩
  have all : nats r.val = (List.range d.numbers.val.length).map (startAt P' d) ++
      (List.range (2 * d.sums.val.length + 1)).map (moreAt P' d) := by
    rw [hr, nats_append, h2, ho, List.range_succ, List.map_append, List.append_assoc]; simp [nats, e2]
  have far : ∀ j ≤ 2 * d.sums.val.length, (r.val[d.numbers.val.length + j]!).val = moreAt P' d j := fun j hj => by
    rw [← Residue.nats_get, all, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp [Nat.lt_succ_of_le hj]
  refine ⟨by simpa [Nat.add_assoc] using congrArg List.length all, fun l hl => ?_, far⟩
  rcases hl.lt_or_eq with c | rfl
  · rw [← Residue.nats_get, all]; simp [List.getElem?_append_left, c]
  · exact far 0 (Nat.zero_le _)
/-- The factors of the leaves of an added wire. -/
theorem fixed_rows (h : LinkOk P) (hd : DealerOk P d) {g χ w} (hw : Expanded P y g χ w) {j : ℕ} (hj : j < 2 * d.sums.val.length) :
    (sumsAt d (j / 2)).modulus.val < w.fixed.val.length ∧ ∃ rows, (w.fixed.val[(sumsAt d (j / 2)).modulus.val]!).val[j % 2]! = rows ∧
      Rows rows.val (moreCount d j) fun i => gen ^ (moreEta χ d j i).val + 1 := by
  have lt : (sumsAt d (j / 2)).modulus.val < w.fixed.val.length := hw.fixed.1 ▸ sums_moduli h hd (sumsAt_mem (by omega))
  obtain ⟨b, c, e, h1, h2⟩ := hw.fixed.2 _ lt
  refine ⟨lt, _, rfl, ?_⟩
  rw [getElem!_pos w.fixed.val _ lt, e]
  unfold moreCount moreEta
  rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with z | z <;> rw [z]
  · exact h1
  · exact h2
theorem masks_spec (_ : Words64) (bits : U64) (out : Array U64 64#usize) :
    link.masks bits out ⦃ r => ∀ a < 64, Mask (r.val[a]!) (bits.val.testBit a = true) ⦄ := by
  unfold link.masks link.masks_loop
  rw [lanes_eq]
  refine spec_bind (fill_loop _ (fun a m => Mask m (bits.val.testBit a = true)) _ _ out (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' v _ hi e _ _
    have hi : i.val < 64 := hi
    simp only [link.masks_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨o, ho⟩
    refine ⟨c, Mask.of_val ?_, by rw [ho]⟩
    have := @shr_and_one bits.val i.val
    have e2 : b.val = bits.val >>> i.val &&& 1 := by rw [hb, UScalar.val_and, ha]; rfl
    have e3 : b.val < 2 := by rw [e2]; exact Nat.and_lt_two_pow _ (n := 1) (by norm_num)
    rw [← e2] at this
    rw [hc]
    split_ifs with t
    · rw [this.2 t]; rfl
    · rw [show b.val = 0 by have := mt this.1 t; omega]; rfl
  · intro it it' v e
    simp [link.masks_loop.body, e]
  · intro r hr
    simp only [seed_engine.core.hint.black_box, bind_tc_ok]
    exact (spec_ok _).2 fun a ha => hr.1 a (by simp) ha
theorem lanes_spec (W : Words64) (numbers : Slice U64) (bits : Usize) (m c : ℕ) (f : ℕ → ℕ) (hn : numbers.val.length = c) (hc : c ≤ 20)
    (h0 : 0 < bits.val) (hb : bits.val ≤ 64) (hf : ∀ t < c, (numbers.val[t]!).val = f t) :
    link.lanes numbers bits ⦃ r => IsVec m 1 .Bit (bits.val * c) r (inLanes bits.val c f) ⦄ := by
  have big : bits.val * c ≤ 64 * 20 := Nat.mul_le_mul hb hc
  have big' : bits.val * numbers.val.length ≤ 64 * 20 := hn ▸ big
  have M := umax W
  unfold link.lanes link.lanes_loop
  step as ⟨a, ha⟩
  have ha : a.val = bits.val * c := by simpa [hn] using ha
  step as ⟨w, hw⟩
  have hw : w.val = (bits.val * c + 63) / 64 := by rw [hw, ha]; rfl
  step with fromElem_spec core.clone.CloneU64 0#u64 rfl w as ⟨o, ho⟩
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec U64) => v.val.length = w.val ∧ ∀ i, bit v.val i =
      (decide (i < bits.val * k) && (f (i / bits.val)).testBit (i % bits.val)))
    (fun v => v.val.length = w.val ∧ ∀ i, bit v.val i = (decide (i < bits.val * c) && (f (i / bits.val)).testBit (i % bits.val)))
    _ _ _ (by simp) ⟨by simp [ho], fun i => ?_⟩ ?_ ?_) ?_
  · rw [bit_eq, ho, Residue.replicate_zero rfl]; simp
  · rintro t it it' v ht e ⟨lv, hv⟩
    have ht : t.val < c := by simpa [hn] using ht
    have m1 : bits.val * (t.val + 1) ≤ bits.val * c := Nat.mul_le_mul_left _ ht
    rw [Nat.mul_succ] at m1
    simp only [link.lanes_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨s1, hs, ls⟩
    have hs : s1.val = [numbers.val[t.val]!] := by
      rw [hs, hj, getElem!_pos numbers.val t.val (by omega), List.slice, Nat.add_sub_cancel_left, List.drop_eq_getElem_cons (by omega)]; rfl
    have sv : v.slice.val = v.val := rfl
    refine spec_bind (copy_bits_spec W v.slice s1 i 0#usize bits (by rw [sv]; omega) (by simp [hs]) (by rw [sv]; omega)
      (by simp [hs]; omega) (fun b hb => by simp [sv, hv, hi])) ?_
    rintro r ⟨lr, hr⟩
    refine (spec_ok _).2 ⟨_, rfl, by simpa [sv, lv] using lr, fun b => ?_⟩
    have := hr b
    show bit r.val b = _
    rw [this, hi, Nat.mul_succ, sv]
    split_ifs with c'
    · have d1 : b / bits.val = t.val := by
        rw [show b = (b - bits.val * t.val) + bits.val * t.val by omega, Nat.add_mul_div_left _ _ h0, Nat.div_eq_of_lt (by omega), zero_add]
      have d2 : b % bits.val = b - bits.val * t.val := by rw [Nat.mod_def, d1]
      rw [d1, d2, ← hf _ ht, bit_eq, hs]
      simp [c'.2, show (b - bits.val * t.val) / 64 = 0 by omega, show (b - bits.val * t.val) % 64 = b - bits.val * t.val by omega]
    · simp only [hv]
      congr 1
      simp; omega
  · rintro it it' v e hv
    simp only [link.lanes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hn] using hv⟩
  · rintro v ⟨lv, hv⟩
    refine (spec_ok _).2 ⟨rfl, by rw [lv, hw, one_mul], fun c' hc i h1 _ => ?_, List.map_congr_left fun i hi => ?_⟩
    · obtain rfl : c' = 0 := by omega
      simp [hv]; omega
    · simp [hv, List.mem_range.1 hi]
theorem short_power_spec (a : k.K) (e : U32) (he : e.val < 2 ^ 23) : link.short_power a e ⦃ r => elK r = elK a ^ e.val ⦄ := by
  unfold link.short_power link.short_power_loop
  refine loop.spec_decr_nat (fun z : core.ops.range.Range I32 × k.K => (23 - z.1.start.val).toNat)
    (fun z => z.1.end.val = 23 ∧ ∃ n : ℕ, z.1.start.val = n ∧ n ≤ 23 ∧ elK z.2 = elK a ^ (e.val / 2 ^ (23 - n))) _ _ _ ?_
    ⟨rfl, 0, rfl, by omega, by rw [Nat.div_eq_of_lt he, pow_zero, elK_one]⟩
  rintro ⟨it, o⟩ ⟨h1, n, h2, h3, h4⟩
  dsimp only at h1 h2 h4 ⊢
  unfold link.short_power_loop.body
  by_cases c : it.start.val < it.end.val
  · obtain ⟨z, hz, en⟩ := Ladder.next_i32_some it c
    simp only [en, bind_tc_ok]
    have hn : n < 23 := by omega
    step as ⟨o1, e1⟩
    step as ⟨i1, e2⟩
    step as ⟨i2, e3⟩
    step as ⟨i3, e4⟩
    have hs : i1.val.toNat = 23 - (n + 1) := by omega
    have hb : i3 = 1#u32 ↔ e.val.testBit (23 - (n + 1)) := by
      rw [UScalar.eq_equiv, e4, UScalar.val_and, e3, show (1#u32 : U32).val = 1 from rfl, shr_and_one, hs]
    have hd := div_two_pow e.val (23 - (n + 1))
    rw [show 23 - (n + 1) + 1 = 23 - n by omega] at hd
    split
    · step as ⟨o2, e5⟩
      exact ⟨h1, ⟨n + 1, by push_cast; omega, hn, by rw [e5, e1, h4, hd, hb.1 ‹_›, ← pow_mul, ← pow_succ]; rfl⟩, by omega⟩
    · have : e.val.testBit (23 - (n + 1)) = false := by simpa [hb] using ‹¬ i3 = 1#u32›
      refine (spec_ok _).2 ?_
      dsimp only
      exact ⟨h1, ⟨n + 1, by push_cast; omega, hn, by rw [e1, h4, hd, this, ← pow_mul]; rfl⟩, by omega⟩
  · simp only [Ladder.next_i32_none it c, bind_tc_ok]
    refine (spec_ok _).2 ?_
    dsimp only
    rw [h4, show n = 23 by omega]; simp
/-- The words of a wire of bits whose values are there, and its bit in each lane. -/
theorem value_bits (h : Stands P s x) (w : Wire) {c : ℕ} (hw : IsWire P w.val .Bit c) (t : (x.values w.val).There) :
    store.Store.value s w ⦃ r => (wordsOf r).length = (c + 63) / 64 ∧ (∀ i, c ≤ i → bit (wordsOf r) i = false) ∧
      ∀ i, (x.values w.val).ks.getD i 0 = bitK (bit (wordsOf r) i) ⦄ := by
  refine spec_mono (value_is h w hw.1) fun r hr => ?_
  rw [hw.2.1, hw.2.2] at hr
  have p := hr.wordsOf t
  have l := p.words
  rw [one_mul] at l
  have z : ∀ i, c ≤ i → bit (wordsOf r) i = false := fun i hi => by
    by_cases b : i < 64 * ((c + 63) / 64)
    · simpa using p.2.1 0 (by omega) i hi b
    · exact Nat.testBit_lt_two_pow ((wide_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (by rw [l]; omega)))
  refine ⟨l, z, fun i => ?_⟩
  rw [p.bits]
  by_cases b : i < c
  · simp [List.getD_eq_getElem?_getD, b]
  · simp [List.getD_eq_getElem?_getD, b, z i (by omega)]
/-- The same for points. -/
theorem point_bits (h : Stands P s x) (w : Wire) {c : ℕ} (hw : IsWire P w.val .Bit c) (t : (x.points w.val).There) :
    store.Store.point s w ⦃ r => (wordsOf r).length = deg P * ((c + 63) / 64) ∧
      ∀ i < 64 * ((c + 63) / 64), lane (deg P) ((c + 63) / 64) (wordsOf r) i = (x.points w.val).ks.getD i 0 ⦄ := by
  refine spec_mono (point_is h w hw.1) fun r hr => ?_
  rw [hw.2.1, hw.2.2] at hr
  have p := hr.wordsOf t
  exact ⟨p.words, fun i hi => p.lane_getD hi⟩

end Refine.SeedEngine.Batch.Proof.Link
