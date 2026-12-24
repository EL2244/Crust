import Refine.PingoHelped.Statement.Calls
import Refine.PingoHelped.Proof.Low
import Refine.Pingo.Proof.Steps.Facts
import Refine.Pingo.Proof.Bodies
import Refine.Mldsa.Proof.Hash
/-! # Turns, slots, sets and names of the crate -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
variable {Γ : Family} {K : Signer Γ}

/-! ## Turns and seats -/

theorem turn_turn (b : ℕ) : K.turn (K.turn b) = K.turn b := by simp [Signer.turn]
theorem turn_of_lt {n : ℕ} (h : n < K.turns) : K.turn n = n := Nat.mod_eq_of_lt h
theorem seat_turn (b : ℕ) (a : Slot Γ) : K.seat (K.turn b) a = K.seat b a := by simp only [Signer.seat, turn_turn]
theorem active_turn (b : ℕ) (p : Place Γ) : K.Active (K.turn b) p ↔ K.Active b p := by simp only [Signer.Active, turn_turn]
theorem active_iff (b : ℕ) (p : Place Γ) : K.Active b p ↔ ∃ a, K.seat b a = p := Iff.rfl
theorem mem_signers (i : ℕ) : i ∈ K.signers ↔ ∃ p, K.party p = i := by
  simp only [Signer.signers, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun ⟨p, e⟩ => ⟨e ▸ (K.S p).2, p, e⟩⟩

variable {g : glaze_helped.key.Group} (h : IsGroup g K)
include h
theorem IsGroup.facts : Γ.row.f + 1 ≤ Γ.row.active ∧ Γ.row.active ≤ Γ.row.T ∧ 5 ≤ Γ.row.T ∧ Γ.row.T ≤ 17 ∧ Γ.row.N ≤ 25 := row_facts h.row.1
theorem IsGroup.turns : 0 < K.turns ∧ K.turns ≤ 17 ∧ K.turns ≤ Γ.turns := by
  have := Nm.turns_pos h.row.1
  unfold Signer.turns; split <;> omega
theorem IsGroup.turn_lt (b : ℕ) : K.turn b < K.turns := Nat.mod_lt _ h.turns.1
theorem IsGroup.party_lt (p : Place Γ) : K.party p < 25 := (K.S p).2.trans_le h.facts.2.2.2.2
theorem IsGroup.seat_inj (b : ℕ) : Function.Injective (K.seat b) := by
  intro a a' e
  have := h.facts; have := a.2; have := a'.2
  have e : (K.turn b % Γ.turns + a.val) % Γ.row.T = (K.turn b % Γ.turns + a'.val) % Γ.row.T := congrArg Fin.val e
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ e) (by omega) (by omega))
set_option linter.unusedSectionVars false in
theorem IsGroup.signers_length : K.signers.length = Γ.row.T ∧ K.active.length ≤ Γ.row.active := by
  refine ⟨?_, by unfold Signer.active; split <;> simp⟩
  have inj : Function.Injective K.party := fun a b e => K.S.injective (Fin.ext e)
  have nd : K.signers.Nodup := List.nodup_range.filter _
  rw [((List.perm_ext_iff_of_nodup nd (List.nodup_ofFn.2 inj)).2 fun i => by rw [mem_signers, List.mem_ofFn']; rfl).length_eq, List.length_ofFn]
theorem IsGroup.slot_iff (b : ℕ) (a : Slot Γ) : K.slot b = some a ↔ K.seat b a = K.j := by
  constructor
  · intro e; simpa using List.find?_some e
  · intro e0
    obtain ⟨a', e⟩ := Option.isSome_iff_exists.1 (show (K.slot b).isSome from List.find?_isSome.2 ⟨a, List.mem_finRange a, by simpa using e0⟩)
    rw [e, h.seat_inj b ((by simpa using List.find?_some e : K.seat b a' = K.j).trans e0.symm)]
theorem IsGroup.slot_some (b : ℕ) : (K.slot b).isSome ↔ K.Active b K.j := by
  rw [Option.isSome_iff_exists]
  exact exists_congr fun a => h.slot_iff b a
omit h in
theorem kind_eq (a b : glaze_helped.rows.Kind) : glaze_helped.rows.Kind.Insts.CoreCmpPartialEqKind.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [glaze_helped.rows.Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, glaze_helped.rows.Kind.read_discriminant]
omit h in
theorem row_named_eq (r : glaze_helped.rows.Row) : glaze_helped.rows.Row.named r = ok (decide (r.kind ≠ .Ramp)) := by
  unfold glaze_helped.rows.Row.named
  rw [ne_of_eq glaze_helped.rows.Kind.Insts.CoreCmpPartialEqKind (kind_eq _ _)]; simp
omit h in
theorem shl_one (i : Usize) (hi : i.val < 64) : (1#u64 <<< i : Result U64) ⦃ r => r.val = 2 ^ i.val ⦄ := by
  step as ⟨r, hr, _⟩
  rw [hr, Nat.one_shiftLeft]
  exact Nat.mod_eq_of_lt ((Nat.pow_lt_pow_right (by norm_num) hi).trans_eq (by simp [U64.size, U64.numBits]))
theorem plan_named_spec : glaze_helped.rows.Plan.named g.plan ⦃ b => b = K.named ⦄ := by
  have n := h.plan.1
  unfold glaze_helped.rows.Plan.named
  split
  · rename_i c
    exact (spec_ok _).2 (n.2 (.inl (by scalar_tac))).symm
  · rename_i c
    have z : g.plan.forms.val = 0 := by scalar_tac
    rw [row_named_eq, spec_ok, Bool.eq_iff_iff, n]
    simp [z]
theorem plan_turns_spec : glaze_helped.rows.Plan.turns g.plan ⦃ n => n.val = K.turns ⦄ := by
  have n := h.plan.1
  unfold glaze_helped.rows.Plan.turns Signer.turns
  step with plan_named_spec h as ⟨b, hb⟩
  subst hb
  split
  · exact (spec_ok _).2 rfl
  · rename_i c
    have k : ¬ g.plan.row.kind ≠ .Ramp := fun k => c (n.2 (.inr k))
    unfold glaze_helped.rows.Row.turns
    rw [row_named_eq, bind_tc_ok, if_neg (by simpa using k), h.row.2.1]
    exact turns_spec h.row.1
theorem group_actives_spec (b : Usize) : glaze_helped.key.Group.actives g b ⦃ v => nats v.val = List.ofFn fun a => (K.seat b.val a).val ⦄ := by
  have t := h.turns
  unfold glaze_helped.key.Group.actives
  step with plan_turns_spec h as ⟨n, hn⟩
  step as ⟨i, hi⟩
  rw [hn] at hi
  have lt : i.val < Γ.turns := hi ▸ (Nat.mod_lt _ t.1).trans_le t.2.2
  refine spec_mono (actives_spec h.row.1 K.j i lt) fun v hv => ?_
  rw [hv, hi]; rfl
theorem group_slot_spec (b : Usize) (p : Place Γ) (x : Usize) (hx : x.val = p) : glaze_helped.key.Group.slot g b x ⦃ s =>
    (s.isSome ↔ K.Active b.val p) ∧ ∀ a ∈ s, ∃ h, K.seat b.val ⟨a.val, h⟩ = p ⦄ := by
  have t := h.turns
  have e := h.row.1.1.T
  have := p.2
  unfold glaze_helped.key.Group.slot
  step with plan_turns_spec h as ⟨n, hn⟩
  step as ⟨i, hi⟩
  rw [hn] at hi
  have lt : i.val < Γ.turns := hi ▸ (Nat.mod_lt _ t.1).trans_le t.2.2
  rw [if_pos (by scalar_tac)]
  refine spec_mono (slot_spec h.row.1 K.j i lt p x hx) fun v hv => ?_
  rw [hi] at hv; exact hv
/-- The slot of the signer itself, as the code finds it. -/
theorem own_slot_spec (b x : Usize) (hx : x.val = K.j) : glaze_helped.key.Group.slot g b x ⦃ o => o.map (·.val) = (K.slot b.val).map (·.val) ⦄ := by
  refine spec_mono (group_slot_spec h b K.j x hx) ?_
  rintro (_ | a) ⟨h1, h2⟩
  · rw [← h.slot_some] at h1
    cases e : K.slot b.val <;> simp_all
  · obtain ⟨l, e⟩ := h2 a rfl
    rw [← h.slot_iff] at e
    rw [e]; rfl
theorem approving_spec (V w : U64) (hw : ∀ i, w.val.testBit i ↔ i ∈ K.signers) :
    glaze_helped.rows.Plan.approving g.plan V w ⦃ b => (b = true ↔ K.Admits V.val) ⦄ := by
  have f := h.facts
  have eT := h.row.1.1.T; have eN := h.row.1.1.N
  have base := h.row.2.1
  have fr := h.plan.2.2.1
  have op : glaze_helped.rows.Plan.is_open g.plan = ok K.free := by
    unfold glaze_helped.rows.Plan.is_open
    rw [base]
    split
    · rename_i c
      have : Γ.row.T < Γ.row.N := by scalar_tac
      congr 1; rw [Bool.eq_iff_iff, fr]; simp [this]
    · rename_i c
      have : ¬ Γ.row.T < Γ.row.N := by scalar_tac
      congr 1; symm; rw [← Bool.not_eq_true, fr]; simp [this]
  have pick : (if K.free = true then glaze_helped.rows.Plan.all g.plan else ok w) ⦃ s =>
      ∀ i, s.val.testBit i ↔ if K.free then i < Γ.row.N else i ∈ K.signers ⦄ := by
    split
    · unfold glaze_helped.rows.Plan.all
      rw [base]
      step with shl_one g.d.row.n (by omega) as ⟨a, ha⟩
      have : 1 ≤ a.val := ha ▸ Nat.one_le_two_pow
      step as ⟨s, hs⟩
      rw [hs, ha, eN]; simp
    · exact (spec_ok _).2 hw
  unfold glaze_helped.rows.Plan.approving
  rw [op, bind_tc_ok]
  step with pick as ⟨s, hs⟩
  simp only [lift, bind_tc_ok]
  have sub : V &&& ~~~s = 0#u64 ↔ ∀ i, V.val.testBit i → s.val.testBit i := by
    have bits : ∀ i, (V &&& ~~~s).val.testBit i = (V.val.testBit i && (decide (i < 64) && !s.val.testBit i)) := fun i => by
      show (V.bv &&& ~~~s.bv).getLsbD i = (V.bv.getLsbD i && (decide (i < 64) && !s.bv.getLsbD i))
      rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
    constructor
    · intro e i hi
      have := bits i
      have lt : i < 64 := by
        by_contra c
        rw [Nat.testBit_lt_two_pow ((show V.val < 2 ^ 64 from V.bv.isLt).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hi
        cases hi
      rw [e] at this
      simpa [hi, lt] using this
    · intro e
      refine UScalar.eq_of_val_eq (Nat.eq_of_testBit_eq fun i => ?_)
      rw [bits]
      by_cases c : V.val.testBit i = true
      · simp [e i c]
      · simp [c]
  unfold Signer.Admits
  split
  · rename_i c
    unfold glaze_helped.rows.size
    step as ⟨n, hn⟩
    have : (UScalar.cast .Usize n).val = n.val := by simp
    simp only [decide_eq_true_eq, UScalar.eq_equiv, this, hn, h.plan.2.2.2]
    exact ⟨fun e => ⟨fun i hi => (hs i).1 (sub.1 c i hi), e⟩, fun e => e.2⟩
  · rename_i c
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    exact fun e => c (sub.2 fun i hi => (hs i).2 (e.1 i hi))
theorem own_turns_spec (ℓ : engine.Layout) : glaze_helped.names.turns g ℓ ⦃ n => n.val = min ℓ.blocks.val K.turns ⦄ := by
  unfold glaze_helped.names.turns
  step with plan_turns_spec h as ⟨n, hn⟩
  simp only [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default, core.cmp.Ord.min_body, core.cmp.impls.PartialOrdUsize.lt, liftFun2,
    bind_tc_ok]
  split <;> simp only [spec_ok] <;> scalar_tac
theorem roots_len_spec (hw : Words64) (ℓ : engine.Layout) (hb : ℓ.blocks.val = K.blocks) (hl : K.blocks < 2 ^ 16) (p : Place Γ) (x : Usize) (hx : x.val = p) :
    glaze_helped.names.roots_len g ℓ x ⦃ r => r.val = K.rootsLength p ∧ r.val < 2 ^ 30 ⦄ := by
  have m := hw.max
  obtain ⟨tp, tq, -⟩ := h.turns
  have kl := kappa_len_spec hw h.row.1
  have kb : (128 * (Relation.kappaSize + Γ.row.extra) + 7) / 8 ≤ 1120 := by have := Nm.row_small h.row.1; rw [Relation.kappaSize]; omega
  have e0 : (Refine.Pingo.Signer.kappaWidths Γ).sum = 128 * (Relation.kappaSize + Γ.row.extra) := by
    rw [Refine.Pingo.Signer.kappaWidths, List.sum_replicate, smul_eq_mul]
  rw [Signer.rootsLength, e0]
  generalize (128 * (Relation.kappaSize + Γ.row.extra) + 7) / 8 = κ at *
  have cnt : ∀ k, ((List.range (k + 1)).filter (K.Active · p)).length =
      ((List.range k).filter (K.Active · p)).length + if K.Active k p then 1 else 0 := fun k => by
    rw [List.range_succ, List.filter_append, List.length_append]; by_cases c : K.Active k p <;> simp [c]
  have le : ∀ k, ((List.range k).filter (K.Active · p)).length ≤ k := fun k => (List.length_filter_le _ _).trans (by simp)
  unfold glaze_helped.names.roots_len
  step with own_turns_spec h ℓ as ⟨n, hn⟩
  refine spec_bind (Pₘ := fun o => o.1 = g ∧ o.2.val = κ * ((List.range n.val).filter (K.Active · p)).length) ?_ ?_
  · unfold glaze_helped.names.roots_len_loop0
    refine index_loop _ (fun k (o : glaze_helped.key.Group × Usize) => o.1 = g ∧ o.2.val = κ * ((List.range k).filter (K.Active · p)).length)
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨g', o⟩ hi e ⟨rfl, ho⟩
      dsimp only at ho
      simp only [glaze_helped.names.roots_len_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      step with group_slot_spec h i p x hx as ⟨s, s1, _⟩
      have : o.val ≤ 1120 * 17 := ho ▸ Nat.mul_le_mul kb ((le _).trans (by omega))
      refine spec_bind (Pₘ := fun y => y.1 = g' ∧ y.2.val = if K.Active i.val p then κ else 0) ?_ ?_
      · by_cases c : K.Active i.val p
        · rw [if_pos c]; cases s
          · exact absurd (s1.2 c) (by simp)
          · exact spec_bind kl fun y hy => (spec_ok _).2 ⟨rfl, hy⟩
        · rw [if_neg c]; cases s
          exacts [(spec_ok _).2 ⟨rfl, rfl⟩, absurd (s1.1 rfl) c]
      · rintro ⟨_, y⟩ ⟨rfl, hy⟩
        dsimp only at hy
        have : y.val ≤ 1120 := by rw [hy]; split <;> omega
        simp only [uncurry_apply_pair]
        step as ⟨z, hz⟩
        refine ⟨_, rfl, rfl, ?_⟩
        rw [hz, ho, hy, cnt, Nat.mul_add]; split <;> simp
    · rintro it it' ⟨g', o⟩ e ho
      simpa [glaze_helped.names.roots_len_loop0.body, e] using ho
  · rintro ⟨_, o⟩ ⟨rfl, ho⟩
    dsimp only at ho
    have bo : o.val ≤ 1120 * 17 := ho ▸ Nat.mul_le_mul kb ((le _).trans (by omega))
    rw [← hb, ← hn, ← ho]
    simp only [uncurry_apply_pair]
    unfold glaze_helped.names.roots_len_loop1
    refine index_loop _ (fun k y => y.val = o.val + 64 * ((List.range k).filter (K.Active · p)).length) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' y hi e hy
      simp only [glaze_helped.names.roots_len_loop1.body, e, bind_tc_ok]
      step with group_slot_spec h i p x hx as ⟨s, s1, _⟩
      have := le i.val
      refine spec_bind (Pₘ := fun z => z.val = if K.Active i.val p then 64 else 0) ?_ fun z hz => ?_
      · by_cases c : K.Active i.val p
        · rw [if_pos c]; cases s
          exacts [absurd (s1.2 c) (by simp), (spec_ok _).2 rfl]
        · rw [if_neg c]; cases s
          exacts [(spec_ok _).2 rfl, absurd (s1.1 rfl) c]
      · have : z.val ≤ 64 := by rw [hz]; split <;> omega
        step as ⟨w, hw'⟩
        refine ⟨w, rfl, ?_⟩
        rw [hw', hy, hz, cnt]; split <;> omega
    · intro it it' y e hy
      have := le ℓ.blocks.val
      simp only [glaze_helped.names.roots_len_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, hy, by omega⟩
omit h

/-! ## Sets and names -/

theorem all_spec (l : Slice Usize) (hl : ∀ x ∈ l.val, x.val < 64) : glaze_helped.names.all l ⦃ w => ∀ i, w.val.testBit i ↔ i ∈ nats l.val ⦄ := by
  unfold glaze_helped.names.all glaze_helped.names.all_loop
  refine index_loop _ (fun k (w : U64) => ∀ i, w.val.testBit i ↔ i ∈ nats (l.val.take k)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro i it it' w hi e hv
    have hi : i.val < l.val.length := by simpa using hi
    simp only [glaze_helped.names.all_loop.body, e, bind_tc_ok, lift]
    step as ⟨x, hx⟩
    step with shl_one x (hl x (hx ▸ List.getElem_mem _)) as ⟨y, hy⟩
    refine ⟨_, rfl, fun j => ?_⟩
    rw [UScalar.val_or, Nat.testBit_or, hy, Nat.testBit_two_pow, List.take_succ_eq_append_getElem hi, nats_append, ← hx]
    rw [Bool.or_eq_true, hv, List.mem_append, decide_eq_true_eq]
    exact or_congr Iff.rfl ⟨fun e => e ▸ List.mem_singleton_self _, fun e => (List.mem_singleton.1 e).symm⟩
  · intro it it' w e hv
    simp only [glaze_helped.names.all_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using hv⟩
theorem group_spec (order places : Slice Usize) (ho : ∀ x ∈ order.val, x.val < 64) (hp : ∀ x ∈ places.val, x.val < order.length) :
    glaze_helped.names.group order places ⦃ w => ∀ i, w.val.testBit i ↔ ∃ x ∈ places.val, (order.val[x.val]!).val = i ⦄ := by
  unfold glaze_helped.names.group glaze_helped.names.group_loop
  refine index_loop _ (fun k (w : U64) => ∀ i, w.val.testBit i ↔ ∃ x ∈ places.val.take k, (order.val[x.val]!).val = i) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' w hi e hv
    have hi : i.val < places.val.length := by simpa using hi
    simp only [glaze_helped.names.group_loop.body, e, bind_tc_ok, lift]
    step as ⟨x, hx⟩
    have lx : x.val < order.val.length := hp x (hx ▸ List.getElem_mem _)
    step as ⟨u, hu⟩
    step with shl_one u (ho u (hu ▸ List.getElem_mem _)) as ⟨y, hy⟩
    refine ⟨_, rfl, fun j => ?_⟩
    rw [UScalar.val_or, Nat.testBit_or, hy, Nat.testBit_two_pow, List.take_succ_eq_append_getElem hi, ← hx, Bool.or_eq_true, hv]
    simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, decide_eq_true_eq]
    rw [getElem!_pos order.val x.val lx, hu]
  · intro it it' w e hv
    simp only [glaze_helped.names.group_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using hv⟩
theorem place_spec (order : Slice Usize) (ho : nats order.val = List.ofFn K.party) (i : Party Γ) (x : Usize) (hx : x.val = i) :
    glaze_helped.names.place order x ⦃ o => o.map (·.val) = ((List.finRange _).find? fun p => K.S p = i).map (·.val) ⦄ := by
  obtain ⟨len, get⟩ := get_of_map ho
  unfold glaze_helped.names.place glaze_helped.names.place_loop
  refine index_loop _ (fun k (o : Option Usize) => ∀ p : Place Γ, (o.map (·.val) = some p.val ↔ K.S p = i ∧ p.val < k) ∧ ∀ y ∈ o, y.val < k)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' o hk e hv
    have hk : k.val < order.val.length := by simpa using hk
    simp only [glaze_helped.names.place_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, hu⟩
    have eu : u.val = (K.S ⟨k.val, len ▸ hk⟩).val := by rw [hu]; exact get ⟨k.val, len ▸ hk⟩ hk
    split
    · rename_i c
      have es : K.S ⟨k.val, len ▸ hk⟩ = i := Fin.ext (by rw [← eu, c, hx])
      refine (spec_ok _).2 ⟨_, rfl, fun p => ⟨⟨fun e => ?_, fun e => ?_⟩, by simp⟩⟩
      · have e : k.val = p.val := by simpa using e
        exact ⟨by rw [← es]; congr 1; exact Fin.ext e.symm, by omega⟩
      · have := K.S.injective (e.1.trans es.symm)
        simp [this]
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, fun p => ⟨(hv p).1.trans ⟨fun e => ⟨e.1, by omega⟩, fun e => ⟨e.1, ?_⟩⟩,
        fun y hy => ((hv p).2 y hy).trans (by omega)⟩⟩
      refine lt_of_le_of_ne (by omega) fun q => c (UScalar.eq_of_val_eq ?_)
      rw [eu, hx, ← e.1]; congr 2; exact Fin.ext q.symm
  · intro it it' o e hv
    simp only [glaze_helped.names.place_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    have lk : (Slice.len order).val = Γ.row.T := by simpa using len
    rw [lk] at hv
    rcases f : (List.finRange _).find? fun p => decide (K.S p = i) with _ | p
    · rcases o with _ | y
      · rfl
      · have lt := (hv K.j).2 y rfl
        have := List.find?_eq_none.1 f ⟨y.val, lt⟩ (List.mem_finRange _)
        exact absurd ((hv ⟨y.val, lt⟩).1.1 rfl).1 (by simpa using this)
    · exact (hv p).1.2 ⟨by simpa using List.find?_some f, p.2⟩
theorem read_group_reads {r s} (h : Left r s) : Reading (fun a b => a.val = b) (glaze_helped.names.read_group r) r (number <$> take 8) s := by
  unfold glaze_helped.names.read_group Reading
  rw [run_map]
  refine (array_reads h 8#usize).map (fun u r' v s' b1 b2 b3 _ => ?_) fun e r' b1 => ?_
  · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, spec_ok]
    exact ⟨b1, by rw [u64_from_le, b2], b3⟩
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨b1, trivial⟩
theorem own_request_spec (hw : Words64) (set active : Slice Usize) (ℓ : engine.Layout) (h1 : set.length < 2 ^ 32) (h2 : active.length < 2 ^ 32) :
    glaze_helped.names.request set ℓ active ⦃ r =>
      bytes r.val = Refine.Pingo.request (nats set.val) ℓ.blocks.val ℓ.attempts.val ++ (nats active.val).flatMap two ⦄ := by
  unfold glaze_helped.names.request glaze_helped.names.request_loop
  step with request_spec hw set ℓ h1 as ⟨v, hv⟩
  have lv : v.length < 2 ^ 60 := by
    have := congrArg List.length hv
    rw [bytes_length, Refine.Pingo.request, List.length_append, List.length_append, Nm.flat_length _ 2 Nm.two_length, Nm.two_length,
      Nm.two_length, nats_length] at this
    have : set.val.length < 2 ^ 32 := h1
    show v.val.length < _; omega
  refine spec_mono (Nm.append_loop hw active.val (fun a => two a.val) 2 (fun _ => Nm.two_length _) (by omega) _ _ v (by simp) h2 lv ?_ ?_) ?_
  · intro i it it' v h e hl
    simp only [glaze_helped.names.request_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    exact ⟨c, rfl, by rw [hc, bytes_append, to_slice_val, hb, ha]⟩
  · intro it it' v e
    simp [glaze_helped.names.request_loop.body, e]
  · intro r hr
    rw [hr, hv, nats, nats, List.flatMap_map]
theorem own_content_spec (hw : Words64) (tr mu sum : Digest) (b : Usize) (V : U64) (cms : Slice U8) (hc : Short cms) :
    glaze_helped.names.content tr b mu V cms sum ⦃ r =>
      bytes r.val = content (bytes tr.val) b.val (bytes mu.val) V.val (bytes cms.val) (bytes sum.val) ⦄ := by
  have n : Named (Rust.toStr "pingo/helped-content") "pingo/helped-content" :=
    ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
  unfold glaze_helped.names.content
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  refine spec_mono (digest_spec (laws hw) n _ (by simp; scalar_tac)) fun r hr => ?_
  simpa [parts, content, ha, u64_to_le] using hr
theorem approval_spec (hw : Words64) (pair) (kid mu : Digest) (a b : Usize) : glaze_helped.names.approval pair kid mu a b ⦃ r =>
    bytes r.val = approvalKey (bytes pair.val) (bytes kid.val) (bytes mu.val) a.val b.val ⦄ := by
  have n : Named (Rust.toStr "pingo/helped-approval") "pingo/helped-approval" :=
    ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
  unfold glaze_helped.names.approval
  simp only [lift, bind_tc_ok]
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  refine spec_mono (bytes_spec (laws hw) _ n _ (by simp)) fun r hr => ?_
  simpa [parts, approvalKey, hx, hy] using hr
theorem mu_spec' (tr : Digest) (ctx msg : Slice U8) : mldsa.hash.mu tr ctx msg ⦃ r =>
    r.map (bytes ·.val) = muOf (bytes tr.val) (bytes ctx.val) (bytes msg.val) ⦄ := by
  refine spec_mono (Mldsa.mu_spec tr ctx msg) ?_
  rintro (_ | mu) ⟨h1, h2⟩
  · rw [muOf, if_neg (by simpa using h1)]; rfl
  · rw [muOf, if_pos (by simpa using h1), Option.map_some, h2 mu rfl]; simp [format, Fips204.integerToBytes]
theorem party_spec {key : glaze_helped.key.Key} (hk : IsKey key K) : glaze_helped.key.Key.party key ⦃ y => y.val = K.party K.j ⦄ := by
  obtain ⟨len, get⟩ := get_of_map hk.set.2.2.1
  have := K.j.2
  have pl := hk.set.2.2.2
  unfold glaze_helped.key.Key.party
  step as ⟨y, hy⟩
  rw [hy, ← get K.j (by omega)]; simp [pl]

end Refine.PingoHelped
