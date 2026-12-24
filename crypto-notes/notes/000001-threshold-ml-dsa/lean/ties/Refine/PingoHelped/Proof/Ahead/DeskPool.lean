import Refine.PingoHelped.Proof.Ahead.DeskBase
import Refine.PingoHelped.Proof.Ahead.PowersRelay
/-! # Helpers ahead: the coordinator's steps of a pool -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open glaze_helped.ahead.coordinator (Coordinator Committed Session)
variable {Γ : Family} {H : Holder Γ} {B : fold.Basis → Prop} {co : Coordinator} {D : Desk H.τ}

abbrev Goes (B : fold.Basis → Prop) (co : Coordinator) (H : Holder Γ) (c : Coordinator) (D : Desk H.τ) : Prop := IsDesk B c H D ∧ c.group = co.group
theorem same_ok {α : Type} {x : Result α} {a b : α} (e : x = ok a) (e' : x = ok b) : b = a := by
  have : x ⦃ c => c = a ⦄ := by rw [e]; exact (spec_ok _).2 rfl
  rw [e'] at this; simpa only [spec_ok] using this
variable (hw : Words64) (h : IsDesk B co H D) (x : Slice (alloc.vec.Vec U8))
include hw h

theorem named_did : Coordinator.named co x ⦃ Did Same (Goes B co H) (H.named (owned x.val)) D ⦄ := by
  have := h.facts; have big := hw.max
  unfold Coordinator.named
  step with lengths_spec as ⟨r, hr⟩
  rw [h.sizes.1.2.2.2.2.1] at hr
  subst hr
  split
  · rename_i c
    have l := counted_flat c
    simp only [branch_ok, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
    step with joined_spec x (by omega) as ⟨v, hv⟩
    have lr : co.request.val.length < 2 ^ 16 := by
      have := h.group.1.signers_length
      have a := input_length [] H.K.signers; have b := input_length [] H.K.active
      simp only [input, List.nil_append, List.length_nil] at a b
      rw [← bytes_length, h.group.2.2.2]
      simp only [request, List.length_append, two_length, List.length_singleton]; omega
    step with pool_spec (laws hw) co.group.val.kid co.request.deref v.deref (by simp at lr ⊢; omega)
      (by rw [← hv] at l; simp at l ⊢; omega) as ⟨a, ha⟩
    obtain ⟨ℓ, e, -⟩ := spec_imp_exists (sizes_spec hw h.row h.sizes.1).2.2.2.2.2.1
    rw [deref_val, deref_val, hv, h.group.2.2.2, h.group.1.names.1] at ha
    simp only [e, bind_tc_ok, glaze_helped.pingo.engine.Relay.new, spec_ok]
    rw [Did, Holder.named, Q.must_bind, if_pos c, Q.modify_bind, Q.run_pure]
    exact ⟨hv, ⟨h.group, h.sizes, ⟨ha, h.names.2⟩, ⟨h.engines.1, h.engines.2.1, h.engines.2.2.1, h.engines.2.2.2.1, fun ℓ' e' => by
      cases same_ok e e'; exact .some ⟨rfl, rfl, rfl, ha, le_rfl, rfl, .nil⟩⟩, h.sums, h.kept⟩, rfl⟩
  · rename_i c
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact Did.err (by rw [Holder.named, Q.must_bind, if_neg c]) ⟨h, rfl⟩
omit h in
theorem heads_spec (n : Usize) (hx : ∀ v ∈ x.val, n.val ≤ v.val.length) : coordinator.heads x n ⦃ r => owned r.val = (owned x.val).map (·.take n.val) ⦄ := by
  have big : x.val.length ≤ Usize.max := x.property
  unfold coordinator.heads coordinator.heads_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U8)) => owned o.val = ((owned x.val).take k).map (·.take n.val)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < x.val.length := by simpa using hi
    have lo : o.val.length = i.val := by simpa [hi.le] using congrArg List.length ho
    simp only [coordinator.heads_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, hv⟩
    have := hx v (hv ▸ List.getElem_mem _)
    step as ⟨s, hs, _⟩
    step as ⟨u, hu⟩
    step as ⟨o', ho'⟩
    exact ⟨_, rfl, by rw [ho', owned_snoc, ho, owned_take _ _ hi, hu, hs, ← hv]; simp [bytes, List.slice]⟩
  · intro it it' o e ho
    simp only [coordinator.heads_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at ho⟩
omit hw h x in
theorem relayed_short {n m R y R'} (e : (relayed Γ n m).run.run R = (.ok y, R')) {k} (hm : ∀ v ∈ m, v.length ≤ k) (hT' : 0 < Γ.row.T) :
    y.elim (fun a => a.length ≤ k) fun a => a.1.length = Γ.row.T ∧ ∀ v ∈ a.1, v.length ≤ 32 := by
  have short (k : ℕ) (l : List Bytes) (a : Bytes) : (l.foldl (List.zipWith (· ^^^ ·)) a).length ≤ a.length := by
    induction l generalizing a with
    | nil => exact le_rfl
    | cons b l ih => exact (ih _).trans (by simp)
  unfold relayed at e
  rw [Q.get_bind, Q.must_bind, Q.must_bind] at e
  by_cases a : m.length = Γ.row.T ∧ R.round ≤ 25 + Engine.levels (Rig.batch Γ n) + 2
  swap
  · rw [if_neg a] at e; cases e
  rw [if_pos a] at e
  generalize (if R.round = 25 + Engine.levels (Rig.batch Γ n) + 2 then 256 * (Γ.row.T - 1) else Rig.width Γ n R.round) = w at e
  by_cases b : ∀ x ∈ m, x.length = (w + 7) / 8 ∧ number x < 2 ^ w
  swap
  · rw [if_neg b] at e; cases e
  rw [if_pos b] at e
  split_ifs at e <;> cases e
  · refine ⟨by simp, fun v hv => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
    exact (short 0 _ _).trans (by simp)
  all_goals
    obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos (a.1 ▸ hT')
    have := hm v hv
    refine (short 0 _ _).trans ?_
    rw [(b v hv).1] at this; simpa using this
/-- The part of the coins in a joint round. -/
def coinsPart (H : Holder Γ) (m : List Bytes) (n : ℕ) (D : Desk H.τ) (R : Relayed) : Q (Desk H.τ) (List Bytes) :=
  if n = 0 then pure (.replicate Γ.row.T []) else do
    let (y, R) := (relayed Γ H.Z.count (m.map (·.take n))).run.run R
    set { D with relay := some R }
    match ← liftExcept y with
    | .inl x => pure (.replicate Γ.row.T x)
    | .inr x => do set { D with relay := some R, coins := x.2.1, digest := x.2.2 }; pure x.1
theorem coins_round_did {R} (hR : D.relay = some R) (n : Usize) (hn : n.val < 2 ^ 30) (hx : ∀ v ∈ x.val, n.val ≤ v.val.length) :
    Coordinator.coins_round co x n ⦃ Did (fun a b => owned a.val = b ∧ b.length = Γ.row.T ∧ ∀ v ∈ b, v.length < 2 ^ 30)
      (fun c D' => IsDesk B c H D' ∧ c.group = co.group ∧ c.z = co.z ∧ c.round = co.round ∧ D'.round = D.round) (coinsPart H (owned x.val) n.val D R) D ⦄ := by
  have f := h.facts; have ht := h.sizes.1.2.2.2.2.1
  obtain ⟨ℓ, e, l1, l2⟩ := spec_imp_exists (sizes_spec hw h.row h.sizes.1).2.2.2.2.2.1
  have fine := h.sizes.1.2.2.2.2.2.2
  have rel := h.engines.2.2.2.2 ℓ e
  have copies (v : alloc.vec.Vec U8) : alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8) v co.z.holders ⦃ r => owned r.val = .replicate Γ.row.T (bytes v.val) ⦄ :=
    spec_mono (alloc.vec.from_elem_spec _ v _ (vec_clone v)) fun r hr => by rw [hr.1, ht]; simp [owned]
  unfold Coordinator.coins_round coinsPart Did
  split
  · rw [if_pos (by scalar_tac)]
    step with copies as ⟨v, hv⟩
    exact ⟨⟨hv, by simp, by simp⟩, h, rfl⟩
  rw [if_neg (by scalar_tac)]
  rw [hR] at rel
  rcases er : co.relay with _ | r <;> rw [er] at rel <;> cases rel
  rename_i rel
  simp only [core.option.Option.take, uncurry_apply_pair]
  step with heads_spec hw x n hx as ⟨v, hv⟩
  refine spec_bind (round_did hw h.row (n := H.Z.count) (by rw [l1, l2]; rfl) ⟨fine.2.2.2.2.1, fine.2.2.2.2.2⟩ rel v.deref) ?_
  rintro ⟨y, r'⟩ ⟨q1, q2⟩
  rw [deref_val, hv] at q1 q2
  have nx (c : engine.Coins) (L G) (h1 : nats c.masked.val = L) (h2 : bytes c.digest.val = G) (h3 : L = D.coins ∨ L.length = H.Z.count) {R'} (q : IsRelay co.group.val ℓ r' R') :
      IsDesk B { co with relay := some r', coins := c } H { D with relay := some R', coins := L, digest := G } := by
    have pos := fine.2.2.2.2.1
    refine ⟨h.group, h.sizes, ⟨h.names.1, h.names.2.1, h.names.2.2.1, h2⟩, ⟨h1, h.engines.2.1, h.engines.2.2.1, h.engines.2.2.2.1, fun ℓ' e' => by
      cases same_ok e e'; exact .some q⟩, h.sums, ?_⟩
    rcases h3 with rfl | h3
    · exact h.kept
    · exact ⟨.inr h3, h.kept.2.1, fun _ k => by rw [show L = [] from k] at h3; exact pos.ne h3, fun k => ⟨h3, (h.kept.2.2.2 k).2⟩⟩
  rcases ey : (relayed Γ H.Z.count ((owned x.val).map (·.take n.val))).run.run R with ⟨a | a | a, R'⟩ <;> rw [ey] at q1 q2 <;> simp only [ey] <;>
    rcases y with (y | ⟨y, c⟩) | y <;> try exact q1.elim
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨q1, nx _ _ _ h.engines.1 h.names.2.2.2 (.inl rfl) q2, trivial, trivial, trivial, rfl⟩
  · have s := relayed_short (k := n.val) ey (by simp) (by omega)
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    step with copies as ⟨u, hu⟩
    exact ⟨⟨hu.trans (congrArg _ q1), List.length_replicate, fun v m => by rw [List.eq_of_mem_replicate m]; exact s.trans_lt hn⟩,
      nx _ _ _ h.engines.1 h.names.2.2.2 (.inl rfl) q2, rfl⟩
  · have s := relayed_short (k := n.val) ey (by simp) (by omega)
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, spec_ok]
    exact ⟨⟨q1.1, s.1, fun v m => (s.2 v m).trans_lt (by norm_num)⟩, nx _ _ _ q1.2.1 q1.2.2 (.inr (relayed_coins ey)) q2, trivial, trivial, trivial, rfl⟩
theorem powers_round_spec (n n' : Usize) (hn : n'.val ≠ 0 → D.round ≤ 32) (lx : x.length = Γ.row.T) (hx : ∀ v ∈ x.val, n.val ≤ v.val.length) (o : Slice (alloc.vec.Vec U8))
    (lo : o.val.length = Γ.row.T) (ho : ∀ v ∈ owned o.val, v.length < 2 ^ 30) : Coordinator.powers_round co x n n' o ⦃ r o' =>
      Res (fun _ y => owned o'.val = List.zipWith (· ++ ·) (owned o.val) y) r (if n'.val = 0 then .ok (.replicate Γ.row.T []) else
        relayPowers Γ.row.T H.Z.series D.round ((owned x.val).map (·.drop n.val))) ⦄ := by
  have f := h.facts; have big := hw.max
  obtain ⟨-, z2, -, -, z5, -, fine⟩ := h.sizes.1
  unfold Coordinator.powers_round
  split
  · rw [if_pos (by scalar_tac)]
    exact (spec_ok _).2 (List.ext_getElem (by simp [lo]) fun _ _ _ => by simp)
  have c : n'.val ≠ 0 := by scalar_tac
  rw [if_neg c]
  refine spec_bind (power_relay hw co.z.holders co.z.series co.round n (by omega) (z2 ▸ fine.1) (h.engines.2.1 ▸ hn c) x (z5 ▸ lx) hx) fun r hr => ?_
  rw [z5, z2, h.engines.2.1] at hr
  generalize relayPowers _ _ _ _ = w at hr ⊢
  rcases r with a | a <;> rcases w with b | y <;> try exact hr.elim
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; exact hr
  obtain ⟨rfl, la, ha⟩ := hr
  have la : a.val.length = Γ.row.T := by simpa using la
  simp only [branch_ok, bind_tc_ok]
  unfold Coordinator.powers_round_loop
  refine spec_bind (index_loop _ (fun k (u : Slice (alloc.vec.Vec U8)) => owned u.val = (owned o.val).mapIdx fun i y => if i < k then y ++ (owned a.val)[i]! else y)
    (fun u : Slice (alloc.vec.Vec U8) => owned u.val = List.zipWith (· ++ ·) (owned o.val) (owned a.val)) _ _ _ (by simp)
    (List.ext_getElem (by simp) fun _ _ _ => by simp) ?_ ?_) fun u hu => (spec_ok _).2 hu
  · intro i it it' u hi e hu
    have lu : u.val.length = Γ.row.T := by simpa [lo] using congrArg List.length hu
    simp only [Coordinator.powers_round_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, back, hv, hb⟩
    step as ⟨w, hw'⟩
    have ev : bytes v.val = (owned o.val)[i.val]'(by simp; omega) := by
      have := congrArg (·[i.val]?) hu; simpa [owned, hv, List.getElem?_eq_getElem (show i.val < u.val.length by omega),
        List.getElem?_eq_getElem (show i.val < o.val.length by omega)] using this
    have l1 : v.val.length < 2 ^ 30 := by rw [← bytes_length, ev]; exact ho _ (List.getElem_mem _)
    have l2 : w.val.length < 2 ^ 32 := by rw [← bytes_length]; exact ha _ (List.mem_map_of_mem (hw' ▸ List.getElem_mem _))
    step with extend_spec v w.deref (by simp; omega) as ⟨v', hv'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, Slice.set_val_eq, owned, List.map_set, ← owned, hu, hv', bytes_append, ev, deref_val]
    refine List.ext_getElem (by simp) fun j j1 j2 => ?_
    rw [List.getElem_set]
    split
    · subst j; simp [owned_get _ _ (show i.val < a.val.length by omega), hw', -List.getElem!_eq_getElem?_getD]
    · simp only [List.getElem_mapIdx]; congr 1; apply propext; omega
  · intro it it' u e hu
    simp only [Coordinator.powers_round_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, hu.trans (List.ext_getElem (by simp [lo, la]) fun j j1 j2 => ?_)⟩
    have : j < Γ.row.T := by simpa [lo] using j1
    have : j < (owned a.val).length := by simpa [la] using this
    simp [*]
omit hw h x in
theorem relays_eq (H : Holder Γ) (m : List Bytes) : H.relays m = (do
    let D : Desk H.τ ← get
    let R ← orFail .Refused D.relay
    must (D.round ≤ H.Z.rounds Γ) .Refused
    must (Counted m Γ.row.T ((H.Z.ofCoins Γ D.round).1 + (H.Z.ofPowers Γ D.round).1)) .Malformed
    let x ← coinsPart H m (H.Z.ofCoins Γ D.round).1 D R
    let y ← liftExcept (if (H.Z.ofPowers Γ D.round).1 = 0 then .ok (.replicate Γ.row.T []) else
      relayPowers Γ.row.T H.Z.series D.round (m.map (·.drop (H.Z.ofCoins Γ D.round).1)))
    modify fun D : Desk H.τ => { D with round := D.round + 1 }
    pure (List.zipWith (· ++ ·) x y, decide (D.round = H.Z.rounds Γ))) := by
  unfold Holder.relays coinsPart
  refine bind_congr fun D => bind_congr fun R => bind_congr fun _ => bind_congr fun _ => ?_
  by_cases a : (H.Z.ofCoins Γ D.round).1 = 0 <;> by_cases b : (H.Z.ofPowers Γ D.round).1 = 0 <;> simp only [a, b, if_true, if_false, bind_assoc] <;>
    first | rfl | (generalize (relayed Γ _ _).run.run R = w; obtain ⟨y, R⟩ := w; simp only [bind_assoc]; refine bind_congr fun _ => bind_congr fun y => ?_; cases y <;> simp only [bind_assoc] <;> rfl)
theorem engines_did : Coordinator.engines co x ⦃ Did (fun
    | .Engines a, b => owned a.val = b.1 ∧ b.2 = false
    | .Roots a, b => owned a.val = b.1 ∧ b.2 = true) (Goes B co H) (H.relays (owned x.val)) D ⦄ := by
  have f := h.facts; have big := hw.max
  obtain ⟨-, er, r1, r2, rel⟩ := h.engines
  obtain ⟨s1, s2⟩ := rounds_spec hw h.row h.sizes.1
  obtain ⟨ℓ, e, -⟩ := spec_imp_exists (sizes_spec hw h.row h.sizes.1).2.2.2.2.2.1
  have rel := rel ℓ e
  unfold Coordinator.engines Did
  rw [relays_eq]
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with s1 as ⟨last, hl, l64⟩
  rw [Q.get_bind, Q.orFail_bind]
  rcases e1 : co.relay with _ | r <;> rcases e2 : D.relay with _ | R <;> rw [e1, e2] at rel <;> cases rel
  · exact (spec_ok _).2 ⟨rfl, h, rfl⟩
  simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false, Option.elim_some, Q.must_bind]
  split
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 ⟨rfl, h, rfl⟩
  have c : D.round ≤ H.Z.rounds Γ := by scalar_tac
  rw [if_pos c]
  step with (s2 co.round (by omega)).1 as ⟨n, _, hn, n30⟩
  step with (s2 co.round (by omega)).2 as ⟨n', _, hn', n30'⟩
  rw [er] at hn hn'
  rw [← hn, ← hn']
  step as ⟨i, hi⟩
  step with lengths_spec as ⟨q, hq⟩
  rw [h.sizes.1.2.2.2.2.1, hi] at hq
  subst hq
  split
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; exact ⟨rfl, h, rfl⟩
  rename_i k
  have k' := (counted_iff ..).1 k
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (coins_round_did hw h x e2 n n30 fun v m => by rw [k'.2 v m]; omega) ?_
  rintro ⟨y, c1⟩ ⟨q1, q2, q3, q4, q5, q6⟩
  rw [Q.run_bind]
  generalize (coinsPart H (owned x.val) n.val D R).run.run D = w at q1 q2 q6 ⊢
  rcases y with y | y <;> rcases w with ⟨a | a, D1⟩ <;> try exact q1.elim
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]; exact ⟨q1, q2, q3⟩
  obtain ⟨rfl, g1, g2⟩ := q1
  dsimp only at q2 q3 q4 q5 q6
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, Q.lift_bind]
  refine spec_bind (powers_round_spec hw q2 x n n' (fun k => by
    rw [q6]; by_contra c; rw [Form.ofPowers, if_neg fun a => c a.2] at hn'; exact k (congrArg Prod.fst hn')) k'.1
    (fun v m => by rw [k'.2 v m]; omega) y.slice ((owned_length _).symm.trans g1) g2) ?_
  rintro ⟨z, o⟩ hz
  rw [q6] at hz
  generalize (if n'.val = 0 then Except.ok (List.replicate Γ.row.T []) else relayPowers _ _ _ _) = w at hz ⊢
  rcases z with z | z <;> rcases w with a | a <;> try exact hz.elim
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]; exact ⟨hz, q2, q3⟩
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step as ⟨i1, h1⟩
  have nx : IsDesk B { c1 with round := i1 } H { D1 with round := D1.round + 1 } :=
    ⟨q2.group, q2.sizes, q2.names, ⟨q2.engines.1, by rw [h1, q2.engines.2.1], Nat.succ_pos _, by dsimp only; omega, q2.engines.2.2.2.2⟩, q2.sums, q2.kept⟩
  split
  · exact (spec_ok _).2 ⟨⟨hz, decide_eq_true (by scalar_tac)⟩, nx, q3⟩
  · exact (spec_ok _).2 ⟨⟨hz, decide_eq_false (by scalar_tac)⟩, nx, q3⟩

end Refine.PingoHelped.Ahead
