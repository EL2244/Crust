import Refine.PingoHelped.Proof.Store.Turn
import Refine.Pingo.Proof.Store.Sets
/-! # The turns of a signer -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open Refine.Mldsa (Took)
open Refine.Pingo (branch_ok branch_err residual_err)
open Finset
namespace St
open Refine.Pingo.Sto
variable {Γ : Family}
theorem setOf_bit (l : List ℕ) (b : ℕ) : (setOf l).testBit b ↔ b ∈ l := by
  have : ∀ (l : List ℕ) G, (l.foldl (fun G p => G ||| 2 ^ p) G).testBit b ↔ G.testBit b ∨ b ∈ l := fun l => by
    induction l with
    | nil => simp
    | cons p l ih => intro G; rw [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, or_assoc, eq_comm (a := p)]
  simpa [setOf] using this l 0
theorem actives_card (h : Bounds Γ.row) (j : Place Γ) (n : ℕ) : #(Γ.actives n) = Γ.row.active := by
  have : Γ.actives n = univ.image (Γ.seat j n) := by ext p; simp [mem_actives j]
  rw [this, card_image_of_injective _ fun a a' e => ?_, card_fin]
  have := h.sizes.active; have := a.2; have := a'.2
  have e : (n % Γ.turns + a.val) % Γ.row.T = (n % Γ.turns + a'.val) % Γ.row.T := congrArg Fin.val e
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ e) (by omega) (by omega))
/-- The active set of a turn can be active. -/
theorem can_be {x : Plan} (hv : x.Valid) (hr : x.row = Γ.row) (h : Bounds Γ.row) {σ α} (ad : x.Admits σ α) (K : Signer Γ) (en : K.named = x.named)
    (ea : K.active = α) (n : ℕ) (hn : n < K.turns) : x.CanBeActive (word ((Γ.actives n).map K.S)) := by
  have bT := h.T; have := h.sizes.active
  by_cases nm : x.named = true
  · obtain rfl : n = 0 := by rw [Signer.turns, en, if_pos nm] at hn; omega
    have := ad.2.2.2.2.2.2
    rw [if_pos nm] at this
    convert this using 1
    refine Nat.eq_of_testBit_eq fun b => ?_
    rw [Bool.eq_iff_iff, setOf_bit, Refine.Pingo.Sd.testBit_word', ← ea, Signer.active, en, if_pos nm, List.mem_take_iff_getElem]
    simp only [mem_map, mem_actives K.j, List.length_ofFn, List.getElem_ofFn]
    have seat (a : Slot Γ) : (Γ.seat K.j 0 a).val = a := by
      have := a.2; simp only [Family.seat, Nat.zero_mod, zero_add]; exact Nat.mod_eq_of_lt (by omega)
    constructor
    · rintro ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, rfl⟩
      exact ⟨a.val, by have := a.2; omega, by unfold Refine.Pingo.Signer.party; congr 2; exact Fin.ext (seat a).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨_, ⟨⟨i, by omega⟩, rfl⟩, rfl⟩, by unfold Refine.Pingo.Signer.party; congr 2; exact Fin.ext (seat _)⟩
  · have k0 : x.line.kind = 0 := by by_contra c; exact nm (by simp [Plan.named, c])
    have l0 : x.lists.length = 0 := by rw [hv.small.lists.1, Line.count, if_pos k0]
    refine ⟨?_, ?_, fun m hm => by omega⟩
    · rw [Plan.all, hr, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt (Refine.Pingo.Sd.word_lt _)
    · rw [hr, ← actives_card h K.j n, ← card_map K.S]; exact pop_word (by omega) _

/-- The state of turn n. -/
def Turned (k : Keyed) (K : Signer Γ) (n : ℕ) (o : Option key.Turn) : Prop := let A := word ((Γ.actives n).map K.S)
  if Γ.Active n K.j then ∃ κ t, k.kappa A = .ok κ ∧ o = some t ∧ IsTurn k A t κ else o = none

theorem turns_of_runs (hw : Words64) {s y k} (st : IsStore s y k) (ho : k.x.line ∈ online) (K : Signer Γ) (hg : IsGroup s.group.val K)
    (hj : (K.S K.j).val = k.i) (cb : ∀ n < K.turns, k.x.CanBeActive (word ((Γ.actives n).map K.S))) (order : Slice Usize)
    (hs : nats order.val = List.ofFn K.party) (me : Usize) (hm : me.val = K.j) :
    Runs (key.Store.turns_of s order me) (if k.Ends then some () else none) fun r _ => match r with
      | .Ok v => k.Good ∧ v.val.length = K.turns ∧ ∀ n < K.turns, Turned k K n v.val[n]!
      | .Err e => e = .Own ∧ ¬ (k.Good ∧ ∀ n < K.turns, Γ.Active n K.j → (k.kappa (word ((Γ.actives n).map K.S))).isOk) := by
  obtain ⟨⟨rc, sid, salt, kid⟩, ⟨pi, iN⟩, sd, -⟩ := st
  obtain ⟨lo, at'⟩ := at_set (S := K.S) order hs
  have tl := hg.turns; have fc := hg.facts
  let A (n : ℕ) := word ((Γ.actives n).map K.S)
  let L (n : ℕ) := ((List.range n).filter (Γ.Active · K.j)).map A
  have Ls (n : ℕ) : L (n + 1) = L n ++ if Γ.Active n K.j then [A n] else [] := by
    simp only [L, List.range_succ, List.filter_append, List.map_append]; split <;> simp [*]
  have slot (n : Usize) (hn : n.val < K.turns) : key.Group.slot s.group.val n me ⦃ o => (core.option.Option.is_some o = true ↔ Γ.Active n.val K.j) ⦄ :=
    spec_mono (group_slot_spec hg n K.j me hm) fun o q => by
      have := q.1; rw [Signer.Active, turn_of_lt hn] at this; rw [← this]; cases o <;> simp
  unfold key.Store.turns_of
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine Runs.step ?_; step with plan_turns_spec hg as ⟨t, et⟩
  have own : key.Store.turns_of_loop0 ⟨0#usize, t⟩ order me s.group (.new _) ⦃ v => nats v.val = L K.turns ⦄ := by
    unfold key.Store.turns_of_loop0
    refine index_loop _ (fun n (v : alloc.vec.Vec U64) => nats v.val = L n ∧ v.val.length ≤ n) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · rintro n it it' v hn e ⟨q1, q2⟩
      have hn' : n.val < K.turns := et ▸ hn
      simp only [key.Store.turns_of_loop0.body, e, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair]
      step with slot n hn' as ⟨o, eo⟩
      by_cases on : Γ.Active n.val K.j
      · erw [if_pos (eo.2 on)]
        step with group_actives_spec hg n as ⟨a, ea⟩
        have ma (x : Usize) : x ∈ a.val ↔ ∃ c, (K.seat n.val c).val = x.val := by
          rw [← List.mem_map_of_injective (f := fun x : Usize => x.val) fun _ _ q => UScalar.eq_of_val_eq q]
          exact (show x.val ∈ nats a.val ↔ _ by rw [ea, List.mem_ofFn])
        step with group_spec order a.deref (fun x hx => by
            obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hx
            have := at' ⟨p, lo ▸ hp⟩; rw [getElem!_pos order.val p hp] at this
            have := hg.party_lt ⟨p, lo ▸ hp⟩; unfold Refine.Pingo.Signer.party at this; omega)
          (fun x hx => by obtain ⟨c, q⟩ := (ma x).1 (by rwa [deref_val] at hx); have := (K.seat n.val c).2; simp; omega) as ⟨w, ew⟩
        have vw : w.val = A n.val := Nat.eq_of_testBit_eq fun b => by
          rw [Bool.eq_iff_iff, ew, Refine.Pingo.Sd.testBit_word', deref_val]
          simp only [mem_map, mem_actives K.j]
          constructor
          · rintro ⟨x, hx, rfl⟩
            obtain ⟨c, q⟩ := (ma x).1 hx
            rw [Signer.seat, turn_of_lt hn'] at q
            exact ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, by rw [← q, at']⟩
          · rintro ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, rfl⟩
            obtain ⟨x, hx, q⟩ := List.mem_map.1 (show (K.seat n.val c).val ∈ nats a.val by rw [ea, List.mem_ofFn]; exact ⟨c, rfl⟩)
            rw [Signer.seat, turn_of_lt hn'] at q
            exact ⟨x, hx, by rw [show x.val = _ from q, at']⟩
        step as ⟨v', ev⟩
        exact ⟨_, rfl, by rw [Ls, if_pos on, ev, ← q1]; simp [nats, vw], by simp [ev]; omega⟩
      · erw [if_neg (mt eo.1 on)]
        exact (spec_ok _).2 ⟨_, rfl, by rw [Ls, if_neg on, List.append_nil, q1], by omega⟩
    · rintro it it' v e q
      simp only [key.Store.turns_of_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, et ▸ q.1⟩
  refine Runs.step (spec_mono own fun v hv => ?_)
  have pre (n : ℕ) (hn : n ≤ K.turns) : L n <+: L K.turns := by
    have : List.range n <+: List.range K.turns := by rw [← min_eq_left hn, ← List.take_range]; exact List.take_prefix ..
    exact (this.filter _).map _
  have run := draw_runs hw rc.plan.1 rc.plan.2 ho rc.draws.2 (h := ⟨s.group.val.sid, s.group.val.salt, s.held.deref, s.seeds.deref⟩)
    ⟨rc.names.1.trans sid.symm, rc.names.2.1.trans salt.symm, by simpa only [Seeded, deref_val] using sd⟩ s.party pi iN v.deref (by
      rw [deref_val, hv]
      intro B hB
      obtain ⟨n, q, rfl⟩ := List.mem_map.1 hB
      obtain ⟨q1, q2⟩ := List.mem_filter.1 q
      exact ⟨cb n (List.mem_range.1 q1), hj ▸ (team_bit K.S K.j n).2 (by simpa using q2)⟩)
  rw [← Option.map_id_apply (x := if k.Ends then some () else none)]
  refine Runs.map run ?_
  rintro _ - - ⟨d, rfl, g1, g2, g3⟩
  simp only [Refine.Pingo.branch_ok, bind_tc_ok]
  split
  swap; · exact (spec_ok _).2 ⟨rfl, fun q => ‹¬ _› (g1.2 q.1)⟩
  have gd := g1.1 ‹_›
  obtain ⟨hsh, -⟩ := g3 gd
  have ls : d.shares.val.length = (L K.turns).length := by rw [← hv]; simpa [nats, deref_val] using g2
  rw [deref_val, hv] at hsh
  step with plan_turns_spec hg as ⟨t1, _⟩
  step with plan_turns_spec hg as ⟨t', et'⟩
  unfold key.Store.turns_of_loop1
  refine span_loop stepsSize _ (fun n (y : alloc.vec.Vec (Option key.Turn) × Usize) => y.1.val.length = n ∧ y.2.val = (L n).length ∧
    ∀ m < n, Turned k K m y.1.val[m]!) _ _ _ _ ⟨rfl, rfl, nofun⟩ ?_ ?_
  · rintro n it it' ⟨v, nx⟩ - hn e ⟨q1, q2, q3⟩
    have hn' : n.val < K.turns := et' ▸ hn
    dsimp only at q1 q2 q3
    simp only [key.Store.turns_of_loop1.body, e, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      alloc.vec.Vec.index_slice_index, uncurry_apply_pair]
    have push (o) (ho : Turned k K n.val o) (v' : alloc.vec.Vec (Option key.Turn)) (ev : v'.val = v.val ++ [o]) :
        v'.val.length = n.val + 1 ∧ ∀ m < n.val + 1, Turned k K m v'.val[m]! := by
      refine ⟨by simp [ev, q1], fun m hm => ?_⟩
      rw [ev]
      by_cases c : m = n.val
      · subst c; rw [getElem!_pos _ _ (by simp [q1]), List.getElem_append_right (by omega)]; simpa [q1] using ho
      · rw [getElem!_pos (v.val ++ _) m (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos v.val m (by omega)]; exact q3 m (by omega)
    step with slot n hn' as ⟨o, eo⟩
    by_cases on : Γ.Active n.val K.j
    · erw [if_pos (eo.2 on)]
      have p := pre (n.val + 1) hn'
      rw [Ls, if_pos on] at p
      have lt : nx.val < (L K.turns).length := by have := p.length_le; rw [List.length_append, List.length_singleton] at this; omega
      have eA : (L K.turns)[nx.val] = A n.val := by rw [← p.getElem (by simp [q2]), List.getElem_append_right (by omega)]; simp
      obtain ⟨z, ez, hz⟩ := spec_imp_exists (show d.shares.index_usize nx ⦃ z => d.shares.val[nx.val]? = some z ⦄ by
        step as ⟨z, hz⟩; rw [hz, List.getElem?_eq_getElem])
      obtain ⟨s1, s2, s3⟩ := hsh _ z _ hz (by rw [List.getElem?_eq_getElem lt, eA])
      obtain ⟨⟨z1, z2⟩⟩ := z
      simp only [ez, bind_tc_ok, uncurry_apply_pair]
      step with turn_spec hw k _ rc.plan.1 rc.plan.2 ho (A n.val) z1.deref z2.deref (by rwa [deref_val]) (by rwa [deref_val]) s3 as ⟨r, hr⟩
      rcases c : k.kappa (A n.val) with _ | κ <;> rw [c] at hr
      · subst hr
        simp only [branch_err, residual_err, bind_tc_ok]
        exact (spec_ok _).2 (.inr ⟨_, rfl, rfl, fun q => by have := q.2 _ hn' on; rw [c] at this; cases this⟩)
      · obtain ⟨u, rfl, hu⟩ := hr
        simp only [branch_ok, bind_tc_ok]
        step as ⟨v', ev⟩
        have : (L K.turns).length ≤ Usize.max := by rw [← ls]; scalar_tac
        step as ⟨nx', en⟩
        have := push _ (by simp only [Turned, if_pos on]; exact ⟨κ, u, c, rfl, hu⟩) v' ev
        exact .inl ⟨_, rfl, this.1, by rw [Ls, if_pos on]; simp [en, q2], this.2⟩
    · erw [if_neg (mt eo.1 on)]
      have off := on
      step as ⟨v', ev⟩
      have := push _ (by simp only [Turned, if_neg off]) v' ev
      exact .inl ⟨_, rfl, this.1, by rw [Ls, if_neg off, List.append_nil]; exact q2, this.2⟩
  · rintro it it' ⟨v, nx⟩ e ⟨q1, -, q3⟩
    simp only [key.Store.turns_of_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, gd, by simpa [et'] using q1, by simpa [et'] using q3⟩

end St

end Refine.PingoHelped
