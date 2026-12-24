import Refine.PingoHelped.Proof.Desk.Base
import Refine.PingoHelped.Proof.Desk.RelayLoops
/-! # The coordinator's part of the engine -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open glaze_helped.coordinator (Coordinator After)
open glaze_helped.pingo.engine.Relay.impl (round_loop0)
open Refine.Pingo.Eng (bitAt IsBits fits_spec masked_spec)
open Rl
variable {Γ : Family}

def RelayDid : glaze_helped.pingo.engine.Replies → Bytes ⊕ List Bytes × List ℕ × Bytes → Prop
  | .All a, .inl b => bytes a.val = b
  | .Last a c, .inr b => owned a.val = b.1 ∧ nats c.masked.val = b.2.1 ∧ bytes c.digest.val = b.2.2
  | _, _ => False

theorem coins_of (v : alloc.vec.Vec (alloc.vec.Vec U64)) (y : List ℕ) (n : Usize) (hy : y.length = 13)
    (h : List.Forall₂ (fun v x => v.length = (n.val + 63) / 64 ∧ Nat.ofDigits (2 ^ 64) (nats v.val) = x) v.val y) :
    engine.masked v.deref n ⦃ r => nats r.val = (List.range n.val).map fun k => ∑ l ∈ Finset.range 13, (y[l]!.testBit k).toNat * 2 ^ l ⦄ := by
  have lv : v.val.length = 13 := h.length_eq.trans hy
  refine spec_mono (masked_spec v.deref n (fun l k => (y[l.val]!.testBit k).toNat) ⟨by simpa using lv, fun l u hu => ?_⟩) fun r hr => ?_
  · rw [deref_val] at hu
    obtain ⟨l1, rfl⟩ := List.getElem?_eq_some_iff.1 hu
    obtain ⟨a, b⟩ := h.get l1 (by omega)
    simp only [List.get_eq_getElem] at a b
    exact ⟨a, fun k _ => by dsimp only; rw [getElem!_pos y l.val (by omega), ← b, testBit_words, bitAt]⟩
  · rw [hr]
    refine List.map_congr_left fun k _ => ?_
    have x2 (l : ℕ) : (y[l]!.testBit k).toNat < 2 := by cases y[l]!.testBit k <;> simp
    have c : Engine.number (fun l : Fin 13 => ((y[l.val]!.testBit k).toNat : Engine.Bit)) =
        ((∑ l ∈ Finset.range 13, (y[l]!.testBit k).toNat * 2 ^ l : ℕ) : Coin.Score) := by
      rw [Engine.number, Finset.sum_range]; push_cast
      exact Finset.sum_congr rfl fun l _ => by rw [ZMod.val_natCast_of_lt (x2 l), mul_comm]
    rw [c, ZMod.val_natCast_of_lt]
    exact Nat.lt_pow_two_of_testBit (n := 13) _ fun i hi => by rw [Eng.testBit_sum _ x2]; simp; omega

theorem relayed_run (n m R) {vd w} (ev : vd = 25 + Engine.levels (Rig.batch Γ n) + 2)
    (ew : w = if R.round = vd then 256 * (Γ.row.T - 1) else Rig.width Γ n R.round) {y} (e : (relayed Γ n m).run.run R = y) :
    let All := ∀ x ∈ m, x.length = (w + 7) / 8 ∧ number x < 2 ^ w
    (¬ (m.length = Γ.row.T ∧ R.round ≤ vd) → y = (.error .Refused, R)) ∧ (m.length = Γ.row.T ∧ R.round ≤ vd → (¬ All → y = (.error .Malformed, R)) ∧
      (All → (R.round = vd → y = (.ok (.inr ((List.range Γ.row.T).map fun v => xorAll 32 (((List.range Γ.row.T).filter (· ≠ v)).map fun j => part m j v),
          (List.range n).map fun k => ∑ l ∈ Finset.range 13, (R.shown[l]!.testBit k).toNat * 2 ^ l, R.g)), { R with round := R.round + 1 })) ∧
        (R.round ≠ vd → y = (.ok (.inl (xorAll ((w + 7) / 8) m)), ⟨R.round + 1, digest cshake "pingo/coin-chain" [two R.round, R.g, xorAll ((w + 7) / 8) m],
          R.shown ++ if 13 ≤ R.round ∧ R.round ≤ 25 then [number (xorAll ((w + 7) / 8) m) / 2 ^ (w - n)] else []⟩)))) := by
  subst e
  unfold relayed
  rw [Q.get_bind, Q.must_bind, Q.must_bind, ← ev, ← ew]
  refine ⟨fun a => if_neg a, fun a => ⟨fun b => by rw [if_pos a, if_neg b], fun b => ⟨fun c => ?_, fun c => ?_⟩⟩⟩
  · rw [if_pos a, if_pos b, if_pos c]; rfl
  · rw [if_pos a, if_pos b, if_neg c]; rfl

theorem round_did (hw : Words64) {g : glaze_helped.key.Group} (hg : OnRow g.d Γ.row) {ℓ : engine.Layout} {n} (hl : ℓ.blocks.val * ℓ.attempts.val = n)
    (hn : 0 < n ∧ n ≤ 2 ^ 16) {r R} (h : IsRelay g ℓ r R) (x : Slice (alloc.vec.Vec U8)) :
    glaze_helped.pingo.engine.Relay.impl.round r x ⦃ Did RelayDid (IsRelay g ℓ) (relayed Γ n (owned x.val)) R ⦄ := by
  have hd : Eng.OnRow g.d Γ.row := ⟨⟨hg.1.active, hg.1.nE, hg.1.far, .inl hg.1.T⟩, hg.2⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := id h
  obtain ⟨l3, l10, -⟩ := plan hd hn
  have hT := row_facts hg
  have big := @usize_big
  have rt : r.row.t.val = Γ.row.T := h1 ▸ hg.1.T
  have R25 : engine.circuit.ROUNDS.val = 25 := by simp [engine.circuit.ROUNDS]
  have F13 : engine.circuit.FIRST_OPEN.val = 13 := by simp [engine.circuit.FIRST_OPEN]
  unfold glaze_helped.pingo.engine.Relay.impl.round Did
  generalize ey : (relayed Γ n (owned x.val)).run.run R = y
  step with count_spec hn (h2 ▸ hl) as ⟨c, hc⟩
  have lev := levels_spec hd hn (h2 ▸ hl : r.layout.blocks.val * r.layout.attempts.val = n)
  rw [← h1] at lev
  step with lev as ⟨v, hv⟩
  have vl : v.val.length = Engine.levels (Rig.batch Γ n) := by simpa using congrArg List.length hv
  step as ⟨i1, e1⟩
  step as ⟨vd, e2⟩
  have ev : vd.val = 25 + Engine.levels (Rig.batch Γ n) + 2 := by rw [e2, e1, R25, ← vl]; simp
  obtain ⟨w, ew⟩ : ∃ w, w = if R.round = vd.val then 256 * (Γ.row.T - 1) else Rig.width Γ n R.round := ⟨_, rfl⟩
  obtain ⟨y1, y2⟩ := relayed_run n _ R ev ew ey
  rw [owned_length] at y1 y2
  split
  · rw [y1 fun q => by have := q.1; scalar_tac]; exact (spec_ok _).2 ⟨rfl, h⟩
  split
  · rw [y1 fun q => by have := q.2; scalar_tac]; exact (spec_ok _).2 ⟨rfl, h⟩
  have xl : x.length = Γ.row.T := by scalar_tac
  have rv : R.round ≤ vd.val := by scalar_tac
  obtain ⟨y2, y3⟩ := y2 ⟨xl, rv⟩
  have bits : (if r.round = vd then (do let i3 ← r.row.t - 1#usize; 256#usize * i3) else engine.message_bits r.row r.layout r.round : Result Usize)
      ⦃ b => b.val = w ∧ b.val < 2 ^ 30 ⦄ := by
    split
    · rw [ew, if_pos (by scalar_tac)]
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      omega
    · rw [ew, if_neg (by scalar_tac), h1, ← h3]
      exact message_bits_spec hd hn (h2 ▸ hl) r.round (by omega)
  step with bits as ⟨b, hb, lb⟩
  refine spec_bind (Pₘ := fun z => Res RelayDid z.1 y.1 ∧ IsRelay g ℓ { r with round := z.2.1, g := z.2.2.1, shown := z.2.2.2 } y.2) ?_
    fun ⟨a, i, u, s⟩ q => (spec_ok _).2 q
  unfold round_loop0
  refine span_scan stepsSize _ (fun k => ∀ j < k, ∀ hj : j < x.val.length, (bytes x.val[j].val).length = (w + 7) / 8 ∧
    number (bytes x.val[j].val) < 2 ^ w) _ _ _ (by simp) ?_ ?_
  · intro j it it' _ hj e q
    have hj : j.val < x.val.length := by show _ < x.length; omega
    simp only [round_loop0.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step with fits_spec u.deref b lb as ⟨f, hf⟩
    rw [deref_val, hb, hu] at hf
    split
    · refine (spec_ok _).2 (.inl ⟨rfl, fun k hk hk' => ?_⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with k1 | rfl
      exacts [q k k1 hk', by simpa using hf.1 ‹_›]
    · rename_i no
      rw [y2 fun all => no (hf.2 (by simpa using all _ (List.mem_map_of_mem (List.getElem_mem hj))))]
      exact (spec_ok _).2 (.inr ⟨_, rfl, rfl, h⟩)
  intro it it' e q
  have all : ∀ y ∈ owned x.val, y.length = (w + 7) / 8 ∧ number y < 2 ^ w := fun y hy => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
    exact q j (by have : x.val.length = Γ.row.T := xl; simp; omega) hj
  have each : ∀ u ∈ x.val, u.length = (w + 7) / 8 := fun u hu => by simpa using (all _ (List.mem_map_of_mem hu)).1
  simp only [round_loop0.body, e, bind_tc_ok]
  obtain ⟨y3, y4⟩ := y3 all
  step as ⟨i, hi⟩
  split
  · have at' : R.round = vd.val := by scalar_tac
    rw [y3 at']
    rw [if_pos at'] at ew
    step as ⟨z, hz⟩
    step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU8) z r.row.t (vec_clone z) as ⟨zs, hzs, _⟩
    step with toward_all x (T := Γ.row.T) (by omega) (.replicate 32 0) zs ⟨by simp [hzs, rt], fun k hk => by simp [hzs, hz, bytes]; rfl⟩ r.row.t rt xl
      (fun u hu => by rw [each u hu, ew]; omega) as ⟨ys, hys⟩
    step with coins_of r.shown R.shown c (by omega) (by rwa [hc, ← hl]) as ⟨cs, hcs⟩
    exact ⟨_, rfl, ⟨hys, hc ▸ hcs, h4⟩, h1, h2, by simp [hi, h3], h4, by simp, by show R.shown.length = min 13 (R.round + 1 - 13); omega, h7⟩
  have ne : R.round ≠ vd.val := by scalar_tac
  rw [y4 ne]
  rw [if_neg ne] at ew
  step as ⟨k, hk⟩
  have ek : k.val = (w + 7) / 8 := by omega
  step as ⟨z, hz⟩
  step with sum_all x r.row.t (rt.trans xl.symm) z (fun u hu => by rw [each u hu]; simp [hz, ek]) as ⟨s, hs⟩
  have es : bytes s.val = xorAll ((w + 7) / 8) (owned x.val) := by rw [hs, hz, ek, xorAll]; simp [bytes]; rfl
  obtain ⟨s1, s2⟩ := xor_small w ((w + 7) / 8) (owned x.val) (.replicate ((w + 7) / 8) 0) ⟨by simp, by
    refine Nat.lt_pow_two_of_testBit _ fun i _ => ?_
    rw [Eng.testBit_number, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp⟩ all
  rw [← xorAll, ← es] at s1 s2
  have sl : s.val.length = (w + 7) / 8 := by simpa using s1
  have ch := chain_spec hw r.round r.g s.deref (by simp; omega)
  rw [deref_val, h3, h4, es] at ch
  have plain (c : ¬ (13 ≤ R.round ∧ R.round ≤ 25)) (a : Digest)
      (ha : bytes a.val = digest cshake "pingo/coin-chain" [two R.round, R.g, xorAll ((w + 7) / 8) (owned x.val)]) :
      IsRelay g ℓ { r with round := i, g := a } ⟨R.round + 1, digest cshake "pingo/coin-chain" [two R.round, R.g, xorAll ((w + 7) / 8) (owned x.val)],
        R.shown ++ if 13 ≤ R.round ∧ R.round ≤ 25 then [number (xorAll ((w + 7) / 8) (owned x.val)) / 2 ^ (w - n)] else []⟩ := by
    rw [if_neg c, List.append_nil]
    exact ⟨h1, h2, by simp [hi, h3], ha, by simp, by show R.shown.length = min 13 (R.round + 1 - 13); omega, h7⟩
  split
  · split
    · have c2 : 13 ≤ R.round ∧ R.round ≤ 25 := by constructor <;> scalar_tac
      have := opens_wide (n := n) hd R.round (by omega)
      step as ⟨a, ha⟩
      step with take_bits_full s.deref a c (by simp; omega) (by omega) as ⟨u, u1, u2⟩
      have : r.shown.val.length = R.shown.length := h7.length_eq
      step as ⟨sh, hsh⟩
      step with ch as ⟨dg, _, hdg⟩
      refine ⟨_, rfl, es, h1, h2, by simp [hi, h3], hdg, by simp, by simp [c2]; omega, ?_⟩
      rw [if_pos c2]
      show List.Forall₂ _ sh.val _
      rw [hsh]
      refine List.rel_append h7 (.cons ⟨by rw [hl, ← hc]; exact u1, Nat.eq_of_testBit_eq fun j => ?_⟩ .nil)
      rw [testBit_words, u2, deref_val, ← es, Nat.testBit_div_two_pow, ha, hb, hc, add_comm]
      by_cases q : j < n
      · simp [q]
      · rw [Nat.testBit_lt_two_pow (s2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp
    · step with ch as ⟨dg, _, hdg⟩
      exact ⟨_, rfl, es, plain (fun q => by scalar_tac) dg hdg⟩
  · step with ch as ⟨dg, _, hdg⟩
    exact ⟨_, rfl, es, plain (fun q => by scalar_tac) dg hdg⟩

/-- The coins of a round are one for each attempt. -/
theorem relayed_coins {n m R x R'} (h : (relayed Γ n m).run.run R = (.ok (.inr x), R')) : x.2.1.length = n := by
  unfold relayed at h
  rw [Q.get_bind, Q.must_bind, Q.must_bind] at h
  split_ifs at h <;> cases h <;> simp

theorem relays_run (K : Signer Γ) (m D) : (K.relays m).run.run D =
    match (relayed Γ (K.blocks * K.size) m).run.run (D.relay.getD ⟨1, D.pid, []⟩) with
    | (.ok (.inl x), R) => (.ok (.inl x), { D with relay := some R })
    | (.ok (.inr x), R) => (.ok (.inr x.1), { D with relay := some R, coins := x.2.1, digest := x.2.2 })
    | (.error e, R) => (.error e, { D with relay := some R }) := by
  unfold Signer.relays
  rw [Q.get_bind]
  rcases (relayed Γ (K.blocks * K.size) m).run.run (D.relay.getD ⟨1, D.pid, []⟩) with ⟨e | x | x, R⟩ <;> rfl

theorem coins_did (hw : Words64) {co} {K : Signer Γ} {D} (h : IsDesk co K D) (x : Slice (alloc.vec.Vec U8)) :
    Coordinator.impl.coins co x ⦃ Did (fun
      | .Coins a, .inl b => bytes a.val = b
      | .Roots a, .inr b => owned a.val = b
      | _, _ => False) (fun c D => IsDesk c K D ∧ c.group = co.group) (K.relays (owned x.val)) D ⦄ := by
  have start : (match co.relay with
      | none => glaze_helped.pingo.engine.Relay.new co.group.val.d co.pid co.layout
      | some r => ok r : Result engine.Relay) ⦃ r => IsRelay co.group.val co.layout r (D.relay.getD ⟨1, D.pid, []⟩) ⦄ := by
    have := h.relay
    rcases e : co.relay with _ | r <;> rcases e' : D.relay with _ | R <;> rw [e, e'] at this <;> cases this
    · exact (spec_ok _).2 ⟨rfl, rfl, rfl, h.names.1, le_rfl, rfl, .nil⟩
    · exact (spec_ok _).2 ‹_›
  have hl : co.layout.blocks.val * co.layout.attempts.val = K.blocks * K.size := by rw [h.layout.1, h.layout.2.1]
  unfold Coordinator.impl.coins Did
  simp only [core.option.Option.take, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_bind start fun r hr => spec_bind (round_did hw h.group.1.row.1 hl h.layout.2.2.2.2 hr x) ?_
  rintro ⟨y, r'⟩ ⟨q1, q2⟩
  rw [relays_run]
  rcases e : (relayed Γ (K.blocks * K.size) (owned x.val)).run.run (D.relay.getD ⟨1, D.pid, []⟩) with ⟨a | a | a, R⟩ <;> rw [e] at q1 q2 <;>
    rcases y with (y | ⟨y, c⟩) | y <;> try exact q1.elim
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨q1, ⟨h.group, h.layout, h.names, h.coins, .some q2⟩, trivial⟩
  · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, spec_ok]
    exact ⟨q1, ⟨h.group, h.layout, h.names, h.coins, .some q2⟩, trivial⟩
  · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, spec_ok]
    exact ⟨q1.1, ⟨h.group, h.layout, h.names, ⟨q1.2.2, q1.2.1, (relayed_coins e).trans_le h.layout.2.2.2.2.2⟩, .some q2⟩, trivial⟩

theorem keepsCoins : KeepsCoins := by
  intro Γ K D m Full
  refine ⟨fun h => ⟨?_, ?_, ?_, ?_⟩, fun b hb => ?_⟩
  · unfold Signer.listed; rw [Q.must_bind]; split <;> exact h
  · rw [relays_run]
    rcases e : (relayed Γ (K.blocks * K.size) m).run.run (D.relay.getD ⟨1, D.pid, []⟩) with ⟨a | a | a, R⟩
    exacts [h, h, relayed_coins e]
  · unfold Signer.rooted; rw [Q.get_bind, Q.must_bind, Q.must_bind]; split_ifs <;> exact h
  · unfold Signer.tossed; rw [Q.get_bind, Q.must_bind, Q.orFail_bind]
    split
    · cases (m.take (Γ.row.f + 1)).mapM getF <;> exact h
    · exact h
  · unfold Signer.committed at hb
    by_contra c
    rw [if_pos fun q => c q.2] at hb; cases hb

end Refine.PingoHelped
