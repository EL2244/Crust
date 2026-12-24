import Refine.SeedEngineFirm.Proof.Message.Owed
/-! # The vectors of a message -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Message Gather
variable {r : run.Run} {x : Member}

/-- New powers of z, a new store, new weights and new lists keep the rest of the state. -/
theorem acts_of (h : FirmOk x.plan) (R : Acts r x) {z : alloc.vec.Vec lam.Lam} (hz : Powers x.plan z.val) {r' : run.Run}
    (f : Frame { r with z } r') {m : Mem} {b : Bytes} (C : Core r' { x.toParty with mem := m, lists := b }) :
    (m.publics = x.mem.publics → Remains r' x) ∧ (x.done < rounds x.plan → b.length = ownSize x.toParty → Acts r' { x with mem := m, lists := b }) := by
  have e : checkBits x.plan = firmBits x.plan := by rw [checkBits, h.kind.2.2.2.1]; rfl
  have hz : z.val = [] ∨ 0 < firmBits x.plan ∧ ArePowersL (deg x.plan) (firmBits x.plan) z.val := by
    rw [Powers, e] at hz
    split at hz
    exacts [.inl hz, .inr ⟨by omega, hz⟩]
  have S := C.store
  have p := C.panels
  have l := C.view.2.2
  rw [f] at S p l ⊢
  refine ⟨fun em => ?_, fun hd len => ?_⟩
  · have A := R.remains
    exact ⟨A.fixed, A.view, em ▸ S.publics, A.waiting, A.tables, p, A.bounds, ⟨A.unused.1, A.unused.2.1, hz⟩, A.names, A.seals, A.firm, A.logs, A.joining⟩
  · obtain ⟨u1, u2, u3, u4, u5, u6, -⟩ := R.unused
    obtain ⟨⟨s, es, I⟩, d⟩ := R.firm
    exact ⟨R.fixed, ⟨R.view.1, R.view.2.1, R.view.2.2.1, R.view.2.2.2.1, l⟩, S, R.link, R.waiting, R.tables, p,
      ⟨R.bounds.1, R.bounds.2.1, fun _ => ⟨hd, len⟩⟩, ⟨u1, u2, u3, u4, u5, u6, hz⟩, R.names, R.seals,
      ⟨⟨s, es, I.fixed, I.logs, I.tally, I.works⟩, d⟩, R.crew, R.logs, R.joining⟩

theorem powers_spec (W : Words64) (B : Below) (h : FirmOk x.plan) (R : Acts r x) : (do
    let b ← alloc.vec.Vec.is_empty Global r.z
    if b then do
      let i ← program.firm.Plan.firm_bits r.plan
      if i > 0#usize then do
        let j ← program.firm.Plan.firm_bits r.plan
        lam.Lam.powers r.small j
      else ok r.z
    else ok r.z) ⦃ z => Powers x.plan z.val ⦄ := by
  have e : checkBits x.plan = firmBits x.plan := by rw [checkBits, h.kind.2.2.2.1]; rfl
  have b22 := h.rings.1
  have hd := h.toFramed.deg_bounds
  rw [R.fixed.1]
  unfold Powers
  rw [e]
  rcases R.unused.2.2.2.2.2.2 with c | ⟨c, d⟩
  · rw [empty_true c, bind_tc_ok, if_pos rfl]
    refine spec_bind (B.reads x.plan).2.2.2.2.1 fun i hi => ite_spec (fun g => ?_) fun g => (spec_ok _).2 ?_
    · have : 0 < firmBits x.plan := hi ▸ g
      refine spec_bind (B.reads x.plan).2.2.2.2.1 fun j hj => ?_
      exact spec_mono ((inLam_holds W j (by omega) (by omega)).2.2.2 _ _ R.fixed.2.2.2.2).1 fun z hz => by rwa [if_neg (by omega), ← hj]
    · rw [if_pos (by have : ¬ 0 < i.val := g; omega)]; exact c
  · have : r.z.val ≠ [] := List.ne_nil_of_length_pos (by rw [d.1]; omega)
    rw [show alloc.vec.Vec.is_empty Global r.z = ok false by simp [alloc.vec.Vec.is_empty, this], bind_tc_ok, if_neg Bool.false_ne_true]
    exact (spec_ok _).2 (by rwa [if_neg (by omega)])

/-- **places_firm gives the vectors of the next round** under the words, or refuses as the machine does. -/
theorem places_firm_spec (W : Words64) (B : Below) (h : FirmOk x.plan) (R : Acts r x) (n : Usize) (hn : n.val = x.done + 1)
    (hd : x.done < rounds x.plan) (w : Slice store.Data) {ws : List Vec} (H : HoldWords x.plan (x.done + 1) w.val ws) {a}
    (ha : x.vectors ws = .ok a) : run.firm.Run.places_firm r n w ⦃ o r' =>
      Ends Same o r' a ∧ ∀ b, a.1 = .ok b → a.2.lists.length = ownSize a.2.toParty ∧ b.length < 2 ^ 59 ⦄ := by
  obtain ⟨⟨need, lt⟩, ha⟩ := need_bind.1 ha
  have me : x.me ∈ allTargets x.plan := h.targets ▸ R.bounds.1
  have C0 : Core r x.toParty := ⟨R.fixed, ⟨R.view.1, R.view.2.2.1, R.view.2.2.2.2⟩, R.store, R.panels, me⟩
  obtain ⟨⟨s, e, I⟩, -⟩ := R.firm
  have owed := owed_iff h hd
  have no (c : ¬ ∀ p ∈ places x.plan (x.done + 1), x.Owed p) {r' : run.Run} (A : Remains r' x) :
      Ends Same (.Err .Order) r' a ∧ ∀ b, a.1 = .ok b → a.2.lists.length = ownSize a.2.toParty ∧ b.length < 2 ^ 59 := by
    rw [if_pos (by simpa using c)] at ha
    cases ha
    exact ⟨⟨rfl, A⟩, nofun⟩
  unfold run.firm.Run.places_firm
  refine spec_bind (R.fixed.1 ▸ ((B.loads W x.plan h.laid).2.2 n (by omega) (by omega)).1) fun all F => ?_
  rw [hn, R.fixed.1, ← deref_val all] at F
  refine spec_bind (masks_stand_spec h.toFramed C0 n hn hd) fun b hb => ite_spec (fun c => ?_)
    fun c => (spec_ok _).2 (no (fun g => c (hb.2 (owed.1 g).1)) R.remains)
  have M := hb.1 c
  have pw := powers_spec W B h R
  rw [← bind_assoc_eq]
  refine spec_bind pw fun z hz => ?_
  step as ⟨i, hi⟩
  refine spec_bind (R.fixed.1 ▸ places_at (P := x.plan) i hi (by omega) (by omega)) fun v hv => ?_
  refine spec_bind (keep_all_spec W (r := { r with z }) h ⟨C0.fixed, C0.view, C0.store, C0.panels, C0.me⟩ n hn hd need lt _ (R.fixed.1 ▸ len_nats hv)) ?_
  rintro r1 ⟨f1, C1⟩
  rw [hn] at C1
  generalize hQ : (places x.plan (x.done + 1)).filter (fun p => (step x.plan p).packed.isSome) = Q at C1 ha
  have sub : Q.Sublist (places x.plan (x.done + 1)) := hQ ▸ List.filter_sublist
  have small : (more x.toParty (starsOf x.toParty Q)).mem.stars.length < 2 ^ 58 := by
    have := (starsOf_le (y := x.toParty) Q).trans (sub.length_le.trans (h.toFramed.places_le (by omega) hd))
    have := h.lengths.2.1
    rw [cap_eq] at this
    simp only [more, List.length_append]
    omega
  have K : Starred (more x.toParty (starsOf x.toParty Q)) := ⟨x.mem.stars, Q, rfl,
    fun q hq => ((h.toFramed.mem_places (by omega) hd).1 (sub.subset hq)).1, fun p hp c => hQ ▸ List.mem_filter.2 ⟨hp, c⟩⟩
  have z1 : Powers x.plan r1.z.val := (frame_z f1).1 ▸ hz
  have e1 : r1.firm = some s := (frame_z f1).2 ▸ e
  have lost {r' : run.Run} (f : Frame { r with z } r') (L : Lost r' (more x.toParty (starsOf x.toParty Q))) : Remains r' x :=
    let ⟨_, _, g, C⟩ := L
    (acts_of h R hz f C).1 g
  refine spec_bind (covers_spec W B (y := more x.toParty _) h C1 n hn hd e1 (I.fixed.1 ▸ R.crew) F) fun covers hc => ?_
  rw [I.fixed.1] at hc
  refine spec_bind (plain_all_spec W (y := more x.toParty _) h C1 z1 hd need small F _ rfl) ?_
  rintro ⟨o, r2, parts⟩ ⟨f2, g⟩
  by_cases c1 : ∀ p ∈ (loads x.plan (x.done + 1)).flatMap (takes x.toParty), Own x.mem (step x.plan p) (x.mem.handed p)
  swap
  · obtain ⟨rfl, L⟩ := (if_neg c1).mp g
    simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, fromRes]
    exact (spec_ok _).2 (no (fun g => c1 fun p hp => (owed.1 g).2 p (List.mem_append_left _ hp)) (lost (f1.trans f2) L))
  obtain ⟨rfl, C2, hp⟩ := (if_pos c1).mp g
  have z2 : Powers x.plan r2.z.val := (frame_z f2).1 ▸ z1
  have e2 : r2.firm = some s := (frame_z f2).2 ▸ e1
  simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
  refine spec_bind (pad_spec (x := x.on (more x.toParty (starsOf x.toParty Q))) h hd W B C2 e2 I.fixed.1 R.crew n hn F
    parts.slice hp) fun padded hpad => ?_
  have sent := ((B.onFirm W x.plan h).1 n r2.me (by omega) (by omega) (Core.me_lt32 (x := cleared (more x.toParty _) _) h.toFramed C2)).1
  rw [← show r2.plan = x.plan from C2.fixed.1] at sent
  refine spec_bind sent fun k _ => ?_
  simp only [alloc.vec.Vec.clear, bind_tc_ok]
  refine spec_bind (put_all_spec W B (x := x.on (more x.toParty (starsOf x.toParty Q))) (r := { r2 with lists := .new U8 }) h
    ⟨C2.fixed, ⟨C2.view.1, C2.view.2.1, rfl⟩, C2.store, C2.panels, C2.me⟩ z2 e2 I.fixed.1 R.crew n hn hd need M K F rfl small
    padded hpad w H _ (by rwa [deref_val]) _ rfl) ?_
  rintro ⟨o, r3, _, out⟩ ⟨f3, g⟩
  have f : Frame { r with z } r3 := ((f1.trans f2).trans (show Frame r2 { r2 with lists := .new U8 } from rfl)).trans f3
  by_cases c2 : ∀ p ∈ (loads x.plan (x.done + 1)).flatMap (owes x.toParty), Own x.mem (step x.plan p) (x.mem.handed p)
  swap
  · obtain ⟨rfl, L⟩ := (if_neg c2).mp g
    simp only [Std.uncurry_apply_pair, bind_tc_ok, fromRes]
    exact (spec_ok _).2 (no (fun g => c2 fun p hp => (owed.1 g).2 p (List.mem_append_right _ hp)) (lost f L))
  obtain ⟨rfl, eo, top, len, C3⟩ := (if_pos c2).mp g
  simp only [Std.uncurry_apply_pair, bind_tc_ok]
  rw [if_neg (by simpa using owed.2 ⟨M, fun p hp => (List.mem_append.1 hp).elim (c1 p) (c2 p)⟩)] at ha
  cases ha
  have len := len.trans (own_size h hd me)
  refine (spec_ok _).2 ⟨⟨eo, (acts_of h R hz f ?_).2 hd len⟩, fun _ c => ⟨len, by
    cases c
    exact (congrArg List.length eo).symm.trans_lt ((bytes_length _).trans_lt (top.trans (by norm_num)))⟩⟩
  convert C3 using 1
  simp only [cleared, more, Member.on]
  congr 2
  · exact funext fun p => if_congr mem_parted rfl rfl
  · rw [List.flatMap_map]
    exact congrArg _ (stars_parted h hd)

end Refine.SeedEngineFirm.Proof
