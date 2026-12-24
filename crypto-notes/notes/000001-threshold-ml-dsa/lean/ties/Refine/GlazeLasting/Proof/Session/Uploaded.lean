import Refine.GlazeLasting.Proof.Session.Project
/-! # The reply to Upload -/
noncomputable section
namespace Refine.GlazeLasting.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Glaze (Runs Words64)
open Refine.MoulinUnaided (secret_new secret_deref secret_push)
open MoulinUnaided.Engine (push_val)
open MoulinUnaided.Wire (Came unpack)
open MoulinUnaided.Ring (big wrap wrap_eq)

theorem shl_size (n : U128) (k : U32) (hn : n.val ≤ 32) (hk : k.val ≤ 75) : (n <<< k : Result U128) ⦃ r => r.val = n.val * 2 ^ k.val ⦄ := by
  step as ⟨r, hr⟩
  have : n.val * 2 ^ k.val ≤ 32 * 2 ^ 75 := Nat.mul_le_mul hn (Nat.pow_le_pow_right (by omega) hk)
  rw [hr, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U128.size, U128.numBits]; omega)
variable [X : glaze_lasting.Ext] [Arith.Laws]
theorem sums_loop {keyed : alloc.vec.Vec zq.Zq} {phase : alloc.vec.Vec I64} {sums : alloc.vec.Vec U128} {half K P S H} (size : U128) (r0 c0 : alloc.vec.Vec zq.Zq)
    (hk : AreZ keyed.val K) (hp : phase.val.map (·.val) = P) (hs : nats sums.val = S) (hh : IsZ half H) (lk : K.length = S.length) (lp : P.length = S.length)
    (few : S.length ≤ 16384) (small : ∀ x ∈ S, x < 2 ^ 80) (sz : size.val ≤ 32) (h0 : r0.val = [] ∧ c0.val = []) :
    session.Session.uploaded_loop0 ⟨0#usize, sums.len⟩ keyed r0 c0 phase size sums half true ⦃ r =>
      AreZ r.1.val ((List.range S.length).map fun k => (2 ^ 57 * S[k]! : ℕ) + H - K[k]! - (P[k]! : ℤ)) ∧
      AreZ r.2.1.val ((List.range S.length).map fun k => (2 ^ 57 * S[k]! : ℕ) + H) ∧ (r.2.2 = true ↔ ∀ x ∈ S, x < size.val * 2 ^ 75) ⦄ := by
  have ls : sums.val.length = S.length := by simp [← hs, nats]
  have l1 := hk.length; have l2 : phase.val.length = P.length := by simp [← hp]
  have := big_size; have := cut_val
  unfold session.Session.uploaded_loop0
  refine index_loop _ (fun n (r : alloc.vec.Vec zq.Zq × alloc.vec.Vec zq.Zq × Bool) =>
      AreZ r.1.val ((List.range n).map fun k => (2 ^ 57 * S[k]! : ℕ) + H - K[k]! - (P[k]! : ℤ)) ∧
      AreZ r.2.1.val ((List.range n).map fun k => (2 ^ 57 * S[k]! : ℕ) + H) ∧ (r.2.2 = true ↔ ∀ k < n, S[k]! < size.val * 2 ^ 75)) _ _ _ _ (by simp)
      (by simp [h0, AreZ]) ?_ ?_
  · rintro i it it' ⟨rest, ct, ok⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < S.length := by simpa [ls] using hi
    have a1 : rest.val.length = i.val := by simpa using h1.length
    have a2 : ct.val.length = i.val := by simpa using h2.length
    dsimp only at h1 h2 h3
    simp only [session.Session.uploaded_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, lift]
    step as ⟨x, hx⟩
    have ex : x.val = S[i.val]! := by rw [hx]; exact get_of_map (f := UScalar.val) hs _
    have sx : x.val < 2 ^ 80 := small _ (by rw [ex, getElem!_pos S _ hi]; exact List.getElem_mem _)
    step as ⟨b, hb⟩
    refine spec_bind (shl_size size b sz (by omega)) fun top htop => ?_
    step as ⟨x', hx'⟩
    obtain rfl : x' = x := by rw [hx, hx']
    have cast : (UScalar.hcast .I128 x').val = x'.val := hcast_up _ (by omega)
    refine spec_bind (MoulinUnaided.Ring.from_i128_spec _) fun y hy => spec_bind (MoulinUnaided.Ring.shl_spec y _ (by omega)) fun y' hy' => ?_
    rw [hy, cast, cut_val, wrap_eq (x := (x'.val : ℤ) * 2 ^ 57) (by rw [abs_lt]; clear * - sx; omega)] at hy'
    refine spec_bind (Arith.Laws.from_big y') fun z hz => spec_bind (Arith.Laws.add hz hh) fun c hc => spec_bind (push_val _ _ (by omega)) fun ct' hct => ?_
    have hc : IsZ c ((2 ^ 57 * S[i.val]! : ℕ) + H) := hc.congr (by rw [hy', ← ex]; push_cast; ring)
    step as ⟨c', hc'⟩
    obtain rfl : c' = c := by simp [hc', hct, ← a2]
    step as ⟨k, hk'⟩
    refine spec_bind (Arith.Laws.sub hc (hk' ▸ hk.get (by omega))) fun d hd => ?_
    step as ⟨p, hp'⟩
    refine spec_bind (Arith.Laws.from_i64 p) fun q hq => spec_bind (Arith.Laws.sub hd hq) fun t ht => spec_bind (secret_push _ _ _ (by omega)) fun rest' hr =>
      (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_⟩
    · rw [hr, List.range_succ, List.map_append]
      exact h1.push (ht.congr (by rw [hp', get_of_map (f := fun x : I64 => x.val) hp]))
    · rw [hct, List.range_succ, List.map_append]; exact h2.push hc
    · rw [Bool.and_eq_true, h3, Nat.forall_lt_succ_right, ← ex, ← hb, ← htop]; simp
  · rintro it it' ⟨rest, ct, ok⟩ e ⟨h1, h2, h3⟩
    simp only [session.Session.uploaded_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [show sums.len.val = S.length by simpa using ls] at h1 h2 h3
    refine (spec_ok _).2 ⟨_, rfl, h1, h2, h3.trans ⟨fun a x hx => ?_, fun a k hk => a _ (by rw [getElem!_pos S k hk]; exact List.getElem_mem _)⟩⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    simpa [hk] using a k hk

variable (w : Words64) {s : session.Session} {σ : Sess} {T : Trees.Fns} [Streams.Laws] [Store.Laws] [Trees.Laws] [Trees.Expands T]
include w
theorem uploaded_law {L l} (dg : Std.Array U8 64#usize) {Y y} (i : Usize) (h : SessionIs s σ) (hl : IsLoaded L l) (on : σ.On l)
    (hy : Came Y y σ.size i.val (σ.plan.fields σ.size .upload)) :
    Runs (s.uploaded L dg Y i) (uploaded T σ l (bytes dg.val) y i.val).run fun r => Goes σ 2 (fun _ _ => True) r.1 r.2 := by
  have f := h.fine; have sz := f.size; have sm := f.plan.small; have fp : (planOf s.plan).Fits := h.plan ▸ f.plan
  have := big_size; have := cut_val; have := columns_val; have W := wide_of w
  have pl : σ.pairs.place < σ.size := h.pairs.2.2.2.2.1; have cn := others_count pl
  unfold session.Session.uploaded uploaded
  refine turn_gate h.numbers.2.1 1#u8 (fun e => by simp [residual_err, stopped h.plan, ended]) fun st => ?_
  have st : σ.stage = 1 := st
  refine gate (spec_mono (admitted_spec (s := ended s) h.pairs h.numbers.1 hl) fun _ => alike_of) (fun e _ => by simp [residual_err, stopped h.plan, ended]) fun _ _ adm _ => ?_
  obtain ⟨same, inside⟩ := admits_inside adm
  have own := on same.symm
  have hk := f.keys; rw [if_pos (by omega)] at hk
  have ph := f.phase (by omega)
  simp only [ended]
  refine Runs.step (spec_mono (Streams.Laws.len h.pairs) fun n hn => ?_)
  have hn : n.val = σ.size := hn
  have cn128 : (UScalar.cast .U128 n).val = σ.size := by rw [← hn]; scalar_tac
  simp only [lift, bind_tc_ok]
  refine Runs.step (spec_mono (rows_spec fp) fun rows hrows => ?_)
  rw [h.plan] at hrows
  refine came_runs hy W rfl (f.plan.2.2.1.trans (by norm_num)) (by simp) sz.2 fun sums hs => ?_
  generalize hS : unpack (75 + Nat.clog 2 σ.size) σ.plan.n (y.common.getD i.val []) = S at hs ⊢
  have lS : S.length = σ.plan.n := hS ▸ unpack_length ..
  have small : ∀ x ∈ S, x < 2 ^ 80 := fun x hx => (unpack_lt _ _ _ x (hS ▸ hx)).trans_le (Nat.pow_le_pow_right (by omega) (by have := clog_small sz.2; omega))
  refine Runs.step ?_
  step as ⟨k, hk56⟩
  refine Runs.step (spec_mono (shl_size _ k (by omega) (by omega)) fun top htop => Runs.step (spec_mono (Arith.Laws.from_words top 0#u64) fun half hh => ?_))
  have hh : IsZ half (σ.size * 2 ^ 56 : ℕ) := hh.congr (by rw [htop, cn128, show k.val = 56 by omega]; simp)
  simp only [secret_new, bind_tc_ok]
  refine Runs.step (spec_mono (sums_loop _ _ _ h.residues.2.1 h.integers.1 hs hh (by rw [lS, f.lasting.2.1]) (by rw [lS, ph.1]) (lS ▸ f.plan.2.2.1) small (by omega)
    ⟨by simp [alloc.vec.Vec.with_capacity], by simpa [hk.2, AreZ] using h.residues.2.2.2.1⟩) fun ⟨rest, ct, ok⟩ ⟨g1, g2, g3⟩ => ?_)
  simp only [Std.uncurry_apply_pair]
  refine gate (check_alike _ _ (by rw [← cn128]; exact g3)) (fun e _ => by simp [residual_err, stopped h.plan]) fun _ _ _ _ => Runs.step ?_
  step as ⟨a, ha⟩; refine Runs.step ?_; step as ⟨b, hb⟩; refine Runs.step ?_; step as ⟨count, hc⟩
  have hc : count.val = 31 * σ.plan.rows + 9 := by rw [hc, ha, hb, hrows, columns_val]
  obtain ⟨e1, -⟩ := hy.fits 1 _ rfl
  have few := hy.landed.fields.few; have lt := (List.getElem?_eq_some_iff.1 e1).1
  refine Runs.step ?_; step as ⟨j, hj⟩
  refine Runs.step (spec_mono (MoulinUnaided.Wire.private_spec W hy.landed (hj ▸ lt)) fun x hx => Runs.step (spec_mono (Arith.Laws.size count (by omega)) fun c hcb => Runs.step ?_))
  have := tag_val
  step as ⟨size, hsz⟩
  have rd := read_spec (s := { s with stage := session.ENDED, rest := rest, ct := ct }) h.pairs session.UPLOAD dg x size count (by omega) (by omega)
  rw [hx, hj, hsz, hcb, tag_val, hc, show session.UPLOAD.val = 1 by simp [session.UPLOAD]] at rd
  refine gate rd (fun e _ => by simp [residual_err, stopped h.plan]) fun msgs m rm hm => Runs.some ?_
  obtain ⟨lm, cm⟩ := read_shape rm
  refine spec_bind (partners_spec (σ := σ) h.pairs) fun ps hps => ?_
  have lp : ps.val.length = σ.others.length := by simpa [Sess.partners] using nats_length hps
  let key (k : ℕ) := let V := l.verifier σ.partners[k]!
    V.takeCover (V.takeRows (T.keyed V (Trees.sessionLabel σ.store σ.sid σ.partners[k]! σ.pairs.party) σ.plan.places) 0 (m[k]!.1.take (31 * σ.plan.rows)))
      σ.plan.rows (m[k]!.1.drop (31 * σ.plan.rows))
  unfold session.Session.uploaded_loop1
  refine spec_bind (Pₘ := fun r : session.Plan × alloc.vec.Vec columns.Keys => r.1 = s.plan ∧ List.Forall₂ (fun k K => IsTable k.keys K) r.2.val
      ((List.range σ.others.length).map key) ∧ ∀ k < σ.others.length, (key k).length = σ.plan.places)
    (index_loop _ (fun n (v : alloc.vec.Vec columns.Keys) => List.Forall₂ (fun k K => IsTable k.keys K) v.val ((List.range n).map key) ∧
      ∀ k < n, (key k).length = σ.plan.places) _ _ _ _ (by simp) ⟨by simpa [hk.1] using h.keys, nofun⟩ ?_ ?_) ?_
  · rintro k it it' v hi e ⟨q1, q2⟩
    have hi : k.val < σ.others.length := by simpa [lp] using hi
    have lv : v.val.length = k.val := by simpa using q1.length_eq
    have lmsg := hm.length_eq
    have oth := others_at pl hi
    simp only [session.Session.uploaded_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨p, hp⟩
    have ep : p.val = σ.partners[k.val]! := by rw [hp]; exact nats_get hps _
    refine spec_bind (Streams.Laws.own h.pairs) fun me hme => spec_bind (Trees.Laws.session _ _ p me) fun label hlab => ?_
    step as ⟨p', hp'⟩
    obtain rfl : p' = p := by rw [hp, hp']
    refine spec_bind (toward_part hl h.pairs inside own oth.1 oth.2 p' (ep.trans (partners_at hi))) fun ⟨_, V⟩ ⟨_, hV, _, _⟩ => ?_
    refine spec_bind (places_spec fp) fun pc hpc => ?_
    rw [h.plan] at hpc
    refine spec_bind (Trees.Expands.keyed _ _ _ _ pc hV hlab (by omega)) fun K ⟨hK, lK⟩ => ?_
    step as ⟨vals, tail, hmk⟩
    have mz : AreZ vals.val m[k.val]!.1 := by
      rw [getElem!_pos m _ (by omega), show vals = msgs.val[k.val].1 by rw [← hmk]]; exact (List.Forall₂.get hm (by omega) (by omega)).1
    have lz : vals.val.length = 31 * σ.plan.rows + 9 := by rw [mz.length, cm _ (by rw [getElem!_pos m _ (by omega)]; exact List.getElem_mem _)]
    step as ⟨u, hu⟩
    have hu : u.val = 31 * σ.plan.rows := by rw [hu, hrows, columns_val]
    step as ⟨front, hf1, hf2⟩
    refine spec_bind (Trees.Laws.takeRows _ _ K _ 0#usize front (m[k.val]!.1.take (31 * σ.plan.rows)) hV hK (by simpa [hf1, hu, List.slice] using mz.take _)
      (by rw [lK, hpc, List.length_take, ← mz.length, lz]; simp; omega)) fun K1 hK1 => ?_
    step as ⟨vals', tail', hmk'⟩
    obtain ⟨rfl, rfl⟩ : vals' = vals ∧ tail' = tail := Prod.mk.inj (hmk'.trans hmk.symm)
    step as ⟨u', hu'⟩
    have hu' : u'.val = 31 * σ.plan.rows := by rw [hu', hrows, columns_val]
    step as ⟨back, hb1, hb2⟩
    refine spec_bind (Trees.Laws.takeCover _ _ K1 _ rows back (m[k.val]!.1.drop (31 * σ.plan.rows)) hV hK1 (by simpa [hb1, hu'] using mz.drop _)
      (by rw [Trees.Verifier.takeRows, List.length_mapIdx, lK]; omega) (by rw [List.length_drop, ← mz.length, lz]; omega)) fun K2 hK2 => spec_bind (push_val _ _ (by omega)) fun v' hv' =>
      (spec_ok _).2 ⟨_, rfl, ?_, Nat.forall_lt_succ_right.2 ⟨q2, ?_⟩⟩
    · rw [hv', List.range_succ, List.map_append]
      refine List.rel_append q1 (.cons ?_ .nil)
      simp only [key, ← ep, ← h.names.1, ← h.names.2.1, ← hme, ← hpc]; rw [hrows] at hK2; exact hK2
    · simpa only [key, Trees.Verifier.takeCover, Trees.Verifier.takeRows, ← ep, ← h.names.1, ← h.names.2.1, ← hme, ← hpc, List.length_set, List.length_mapIdx] using lK
  · rintro it it' v e q
    simp only [session.Session.uploaded_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [show ps.len.val = σ.others.length by simpa using lp] at q
    exact (spec_ok _).2 ⟨_, rfl, rfl, q⟩
  rintro ⟨_, keys⟩ ⟨rfl, q1, q2⟩
  have eK : ((σ.partners.zip m).map fun (j, d, _) => let V := l.verifier j
      let K := T.keyed V (Trees.sessionLabel σ.store σ.sid j σ.pairs.party) σ.plan.places
      V.takeCover (V.takeRows K 0 (d.take (31 * σ.plan.rows))) σ.plan.rows (d.drop (31 * σ.plan.rows))) = (List.range σ.others.length).map key :=
    List.ext_getElem (by simp [Sess.partners, lm]) fun k p q => by
      have : k < σ.others.length := by simpa using q
      simp [key, lm, this, show k < σ.partners.length by simpa [Sess.partners] using this]
  have eC : (S.map fun x => ((2 ^ 57 * x + σ.size * 2 ^ 56 : ℕ) : ZQ)) = (List.range S.length).map fun k => ((2 ^ 57 * S[k]! : ℕ) : ZQ) + (σ.size * 2 ^ 56 : ℕ) :=
    List.ext_getElem (by simp) fun k p q => by simp [show k < S.length by simpa using p]
  rw [eK, eC]
  have hz := f.z; rw [if_pos (by omega)] at hz
  refine (spec_ok _).2 (went trivial
    { h with
      numbers := ⟨h.numbers.1, rfl, h.numbers.2.2⟩, keys := q1
      residues := ⟨h.residues.1, h.residues.2.1, g1.congr (List.ext_getElem (by simp) fun k p q => by simp), g2, h.residues.2.2.2.2⟩
      fine := { f with
        keys := by simpa [lS] using ⟨cn, q2⟩
        phase := fun _ => ⟨ph.1, ph.2.1, fun _ => by simp [lS]⟩
        z := by simpa using hz
        verdict := fun _ => f.verdict (by omega), squares := nofun } } ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

end Refine.GlazeLasting.Session
