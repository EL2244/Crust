import Refine.GlazeLasting.Proof.Session.Fields
import Refine.GlazeLasting.Proof.Session.Gate
import Refine.GlazeLasting.Proof.Session.Products
import Refine.GlazeJoined.Proof.Pool.List
/-! # Multiply -/
noncomputable section
namespace Refine.GlazeLasting.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open _root_.Moulin (P Fp)
open Glaze (Runs Words64)
open MoulinUnaided (secret_new secret_deref Word)
open MoulinUnaided.Wire (Holding formOf)
open MoulinUnaided.Ring (big)
open Ring (each each_length)

theorem each_congr {α : Type} {k : ℕ} {f g : ℕ → ℕ → α} (h : ∀ j < k, ∀ i, f j i = g j i) : each (256 * k) f = each (256 * k) g :=
  List.map_congr_left fun i hi => h _ (by have := List.mem_range.1 hi; omega) _
theorem nats_length' {v : List U64} {l} (h : nats v = l) : v.length = l.length := by simp [← h, nats]
theorem zq_vec_clone (v : alloc.vec.Vec zq.Zq) : alloc.vec.CloneVec.clone zq.Zq.Insts.CoreCloneClone v ⦃ r => r.val = v.val ⦄ := by
  rw [clone_vec _ fun _ => rfl]; simp

set_option maxRecDepth 8000
variable [glaze_lasting.Ext] {R : Ring.Fns} [Arith.Laws] {s : session.Session} {σ : Sess}
theorem crossed_spec [Ring.Laws R] [Store.Laws] {L l} (hl : IsLoaded L l) (hp : PairsIs s.pairs σ.pairs) (hq : planOf s.plan = σ.plan) (f : σ.plan.Fits)
    (hv : IsVectors s.vectors 32 σ.a) (la : 256 * σ.a.length = σ.plan.n) (hw : AreZ s.weights.val σ.weights) (lw : σ.weights.length = σ.size)
    (hc : AreZ s.ct.val σ.ct) (lc : σ.ct.length = σ.plan.n) (hk : AreZ s.keyed.val σ.keyed) (lk : σ.keyed.length = σ.plan.n)
    (hh : s.phase.val.map (·.val) = σ.phase) (lh : σ.phase.length = σ.plan.n) :
    s.crossed L ⦃ r => AreZ r.val (crossed R σ l) ∧ r.val.length = σ.plan.n ⦄ := by
  have en : s.plan.opened.len.val = σ.plan.n := by rw [← hq]; simp [planOf, Plan.n]
  have n := f.2.2.1; have dv := f.2.1; have pl : σ.pairs.place < σ.size := hp.2.2.2.2.1; have q := (PairsIs.at hp).2.1
  have l1 := hw.length; have l2 := hl.hat.1.length; have l3 := hl.hat.2
  unfold session.Session.crossed crossed
  step as ⟨c, ec⟩
  have hc' : IsZ c σ.weights[σ.pairs.place]! := by rw [ec, ← q]; exact hw.get _
  simp only [secret_deref, secret_new, secret_mut, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
  refine spec_bind (Store.Laws.form hl) fun fm e => ?_
  subst e
  step as ⟨k, ek⟩
  step as ⟨t, et, lt⟩
  have ht : AreZ t.val (l.hat.drop 8192) := by rw [et, ek]; exact hl.hat.1.drop _
  refine spec_bind (Ring.Laws.quadratic _ _ _ t _ hv ht (by simp [l3])) fun o ⟨ho, lo⟩ => spec_bind (zq_vec_clone _) fun c1 e1 =>
    spec_bind (to_vec_val _ (fun _ => rfl) _) fun k1 e2 =>
    spec_bind (phase_loop _ s.phase _ rfl (by rw [en, ← lh, ← hh]; simp) (by omega)) fun p1 h1 => ?_
  rw [hh] at h1
  refine spec_bind (Ring.Laws.forward c1.slice σ.ct (show AreZ c1.val _ from e1 ▸ hc) (by omega) (by omega)) fun a ⟨ha, la'⟩ =>
    spec_bind (Ring.Laws.forward k1.slice σ.keyed (show AreZ k1.val _ by simpa [e2] using hk) (by omega) (by omega)) fun b ⟨hb, lb⟩ =>
    spec_bind (Ring.Laws.forward p1.slice _ h1 (by simpa [lh] using dv) (by simp; omega)) fun d ⟨hd, ld⟩ => ?_
  have la' : a.val.length = s.plan.opened.len.val := by rw [en, ← lc]; exact la'
  have lb : b.val.length = s.plan.opened.len.val := by rw [en, ← lk]; exact lb
  have ld : d.val.length = s.plan.opened.len.val := by rw [en, ← lh, ← List.length_map (f := (Int.cast : ℤ → ZQ))]; exact ld
  refine spec_mono (cross_loop _ _ hc' o ⟨a⟩ ⟨b⟩ ⟨d⟩ ho ha hb hd (by omega) la' lb ld) fun r hr => ?_
  rw [q] at hr; exact ⟨hr.1, hr.2.trans en⟩

theorem elements_loop [Streams.Laws] [Streams.Wide] [Ring.Slots] (m : Usize) (p : session.Plan) (slots sq : alloc.vec.Vec U64) {d key} (hd : DrawsIs d key)
    (form : moulin_core.pack.Vector) (hb : form.bits.val ≤ 52) (x : alloc.vec.Vec zq.Zq) {X} (hx : AreZ x.val X) (sent : alloc.vec.Vec U64) {deg} (hg : Word deg (256 : Fp))
    {S : List Fp} (hs : Holding slots.val S) (e1 : sq.val = []) (e2 : sent.val = []) (few : m.val ≤ 64)
    (l1 : p.opened.val.length = 256 * m.val) (l2 : S.length = 256 * m.val) (l3 : X.length = 256 * m.val) :
    Runs (session.Session.multiply_loop0 ⟨0#usize, m⟩ p slots sq d form x sent deg) ((List.range m.val).mapM fun j => drawsP (Draws.stream key "hm" j) 256) fun r hw =>
      let hid j i : Fp := if p.opened.val[256 * j + i]! then 0 else (hw[j]!)[i]! * 256
      r.1 = p ∧ Holding r.2.1.val (each (256 * m.val) fun j i => -hid j i) ∧ r.2.2.1 = form ∧ nats r.2.2.2.val = each (256 * m.val) fun j i =>
        Ring.topBits (X[256 * j + i]! + (Draws.near (Draws.chain key "pm" j 44 (190 * 2 ^ 114) 256)[i]!
          (Ring.unslot ((List.range 256).map fun i => S[256 * j + i]! ^ 2 + hid j i))[i]! : ℤ)) form.bits.val := by
  have := degree_val
  unfold session.Session.multiply_loop0
  rw [List.range_eq_range']
  refine GlazeJoined.Pooled.Sn.runs_each _ _ (fun (r : session.Plan × alloc.vec.Vec U64 × moulin_core.pack.Vector × alloc.vec.Vec U64) (hw : List (List Fp)) =>
      let hid j i : Fp := if p.opened.val[256 * j + i]! then 0 else (hw[j]!)[i]! * 256
      r.1 = p ∧ Holding r.2.1.val (each (256 * hw.length) fun j i => -hid j i) ∧ r.2.2.1 = form ∧ nats r.2.2.2.val = each (256 * hw.length) fun j i =>
        Ring.topBits (X[256 * j + i]! + (Draws.near (Draws.chain key "pm" j 44 (190 * 2 ^ 114) 256)[i]!
          (Ring.unslot ((List.range 256).map fun i => S[256 * j + i]! ^ 2 + hid j i))[i]! : ℤ)) form.bits.val) _ 0#usize m m.val (by simp) _
    ⟨rfl, by simp [e1, each, Holding, nats], rfl, by simp [e2, each, nats]⟩ ?_ ?_
  · rintro j it it' ⟨p', a, form', b⟩ t ej lt e ⟨rfl, h1, rfl, h2⟩
    have ej : j.val = t.length := by simpa using ej
    dsimp only at h1 h2
    simp only [session.Session.multiply_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref]
    have un := Streams.Laws.uniform_p j params.DEGREE hd (spells "hm" (by simp))
    rw [degree_val] at un
    rw [← bind_pure (drawsP _ _)]
    refine Runs.bind un fun u y _ ⟨hu, ly⟩ => Runs.some ?_
    step as ⟨c, c1, c2⟩
    refine spec_bind (Streams.Wide.chain (n := 44) (last := 190 * 2 ^ 114) j params.DEGREE hd (spells "pm" (by simp)) ⟨c1, by rw [c2]; norm_num, by norm_num, by norm_num⟩ (by simp))
      fun mask ⟨hm, sm⟩ => ?_
    rw [degree_val] at hm
    refine spec_bind (hidden_loop p' slots a u hg j hs h1 hu ly (by rw [each_length]; omega) (by dsimp only at l1; omega) (by omega) (by omega)) fun ⟨p2, a2, u2⟩ ⟨g1, g2, g3⟩ => ?_
    dsimp only at g1 g2 g3; subst g1
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (Ring.Slots.fromSlots _ _ (deref_val u2 ▸ g3) (by simp)) fun tg htg => ?_
    have lb : b.val.length ≤ 16384 := by have := nats_length' h2; rw [each_length] at this; omega
    refine spec_bind (tops_loop form' hb x hx b lb j (by omega) (by omega) mask hm (chain_length ..) (fun z hz => ((sm z hz).trans_lt chain_sizes.2.2.1).trans (by norm_num))
      tg htg (by simp [Ring.unslot_length])) fun ⟨f2, b2⟩ ⟨g4, g5⟩ => ?_
    dsimp only at g4 g5; subst g4
    have old (k) (hk : k < t.length) : (t ++ [y])[k]! = t[k]! := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hk]
    have new : (t ++ [y])[t.length]! = y := by simp
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_, rfl, ?_⟩ <;> dsimp only <;> rw [List.length_append, List.length_singleton, each_succ, new]
    · rw [each_congr fun k hk i => by rw [old k hk], ← ej]; exact ej ▸ g2
    · rw [each_congr fun k hk i => by rw [old k hk], g5, h2, ej]
  · rintro it it' ⟨p', a, form', b⟩ t e lt h
    simp only [session.Session.multiply_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, lt ▸ h⟩

variable (w : Words64)
include w
theorem multiply_law [Streams.Laws] [Streams.Wide] [Ring.Slots] [Ring.Laws R] [Store.Laws] {L l} (h : SessionIs s σ) (hl : IsLoaded L l) :
    Runs (s.multiply L) (multiply R σ l).run fun r => Goes σ 7 (Sends σ .multiply) r.1 r.2 := by
  have f := h.fine; have sz := f.size; have W := wide_of w; have n := f.plan.2.2.1; have dv := f.plan.2.1; have := degree_val
  unfold MoulinUnaided.Wire.Wide at W
  have en : s.plan.opened.val.length = σ.plan.n := by rw [← h.plan]; rfl
  unfold session.Session.multiply multiply
  refine turn_gate h.numbers.2.1 6#u8 (fun e => by simp [residual_err, stopped h.plan, ended]) fun st => ?_
  have st : σ.stage = 6 := st
  simp only [ended, secret_deref, secret_new, secret_mut, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
  refine Runs.step ?_
  step as ⟨a, ha⟩
  refine gate (spec_mono (passed_spec (s := ended s) h.pairs h.numbers.1 hl a σ.failed (by rw [← h.verdict.2, ha, getElem!_pos s.verdict.val 1 (by scalar_tac)])) fun _ => alike_of)
    (fun e _ => by simp [residual_err, stopped h.plan]) fun _ _ _ _ => Runs.step ?_
  step as ⟨b, hb⟩
  refine gate (check_alike _ _ (by rw [← h.verdict.1, getElem!_pos s.verdict.val 0 (by scalar_tac), ← hb]; simp; scalar_tac))
    (fun e _ => by simp [residual_err, stopped h.plan]) fun _ _ _ _ => ?_
  refine gate (due_alike h.draws) (fun e _ => by simp [residual_err, stopped h.plan]) fun d key _ hd => ?_
  have ph := f.phase (by omega)
  refine Runs.step (spec_mono (Streams.Laws.len h.pairs) fun k hk => Runs.step (spec_mono (products_spec _ k (hk ▸ sz.1) (hk ▸ sz.2)) fun form hf => ?_))
  rw [h.plan, show k.val = σ.size from hk] at hf
  have bits : form.bits.val = productBits σ.size := congrArg MoulinUnaided.Wire.Form.bits hf
  have count : form.count.val = σ.plan.n := congrArg MoulinUnaided.Wire.Form.count hf
  have bs := bits_small sz.1 sz.2
  refine Runs.step (spec_mono (crossed_spec (R := R) (s := { ended s with draws := none }) hl h.pairs h.plan f.plan h.vectors f.vectors h.residues.1 f.lasting.1
    h.residues.2.2.2.1 (ph.2.2 (by omega)) h.residues.2.1 f.lasting.2.1 h.integers.1 ph.1) fun x ⟨hx, lx⟩ => ?_)
  have lX := hx.length
  refine Runs.step (spec_mono (Ring.Laws.backward x.slice _ hx (by omega) (by omega)) fun u ⟨hu, lu⟩ => ?_)
  have lU := hu.length
  rw [go_opt, show [σ.tossed] = parts (Array.to_slice (Array.make 1#usize [Array.to_slice s.tossed])).val by simp [parts, h.names.2.2]]
  refine Runs.bind (Streams.Wide.add_zero_q _ _ h.pairs (spells _ (by simp)) ⟨by simp, by simp⟩ (by simpa using hu) (by simp at lu; omega)) fun v V _ ⟨hv, lV⟩ => ?_
  have lV : V.length = σ.plan.n := by simp at lu; omega
  have lv := hv.length
  refine Runs.step (spec_mono (MoulinUnaided.fp_from_i64 _) fun deg hg => Runs.step ?_)
  have hg : Word deg (256 : Fp) := by
    have : (UScalar.hcast .I64 params.DEGREE).val = 256 := by rw [UScalar.hcast_val_eq, degree_val]; decide
    simpa [this] using hg
  step as ⟨m, hm⟩
  have hm : m.val = σ.plan.n / 256 := by simp at hm; omega
  have em : 256 * m.val = σ.plan.n := by omega
  rw [go_opt, ← hm]
  refine Runs.bind (elements_loop m s.plan s.slots _ hd form (by omega) _ (X := V) (by simpa using hv) _ hg h.slots.1 rfl rfl (by omega) (by omega)
    (f.lasting.2.2.1.trans em.symm) (by omega)) fun ⟨p, sq, form', sent⟩ hw _ ⟨g1, g2, g3, g4⟩ => Runs.some ?_
  dsimp only at g1 g2 g3 g4; subst g1 g3
  rw [em, show s.plan.opened.val = σ.plan.opened from congrArg Plan.opened h.plan] at g2 g4
  rw [bits] at g4
  simp only [Std.uncurry_apply_pair, ct.open_slice, bind_tc_ok]
  refine spec_bind (MoulinUnaided.Wire.write_words ?_ (by omega) _ (by have := nats_length' g4; rw [each_length] at this; simpa [count] using this) ?_ ?_) fun out ho => (spec_ok _).2 ?_
  · have : σ.plan.n * productBits σ.size ≤ 16384 * 50 := Nat.mul_le_mul n bs.2
    rw [hf]; exact ⟨by dsimp only; omega, by dsimp only; omega, fun _ => ⟨by dsimp only; omega, le_rfl⟩⟩
  · intro z hz
    rw [deref_val, g4] at hz
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
    rw [bits]; exact Ring.topBits_lt ..
  · have : σ.plan.n * productBits σ.size ≤ 16384 * 50 := Nat.mul_le_mul n bs.2
    rw [hf]; simp [MoulinUnaided.Wire.Form.len]; omega
  refine went ⟨by rw [one_vec, ho, bits, deref_val, g4]; rfl, fun ps hp => ?_⟩
    { h with numbers := ⟨h.numbers.1, rfl, h.numbers.2.2⟩, draws := .none, integers := ⟨rfl, h.integers.2⟩, slots := ⟨h.slots.1, g2⟩
             residues := ⟨h.residues.1, h.residues.2.1, h.residues.2.2.1, .nil, h.residues.2.2.2.2⟩, fine :=
      { f with keys := by simpa [st, Sess.size] using f.keys, phase := nofun, z := by simpa [st] using f.z, verdict := nofun, squares := fun _ => by dsimp only; exact each_length .. } }
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [Plan.fields, sent_plain (hp ▸ show σ.pairs.place < σ.size from h.pairs.2.2.2.2.1) (.inr ⟨_, _, rfl⟩), MoulinUnaided.Wire.Form.len, each_length]

end Refine.GlazeLasting.Session
