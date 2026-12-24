import Refine.GlazeLasting.Proof.Session.Early
/-! # The reply to the early test -/
noncomputable section
namespace Refine.GlazeLasting.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open Common (Bytes)
open Glaze (Runs Words64)
open MoulinUnaided (secret_new secret_deref)
open MoulinUnaided.Wire (Came)

set_option maxRecDepth 8000
variable [X : glaze_lasting.Ext] [Arith.Laws] {s : session.Session} {σ : Sess}
omit X in
theorem less_loop (z : alloc.vec.Vec I128) (chi : alloc.vec.Vec zq.Zq) {Z C} (hz : z.val.map (·.val) = Z) (hc : AreZ chi.val C) (lz : Z.length = 48) (lc : C.length = 48)
    {o O} (ho : IsZ o O) : session.Session.test_early_loop0 ⟨0#usize, params.MASKS⟩ z chi o ⦃ r => IsZ r (O - ∑ k ∈ range 48, C[k]! * (Z[k]! : ZQ)) ⦄ := by
  have := masks_val; have := hc.length
  have : z.val.length = 48 := by simpa [← hz] using lz
  unfold session.Session.test_early_loop0
  refine index_loop _ (fun i r => IsZ r (O - ∑ k ∈ range i, C[k]! * (Z[k]! : ZQ))) _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
  · intro i it it' r hi e h
    simp only [session.Session.test_early_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ha⟩; step as ⟨b, hb⟩
    refine spec_bind (Arith.Laws.from_i128 b) fun c h1 => spec_bind (Arith.Laws.mul (ha ▸ hc.get _) h1) fun d h2 => spec_bind (Arith.Laws.sub_assign h h2) fun u h3 =>
      (spec_ok _).2 ⟨_, rfl, h3.congr ?_⟩
    rw [sum_range_succ, hb, get_of_map (f := fun x : I128 => x.val) hz]; ring
  · intro it it' r e h
    simp only [session.Session.test_early_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

/-- The column test of partner k fails. -/
def fails (σ : Sess) (l : Loaded) (w : Early) (dg : Bytes) (m : List (List ZQ × Bytes)) (k : ℕ) : Bool :=
  decide (Trees.sums dg σ.partners[k]! σ.pairs.party [(l.verifier σ.partners[k]!).expected (Code.extend m[k]!.1)
    (opening σ w σ.weights[σ.others[k]!]! (l.verifier σ.partners[k]!).keys σ.keys[k]!)] ≠ m[k]!.2)
theorem tests_loop [Code.Laws] [Streams.Laws] [Trees.Laws] [Store.Laws] {L l} (h : SessionIs s σ) (st : σ.stage = 5) (hl : IsLoaded L l)
    (inside : ∀ j ∈ σ.pairs.set, j < l.store.n) (own : l.store.party = σ.pairs.party) (dg : Std.Array U8 64#usize) {e w} (he : EarlyIs e w)
    (lw : w.chi.length = 48 ∧ w.lasting.length = 683) (ms : alloc.vec.Vec (alloc.vec.Vec zq.Zq × alloc.vec.Vec U8)) {m}
    (hm : List.Forall₂ (fun a b => AreZ a.1.val b.1 ∧ bytes a.2.val = b.2) ms.val m) (lm : m.length = σ.others.length ∧ ∀ y ∈ m, y.1.length = 23)
    (others partners : alloc.vec.Vec Usize) (ho : nats others.val = σ.others) (hq : nats partners.val = σ.partners) (failed : alloc.vec.Vec U64)
    (lf : failed.val.length = σ.others.length) {o O} (hO : IsZ o O) :
    session.Session.test_early_loop1 ⟨0#usize, partners.len⟩ s.pairs.set s.pairs.place s.pairs.keys s.plan s.weights s.keys s.verdict L dg ms e.lasting e.fresh
      others partners failed o ⦃ r => (r.1.val[1]!.val = 0 ↔ ∀ k < σ.others.length, fails σ l w (bytes dg.val) m k = false) ∧ r.2.1.val.length = σ.others.length ∧
        (∀ k < σ.others.length, decide (r.2.1.val[k]!.val ≠ 0) = fails σ l w (bytes dg.val) m k) ∧ IsZ r.2.2 (O + (m.map fun x => Code.total x.1).sum) ⦄ := by
  have hp := h.pairs; have f := h.fine
  have pl : σ.pairs.place < σ.size := hp.2.2.2.2.1; have cn := others_count pl; have lo := nats_length ho; have lq := nats_length hq
  have lP : σ.partners.length = σ.others.length := by simp [Sess.partners]
  have ks := f.keys; rw [if_neg (by omega)] at ks
  have sm := f.plan.small; have l1 := hm.length_eq; have l2 := h.keys.length_eq; have l3 := h.residues.1.length; have l4 := f.lasting.1
  unfold session.Session.test_early_loop1
  refine index_loop _ (fun i (r : Std.Array U64 2#usize × alloc.vec.Vec U64 × zq.Zq) => (r.1.val[1]!.val = 0 ↔ ∀ k < i, fails σ l w (bytes dg.val) m k = false) ∧
      r.2.1.val.length = σ.others.length ∧ (∀ k < i, decide (r.2.1.val[k]!.val ≠ 0) = fails σ l w (bytes dg.val) m k) ∧
      IsZ r.2.2 (O + ((m.take i).map fun x => Code.total x.1).sum)) _ _ _ _ (by simp)
    ⟨by simpa using h.verdict.2.2 (f.verdict (by omega)), lf, by simp, by simpa using hO⟩ ?_ ?_
  · rintro i it it' ⟨v, u, z⟩ hi e' ⟨h1, h2, h3, h4⟩
    have hi : i.val < σ.others.length := by simp at hi; omega
    have at' := others_at pl hi
    dsimp only at h1 h2 h3 h4
    simp only [session.Session.test_early_loop1.body, e', bind_tc_ok, Std.uncurry_apply_pair, lift, secret_deref, secret_mut]
    step as ⟨p, ep⟩
    have ep : p.val = σ.partners[i.val]! := ep ▸ nats_get hq _
    refine spec_bind (toward_part hl hp inside own at'.1 at'.2 p (ep.trans (partners_at hi))) fun ⟨pr, vr⟩ ⟨_, g2, _, g4⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    step as ⟨K, eK⟩
    have hK : IsTable K.keys σ.keys[i.val]! := eK ▸ forall₂_at h.keys _
    have lK := ks.2.1 σ.keys[i.val]! (by rw [getElem!_pos σ.keys _ (by omega)]; exact List.getElem_mem _)
    refine spec_bind (dots_one he.2.2.1 lw.2 g2.keys g4) fun d ⟨d0, hd⟩ => ?_
    step as ⟨ov, eo⟩; step as ⟨j, ej⟩
    have ej : j.val = σ.others[i.val]! := ej ▸ nats_get ho _
    step as ⟨c, ec⟩
    have hc : IsZ c σ.weights[σ.others[i.val]!]! := by rw [ec, ← ej]; exact h.residues.1.get _
    step as ⟨d', ed⟩
    obtain rfl : d' = d := ed.trans eo
    step as ⟨a, ea⟩
    refine spec_bind (Code.Laws.dot _ _ _ _ 0#usize he.2.2.2 hK (by rw [Code.encode_length, lw.1, lK]; simp; omega) (by simp [lw.1])) fun x hx => spec_bind (scaled_spec hc (ea ▸ hd) hx) fun x1 hx1 =>
      spec_bind (rows_spec (h.plan ▸ f.plan)) fun rows hr => ?_
    rw [h.plan] at hr
    refine spec_bind (Code.Laws.row _ _ rows hK (by omega)) fun y hy => spec_bind (scaled_spec isZ_one hy hx1) fun ky hky => ?_
    have hky : IsCols ky (opening σ w σ.weights[σ.others[i.val]!]! (l.verifier p.val).keys σ.keys[i.val]!) := hky.congr (by rw [one_smul, add_comm, hr]; rfl)
    have hM := forall₂_at hm (i := i.val) (by omega)
    have lM := lm.2 m[i.val]! (by rw [getElem!_pos m _ (by omega)]; exact List.getElem_mem _)
    step as ⟨a1, b1, e1⟩
    have ha1 : AreZ a1.deref.val m[i.val]!.1 := by rw [deref_val]; have := hM.1; rwa [← e1] at this
    refine spec_bind (Code.Laws.extend _ _ ha1 lM.ge) fun ex hex => spec_bind (Trees.Laws.expected _ _ _ _ _ _ g2 hex hky) fun du hdu => ?_
    step as ⟨p', ep'⟩
    have ep' : p'.val = σ.partners[i.val]! := ep' ▸ nats_get hq _
    refine spec_bind (Streams.Laws.own hp) fun me hme => spec_bind (Trees.Laws.hash _ p' me _ [_] (by simp) (show List.Forall₂ IsCols [du] _ from .cons hdu .nil) (by simp)) fun hs hhs => ?_
    step as ⟨a2, b2, e2⟩
    have hb2 : bytes b2.deref.val = m[i.val]!.2 := by rw [deref_val]; have := hM.2; rwa [← e2] at this
    refine spec_bind (Trees.Laws.differ hs _) fun df hdf => ?_
    have key : decide (df.val ≠ 0) = fails σ l w (bytes dg.val) m i.val := by
      rw [hhs, hb2, ep', hme, ep, Array.val_to_slice] at hdf
      simp only [fails, ne_eq, hdf]
    step as ⟨_, back, _, hback⟩
    step as ⟨t, et⟩
    · simp [hback]; omega
    obtain rfl : t = df := by simp [et, hback]
    step as ⟨q, eq⟩; step as ⟨v', ev⟩
    step as ⟨a3, b3, e3⟩
    have ha3 : AreZ a3.deref.val m[i.val]!.1 := by rw [deref_val]; have := hM.1; rwa [← e3] at this
    refine spec_bind (Code.Laws.total _ _ ha3 lM.ge) fun tt htt => spec_bind (Arith.Laws.add_assign h4 htt) fun z' hz' => spec_bind (cols_wipe _) fun _ _ =>
      spec_bind (array_wipe _ cols_wipe _) fun _ _ => (spec_ok _).2 ⟨_, rfl, ?_, by simp [hback, h2], fun k hk => ?_, hz'.congr ?_⟩
    · have : v'.val[1]! = q ||| t := by have two : v.val.length = 2 := v.property; rw [ev]; simp [two]
      rw [this, UScalar.val_or, Nat.or_eq_zero_iff, Nat.forall_lt_succ_right, ← h1, ← key, eq, getElem!_pos v.val 1 (by scalar_tac)]; simp
    · by_cases c : k = i.val
      · subst c; simpa [hback, h2, hi] using key
      · rw [← h3 k (by omega)]
        simp only [hback, alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
    · rw [List.take_add_one, List.getElem?_eq_getElem (show i.val < m.length by omega), getElem!_pos m _ (by omega), List.map_append, List.sum_append, add_assoc]; simp
  · rintro it it' ⟨v, u, z⟩ e' g
    simp only [session.Session.test_early_loop1.body, e', bind_tc_ok, Std.uncurry_apply_pair]
    rw [show partners.len.val = σ.others.length by simp; omega, List.take_of_length_le lm.1.le] at g
    exact (spec_ok _).2 ⟨_, rfl, g⟩

variable (w : Words64)
include w
theorem testEarly_law [Code.Laws] [Streams.Laws] [Trees.Laws] [Store.Laws] {L l} (dg : Std.Array U8 64#usize) {Y y} (i : Usize) (h : SessionIs s σ) (hl : IsLoaded L l)
    (on : σ.On l) (hy : Came Y y σ.size i.val (σ.plan.fields σ.size .early)) :
    Runs (s.test_early L dg Y i) (testEarly σ l (bytes dg.val) y i.val).run fun r y =>
      Goes σ 6 (fun w x => IsWrite w x.1 ∧ IsLoaded r.2.2 x.2 ∧ ∃ failed, x = l.mark σ.partners failed) r.1 r.2.1 y ∧ ∀ e, y = .error e → r.2.2 = L := by
  have f := h.fine; have n := f.plan.2.2.1; have pl : σ.pairs.place < σ.size := h.pairs.2.2.2.2.1; have cn := others_count pl; have q := PairsIs.at h.pairs
  have := tag_val; have := big_size; have sm := f.plan.small; have sz := f.size
  unfold session.Session.test_early testEarly
  refine turn_gate h.numbers.2.1 5#u8 (fun e => by simp [residual_err, stopped h.plan, ended]) fun st => ?_
  have st : σ.stage = 5 := st
  refine gate (spec_mono (admitted_spec (s := ended s) h.pairs h.numbers.1 hl) fun _ => alike_of) (fun e _ => by simp [residual_err, stopped h.plan, ended]) fun _ _ ad _ => ?_
  obtain ⟨same, inside⟩ := admits_inside ad
  refine Runs.step (spec_mono (MoulinUnaided.Wire.private_spec (wide_of w) hy.landed (List.getElem?_eq_some_iff.1 (hy.fits 0 _ rfl).1).1) fun x hx => Runs.step ?_)
  step as ⟨n1, e1⟩
  refine Runs.step ?_; step as ⟨n2, e2⟩
  refine Runs.step ?_; step as ⟨n3, e3⟩
  refine Runs.step ?_; step as ⟨n4, e4⟩
  refine Runs.step ?_; step as ⟨n5, e5⟩
  have rd := read_spec (s := ended s) (σ := σ) h.pairs session.EARLY dg x n4 n5 (by omega) (by omega)
  rw [hx, show n4.val = 476 by omega, e5, show session.EARLY.val = 5 by simp [session.EARLY]] at rd
  refine gate rd (fun e _ => by simp [residual_err, stopped h.plan, ended]) fun ms m hm' hm => ?_
  have lm := read_shape hm'
  simp only [ended]
  refine gate (due_alike h.early) (fun e _ => by simp [residual_err, stopped h.plan]) fun e W hW he => Runs.some ?_
  have lW := f.early W (due_ok hW)
  refine spec_bind (others_spec (σ := σ) h.pairs) fun o ho => spec_bind (partners_spec (σ := σ) h.pairs) fun ps hps => ?_
  have lP : ps.val.length = σ.others.length := by simpa [Sess.partners] using nats_length hps
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z0 ⟨_, lz⟩ => ?_
  simp only [secret_new, secret_deref, secret_mut, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (pads_spec (h.plan ▸ f.plan)) fun k hk => ?_
  rw [h.plan] at hk
  have ld := h.residues.2.2.2.2.2.length; have := f.lasting.2.2.2.2
  have a1 : σ.plan.pads * (σ.pairs.place + 1) ≤ σ.plan.pads * σ.size := Nat.mul_le_mul_left _ pl
  have a2 : σ.plan.pads * σ.size ≤ 641 * 32 := Nat.mul_le_mul (by omega) sz.2
  rw [Nat.mul_succ] at a1; rw [Nat.mul_comm] at this
  refine spec_bind (Usize.mul_spec (by rw [hk, q.2.1]; omega)) fun t et => ?_
  rw [hk, q.2.1] at et
  step as ⟨z, ez⟩
  have hz : IsZ z σ.pads[σ.plan.pads * σ.pairs.place]! := by rw [ez, ← et]; exact h.residues.2.2.2.2.2.get _
  have ks := f.keys; rw [if_neg (by omega)] at ks
  have hz' := f.z; rw [if_neg (by omega)] at hz'
  have lb : e.back.val.length = σ.plan.n := he.2.1.length.trans lW.2.1
  have lr : s.rest.val.length = σ.plan.n := h.residues.2.2.1.length.trans ks.2.2
  refine spec_bind (Arith.Laws.dot _ _ (deref_val e.back ▸ he.2.1) (deref_val s.rest ▸ h.residues.2.2.1) (by simp [lb, lr]) (by simp [lb]; omega)) fun d hd =>
    spec_bind (Arith.Laws.add hz hd) fun o1 h1 => spec_bind (less_loop _ _ h.integers.2.2 he.1 hz'.1 lW.1 h1) fun o2 h2 =>
    spec_bind (tests_loop h st hl inside (on same.symm) dg he ⟨lW.1, lW.2.2⟩ ms hm lm o ps ho hps z0 (by simpa [lP] using lz) h2) fun ⟨v, fl, o3⟩ ⟨g1, g2, g3, g4⟩ => ?_
  dsimp only at g1 g2 g3 g4
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Arith.Laws.any g4) fun an han => ?_
  step as ⟨v', ev⟩
  have eF : fl.deref.val.map (fun x : U64 => decide (x.val ≠ 0)) = (List.range m.length).map (fails σ l W (bytes dg.val) m) := by
    rw [deref_val, lm.1]; exact map_of_get g2 g3
  refine spec_bind (Store.Laws.mark ps.deref fl.deref hl (fun j hj => ?_) (by simp [g2, lP])) fun ⟨wr, L'⟩ hmark => (spec_ok _).2 ⟨?_, nofun⟩
  · have : j.val ∈ σ.partners := hps ▸ List.mem_map_of_mem (by simpa using hj)
    obtain ⟨a, ha, e⟩ := List.mem_map.1 this
    have := (others_mem.1 ha).1
    exact e ▸ h.pairs.2.2.1 _ (by rw [getElem!_pos σ.pairs.set a this]; exact List.getElem_mem _)
  rw [eF, deref_val, hps] at hmark
  have two : v.val.length = 2 := v.property
  refine went ⟨hmark.1, hmark.2, _, rfl⟩
    { h with numbers := ⟨h.numbers.1, rfl, h.numbers.2.2⟩, early := .none, verdict := ⟨?_, ?_⟩, fine :=
      { f with keys := by simpa [st, Sess.size] using f.keys, phase := fun _ => by simpa [st] using f.phase, z := by simpa [st] using f.z
               early := nofun, verdict := nofun, squares := nofun } } ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have : v'.val[0]! = an := by rw [ev]; simp [two]
    dsimp only
    rw [this, han, show e.back.deref.length = σ.plan.n by simp [lb], decide_eq_false_iff_not, not_not]
    constructor <;> intro c <;> linear_combination c
  · have : v'.val[1]! = v.val[1]! := by rw [ev]; simp
    dsimp only
    rw [this, g1, decide_eq_false_iff_not, ← lm.1]
    show _ ↔ ¬ true ∈ (List.range m.length).map (fails σ l W (bytes dg.val) m)
    simp

end Refine.GlazeLasting.Session
