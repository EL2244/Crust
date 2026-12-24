import Rust.GlazeLastingSession.Funs
import Refine.GlazeLasting.Proof.Session.Base
import Refine.GlazeLasting.Proof.Use.Ring
import Refine.GlazeLasting.Proof.Use.Streams
/-! # The loops of Multiply and of its reply -/
noncomputable section
namespace Refine.GlazeLasting.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open _root_.Moulin (Fp)
open MoulinUnaided (secret_new secret_deref secret_push Word)
open MoulinUnaided.Engine (push_loop set_loop push_val)
open MoulinUnaided.Wire (Holding)
open MoulinUnaided.Ring (big)

theorem mut_eq {T : Type} (i : moulin_core.secret.Wipe T) (v : T) :
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut i v = ok (v, fun t => t) := rfl
theorem size32 : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
theorem word_at {l : List U64} {v : List Fp} (h : Holding l v) {i} (hi : i < l.length) : Word l[i] v[i]! := by
  have := h.size_eq
  have e := get_of_map (f := UScalar.val) h hi
  rw [getElem!_pos (List.map _ v) i (by simp; omega), List.getElem_map] at e
  rw [getElem!_pos v i (by omega)]; exact e
theorem holding_of {l : List U64} {n} {f : ℕ → Fp} (e : l.length = n) (h : ∀ i < n, Word l[i]! (f i)) : Holding l ((List.range n).map f) := by
  unfold Holding; rw [List.map_map]; exact map_of_get (f := UScalar.val) e h
theorem holding_push {l : List U64} {v : List Fp} {a x} (h : Holding l v) (ha : Word a x) : Holding (l ++ [a]) (v ++ [x]) :=
  MoulinUnaided.Wire.holding_append h (by simpa [Holding, nats, Word] using ha)

variable [glaze_lasting.Ext]
theorem phase_loop [Arith.Laws] (n : Usize) (ph : alloc.vec.Vec I64) (v : alloc.vec.Vec zq.Zq) (hv : v.val = []) (hn : ph.val.length = n.val) (few : n.val ≤ 16384) :
    session.Session.crossed_loop0 ⟨0#usize, n⟩ ph v ⦃ r => AreZ r.val ((ph.val.map (·.val)).map Int.cast) ⦄ := by
  have := size32
  unfold session.Session.crossed_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec zq.Zq) => AreZ r.val (((ph.val.map (·.val)).map Int.cast).take k)) _ _ _ _ (by simp) (by simp [hv, AreZ]) ?_ ?_
  · intro i it it' r hi e h
    have lr : r.val.length = i.val := by have := h.length; simp at this; omega
    simp only [session.Session.crossed_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref]
    step as ⟨a, ha⟩; step as ⟨z, hz⟩
    refine spec_bind (secret_push _ _ _ (by omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hu, List.take_add_one]
    simpa [show i.val < ph.val.length by omega, ← ha] using h.push hz
  · intro it it' r e h
    simp only [session.Session.crossed_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp; omega)] at h⟩
omit [glaze_lasting.Ext] in
theorem cross_loop [Arith.Laws] (n place : Usize) {w c} (hw : IsZ w c) (out ct ax ph : alloc.vec.Vec zq.Zq) {O C A H} (ho : AreZ out.val O) (hc : AreZ ct.val C)
    (ha : AreZ ax.val A) (hh : AreZ ph.val H) (l1 : out.val.length = n.val) (l2 : ct.val.length = n.val) (l3 : ax.val.length = n.val) (l4 : ph.val.length = n.val) :
    session.Session.crossed_loop1 ⟨0#usize, n⟩ place w out ct ax ph ⦃ r => AreZ r.val (O.mapIdx fun k x =>
      x * c - 2 * C[k]! * A[k]! - H[k]! ^ 2 + if place.val = 0 then C[k]! ^ 2 else 0) ∧ r.val.length = n.val ⦄ := by
  unfold session.Session.crossed_loop1
  refine set_loop (fun v : alloc.vec.Vec zq.Zq => v.val) (fun k x => IsZ x (O[k]! * c - 2 * C[k]! * A[k]! - H[k]! ^ 2 + if place.val = 0 then C[k]! ^ 2 else 0))
    (fun _ => True) _ _ _ l1.symm trivial ?_ ?_
  · intro i it it' t hi e _ len same
    simp only [session.Session.crossed_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, mut_eq]
    refine spec_bind (Pₘ := fun f => IsZ f (if place.val = 0 then C[i.val]! else 0)) ?_ fun f hf => ?_
    · split
      · next q => step as ⟨a, e⟩; rw [if_pos (by simp [q]), e]; exact hc.get _
      · next q => rw [if_neg fun z => q (by scalar_tac)]; exact (spec_ok _).2 isZ_zero
    step as ⟨z, ez⟩
    have hz : IsZ z O[i.val]! := by
      have := ho.get! (i := i.val) (by omega); rwa [← same, getElem!_pos t.val i.val (by omega), ← ez] at this
    refine spec_bind (Arith.Laws.mul hz hw) fun z1 h1 => ?_
    step as ⟨z2, e2⟩; step as ⟨z3, e3⟩
    have h2 : IsZ z2 C[i.val]! := e2 ▸ hc.get _
    have h3 : IsZ z3 A[i.val]! := e3 ▸ ha.get _
    refine spec_bind (Arith.Laws.sub hf h3) fun z4 h4 => ?_
    step as ⟨z5, e5⟩
    refine spec_bind (Arith.Laws.sub h4 (e5 ▸ ha.get _)) fun z6 h6 => spec_bind (Arith.Laws.mul h2 h6) fun z7 h7 => spec_bind (Arith.Laws.add h1 h7) fun z8 h8 => ?_
    step as ⟨z9, e9⟩; step as ⟨z10, e10⟩
    refine spec_bind (Arith.Laws.mul (e9 ▸ hh.get _) (e10 ▸ hh.get _)) fun z11 h11 => spec_bind (Arith.Laws.sub h8 h11) fun z12 h12 => ?_
    step as ⟨u, back, hu, hback⟩
    refine ⟨_, z12, rfl, by simp [hback], h12.congr ?_⟩
    split <;> ring
  · intro it it' t e _ len all
    simp only [session.Session.crossed_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have lo := ho.length
    refine (spec_ok _).2 ⟨_, rfl, AreZ.of_get (by simp; omega) fun i hi => ?_, len⟩
    have := all i (by omega)
    rwa [getElem!_pos (List.mapIdx _ O) i (by simp; omega), List.getElem_mapIdx, ← getElem!_pos O i (by omega)]

/-- The masks of hidden squares in one element, and the values that the product aims at. -/
theorem hidden_loop (p : session.Plan) (slots sq w : alloc.vec.Vec U64) {d} (hd : Word d (256 : Fp)) (j : Usize) {S Sq W : List Fp}
    (hs : Holding slots.val S) (hq : Holding sq.val Sq) (hw : Holding w.val W) (lw : W.length = 256) (lq : Sq.length ≤ 16384)
    (in1 : 256 * j.val + 256 ≤ p.opened.val.length) (in2 : 256 * j.val + 256 ≤ S.length) (few : S.length ≤ 16384) :
    let hid (i : ℕ) : Fp := if p.opened.val[256 * j.val + i]! then 0 else W[i]! * 256
    session.Session.multiply_loop0_loop0 ⟨0#usize, params.DEGREE⟩ p slots sq d j w ⦃ r => r.1 = p ∧
      Holding r.2.1.val (Sq ++ (List.range 256).map fun i => -hid i) ∧ Holding r.2.2.val ((List.range 256).map fun i => S[256 * j.val + i]! ^ 2 + hid i) ⦄ := by
  intro hid
  have := size32; have := degree_val; have ls := hs.size_eq; have l0 := hw.size_eq
  unfold session.Session.multiply_loop0_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec U64 × alloc.vec.Vec U64) => Holding r.1.val (Sq ++ (List.range k).map fun i => -hid i) ∧ r.2.val.length = 256 ∧
    ∀ i < 256, Word r.2.val[i]! (if i < k then S[256 * j.val + i]! ^ 2 + hid i else W[i]!)) _ _ _ _ (by simp) ⟨by simpa using hq, l0.trans lw, fun i hi => ?_⟩ ?_ ?_
  · rw [if_neg (by simp), getElem!_pos w.val i (by omega)]; exact word_at hw _
  · rintro i it it' ⟨a, b⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < 256 := by omega
    dsimp only at h1 h2 h3
    have la : a.val.length ≤ 16384 + 256 := by have := h1.size_eq; simp at this; omega
    simp only [session.Session.multiply_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, mut_eq]
    step as ⟨m, hm⟩; step as ⟨t, ht⟩
    have et : t.val = 256 * j.val + i.val := by rw [ht, hm]; simp
    step as ⟨o, ho⟩
    have eo : p.opened.val[256 * j.val + i.val]! = o := by rw [ho, ← et, getElem!_pos p.opened.val t.val (by omega)]
    refine spec_bind (Pₘ := fun f => Word f (hid i.val)) ?_ fun f hf => ?_
    · simp only [hid, eo]; split
      · exact (spec_ok _).2 MoulinUnaided.fp_zero
      · step as ⟨x, hx⟩
        have := h3 _ hi; rw [if_neg (lt_irrefl _), getElem!_pos b.val i.val (by omega), ← hx] at this
        exact MoulinUnaided.fp_mul this hd
    refine spec_bind (MoulinUnaided.fp_neg hf) fun g hg => spec_bind (secret_push _ _ _ (by omega)) fun a' ha' => ?_
    step as ⟨x, hx⟩; step as ⟨y, hy⟩
    have wx : Word x S[256 * j.val + i.val]! := by rw [hx, ← et]; exact word_at hs _
    have wy : Word y S[256 * j.val + i.val]! := by rw [hy, ← et]; exact word_at hs _
    refine spec_bind (MoulinUnaided.fp_mul wx wy) fun u hu => spec_bind (MoulinUnaided.fp_add hu hf) fun v hv => ?_
    step as ⟨z, back, hz, hback⟩
    refine ⟨_, rfl, by rw [ha', List.range_succ, List.map_append, ← List.append_assoc]; exact holding_push h1 hg, by simp [hback, h2], fun k hk => ?_⟩
    by_cases c : k = i.val
    · subst c; simpa [hback, h2, hi, pow_two] using hv
    · have := h3 k hk
      simp only [hback, alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] at this ⊢
      simpa only [show k < i.val + 1 ↔ k < i.val by omega] using this
  · rintro it it' ⟨a, b⟩ e ⟨h1, h2, h3⟩
    simp only [session.Session.multiply_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa using h1, holding_of h2 fun i hi => by simpa [hi] using h3 i hi⟩
/-- The top bits of one element. -/
theorem tops_loop [Arith.Laws] [Streams.Laws] [Ring.Slots] (form : moulin_core.pack.Vector) (hb : form.bits.val ≤ 52) (x : alloc.vec.Vec zq.Zq) {X} (hx : AreZ x.val X)
    (sent : alloc.vec.Vec U64) (ls : sent.val.length ≤ 16384) (j : Usize) (in1 : 256 * j.val + 256 ≤ X.length) (few : X.length ≤ 16384)
    (mask : alloc.vec.Vec moulin_mpc.ring.int192.I192) {M} (hm : mask.val.map big = M) (lm : M.length = 256) (sm : ∀ a ∈ mask.val, |big a| < 2 ^ 190)
    (target : alloc.vec.Vec U64) {T : List Fp} (ht : Holding target.val T) (lt : T.length = 256) :
    session.Session.multiply_loop0_loop1 ⟨0#usize, params.DEGREE⟩ form x sent j mask target ⦃ r => r.1 = form ∧ nats r.2.val = nats sent.val ++
      (List.range 256).map fun i => Ring.topBits (X[256 * j.val + i]! + (Draws.near M[i]! T[i]! : ℤ)) form.bits.val ⦄ := by
  have := size32; have := degree_val; have l1 := hx.length; have l2 := ht.size_eq
  have l3 : mask.val.length = 256 := by simpa [← hm] using lm
  unfold session.Session.multiply_loop0_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec U64) => nats r.val = nats sent.val ++
    (List.range k).map fun i => Ring.topBits (X[256 * j.val + i]! + (Draws.near M[i]! T[i]! : ℤ)) form.bits.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e h
    have hi : i.val < 256 := by omega
    have lr : r.val.length ≤ 16384 + 256 := by have := congrArg List.length h; simp [nats] at this; omega
    simp only [session.Session.multiply_loop0_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref]
    step as ⟨m, hm'⟩; step as ⟨t, et⟩
    have et : t.val = 256 * j.val + i.val := by rw [et, hm']; simp
    step as ⟨z, hz⟩; step as ⟨a, ha⟩; step as ⟨f, hf⟩
    refine spec_bind (Streams.Laws.near a (hf ▸ word_at ht _) (sm _ (ha ▸ List.getElem_mem _))) fun b hb' => spec_bind (Arith.Laws.from_big b) fun z1 h1 =>
      spec_bind (Arith.Laws.add (hz ▸ hx.get _) h1) fun pf hpf => spec_bind (Ring.Slots.topBits pf _ _ hpf hb) fun y hy =>
      spec_bind (push_val _ _ (by omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.range_succ, List.map_append, ← List.append_assoc, ← h, hu]
    simp only [nats, List.map_append, List.map_singleton, hy, hb', et, ha, get_of_map hm (show i.val < mask.val.length by omega)]
  · intro it it' r e h
    simp only [session.Session.multiply_loop0_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa using h⟩
omit [glaze_lasting.Ext] in
/-- Each hidden slot gains its value. -/
theorem gains_loop (n : Usize) (sq vals : alloc.vec.Vec U64) (hid : alloc.vec.Vec Usize) {Sq V : List Fp} {H} (hq : Holding sq.val Sq) (hv : Holding vals.val V)
    (hh : nats hid.val = H) (nd : H.Nodup) (inside : ∀ k ∈ H, k < Sq.length) (hn : n.val = H.length) (lv : H.length ≤ V.length) :
    session.Session.multiplied_loop ⟨0#usize, n⟩ sq hid vals ⦃ r => Holding r.val (Sq.mapIdx fun k x => if k ∈ H then x + V[H.idxOf k]! else x) ⦄ := by
  have l1 := hq.size_eq; have l2 := hv.size_eq
  have l3 : hid.val.length = H.length := by simp [← hh, nats]
  unfold session.Session.multiplied_loop
  refine index_loop _ (fun i (r : alloc.vec.Vec U64) => r.val.length = Sq.length ∧
    ∀ k < Sq.length, Word r.val[k]! (if k ∈ H.take i then Sq[k]! + V[H.idxOf k]! else Sq[k]!)) _ _ _ _ (by simp) ⟨l1, fun k hk => ?_⟩ ?_ ?_
  · rw [if_neg (by simp), getElem!_pos sq.val k (by omega)]; exact word_at hq _
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < H.length := by omega
    simp only [session.Session.multiplied_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, mut_eq]
    step as ⟨a, ha⟩
    have ea : a.val = H[i.val] := by rw [ha, get_of_map (f := UScalar.val) hh, getElem!_pos H i.val hi]
    have lt := inside _ (List.getElem_mem hi)
    have fresh : H[i.val] ∉ H.take i.val := fun c => by
      obtain ⟨k, hk, q⟩ := List.getElem_of_mem c
      simp only [List.length_take, List.getElem_take] at hk q
      have := (List.Nodup.getElem_inj_iff nd).1 q; omega
    step as ⟨f, hf⟩; step as ⟨g, hg⟩
    have wf : Word f Sq[H[i.val]]! := by
      have := h2 _ lt; rwa [if_neg fresh, ← ea, getElem!_pos r.val a.val (by omega), ← hf, ea] at this
    refine spec_bind (MoulinUnaided.fp_add wf (hg ▸ word_at hv _)) fun u hu => ?_
    step as ⟨a', ha'⟩
    obtain rfl : a' = a := by rw [ha, ha']
    step as ⟨z, back, hz, hback⟩
    refine ⟨_, rfl, by simp [hback, h1], fun k hk => ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hi]
    by_cases c : k = a'.val
    · subst c
      rw [if_pos (List.mem_append_right _ (by simp [ea])), hback, ea, List.Nodup.idxOf_getElem nd]
      simpa [← ea, h1, hk] using hu
    · have := h2 k hk
      simp only [hback, alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] at this ⊢
      simpa [← ea, c] using this
  · rintro it it' r e ⟨h1, h2⟩
    simp only [session.Session.multiplied_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hn, List.take_length] at h2
    have := holding_of h1 h2
    convert this using 1
    exact List.ext_getElem (by simp) fun k p q => by
      have : k < Sq.length := by simpa using p
      simp [this]

end Refine.GlazeLasting.Session
