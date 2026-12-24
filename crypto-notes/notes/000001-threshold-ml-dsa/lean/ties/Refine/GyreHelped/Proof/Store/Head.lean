import Refine.GyreHelped.Proof.Store.Calls
import Refine.GyreHelped.Proof.Key
import Refine.GyreHelped.Proof.Bridge
import Refine.GyreHelpedBatch.Proof.Image
/-! # The head and the MAC -/
noncomputable section
namespace Refine.GyreHelped.Store
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Classical
open gyre_helped
open List (ofFn)

theorem same_spec (p p' : Slice U8) : wire.same p p' ⦃ r => r = true ↔ p.val = p'.val ⦄ := by
  unfold wire.same wire.same_loop
  dsimp only
  split
  · refine (spec_ok _).2 ⟨by simp, fun e => ?_⟩
    have : p.val.length = p'.val.length := by rw [e]
    scalar_tac
  have hl : p.val.length = p'.val.length := by scalar_tac
  refine spec_bind (index_loop _ (fun k (d : U8) => d.val = 0 ↔ ∀ j < k, p.val[j]! = p'.val[j]!)
    (fun d : U8 => d.val = 0 ↔ p.val = p'.val) _ _ _ (by simp) (by simp) ?_ ?_) fun d hd => ?_
  · intro i it it' d hi e h
    have hi : i.val < p.val.length := by simpa using hi
    simp only [wire.same_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step with slice_get as ⟨a, ha⟩
    step with slice_get as ⟨b, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, Nat.or_eq_zero_iff, h, Nat.forall_lt_succ_right, UScalar.val_xor, Nat.xor_eq_zero_iff, ← ha, ← hb]
    exact and_congr_right fun _ => ⟨UScalar.eq_of_val_eq, fun e => by rw [e]⟩
  · intro it it' d e h
    simp only [wire.same_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h.trans ⟨fun k => List.ext_getElem hl fun j h1 h2 => ?_, fun k j _ => by rw [k]⟩⟩
    have := k j (by simpa using h1)
    rwa [getElem!_pos _ j h1, getElem!_pos _ j h2] at this
  · simp only [ct.open, spec_ok, decide_eq_true_eq]
    rw [← hd]; exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩

@[step] theorem shape_at : store.SHAPE ⦃ r => r.val = 70 ⦄ := by unfold store.SHAPE store.KID; step*
@[step] theorem rho_at : store.RHO ⦃ r => r.val = 94 ⦄ := by unfold store.RHO; step*
@[step] theorem t_at : store.T ⦃ r => r.val = 126 ⦄ := by unfold store.T; step*
theorem n2_val : key.N2.val = 1536 := by simp [key.N2]
@[step] theorem head_at : store.HEAD ⦃ r => r.val = 4734 ⦄ := by
  have := n2_val
  have := usize_big
  unfold store.HEAD; step*

/-- The lengths and ranges that the head needs. -/
structure Fine (p : key.Public) : Prop where
  t : p.t.val.length = 1536 ∧ Low p.t.val
  shape : ∀ v ∈ (pinOf p).shape.val, v.val < 256 ^ 4
  sizes : p.holders.val ≤ 1024 ∧ p.helpers.val ≤ 128
theorem low_of {l : List U32} {n} {x : Fin n → Fq} (h : Holds l (ofFn x)) : l.length = n ∧ Low l :=
  let ⟨a, b⟩ := holds_exists.1 ⟨x, h⟩; ⟨a, fun v m => (b v m).trans (by decide)⟩
theorem fine {p P} (hp : IsPublic p P) : Fine p := by
  obtain ⟨a, b, c, d, e, f⟩ := hp.sizes
  have := P.signers; have := P.helpers
  refine ⟨low_of hp.t, fun v m => ?_, by omega⟩
  rw [show (pinOf p).shape.val = [p.holders, p.threshold, p.helpers, p.corrupt, p.lanes, p.level] by simp [pinOf, Array.make]] at m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
def sizes (p : key.Public) : Bytes := (pinOf p).shape.val.flatMap (le 4 ·.val)
theorem sizes_length (p) : (sizes p).length = 24 := (flat_length (w := 4) fun _ _ => le_length ..).trans (by simp)
theorem head_length {p} (h : Fine p) (r me) : (head r me p).length = 4734 := by
  have := sizes_length p
  simp only [head, List.length_append, le_length, bytes_length, triples_length, h.t.1, sizes] at *
  simp [this]
theorem head_iff {p} (h : Fine p) {b : Bytes} (hb : 4734 ≤ b.length) (r me) : cut b 0 4734 = head r me p ↔ cut b 0 1 = [1] ∧ cut b 1 1 = [r] ∧
    cut b 2 4 = le 4 me.val ∧ cut b 6 64 = bytes p.kid.val ∧ cut b 70 24 = sizes p ∧ cut b 94 32 = bytes p.rho.val ∧
    cut b 126 4608 = triples p.t.val := by
  have split : cut b 0 4734 = cut b 0 1 ++ cut b 1 1 ++ cut b 2 4 ++ cut b 6 64 ++ cut b 70 24 ++ cut b 94 32 ++ cut b 126 4608 := by
    rw [← cut_add b 0 1 1, ← cut_add b 0 2 4, ← cut_add b 0 6 64, ← cut_add b 0 70 24, ← cut_add b 0 94 32, ← cut_add b 0 126 4608]
  rw [split, show head r me p = [1] ++ [r] ++ le 4 me.val ++ bytes p.kid.val ++ sizes p ++ bytes p.rho.val ++ triples p.t.val from rfl]
  refine ⟨fun e => ?_, fun ⟨a, b, c, d, e, f, g⟩ => by rw [a, b, c, d, e, f, g]⟩
  obtain ⟨e, g⟩ := List.append_inj' e (by rw [cut_length (by omega), triples_length, h.t.1])
  obtain ⟨e, f⟩ := List.append_inj' e (by rw [cut_length (by omega)]; simp)
  obtain ⟨e, s⟩ := List.append_inj' e (by rw [cut_length (by omega), sizes_length])
  obtain ⟨e, d⟩ := List.append_inj' e (by rw [cut_length (by omega)]; simp)
  obtain ⟨e, c⟩ := List.append_inj' e (by rw [cut_length (by omega), le_length])
  obtain ⟨a, e⟩ := List.append_inj' e (by rw [cut_length (by omega)]; rfl)
  exact ⟨a, e, c, d, s, f, g⟩
theorem cut_head {p} (h : Fine p) (r me) (rest : Bytes) : cut (head r me p ++ rest) 0 4734 = head r me p :=
  List.take_left' (head_length h r me)
theorem numbers_inj {l l' : List Usize} (h : l.length = l'.length) (g : ∀ v ∈ l, v.val < 256 ^ 4) (g' : ∀ v ∈ l', v.val < 256 ^ 4)
    (e : l.flatMap (le 4 ·.val) = l'.flatMap (le 4 ·.val)) : l = l' :=
  flat_inj (w := 4) (fun _ _ => le_length ..) (fun _ _ a b e => UScalar.eq_of_val_eq (le_inj a b e)) h g g' e
theorem head_inj {p p' r r'} {me me' : Usize} (h : Fine p) (h' : Fine p') (m : me.val < 256 ^ 4) (m' : me'.val < 256 ^ 4)
    (e : head r me p = head r' me' p') : r = r' ∧ me = me' ∧ p.kid = p'.kid ∧ pinOf p = pinOf p' := by
  have whole := cut_head h r me []
  rw [List.append_nil] at whole
  obtain ⟨-, a, b, c, d, f, g⟩ := (head_iff h (head_length h r me).ge r me).1 whole
  obtain ⟨-, a', b', c', d', f', g'⟩ := (head_iff h' (head_length h r me).ge r' me').1 (whole.trans e)
  exact ⟨List.head_eq_of_cons_eq (a.symm.trans a'), UScalar.eq_of_val_eq (le_inj m m' (b.symm.trans b')),
    Aeneas.Std.Array.ext _ _ (bytes_injective (c.symm.trans c')), pin_ext.2 ⟨bytes_injective (f.symm.trans f'),
      triples_inj (h.t.1.trans h'.t.1.symm) h.t.2 h'.t.2 (g.symm.trans g'),
      congrArg nats (numbers_inj (by simp) h.shape h'.shape (d.symm.trans d'))⟩⟩

theorem put_head_spec {p} (h : Fine p) (role : U8) (me : Usize) (out : alloc.vec.Vec U8) (ho : out.val = []) :
    store.put_head p role me out ⦃ o => bytes o.val = head (byte role) me p ⦄ := by
  have := usize_big
  have len {o : alloc.vec.Vec U8} {b} (e : bytes o.val = b) : o.val.length = b.length := by rw [← e, bytes_length]
  unfold store.put_head store.put_head_loop
  simp only [lift, bind_tc_ok, show p.shape = ok (pinOf p).shape from rfl]
  step as ⟨o1, e1⟩
  step as ⟨o2, e2⟩
  rw [e1, ho] at e2
  step with put_number_spec me o2 (by rw [e2]; simp; omega) as ⟨o3, e3⟩
  have l3 : o3.val.length = 6 := by rw [len e3, e2]; simp
  step as ⟨o4, e4⟩
  have l4 : o4.val.length = 70 := by rw [e4]; simp [l3]
  refine spec_bind (put_loop _ (fun v : Usize => le 4 v.val) (pinOf p).shape.val 6#usize (by simp) o4
    (by have := sizes_length p; unfold sizes at this; omega) (fun i it it' o hi e ho => ?_)
    fun it it' o e => by simp [store.put_head_loop.body, e]) fun o5 e5 => ?_
  · rw [le_length] at ho
    simp only [store.put_head_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    step with put_number_spec v o ho as ⟨o', e'⟩
    exact ⟨_, rfl, by rw [e', hv]⟩
  have l5 : o5.val.length = 94 := by rw [len e5, List.length_append, bytes_length, l4]; exact congrArg (70 + ·) (sizes_length p)
  have l32 : p.rho.to_slice.val.length = 32 := by simp
  step as ⟨o6, e6⟩
  have l6 : o6.val.length = 126 := by rw [e6]; simp [l5]
  step with put_values_spec p.t.deref o6 (by rw [deref_val, triples_length, h.t.1]; omega) as ⟨o7, e7⟩
  rw [e7, e6, bytes_append, e5, e4, bytes_append, e3, e2, deref_val, to_slice_val, to_slice_val]
  unfold store.VERSION; rfl

theorem mac_length (O g b) : (mac O g b).length = 32 := by simp [mac]
theorem mark_length (O p) : (mark O p).length = 32 := by rw [mark, List.length_ofFn]
theorem mark_pin {O p p'} (e : pinOf p = pinOf p') : mark O p = mark O p' := by
  rw [mark, mark, show p.rho = p'.rho from congrArg (·.rho) e, show p.t = p'.t from congrArg (·.t) e]
theorem mark_eq {O p P} (hp : IsPublic p P) : mark O p = ofFn (O.short (label "image") [GyreHelpedBatch.keyImage P.a.1 P.t]) := by
  have r : Rust.fixed 32 p.rho.val = P.a.1 := funext fun i => by
    rw [Rust.fixed, Rust.fix, hp.rho, List.getD_eq_getElem _ _ (by simpa using i.2), List.getElem_ofFn]
  have t : (fun i : Fin (6 * 256) => (p.t.val[i.val]!.val : Fq)) = P.t := funext fun i => by
    rw [show p.t.val[i.val]!.val = (P.t i).val from hp.t.ofFn_get i, ZMod.natCast_zmod_val]
  rw [mark, r, t]
theorem tail_val : store.TAIL.val = 64 := by simp [store.TAIL]
variable [X : Ext] {O : Oracles} (hX : Plays X O) (g : Guard)
include hX
theorem short_spec (x : Slice U8) (h : Small x.val) :
    hash.short (Array.make 18#usize [103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8, 101#u8, 100#u8, 47#u8, 115#u8,
      116#u8, 111#u8, 114#u8, 101#u8, 100#u8]).to_slice (Array.make 2#usize [g.to_slice, x]).to_slice ⦃ d => bytes d.val = mac O g (bytes x.val) ⦄ := by
  generalize el : Array.make 18#usize _ _ = l
  have hl : bytes l.val = label "stored" := by rw [← el]; decide
  have e : (Array.make 2#usize [g.to_slice, x]).to_slice.val = [g.to_slice, x] := rfl
  refine spec_mono (hX.short _ _ ⟨⟨fun c => by simpa using congrArg List.length c, by simp [Small]⟩, fun s m => ?_⟩) fun r hr => ?_
  · simp only [e, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    exacts [by simp [Small], h]
  · rw [hr, e, to_slice_val, hl, mac, ← to_slice_val g]; rfl
omit g in
theorem mark_spec [Wide] {p P} (hp : IsPublic p P) : store.mark p ⦃ d => bytes d.val = mark O p ⦄ := by
  unfold store.mark
  simp only [lift, bind_tc_ok]
  refine spec_bind (GyreHelpedBatch.image_spec hp) fun im hi => ?_
  generalize el : Array.make 17#usize _ _ = l
  have hl : bytes l.val = label "image" := by rw [← el]; decide
  have e : (Array.make 1#usize [im.deref]).to_slice.val = [im.deref] := rfl
  refine spec_mono (hX.short _ _ ⟨⟨fun c => by simpa using congrArg List.length c, by simp [Small]⟩, fun s m => ?_⟩) fun r hr => ?_
  · simp only [e, List.mem_cons, List.not_mem_nil, or_false] at m
    rw [m, Small, deref_val, ← bytes_length, hi, GyreHelpedBatch.keyImage_length]; decide
  · rw [hr, e, to_slice_val, hl, mark_eq hp, ← hi, ← deref_val im]; rfl
theorem close_spec [Wide] {p P} (hp : IsPublic p P) (out : alloc.vec.Vec U8) (h : out.val.length + 64 < 2 ^ 32) :
    store.close g p out ⦃ o => bytes o.val = bytes out.val ++ mark O p ++ mac O g (bytes out.val ++ mark O p) ⦄ := by
  have := usize_big
  unfold store.close
  simp only [lift, bind_tc_ok]
  refine spec_bind (mark_spec hX hp) fun m hm => ?_
  have ml : m.to_slice.val.length = 32 := by simp
  step as ⟨u, eu⟩
  have ul : u.val.length = out.val.length + 32 := by rw [eu, List.length_append, ml]
  step with short_spec hX g u.deref (by rw [Small, deref_val]; omega) as ⟨d, hd⟩
  step as ⟨o, e⟩
  rw [wipe_eq (d := 0#u8) fun _ => rfl, bind_tc_ok, spec_ok]
  rw [e, bytes_append, to_slice_val, hd, deref_val, eu, bytes_append, to_slice_val, hm]
theorem closed_spec (x : Slice U8) (h : 32 ≤ x.val.length) (hx : Small x.val) : store.closed g x ⦃ b => b = true ↔
    (bytes x.val).drop (x.val.length - 32) = mac O g ((bytes x.val).take (x.val.length - 32)) ⦄ := by
  unfold store.closed
  simp only [lift, bind_tc_ok]
  step as ⟨n, hn⟩
  have hn : n.val = x.val.length - 32 := by scalar_tac
  step as ⟨s, hs, ls⟩
  have hs : s.val = x.val.take (x.val.length - 32) := by rw [hs, hn]; simp [List.slice]
  step with short_spec hX g s (by rw [Small, hs, List.length_take]; exact lt_of_le_of_lt (min_le_right ..) hx) as ⟨d, hd⟩
  step as ⟨u, hu, lu⟩
  step with same_spec as ⟨b, hb⟩
  rw [wipe_eq (d := 0#u8) fun _ => rfl, bind_tc_ok, spec_ok]
  rw [hb, to_slice_val, ← bytes_inj, hd, hu, hn, hs, bytes_take, bytes_drop, eq_comm]
omit X hX in
theorem closed_parts {c : Bytes} {x : List U8} {d : Bytes} (hd : d.length = 32) (e : c ++ d = bytes x) :
    x.length = c.length + 32 ∧ (bytes x).take (x.length - 32) = c ∧ (bytes x).drop (x.length - 32) = d := by
  have l : x.length = c.length + 32 := by rw [← bytes_length, ← e, List.length_append, hd]
  rw [← e, l, Nat.add_sub_cancel]
  exact ⟨rfl, List.take_left' rfl, List.drop_left' rfl⟩

theorem get_head_spec [Wide] (x : Slice U8) (hx : Small x.val) (role : U8) (me : Usize) (kid) : store.get_head g x role me kid ⦃ r => match r with
    | some p => (∃ P, IsPublic p P) ∧ p.kid = kid ∧ 4798 ≤ x.val.length ∧ cut (bytes x.val) 0 4734 = head (byte role) me p ∧
      me.val < 256 ^ 4 ∧ (bytes x.val).drop (x.val.length - 32) = mac O g ((bytes x.val).take (x.val.length - 32)) ∧
      cut (bytes x.val) (x.val.length - 64) 32 = mark O p
    | none => ∀ p P rest, IsPublic p P → p.kid = kid → me.val < 256 ^ 4 →
      head (byte role) me p ++ rest ++ mark O p ++ mac O g (head (byte role) me p ++ rest ++ mark O p) ≠ bytes x.val ⦄ := by
  have := usize_big
  have := tail_val
  have parts (p P rest) (hp : IsPublic p P)
      (e : head (byte role) me p ++ rest ++ mark O p ++ mac O g (head (byte role) me p ++ rest ++ mark O p) = bytes x.val) :
      (4798 ≤ x.val.length ∧ (bytes x.val).drop (x.val.length - 32) = mac O g ((bytes x.val).take (x.val.length - 32)) ∧
        cut (bytes x.val) (x.val.length - 64) 32 = mark O p) ∧
      cut (bytes x.val) 0 1 = [1] ∧ cut (bytes x.val) 1 1 = [byte role] ∧ cut (bytes x.val) 2 4 = le 4 me.val ∧
      cut (bytes x.val) 6 64 = bytes p.kid.val ∧ cut (bytes x.val) 70 24 = sizes p ∧ cut (bytes x.val) 94 32 = bytes p.rho.val ∧
      cut (bytes x.val) 126 4608 = triples p.t.val := by
    obtain ⟨a, b, c⟩ := closed_parts (mac_length ..) e
    rw [List.length_append, mark_length] at a
    have l : (head (byte role) me p ++ rest).length = x.val.length - 64 := by omega
    rw [List.length_append, head_length (fine hp)] at a
    refine ⟨⟨by omega, by rw [b, c], ?_⟩, (head_iff (fine hp) (by rw [bytes_length]; omega) _ me).1 ?_⟩
    · rw [← e, cut, List.append_assoc, List.drop_left' l, List.take_left' (mark_length ..)]
    · rw [← e, List.append_assoc, List.append_assoc, cut_head (fine hp)]
  unfold store.get_head
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  step as ⟨h0, e0⟩
  step as ⟨h1, e1⟩
  split
  · exact (spec_ok _).2 fun p P rest hp _ _ e => by have := (parts p P rest hp e).1.1; scalar_tac
  have long : 4798 ≤ x.val.length := by scalar_tac
  step with closed_spec hX g x (by omega) hx as ⟨c, hc⟩
  split
  swap
  · exact (spec_ok _).2 fun p P rest hp _ _ e => ‹¬ c = true› (hc.2 (parts p P rest hp e).1.2.1)
  have shut := hc.1 ‹_›
  step as ⟨h2, e2⟩
  step as ⟨s0, _, _⟩
  step as ⟨_⟩
  step as ⟨b0, eb0⟩
  have c0 : cut (bytes x.val) 0 1 = [byte b0] := by rw [cut_one (by omega), eb0]
  have one : byte store.VERSION = 1 := by unfold store.VERSION; rfl
  have inj {a b : U8} (e : byte a = byte b) : a = b := UScalar.eq_of_val_eq (by simpa using congrArg Fin.val e)
  split
  · exact (spec_ok _).2 fun p P rest hp _ _ e => by
      have := inj ((List.head_eq_of_cons_eq (c0.symm.trans (parts p P rest hp e).2.1)).trans one.symm)
      simp_all
  have v0 : b0 = store.VERSION := UScalar.eq_of_val_eq <| by simpa using ‹¬ (b0 != store.VERSION) = true›
  step as ⟨b1, eb1⟩
  have c1 : cut (bytes x.val) 1 1 = [byte b1] := by rw [cut_one (by omega), eb1]
  split
  · exact (spec_ok _).2 fun p P rest hp _ _ e => by
      have := inj (List.head_eq_of_cons_eq (c1.symm.trans (parts p P rest hp e).2.2.1))
      simp_all
  have v1 : b1 = role := UScalar.eq_of_val_eq <| by simpa using ‹¬ (b1 != role) = true›
  step with get_number_spec x 2#usize (by simp; omega) as ⟨n, ln, en⟩
  split
  · exact (spec_ok _).2 fun p P rest hp _ m e => by
      have : n = me := UScalar.eq_of_val_eq (le_inj ln m (en.trans (parts p P rest hp e).2.2.2.1))
      simp_all
  obtain rfl : n = me := UScalar.eq_of_val_eq <| by simpa using ‹¬ (n != me) = true›
  step as ⟨h3, e3⟩
  have six : store.KID.val = 6 := by unfold store.KID; rfl
  step as ⟨s1, es1, _⟩
  have c3 : cut (bytes x.val) 6 64 = bytes s1.val := by rw [es1, cut_slice, six, e3]
  step with same_spec as ⟨m, hg⟩
  rw [to_slice_val] at hg
  split
  swap
  · exact (spec_ok _).2 fun p P rest hp k _ e => ‹¬ m = true› (hg.2 (bytes_injective (c3.symm.trans (k ▸ (parts p P rest hp e).2.2.2.2.1))))
  rw [hg.1 ‹_›] at c3
  unfold store.get_head_loop
  refine spec_bind (fill_loop _ (fun j (v : Usize) => v.val < 256 ^ 4 ∧ le 4 v.val = cut (bytes x.val) (70 + 4 * j) 4) _
    (fun i it it' o hi e => ?_) fun it it' o e => by simp [store.get_head_loop.body, e]) fun sh hsh => ?_
  · have hi : i.val < 6 := hi
    simp only [store.get_head_loop.body, e, bind_tc_ok]
    step as ⟨t, ht⟩
    step as ⟨a, ha⟩
    step as ⟨f, hf⟩
    step with get_number_spec x f (by omega) as ⟨v, g1, g2⟩
    step as ⟨o1, eo⟩
    exact ⟨v, o1, g1, by rw [g2, hf, ha, ht], by rw [eo]; simp, rfl⟩
  have c4 : sh.val.flatMap (le 4 ·.val) = cut (bytes x.val) 70 24 := flat_cut (n := 6) (w := 4) (by simp) fun j hj => (hsh j hj).2
  have lsh : ∀ v ∈ sh.val, v.val < 256 ^ 4 := mem_get fun j hj => (hsh j (by simpa using hj)).1
  step as ⟨h4, e4⟩
  step as ⟨h5, e5⟩
  step as ⟨s4, es4, ls4⟩
  step as ⟨s5, es5⟩
  step as ⟨h6, e6⟩
  step with get_values_spec x h6 key.N2 (by rw [n2_val]; omega) as ⟨t, lt, wt, et⟩
  rw [n2_val] at lt et
  rw [e6] at et
  generalize hr : (Array.repeat 32#usize 0#u8).from_slice s5 = rho
  have c5 : bytes rho.val = cut (bytes x.val) 94 32 := by
    rw [← hr, Array.from_slice_val _ _ (by scalar_tac), es5, es4, cut_slice, e4, e5]
  refine spec_bind (makesPublic rho t.deref kid sh) ?_
  rintro (_ | p) hp
  · rw [show core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option key.Public) = ok (.Break none) from rfl, bind_tc_ok]
    dsimp only
    rw [show core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual key.Public none = ok none from rfl]
    refine (spec_ok _).2 fun p P rest a _ _ e => hp ⟨P, ?_, ?_, ?_, let ⟨A, hA, _⟩ := a.matrix; Option.isSome_of_mem hA⟩
    · exact c5.trans ((parts p P rest a e).2.2.2.2.2.2.1.trans a.rho)
    · rw [deref_val, triples_inj (lt.trans (fine a).t.1.symm) wt (fine a).t.2 (et.trans (parts p P rest a e).2.2.2.2.2.2.2)]; exact a.t
    · rw [numbers_inj (by simp) lsh (fine a).shape (c4.trans (parts p P rest a e).2.2.2.2.2.1)]; exact a.shape
  · obtain ⟨P, a, r1, r2, r3, r4⟩ := hp
    rw [deref_val] at r2
    have hd : cut (bytes x.val) 0 4734 = head (byte role) n p := (head_iff (fine a) (by rw [bytes_length]; omega) _ n).2
      ⟨by rw [c0, v0, one], by rw [c1, v1], en.symm, by rw [c3, r3], by rw [← c4, r4]; rfl, by rw [r1, c5], by rw [r2, et]⟩
    refine spec_bind (Pₘ := fun z => z = .Continue p) ((spec_ok _).2 rfl) ?_
    rintro _ rfl
    dsimp only
    have xl : x.len.val = x.val.length := Slice.len_val x
    have xs : x.val.length < 2 ^ 32 := hx
    refine spec_bind (Usize.sub_spec (by omega)) fun at' ⟨ea, _⟩ => ?_
    replace ea : at'.val = x.val.length - 64 := by omega
    refine spec_bind (mark_spec hX a) fun m hm => ?_
    refine spec_bind (Usize.add_spec (by show at'.val + 32 ≤ Usize.max; omega)) fun upto eo => ?_
    replace eo : upto.val = at'.val + 32 := eo
    step as ⟨u, eu, _⟩
    have cu : bytes u.val = cut (bytes x.val) (x.val.length - 64) 32 := by rw [eu, cut_slice, eo, ea, Nat.add_sub_cancel_left]
    step with same_spec as ⟨c, hc'⟩
    rw [to_slice_val, ← bytes_inj, hm, cu] at hc'
    split
    · exact (spec_ok _).2 ⟨⟨P, a⟩, r3, long, hd, ln, shut, (hc'.1 ‹_›).symm⟩
    · refine (spec_ok _).2 fun p' P' rest hp' _ _ e => ‹¬ c = true› (hc'.2 ?_)
      have same : head (byte role) n p = head (byte role) n p' := by
        rw [← hd, ← e, List.append_assoc, List.append_assoc, cut_head (fine hp')]
      rw [mark_pin (head_inj (fine a) (fine hp') ln ln same).2.2.2]
      exact (parts p' P' rest hp' e).1.2.2.symm
end Refine.GyreHelped.Store
