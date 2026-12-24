import Refine.GyreHelped.Proof.GameHandoff
import Refine.GyreHelped.Witness.Encodings
/-! # Links, and what take stores -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Aeneas.Std.WP ControlFlow

theorem three_inj [Wide] {x y : List Fq} (h : three x = three y) : x = y := by
  have l : x.length = y.length := by have := congrArg List.length h; rw [three_length, three_length] at this; omega
  have inj : Function.Injective fun x : Fq => le 3 x.val := fun a b e =>
    ZMod.val_injective _ (le_inj (a.val_lt.trans (by decide)) (b.val_lt.trans (by decide)) e)
  exact (Witness.flatMap_inj inj (fun _ => le_length _ _) (a := []) (b := []) l (by simpa [three] using h)).1

theorem links [Wide] : Links := by
  intro O
  refine ⟨fun n n' m m' e => ?_, fun d d' r r' e => ?_, fun n m d r e => ⟨by decide, List.ofFn_injective e⟩,
    fun P rid rid' r r' shown shown' f f' e => ?_⟩
  · refine (Classical.em _).imp (fun c => ?_) fun c => ⟨c, List.ofFn_injective e⟩
    simp only [List.cons.injEq, and_true] at c
    obtain ⟨c1, c2, c3, c4⟩ := c
    exact Prod.ext (Prod.ext (List.ofFn_injective c1) (Prod.ext (Fin.ext (le_inj n.2.1.2 n'.2.1.2 c2)) (Fin.ext (le_inj n.2.2.2 n'.2.2.2 c3)))) c4
  · refine (Classical.em _).imp (fun c => ?_) fun c => ⟨c, List.ofFn_injective e⟩
    simp only [List.cons.injEq, and_true] at c
    exact Prod.ext c.1 (three_inj c.2)
  · refine (Classical.em _).imp (fun c => ?_) fun c => ⟨c, e⟩
    simp only [List.cons.injEq, and_true, true_and] at c
    exact Prod.ext c.1 (Prod.ext (Witness.request_append_inj f f' (a := []) (b := []) (by rw [c.2.1])).1 c.2.2)

/-- The record that take and store push for a share. -/
def held (sh : hand_off.Share) : sign.Attempt :=
  { share := sh, stage := .Held, mu := Array.repeat 64#usize 0#u8, chain := Array.repeat 64#usize 0#u8, e := alloc.vec.Vec.new U32,
    w1 := alloc.vec.Vec.new U32, c_tilde := Array.repeat 64#usize 0#u8, c_hat := Array.repeat 256#usize 0#u32 }

theorem take_loop_eq [Wide] (v : alloc.vec.Vec sign.Attempt) (sh : alloc.vec.Vec hand_off.Share) (n : Usize) (hn : n.val = sh.val.length)
    (h : v.val.length + sh.val.length < 2 ^ 60) : sign.Signer.take_loop ⟨0#usize, n⟩ v sh ⦃ r => r.val = v.val ++ sh.val.reverse.map held ⦄ := by
  unfold sign.Signer.take_loop
  have wide := Wide.max
  refine index_loop _ (fun k x => x.2.val = sh.val.take (n.val - k) ∧ x.1.val = v.val ++ (sh.val.drop (n.val - k)).reverse.map held)
    _ _ _ _ (by simp) (by simp [hn]) ?_ ?_
  · rintro k it it' ⟨x, y⟩ hk e ⟨h1, h2⟩
    simp only [sign.Signer.take_loop.body, e, bind_tc_ok]
    simp only at h1 h2
    step as ⟨o, z, ho, hz⟩
    obtain ⟨m, hm⟩ : ∃ m, n.val - k.val = m + 1 := ⟨n.val - k.val - 1, by omega⟩
    have hm' : m < sh.val.length := by omega
    have hm2 : n.val - (k.val + 1) = m := by omega
    rw [hm, List.take_add_one, List.getElem?_eq_getElem hm', Option.toList_some] at h1
    have ho' : o = some sh.val[m] := by rw [ho, h1, List.getLast?_concat]
    subst ho'
    have : x.val.length < Usize.max := by
      rw [h2, List.length_append, List.length_map, List.length_reverse, List.length_drop]; omega
    simp only
    step as ⟨w, hw⟩
    refine ⟨_, rfl, by rw [hz, h1, hm2, List.dropLast_concat], ?_⟩
    rw [hw, h2, hm2, hm, List.drop_eq_getElem_cons hm', List.reverse_cons, List.map_append, List.append_assoc]; rfl
  · rintro it it' ⟨x, y⟩ e ⟨_, h2⟩
    simp only [sign.Signer.take_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa using h2⟩

theorem share_unique {P : Setting} {x x' : hand_off.Share} {a : Attempt P} (h : IsShare x a) (h' : IsShare x' a) : x = x' := by
  obtain ⟨⟨l1, g1, s1⟩, S1, d1, v1, -⟩ := h
  obtain ⟨⟨l2, g2, s2⟩, S2, d2, v2, -⟩ := h'
  have nats_inj : ∀ {u w : List U32}, nats u = nats w → u = w := fun {u w} e =>
    List.map_injective_iff.2 (fun a b t => UScalar.eq_of_val_eq t) e
  cases x; cases x'
  simp only [hand_off.Share.mk.injEq]
  refine ⟨Aeneas.Std.Array.ext _ _ (bytes_injective (l1.trans l2.symm)), UScalar.eq_of_val_eq (g1.trans g2.symm),
    UScalar.eq_of_val_eq (s1.trans s2.symm), alloc.vec.Vec.ext _ _ (nats_inj (S1.trans S2.symm)), alloc.vec.Vec.ext _ _ (d1.left_unique d2),
    alloc.vec.Vec.ext _ _ (v1.left_unique v2)⟩

theorem stores [Wide] : Stores := by
  intro X O P p x s b l hX hp hx hb few hl
  unfold sign.Signer.take
  step with accepts' O P p x.key s.key x.nonces s.nonces b hX hp hx.key hx.nonces hb as ⟨r, v, h1, _h2⟩
  rw [hl] at h1
  rcases r with sh | err <;> simp only [Gives] at h1
  simp only [branch_ok, bind_tc_ok]
  have lens := h1.length_eq
  have lx := hx.held.length_eq
  have few' : l.length ≤ 1024 * 1024 := (accept_facts O s.key s.nonces (bytes b.val) l hl).1
  step with take_loop_eq x.attempts sh sh.len (vec_len_val _) (by unfold Small at few; omega) as ⟨w, hw⟩
  -- store, one attempt at a time
  have each : ∀ (u : List (Attempt P)) (q : List hand_off.Share) (y : sign.Signer), List.Forall₂ IsShare q u →
      y.attempts.val.length + u.length < 2 ^ 50 → ∃ z, u.foldlM (store P) y = some z ∧ z.attempts.val = y.attempts.val ++ q.map held := by
    intro u
    induction u with
    | nil => intro q y hq _; cases hq; exact ⟨y, rfl, by simp⟩
    | cons a u ih =>
      intro q y hq small
      obtain ⟨c, q', hc, hq', rfl⟩ := List.forall₂_cons_right_iff.1 hq
      obtain ⟨one, e1, e2⟩ := some?_exists (R := fun v : alloc.vec.Vec hand_off.Share => List.Forall₂ IsShare v.val [a])
        (exists_vec (R := IsShare) (l := [a]) (by simp [Small]) fun y hy => by rw [List.mem_singleton.1 hy]; exact ⟨c, hc⟩)
      have ec : one.val = [c] := by
        obtain ⟨c', t, r1, r2, e⟩ := List.forall₂_cons_right_iff.1 e2
        rw [e, List.forall₂_nil_right_iff.1 r2, share_unique r1 hc]
      obtain ⟨t, t1, t2⟩ := WP.spec_imp_exists (take_loop_eq y.attempts one 1#usize (by simp [ec]) (by rw [ec]; simp at small ⊢; omega))
      have st : store P y a = some { y with attempts := t } := by
        simp only [store, e1, Option.bind_eq_bind, Option.bind_some, some?_ok t1]; rfl
      obtain ⟨z, z1, z2⟩ := ih q' { y with attempts := t } hq' (by rw [t2, ec]; simp at small ⊢; omega)
      refine ⟨z, by rw [List.foldlM_cons, st]; exact z1, ?_⟩
      rw [z2, t2, ec]; simp
  have few2 : s.held.length < 2 ^ 32 := few
  obtain ⟨z, z1, z2⟩ := each l.reverse sh.val.reverse x (List.forall₂_reverse_iff.2 h1) (by rw [List.length_reverse]; omega)
  exact ⟨z, z1, alloc.vec.Vec.ext _ _ (by rw [hw, z2])⟩
end Refine.GyreHelped
