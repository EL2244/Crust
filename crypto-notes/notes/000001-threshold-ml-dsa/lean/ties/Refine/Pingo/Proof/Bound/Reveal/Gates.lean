import Refine.Pingo.Proof.Bound.Draws
/-! # Gates and covers -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Bound
variable {Γ : Family} [Keys] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)
include c
theorem gates_spec (b : Usize) (ct : Digest) (out : alloc.vec.Vec U8) (ho : out.val = []) :
    session.bound.gates key b ct out ⦃ r => bytes r.val = ((actives K b.val).flatMap fun p => K.gate p (bytes ct.val) K.j p) ∧
      r.val.length ≤ 32 * Γ.row.active ⦄ := by
  have f := c.facts
  have big := @usize_big
  have tp := c.turns
  unfold session.bound.gates session.bound.gates_loop
  simp only [Cm.arc, bind_tc_ok]
  step with (Ctx.turns_spec c) as ⟨n, hn⟩
  step as ⟨turn, ht⟩
  rw [hn] at ht
  step with ((seats Γ K.j _ c.row).2.1 turn (ht ▸ Nat.mod_lt _ tp.1)).1 as ⟨v, ha⟩
  have ha : nats v.val = List.ofFn fun a => (Γ.seat K.j b.val a).val := by simpa [ht, seat_mod] using ha
  obtain ⟨la, ga⟩ := get_of_map ha
  let g (a : Slot Γ) : Bytes := if Γ.seat K.j b.val a ≠ K.j then K.gate (Γ.seat K.j b.val a) (bytes ct.val) K.j (Γ.seat K.j b.val a) else []
  have eg : ((actives K b.val).flatMap fun p => K.gate p (bytes ct.val) K.j p) = (List.finRange _).flatMap g := by
    unfold actives
    generalize List.finRange _ = l
    induction l with
    | nil => rfl
    | cons a l ih => by_cases q : Γ.seat K.j b.val a = K.j <;> simp [g, q, List.filter_cons] at ih ⊢ <;> exact ih
  rw [eg]
  refine index_loop _ (fun k (w : alloc.vec.Vec U8) => bytes w.val = ((List.finRange _).take k).flatMap g ∧ w.val.length ≤ 32 * k) _ _ _ _ (by simp)
    ⟨by simp [ho], by simp [ho]⟩ ?_ ?_
  · rintro i it it' w hi e ⟨h1, h2⟩
    have hi' : i.val < Γ.row.active := by simpa [la] using hi
    have nx : ((List.finRange _).take (i.val + 1)).flatMap g = bytes w.val ++ g ⟨i.val, hi'⟩ := by
      rw [List.take_succ_eq_append_getElem (by simpa using hi'), List.flatMap_append, ← h1]; simp
    simp only [session.bound.gates_loop.body, e, bind_tc_ok, uncurry_apply_pair, nx]
    step as ⟨u, hu⟩
    have eu : u.val = (Γ.seat K.j b.val ⟨i.val, hi'⟩).val := hu ▸ ga ⟨i.val, hi'⟩ (by omega)
    have pl := c.isKey.set.2
    split
    · have ne : Γ.seat K.j b.val ⟨i.val, hi'⟩ ≠ K.j := fun q => by have := congrArg Fin.val q; scalar_tac
      step as ⟨u1, hu1⟩
      step with c.set_spec K.j _ pl as ⟨party, hp⟩
      step as ⟨u2, hu2⟩
      step with c.set_spec _ u2 (hu2 ▸ hu ▸ eu) as ⟨z, hz⟩
      step with gate_spec c _ K.j _ u1 party z ct (hu1 ▸ hu ▸ eu) hp hz as ⟨y, hy⟩
      step as ⟨t, ht⟩
      step as ⟨v1, hv⟩
      exact ⟨_, rfl, by simp [hv, ht, hy, g, ne], by simp [hv, ht]; omega⟩
    · have eq : Γ.seat K.j b.val ⟨i.val, hi'⟩ = K.j := Fin.ext (by scalar_tac)
      exact (spec_ok _).2 ⟨_, rfl, by simp [g, eq], by omega⟩
  · rintro it it' w e ⟨h1, h2⟩
    simp only [session.bound.gates_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp [la])], by simpa [la] using h2⟩

omit c in
theorem fold_others {σ : Type} (g : σ → Place Γ → σ) (s : σ) :
    (others K).foldl g s = (List.finRange _).foldl (fun s p => if p ≠ K.j then g s p else s) s := by
  unfold others
  rw [List.foldl_filter]
  congr 1; funext y p; simp only [decide_eq_true_eq]

theorem covers_spec (party : Usize) (ct : Digest) (sd) (hp : party.val = K.party K.j) :
    session.bound.Pool.reveal_for_loop ⟨0#usize, key.group.val.d.row.t⟩ key.group key.set key.place key.seeds key.pairs key.turns party ct sd ⦃ r =>
      bytes r.val.val = (others K).foldl (fun sd p => covered (bytes ct.val) (K.party p) (K.party K.j) (K.gate p (bytes ct.val) p K.j) sd)
        (bytes sd.val.val) ⦄ := by
  have T := c.row.1.T
  have pl := c.isKey.set.2
  rw [fold_others]
  generalize eg : (fun (s : Bytes) (p : Place Γ) => if p ≠ K.j then covered (bytes ct.val) (K.party p) (K.party K.j) (K.gate p (bytes ct.val) p K.j) s else s) = g
  unfold session.bound.Pool.reveal_for_loop
  refine index_loop _ (fun k (v : zeroize.Zeroizing (Std.Array U8 48#usize)) => bytes v.val.val = ((List.finRange _).take k).foldl g (bytes sd.val.val))
    _ _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' v hi e h1
    have hi : i.val < Γ.row.T := T ▸ hi
    have nx : ((List.finRange _).take (i.val + 1)).foldl g (bytes sd.val.val) = g (bytes v.val.val) ⟨i.val, hi⟩ := by
      rw [List.take_succ_eq_append_getElem (by simpa using hi), List.foldl_append, ← h1]; simp
    simp only [session.bound.Pool.reveal_for_loop.body, e, bind_tc_ok, uncurry_apply_pair, nx, zeroize.Zeroizing.new, Cm.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Nm.full_index]
    subst eg
    split
    · have ne : (⟨i.val, hi⟩ : Place Γ) ≠ K.j := fun q => by have := congrArg Fin.val q; scalar_tac
      step with c.set_spec ⟨i.val, hi⟩ i rfl as ⟨w, hw⟩
      step with gate_spec c ⟨i.val, hi⟩ ⟨i.val, hi⟩ K.j i w party ct rfl hw hp as ⟨y, hy⟩
      step with c.set_spec ⟨i.val, hi⟩ i rfl as ⟨w', hw'⟩
      step with cover_spec c.laws ct w' party y.to_slice v.val (by simp) as ⟨v1, hv⟩
      exact ⟨_, rfl, by dsimp only; rw [if_pos ne, hv, hw', hp, to_slice_val, hy]⟩
    · have eq : (⟨i.val, hi⟩ : Place Γ) = K.j := Fin.ext (by scalar_tac)
      exact (spec_ok _).2 ⟨_, rfl, by dsimp only; rw [if_neg (not_not.2 eq)]⟩
  · rintro it it' v e h1
    simp only [session.bound.Pool.reveal_for_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp; exact T.ge)]⟩

end Bound
end Refine.Pingo
