import Refine.GlazeLasting.Proof.Keyed
import Refine.GlazeJoined.Witness.Keys
/-! # An entry that passes at each row, in both forms -/
noncomputable section
namespace Refine.GlazeLasting.Keyed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset GlazeJoined
open GlazeJoined.Held hiding open_spec
open Mldsa (par set_get)
open Glaze (Words64 strs setOf)
open Glaze.Dealer (polys)

/-- At each row in the plain or the tossed form, checked gives a key on some entry of a list that passes CheckList. -/
theorem met (hw : Words64) (r : rows.Row) (g : Std.Array U8 64#usize) (hr : IsRow r) (hp : Bare r.form) : ∃ (l : keys.List) (e : keys.Entry), Checked l ∧ l.form = r.form ∧
    ∀ [Ext], ∃ K, keys.checked g l e = ok (.Ok K) := by
  obtain ⟨f, -, hf⟩ := spec_imp_exists (rowsHold.2.1 r hr).1
  have pl := polys_le r.core
  have sz := (row_sizes hr).signers
  have sc := (row_sizes hr).scale
  obtain ⟨a, b, c, κ, γ, ec, ⟨ha, hb⟩, hκ, ok', thick⟩ := rest_met hr hf
  obtain ⟨C, row, serves⟩ := alone_spec hr
  set x := lones (par (setOf r.core.format)).l (polys r.core) a b
  have lx : x.val.length = polys r.core := by rw [lones_val a b pl.2]; simp
  let k : Std.Array I32 128#usize := (Array.repeat 128#usize 0#i32).set 0#usize (IScalar.ofIntCore κ (by clear * - hκ; rw [abs_le] at hκ; simp only [IScalarTy.numBits]; omega))
  have ek : (Held.const κ).toList.take 128 = ints k.val := List.ext_getElem (by rw [List.length_take, Vector.length_toList, ints, List.length_map, k.property]; rfl) fun t h1 h2 => by
    have ht : t < 128 := by rw [List.length_take] at h1; omega
    have t2 : t < 256 := by omega
    have g : k.val[t]! = _ := set_get (Array.repeat 128#usize 0#i32) 0#usize _ t (by decide)
    rw [Mldsa.repeat_get 128#usize _ _ ht, getElem!_pos k.val t (by rw [k.property]; exact ht)] at g
    rw [List.getElem_take, Vector.getElem_toList, ← getElem!_pos (Held.const κ) t t2, const_get]
    simp only [ints, List.getElem_map, g, apply_ite IScalar.val, IScalar.ofInt_val_eq]; rfl
  let e (d) : keys.Entry := ⟨0#usize, r.core.number, r.form, sizes r.core.signers.val, x, x, c, k, keyed r.core.n.val (· + 1), d⟩
  have es := sizes_nats (show r.core.signers.val ≤ 25 by omega)
  have ep := keyed_strs (· + 1) sz.2.2.2.1
  have lp : (keyed r.core.n.val (· + 1)).val.length = r.core.n.val := by simpa [strs] using congrArg List.length ep
  obtain ⟨d, -, ed⟩ := spec_imp_exists (digest_spec hw g r hr (e g) (by dsimp only [e]; omega) (by dsimp only [e]; omega)
    (by rw [← nats_length, es]; simp; omega) fun j hj => by have := List.mem_range.1 (es ▸ mem_nats.1 hj); dsimp only [e]; omega)
  have apart : ∀ n ≤ 25, ∀ s ≤ n, Apart ((List.range n).map fun i => List.replicate 32 (Fin.ofNat 256 (i + 1))) (List.range s) 0 := by
    decide +kernel
  have main (P : Prop) (h : P → groupSize r = 0) : loaded r (alone r) f.check (bytes g.val) (e d) P = .ok (Held.const κ) := by
    unfold loaded
    refine (if_neg (not_not.2 ⟨rfl, h, serves _ (by rw [es]; simp), ?_⟩)).trans ((if_neg fun z => z.2 ed.symm).trans ((if_pos ⟨⟨lones_le pl.2 (by omega) (by omega), fun _ => rfl⟩, ?_⟩).trans ?_))
    rotate_left
    · show Sized r (nats _) 0 _ _ _ _
      rw [es]
      exact ⟨List.mem_range.2 (by omega), List.pairwise_lt_range, fun i hi => by have := List.mem_range.1 hi; omega, lx, lx, lp, ec⟩
    · show Apart (strs _) (nats _) 0
      rw [ep, es]; exact apart _ sz.2.2.2.1 _ sz.2.2.1
    · simp only [e, passed, ok', Bind.bind, Except.bind, if_neg thick, pure, Except.pure, if_pos ek]
  refine ⟨alone r, e d, C, rfl, @fun _ => ?_⟩
  obtain ⟨⟨y, z⟩, ey, hy⟩ := spec_imp_exists (open_spec hw GlazeJoined.answers GlazeJoined.starts g (alone r) (e d) row hp hf false)
  rw [main _ nofun] at hy
  cases y with
  | Ok K => exact ⟨K, by simp [keys.checked, ey]⟩
  | Err _ => exact hy.elim

end Refine.GlazeLasting.Keyed
