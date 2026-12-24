import Rust.Proof.Code.Ct
import Rust.Proof.Code.Secret
import Rust.Spec.Keys

/-! The read of the random source and its test. -/

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

section
variable {α β : Type} (n : Nat)

theorem run_bind (x : Drawing α) (f : α → Drawing β) :
    (x >>= f).run n = x.run n >>= fun p => (f p.1).run p.2 := rfl

theorem run_lift (x : Result α) : (liftM x : Drawing α).run n = x >>= fun a => ok (a, n) := rfl

theorem map_ok (f : α → β) (a : α) : f <$> ok a = ok (f a) := map_pure f a

theorem run_lift_bind (x : Result α) (f : α → Drawing β) :
    (liftM x >>= f).run n = x >>= fun a => (f a).run n := by
  simp only [run_bind, run_lift, bind_assoc, bind_tc_ok]

end

/-- The next steps of a computation in `Drawing`, as steps in `Result`. -/
macro "running" : tactic => `(tactic| try simp only [run_lift_bind, run_bind, run_lift, bind_assoc, bind_tc_ok])

variable [Unspecified] [o : Outside] [Contracts] {n : Nat}

theorem fill_spec (s : Aeneas.Std.Slice U8) :
    (rng.fill s).run n ⦃ p => (p.1.1 = if o.read n then .Ok () else .Err ()) ∧
      p.1.2.val = (List.range s.val.length).map (o.drawn n) ∧ p.2 = n + 1 ⦄ := by
  simp [rng.fill, StateT.run]

theorem from_bool_false : fastfrodo.ct.Choice.from_bool false ⦃ r => r.val = 0 ⦄ := by
  unfold fastfrodo.ct.Choice.from_bool fastfrodo.core.num.U64.wrapping_neg
  simp [ct.barrier.value_barrier_u64, lift, core.convert.num.FromU64Bool.from]

theorem bitor_spec (a b : fastfrodo.ct.Choice) :
    fastfrodo.ct.Choice.Insts.CoreOpsBitBitOrAssignChoice.bitor_assign a b ⦃ r => (r.val ≠ 0 ↔ a.val ≠ 0 ∨ b.val ≠ 0) ⦄ := by
  unfold fastfrodo.ct.Choice.Insts.CoreOpsBitBitOrAssignChoice.bitor_assign
  simp only [lift, bind_tc_ok, WP.spec_ok]
  have : (a ||| b : U64).val = a.val ||| b.val := by simp
  rw [this, ne_eq, Nat.or_eq_zero_iff]; omega

/-- Part `k` of the parts is zero. -/
def zeroPart (s : Aeneas.Std.Slice (Aeneas.Std.Array U8 16#usize)) (k : Nat) : Prop :=
  ∃ h : k < s.val.length, by8 (s.val[k]).val = Seq.new 16 fun _ => 0#8

theorem draw_loop_spec (it : core.slice.iter.Iter (Aeneas.Std.Array U8 16#usize)) (c : fastfrodo.ct.Choice)
    (h : c.val ≠ 0 ↔ ∃ k < it.i, zeroPart it.slice k) (hi : it.i ≤ it.slice.val.length) :
    fastfrodo.frodo.draw_loop it c ⦃ r => (r.val ≠ 0 ↔ ∃ k, zeroPart it.slice k) ⦄ := by
  unfold fastfrodo.frodo.draw_loop
  apply loop.spec_decr_nat (measure := fun (j, _) => it.slice.val.length - j.i)
    (inv := fun (j, c) => j.slice = it.slice ∧ j.i ≤ it.slice.val.length ∧ (c.val ≠ 0 ↔ ∃ k < j.i, zeroPart it.slice k))
    _ _ _ _ ⟨rfl, hi, h⟩
  rintro ⟨j, c⟩ ⟨h1, h2, h3⟩
  unfold fastfrodo.frodo.draw_loop.body core.slice.iter.IteratorSliceIter.next
  dsimp only at *
  by_cases hj : j.i < j.slice.len
  · have hj' : j.i < it.slice.val.length := by rw [← h1]; scalar_tac
    rw [dif_pos hj]; simp only [bind_tc_ok]
    step as ⟨s, hs⟩
    step as ⟨z, hz⟩
    step as ⟨e, he⟩
    step with bitor_spec as ⟨u, hu⟩
    refine ⟨h1, by omega, ?_, by omega⟩
    have hp : Choice.as_bool e ↔ zeroPart it.slice j.i := by
      rw [he, hs, hz]
      have z : by8 (Array.repeat 16#usize 0#u8).to_slice.val = Seq.new 16 fun _ => 0#8 := by decide
      have hj2 : j.i < j.slice.val.length := by rw [h1]; exact hj'
      rw [z, ← h1, Array.val_to_slice]
      exact ⟨fun x => ⟨hj2, x⟩, fun ⟨_, x⟩ => x⟩
    rw [hu, h3]; unfold Choice.as_bool at hp; rw [hp]
    constructor
    · rintro (⟨k, a, b⟩ | b)
      · exact ⟨k, by omega, b⟩
      · exact ⟨_, by omega, b⟩
    · rintro ⟨k, a, b⟩
      by_cases k = j.i
      · subst_vars; exact .inr b
      · exact .inl ⟨k, by omega, b⟩
  · have hj' : it.slice.val.length ≤ j.i := by rw [← h1]; scalar_tac
    rw [dif_neg hj]; simp only [bind_tc_ok]
    refine (WP.spec_ok _).2 ?_
    dsimp only
    rw [h3]
    exact ⟨fun ⟨k, _, b⟩ => ⟨k, b⟩, fun ⟨k, b⟩ => ⟨k, by have := b.1; omega, b⟩⟩

theorem as_chunks_spec (s : Aeneas.Std.Slice U8) (h : s.val.length = 112) :
    core.slice.Slice.as_chunks 16#usize s ⦃ parts _ =>
      ((∃ k, zeroPart parts k) ↔ ∃ part : Int, (0 ≤ part ∧ part < 7) ∧
        Seq.subrange (by8 s.val) (16 * part) (16 * part + 16) = Seq.new 16 fun _ => 0#8) ⦄ := by
  have key (k : Nat) (hk : k < 7) : Seq.subrange (by8 s.val) (16 * (k : Int)) (16 * k + 16) =
      by8 ((s.val.drop (k * 16)).take 16) := by
    rw [Seq.subrange, if_pos (by simp [by8, h]; omega)]
    simp only [by8, List.map_take, List.map_drop, List.take_drop]
    congr 2 <;> omega
  unfold core.slice.Slice.as_chunks
  rw [if_neg (by decide)]
  simp only [WP.spec_ok, WP.uncurry'_pair, zeroPart, Slice.from_val, List.length_ofFn, List.getElem_ofFn, Array.from_val]
  have e16 : (16#usize).val = 16 := by decide
  constructor
  · rintro ⟨k, hk, e⟩
    have hk' : k < 7 := by rw [h, e16] at hk; exact hk
    exact ⟨k, ⟨by omega, by omega⟩, by rw [key k hk']; exact e⟩
  · rintro ⟨p, ⟨h0, h1⟩, e⟩
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    exact ⟨k, by rw [h, e16]; omega, by rw [key k (by omega)] at e; exact e⟩

theorem draw_spec (out : Aeneas.Std.Array U8 112#usize) :
    (fastfrodo.frodo.draw out).run n ⦃ p => by8 p.1.2.val = (draw n).bytes ∧
      OkIff (accepted (draw n)) (fun _ => True) p.1.1 ∧ p.2 = n + 1 ⦄ := by
  unfold fastfrodo.frodo.draw
  running
  step as ⟨x, hs, hb⟩
  obtain ⟨s, back⟩ := x
  dsimp only at hs hb ⊢
  apply WP.spec_bind (fill_spec s)
  rintro ⟨⟨r, t⟩, _⟩ ⟨hr, ht, rfl⟩
  dsimp only at hr ht ⊢
  running
  have hl : s.val.length = 112 := by rw [hs]; simp
  have hv : (back t).val = (List.range 112).map (o.drawn n) := by
    rw [hb, Array.from_slice_val _ _ (by simp [ht, hl]), ht, hl]
  have hd : by8 (back t).val = (draw n).bytes := by rw [hv]; rfl
  by_cases hread : o.read n = true
  · simp only [hread, ↓reduceIte] at hr; subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    running
    step
    step with from_bool_false as ⟨c, hc⟩
    step as ⟨s2, h2⟩
    step with as_chunks_spec as ⟨x, hp⟩
    obtain ⟨parts, rest⟩ := x
    dsimp only at hp ⊢
    step as ⟨it, hi1, hi2⟩
    running
    step with draw_loop_spec as ⟨u, hu⟩
    step as ⟨b, hbb⟩
    have : b = true ↔ ¬accepted (draw n) := by
      rw [hbb, Choice.as_bool, hu, hi1, hp, h2, Array.val_to_slice, hd]
      simp [accepted, draw, hread]
    split <;> simp_all [OkIff, map_ok]
  · simp only [hread] at hr; subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, hd, map_ok, OkIff, accepted, draw, hread]

end FrodoAsm.Verus.Kem
