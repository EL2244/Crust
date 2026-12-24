import Refine.Freshet.Proof.Steer.Columns
import Refine.Nilas.Proof.Assemble
import Refine.Mldsa.Proof.Round
/-! # steer.rs -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.Nilas (label first field Within modQ IsMat Words WordsK)
open Refine.RangeKeys (fq Red rowsOf arrays Wide Gives A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points numbers)
open Refine.QuorumLock (Elem elem elemBytes Reduced AllReduced)
variable {O : Oracles} {s : Setting} {x : setting.Setting}
open ControlFlow
open Refine.RangeKeys (vidx vpush q_val list_ext! nats_get)
open Refine.Nilas (read_spec set_get K_val nat)
open Refine.Flurry (within_iff within_one polyOf_ext polyOf_add polyOf_rot polyOf_modQ modQ_rq div_pair mod_pair)
open Refine.Mldsa (rq)

theorem least_snoc (l : List (ℕ × ℕ)) (c : ℕ × ℕ) : least (l ++ [c]) = if c.1 < (least l).1 then c else least l :=
  List.foldl_concat ..
theorem least_succ (f : ℕ → ℕ × ℕ) (k : ℕ) : least ((List.range (k + 1)).map f) =
    if (f k).1 < (least ((List.range k).map f)).1 then f k else least ((List.range k).map f) := by
  rw [List.range_succ, List.map_append, List.map_singleton, least_snoc]

section
variable [X : Ext] {y : steer.Steer} {A : Mat}
theorem steer_score_spec (hX : Runs X O) (h : SteerIs y A) (w : Std.Array (Std.Array U16 256#usize) 6#usize) (v : Vec 6 Fq) (a : Usize)
    (hw : ∀ i : Fin 6, nats (w.val[i.val]!).val = phases v i) (ha : a.val ≤ 512) : y.score w a ⦃ r => r.val =
      (∑ i, O.score (phases v i) (cut (unrolled (phases (column A 0) i)) (512 - a.val) 256)) % 2 ^ 32 ⦄ := by
  have hl : y.turned.val.length = 6 := by simpa using congrArg List.length h.turned
  have ht : ∀ i : Fin 6, nats y.turned.val[i.val]!.val = unrolled (phases (column A 0) i) := fun i => by
    have hi : i.val < y.turned.val.length := by omega
    have := congrArg (·[i.val]?) h.turned
    simp only [List.getElem?_map, List.getElem?_ofFn, i.isLt, dif_pos, List.getElem?_eq_getElem hi, Option.map_some,
      Option.some.injEq] at this
    rw [getElem!_pos y.turned.val _ hi, this]
  unfold steer.Steer.score steer.Steer.score_loop
  rw [K_val]
  refine index_loop _ (fun k (t : U32) => t.val = (∑ i ∈ Finset.range k,
    O.score (nats (w.val[i]!).val) (cut (nats y.turned.val[i]!.val) (512 - a.val) 256)) % 2 ^ 32) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' t h1 hn e
    simp only [steer.Steer.score_loop.body, hn, lift, bind_tc_ok]
    apply spec_bind (read_spec _ _ h1); rintro _ rfl
    apply spec_bind (vidx _ _ (by rw [hl]; exact h1)); rintro _ rfl
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have l7 : (y.turned.val[i.val]!).to_slice.val.length = 768 := by rw [to_slice_val]; exact (y.turned.val[i.val]!).property
    apply spec_bind (Refine.RangeKeys.srange (y.turned.val[i.val]!).to_slice i1 i2 256 (by omega) (by omega)); rintro u ⟨u1, u2⟩
    apply spec_bind (hX.score _ u u2); intro p hp
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [core.num.U32.wrapping_add_val_eq, e, hp, Finset.sum_range_succ, u1, to_slice_val, e1,
      show UScalar.size .U32 = 2 ^ 32 by simp [U32.size, U32.numBits], Nat.mod_add_mod]
    simp only [nats, cut, List.map_take, List.map_drop]
  · intro it it' t hn e
    simp only [steer.Steer.score_loop.body, hn, bind_tc_ok]
    refine (spec_ok _).2 ⟨t, rfl, ?_⟩
    rw [e]
    exact congrArg (· % 2 ^ 32) ((Finset.sum_range (n := 6) _).trans (Finset.sum_congr rfl fun (i : Fin 6) _ => by rw [hw, ht]))
theorem steer_best_spec (hX : Runs X O) (h : SteerIs y A) (w : WordsK) (hw : Within q 6 w.val) :
    y.best w ⦃ r => (r.1.val, r.2.val) = best O A (modQ 6 w.val) ∧ r.2.val < 512 ⦄ := by
  unfold steer.Steer.best steer.Steer.best_loop
  apply spec_bind (phases_spec w hw); intro p hp
  refine index_loop _ (fun k (r : U32 × U16) => (r.1.val, r.2.val) = least ((List.range k).map fun a =>
    ((∑ i, O.score (phases (modQ 6 w.val) i) (cut (unrolled (phases (column A 0) i)) (512 - a) 256)) % 2 ^ 32, a)) ∧ r.2.val < 512)
    _ _ _ _ (by simp) ⟨rfl, by decide⟩ ?_ ?_
  · rintro a it it' ⟨l, f⟩ h1 hn ⟨e, hf⟩
    have ha : a.val < 512 := h1
    simp only [steer.Steer.best_loop.body, hn, lift, bind_tc_ok]
    apply spec_bind (steer_score_spec hX h p _ a hp ha.le); intro c hc
    have ea : (UScalar.cast .U16 a).val = a.val := by scalar_tac
    split
    · refine (spec_ok _).2 ⟨_, rfl, ?_, by rw [ea]; exact ha⟩
      rw [least_succ, ← e, ← hc, if_pos (by scalar_tac), ea]
    · refine (spec_ok _).2 ⟨_, rfl, ?_, hf⟩
      rw [least_succ, ← e, ← hc, if_neg (by scalar_tac)]
  · rintro it it' ⟨l, f⟩ hn e
    simp only [steer.Steer.best_loop.body, hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, e⟩
theorem steer_shift_spec (hX : Runs X O) (h : SteerIs y A) (w : WordsK) (count : U16) (hw : Within q 6 w.val) (hc : count.val ≤ 16) :
    steer.Steer.entry_loop0 ⟨0#u16, count⟩ y w core.num.U32.MAX 0#u16 ⦃ r => r.1 = y ∧ r.2.val < 8192 ∧
      r.2.val = (steer O A 0 (modQ 6 w.val) count.val).shift ⦄ := by
  unfold steer.Steer.entry_loop0
  refine span_loop steps16 _ (fun k (r : U32 × U16) => (r.1.val, r.2.val) = least ((List.range k).map fun b : ℕ =>
    ((best O A (modQ 6 w.val + rot b (column A 1))).1, 512 * b + (best O A (modQ 6 w.val + rot b (column A 1))).2)) ∧
      r.2.val < 8192) _ _ _ _ ⟨rfl, by decide⟩ ?_ ?_
  · rintro b it it' ⟨l, f⟩ - h1 hn ⟨e, hf⟩
    simp only [steer.Steer.entry_loop0.body, hn, bind_tc_ok]
    apply spec_bind (read_spec _ _ (by decide)); rintro _ rfl
    apply spec_bind (shifted_spec w _ b hw (h.columns 1).1 (by omega)); rintro u ⟨u1, u2⟩
    apply spec_bind (steer_best_spec hX h u u1); rintro ⟨c, a⟩ ⟨e1, ha⟩
    rw [u2, show modQ 6 _ = column A 1 from (h.columns 1).2] at e1
    dsimp only at ha e1
    show WP.spec (ite _ _ _) _
    split
    · step as ⟨i, hi⟩
      step as ⟨f1, h1⟩
      refine .inl ⟨_, rfl, ?_, by scalar_tac⟩
      rw [least_succ, ← e, ← e1, if_pos (by scalar_tac), h1, hi]
    · refine (spec_ok _).2 (.inl ⟨_, rfl, ?_, hf⟩)
      rw [least_succ, ← e, ← e1, if_neg (by scalar_tac)]
  · rintro it it' ⟨l, f⟩ hn ⟨e, hf⟩
    simp only [steer.Steer.entry_loop0.body, hn, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, hf, (congrArg Prod.snd e).trans ?_⟩
    rw [show max (0#u16).val count.val = count.val from Nat.zero_max _]
    rfl
end
theorem steer_high_spec (v w : WordsK) (hv : Within q 6 v.val) : steer.Steer.entry_loop1 ⟨0#usize, nilas.suite.K⟩ v w ⦃ r =>
    (fun i : Fin (6 * 256) => (nat r.val i : ZMod 16)) = highBits (modQ 6 v.val) ∧ Within 16 6 r.val ⦄ := by
  unfold steer.Steer.entry_loop1
  rw [K_val]
  refine spec_mono (fill_loop _ (fun i p => ∀ j < 256, p.val[j]!.val = (useHint false ((v.val[i]!).val[j]!.val : Fq)).val) _ _ _
    (by simp) (by simp) ?_ ?_) fun r h => ?_
  · intro i it it' z _ hi e _ _
    simp only [steer.Steer.entry_loop1.body, e, bind_tc_ok]
    apply spec_bind (read_spec _ _ hi); rintro _ rfl
    apply spec_bind (Refine.Mldsa.high_bits_spec _ _ (within_one.1 (within_iff.1 hv _ hi))); rintro p ⟨-, hp⟩
    apply spec_bind (update_spec _ _ _ hi); rintro _ rfl
    refine (spec_ok _).2 ⟨p, fun j hj => ?_, rfl⟩
    have := congrArg (·[j]) hp
    simp only [Refine.Mldsa.ri, rq, Vector.getElem_map, Vector.getElem_ofFn, Refine.Mldsa.par, Refine.Nilas.highBits_eq] at this
    exact_mod_cast this
  · intro it it' z e
    simp [steer.Steer.entry_loop1.body, e]
  · have g : ∀ i < 256 * 6, nat r.val i = (useHint false (nat v.val i : Fq)).val := fun i hi =>
      h.1 (i / 256) (Nat.zero_le _) (show i / 256 < 6 by omega) _ (Nat.mod_lt _ (by decide))
    exact ⟨funext fun i => by rw [g i i.isLt, ZMod.natCast_zmod_val]; rfl, fun i hi => by rw [g i hi]; exact ZMod.val_lt _⟩
@[step] theorem steer_entry_spec [X : Ext] (hX : Runs X O) {y : steer.Steer} {A : Mat} (h : SteerIs y A) (nonce : U32) (w : WordsK)
    (count : U16) (hw : Within q 6 w.val) (hc : count.val ≤ 16) : y.entry nonce w count ⦃ e =>
      entryOf e = steer O A nonce.val (modQ 6 w.val) count.val ∧ Within 16 6 e.w1.val ⦄ := by
  unfold steer.Steer.entry
  apply spec_bind (steer_shift_spec hX h w count hw hc); rintro ⟨_, f⟩ ⟨rfl, hf, ef⟩
  dsimp only at hf ef
  apply spec_bind (read_spec _ _ (by decide)); rintro _ rfl
  step as ⟨i, hi⟩
  apply spec_bind (shifted_spec w _ i hw (h.columns 0).1 (by omega)); rintro u ⟨u1, u2⟩
  apply spec_bind (read_spec _ _ (by decide)); rintro _ rfl
  step as ⟨i1, hi1⟩
  apply spec_bind (shifted_spec u _ i1 u1 (h.columns 1).1 (by omega)); rintro v ⟨v1, v2⟩
  apply spec_bind (steer_high_spec v _ v1); rintro r ⟨r1, r2⟩
  refine (spec_ok _).2 ⟨?_, r2⟩
  rw [v2, u2, (h.columns 0).2, (h.columns 1).2, hi, hi1, ef] at r1
  rw [entryOf, r1, ef]
  rfl
theorem steers (O : Oracles) : Steers O := fun _ hX => ⟨fun m h => steer_new_spec m _ h,
  fun _ nonce w count h hw hc => steer_entry_spec hX h nonce w count hw hc⟩

end Refine.Freshet
