import Refine.Freshet.Witness.Run.Strings
import Refine.Freshet.Witness.Calls.Bodies
import Refine.Freshet.Proof.Finalization
import Refine.Freshet.Proof.Holding
/-! # The crate's stream of values, where it ends

The loop that reads values from G has no bound. The calls total answer on all inputs and meet Runs. The crate's own calls agree
with them on each step whose streams hold enough values. -/
noncomputable section
namespace Refine.Freshet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical ControlFlow
open Refine.Nilas (label first)
open Refine.RangeKeys (A32 A64 Wide Gives Red fq candidate taken taken_length Reading read_get block_spec realOracles)
open Refine.RangeKeys.Spec (zeros)
open Refine.QuorumLock (Elem elem Reduced)

theorem post {α : Type} {x : Result α} {P : α → Prop} {a : α} (h : x ⦃ P ⦄) (e : x = ok a) : P a := (spec_ok _).1 (e ▸ h)
theorem bind_same {α β : Type} {x : Result α} {f g : α → Result β} (h : ∀ a, x = ok a → f a = g a) : x >>= f = x >>= g := by
  induction x using Result.cases with
  | ret a => simpa using h a rfl
  | div => simp
  | vis e k => cases e; rw [bind_tc_vis, bind_tc_vis]; exact congrArg _ (funext (nomatch ·))
theorem bind_inv {α β : Type} {x : Result α} {f : α → Result β} {b} (h : x >>= f = ok b) : ∃ a, x = ok a ∧ f a = ok b := by
  induction x using Result.cases with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | div => simp at h
  | vis e k => simp at h
theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h
/-- Two loops agree if their bodies agree on an invariant and one of them ends. -/
theorem loop_same {α β : Type} {f g : α → Result (ControlFlow α β)} (I : α → Prop)
    (h : ∀ x, I x → f x = g x ∧ ∀ y, g x = ok (cont y) → I y) {x r} (hx : I x) (e : loop g x = ok r) : loop f x = ok r := by
  have : ∀ x, I x ∧ loop g x = ok r → dspec (loop g x) fun r => loop f x = ok r := by
    refine loop.fixpoint_induct g (fun L => ∀ x, I x ∧ loop g x = ok r → dspec (L x) fun r => loop f x = ok r)
      (Lean.Order.admissible_pi_apply (fun x y => I x ∧ loop g x = ok r → dspec y fun r => loop f x = ok r) fun x =>
        Lean.Order.admissible_pi _ fun _ => dspec_admissible _) fun L ih x ⟨hx, e⟩ => ?_
    obtain ⟨h1, h2⟩ := h x hx
    rw [loop.eq_def] at e
    obtain ⟨c, e1, e2⟩ := bind_inv e
    beta_reduce
    rw [loop.eq_def f x, h1, e1, bind_ok, bind_ok]
    cases c with
    | cont y => exact ih y ⟨h2 y e1, e2⟩
    | done y => exact .ret rfl
  have := this x ⟨hx, e⟩
  rwa [e, dspec_ok] at this

/-! ## Calls that always return -/

def idle : Refine.RangeKeys.Kem := ⟨fun _ => ok (.from (.replicate 1568 0#u8) (by have := usize_big; rw [List.length_replicate]; omega)),
  fun _ => ok false, fun _ _ => ok none, fun _ _ => ok (.repeat 32#usize 0#u8)⟩
theorem idle_returns : idle.Returns :=
  ⟨fun _ => (spec_ok _).2 (by rw [alloc.vec.Vec.from_val, List.length_replicate]), fun _ => (spec_ok _).2 trivial,
    fun _ _ => (spec_ok _).2 nofun, fun _ _ => (spec_ok _).2 trivial⟩
def oracles : Oracles := ⟨realOracles idle, fun _ _ => 0⟩
theorem oracles_real : Real oracles := ⟨Refine.Nilas.real_isReal _, fun _ _ _ => rfl⟩
@[reducible] def total : Ext :=
  { calls oracles with toRangeKeys := { Refine.RangeKeys.Witness.calls oracles.toRange with toExt := Refine.Nilas.made } }
theorem total_runs : Runs total oracles :=
  have R := calls_run oracles (Refine.RangeKeys.real_lengths _ idle_returns) fun _ _ => Nat.two_pow_pos _
  ⟨{ R.range with nilas := Refine.Nilas.real_runs _ }, R.valid, R.kemKey, R.encaps, R.decaps, R.score⟩

/-! ## The stream of values -/

theorem candidates_end (f : ℕ → Fin 256) (n : Usize) {N : ℕ} (hN : n.val ≤ Nat.count (candidate f 0 · < q) N) (s : mldsa.keccak.Stream)
    (v : alloc.vec.Vec U32) (block : Std.Array U8 408#usize) (hs : Refine.Mldsa.Gives s f 0) (hv : v.val = []) :
    range_keys_hash.hash.g_values_loop0 n s v block ⦃ r _ =>
      nats r.val = (List.range n.val).map fun k => candidate f 0 (Nat.nth (candidate f 0 · < q) k) ⦄ := by
  unfold range_keys_hash.hash.g_values_loop0
  refine loop.spec_decr_nat (fun x => sInf {k | Reading f 0 n.val N x k}) (fun x => ∃ k, Reading f 0 n.val N x k) _ _ _ ?_
    ⟨N, 0, hs, by simp [hv, taken, nats], by omega⟩
  rintro ⟨s, v, block⟩ hx
  obtain ⟨m, h1, h2, h3⟩ := Nat.sInf_mem (s := {k | Reading f 0 n.val N (s, v, block) k}) hx
  have lv : v.val.length = min n.val (Nat.count (candidate f 0 · < q) m) := by rw [← taken_length, ← h2, nats_length]
  unfold range_keys_hash.hash.g_values_loop0.body
  dsimp only at h1 h2 ⊢
  split
  swap
  · refine (spec_ok _).2 ?_
    show nats v.val = _
    rw [h2, taken, min_eq_left (by scalar_tac)]
  have hm : m < N := by
    by_contra c
    have := Nat.count_monotone (candidate f 0 · < q) (not_lt.1 c)
    scalar_tac
  step as ⟨t, back, ht, hb⟩
  step with Refine.Mldsa.squeeze_spec s t h1 as ⟨s', y, y1, y2, y3⟩
  have lt : t.val.length = 408 := by rw [ht]; exact block.property
  have ey : (back y).val = y.val := by rw [hb]; exact Array.from_slice_val _ _ (y1.trans lt)
  have at' (i : ℕ) (hi : i < 408) : ((back y).val[i]!).val = (f (0 + 3 * m + i)).val := by
    rw [ey, ← read_get f _ _ (lt ▸ hi), ← y2, Refine.RangeKeys.bytes_get]; rfl
  step with block_spec (candidate f 0) n m v (back y) h2 (fun j hj => by
    rw [at' _ (by omega), at' _ (by omega), at' _ (by omega), candidate]
    simp only [Nat.mul_add, Nat.add_assoc]) as ⟨v', hv'⟩
  have hk (k : ℕ) (hk : N ≤ m + 136 * (k + 1)) : Reading f 0 n.val N (s', v', back y) k :=
    ⟨m + 136, by rw [lt] at y3; rwa [Nat.mul_add, ← Nat.add_assoc], hv', by omega⟩
  generalize sInf {k | Reading f 0 n.val N (s, v, block) k} = k at h3 ⊢
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact ⟨⟨k, hk k h3⟩, Nat.lt_succ_of_le (Nat.sInf_le (hk k h3))⟩
variable (K : Outer) (Q : quorum_lock.Ext)
theorem values_same {lab : String} {l x : Slice U8} {n : Usize} (hl : bytes l.val = label lab) (h : Plenty lab (bytes x.val) n.val)
    (h0 : 0 < (label lab).length ∧ (label lab).length < 64 := by decide) :
    @range_keys.hash.g_values (made K Q).toRangeKeys l x 0#usize n = @range_keys.hash.g_values total.toRangeKeys l x 0#usize n := by
  rw [← hl, bytes_length] at h0
  have h1 : l.val ≠ [] := List.ne_nil_of_length_pos h0.1
  obtain ⟨⟨b', v'⟩, e', p1, p2, p3⟩ := spec_imp_exists (total_runs.range.values l x 0#usize n h1 (by omega))
  refine Eq.trans ?_ e'.symm
  obtain ⟨N, hN⟩ := h
  rw [← hl] at hN
  suffices range_keys_hash.hash.g_values l x 0#usize n ⦃ r => r = (b', v') ⦄ by
    obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
  unfold range_keys_hash.hash.g_values
  step with Refine.Mldsa.labelled_spec l h1 (by omega) as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨s, hs⟩
  rw [Refine.Mldsa.labelled_eq _ _ (by simpa [bytes] using h1)] at hs
  step as ⟨z, hz⟩
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
  step with Refine.Mldsa.squeeze_spec s z.slice hs as ⟨s', y, y1, y2, y3⟩
  have lz : z.slice.val.length = 0 := by show z.val.length = _; simp [hz]
  rw [lz] at y3
  step with candidates_end _ n hN s' (alloc.vec.Vec.with_capacity U32 n) (Array.repeat 408#usize 0#u8) y3 rfl as ⟨v, k, hv⟩
  apply spec_bind (Refine.Nilas.array_zeroize_spec _ (h := ⟨fun _ => .ret trivial⟩) k)
  intro _ _
  refine (spec_ok _).2 (Prod.ext (alloc.vec.Vec.ext _ _ ?_) (alloc.vec.Vec.ext _ _ ((Refine.RangeKeys.fq_inj (fun w hw => ?_) p2).1 ?_)))
  · exact (List.eq_nil_of_length_eq_zero (y1.trans lz)).trans (bytes_injective (a₂ := []) p1).symm
  · have : w.val ∈ nats v.val := List.mem_map_of_mem hw
    rw [hv] at this
    obtain ⟨k, hk, e⟩ := List.mem_map.1 this
    exact e ▸ Nat.nth_mem k fun hf => (List.mem_range.1 hk).trans_le (hN.trans (Nat.count_le_card hf N))
  · rw [p3, Refine.RangeKeys.fq_eq_points, hv, Refine.RangeKeys.Spec.points, List.map_map]; rfl
theorem multipliers_same {dig : A64} (h : Plenty "freshet/multipliers" (bytes dig.val) 18) :
    @label.multipliers (made K Q) dig = @label.multipliers total dig := by
  unfold label.multipliers
  simp only [lift, bind_tc_ok]
  rw [values_same K Q (lab := "freshet/multipliers") (by decide) (by rwa [to_slice_val])]
variable [Lock]
theorem pad_same {dig : A64} {i : U8} {a : Elem} {n : Usize} (ha : Reduced a)
    (h : Plenty "freshet/pad" (bytes dig.val ++ le 1 i.val ++ enc (elem U a)) n.val) :
    @label.pad (made K Q) dig i a n = @label.pad total dig i a n := by
  unfold label.pad
  simp only [lift, bind_tc_ok]
  refine bind_same fun v e => ?_
  have hv := post (on_element_spec _ _ _ ha (by simp only [to_slice_val]; scalar_tac)) e
  rw [values_same K Q (lab := "freshet/pad") (by decide) (by rw [deref_val, hv]; simpa [Array.make, le_one] using h)]

end Refine.Freshet.Run
