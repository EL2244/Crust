import Refine.MoulinHelped.Core.Proof.Hadamard.Layer
open Refine.Moulin Moulin.Proof.Nonce
namespace Refine.Helped.Circ
open Rust moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core Moulin.Proof
variable {f g : ℕ → ℤ}

theorem add_run_spec (sums : Slice I64) (sign : I64) (run : Slice I64) (hs : Ints sums.val 256 f) (hr : Ints run.val 256 g)
    (hb : ∀ i < 256, |f i| < 2 ^ 62 ∧ |sign.val * g i| < 2 ^ 62) :
    hadamard.add_run sums sign run ⦃ r => Ints r.val 256 fun i => f i + sign.val * g i ⦄ := by
  have := sylvester_val
  have := hr.1
  unfold hadamard.add_run hadamard.add_run_loop
  refine span_loop _ (fun j s => Ints s.val 256 fun i => if i < j then f i + sign.val * g i else f i) _ _ _ _ (by simp) (by simpa) ?_ ?_
  · intro j it it' x _ hj hn h1
    have := h1.1
    simp only [hadamard.add_run_loop.body, hn, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb'⟩
    have ea : a.val = f j.val := by simpa [ha] using h1.get (i := j.val) (by omega)
    have eb : b.val = g j.val := by simpa [hb'] using hr.get (i := j.val) (by omega)
    have hb := hb j.val (by omega)
    have em := wmul sign b (by rw [eb]; omega)
    rw [abs_lt, abs_lt] at hb
    simp only [lift, bind_tc_ok]
    step as ⟨s, hs⟩
    refine ⟨_, rfl, ?_⟩
    simp only [hs, Slice.set_val_eq]
    refine h1.set (by rw [wadd _ _ (by rw [em, ea, eb, abs_lt]; omega), em, ea, eb]; simp) fun i _ c => ?_
    split_ifs <;> first | rfl | omega
  · intro it it' x hn h1
    simp only [hadamard.add_run_loop.body, hn, bind_tc_ok]
    exact ⟨_, rfl, h1.congr fun i hi => if_pos (by omega)⟩

theorem row_le {a j n : ℕ} (hb : ∀ i < 11264, |g i| ≤ 2 ^ 51) (hj : j < 256) (hn : n ≤ 44) :
    |∑ b ∈ Finset.range n, Pal a b * g (256 * b + j)| ≤ 44 * 2 ^ 51 := by
  refine (Mixer.abs_sum_le (B := 2 ^ 51) (Mixer.pal_abs a) fun b _ => hb _ (by omega)).trans ?_
  have : (n : ℤ) ≤ 44 := by exact_mod_cast hn
  omega
theorem add_row_spec (sums : Slice I64) (signs : Array I64 44#usize) (x : Slice I64) (a : ℕ) (hs : Ints sums.val 256 0)
    (hp : Ints signs.val 44 (Pal a)) (hx : Ints x.val 11264 g) (hb : ∀ i < 11264, |g i| ≤ 2 ^ 51) :
    hadamard.add_row sums signs x ⦃ r => Ints r.val 256 fun j => ∑ b ∈ Finset.range 44, Pal a b * g (256 * b + j) ⦄ := by
  have sy := sylvester_val
  have pa := paley_val
  have := hx.1
  unfold hadamard.add_row hadamard.add_row_loop
  refine span_loop _ (fun n s => Ints s.val 256 fun j => ∑ b ∈ Finset.range n, Pal a b * g (256 * b + j)) _ _ _ _ (by simp)
    (hs.congr fun _ _ => by simp) ?_ ?_
  · intro b it it' s _ hb' hn h1
    simp only [hadamard.add_row_loop.body, hn, bind_tc_ok]
    step as ⟨p, ep⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    rw [sy] at e1 e3
    step as ⟨w, w1, w2⟩
    have ep : p.val = Pal a b.val := ep ▸ hp.get (i := b.val) (by scalar_tac)
    have hw : Ints w.val 256 fun i => g (256 * b.val + i) := by
      rw [w1, e1]; exact hx.slice (by omega) (by omega)
    step with add_run_spec s p w h1 hw (fun i hi => ⟨(row_le hb hi (by omega)).trans_lt (by decide), by
      rw [abs_mul, ep, Mixer.pal_abs, one_mul]; exact (hb _ (by omega)).trans_lt (by decide)⟩) as ⟨r, hr⟩
    exact ⟨_, rfl, hr.congr fun i _ => by rw [Finset.sum_range_succ, ep]⟩
  · intro it it' s hn h1
    simp only [hadamard.add_row_loop.body, hn, bind_tc_ok]
    exact ⟨_, rfl, pa ▸ h1⟩

theorem paley_spec (x out : Slice I64) (hx : Ints x.val 11264 g) (ho : Ints out.val 11264 0) (hb : ∀ i < 11264, |g i| ≤ 2 ^ 51) :
    hadamard.paley x out ⦃ r => Ints r.val 11264 (Mixer.rows g 44) ⦄ := by
  have sy := sylvester_val
  have pa := paley_val
  unfold hadamard.paley hadamard.paley_loop
  step as ⟨rows, hrows⟩
  refine span_loop _ (fun a s => Ints s.val 11264 fun i => if i < 256 * a then Mixer.rows g 44 i else 0) _ _ _ _ (by simp)
    (ho.congr fun _ _ => by simp) ?_ ?_
  · intro a it it' s _ ha hn h1
    have := h1.1
    simp only [hadamard.paley_loop.body, hn, bind_tc_ok]
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    rw [sy] at e0 e2
    step as ⟨w, back, w1, w2, w3⟩
    have hw : Ints w.val 256 0 := by
      rw [w1, e0]
      exact (h1.slice (by omega) (by omega)).congr fun i _ => if_neg (by omega)
    step as ⟨p, ep⟩
    have hp : Ints p.val 44 (Pal a.val) := by
      have := hrows a.val (by omega)
      rwa [getElem!_pos _ _ (by scalar_tac), ← ep] at this
    step with add_row_spec w p x a.val hw hp hx hb as ⟨r, hr⟩
    refine ⟨_, rfl, ?_⟩
    rw [w3, Slice.setSlice!_val, e0]
    refine (h1.put hr (by omega)).congr fun i _ => ?_
    split
    · rw [if_pos (by omega), Mixer.rows, show i / 256 = a.val by omega, show i % 256 = i - 256 * a.val by omega]
    · split_ifs <;> first | rfl | omega
  · intro it it' s hn h1
    simp only [hadamard.paley_loop.body, hn, bind_tc_ok]
    exact ⟨_, rfl, h1.congr fun i hi => if_pos (by omega)⟩

theorem secret_new {T : Type} (W : secret.Wipe T) (x : T) : secret.Secret.new W x = ok x := rfl
theorem secret_deref {T : Type} (W : secret.Wipe T) (x : secret.Secret T) : secret.Secret.Insts.CoreOpsDerefDeref.deref W x = ok x := rfl
theorem secret_deref_mut {T : Type} (W : secret.Wipe T) (x : secret.Secret T) :
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut W x = ok (x, id) := rfl

theorem stage_bound (hb : ∀ i < 11264, |f i| ≤ 2 ^ 43) : ∀ i < 11264, |Mixer.stage f 256 i| ≤ 2 ^ 51 := fun _ hi =>
  (Mixer.stage_le (B := 2 ^ 43) (m := 256) (n := 44) hb hi).trans (by decide)
theorem hd_bound (hb : ∀ i < 11264, |f i| ≤ 2 ^ 43) {i : ℕ} (hi : i < 11264) : |Mixer.hd f i| ≤ 44 * 2 ^ 51 :=
  Mixer.rows_stage f hi ▸ row_le (stage_bound hb) (Nat.mod_lt _ (by decide)) le_rfl
theorem zeros {v : alloc.vec.Vec I64} {n : ℕ} (h : v.val = List.replicate n 0#i64) : Ints v.val n 0 :=
  ⟨by simp [h], fun i hi => by simp [h, hi]⟩
theorem mix_spec (x : Slice I64) (h : Ints x.val 11264 f) (hb : ∀ i < 11264, |f i| ≤ 2 ^ 43) :
    hadamard.mix x ⦃ r => Ints r.val 11264 (Mixer.hd f) ⦄ := by
  have := h.1
  unfold hadamard.mix
  simp only [secret_new, secret_deref, secret_deref_mut, lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  step as ⟨o, ho⟩
  step
  step as ⟨o', ho'⟩
  step as ⟨v, hv, _⟩
  step with sylvester_spec x h hb as ⟨s, hs⟩
  step with paley_spec s v.slice hs (zeros (ho' ▸ hv)) (stage_bound hb) as ⟨r, hr⟩
  have d : ∀ v : alloc.vec.Vec I64, v.deref.val = v.val := fun _ => by simp [alloc.vec.Vec.deref]
  step as ⟨z, hz⟩
  · rw [Slice.length, Slice.length, d]; exact hs.1.trans hr.1.symm
  rw [hz, d]
  exact hr.congr fun _ hi => Mixer.rows_stage f hi
end Refine.Helped.Circ
