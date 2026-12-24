import Refine.Pingo.Statement.Glue
import Refine.Pingo.Proof.Store.Key
import Refine.Mldsa.Proof.Exact
import Fips204.Proof.RoundTrip
/-! # A group that is read can steer and combine -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Fips204 (ml65)
open List (range)
set_option maxRecDepth 20000
namespace Gl
theorem high_range (r : Fq) : 0 ≤ (Fips204.power2Round r).1 ∧ (Fips204.power2Round r).1 < 1024 := by
  have h : r.val < 8380417 := ZMod.val_lt r
  simp only [Fips204.power2Round, Common.modpm, Fips204.d]
  split_ifs <;> constructor <;> omega
theorem at_flat {α β γ : Type} [Inhabited α] [Inhabited β] (l : List α) (f : α → List β) (g : β → γ) (F : ℕ → γ) (h : ∀ a, (f a).length = 256)
    (e : (l.flatMap f).map g = (range 1536).map F) : l.length = 6 ∧ ∀ j < 6, ∀ i < 256, g (f l[j]!)[i]! = F (256 * j + i) := by
  have n : l.length = 6 := by
    have := congrArg List.length e
    rw [List.length_map, List.length_map, List.length_range, Sto.flat_len l f 256 h] at this; omega
  refine ⟨n, fun j hj i hi => ?_⟩
  have a := Sto.flat_at l f 256 h j i (by omega) hi
  have b := congrArg (·[j * 256 + i]?) e
  simp only [List.getElem?_map] at b
  rw [a, List.getElem?_range (by omega), List.getElem?_eq_getElem (by rw [h]; exact hi)] at b
  rw [getElem!_pos l j (by omega), getElem!_pos _ i (by rw [h]; exact hi), show 256 * j + i = j * 256 + i by ring]
  simpa using b
end Gl
open Gl

theorem glues : Glues := fun g ρ x h => by
  have lr : x.rho.length = 32 := by rw [← h.more.2.1]; simp [bytes]
  obtain ⟨n1, v1⟩ := at_flat g.public.t1.val (nats ·.val) (Nat.cast : ℕ → ℤ) _ (fun a => by simp [nats]) h.more.2.2
  obtain ⟨n0, v0⟩ := at_flat g.public.t0.val (ints ·.val) id (fun c => (x.high c).2) (fun a => by simp [ints]) (by simpa using h.key.2.2)
  have nat (a : Mldsa.Poly) (i : ℕ) (hi : i < 256) : (nats a.val)[i]! = (a.val[i]! : U32).val := by
    rw [getElem!_pos _ i (by simp [nats, hi]), getElem!_pos a.val i (by simp [hi])]; simp [nats]
  have int (a : Std.Array I64 256#usize) (i : ℕ) (hi : i < 256) : (ints a.val)[i]! = (a.val[i]! : I64).val := by
    rw [getElem!_pos _ i (by simp [ints, hi]), getElem!_pos a.val i (by simp [hi])]; simp [ints]
  obtain ⟨t1, t2⟩ := Fips204.pk_trip (p := ml65) x.rho (.ofFn fun j => .ofFn fun i => (x.high (256 * j + i)).1) lr fun i j => by
    simpa [Record.high] using high_range _
  refine ⟨⟨h.group.2.1, ?_, h.group.2.2, ⟨⟨n1.ge, fun j hj i hi => ?_⟩, ?_⟩, h.fraction.1, h.fraction.2.1, rfl⟩,
    h.more.1, fun _ => ⟨⟨_, h.group.2.2, rfl⟩, n0, fun i => ?_⟩, ?_⟩
  · have := congrArg List.length h.key.1
    rw [Record.pk, t1] at this
    simpa [bytes] using this
  · have := v1 j hj i hi
    rw [nat _ _ hi] at this
    have b := (high_range ((x.t[256 * j + i]! : ℕ) : Fq)).2
    have : ((((g.public.t1.val[j]!).val[i]!).val : ℕ) : ℤ) < 1024 := this ▸ b
    show _ < 8380417
    omega
  · rw [h.key.1, Record.pk, t2]
    refine Vector.ext fun j hj => Vector.ext fun i hi => ?_
    have := v1 j hj i hi
    rw [nat _ _ hi] at this
    simp only [Mldsa.vi, Mldsa.ri, Vector.getElem_ofFn]
    exact this
  · have hi := i.2
    have := v0 (i.val / 256) (by omega) (i.val % 256) (by omega)
    rw [id, int _ _ (by omega), show 256 * (i.val / 256) + i.val % 256 = i.val by omega] at this
    rw [this, Record.high, Fips204.power2Round, Common.low_form]; rfl
  · dsimp only
    rw [h.key.1, Record.pk, t2]
    refine ⟨fun e => Option.isSome_iff_exists.2 ⟨_, e⟩, fun e => ?_⟩
    obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 e
    have := Mldsa.expandA_total (p := ml65) (X := Fips204.real) (b := Mldsa.used) (rho := x.rho) (A := A) hA
    show _ = some _
    rw [hA, this]; rfl

end Refine.Pingo
