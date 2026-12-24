import Refine.Digest.Statement.Raw
import Refine.Digest.Proof.Shown
import Refine.Digest.Proof.Stream

/-! Distinct cells of a uniform function are uniform. -/

noncomputable section
namespace Refine.Digest

open Aeneas Aeneas.Std aggregate_digest Common Classical Function

theorem map_hom {G G' : Type} [AddCommGroup G] [AddCommGroup G'] {_ : Fintype G} {_ : Fintype G'} {_ : Nonempty G}
    {_ : Nonempty G'} (φ : G →+ G') (h : Surjective φ) : (unif G).map φ = unif G' := by
  have c : ∀ y, (unif G).map φ y = (unif G).map φ 0 := fun y => by
    obtain ⟨x₀, rfl⟩ := h y
    rw [PMF.map_apply, PMF.map_apply, ← (Equiv.addRight x₀).tsum_eq]
    refine tsum_congr fun x => ?_
    simp only [PMF.uniformOfFintype_apply, Equiv.coe_addRight, map_add, right_eq_add]
    exact if_congr eq_comm rfl rfl
  ext y
  have s := ((unif G).map φ).tsum_coe
  rw [tsum_congr c, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at s
  rw [c, PMF.uniformOfFintype_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left s
theorem cells {I J A C V : Type} [AddCommGroup V] {_ : Fintype (I → J → V)} {_ : Fintype (A → C → V)} {_ : Nonempty (I → J → V)}
    {_ : Nonempty (A → C → V)} (ι : A × C → I × J) (h : Injective ι) :
    (unif (I → J → V)).map (fun H a c => H (ι (a, c)).1 (ι (a, c)).2) = unif (A → C → V) :=
  map_hom ⟨⟨fun H a c => H (ι (a, c)).1 (ι (a, c)).2, rfl⟩, fun _ _ => rfl⟩ fun T =>
    ⟨fun i j => extend ι (fun p => T p.1 p.2) 0 (i, j), funext₂ fun a c => h.extend_apply (fun p => T p.1 p.2) 0 (a, c)⟩
theorem frame_length (α : Fin 8 → Fin 256) (j : ℕ) : (frame (List.ofFn α) j).length = 144 := by
  have len (x : ℕ) : (Fips204.integerToBytes x 4).length = 4 := by simp [Fips204.integerToBytes]
  have label : "aggregate/matrix".toList.length = 16 := by decide +kernel
  unfold frame
  rw [List.length_append, List.length_append, List.length_append, List.length_append, List.length_map, label, List.length_replicate,
    len, len, List.length_ofFn]
theorem fix_inj {n : ℕ} {x y : Bytes} (hx : x.length = n) (hy : y.length = n) (h : Rust.fix n x = Rust.fix n y) : x = y :=
  List.ext_getElem (hx.trans hy.symm) fun i a b => by
    simpa [Rust.fix, List.getD_eq_getElem?_getD, a, b] using congrFun h ⟨i, hx ▸ a⟩

theorem raw : Raw := by
  have e : streamed = fun H α (i : Fin 57936) => H (Rust.fix 144 (frame (List.ofFn α) (i.val / 64))) (.ofNat _ i.val) := by
    funext H α i
    have h := okOr_spec (@streams (fun y => H (Rust.fix 144 y)) (answering H) (fun _ => rfl) (Rust.arr 8#usize α)) (.repeat _ 0#u8) i i.2
    exact h.trans (congrArg (fun y => H (Rust.fix 144 (frame y (i.val / 64))) (.ofNat _ i.val)) (Rust.bytes_arr 8#usize α))
  rw [Raw, e]
  refine cells (fun p : (Fin 8 → Fin 256) × Fin 57936 => (Rust.fix 144 (frame (List.ofFn p.1) (p.2.val / 64)), Fin.ofNat 64 p.2.val)) ?_
  rintro ⟨a, i⟩ ⟨a', i'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨k1, k2⟩ := frames _ _ _ _ List.length_ofFn List.length_ofFn (by omega) (by omega)
    (fix_inj (frame_length ..) (frame_length ..) h1)
  have : i.val % 64 = i'.val % 64 := congrArg Fin.val h2
  exact Prod.ext (List.ofFn_injective k1) (Fin.ext (by dsimp only at k2 ⊢; omega))

end Refine.Digest
