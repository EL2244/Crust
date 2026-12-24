import Refine.LargeEngine.Proof.Ordered.Kit
/-! Images in the next narrower ring, and seats. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Places
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Plan Step To Form Star Op Wire)
open large_engine.places (Stage)
open Refine.LargeEngine.Calls Refine.LargeEngine.Proof.Supply

theorem deref_val {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
theorem plane_deref {ty : UScalarTy} {ρ : Ring} {n : ℕ} {f : ℕ → ℤ} (v : alloc.vec.Vec (UScalar ty)) (h : Plane ρ n v.val f) :
    Plane ρ n v.deref.val f := by rwa [deref_val]
theorem narrow {S S' : Type} {ty ty' : UScalarTy} {ρ σ : Ring} (hρ : ρ ≠ .Bit) (hσ : σ ≠ .Bit) (d : size σ ∣ size ρ) {x : Planes S (UScalar ty)}
    {y : Planes S' (UScalar ty')} {g : Grid} (hx : Holds ρ x g) (p : y.planes = x.planes) (c : y.count = x.count)
    (l : y.data.val.length = x.data.val.length) (e : ∀ j < x.data.val.length, y.data.val[j]!.val = x.data.val[j]!.val % size σ) :
    Holds σ y g := by
  have len := hx.length
  refine holds_of_see (p ▸ hx.planes) (c ▸ hx.count) hx.caps (by rw [l, len, wordsFor_of_ne hρ, wordsFor_of_ne hσ])
    (reduced_of_lt fun i hi => ?_) fun k hk i hi => ?_
  · rw [per_of_ne hσ, one_mul, l] at hi
    rw [lane_of_ne hσ, nats_getD!, e i hi]
    exact Nat.mod_lt _ (size_pos σ)
  · have := congrArg (ZMod.castHom d (ZMod (size σ))) (hx.see hk (i := i) (by
      simpa [per_of_ne hσ, per_of_ne hρ, wordsFor_of_ne hρ, wordsFor_of_ne hσ] using hi))
    simp only [per_of_ne hσ, per_of_ne hρ, wordsFor_of_ne hρ, wordsFor_of_ne hσ, one_mul] at *
    rw [if_pos hi] at this ⊢
    rw [see, lane_of_ne hρ, nats_getD!, map_natCast, map_intCast] at this
    rw [see, lane_of_ne hσ, nats_getD!, e _ (len ▸ index_lt hk hi), ZMod.natCast_mod, this]
theorem set_cast {ty ty' : UScalarTy} {x : List (UScalar ty)} {y : List (UScalar ty')} {i : ℕ} (hi : i < x.length) (l : y.length = x.length)
    (e : ∀ j < i, y[j]!.val = x[j]!.val % 2 ^ ty'.numBits) :
    ∀ j < i + 1, (y.set i (UScalar.cast ty' x[i]))[j]!.val = x[j]!.val % 2 ^ ty'.numBits := fun j hj => by
  by_cases c : j = i
  · subst c
    rw [bang (by simp; omega), List.getElem_set_self, UScalar.cast_val_eq, bang hi]
  · rw [← e j (by omega), bang (by simp; omega), List.getElem_set_ne (by omega), bang]

variable [W : Fact Words64]
theorem image_spec (d : base.Data) (v : Vector) (h : IsData d v) : places.image d ⦃ r => IsData r (image v) ⦄ := by
  rcases v with _ | ⟨ρ, g⟩
  · rw [isData_none.1 h]; simp [places.image, image, IsData]
  cases d <;> cases ρ <;> first | exact h.elim | skip
  case Wide x =>
    have hx : Holds .Wide x g := h
    have := hx.small
    unfold places.image places.image_loop0
    refine spec_bind (Planes.new_spec _ _ _ (hx.planes ▸ hx.caps.1) (hx.count ▸ hx.caps.2)) fun out ho => spec_bind (index_loop _
      (fun k (y : Planes base.Small U32) => y.planes = x.planes ∧ y.count = x.count ∧ y.data.val.length = x.data.val.length ∧
        ∀ j < k, y.data.val[j]!.val = x.data.val[j]!.val % 2 ^ UScalarTy.U32.numBits) (fun y => Holds .Small y g) _ _ _ (by simp)
      ⟨UScalar.eq_of_val_eq ho.planes, UScalar.eq_of_val_eq ho.count, by rw [ho.length, hx.length, ← hx.planes, ← hx.count]; rfl, by simp⟩ ?_ ?_)
      fun r hr => (spec_ok _).2 hr
    · rintro i it it' y hi nx ⟨p, c, l, e⟩
      have hi : i.val < x.data.val.length := by simpa using hi
      simp only [places.image_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, Build.idx _ _ hi, Build.idxMut _ _ (l ▸ hi), lift]
      refine (spec_ok _).2 ⟨_, rfl, p, c, ?_⟩
      rw [Build.vec_val (by simp; omega)]
      exact ⟨by simpa using l, set_cast hi l e⟩
    · rintro it it' y nx ⟨p, c, l, e⟩
      simp only [places.image_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, narrow (by simp) (by simp) (size_dvd_pub .Small) hx p c l fun j hj => e j (by simpa using hj)⟩
  case Huge x =>
    have hx : Holds .Huge x g := h
    have := hx.small
    unfold places.image places.image_loop1
    refine spec_bind (Planes.new_spec _ _ _ (hx.planes ▸ hx.caps.1) (hx.count ▸ hx.caps.2)) fun out ho => spec_bind (index_loop _
      (fun k (y : Planes base.Wide U64) => y.planes = x.planes ∧ y.count = x.count ∧ y.data.val.length = x.data.val.length ∧
        ∀ j < k, y.data.val[j]!.val = x.data.val[j]!.val % 2 ^ UScalarTy.U64.numBits) (fun y => Holds .Wide y g) _ _ _ (by simp)
      ⟨UScalar.eq_of_val_eq ho.planes, UScalar.eq_of_val_eq ho.count, by rw [ho.length, hx.length, ← hx.planes, ← hx.count]; rfl, by simp⟩ ?_ ?_)
      fun r hr => (spec_ok _).2 hr
    · rintro i it it' y hi nx ⟨p, c, l, e⟩
      have hi : i.val < x.data.val.length := by simpa using hi
      simp only [places.image_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, Build.idx _ _ hi, Build.idxMut _ _ (l ▸ hi), lift]
      refine (spec_ok _).2 ⟨_, rfl, p, c, ?_⟩
      rw [Build.vec_val (by simp; omega)]
      exact ⟨by simpa using l, set_cast hi l e⟩
    · rintro it it' y nx ⟨p, c, l, e⟩
      simp only [places.image_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, narrow (by simp) (by simp) (by norm_num [size]) hx p c l fun j hj => e j (by simpa using hj)⟩
  all_goals simp [places.image, image, IsData]
theorem seat_spec (aimAt : To) (count v i : Usize) (hp : ∀ p, aimAt = .Coordinates p → 1 ≤ p.val) (hc : count.val < 2 ^ 44)
    (hv : v.val < 2 ^ 16) (hi : i.val < 2 ^ 44) : places.seat aimAt count v i ⦃ r => pairOf r = seat aimAt count.val v.val i.val ⦄ := by
  have m := Nat.mul_le_mul_right count.val (show v.val % 4 ≤ 4 by omega)
  unfold places.seat seat
  cases aimAt
  case Coordinates p =>
    have := hp p rfl
    have := Nat.mod_le i.val p.val
    exact spec_bind (div_ok _ _ (by simp)) fun a ha => spec_bind (mul_ok _ _ (by simp [ha]; omega)) fun b hb =>
      spec_bind (rem_ok _ _ (by omega)) fun c hc => spec_bind (add_ok _ _ (by simp [ha, hb, hc]; omega)) fun d hd =>
      spec_bind (rem_ok _ _ (by simp)) fun e he => spec_bind (mul_ok _ _ (by simp [he]; omega)) fun f hf =>
      spec_bind (add_ok _ _ (by simp [he, hf]; omega)) fun g hg => spec_bind (div_ok _ _ (by omega)) fun k hk =>
      (spec_ok _).2 (by simp [pairOf, *])
  case Level => exact spec_bind (rem_ok _ _ (by simp)) fun a ha => spec_bind (div_ok _ _ (by simp)) fun b hb => (spec_ok _).2 (by simp [pairOf, *])
  all_goals exact spec_bind (div_ok _ _ (by simp)) fun a ha => spec_bind (rem_ok _ _ (by simp)) fun e he =>
    spec_bind (mul_ok _ _ (by simp [he]; omega)) fun f hf => spec_bind (add_ok _ _ (by simp [he, hf]; omega)) fun g hg =>
    (spec_ok _).2 (by simp [pairOf, *])

end Refine.LargeEngine.Proof.Places
