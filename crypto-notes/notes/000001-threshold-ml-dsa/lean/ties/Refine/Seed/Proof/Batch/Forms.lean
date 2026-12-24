import Refine.Seed.Proof.Batch.Back
import Refine.Seed.Proof.Lock

/-! # The list of keys is affine, and a change of values hides a change of tails -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising

/-! ## Affine maps -/

section Aff
variable {X : Type} [AddCommGroup X] [Module F X]

/-- g is a linear form plus a constant. -/
def Aff (g : X → F) : Prop := ∃ (L : X →ₗ[F] F) (c : F), ∀ x, g x = L x + c

theorem Aff.const (c : F) : Aff fun _ : X => c := ⟨0, c, fun _ => (zero_add c).symm⟩
theorem Aff.add {g h : X → F} : Aff g → Aff h → Aff fun x => g x + h x
  | ⟨L, c, e⟩, ⟨M, d, f⟩ => ⟨L + M, c + d, fun x => by simp only [e, f, LinearMap.add_apply]; ring⟩
theorem Aff.left {g : X → F} (a : F) : Aff g → Aff fun x => a * g x
  | ⟨L, c, e⟩ => ⟨a • L, a * c, fun x => by simp only [e, LinearMap.smul_apply, smul_eq_mul]; ring⟩
theorem Aff.right {g : X → F} (a : F) (h : Aff g) : Aff fun x => g x * a := by
  simpa only [mul_comm a] using h.left a
theorem Aff.sub {g h : X → F} (a : Aff g) (b : Aff h) : Aff fun x => g x - h x := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using a.add (b.left (-1))
theorem Aff.sum {ι : Type} (s : Finset ι) {g : ι → X → F} (h : ∀ i, Aff (g i)) : Aff fun x => ∑ i ∈ s, g i x := by
  choose L c e using h
  exact ⟨∑ i ∈ s, L i, ∑ i ∈ s, c i, fun x => by
    rw [LinearMap.sum_apply, ← sum_add_distrib]; exact sum_congr rfl fun i _ => e i x⟩

/-- A list of one length whose values are affine. -/
def AffL (g : X → List F) : Prop := (∃ n, ∀ x, (g x).length = n) ∧ ∀ i, Aff fun x => (g x).getD i 0

theorem AffL.ofFn {n : ℕ} {g : X → Fin n → F} (h : ∀ i, Aff (g · i)) : AffL fun x => List.ofFn (g x) := by
  refine ⟨⟨n, fun _ => List.length_ofFn⟩, fun i => ?_⟩
  by_cases c : i < n
  · exact (funext fun x => Params.getD_of (Params.ofFn_at' (g x) ⟨i, c⟩) : (fun x => (List.ofFn (g x)).getD i 0) = _) ▸ h ⟨i, c⟩
  · exact (funext fun x => List.getD_eq_default _ _ (by rw [List.length_ofFn]; omega) :
      (fun x => (List.ofFn (g x)).getD i 0) = fun _ => 0) ▸ Aff.const 0
theorem AffL.append {g h : X → List F} (a : AffL g) (b : AffL h) : AffL fun x => g x ++ h x := by
  obtain ⟨⟨n, e⟩, a⟩ := a
  obtain ⟨⟨k, f⟩, b⟩ := b
  refine ⟨⟨n + k, fun x => by rw [List.length_append, e, f]⟩, fun i => ?_⟩
  by_cases c : i < n
  · simpa only [List.getD_append _ _ _ _ (e _ ▸ c : i < (g _).length)] using a i
  · simpa only [List.getD_append_right _ _ _ _ (e _ ▸ not_lt.1 c : (g _).length ≤ i), e] using b (i - n)
theorem AffL.flatMap {α : Type} {g : α → X → List F} : ∀ l : List α, (∀ a ∈ l, AffL (g a)) →
    AffL fun x => l.flatMap (g · x)
  | [], _ => ⟨⟨0, fun _ => rfl⟩, fun _ => Aff.const 0⟩
  | a :: l, h => (h a List.mem_cons_self).append (AffL.flatMap l fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem Aff.ntt {g : X → Fin 256 → F} (h : ∀ k, Aff (g · k)) (k : Fin 256) : Aff fun x => nttOne (g x) k := by
  simp only [nttOne]
  exact Aff.sum _ fun _ => (h _).right _
theorem Aff.base (a : Fin 256 → F) {g : X → Fin 256 → F} (h : ∀ k, Aff (g · k)) (k : Fin 256) :
    Aff fun x => baseMul a (g x) k := by
  simp only [baseMul]
  split
  · exact ((h _).left _).add (((h _).left _).right _)
  · exact ((h _).left _).add ((h _).left _)
theorem Aff.pack {g : X → List F} (h : AffL g) (k : Fin 205) : Aff fun x => _root_.Seed.Keys.pack (kvec (g x)) k := by
  refine Aff.sum _ fun e => Aff.left _ ?_
  split
  · exact (h.2 _).add (.const 2)
  · exact .const 0
end Aff

theorem linearPart_eq {A B S : Type} [Fintype A] [Fintype B] (g : (A → F) × (B → F) → S → F) (h : ∀ s, Aff (g · s)) (x) :
    linearPart g x + g 0 = g x := by
  choose L c e using h
  have e0 : ∀ x, g x = LinearMap.pi L x + c := fun x => funext fun s => e s x
  have : linearPart g = LinearMap.pi L := by
    refine LinearMap.prod_ext ((Pi.basisFun F A).ext fun v => ?_) ((Pi.basisFun F B).ext fun v => ?_)
    · rw [linearPart, LinearMap.coprod_inl, Module.Basis.constr_basis, e0, e0 0, map_zero, zero_add, add_sub_cancel_right,
        Pi.basisFun_apply]; rfl
    · rw [linearPart, LinearMap.coprod_inr, Module.Basis.constr_basis, e0, e0 0, map_zero, zero_add, add_sub_cancel_right,
        Pi.basisFun_apply]; rfl
  rw [this, e0 x, e0 0, map_zero, zero_add]

/-! ## Secrets -/

/-- If the squares give a secret, they name the places that it reads. -/
theorem secret_places {q : List F} (h : (secretWith [] q).isSome) : ∃ U : List ℕ, U.Nodup ∧ 8192 ≤ U.length ∧
    (∀ i ∈ U, i < 8224 ∧ invRoot (q.getD i 0) ≠ 0) ∧ ∀ a, secretWith a q = some (List.ofFn fun c : Fin 2048 => ∑ e : Fin 4,
      a.getD (U.getD (4 * c.val + e.val) 0) 0 * invRoot (q.getD (U.getD (4 * c.val + e.val) 0) 0) * 2⁻¹) := by
  unfold secretWith at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i k
    refine ⟨_, List.nodup_range.filter _, k.2, fun i hi => ?_, fun a => if_pos k⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hi
    obtain ⟨h2, y, y1, y2, y3⟩ := of_decide_eq_true h2
    refine ⟨List.mem_range.1 h1, ?_⟩
    rw [invRoot, if_pos ⟨y, y1, y2, y3⟩]
    refine inv_ne_zero fun z => h2 ?_
    have := (Classical.epsilon_spec (p := fun r : F => 1 ≤ r.val ∧ r.val ≤ 1664 ∧ r * r = q.getD i 0)
      ⟨y, by rw [val_cast (by omega)]; exact ⟨y1, y2, y3⟩⟩).2.2
    rw [← this, show Classical.epsilon _ = _ from z, zero_mul]
  · cases h

variable {st : setup.Setup}

theorem keysList_aff (H : Calls) (y : _root_.Seed.Phase.Slot (types st) → F) (ω) : AffL (keysList H y ω) := by
  refine AffL.flatMap _ fun r hr => ?_
  obtain ⟨U, -, -, -, e⟩ := secret_places (List.mem_filter.1 hr).2
  have p1 : ∀ i, Aff fun x : (Fin (keys st * 8268) → F) × (Fin (keys st * 205) → F) => (List.ofFn x.1).getD i 0 :=
    (AffL.ofFn (g := Prod.fst) fun i => ⟨.proj i ∘ₗ .fst F _ _, 0, fun _ => (add_zero _).symm⟩).2
  have p2 : ∀ i, Aff fun x : (Fin (keys st * 8268) → F) × (Fin (keys st * 205) → F) => (List.ofFn x.2).getD i 0 :=
    (AffL.ofFn (g := Prod.snd) fun i => ⟨.proj i ∘ₗ .snd F _ _, 0, fun _ => (add_zero _).symm⟩).2
  have b : AffL fun x : (Fin (keys st * 8268) → F) × (Fin (keys st * 205) → F) =>
      (secretWith ((List.ofFn x.1).drop (8224 * r)) ((squaresList y).drop (8224 * r))).getD [] := by
    simp only [e, Option.getD_some, getD_drop (List.ofFn _)]
    exact .ofFn fun c => Aff.sum _ fun _ => ((p1 _).right _).right _
  refine (AffL.flatMap _ fun i _ => .ofFn fun k => ?_).append (.ofFn fun g => (Aff.pack b g).sub (p2 _))
  simp only [Pi.add_apply, Finset.sum_apply]
  exact (Aff.sum _ fun j => .base _ (.ntt fun _ => b.2 _) k).add (.ntt (fun _ => b.2 _) k)

theorem affine : Affine := fun H st γ a w y ω x => by
  refine linearPart_eq (keysAt H y ω) (fun s => ?_) x
  unfold keysAt
  split
  · exact (keysList_aff H y ω).2 _
  · exact .const 0

/-- Values that are zero past the squared ones, and give each rank a chosen secret. -/
theorem secret_hits (K : ℕ) (q : ℕ → List F) (G : ℕ → ℕ → F) : ∃ A : ℕ → F, (∀ v, K * 8224 ≤ v → A v = 0) ∧
    ∀ r < K, (secretWith [] (q r)).isSome → ∀ l : List F, (∀ i < 8224, l.getD i 0 = A (8224 * r + i)) →
      secretWith l (q r) = some (List.ofFn fun c : Fin 2048 => G r c.val) := by
  have : ∀ r, ∃ U : List ℕ, (secretWith [] (q r)).isSome → U.Nodup ∧ 8192 ≤ U.length ∧
      (∀ i ∈ U, i < 8224 ∧ invRoot ((q r).getD i 0) ≠ 0) ∧ ∀ a, secretWith a (q r) = some (List.ofFn fun c : Fin 2048 =>
        ∑ e : Fin 4, a.getD (U.getD (4 * c.val + e.val) 0) 0 *
          invRoot ((q r).getD (U.getD (4 * c.val + e.val) 0) 0) * 2⁻¹) := fun r => by
    by_cases h : (secretWith [] (q r)).isSome
    · exact (secret_places h).imp fun _ k _ => k
    · exact ⟨[], fun k => absurd k h⟩
  choose U hU using this
  refine ⟨fun v => if v < K * 8224 ∧ (U (v / 8224)).idxOf (v % 8224) % 4 = 0 then
    G (v / 8224) ((U (v / 8224)).idxOf (v % 8224) / 4) * 2 * (invRoot ((q (v / 8224)).getD (v % 8224) 0))⁻¹ else 0,
    fun v hv => if_neg fun k => by omega, fun r hr h l hl => ?_⟩
  obtain ⟨u1, u2, u3, u4⟩ := hU r h
  rw [u4]
  refine congrArg (fun g => some (List.ofFn g)) (funext fun c => ?_)
  have at' : ∀ e : Fin 4, l.getD ((U r).getD (4 * c.val + e.val) 0) 0 *
      invRoot ((q r).getD ((U r).getD (4 * c.val + e.val) 0) 0) * 2⁻¹ = if e = 0 then G r c.val else 0 := fun e => by
    have lt : 4 * c.val + e.val < (U r).length := by omega
    rw [List.getD_eq_getElem _ _ lt]
    obtain ⟨v1, v2⟩ := u3 _ (List.getElem_mem lt)
    have ix := u1.idxOf_getElem _ lt
    generalize (U r)[4 * c.val + e.val] = i at v1 v2 ix
    have d1 : (8224 * r + i) / 8224 = r := by omega
    have d2 : (8224 * r + i) % 8224 = i := by omega
    rw [hl i v1]
    dsimp only
    rw [d1, d2, ix]
    by_cases k : e = 0
    · subst k
      rw [if_pos ⟨by omega, by simp⟩, if_pos rfl, show (4 * c.val + (0 : Fin 4).val) / 4 = c.val by simp,
        inv_mul_cancel_right₀ v2, mul_inv_cancel_right₀ (by decide)]
    · rw [if_neg fun z => k (Fin.ext (by have := z.2; have := e.isLt; simp only [Fin.val_zero]; omega)), if_neg k,
        zero_mul, zero_mul]
  rw [sum_congr rfl fun e _ => at' e, sum_ite_eq', if_pos (mem_univ _)]

theorem getD_ofFn {n : ℕ} (g : ℕ → F) {i : ℕ} (h : i < n) : (List.ofFn fun c : Fin n => g c.val).getD i 0 = g i :=
  Params.getD_of (Params.ofFn_at' (fun c : Fin n => g c.val) ⟨i, h⟩)

theorem ntt_zero : nttOne 0 = 0 := funext fun k => by simp [nttOne]
theorem base_zero (a : Fin 256 → F) : baseMul a 0 = 0 := funext fun k => by simp [baseMul]

/-- The values that a rank adds to the list of keys, from its secret and the tails. -/
noncomputable def chunk (M : ℕ → ℕ → List F) (b : List F) (tl : ℕ → F) : List F :=
  (List.finRange 4).flatMap (fun i => List.ofFn (∑ j : Fin 4,
    baseMul (block (M i.val j.val) 0) (nttOne (block b j.val)) + nttOne (block b (4 + i.val)))) ++
  List.ofFn fun g : Fin 205 => _root_.Seed.Keys.pack (kvec b) g - tl g.val

/-- For any tails some secret gives the values that the zero secret gives with zero tails. -/
theorem chunk_hits (M : ℕ → ℕ → List F) (tl : ℕ → F) : ∃ G : ℕ → F,
    chunk M (List.ofFn fun c : Fin 2048 => G c.val) tl = chunk M (List.ofFn fun _ : Fin 2048 => 0) fun _ => 0 := by
  let S (c : ℕ) : F := if c % 5 = 0 then tl (c / 5) else 0
  choose E hE using fun i : ℕ => Locks.nttOne_surj
    (-∑ j : Fin 4, baseMul (block (M i j.val) 0) (nttOne fun k => S (256 * j.val + k.val)))
  let G (c : ℕ) : F := if c < 1024 then S c else E (c / 256 - 4) (.ofNat _ c)
  have z : ∀ j, block (List.ofFn fun _ : Fin 2048 => (0 : F)) j = 0 := fun j => funext fun k => by
    by_cases c : 256 * j + k.val < 2048
    · exact getD_ofFn (fun _ => 0) c
    · exact List.getD_eq_default _ _ (by rw [List.length_ofFn]; omega)
  refine ⟨G, ?_⟩
  unfold chunk
  refine congrArg₂ (· ++ ·) (List.flatMap_congr fun i _ => congrArg List.ofFn ?_) (congrArg List.ofFn (funext fun g => ?_))
  · have b1 : ∀ j : Fin 4, block (List.ofFn fun c : Fin 2048 => G c.val) j.val = fun k => S (256 * j.val + k.val) :=
      fun j => funext fun k => by
        have lt : 256 * j.val + k.val < 1024 := by omega
        exact (getD_ofFn G (lt.trans (by norm_num))).trans (if_pos lt)
    have b2 : block (List.ofFn fun c : Fin 2048 => G c.val) (4 + i.val) = E i.val := funext fun k =>
      (getD_ofFn G (by omega)).trans ((if_neg (by omega)).trans (congrArg₂ E (by omega) (Fin.ext (by
        show (256 * (4 + i.val) + k.val) % 256 = k.val; omega))))
    simp only [b1, b2, hE, z, ntt_zero, base_zero, add_neg_cancel, sum_const_zero, add_zero]
  · rw [sub_zero, sub_eq_iff_eq_add, _root_.Seed.Keys.pack, _root_.Seed.Keys.pack]
    have : tl g.val = ∑ e : Fin 5, if e = 0 then tl g.val else 0 := by rw [sum_ite_eq', if_pos (mem_univ _)]
    rw [this, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    split
    · rename_i h
      have i1 : 256 * ((5 * g.val + e.val) / 256) + (5 * g.val + e.val) % 256 = 5 * g.val + e.val := Nat.div_add_mod _ _
      have e1 : kvec (List.ofFn fun c : Fin 2048 => G c.val) ⟨(5 * g.val + e.val) / 256, by omega⟩
          (.ofNat _ (5 * g.val + e.val)) = if e = 0 then tl g.val else 0 := by
        refine (getD_ofFn G (by show 256 * (_ / 256) + _ % 256 < _; omega)).trans ?_
        show G (256 * ((5 * g.val + e.val) / 256) + (5 * g.val + e.val) % 256) = _
        rw [i1]
        refine (if_pos h).trans ?_
        by_cases k : e = 0
        · subst k; exact (if_pos (by simp)).trans ((congrArg tl (by simp)).trans (if_pos rfl).symm)
        · exact (if_neg fun z => k (Fin.ext (by have := e.isLt; simp only [Fin.val_zero]; omega))).trans (if_neg k).symm
      have e2 : kvec (List.ofFn fun _ : Fin 2048 => (0 : F)) ⟨(5 * g.val + e.val) / 256, by omega⟩
          (.ofNat _ (5 * g.val + e.val)) = 0 := congrFun (z _) _
      rw [e1, e2]
      split
      · rename_i k; subst k; simp; ring
      · ring
    · rename_i h
      rw [if_neg fun k => h (by subst k; have := g.isLt; simp only [Fin.val_zero]; omega), add_zero]

/-- For any tails some values that are zero at the digits give the list that zero values and tails give. -/
theorem keys_hit (H : Calls) (y : _root_.Seed.Phase.Slot (types st) → F) (ω) (t : Fin (keys st * 205) → F) :
    ∃ a : Fin (keys st * 8268) → F, (∀ l, a (digit st l) = 0) ∧ keysAt H y ω (a, t) = keysAt H y ω 0 := by
  choose G hG using fun r => chunk_hits (H.matrix (rhoBytes ω r)) fun g => (List.ofFn t).getD (205 * r + g) 0
  obtain ⟨A, a1, a2⟩ := secret_hits (keys st) (fun r => (squaresList y).drop (8224 * r)) G
  refine ⟨fun v => A v.val, fun l => a1 _ (Nat.le_add_right _ _), ?_⟩
  have : keysList H y ω (fun v => A v.val, t) = keysList H y ω 0 := by
    refine List.flatMap_congr fun r hr => ?_
    obtain ⟨r1, r2⟩ := List.mem_filter.1 hr
    have r1 := List.mem_range.1 r1
    have e1 := a2 r r1 r2 ((List.ofFn fun v : Fin (keys st * 8268) => A v.val).drop (8224 * r)) fun i hi => by
      rw [getD_drop]; exact getD_ofFn A (by omega)
    have zero : ∀ {n : ℕ} i, (List.ofFn (0 : Fin n → F)).getD i 0 = 0 := fun {n} i => by
      by_cases c : i < n
      · exact getD_ofFn (fun _ => 0) c
      · exact List.getD_eq_default _ _ (by rw [List.length_ofFn]; omega)
    obtain ⟨U, -, -, -, e⟩ := secret_places r2
    have e2 : secretWith ((List.ofFn (0 : Fin (keys st * 8268) → F)).drop (8224 * r)) ((squaresList y).drop (8224 * r)) =
        some (List.ofFn fun _ : Fin 2048 => 0) := by
      rw [e]
      exact congrArg (fun g => some (List.ofFn g)) (funext fun c => sum_eq_zero fun e _ => by
        rw [getD_drop, zero, zero_mul, zero_mul])
    show chunk _ ((secretWith ((List.ofFn fun v : Fin (keys st * 8268) => A v.val).drop _) _).getD [])
      (fun g => (List.ofFn t).getD (205 * r + g) 0) = chunk _ ((secretWith ((List.ofFn 0).drop _) _).getD [])
      fun g => (List.ofFn 0).getD (205 * r + g) 0
    rw [e1, e2, Option.getD_some, Option.getD_some, hG]
    simp only [zero]
  funext s
  rw [keysAt, keysAt, this]

/-- A linear change of values, zero at the digits, that hides the tails. -/
theorem exists_cover (H : Calls) (y : _root_.Seed.Phase.Slot (types st) → F) (ω) :
    ∃ C : (Fin (keys st * 205) → F) →ₗ[F] (Fin (keys st * 8268) → F), ∀ t,
      (∀ l, C t (digit st l) = 0) ∧ linearPart (keysAt H y ω) (C t, t) = 0 := by
  choose a a1 a2 using keys_hit H y ω
  let C := (Pi.basisFun F _).constr F fun i => a (Pi.basisFun F (Fin (keys st * 205)) i)
  have e1 : ∀ l, LinearMap.proj (digit st l) ∘ₗ C = 0 := fun l => (Pi.basisFun F _).ext fun i => by
    rw [LinearMap.comp_apply, Module.Basis.constr_basis]; exact a1 _ l
  have e2 : linearPart (keysAt H y ω) ∘ₗ C.prod .id = 0 := (Pi.basisFun F _).ext fun i => by
    have := affine H st ⟨0, 0⟩ 0 0 y ω (a (Pi.basisFun F _ i), Pi.basisFun F _ i)
    rw [a2] at this
    refine (congrArg (fun z => linearPart (keysAt H y ω) (z, Pi.basisFun F _ i)) (Module.Basis.constr_basis ..)).trans ?_
    exact add_eq_right.1 this
  exact ⟨C, fun t => ⟨fun l => LinearMap.congr_fun (e1 l) t, LinearMap.congr_fun e2 t⟩⟩

end Refine.Seed.Batch.Proof
