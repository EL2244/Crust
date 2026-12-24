import Moulin.Proof.Links.Base.EachLaw
import MoulinMajority.Proof.ByteFacts
import MoulinMajority.Proof.ByteGauss
open Common Shared Moulin.Sampler
noncomputable section
namespace MoulinMajority.Byte
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open Moulin.Engine (nth)
open scoped ENNReal

def wsum (ws : List ℕ) (Y : ℕ → ℤ) : ℤ := (ws.zipIdx.map fun x => (x.1 : ℤ) * Y x.2).sum

theorem wsum_cons (a : ℕ) (ws : List ℕ) (Y : ℕ → ℤ) : wsum (a :: ws) Y = a * Y 0 + wsum ws (fun i => Y (i + 1)) := by
  simp only [wsum, List.zipIdx_cons, List.map_cons, List.sum_cons, List.zipIdx_succ, List.map_map]
  rfl

theorem bind_eq (r : PMF ℤ) (f : ℤ → PMF ℤ) : (r >>= f) = r.bind f := rfl
theorem pure_eq (z : ℤ) : (pure z : PMF ℤ) = PMF.pure z := rfl
theorem each_succ {n : ℕ} (P : Fin (n + 1) → PMF ℤ) :
    each (n + 1) P = (P 0).bind fun a => (each n fun i => P i.succ).bind fun v => PMF.pure (Fin.cons a v) := rfl

theorem value_from (p : PMF ℤ) (ws : List ℕ) : ∀ q : PMF ℤ,
    ws.foldl (fun acc (k : ℕ) => do let v ← acc; let x ← p; pure (v + k * x)) q =
      q.bind fun v => (value p ws).bind fun w => PMF.pure (v + w) := by
  induction ws with
  | nil =>
    intro q
    simp only [List.foldl_nil, value]
    rw [show (pure 0 : PMF ℤ) = PMF.pure 0 from rfl]
    simp only [PMF.pure_bind, add_zero, PMF.bind_pure]
  | cons b ws ih =>
    intro q
    have hv : value p (b :: ws) = ((PMF.pure 0).bind fun v => p.bind fun x => PMF.pure (v + b * x)).bind
        fun u => (value p ws).bind fun w => PMF.pure (u + w) := by
      unfold value; rw [List.foldl_cons]; exact ih _
    rw [List.foldl_cons, ih, hv]
    simp only [bind_eq, pure_eq, PMF.bind_bind, PMF.pure_bind, zero_add, add_assoc]

theorem nth_cons_zero {n : ℕ} (x : ℤ) (v : Fin n → ℤ) : nth (Fin.cons x v : Fin (n + 1) → ℤ) 0 = x := by
  simp [nth]
theorem nth_cons_succ {n : ℕ} (x : ℤ) (v : Fin n → ℤ) (i : ℕ) : nth (Fin.cons x v : Fin (n + 1) → ℤ) (i + 1) = nth v i := by
  unfold nth
  by_cases h : i < n
  · rw [dif_pos (by omega), dif_pos h]
    exact Fin.cons_succ (α := fun _ => ℤ) x v ⟨i, h⟩
  · rw [dif_neg (by omega), dif_neg h]

theorem each_wsum (p : PMF ℤ) : ∀ ws : List ℕ,
    (each ws.length fun _ => p).map (fun X => wsum ws (nth X)) = value p ws
  | [] => by
    show (PMF.pure Fin.elim0).map _ = _
    rw [PMF.pure_map]; rfl
  | a :: ws => by
    have hv : value p (a :: ws) = ((PMF.pure 0).bind fun v => p.bind fun x => PMF.pure (v + a * x)).bind
        fun u => (value p ws).bind fun w => PMF.pure (u + w) := by
      unfold value; rw [List.foldl_cons]; exact value_from p ws _
    rw [hv, ← each_wsum p ws]
    rw [List.length_cons, each_succ]
    simp only [PMF.map_bind, PMF.pure_map, PMF.pure_bind, PMF.bind_bind, zero_add, PMF.bind_map, wsum_cons,
      nth_cons_zero, nth_cons_succ]
    rfl
theorem vec_law {X β : Type} [Fintype X] [Nonempty X] {N : ℕ} (g : X → β) [inst : Fintype (Fin N → X)] :
    (@PMF.uniformOfFintype (Fin N → X) inst _).map (fun b i => g (b i)) = each N fun _ => (unif X).map g := by
  obtain rfl : inst = Pi.instFintype := Subsingleton.elim _ _
  ext v
  rw [Circuit.Base.uniform_map_pi, Moulin.Base.Engine.Base.each_apply]

theorem block_law (ws : List ℕ) : (unif (Fin ws.length → Fin 16 → Fin 256)).map
    (fun B => wsum ws (nth fun idx => gaussOf (B idx))) = value (draw 13.2 155 16) ws := by
  rw [show (fun B : Fin ws.length → Fin 16 → Fin 256 => wsum ws (nth fun idx => gaussOf (B idx))) =
    (fun X => wsum ws (nth X)) ∘ (fun B idx => gaussOf (B idx)) from rfl, ← PMF.map_comp, vec_law, ← draw_eq, each_wsum]

theorem gaussAt_eq (t : Stream) (k : ℕ) (hk : k < 2 ^ 21) :
    gaussAt t k = gaussOf (fun j => t ⟨16 * k + j, by have := j.2; omega⟩) := by
  have r : integer (t.read (16 * k) 16) = ∑ j : Fin 16, (t ⟨16 * k + j, by have := j.2; omega⟩).val * 256 ^ j.val := by
    rw [Stream.read, integer_range, ← Fin.sum_univ_eq_sum_range (fun j => (nth t (16 * k + j)).val * 256 ^ j)]
    refine sum_congr rfl fun j _ => ?_
    simp only [nth, dif_pos (show 16 * k + j.val < 2 ^ 25 by have := j.2; omega)]
  show (let x := integer (t.read (16 * k) 16)
    (if x % 2 = 1 then (-1:ℤ) else 1) * (#{k ∈ Icc 1 155 | x / 2 < c 13.2 155 16 k} : ℤ)) = _
  rw [r]
  unfold gaussOf
  exact sign_mul _ _

theorem wsum_congr (ws : List ℕ) {Y Y' : ℕ → ℤ} (h : ∀ i < ws.length, Y i = Y' i) : wsum ws Y = wsum ws Y' := by
  unfold wsum
  congr 1
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨a, i⟩ := x
  rw [List.mem_zipIdx_iff_getElem?] at hx
  have : i < ws.length := (List.getElem?_eq_some_iff.1 hx).1
  simp [h i this]

theorem marginal2 {ι κ β : Type} [Fintype ι] [Fintype κ] [Fintype β] [Nonempty β] [inst : Fintype (Fin 4 → κ → β)]
    [inst' : Fintype (ι → β)] (e : ι → Fin 4 × κ) (he : e.Injective) :
    (@PMF.uniformOfFintype (Fin 4 → κ → β) inst _).map (fun s i => s (e i).1 (e i).2) = @PMF.uniformOfFintype (ι → β) inst' _ := by
  obtain rfl : inst = Pi.instFintype := Subsingleton.elim _ _
  rw [← Circuit.Base.uniform_map_equiv (Equiv.curry (Fin 4) κ β), PMF.map_comp]
  exact marginal e he
theorem nth_of_lt {α : Type} [Zero α] {n i : ℕ} (v : Fin n → α) (h : i < n) : nth v i = v ⟨i, h⟩ := dif_pos h

theorem place_lt {A L idx b : ℕ} (hA : (A + 1) * L ≤ 2 ^ 21) (hidx : idx < L) (hb : b < 16) : 16 * (A * L + idx) + b < 2 ^ 25 := by
  have : A * L + idx < (A + 1) * L := by nlinarith
  omega

theorem div_mod_inj {A A' L idx idx' : ℕ} (hidx : idx < L) (hidx' : idx' < L) (h : A * L + idx = A' * L + idx') :
    A = A' ∧ idx = idx' := by
  have hL : 0 < L := by omega
  have e1 : (A * L + idx) % L = idx := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hidx]
  have e2 : (A' * L + idx') % L = idx' := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hidx']
  have i : idx = idx' := by rw [← e1, ← e2, h]
  subst i
  exact ⟨Nat.eq_of_mul_eq_mul_right hL (by omega), rfl⟩

theorem ga_vec (d : ℕ × ℕ) {N : ℕ} (is : Fin N → ℕ) (hi : Function.Injective is)
    (hb : ∀ n, (is n / 4 + 1) * (weights d.1 d.2).length ≤ 2 ^ 21) :
    (unif (Fin 4 → Stream)).map (fun s n => drawGa (nth s) d (is n)) = each N fun _ => Moulin.Sampler.wide d := by
  set ws := weights d.1 d.2 with hws
  set L := ws.length with hL
  let e : Fin N × Fin L × Fin 16 → Fin 4 × Fin (2 ^ 25) := fun x =>
    (⟨is x.1 % 4, Nat.mod_lt _ (by norm_num)⟩, ⟨16 * (is x.1 / 4 * L + x.2.1) + x.2.2, place_lt (hb x.1) x.2.1.2 x.2.2.2⟩)
  have he : e.Injective := by
    rintro ⟨n, idx, b⟩ ⟨n', idx', b'⟩ h
    simp only [e, Prod.mk.injEq, Fin.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hb' : (b : ℕ) = b' := by omega
    have hx : is n / 4 * L + idx = is n' / 4 * L + idx' := by omega
    obtain ⟨hA, hI⟩ := div_mod_inj idx.2 idx'.2 hx
    have hn : is n = is n' := by rw [← Nat.div_add_mod (is n) 4, ← Nat.div_add_mod (is n') 4, hA, h1]
    rw [hi hn, Fin.ext hI, Fin.ext hb']
  let C : (Fin N × Fin L × Fin 16 → Fin 256) ≃ (Fin N → Fin L → Fin 16 → Fin 256) :=
    (Equiv.curry _ _ _).trans (Equiv.arrowCongr (Equiv.refl _) (Equiv.curry _ _ _))
  let R : (Fin 4 → Stream) → Fin N → Fin L → Fin 16 → Fin 256 := C ∘ fun s x => s (e x).1 (e x).2
  have hR : (unif (Fin 4 → Stream)).map R = unif (Fin N → Fin L → Fin 16 → Fin 256) := by
    rw [← PMF.map_comp, marginal2 e he, Circuit.Base.uniform_map_equiv]
  have key : (fun (s : Fin 4 → Stream) (n : Fin N) => drawGa (nth s) d (is n)) =
      (fun b n => wsum ws (nth fun idx => gaussOf (b n idx))) ∘ R := by
    funext s n
    show wsum ws (fun idx => gaussAt (nth s (is n % 4)) (is n / 4 * L + idx)) = wsum ws (nth fun idx => gaussOf (R s n idx))
    refine wsum_congr ws fun idx hidx => ?_
    have hk : is n / 4 * L + idx < 2 ^ 21 := by have := hb n; nlinarith
    rw [gaussAt_eq _ _ hk]
    rw [nth_of_lt _ hidx, nth_of_lt s (Nat.mod_lt (is n) (show 0 < 4 by norm_num))]
    rfl
  rw [key, ← PMF.map_comp, hR, vec_law (fun B : Fin L → Fin 16 → Fin 256 => wsum ws (nth fun idx => gaussOf (B idx)))]
  exact congrArg (fun P => each N fun _ => P) (block_law ws)
theorem weights_length (a b : ℕ) : (weights a b).length ≤ a + 1 := by
  unfold weights; split_ifs <;> simp

theorem wide_law : WideLaw := by
  unfold WideLaw
  have e : wideOf = (fun v k => ((nth v k : ℤ) : Twin)) ∘ fun (s : Fin 4 → Stream) (n : Fin 1301) => drawGa (nth s) (13, 0) n := by
    funext s k
    simp only [Function.comp_apply, wideOf]
    by_cases hk : k < 1301
    · rw [if_pos hk, nth_of_lt _ hk]
    · rw [if_neg hk]
      unfold nth; rw [dif_neg hk]; simp
  rw [e, ← PMF.map_comp, ga_vec (13, 0) Fin.val Fin.val_injective fun n =>
    (Nat.mul_le_mul (show (n : ℕ) / 4 + 1 ≤ 326 by have := n.2; omega) (weights_length 13 0)).trans (by norm_num)]

theorem pbind {α β : Type} (r : PMF α) (f : α → PMF β) : (r >>= f) = r.bind f := rfl
theorem ppure {α : Type} (a : α) : (pure a : PMF α) = PMF.pure a := rfl

theorem drawGa_congr {s s' : ℕ → Stream} (d : ℕ × ℕ) (i : ℕ) (h : s (i % 4) = s' (i % 4)) : drawGa s d i = drawGa s' d i := by
  unfold drawGa; rw [h]

theorem dither_law : DitherLaw := fun r hr => by
  let E : (Fin 8 → Stream) ≃ (Fin 4 → Stream) × (Fin 4 → Stream) :=
    (Equiv.arrowCongr (finSumFinEquiv (m := 4) (n := 4)).symm (Equiv.refl Stream)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have e : (fun s : Fin 8 → Stream => ditherOf r (nth s)) =
      (fun x : (Fin 4 → Stream) × (Fin 4 → Stream) =>
        ((fun i : Fin (5 * 256) => drawGa (nth x.1) r.d1 i, fun i : Fin (6 * 256) => drawGa (nth x.2) r.d2 i) : Pair)) ∘ E := by
    funext s
    simp only [Function.comp_apply, ditherOf]
    refine Prod.ext (funext fun i => drawGa_congr _ _ ?_) (funext fun i => drawGa_congr _ _ ?_)
    · have h4 := Nat.mod_lt (i : ℕ) (show 0 < 4 by norm_num)
      rw [nth_of_lt _ h4, nth_of_lt _ (by omega : (i : ℕ) % 4 < 8)]
      rfl
    · have h4 := Nat.mod_lt (i : ℕ) (show 0 < 4 by norm_num)
      rw [nth_of_lt _ h4]
      show nth s (4 + (i : ℕ) % 4) = _
      rw [nth_of_lt _ (by omega : 4 + (i : ℕ) % 4 < 8)]
      rfl
  rw [e, ← PMF.map_comp, Circuit.Base.uniform_map_equiv, ← PMF.bind_pure_comp, Circuit.Base.uniform_bind_prod]
  have v1 := ga_vec r.d1 (N := 5 * 256) Fin.val Fin.val_injective fun n => by
    exact (Nat.mul_le_mul (show (n : ℕ) / 4 + 1 ≤ 384 by have := n.2; omega) (weights_length _ _)).trans (by omega)
  have v2 := ga_vec r.d2 (N := 6 * 256) Fin.val Fin.val_injective fun n => by
    exact (Nat.mul_le_mul (show (n : ℕ) / 4 + 1 ≤ 384 by have := n.2; omega) (weights_length _ _)).trans (by omega)
  unfold dither
  rw [← v1, ← v2]
  simp only [pbind, ppure, PMF.bind_map, Function.comp]
  rfl
end MoulinMajority.Byte
