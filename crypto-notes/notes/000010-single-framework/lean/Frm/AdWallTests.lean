import Frm.AdWallAllInst
import Frm.AdWallMain
import Frm.AdEngInst
import Frm.LssPoints
namespace Frm.Ad.Eng.All
open Skel Skel.Dist Classical Lean.Grind
open Frm.Ad.Mut (told SgT)
variable {K Pt L X O Y : Type} [Field K] [Mod K X] [Mod K O] {pt : Pt → K} {g f m : Nat} {φ : X → O} {W : List Pt}

/-- One corruption in each run: g + 1 blocks. -/
theorem blocks_one (hW : W.Nodup ∧ g + f + 1 ≤ W.length) (h1 : 1 ≤ f) :
    Blocks g f W ((W.take (g + 1)).map ([·])) ∧ ((W.take (g + 1)).map ([·])).length = g + 1 := by
  have e : ∀ u : List Pt, (u.map ([·])).flatten = u := fun u => by induction u <;> simp_all
  have n : (W.take (g + 1)).length = g + 1 := by rw [List.length_take]; omega
  refine ⟨⟨hW, by rw [e]; exact List.take_subset _ _, by rw [e]; exact hW.1.sublist (List.take_sublist _ _), by rw [e, n]; omega,
    fun J hJ => ?_⟩, by rw [List.length_map, n]⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hJ; exact h1
/-- **The obstacle for simulators that deceive one test for each block.** The layer on an ordinary dealer passes each test with probability 1,
and a simulator that passes each test up to δ gives a preimage. -/
theorem wall_tests (hp : Points pt) (hf : f ≤ g) (hm : 0 < m) (hφ : Lin K [0] fun v => φ (v 0)) {xs : List X} (hn : xs.Nodup)
    (hx : ∀ x, x ∈ xs) {μ : Dist X} (mμ : μ.mass = 1) (l : L) {Js : List (List Pt)} (h : Blocks g f W Js) (ψ : X → Y) :
    let r : Req Pt L X O := ⟨l, W, [0], fun v => φ (v 0)⟩
    let a := fun i => Arith.lag pt Js.flatten i 0
    (∀ J ∈ Js, (∃ i ∈ W, i ∉ J) ∧ ∀ i ∈ W, i ∉ J → ((test r Js a Y φ i J).out
      (plain (sch X O pt g f m) (linBox K g f m) (uniform xs pt g m) (told Pt ψ μ) fun x _ => x).sys).E ind = 1) ∧
    ∀ (σ : SgT Pt L X O Y) (δ : Rat),
      (∀ J ∈ Js, ∃ i, 1 - δ ≤ ((test r Js a Y φ i J).out (σ.on (boxA (·.length ≤ f) (linBox K g f m) (told Pt ψ μ))).sys).E ind) →
      1 - Js.length * δ ≤ μ.E fun x => (inverter σ r Js a (ψ x) (φ x)).E fun s => ind (decide (φ s = φ x)) := by
  intro r a
  have s := shamir_setup hp hm hφ l h
  exact ⟨fun J hJ => ⟨h.out hJ, fun i hi ni => plain_passes (sch_ok hp hf) (uniform_fairLe hf hn hx)
    (uniform_mass (List.ne_nil_of_mem (hx 0)) g) mμ s hJ hi ni⟩, fun σ δ k => of_passes σ hφ s k⟩
/-- Three parties, one corruption, a key with the public image x P and a nonce with none, both uniform on u: the simulator that solves
by choice has error 0, and the algorithm built from it finds the nonce. -/
def NonceMet (K : Type) [Field K] [Mod K O] (pt : Fin 3 → K) (u : List K) (P : O) : Prop :=
  let src := told (Fin 3) (fun z : K × K => z.1 ⋆ P) ((unif u).bind fun k => (unif u).map (·, k))
  let σ : SgT (Fin 3) Unit (K × K) O O := sim (sch _ O pt 1 1 1) (byChoice (0, 0)) (uniform (Arith.pairs u u) pt 1 1) Unit O
  Comp.Realizes 0 (plain (sch _ O pt 1 1 1) (linBox K 1 1 1) (uniform (Arith.pairs u u) pt 1 1) src fun x _ => x) σ
    (boxA (·.length ≤ 1) (linBox K 1 1 1) src) ∧
  1 ≤ (unif u).E fun k => ((unif u).bind fun x => logOf σ pt 1 () [0, 1, 2] Prod.snd P (x ⋆ P) (k ⋆ P)).E fun s => ind (decide (s = k))
theorem nonceMet {pt : Fin 3 → K} (hp : Points pt) {u : List K} (un : u.Nodup) (um : ∀ x, x ∈ u) {P : O} (hP : P ≠ 0) :
    NonceMet K pt u P := by
  have hn := Arith.nodup_pairs un un
  have hx : ∀ x : K × K, x ∈ Arith.pairs u u := fun x => Arith.mem_pairs.2 ⟨um _, um _⟩
  have mu := mass_unif (List.ne_nil_of_mem (um 0))
  have k := wall_met (L := Unit) (O := O) (m := 1) (μ := (unif u).bind fun k => (unif u).map (·, k)) hp (Nat.le_refl 1) hn hx
    (fun z : K × K => z.1 ⋆ P) (0, 0)
  have := nonce_wall (W := [0, 1, 2]) hp (Nat.le_refl 1) hP () ⟨by decide, by decide⟩ hn hx mu mu (· ⋆ P) _ k
  exact ⟨k, by rwa [Rat.mul_zero, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero] at this⟩
/-- **The premises on a nonce hold together**, over the field with seven elements. -/
theorem nonce_met {O : Type} [Mod (Arith.Zp 7) O] {P : O} (hP : P ≠ 0) :
    NonceMet (Arith.Zp 7) (fun i => Fin.ofNat 7 (i + 1)) (List.finRange 7) P :=
  nonceMet points_seven.2.1 (List.nodup_finRange 7) List.mem_finRange hP

end Frm.Ad.Eng.All
