import Rep3.Circuit.PresignValue
import Rep3.Circuit.ScheduleDefs
/-! The inputs and coins of presigning, and the products in `K` outside the constraints. -/
namespace Faest.Rep3.Presign
open Presigner
variable {C : Ctx} {V W : Type} [Space V] [Space W] {R R' : Quads State} {σ σ' : State}

abbrev Is (R : Quads State) (σ : State) (x : Sec V) (v : V) : Prop := Aff R x ∧ x σ = v

instance : Space (Secrets C) where
  Bal a b c d := Bal a.commitment b.commitment c.commitment d.commitment ∧ Bal a.u b.u c.u d.u ∧ Bal a.V b.V c.V d.V ∧
    Bal a.ubar b.ubar c.ubar d.ubar ∧ Bal a.vbar b.vbar c.vbar d.vbar ∧ Bal a.z b.z c.z d.z ∧ Bal a.nodes b.nodes c.nodes d.nodes
  same a d := by cases a; cases d; simp only [Space.same, Secrets.mk.injEq]

section
variable {S : Sec (Secrets C)} (h : Aff R S)
include h
theorem aff_commitment : Aff R fun s => (S s).commitment := ⟨fun q => (h.bal q).1⟩
theorem aff_nodes : Aff R fun s => (S s).nodes := ⟨fun q => (h.bal q).2.2.2.2.2.2⟩
theorem aff_ubar : Aff R fun s => (S s).ubar := ⟨fun q => (h.bal q).2.2.2.1⟩
theorem aff_vbar : Aff R fun s => (S s).vbar := ⟨fun q => (h.bal q).2.2.2.2.1⟩
theorem aff_hashes (ch) : Aff R fun s => (S s).voleHashes ch :=
  (Linear.bitsK (Linear.voleHash (x := fun s => (S s).u) ⟨fun q => (h.bal q).2.1⟩ (aff_ubar h) ch).toList).append
    (Linear.bitsK (Linear.voleHash (x := fun s => (S s).V) ⟨fun q => (h.bal q).2.2.1⟩ (aff_vbar h) ch).toList)
theorem aff_a (ch) : Aff R fun s => (S s).a ch := by
  have := aff_ubar h; have := aff_vbar h
  exact .ofFn fun j => Linear.zkHash (l := fun s => (S s).z j) ⟨fun q => (h.bal q).2.2.2.2.2.1 j⟩ (by aff) ch
end

variable (P : Presigner C) (inp : Party → Nat → C.K) (cn : Nat → C.K)

abbrev truth : Presigning C := ⟨P.H, P.pk, P.batch, inp, cn⟩

structure Wired (R : Quads State) (σ : State) : Prop where
  input : ∀ i ∈ P.batch.signers, ∀ n, n < P.batch.inputAt C i P.batch.size → Is R σ (fun s => (P.wires s).input i n) (inp i n)
  coin : ∀ n ∈ P.otherCoins, Is R σ (fun s => (P.wires s).coin n) (cn n)

theorem slot_lt {w j n c : Nat} (hj : j < n) (hc : c < w) : w * j + c < w * n :=
  Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; omega) (Nat.mul_le_mul_left w (Nat.succ_le_of_lt hj))

theorem slot_mod (b : Batch) {j c} (hc : c < 9 + b.width C) : (b.coinAt C j + c - 1) % (9 + b.width C) = c := by
  rw [show b.coinAt C j + c - 1 = (9 + b.width C) * j + c by unfold Batch.coinAt; omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

theorem first_mem (b : Batch) (p : Fin 2) : b.first[p] ∈ b.signers := by
  let B (a) : Batch := ⟨a, 0, true, true, true⟩
  show (B b.absent).first[p] ∈ (B b.absent).signers
  generalize b.absent = a
  simp only [B]; clear B b
  cases a <;> decide +revert

variable {P inp cn} {j : Nat}

namespace Wired
variable (w : Wired P inp cn R σ)
include w

theorem keep (e : Extends R σ R' σ') : Wired P inp cn R' σ' := ⟨fun i h n k => e.keep (w.input i h n k), fun n h => e.keep (w.coin n h)⟩

theorem slot (hj : j < P.batch.size) {i} (hi : i ∈ P.batch.signers) (c) (hc : c < 10 + P.batch.width C) :
    Is R σ (fun s => (P.wires s).δ j i c) ((truth P inp cn).δ j i c) :=
  w.input i hi (P.batch.inputAt C i j + c) (by have := slot_lt hj hc; unfold Batch.inputAt; omega)

theorem coinAt (hj : j < P.batch.size) (c) (hc : c < 9 + P.batch.width C)
    (used : c = 0 ∨ (2 ≤ c ∧ c < 9 ∧ P.batch.early) ∨ (9 ≤ c ∧ !P.batch.normal)) :
    Is R σ (fun s => (P.wires s).coin (P.batch.coinAt C j + c)) (cn (P.batch.coinAt C j + c)) :=
  w.coin _ (List.mem_filter.2 ⟨List.mem_range.2 (by have := slot_lt hj hc; unfold Batch.coinAt; omega), by
    simp only [slot_mod _ hc]; exact decide_eq_true used⟩)

theorem omega : Is R σ (fun s => (P.wires s).coin 0) (cn 0) := w.coin 0 (by simp [otherCoins, Batch.coinAt]; omega)

theorem root (hj : j < P.batch.size) : Is R σ (fun s => (P.wires s).root j) ((truth P inp cn).root j) :=
  have h := w.coinAt hj 0 (by omega) (.inl rfl); ⟨h.1.val, congrArg GF.val h.2⟩

theorem p (hj : j < P.batch.size) (e : P.batch.early) : Is R σ (fun s => (P.wires s).p j) ((truth P inp cn).p j) :=
  have h (c : Fin 7) := w.coinAt hj (2 + c) (by omega) (.inr (.inl ⟨by omega, by omega, e⟩))
  ⟨.ofFn fun c => (h c).1, congrArg Vector.ofFn (funext fun c => (h c).2)⟩

theorem triple : Is R σ (fun s => (P.wires s).triple) (truth P inp cn).triple := by
  have h (p : Fin 2) (c : Fin 3) := w.input _ (first_mem P.batch p) c (by
    have : P.batch.first[p] ∈ P.batch.first.toList := by simp
    rw [Batch.inputAt, ite_eq_left this]; omega)
  exact ⟨.ofFn fun c => Linear.sumOver fun p => ((Aff.ofFn fun c => (h p c).1).vget c c.2).smul ((trio C).weight P.batch.first.toList P.batch.first[p]),
    congrArg ((trio C).interpolate P.batch.first) (funext fun p => congrArg Vector.ofFn (funext fun c => (h p c).2))⟩

theorem maskedShares (hj : j < P.batch.size) {a : Sec (Vector C.K 7)} {δa : Party → Sec C.K} {nodes : Sec (trio C).Nodes}
    (ha : Aff R a) (hδ : ∀ i ∈ P.batch.signers, Aff R (δa i)) (hn : Aff R nodes) :
    (Aff R fun s => P.maskedShares (P.wires s) j (a s) (δa · s) (nodes s)) ∧
    (a σ = ((truth P inp cn).presig j).a → nodes σ = (trio C).nodesOf ((truth P inp cn).presig j) →
      (∀ i ∈ P.batch.signers, δa i σ = GF.sumOver fun c : Fin 7 => (truth P inp cn).δ j i c * ((truth P inp cn).presig j).a[c]) →
      P.maskedShares (P.wires σ) j (a σ) (δa · σ) (nodes σ) = (truth P inp cn).maskedShares j) := by
  have sub {i} (h : i ∈ P.receivers) : i ∈ P.batch.signers := by
    unfold receivers at h; split at h; exact List.mem_of_mem_tail h; exact h
  have pad {i} (hi : i ∈ P.batch.signers) {c} (hc : c < P.batch.width C) :
    Is R σ (fun s => (P.wires s).pad j i c) ((truth P inp cn).pad j i c) := w.slot hj hi (10 + c) (by omega)
  have β {i} (hi : i ∈ P.batch.signers) : Is R σ (fun s => (P.wires s).β j i) ((truth P inp cn).β j i) := w.slot hj hi 9 (by omega)
  have slope {c} (hc : c < P.batch.width C) (n : ¬ P.batch.normal) := w.coinAt hj (9 + c) (by omega) (.inr (.inr ⟨by omega, by simpa using n⟩))
  have f : P.batch.first[0] ∈ P.batch.signers := first_mem _ 0
  have congr {ι α : Type} {l : List ι} {f g : ι → List α} (h : ∀ i ∈ l, f i = g i) : l.flatMap f = l.flatMap g :=
    congrArg List.flatten (List.map_congr_left h)
  constructor
  · have sec := ((ha.toList.append (.flatMapOver fun i hi => ((β hi).1.add (hδ i hi)).cons ((w.slot hj hi 7 (by omega)).1.cons
      ((w.slot hj hi 8 (by omega)).1.cons (.const []))))).append (Linear.take (Linear.encode hn P.batch).toList (P.batch.treeWidth C))).getD
    exact .flatMapOver fun i hi => .tab fun c hc =>
      ((sec c 0).add (.muls _ (.ite (fun _ => ((sec c 0).add (pad f hc).1).muls _) fun n => (slope hc n).1))).add (pad (sub hi) hc).1
  · intro ea en eδ
    have tk : (a σ).toList ++ (P.batch.signers.flatMap fun i => [(P.wires σ).β j i + δa i σ, (P.wires σ).δ j i 7, (P.wires σ).δ j i 8]) =
        (truth P inp cn).ticket j := by
      rw [ea]; refine congrArg (_ ++ ·) (congr fun i hi => ?_)
      simp only [(β hi).2, eδ i hi, (w.slot hj hi 7 (by omega)).2, (w.slot hj hi 8 (by omega)).2]
    simp only [Presigner.maskedShares, tk, en]
    refine congr fun i hi => List.map_congr_left fun c hc => ?_
    have hc := List.mem_range.1 hc
    simp only [(pad (sub hi) hc).2, (pad f hc).2, Presigning.slope, Presigning.secret, Presigning.tree]
    split
    · rfl
    · next n => simp only [(slope hc n).2]

end Wired

variable {Γ : Frame} {t : Nat} (hl : C.P.lam = 128)
include hl

theorem timesKeys (w : Wired P inp cn (Γ.At 0) Γ.s) (ht : 0 < Γ.last) {v : Nat → Sec (Vector C.K 7)}
    (hv : ∀ j, j < P.batch.size → Aff (Γ.At 0) (v j)) : Holds Γ (P.timesKeys v) fun z => ∀ j, j < P.batch.size → ∀ i ∈ P.batch.signers,
      Is (Γ.At 1) Γ.s (z j i) (GF.sumOver fun c : Fin 7 => (truth P inp cn).δ j i c * (v j Γ.s)[c]) := by
  refine (Holds.each (Q := fun j (z : Party → Sec C.K) => ∀ i ∈ P.batch.signers,
    Is (Γ.At 1) Γ.s (z i) (GF.sumOver fun c : Fin 7 => (truth P inp cn).δ j i c * (v j Γ.s)[c])) fun j hj => ?_).imp
    fun z h j hj => h.1 j (List.mem_range.2 hj)
  have hj := List.mem_range.1 hj
  refine (Holds.each (Q := fun i (z : Sec C.K) =>
    Is (Γ.At 1) Γ.s z (GF.sumOver fun c : Fin 7 => (truth P inp cn).δ j i c * (v j Γ.s)[c])) fun i hi => ?_).imp fun z h => h.1
  have δ (c : Fin 7) := w.slot hj hi c (by omega)
  refine (Holds.each fun c _ => Holds.mulField hl ht (δ c).1 ((hv j hj).vget c c.2)).bind fun z h => .pure ?_
  have h (c) := h.1 c (List.mem_finRange c)
  exact ⟨Linear.sumOver fun c => (h c).1.mono, congrArg GF.sumOver (funext fun c => (h c).2.trans (congrArg (· * _) (δ c).2))⟩

theorem keyCheck (w : Wired P inp cn (Γ.At t) Γ.s) (ht : t + 2 ≤ Γ.last) :
    Holds Γ (P.keyCheck t) fun z => Is (Γ.At (t + 2)) Γ.s z (truth P inp cn).keyCheck := by
  have : GF.IsField C.P.lam := hl ▸ inferInstance
  have x := w.triple.1.vget
  refine (Holds.mulField hl (by omega) (x 1 (by omega)) (((x 1 (by omega)).additive (fun v => v * v) (by clear x; grind)).add
    (x 0 (by omega)))).bind fun tag h => ?_
  refine (Holds.mulField (t := t + 1) (ρ := 16 * t) hl (by omega) w.omega.1.mono (.add (x 2 (by omega)).mono h.1)).imp fun z k => ⟨k.1.mono, ?_⟩
  simp only [k.2, h.2, w.triple.2, w.omega.2, Presigning.keyCheck]
  exact congrArg _ ((by clear x h k; grind : ∀ a b c : C.K, c + b * (b * b + a) = c + b ^ 3 + b * a) _ _ _)

end Faest.Rep3.Presign
