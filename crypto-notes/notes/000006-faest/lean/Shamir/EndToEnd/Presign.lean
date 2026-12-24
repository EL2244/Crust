import Shamir.Spec.PresignListing
import Shamir.EndToEnd.Normal
import Rep3.Circuit.Presign
/-! The listing of Spec/PresignListing.lean is valid. -/
namespace Faest.Shamir
namespace Presign
open Rep3 hiding Batch Presigning Presigner presignProgram
open Rep3.Presign (Is Opens Matches revealEach slot_lt aff_commitment aff_nodes aff_hashes aff_a secrets secrets_match true_mem)
open Presigner
open List (range)
variable {G : Group} {R R' : Quads State} {σ σ' : State}

theorem encode {X : Type} {R : Quads X} {v : X → G.Nodes} (h : Aff R v) (b : Batch G) : Aff R fun s => b.code.encode (v s) := by
  unfold Batch.code; split
  · have sy (k e j) : Aff R fun s => Static.Sketch.syndrome G (v s) k e j := by
      unfold Static.Sketch.syndrome
      induction Static.Sketch.layer G.C.P k with
      | nil => exact .const _
      | cons a _ ih => exact (h.vgetD _ _).add (ih.muls _)
    simp only [Static.Code.sketch, Static.Sketch.layout]
    aff <;> apply sy
  · exact h

section
variable (P : Presigner G) (inp : G.Party → Nat → G.K) (cn : Nat → G.K)

abbrev truth : Presigning G := ⟨P.H, P.pk, P.batch, inp, cn⟩

structure Wired (R : Quads State) (σ : State) : Prop where
  first : ∀ p : Fin G.t, P.batch.first[p] ∈ P.batch.signers
  enough : G.t ≤ P.batch.signers.length
  input : ∀ i ∈ P.batch.signers, ∀ n, n < P.batch.inputAt P.batch.size → Is R σ (fun s => (P.wires s).input i n) (inp i n)
  coin : ∀ n ∈ P.otherCoins, Is R σ (fun s => (P.wires s).coin n) (cn n)
end

theorem slot_mod (b : Batch G) {j c} (hc : c < 9 + (G.t - 1) * b.width) : (b.coinAt j + c - 1) % (9 + (G.t - 1) * b.width) = c := by
  rw [show b.coinAt j + c - 1 = (9 + (G.t - 1) * b.width) * j + c by unfold Batch.coinAt; omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

variable {P : Presigner G} {inp : G.Party → Nat → G.K} {cn : Nat → G.K} {j : Nat}

namespace Wired
variable (w : Wired P inp cn R σ)
include w

theorem keep (e : Extends R σ R' σ') : Wired P inp cn R' σ' :=
  ⟨w.first, w.enough, fun i h n k => e.keep (w.input i h n k), fun n h => e.keep (w.coin n h)⟩

theorem slot (hj : j < P.batch.size) {i} (hi : i ∈ P.batch.signers) (c) (hc : c < 10 + P.batch.width) :
    Is R σ (fun s => (P.wires s).δ j i c) ((truth P inp cn).δ j i c) :=
  w.input i hi (P.batch.inputAt j + c) (by have := slot_lt hj hc; unfold Batch.inputAt; omega)

theorem coinAt (hj : j < P.batch.size) (c) (hc : c < 9 + (G.t - 1) * P.batch.width)
    (used : c = 0 ∨ (2 ≤ c ∧ c < 9 ∧ P.batch.early) ∨ (9 ≤ c ∧ !P.batch.normal)) :
    Is R σ (fun s => (P.wires s).coin (P.batch.coinAt j + c)) (cn (P.batch.coinAt j + c)) :=
  w.coin _ (List.mem_filter.2 ⟨List.mem_range.2 (by have := slot_lt hj hc; unfold Batch.coinAt; omega), by
    simp only [slot_mod _ hc]; exact decide_eq_true used⟩)

theorem omega : Is R σ (fun s => (P.wires s).coin 0) (cn 0) := w.coin 0 (by simp [otherCoins, Batch.coinAt]; omega)

theorem root (hj : j < P.batch.size) : Is R σ (fun s => (P.wires s).root j) ((truth P inp cn).root j) :=
  have h := w.coinAt hj 0 (by omega) (.inl rfl); ⟨h.1.val, congrArg GF.val h.2⟩

theorem p (hj : j < P.batch.size) (e : P.batch.early) : Is R σ (fun s => (P.wires s).p j) ((truth P inp cn).p j) :=
  have h (c : Fin 7) := w.coinAt hj (2 + c) (by omega) (.inr (.inl ⟨by omega, by omega, e⟩))
  ⟨.ofFn fun c => (h c).1, congrArg Vector.ofFn (funext fun c => (h c).2)⟩

theorem triple : Is R σ (fun s => (P.wires s).triple) (truth P inp cn).triple := by
  have h (p : Fin G.t) (c : Fin 3) := w.input _ (w.first p) c (by rw [Batch.inputAt]; omega)
  exact ⟨.ofFn fun c => Linear.sumOver fun p => ((Aff.ofFn fun c => (h p c).1).vget c c.2).smul (G.weight P.batch.first.toList P.batch.first[p]),
    congrArg (G.interpolate P.batch.first) (funext fun p => congrArg Vector.ofFn (funext fun c => (h p c).2))⟩

theorem maskedShares (hj : j < P.batch.size) {a : Sec (Vector G.K 7)} {δa : G.Party → Sec G.K} {nodes : Sec G.Nodes}
    (ha : Aff R a) (hδ : ∀ i ∈ P.batch.signers, Aff R (δa i)) (hn : Aff R nodes) :
    (Aff R fun s => P.maskedShares (P.wires s) j (a s) (δa · s) (nodes s)) ∧
    (a σ = ((truth P inp cn).presig j).a → nodes σ = G.nodesOf ((truth P inp cn).presig j) →
      (∀ i ∈ P.batch.signers, δa i σ = GF.sumOver fun c : Fin 7 => (truth P inp cn).δ j i c * ((truth P inp cn).presig j).a[c]) →
      P.maskedShares (P.wires σ) j (a σ) (δa · σ) (nodes σ) = (truth P inp cn).maskedShares j) := by
  have pad {i} (hi : i ∈ P.batch.signers) {c} (hc : c < P.batch.width) :
    Is R σ (fun s => (P.wires s).pad j i c) ((truth P inp cn).pad j i c) := w.slot hj hi (10 + c) (by omega)
  have β {i} (hi : i ∈ P.batch.signers) : Is R σ (fun s => (P.wires s).β j i) ((truth P inp cn).β j i) := w.slot hj hi 9 (by omega)
  have slope (e : ¬ P.batch.normal = true) (d : Fin (G.t - 1)) {c} (hc : c < P.batch.width) :
      Is R σ (fun s => (P.wires s).slope j d c) ((truth P inp cn).slope j d c) :=
    w.coinAt hj (9 + (P.batch.width * d + c)) (by have := slot_lt d.2 hc; rw [Nat.mul_comm (G.t - 1)]; omega) (.inr (.inr ⟨by omega, by simpa using e⟩))
  have congr {ι α : Type} {l : List ι} {f g : ι → List α} (h : ∀ i ∈ l, f i = g i) : l.flatMap f = l.flatMap g :=
    congrArg List.flatten (List.map_congr_left h)
  constructor
  · have sec := ((ha.toList.append (.flatMapOver fun i hi => ((β hi).1.add (hδ i hi)).cons ((w.slot hj hi 7 (by omega)).1.cons
      ((w.slot hj hi 8 (by omega)).1.cons (.const []))))).append (Linear.take (encode hn P.batch).toList P.batch.treeWidth)).getD
    refine .flatMapOver fun i hi => .tab fun c hc => Aff.add (Aff.add (sec c 0) ?_) (pad (Batch.receivers_sub hi) hc).1
    by_cases e : P.batch.normal = true
    · simp only [ite_eq_left e]
      exact Linear.sumOver fun p => ((sec c 0).add (pad (Batch.head_mem w.enough p) hc).1).muls _
    · simp only [ite_eq_right e]
      exact Linear.sumOver fun d => (slope e d hc).1.muls _
  · intro ea en eδ
    have tk : (a σ).toList ++ (P.batch.signers.flatMap fun i => [(P.wires σ).β j i + δa i σ, (P.wires σ).δ j i 7, (P.wires σ).δ j i 8]) =
        (truth P inp cn).ticket j := by
      rw [ea]; refine congrArg (_ ++ ·) (congr fun i hi => ?_)
      simp only [(β hi).2, eδ i hi, (w.slot hj hi 7 (by omega)).2, (w.slot hj hi 8 (by omega)).2]
    simp only [Presigner.maskedShares, tk, en]
    refine congr fun i hi => List.map_congr_left fun c hc => ?_
    have hc := List.mem_range.1 hc
    simp only [(pad (Batch.receivers_sub hi) hc).2, Presigning.secret, Presigning.tree, Presigning.offset]
    by_cases e : P.batch.normal = true
    · simp only [ite_eq_left e, Batch.spread, fun p => (pad (Batch.head_mem w.enough p) hc).2]
    · simp only [ite_eq_right e, fun d => (slope e d hc).2]

end Wired

section
variable {Γ : Rep3.Frame} {t : Nat} (hl : G.C.P.lam = 128)
include hl

theorem timesKeys (w : Wired P inp cn (Γ.At 0) Γ.s) (ht : 0 < Γ.last) {v : Nat → Sec (Vector G.K 7)}
    (hv : ∀ j, j < P.batch.size → Aff (Γ.At 0) (v j)) : Holds Γ (P.timesKeys v) fun z => ∀ j, j < P.batch.size → ∀ i ∈ P.batch.signers,
      Is (Γ.At 1) Γ.s (z j i) (GF.sumOver fun c : Fin 7 => (truth P inp cn).δ j i c * (v j Γ.s)[c]) := by
  refine (Holds.each (Q := fun j (z : G.Party → Sec G.K) => ∀ i ∈ P.batch.signers,
    Is (Γ.At 1) Γ.s (z i) (GF.sumOver fun c : Fin 7 => (truth P inp cn).δ j i c * (v j Γ.s)[c])) fun j hj => ?_).imp
    fun z h j hj => h.1 j (List.mem_range.2 hj)
  have hj := List.mem_range.1 hj
  refine (Holds.each (Q := fun i (z : Sec G.K) =>
    Is (Γ.At 1) Γ.s z (GF.sumOver fun c : Fin 7 => (truth P inp cn).δ j i c * (v j Γ.s)[c])) fun i hi => ?_).imp fun z h => h.1
  have δ (c : Fin 7) := w.slot hj hi c (by omega)
  refine (Holds.each fun c _ => Holds.mulField hl ht (δ c).1 ((hv j hj).vget c c.2)).bind fun z h => .pure ?_
  have h (c) := h.1 c (List.mem_finRange c)
  exact ⟨Linear.sumOver fun c => (h c).1.mono, congrArg GF.sumOver (funext fun c => (h c).2.trans (congrArg (· * _) (δ c).2))⟩

theorem keyCheck (w : Wired P inp cn (Γ.At t) Γ.s) (ht : t + 2 ≤ Γ.last) :
    Holds Γ (P.keyCheck t) fun z => Is (Γ.At (t + 2)) Γ.s z (truth P inp cn).keyCheck := by
  have : GF.IsField G.C.P.lam := hl ▸ inferInstance
  have x := w.triple.1.vget
  refine (Holds.mulField hl (by omega) (x 1 (by omega)) (((x 1 (by omega)).additive (fun v => v * v) (by clear x; grind)).add
    (x 0 (by omega)))).bind fun tag h => ?_
  refine (Holds.mulField (t := t + 1) (ρ := 16 * t) hl (by omega) w.omega.1.mono (.add (x 2 (by omega)).mono h.1)).imp fun z k => ⟨k.1.mono, ?_⟩
  simp only [k.2, h.2, w.triple.2, w.omega.2, Presigning.keyCheck]
  exact congrArg _ ((by clear x h k; grind : ∀ a b c : G.C.K, c + b * (b * b + a) = c + b ^ 3 + b * a) _ _ _)
end

/-! ## The openings -/
section
variable {Q : Program} {n : Nat} {input : (i : Party) → BitVec (Q.inputs i)} {coins : BitVec Q.coins} {st : Nat} {drawn : List Nat}
  {ended : Bool} {E : Prop} {S : Nat → Sec (Secrets G.C)} {a : Nat → Sec (Vector G.K 7)} {δ : Nat → G.Party → Sec G.K}

theorem deal (p : Point Q n input coins st drawn ended) (e : Extends R σ p.R p.s) (w : Wired P inp cn R σ)
    (hS : ∀ j, j < P.batch.size → Aff R (S j) ∧ Aff R (a j) ∧
      (E → (S j σ).nodes = G.nodesOf ((truth P inp cn).presig j) ∧ a j σ = ((truth P inp cn).presig j).a))
    (hδ : ∀ j, j < P.batch.size → ∀ i ∈ P.batch.signers, Aff R (δ j i) ∧
      (E → δ j i σ = GF.sumOver fun c : Fin 7 => (truth P inp cn).δ j i c * ((truth P inp cn).presig j).a[c])) :
    p.Good (P.deal S a δ) (Opens E ((range P.batch.size).flatMap fun j => bitsK ((truth P inp cn).maskedShares j))) := by
  rw [← List.append_nil (List.flatMap ..)]
  refine revealEach p e (fun j hj => ?_) fun _ q _ => q.done fun _ => rfl
  have ⟨x, y, z⟩ := hS j hj
  have h := w.maskedShares hj y (fun i hi => (hδ j hj i hi).1) (aff_nodes x)
  refine ⟨Linear.bitsK h.1, fun hE => ⟨congrArg bitsK (h.2 (z hE).2 (z hE).1 fun i hi => (hδ j hj i hi).2 hE), ?_⟩⟩
  simp [bitsK_length, Presigning.maskedShares, List.map_const']

theorem tickets (hl : G.C.P.lam = 128) (hs : P.sched.Sound) (p : Point Q n input coins 1 drawn ended) (e : Extends R σ p.R p.s) (w : Wired P inp cn R σ)
    (hS : ∀ j, j < P.batch.size → Aff R (S j) ∧ Aff R (a j) ∧
      (E → (S j σ).nodes = G.nodesOf ((truth P inp cn).presig j) ∧ a j σ = ((truth P inp cn).presig j).a))
    (hδ : P.batch.early → ∀ j, j < P.batch.size → ∀ i ∈ P.batch.signers,
      Is R σ (δ j i) (GF.sumOver fun c : Fin 7 => (truth P inp cn).δ j i c * ((truth P inp cn).p j)[c])) :
    p.Good (P.tickets S a δ) (Opens E ((if P.batch.early then (range P.batch.size).flatMap fun j =>
      bitsK (G.plus ((truth P inp cn).presig j).a ((truth P inp cn).p j)).toList else []) ++
      (range P.batch.size).flatMap fun j => bitsK ((truth P inp cn).maskedShares j))) := by
  unfold Presigner.tickets
  by_cases early : P.batch.early
  · rw [ite_eq_left early, ite_eq_left early]
    refine revealEach p e (fun j hj => ⟨Linear.bitsK (Linear.plus (G := G) (hS j hj).2.1 (w.p hj early).1).toList, fun hE =>
      ⟨by simp only [((hS j hj).2.2 hE).2, (w.p hj early).2], by simp [bitsK_length]⟩⟩) fun v q f => ?_
    refine deal q f w (fun j hj => ⟨(hS j hj).1, (hS j hj).2.1, fun hE => (hS j hj).2.2 hE.1⟩) fun j hj i hi => ?_
    have d (c : Fin 7) := w.slot hj hi c (by omega)
    refine ⟨(hδ early j hj i hi).1.add (Linear.sumOver fun c => (d c).1.muls _), fun hE => ?_⟩
    have read (x : Vector G.C.K 7) (c : Fin 7) : (⟨ofBits _ ((bitsK x.toList).drop (G.C.P.lam * c))⟩ : G.C.K) = x[c] := by
      have := ofBits_drop_bitsL (x.toList.map (·.val)) [] c (by simp)
      rw [List.append_nil, ← bitsK_eq_bitsL, Nat.mul_comm] at this
      simp [this]
    have sum (d a p : Fin 7 → G.C.K) : (GF.sumOver fun c => d c * p c) + (GF.sumOver fun c => d c * (a c + p c)) = GF.sumOver fun c => d c * a c := by
      have : GF.IsField G.C.P.lam := hl ▸ inferInstance
      clear read hE hS hδ
      unfold GF.sumOver
      induction List.finRange 7 with
      | nil => exact GF.add_eq_zero_iff.2 rfl
      | cons c l ih => simp only [List.foldr_cons, ← ih]; clear ih; grind only
    simp only [(hδ early j hj i hi).2, hE.2 j hj, read, fun c => (d c).2]
    simp only [Group.plus, Fin.getElem_fin, Vector.getElem_zipWith, sum]
  · rw [ite_eq_right early, ite_eq_right early, List.nil_append]
    refine p.compute 1 hs (Nat.le_refl _) fun Γ last f => ?_
    have f := e.trans f
    refine (timesKeys hl (w.keep f) (by omega) fun j hj => f.aff (hS j hj).2.1).imp fun z hz q g => ?_
    have f := f.trans (.later Γ (Nat.zero_le 1))
    refine deal q g (w.keep f) (fun j hj => ?_) fun j hj i hi => ⟨(hz j hj i hi).1, fun hE => ?_⟩
    · have ⟨x, y, z⟩ := hS j hj
      exact ⟨f.aff x, f.aff y, by rw [f.val x, f.val y]; exact z⟩
    · rw [(hz j hj i hi).2, f.val (hS j hj).2.1, ((hS j hj).2.2 hE).2]

theorem respond (hl : G.C.P.lam = 128) (hs : P.sched.Sound) (p : Point Q n input coins 1 drawn ended) (e : Extends R σ p.R p.s) (w : Wired P inp cn R σ)
    {ivpre : Nat → Bits} (hS : ∀ j, j < P.batch.size → Aff R (S j) ∧ (E → Matches P.common (ivpre j) (S j σ) ((truth P inp cn).presig j)))
    (hδ : P.batch.early → ∀ j, j < P.batch.size → ∀ i ∈ P.batch.signers,
      Is R σ (δ j i) (GF.sumOver fun c : Fin 7 => (truth P inp cn).δ j i c * ((truth P inp cn).p j)[c])) :
    p.Good (P.respond ivpre S δ) (Opens E (((range P.batch.size).flatMap fun j => commitmentBits ((truth P inp cn).presig j).pub) ++
      (((range P.batch.size).flatMap fun j => voleHashBits ((truth P inp cn).presig j).pub) ++
      ((if P.batch.early then (range P.batch.size).flatMap fun j =>
      bitsK (G.plus ((truth P inp cn).presig j).a ((truth P inp cn).p j)).toList else []) ++
      (range P.batch.size).flatMap fun j => bitsK ((truth P inp cn).maskedShares j))))) := by
  refine revealEach p e (fun j hj => ⟨aff_commitment (hS j hj).1, fun hE =>
    have m := (hS j hj).2 hE; ⟨m.commitment, m.commitment ▸ m.length⟩⟩) fun com q f => ?_
  refine revealEach q f (fun j hj => ⟨aff_hashes (hS j hj).1 _, fun hE => ⟨?_, by simp [voleHashBits, bitsK_length]; omega⟩⟩) fun hashes q f => ?_
  · have m := (hS j hj).2 hE.1
    rw [hE.2 j hj, ← m.commitment]; exact m.hashes
  refine tickets hl hs q f w (fun j hj => ⟨(hS j hj).1, aff_a (hS j hj).1 _, fun hE => ?_⟩) hδ
  have m := (hS j hj).2 hE.1.1
  rw [hE.2 j hj, hE.1.2 j hj, ← m.commitment, ← m.hashes]
  exact ⟨m.nodes, m.a⟩
end

/-! ## The products, and the whole listing -/

theorem wired (hb : P.batch.proper = true) {input coins st drawn ended}
    (p : Point (presignProgram P.H P.pk P.batch) G.C.P.lam input coins st drawn ended) (h : ∀ n ∈ P.otherCoins, n ∈ drawn) :
    Wired P (fun i c => element G.C (input 0) (P.batch.blockAt i + c)) (element G.C coins) p.R p.s := by
  refine ⟨fun q => ?_, ?_, fun i hi n hn => p.inputAt 0 _ ?_, fun n hn => p.coinAt n (h n hn)⟩
  · simp only [Batch.proper, decide_eq_true_eq, List.all_eq_true] at hb
    simpa using hb.2.2.2.2 P.batch.first[q] (by simp)
  · simp only [Batch.proper, decide_eq_true_eq] at hb
    exact hb.2.2.2.1
  · simp only [presignProgram, ite_true]
    have := slot_lt (List.idxOf_lt_length_iff.2 hi) hn
    refine Nat.mul_le_mul_left _ ?_
    rw [Batch.blockAt, Nat.mul_comm, Nat.mul_comm P.batch.signers.length]; omega

theorem iv_nodup : P.ivCoins.Nodup := List.pairwise_map.2 <| List.pairwise_lt_range.imp fun {a b} h => by
  have := slot_lt (w := 9 + (G.t - 1) * P.batch.width) (c := 0) h (by omega); unfold Batch.coinAt; omega

theorem iv_lt {n} (h : n ∈ P.ivCoins) : G.C.P.lam * (n + 1) ≤ (presignProgram P.H P.pk P.batch).coins := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
  have := slot_lt (w := 9 + (G.t - 1) * P.batch.width) (c := 1) (List.mem_range.1 hj) (by omega)
  exact Nat.mul_le_mul_left _ (by unfold Batch.coinAt; omega)

theorem other_nodup : P.otherCoins.Nodup := List.nodup_range.filter _

theorem other_new {n} (h : n ∈ P.otherCoins) : n ∉ P.ivCoins ++ [] ∧ G.C.P.lam * (n + 1) ≤ (presignProgram P.H P.pk P.batch).coins := by
  have ⟨a, b⟩ := List.mem_filter.1 h
  refine ⟨fun k => ?_, Nat.mul_le_mul_left _ (List.mem_range.1 a)⟩
  rw [List.append_nil] at k
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 k
  simp only [slot_mod P.batch (j := j) (c := 1) (by omega)] at b
  simp at b

theorem circuit {set : ParamSet} {T : Tables set.params} {sk : Bool} {n t f : Nat} {records : Bool}
    {P : Presigner ⟨faest set T sk, n, t, f, records⟩} (hl : set.params.lam = 128) (hH : IsShake P.H) {Γ : Rep3.Frame}
    (ivpre) (hd : ((P.plan ivpre).map Stretch.depth).sum = forestDepth set) (last : Γ.last = (P.common.rounds ivpre)) {inp cn}
    (w : Wired P inp cn (Γ.At 0) Γ.s) : Holds Γ (P.circuit ivpre) fun x =>
      Is (Γ.At (P.common.rounds ivpre)) Γ.s x.1 (truth P inp cn).keyCheck ∧
      (∀ j, j < P.batch.size → Is (Γ.At (P.common.rounds ivpre)) Γ.s (x.2.1 j)
        (secrets P.common (truth P inp cn).triple[0].val ((truth P inp cn).root j) (P.common.iv (ivpre j)))) ∧
      (P.batch.early → ∀ j, j < P.batch.size → ∀ i ∈ P.batch.signers,
        Is (Γ.At (P.common.rounds ivpre)) Γ.s (x.2.2 j i) (GF.sumOver fun c : Fin 7 => (truth P inp cn).δ j i c * ((truth P inp cn).p j)[c])) := by
  have rounds : (P.common.rounds ivpre) = 1 + ((P.plan ivpre).map Stretch.rounds).sum + h5Rounds P.maskedH5 + 3 + 2 := rfl
  have masked : P.common.maskedH5 = P.maskedH5 := rfl
  have w' (t) := w.keep (.later Γ (Nat.zero_le t))
  refine Holds.bind (P := fun δ => P.batch.early → ∀ j, j < P.batch.size → ∀ i ∈ P.batch.signers,
    Is (Γ.At (P.common.rounds ivpre)) Γ.s (δ j i) (GF.sumOver fun c : Fin 7 => (truth P inp cn).δ j i c * ((truth P inp cn).p j)[c])) ?_ fun δ hδ => ?_
  · split
    next e =>
      exact (timesKeys hl w (by omega) fun j hj => (w.p hj e).1).imp fun z h _ j hj i hi =>
        ⟨(h j hj i hi).1.mono, by simp only [(h j hj i hi).2, (w.p hj e).2]⟩
    next e => exact .pure fun h => (e h).elim
  refine (Holds.forestCircuit hl hd (by omega) ((w' 1).triple.1.vget 0 (by omega)).val fun j hj => ((w' 1).root hj).1).bind fun F hF => ?_
  refine (Holds.each fun j hj => Rep3.Presign.session (P := P.common) hl hH (by rw [masked]; omega) hF.1 (hF.2 j (List.mem_range.1 hj))).bind
    fun S hS => ?_
  refine (keyCheck hl (w' _) (by omega)).bind fun z hz => .pure ⟨hz, fun j hj => ?_, hδ⟩
  have h := hS.1 j (List.mem_range.2 hj)
  rw [masked] at h
  exact ⟨h.1.mono, by simp only [h.2, w.triple.2, (w.root hj).2]⟩

end Presign
open Rep3 hiding Batch Presigning Presigner presignProgram presignListingValid
open Rep3.Presign (Opens revealEach secrets_match true_mem)
open Presign

theorem presignListingValid : PresignListingValid := by
  intro set T sk n t f records hl P hH hb hd hs
  refine Point.start (faest set T sk).P.lam fun input coins p => p.draw iv_nodup (fun _ h => ⟨nofun, iv_lt h⟩) fun p _ => ?_
  let R := truth P (fun i c => element _ (input 0) (P.batch.blockAt i + c)) (element _ coins)
  refine Point.Good.imp (Q := Opens True R.opened) ?_ fun _ h => h trivial
  refine revealEach (w := fun j => toBits (R.ivpre j)) p .refl (fun j hj => ?_) fun ivpre p _ => ?_
  · have h := p.coinAt (P.batch.coinAt j + 1) (List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))
    exact ⟨(h.1.val.setWidth 128).toBits, fun _ => ⟨congrArg (fun x : GF _ => toBits (x.val.setWidth 128)) h.2, toBits_length _⟩⟩
  refine p.draw other_nodup (fun _ => other_new) fun p _ => p.compute (P.common.rounds ivpre) hs (Nat.le_refl _) fun Γ last e => ?_
  have w := (wired hb p fun _ => List.mem_append_left _).keep e
  refine (circuit hl hH ivpre (hd _) last w).imp fun ⟨check, S, δ⟩ ⟨hc, hS, hδ⟩ p e => ?_
  refine p.reveal (e.aff hc.1).val.toBits (by simp only [toBits_length]) fun v _ q f => ?_
  have value : check p.s = R.keyCheck := (e.keep hc).2
  simp only [value]
  by_cases bad : true ∈ v
  · rw [ite_eq_left bad]
    exact q.done fun ev _ => by rw [ite_eq_left ((true_mem _).1 (ev ▸ bad)), ev]
  · rw [ite_eq_right bad]
    refine (respond (E := ∀ j, j < P.batch.size → ivpre j = toBits (R.ivpre j)) hl hs q (e.trans f) (w.keep (.later Γ (Nat.zero_le _)))
      (fun j hj => ⟨(hS j hj).1, fun hE => ?_⟩) hδ).imp fun o h ev hE => ?_
    · rw [(hS j hj).2, hE j hj]; exact secrets_match P.common ..
    · rw [ite_eq_right fun k => bad (ev ▸ (true_mem _).2 k), h hE.2, ev]

end Faest.Shamir
