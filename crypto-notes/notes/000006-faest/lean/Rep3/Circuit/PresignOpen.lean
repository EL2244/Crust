import Rep3.Circuit.PresignWires
import Rep3.Circuit.Point
import Faest.Proof.Wire
/-! The openings of presigning. The proposition `E` says that the branch so far is the true one. -/
namespace Faest.Rep3.Presign
open Presigner
open List (range)
variable {G : Program} {n : Nat} {input : (i : Party) → BitVec (G.inputs i)} {coins : BitVec G.coins} {st : Nat} {drawn : List Nat}
  {ended : Bool} {R : Quads State} {σ : State} {E : Prop}

def Opens (E : Prop) (v : Bits) (o : Output) : Prop := E → o = ⟨v, fun _ => []⟩

theorem slice {w : Nat → Bits} {m j} : ∀ {size}, (∀ j, j < size → (w j).length = m) →
    ((range size).flatMap w).length = m * size ∧ (j < size → (((range size).flatMap w).drop (m * j)).take m = w j)
  | 0, _ => ⟨rfl, nofun⟩
  | k + 1, h => by
    have ⟨l, ih⟩ := slice (w := w) (m := m) (j := j) (size := k) fun j _ => h j (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by rw [List.length_append, l, h k (by omega), Nat.mul_succ], fun hj => ?_⟩
    by_cases e : j = k
    · rw [e, List.drop_left' l, List.take_of_length_le (Nat.le_of_eq (h k (by omega)))]
    · have : m * j + m ≤ m * k := Nat.mul_le_mul_left m (show j + 1 ≤ k by omega)
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega), ih (by omega)]

theorem revealEach (p : Point G n input coins st drawn ended) (e : Extends R σ p.R p.s) {size m} {x : Nat → Sec Bits} {w : Nat → Bits} {next rest}
    (hx : ∀ j, j < size → Aff R (x j) ∧ (E → x j σ = w j ∧ (w j).length = m))
    (k : ∀ v (q : Point G n input coins st drawn true), Extends R σ q.R q.s → q.Good (next v) (Opens (E ∧ ∀ j, j < size → v j = w j) rest)) :
    p.Good (.revealEach size m x next) (Opens E ((range size).flatMap w ++ rest)) := by
  refine p.reveal (.flatMapOver fun j hj => .tab fun c _ => (e.aff (hx j (List.mem_range.1 hj)).1).getD _ _) (by simp [tab])
    fun v _ q f => (k _ q (e.trans f)).imp fun o h ev hE => ?_
  have ev : v = (range size).flatMap w := ev.trans <| congrArg List.flatten <| List.map_congr_left fun j hj => by
    have ⟨a, b⟩ := hx j (List.mem_range.1 hj)
    rw [e.val a, (b hE).1, ← (b hE).2]
    exact List.ext_getElem (by simp [tab]) fun i _ hi => by simp [tab, hi]
  rw [h ⟨hE, fun j hj => ev ▸ (slice fun j hj => ((hx j hj).2 hE).2).2 hj⟩, ev]

variable {C : Ctx} {P : Presigner C} {inp : Party → Nat → C.K} {cn : Nat → C.K} {S : Nat → Sec (Secrets C)} {a : Nat → Sec (Vector C.K 7)}
  {δ : Nat → Party → Sec C.K}

theorem deal (p : Point G n input coins st drawn ended) (e : Extends R σ p.R p.s) (w : Wired P inp cn R σ)
    (hS : ∀ j, j < P.batch.size → Aff R (S j) ∧ Aff R (a j) ∧
      (E → (S j σ).nodes = (trio C).nodesOf ((truth P inp cn).presig j) ∧ a j σ = ((truth P inp cn).presig j).a))
    (hδ : ∀ j, j < P.batch.size → ∀ i ∈ P.batch.signers, Aff R (δ j i) ∧
      (E → δ j i σ = GF.sumOver fun c : Fin 7 => (truth P inp cn).δ j i c * ((truth P inp cn).presig j).a[c])) :
    p.Good (P.deal S a δ) (Opens E ((range P.batch.size).flatMap fun j => bitsK ((truth P inp cn).maskedShares j))) := by
  rw [← List.append_nil (List.flatMap ..)]
  refine revealEach p e (fun j hj => ?_) fun _ q _ => q.done fun _ => rfl
  have ⟨x, y, z⟩ := hS j hj
  have h := w.maskedShares hj y (fun i hi => (hδ j hj i hi).1) (aff_nodes x)
  refine ⟨Linear.bitsK h.1, fun hE => ⟨congrArg bitsK (h.2 (z hE).2 (z hE).1 fun i hi => (hδ j hj i hi).2 hE), ?_⟩⟩
  simp [bitsK_length, Presigning.maskedShares, receivers, List.map_const']

theorem tickets (hl : C.P.lam = 128) (hs : P.sched.Sound) (p : Point G n input coins 1 drawn ended) (e : Extends R σ p.R p.s) (w : Wired P inp cn R σ)
    (hS : ∀ j, j < P.batch.size → Aff R (S j) ∧ Aff R (a j) ∧
      (E → (S j σ).nodes = (trio C).nodesOf ((truth P inp cn).presig j) ∧ a j σ = ((truth P inp cn).presig j).a))
    (hδ : P.batch.early → ∀ j, j < P.batch.size → ∀ i ∈ P.batch.signers,
      Is R σ (δ j i) (GF.sumOver fun c : Fin 7 => (truth P inp cn).δ j i c * ((truth P inp cn).p j)[c])) :
    p.Good (P.tickets S a δ) (Opens E ((if P.batch.early then (range P.batch.size).flatMap fun j =>
      bitsK ((trio C).plus ((truth P inp cn).presig j).a ((truth P inp cn).p j)).toList else []) ++
      (range P.batch.size).flatMap fun j => bitsK ((truth P inp cn).maskedShares j))) := by
  unfold Presigner.tickets
  by_cases early : P.batch.early
  · rw [ite_eq_left early, ite_eq_left early]
    refine revealEach p e (fun j hj => ⟨Linear.bitsK (Linear.plus (G := trio C) (hS j hj).2.1 (w.p hj early).1).toList, fun hE =>
      ⟨by simp only [((hS j hj).2.2 hE).2, (w.p hj early).2], by simp [bitsK_length]⟩⟩) fun v q f => ?_
    refine deal q f w (fun j hj => ⟨(hS j hj).1, (hS j hj).2.1, fun hE => (hS j hj).2.2 hE.1⟩) fun j hj i hi => ?_
    have d (c : Fin 7) := w.slot hj hi c (by omega)
    refine ⟨(hδ early j hj i hi).1.add (Linear.sumOver fun c => (d c).1.muls _), fun hE => ?_⟩
    have read (x : Vector C.K 7) (c : Fin 7) : (⟨ofBits _ ((bitsK x.toList).drop (C.P.lam * c))⟩ : C.K) = x[c] := by
      have := ofBits_drop_bitsL (x.toList.map (·.val)) [] c (by simp)
      rw [List.append_nil, ← bitsK_eq_bitsL, Nat.mul_comm] at this
      simp [this]
    have sum (d a p : Fin 7 → C.K) : (GF.sumOver fun c => d c * p c) + (GF.sumOver fun c => d c * (a c + p c)) = GF.sumOver fun c => d c * a c := by
      have : GF.IsField C.P.lam := hl ▸ inferInstance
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

theorem respond (hl : C.P.lam = 128) (hs : P.sched.Sound) (p : Point G n input coins 1 drawn ended) (e : Extends R σ p.R p.s) (w : Wired P inp cn R σ)
    {ivpre : Nat → Bits} (hS : ∀ j, j < P.batch.size → Aff R (S j) ∧ (E → Matches P (ivpre j) (S j σ) ((truth P inp cn).presig j)))
    (hδ : P.batch.early → ∀ j, j < P.batch.size → ∀ i ∈ P.batch.signers,
      Is R σ (δ j i) (GF.sumOver fun c : Fin 7 => (truth P inp cn).δ j i c * ((truth P inp cn).p j)[c])) :
    p.Good (P.respond ivpre S δ) (Opens E (((range P.batch.size).flatMap fun j => commitmentBits ((truth P inp cn).presig j).pub) ++
      (((range P.batch.size).flatMap fun j => voleHashBits ((truth P inp cn).presig j).pub) ++
      ((if P.batch.early then (range P.batch.size).flatMap fun j =>
      bitsK ((trio C).plus ((truth P inp cn).presig j).a ((truth P inp cn).p j)).toList else []) ++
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

end Faest.Rep3.Presign
