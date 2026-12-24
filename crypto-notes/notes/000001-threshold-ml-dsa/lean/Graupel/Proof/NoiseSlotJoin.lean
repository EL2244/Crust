import Graupel.Proof.NoiseSlotRules
noncomputable section
namespace Graupel.Proof.Noise.Slots
open Classical Finset Function Graupel.Proof.Rows
open Graupel (entry maskSpot)

def tableOf : Fin 8 → ZP → ℤ := ![step0, step0, step0, step1, step1, step1, Graupel.quarter, Graupel.quarter]
theorem entry_maps (g : Site → Fin 8 → Fin 4 → ZP × ZP) (z s i) :
    entry (fun j t π => stepMaps π (g j t π)) z s i = tableOf i (entry g z s i) := by
  fin_cases i <;> simp [entry, stepMaps, tableOf]
theorem table_eq (i : Fin 6) : tableOf (i.castAdd 2) = ![step0, step1] (.ofNat 2 (i / 3)) := by fin_cases i <;> rfl
theorem cell_eq (i : Fin 2) : tableOf (i.natAdd 6) = Graupel.quarter := by fin_cases i <;> rfl
theorem cell_range : ∀ φ : ZP, 0 ≤ Graupel.quarter φ ∧ Graupel.quarter φ < 4 := by decide +kernel
variable {r : Run} {b : PlainBlock} {φ : Fin 8 → Slot → ZP} (hb : ∀ i z s, entry b z s i = tableOf i (φ i (z, s)))
include hb
theorem signs_eq (i : Fin 2) : (signs b ⟨2 * i, by omega⟩ = fun s => ∏ z, (1 - 2 * (Graupel.quarter (φ (i.natAdd 6) (z, s)) / 2))) ∧
    signs b ⟨2 * i + 1, by omega⟩ = fun s => ∏ z, (1 - 2 * (Graupel.quarter (φ (i.natAdd 6) (z, s)) % 2)) := by
  simp only [← cell_eq i, ← hb]
  fin_cases i <;> exact ⟨rfl, rfl⟩
theorem signed_signs (w : Fin 4) : Signed (signs b w) := fun s => by
  have (i : Fin 2) (z) : let c := Graupel.quarter (φ (i.natAdd 6) (z, s)); (1 - 2 * (c / 2)) ^ 2 = 1 ∧ (1 - 2 * (c % 2)) ^ 2 = 1 := by
    obtain ⟨a, b⟩ := cell_range (φ (i.natAdd 6) (z, s))
    generalize Graupel.quarter _ = c at a b
    interval_cases c <;> simp
  have all (i : Fin 2) : signs b ⟨2 * i, by omega⟩ s ^ 2 = 1 ∧ signs b ⟨2 * i + 1, by omega⟩ s ^ 2 = 1 := by
    simp only [signs_eq hb i, ← prod_pow, this i, prod_const_one, and_self]
  refine sq_eq_one_iff.1 ?_
  fin_cases w
  exacts [(all 0).1, (all 0).2, (all 1).1, (all 1).2]
omit hb
theorem used_place : ∀ k j, Used (noncePlace k j).1 (0, (noncePlace k j).2, 0) := by
  unfold Used OnRow; decide +kernel
theorem onRow_iff : ∀ k k' : Fin 7, OnRow k' (.ofNat 3 (k / 3), (maskSpot k 0 false).1, 0) ↔ k' = k := by
  unfold OnRow; decide +kernel
theorem wired_eq (b : PlainBlock) : let n := wired fun i s => entry b s.1 s.2 (i.castAdd 2)
    (fun (j : Fin 4) q => n j.castSucc (0, q)) = mixInput b ∧ ∀ q, n 4 (0, q) = arrayW b 8 q :=
  ⟨funext fun j => funext fun q => by fin_cases j <;> rfl, fun _ => rfl⟩
theorem index_eq (b : PlainBlock) (k) : indexOf (signs b 3) k = maskBits b k := rfl

theorem gives_sample [hF : Fact First] (hP : Pieces) (hb : ∀ i z s, entry b z s i = tableOf i (r.phase i (z, s))) :
    Gives r sample fun O => ∀ k,
    (∀ j, Shows (xWeights k j) Q (r.vs (O.x (nonceSource k j).1)) .univ
      fun i => (32876 * if j.val < 5 then 6 else 1) * nonceCoefficient b k j i) ∧
    Shows 1 Q (r.vs (O.u k)) .univ (fun i => 40 * correlation 1 6 (Graupel.nonce b k) r.s i) ∧
    Shows (headWeights k) Q (r.vs (O.heads k)) {0} (fun _ => exponentialNoise b k + mask (maskBits b k) - K0) ∧
    Shows (hotWeights k) Q (r.vs O.holder) .univ fun i => if i.val = maskBits b k / 128 then 769 ^ 3 else 0 := by
  obtain ⟨inputs, looked, lifted, paired, raised, hot, wired', mixed, -, headed, finished⟩ := hP
  have cells := hF.out.2.1.1
  have hσ := signed_signs (φ := r.phase) hb
  let n (i : Fin 6) (s : Slot) := entry b s.1 s.2 (i.castAdd 2)
  refine (inputs r).bind fun φ hφ => (Gives.each (p := fun i c => Has r c 9 1 4 (whole (n i))) fun i => ?_).bind fun T hT =>
    (Gives.each (p := fun i x => Has r x.1 14 1 1 (alike (signs b ⟨2 * i, by omega⟩)) ∧
      Has r x.2 14 1 1 (alike (signs b ⟨2 * i + 1, by omega⟩))) fun i => ?_).bind fun pairs hp => ?_
  · obtain ⟨f, h⟩ := hφ (i.castAdd 2)
    exact (((looked r _ _ _ _ h).1 _).bind fun y hy => lifted r _ y _ (fun s => (cells _ _).1) hy).mono fun c hc =>
      hc.cast rfl rfl (congrArg whole (funext fun s => (cells _ _).2.trans (table_eq i ▸ (hb _ s.1 s.2).symm)))
  · obtain ⟨f, h⟩ := hφ (i.natAdd 6)
    refine ((looked r _ _ _ _ h).2.bind fun y hy => paired r y _ (fun s => cell_range _) hy).mono fun c hc => ?_
    rwa [(signs_eq hb i).1, (signs_eq hb i).2]
  have hs (w : Fin 4) : Has r (![(pairs 0).1, (pairs 0).2, (pairs 1).1, (pairs 1).2] w) 14 1 1 (alike (signs b w)) := by
    fin_cases w
    exacts [(hp 0).1, (hp 0).2, (hp 1).1, (hp 1).2]
  dsimp only
  generalize ![(pairs 0).1, (pairs 0).2, (pairs 1).1, (pairs 1).2] = sign at hs ⊢
  refine Gives.bind (hot r _ _ (hσ 3) (hs 3)) fun o ⟨f, hf, ho⟩ => ?_
  refine Gives.bind (Gives.each fun w => raised r _ _ (hσ w) (hs w)) fun L hL => ?_
  refine Gives.bind (wired' r T n hT) fun t ht => Gives.bind (mixed r t L _ _ ht hL) fun x hx => ?_
  refine Gives.bind (headed r _ _ _ _ (hσ 3) (ht 4) (hL 3)) fun h hh => ?_
  refine Gives.bind (finished r x o _ _ f hf hx ho fun s => ?_) fun e he => .pure fun k => ?_
  · split_ifs with u
    · exact if_neg fun ⟨k, a, _⟩ => u.resolve_left (by decide) k a
    · rfl
  have value (j a) : (if Used (noncePlace k j).1 (0, (noncePlace k j).2, a) then Graupel.mix (fun j q => wired n j.castSucc (0, q))
      (noncePlace k j).1 ((noncePlace k j).2, a) * signs b (noncePlace k j).1 ((noncePlace k j).2, a) else 0) =
      nonceCoefficient b k j a := by
    rw [if_pos (show Used _ (_, _, a) from used_place k j), (wired_eq b).1, nonceCoefficient]
  obtain ⟨e1, e2, c⟩ := he k
  simp only [value] at e1 e2
  refine ⟨e1, e2, by simpa only [n, (wired_eq b).2, index_eq, exponentialNoise] using hh k, ?_⟩
  convert c using 2 with i
  have : (∃ k', OnRow k' (.ofNat 3 (k / 3), (maskSpot k 0 false).1, i) ∧ i.val = indexOf (signs b 3) k' / 128) ↔
      i.val = maskBits b k / 128 := ⟨fun ⟨k', a, e⟩ => (onRow_iff k k').1 a ▸ e, fun h => ⟨k, (onRow_iff k k).2 rfl, h⟩⟩
  simp only [hotAt, this, mul_ite, mul_one, mul_zero]
theorem holds_of_clear {P : List Line} (h : Clear (P.map (·.step r.E)) r.w r.s r.vs) : r.Holds 0 P := fun i => by
  simpa using h ⟨i, by simp⟩
theorem generate_eq {K} (Z : Rejection.Band K) (dS k α) : (Two.Actual.engine Z dS).generate k α =
    fun j t π => stepMaps π (residues k α j t π) := by
  funext j t π; simp only [Sign.Engine.generate, Two.Actual.engine]
theorem planned [Fact First] (hP : Pieces) : Planned := fun _ Z dS C hC α x s vs k h => by
  let r : Run := ⟨⟨C, α⟩, hC, x.2, s, vs⟩
  have hb (i z s) : entry ((Two.Actual.engine Z dS).generate (seedOf x) α) z s i = tableOf i (r.phase i (z, s)) := by
    rw [show seedOf x = seedOf (0, x.2) from funext fun _ => rfl, generate_eq, entry_maps, Run.phase]
  have run : r.Holds 0 (sample 0).2 := holds_of_clear (by rwa [program] at h)
  have := gives_sample hP hb 0 run
  rw [← outputs] at this
  exact this k
end Graupel.Proof.Noise.Slots
