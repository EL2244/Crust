import Rep3.Spec.ListingStatement
import Rep3.Circuit.PresignOpen
import Rep3.Circuit.Forest
import Rep3.Circuit.Keccak
import Rep3.Circuit.Constraints
/-! The theorems of `Rep3/Spec/ListingStatement.lean`. -/
namespace Faest.Rep3
namespace Presign
open Presigner
open List (range)
variable {Γ : Frame} {t : Nat}

section
variable {C : Ctx} {P : Presigner C}

theorem gateHashes (hl : C.P.lam = 128) (hH : IsShake P.H) (ht : t + h5Rounds P.maskedH5 ≤ Γ.last) {iv} {Y : Sec C.Cols} {o : Sec C.Key}
    (hY : Aff (Γ.At t) Y) (ho : Aff (Γ.At t) o) :
    Holds Γ (P.gateHashes t iv Y o) fun h => Is (Γ.At (t + h5Rounds P.maskedH5)) Γ.s h (hashes P iv (Y Γ.s) (o Γ.s)) :=
  (Holds.each fun e _ => Holds.h5Circuit (iv := iv) (e := e) hl hH ht (((Linear.labels hY).getD e 0).bvXor ho)).bind fun _ h =>
    .pure ⟨.mapOver fun e he => (h.1 e he).1, List.map_congr_left fun e he => (h.1 e he).2⟩

theorem aff_secrets {R : Quads State} {S : Sec (Secrets C)} (a : Aff R fun s => (S s).commitment) (b : Aff R fun s => (S s).u)
    (c : Aff R fun s => (S s).V) (d : Aff R fun s => (S s).ubar) (e : Aff R fun s => (S s).vbar) (f : Aff R fun s => (S s).z)
    (g : Aff R fun s => (S s).nodes) : Aff R S := ⟨fun q => ⟨a.bal q, b.bal q, c.bal q, d.bal q, e.bal q, f.bal q, g.bal q⟩⟩

theorem wired {input coins st drawn ended} (p : Point (presignProgram C P.H P.pk P.batch) C.P.lam input coins st drawn ended)
    (h : ∀ n ∈ P.otherCoins, n ∈ drawn) : Wired P (fun i => element C (input i)) (element C coins) p.R p.s :=
  ⟨fun i hi n hn => p.inputAt i n (by simp only [presignProgram, ite_eq_left hi]; exact Nat.mul_le_mul_left _ hn), fun n hn => p.coinAt n (h n hn)⟩

theorem iv_nodup : P.ivCoins.Nodup := List.pairwise_map.2 <| List.pairwise_lt_range.imp fun {a b} h => by
  have := slot_lt (w := 9 + P.batch.width C) (c := 0) h (by omega); unfold Batch.coinAt; omega

theorem iv_lt {n} (h : n ∈ P.ivCoins) : C.P.lam * (n + 1) ≤ (presignProgram C P.H P.pk P.batch).coins := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
  have := slot_lt (w := 9 + P.batch.width C) (c := 1) (List.mem_range.1 hj) (by omega)
  exact Nat.mul_le_mul_left _ (by unfold Batch.coinAt; omega)

theorem other_nodup : P.otherCoins.Nodup := List.nodup_range.filter _

theorem other_new {n} (h : n ∈ P.otherCoins) : n ∉ P.ivCoins ++ [] ∧ C.P.lam * (n + 1) ≤ (presignProgram C P.H P.pk P.batch).coins := by
  have ⟨a, b⟩ := List.mem_filter.1 h
  refine ⟨fun k => ?_, Nat.mul_le_mul_left _ (List.mem_range.1 a)⟩
  rw [List.append_nil] at k
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 k
  simp only [slot_mod (C := C) P.batch (j := j) (c := 1) (by omega)] at b
  simp at b

theorem true_mem {n} (x : GF n) : true ∈ toBits x.val ↔ x ≠ 0 := by
  simp only [toBits, List.mem_map, List.mem_range]
  refine ⟨fun ⟨i, _, h⟩ e => by simp [e] at h, fun h => Classical.byContradiction fun no => h (congrArg GF.mk (bv_ext fun i hi => ?_))⟩
  simpa using fun e => no ⟨i, hi, e⟩
end

variable {set : ParamSet} {T : Tables set.params} {sk : Bool} {P : Presigner (faest set T sk)} (hl : set.params.lam = 128) (hH : IsShake P.H)
include hl hH

theorem session (ht : t + h5Rounds P.maskedH5 + 3 ≤ Γ.last) {F : Forest (faest set T sk)} {j iv k r}
    (hw : Is (Γ.At t) Γ.s F.witness ((faest set T sk).ext P.pk.x k))
    (hF : F.Session (Γ.At t) Γ.s j iv (withHash P.H ((faest set T sk).uhash iv)) r) :
    Holds Γ (P.session t iv F j) fun S => Is (Γ.At (t + h5Rounds P.maskedH5 + 3)) Γ.s S (secrets P k r iv) := by
  have ⟨u, c, ubar, Y⟩ := Linear.signerPre hF.streams.1 hF.uhi.1
  refine (gateHashes hl hH (by omega) Y (.const 0)).bind fun h₀ k₀ => ?_
  refine (gateHashes hl hH (by omega) Y (u.setWidth _)).bind fun h₁ k₁ => ?_
  refine (Holds.constraintCircuit hl ht hw.1.mono (Linear.liftRows Y).mono).bind fun z hz => .pure ?_
  have node (α : Fin (2 * (faest set T sk).P.L - 2)) := hF.node (α + 1) (by omega)
  constructor
  · apply aff_secrets <;> dsimp only
    · exact (((Linear.bitsL (Linear.flatten hF.coms.1.mono)).append (Linear.bitsL c.toList.mono)).append
        (Linear.bitsL (Linear.cmultOf ubar.mono k₀.1.mono k₁.1.mono).toList)).append (hw.1.bvXor u).toBits.mono
    · exact (Linear.bitsToField u).mono
    · exact (Linear.liftRows Y).mono
    · exact ubar.mono
    · exact Linear.maskShares Y.mono (Linear.gateRow k₀.1.mono)
    · exact .pi fun c => (hz c c.2).1
    · exact .ofFn fun α => (node α).1.toField.mono
  · simp only [secrets, k₀.2, k₁.2, fun c : Fin 7 => (hz c c.2).2, fun α => (node α).2, hF.coms.2, hF.streams.2, hF.uhi.2, hw.2]

theorem circuit (ivpre) (hd : ((P.plan ivpre).map Stretch.depth).sum = forestDepth set) (last : Γ.last = (P.rounds ivpre)) {inp cn}
    (w : Wired P inp cn (Γ.At 0) Γ.s) : Holds Γ (P.circuit ivpre) fun x =>
      Is (Γ.At (P.rounds ivpre)) Γ.s x.1 (truth P inp cn).keyCheck ∧
      (∀ j, j < P.batch.size → Is (Γ.At (P.rounds ivpre)) Γ.s (x.2.1 j) (secrets P (truth P inp cn).triple[0].val ((truth P inp cn).root j) (P.iv (ivpre j)))) ∧
      (P.batch.early → ∀ j, j < P.batch.size → ∀ i ∈ P.batch.signers,
        Is (Γ.At (P.rounds ivpre)) Γ.s (x.2.2 j i) (GF.sumOver fun c : Fin 7 => (truth P inp cn).δ j i c * ((truth P inp cn).p j)[c])) := by
  have rounds : (P.rounds ivpre) = 1 + ((P.plan ivpre).map Stretch.rounds).sum + h5Rounds P.maskedH5 + 3 + 2 := rfl
  have w' (t) := w.keep (.later Γ (Nat.zero_le t))
  refine Holds.bind (P := fun δ => P.batch.early → ∀ j, j < P.batch.size → ∀ i ∈ P.batch.signers,
    Is (Γ.At (P.rounds ivpre)) Γ.s (δ j i) (GF.sumOver fun c : Fin 7 => (truth P inp cn).δ j i c * ((truth P inp cn).p j)[c])) ?_ fun δ hδ => ?_
  · split
    next e =>
      exact (timesKeys hl w (by omega) fun j hj => (w.p hj e).1).imp fun z h _ j hj i hi =>
        ⟨(h j hj i hi).1.mono, by simp only [(h j hj i hi).2, (w.p hj e).2]⟩
    next e => exact .pure fun h => (e h).elim
  refine (Holds.forestCircuit hl hd (by omega) ((w' 1).triple.1.vget 0 (by omega)).val fun j hj => ((w' 1).root hj).1).bind fun F hF => ?_
  refine (Holds.each fun j hj => session hl hH (by omega) hF.1 (hF.2 j (List.mem_range.1 hj))).bind fun S hS => ?_
  refine (keyCheck hl (w' _) (by omega)).bind fun z hz => .pure ⟨hz, fun j hj => ?_, hδ⟩
  have h := hS.1 j (List.mem_range.2 hj)
  exact ⟨h.1.mono, by simp only [h.2, w.triple.2, (w.root hj).2]⟩

end Presign
open Presign

theorem presignListingValid : PresignListingValid := by
  intro set T sk hl P hH hd hs
  refine Point.start (faest set T sk).P.lam fun input coins p => p.draw iv_nodup (fun _ h => ⟨nofun, iv_lt h⟩) fun p _ => ?_
  let R := truth P (fun i => element _ (input i)) (element _ coins)
  refine Point.Good.imp (Q := Opens True R.opened) ?_ fun _ h => h trivial
  refine revealEach (w := fun j => toBits (R.ivpre j)) p .refl (fun j hj => ?_) fun ivpre p _ => ?_
  · have h := p.coinAt (P.batch.coinAt (faest set T sk) j + 1) (List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))
    exact ⟨(h.1.val.setWidth 128).toBits, fun _ => ⟨congrArg (fun x : GF _ => toBits (x.val.setWidth 128)) h.2, toBits_length _⟩⟩
  refine p.draw other_nodup (fun _ => other_new) fun p _ => p.compute (P.rounds ivpre) hs (Nat.le_refl _) fun Γ last e => ?_
  have w := (wired p fun _ => List.mem_append_left _).keep e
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
    · rw [(hS j hj).2, hE j hj]; exact secrets_match ..
    · rw [ite_eq_right fun k => bad (ev ▸ (true_mem _).2 k), h hE.2, ev]

theorem presignRounds : PresignRounds := by
  intro set T sk hl P hH hd ivpre
  have ⟨p⟩ := Point.nonempty (presignProgram _ P.H P.pk P.batch) (faest set T sk).P.lam (fun _ => 0) 0 (other_nodup (P := P))
    fun _ h => (other_new h).2
  exact p.netlist (P.rounds ivpre) (Nat.le_refl _) fun Γ last e => (circuit hl hH ivpre (hd _) last ((wired p fun _ => id).keep e)).imp fun _ _ => trivial

theorem printedRounds : PrintedRounds := by
  intro T sk H pk b sched ivpre
  simp only [Presigner.rounds]
  decide +kernel

end Faest.Rep3
