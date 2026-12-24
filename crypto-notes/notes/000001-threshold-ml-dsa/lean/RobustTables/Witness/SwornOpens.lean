import RobustTables.Witness.SwornRunKept
import SeedEngine.Proof.SharingTools

/-! # Points of a pair key: both halves of (D3) are played, and the signature is needed -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open RobustTables.Sworn (Fns Keys low more keysIn Told)
open RobustTables.Pairs (latesOf)
open Adaptive.Records (Scheme)
namespace Giving
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party} (C' : Finset p.Party) {β : Type} {Q : ℕ} {key : Key} (g : Fns Y C) {t : Y.Streams C} {ε : ℝ}

/-- The points of holder `v` of the true key of the pair `e` and of its true mask in the dispute `d`, beside the named points `side`. -/
def truePoints (side : X.Side) (d : X.Dispute) (e : Sym2 p.Party) (v : p.Party) : X.R.K × X.Both :=
  let r : X.Both := latesOf (low g) (.inr d) e
  (X.R.ptsK.fill 0 C' (keysIn g e) (side.pair e) v, X.R.ptsK.fill 0 C' r.1 (fun i => (side.mask d e none i).1) v,
    X.R.ptsL.fill 0 C' r.2 (fun i => (side.mask d e none i).2) v)
/-- The adversary names zero points, hands two sketches with any signature to holder `v`, and reads the pair key from the point that comes back. -/
def opener (v j l : p.Party) (d : X.Dispute) (ψ ψ' : X.Both) : Y.Player C (Option X.R.K) := do
  call' (.fix {} 0)
  let r : Option (X.R.K × X.Both) ← call' (.point v j l d ψ ψ' default default)
  pure (r.map fun y => y.1 * Ring.inverse (X.R.ptsK.phi 0 C' (X.R.ptsK.x v)))
/-- The adversary signs a sketch under the secret key of the corrupt end `l`. -/
def signAs (j l : p.Party) (d : X.Dispute) (ψ : X.Both) : Y.Player C (Option Y.Γ.Sig) := do
  let k : Option Y.Γ.SK ← call' (.secret l)
  let D : Y.Dg ← call' (.ask (.sketch s(j, l) d))
  k.elim (pure none) fun k => sample (Y.Γ.sign k (Y.code (.sketch l D ψ)))
/-- Both signatures go to holder `v`. -/
def handing (v j l : p.Party) (d : X.Dispute) (ψ ψ' : X.Both) : Option Y.Γ.Sig → Option Y.Γ.Sig → Y.Player C (Option (X.R.K × X.Both))
  | some σ, some σ' => call' (.point v j l d ψ ψ' σ σ')
  | _, _ => pure none
/-- The honest end `j` signs its sketch, and the corrupt end `l` signs the value `ψ'`. -/
def disputing (v j l : p.Party) (d : X.Dispute) (mine : X.Opens) (ψ : p.Party → X.Both) (ψ' : X.Both) : Y.Player C (Option (X.R.K × X.Both)) := do
  let σ : Option Y.Γ.Sig ← call' (.sign j l d mine ψ)
  let σ' ← signAs j l d ψ'
  handing v j l d (ψ l) ψ' σ σ'
/-- Two corrupt ends sign two values. -/
def quarrel (v j l : p.Party) (d : X.Dispute) (ψ ψ' : X.Both) : Y.Player C (Option (X.R.K × X.Both)) := do
  call' (.fix {} 0)
  let σ ← signAs l j d ψ
  let σ' ← signAs j l d ψ'
  handing v j l d ψ ψ' σ σ'

variable {C' g} {s : X.State} {O : Y.Oath C} {b : Keys Y}
/-- On two signatures that pass, the holder sends its true points. -/
theorem point_ends {v j l d ψ ψ' σ σ' k} (fix : O.fixed = some k) (hv : v ∉ C) (ne : j ≠ l) (two : ψ ≠ ψ')
    (h : Y.Γ.checks (b.key j).1 (Y.code (.sketch j (more g (.sketch s(j, l) d)) ψ)) σ)
    (h' : Y.Γ.checks (b.key l).1 (Y.code (.sketch l (more g (.sketch s(j, l) d)) ψ')) σ') :
    Ends C' Q key g t (fun r _ _ => r = some (truePoints C' g k.1 d s(j, l) v)) (call' (.point v j l d ψ ψ' σ σ')) (s, O) b :=
  ends_call (.point v j l d ψ ψ' σ σ') fun y hy => by
  obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hu
  simp only [pointing, fix, Option.elim_some] at hw
  rw [if_pos ⟨hv, ne, two⟩, port_seq g t (v := more g (.sketch s(j, l) d)) rfl, lawWith_seq, bench_check, PMF.pure_bind] at hw
  dsimp only at hw
  rw [lawWith_seq, bench_check, PMF.pure_bind] at hw
  dsimp only at hw
  rw [if_pos ⟨⟨h, fun e => e.1⟩, ⟨h', fun e => e.1⟩, False.elim⟩] at hw
  obtain ⟨W, hW, rfl⟩ := mem_lawWith_map.1 hw
  rw [bench_port, show fixed g ((truePorts key s).world ⟨[], [d]⟩ k.1) = _ from fixed_world .., PMF.pure_map, PMF.mem_support_pure_iff] at hW
  rw [hW]
  simp only [World.hand, Sworn.worldOf, Ledger.named, List.mem_singleton, if_true, maskPoint]
  rfl
theorem fix_ends (side known) : Ends C' Q key g t (fun _ u b' => u = (s, { fixed := some (side, known) }) ∧ b' = b) (call' (.fix side known)) (s, {}) b :=
  ends_call _ fun y hy => by rw [mem_lawWith_pure.1 hy]; exact ⟨rfl, rfl⟩
/-- The signature of a corrupt end passes. -/
theorem signAs_ends {j l d ψ} (hl : l ∈ C) (signs : Signs b l) : Ends C' Q key g t (fun r u b' => u = (s, O) ∧ b'.key = b.key ∧
    ∃ σ, r = some σ ∧ Y.Γ.checks (b.key l).1 (Y.code (.sketch l (more g (.sketch s(j, l) d)) ψ)) σ) (signAs j l d ψ) (s, O) b := by
  refine ends_then (T := fun r u b' => r = some (b.key l).2 ∧ u = (s, O) ∧ b'.key = b.key) (ends_call (.secret l) fun y hy => ?_) ?_
  · obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy
    simp only [deed, if_pos hl] at hu
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hu
    rw [service, bench_lift, own, lawWith_call, desk_right, PMF.mem_support_map_iff] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    rw [mem_lawWith_pure.1 hz]
    exact ⟨rfl, rfl, rfl⟩
  rintro _ _ b' ⟨rfl, rfl, keys⟩
  refine ends_then (T := fun r u b'' => r = more g (.sketch s(j, l) d) ∧ u = (s, O) ∧ b'' = b') (ends_call (.ask (.sketch s(j, l) d)) fun y hy => ?_) ?_
  · obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hu
    rw [bench_port, show fixed g ((truePorts key s).extra (.inl (.sketch s(j, l) d))) = .pure (more g (.sketch s(j, l) d)) from rfl, PMF.pure_map,
      PMF.mem_support_pure_iff] at hv
    rw [hv]; exact ⟨rfl, rfl, rfl⟩
  rintro _ _ _ ⟨rfl, rfl, rfl⟩ y hy
  rw [run_eq] at hy
  obtain ⟨σ, hσ, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  rw [(PMF.mem_support_pure_iff _ _).1 hy]
  exact ⟨rfl, keys, signs _ σ hσ⟩
end Giving
open Giving

variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {ε : ℝ}
/-- **The signature in (D3) is needed.** Let the test of the scheme for claims accept all texts and signatures. Then for each pair of two holders, also with both ends honest, an
adversary with two moves reads the true key of the pair from the point of one holder outside `C⁺`, from the first state and under all fixed oracles, streams and keys. -/
theorem signature_needed (fine : X.Fine C C' ε) (all : ∀ k m σ, Y.Γ.checks k m σ) (g : Fns Y C) (t : Y.Streams C) (b : Keys Y) {v j l : p.Party}
    (hv : v ∉ C') (ne : j ≠ l) (d : X.Dispute) : ∀ z ∈ (run C' Q key g t (opener C' v j l d 0 1) (({}, {}, {}), {}) b).support, z.1.1 = some (keysIn g s(j, l)) := by
  refine ends_then (P := fun r _ _ => r = some (keysIn g s(j, l))) (fix_ends {} 0) ?_
  rintro _ _ _ ⟨rfl, rfl⟩
  refine ends_then (point_ends rfl (fun h => hv (fine.sub h)) ne zero_ne_one (all ..) (all ..)) ?_
  rintro _ _ _ rfl
  refine ends_pure (congrArg some ?_)
  have u := Points.isUnit_phi fine.ok.rings.zero.1 hv
  simp only [truePoints, Points.fill, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
  exact Ring.mul_inverse_cancel_right _ _ u
/-- **(D3) is played with one honest end.** Let the known streams be named, and let the honest party `j` have sent its row in the dispute `d` and hold it beside the signer `l`, who is
corrupt. Then `j` signs its sketch, the adversary signs another value under the key of `l`, and each honest holder sends its true points of the pair key and of the mask. It needs
signers whose signatures pass. -/
theorem point_given (g : Fns Y C) (t : Y.Streams C) (b : Keys Y) (s : X.State) (O : Y.Oath C) {v j l : p.Party} {d mine ψ ψ' k} (hv : v ∉ C) (hj : j ∉ C) (hl : l ∈ C)
    (fix : O.fixed = some k) (told : Told s j (.inr (.row d mine ψ)))
    (holds : ∃ a ∈ s.2.1.answered j d.view.list.coin, (j, d.view.list.coin) ∈ s.2.1.holds ∧ l ∈ a.1.view.list.signers.erase j) (two : ψ l ≠ ψ')
    (signs : Signs b j ∧ Signs b l) :
    ∀ z ∈ (run C' Q key g t (disputing v j l d mine ψ ψ') (s, O) b).support, z.1.1 = some (truePoints C' g k.1 d s(j, l) v) := by
  refine ends_then (P := fun r _ _ => r = some (truePoints C' g k.1 d s(j, l) v)) (T := fun r u b' => u = (s, O) ∧ b'.key = b.key ∧
    ∃ σ, r = some σ ∧ Y.Γ.checks (b.key j).1 (Y.code (.sketch j (more g (.sketch s(j, l) d)) (ψ l))) σ) (ends_call (.sign j l d mine ψ) fun y hy => ?_) ?_
  · obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hu
    rw [signing, if_neg hj, port_seq g t (v := Told s j (.inr (.row d mine ψ))) rfl, port_seq g t (x := (truePorts key s).holds ..) rfl, if_pos ⟨told, holds⟩,
      port_seq g t (v := more g (.sketch s(j, l) d)) rfl, bench_sign, PMF.mem_support_map_iff] at hw
    obtain ⟨σ, hσ, rfl⟩ := hw
    exact ⟨rfl, rfl, signs.1 _ σ hσ⟩
  rintro _ _ b' ⟨rfl, keys, σ, rfl, h⟩
  refine ends_then (signAs_ends hl (by simpa only [Signs, keys] using signs.2)) ?_
  rintro _ _ b'' ⟨rfl, keys', σ', rfl, h'⟩
  exact point_ends fix hv (fun e => hj (e ▸ hl)) two (by rwa [keys', keys]) (by rwa [keys'])
/-- **(D3) is played from the first state with two corrupt ends.** They sign two values, and each honest holder sends its true points of the pair key and of the mask. It needs
signers whose signatures pass. -/
theorem point_played (g : Fns Y C) (t : Y.Streams C) (b : Keys Y) {v j l : p.Party} (d : X.Dispute) {ψ ψ' : X.Both} (hv : v ∉ C) (hj : j ∈ C) (hl : l ∈ C) (ne : j ≠ l)
    (two : ψ ≠ ψ') (signs : Signs b j ∧ Signs b l) :
    ∀ z ∈ (run C' Q key g t (quarrel v j l d ψ ψ') (({}, {}, {}), {}) b).support, z.1.1 = some (truePoints C' g {} d s(j, l) v) := by
  refine ends_then (P := fun r _ _ => r = some (truePoints C' g {} d s(j, l) v)) (fix_ends {} 0) ?_
  rintro _ _ b ⟨rfl, rfl⟩
  refine ends_then (signAs_ends hj signs.1) ?_
  rintro _ _ b' ⟨rfl, keys, σ, rfl, h⟩
  refine ends_then (signAs_ends hl (by simpa only [Signs, keys] using signs.2)) ?_
  rintro _ _ b'' ⟨rfl, keys', σ', rfl, h'⟩
  rw [Sym2.eq_swap] at h
  exact point_ends (O := { fixed := some ({}, 0) }) (k := ({}, 0)) rfl hv ne two (by rwa [keys', keys]) (by rwa [keys'])

end RobustTables.Witness
