import RobustTables.Witness.SwornRunFirst

/-! # A control: the veil in step 4 is needed

A corrupt prover signs a summary with no row and one free wire in each ring. If the streams of veils are zero, one honest answer shows the value of this wire. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open RobustTools (Checks Accounting)
open RobustTables.Sworn (Fns Keys low more keysIn worldOf)
open Adaptive.Records (Scheme)
namespace Giving
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : Fns Y C} {t : Y.Streams C} {ε : ℝ}

/-- A summary with no source and no row, whose free wires hold the values `φ` of the key. -/
def prying (j : p.Party) (φ : (c : Ring) → Option Key → Y.carrier c) : Y.Summary C :=
  ⟨j, ⟨[], []⟩, Classical.arbitrary _, fun c => plain c [], [(0, 0), (0, 0)], fun _ => [], fun c => (fun W => φ c W.key, 0)⟩
/-- The adversary names zero points and streams, signs the summary under the key of `j`, and hands it to `l`. -/
def pry (j l : p.Party) (φ : (c : Ring) → Option Key → Y.carrier c) : Y.Player C (Option ((c : Ring) → Y.carrier c)) := do
  let _ ← play' (.name none {} 0)
  call' (.fix {} 0)
  let k : Option Y.Γ.SK ← call' (.secret j)
  let sm : Y.Sm ← call' (.ask (.summary (prying j φ)))
  let σ ← sample (k.elim (.pure none) fun k => Y.Γ.sign k (Y.code (.summary j sm)))
  σ.elim (pure none) fun σ => call' (.answer l (prying j φ) σ)
theorem ends_sample {α β : Type} {P : β → X.State × Y.Oath C → Keys Y → Prop} {l : PMF α} {f : α → Y.Player C β} {u b}
    (h : ∀ a ∈ l.support, Ends C' Q key g t P (f a) u b) : Ends C' Q key g t P (sample l >>= f) u b := fun y hy => by
  obtain ⟨a, ha, hy⟩ := (PMF.mem_support_bind_iff l _ y).1 hy
  exact h a ha y hy
theorem prying_points (j l : p.Party) (φ) (W : X.World) (sm w) (c : Ring) :
    (prying (Y := Y) (C := C) j φ).points C' 0 W sm w l c = φ c W.key * (Y.points c).phi (Y.base c) C' ((Y.points c).x l) := by
  simp [Summary.points, prying, Checks.delta, Checks.folded, plain, rows, RobustTools.Claim.Plain, RobustTools.Claim.products, RobustTools.Claim.all,
    RobustTools.Claim.start, Points.fill, RobustTools.veil, Points.point, RobustTools.only]
end Giving
open Giving

variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {ε : ℝ}
/-- **The veil is needed.** Let the streams of veils be zero, so that an answer in step 4 adds no veil. From the first state, under all fixed oracles and streams of masks, a
corrupt prover `j` whose signatures pass makes a holder `l` outside `C⁺` send, in each ring, any function `φ` of the secret key times a public unit. -/
theorem veil_needed (fine : X.Fine C C' ε) (ok : Y.Ok C) (g : Fns Y C) (w : (Y.accounting C).Masks) (b : Keys Y) {j l : p.Party} (hj : j ∈ C) (hl : l ∉ C')
    (signs : Signs b j) (φ : (c : Ring) → Option Key → Y.carrier c) : let u (c : Ring) := (Y.points c).phi (Y.base c) C' ((Y.points c).x l)
    (∀ c, IsUnit (u c)) ∧ ∀ z ∈ (run C' Q key g (w, 0) (pry j l φ) (({}, {}, {}), {}) b).support, z.1.1 = some fun c => φ c (some key) * u c := by
  intro u
  refine ⟨fun c => IsUnit.prod_iff.2 fun i hi => ((Y.points c).apart l i fun e => hl (e ▸ hi)).mul ((ok.fine.2.2 c).1 i).ringInverse, ?_⟩
  let O : Y.Oath C := { fixed := some ({}, 0) }
  refine (?_ : Ends C' Q key g (w, 0) (fun r _ _ => r = some fun c => φ c (some key) * u c) (pry j l φ) _ b)
  refine ends_then (T := fun _ v b' => v.1.1.names none ≠ none ∧ v.2 = {} ∧ b = b') (ends_call (.move (.name none {} 0)) fun y hy => ?_) ?_
  · obtain ⟨r, hr, -, e, e'⟩ := mem_move id hy
    rw [e, e', (PMF.mem_support_pure_iff _ _).1 hr]
    exact ⟨by simp [Front.note], rfl, rfl⟩
  rintro _ ⟨s, _⟩ _ ⟨named, rfl, rfl⟩
  refine ends_then (T := fun _ v b' => v = (s, O) ∧ b = b') (ends_call (.fix {} 0) fun y hy => by rw [mem_lawWith_pure.1 hy]; exact ⟨rfl, rfl⟩) ?_
  rintro _ _ _ ⟨rfl, rfl⟩
  refine ends_then (T := fun r v b' => r = some (b.key j).2 ∧ v = (s, O) ∧ b'.key = b.key) (ends_call (.secret j) fun y hy => ?_) ?_
  · obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy
    rw [deed, if_pos hj] at hv
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hv
    rw [Ledger.service, bench_lift, own, lawWith_call, desk_right, PMF.mem_support_map_iff] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    rw [mem_lawWith_pure.1 ha]; exact ⟨rfl, rfl, rfl⟩
  rintro _ _ b' ⟨rfl, rfl, keys⟩
  refine ends_then (T := fun r v b'' => r = more g (.summary (prying j φ)) ∧ v = (s, O) ∧ b' = b'') (ends_call (.ask (.summary (prying j φ))) fun y hy => ?_) ?_
  · obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hv
    rw [bench_port, show fixed g ((truePorts key s).extra (.inl (.summary (prying j φ)))) = .pure (more g (.summary (prying j φ))) from rfl, PMF.pure_map,
      PMF.mem_support_pure_iff] at hx
    rw [hx]; exact ⟨rfl, rfl, rfl⟩
  rintro _ _ _ ⟨rfl, rfl, rfl⟩
  refine ends_sample fun σ hσ => ?_
  obtain ⟨σ, rfl, good⟩ := signs _ σ hσ
  refine ends_call (.answer l (prying j φ) σ) fun y hy => ?_
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hv
  have flat : Checks.depth (G := (Y.accounting C).toChecks) (prying (C := C) j φ).claim = 0 := by simp [Checks.depth, prying, plain, rows]
  simp only [answering, O, Option.elim_some] at hx
  rw [if_pos ⟨fun h => hl (fine.sub h), ⟨named, nofun, Nat.zero_le _⟩,
      fun c => by simp [prying, plain, rows, RobustTools.Claim.Ok, RobustTools.Claim.Plain, RobustTools.Claim.products, RobustTools.Claim.all],
      fun c => by simp [prying, plain, rows, RobustTools.Claim.all], by rw [flat]; rfl⟩,
    port_seq g _ (v := more g (.summary (prying j φ))) rfl, lawWith_seq, bench_check, PMF.pure_bind] at hx
  dsimp only at hx
  rw [if_pos ⟨keys ▸ good, fun e => e.1⟩, port_seq g _ (x := (truePorts key s).world _ _) (fixed_world ..)] at hx
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hx
  rw [act, own, lawWith_call] at hz
  rw [mem_lawWith_pure.1 hz]
  refine congrArg some (funext fun c => ?_)
  simp [RobustTools.Veiling.answer, prying_points, RobustTools.veil, Points.point, RobustTools.only, worldOf, u]

end RobustTables.Witness
