import RobustTables.Witness.BothGuess

/-! # Controls: the veil in step 4 is needed on the wires of the run

A corrupt prover signs a summary with one row on a wire of the key modulo `2^17`, or with no row and one free wire in each ring. If the streams of veils are zero, one honest
answer shows the value of this wire. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open RobustTools (Checks Accounting)
open RobustTables.Both (Fns Hid Records more keysIn boardOf worldOf)
open RobustTables.Sworn (Keys)
open Adaptive.Records (Scheme)
open Joined
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
namespace Unveiled

/-- A place of the key, in its first or second part. -/
abbrev Place := Fin (5 * 256) ⊕ Fin (6 * 256)
/-- The wire of the key at this place, in the slot `s`. -/
def keyWire (s : X.R.Slot) : Place → J.RunWire | .inl i => .key₁ s i | .inr i => .key₂ s i
/-- One row with no product in the ring of words, which reads the wire `y`. -/
def oneRow (y : J.RunWire) : J.Statement
  | .word => ⟨[], 0, [⟨[], fun v => v.1 (.inr y)⟩], []⟩
  | .key => ⟨[], 0, [], []⟩ | .wide => ⟨[], 0, [], []⟩ | .lane => ⟨[], 0, [], []⟩
/-- A summary on this row, with no source and the weight 1. -/
def reading (j : p.Party) (y : J.RunWire) : J.Summary C :=
  ⟨j, ⟨[], []⟩, [], Classical.arbitrary _, oneRow y, [(0, fun _ => ((fun _ => 1, fun _ => 1), 0)), (0, 0)], fun _ => [], fun _ => (0, 0)⟩
/-- A summary with no source and no row, whose free wires hold the values `φ` of the key and of the hidden streams of the run. -/
def prying (j : p.Party) (φ : (c : Ring) → Option Key → Hid J C → J.Y.carrier c) : J.Summary C :=
  ⟨j, ⟨[], []⟩, [], Classical.arbitrary _, fun _ => ⟨[], 0, [], []⟩, [(0, 0), (0, 0)], fun _ => [], fun c => (fun W => φ c W.1.key (W.2.words, W.2.tally), 0)⟩
/-- The adversary names zero points and streams, signs the summary `z` under the key of its prover, and hands it to `l`. -/
def handing (l : p.Party) (z : J.Summary C) : J.Player C (Option ((c : Ring) → J.Y.carrier c)) := do
  let _ ← lifted (do Run.mv (.name none {} 0); Run.turn (.fix (Run.blankKnown J.R)))
  call' (.fix {} 0)
  let k : Option J.Y.Γ.SK ← call' (.secret z.prover)
  let sm : J.Y.Sm ← call' (.ask (.summary z))
  let σ ← sample (k.elim (.pure none) fun k => J.Y.Γ.sign k (J.Y.code (.summary z.prover sm)))
  σ.elim (pure none) fun σ => call' (.answer l z σ)

variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {b : Keys J.Y} {ε : ℝ}
theorem ends_sample {α β : Type} {P : β → State J C → Keys J.Y → Prop} {l : PMF α} {f : α → J.Player C β} {u}
    (h : ∀ a ∈ l.support, Ends U w Q key g t P (f a) u b) : Ends U w Q key g t P (sample l >>= f) u b := fun y hy => by
  obtain ⟨a, ha, hy⟩ := (PMF.mem_support_bind_iff l _ y).1 hy
  exact h a ha y hy
/-- With streams of veils that are zero, the holder sends the points of the summary on the true wires. -/
theorem handing_ends {m : (J.accounting C).Masks} {l : p.Party} {z : J.Summary C} (hj : z.prover ∈ C) (hl : l ∉ C) (signs : Signs b z.prover)
    (src : z.sources = ⟨[], []⟩ ∧ z.runs = []) (valid : Checks.Valid (G := (J.accounting C).toChecks) z.claim)
    (straight : Checks.Straight (G := (J.accounting C).toChecks) z.claim) (len : z.talk.length = Checks.depth (G := (J.accounting C).toChecks) z.claim + 2) :
    Ends U w Q key g (m, 0) (fun r _ _ => ∃ s : J.Inside C, s.1.2.1.known = some (Run.blankKnown J.R) ∧
      r = some (z.points U 0 (worldOf w key (routes g).low (keysIn g) s ⟨[], []⟩ [] {}) (more g (.summary z)) m l)) (handing l z) (State.first J C) b := by
  let O : J.Oath C := { fixed := some ({}, 0) }
  refine ends_then (T := fun _ u b' => u.1.1.1.1.names none ≠ none ∧ u.1.1.2.1.known = some (Run.blankKnown J.R) ∧ u.2 = (fun _ _ => none, {}) ∧ b = b')
    (ends_lifted ((plain_name _).bind fun _ => plain_turn (x := .fix _) trivial)
      (Run.ends_seq (Run.on_name (by simp) fun _ _ _ => Run.on_fix ⟨by simp, rfl, rfl, rfl⟩))) ?_
  rintro _ ⟨s, _⟩ _ ⟨named, known, rfl, rfl⟩
  refine ends_seq (A := call' (.fix {} 0)) (on_fix ?_)
  refine ends_then (T := fun r v b' => r = some (b.key z.prover).2 ∧ v = (s, fun _ _ => none, O) ∧ b'.key = b.key) (ends_call (.secret z.prover) fun y hy => ?_) ?_
  · obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy
    rw [deed, if_pos hj] at hv
    obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hv
    rw [Joint.service, bench_lift, own, lawWith_call, desk_right, PMF.mem_support_map_iff] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    rw [mem_lawWith_pure.1 ha]; exact ⟨rfl, rfl, rfl⟩
  rintro _ _ b' ⟨rfl, rfl, keys⟩
  refine ends_seq (A := call' (.ask (.summary z))) (on_ask (z := .summary z) (ends_sample fun σ hσ => ?_))
  obtain ⟨σ, rfl, good⟩ := signs _ σ hσ
  refine ends_call (.answer l z σ) fun y hy => ?_
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hv
  rw [← boardOf] at hx
  simp only [answering, O, Option.elim_some] at hx
  have stands : (boardOf s fun _ _ => none).Stands z.sources z.runs := by
    rw [src.1, src.2]; exact ⟨⟨named, nofun, Nat.zero_le _⟩, known.trans_ne nofun, nofun⟩
  rw [if_pos ⟨hl, stands, valid, straight, len⟩, port_seq g _ (v := more g (.summary z)) rfl, lawWith_seq, bench_check, PMF.pure_bind] at hx
  dsimp only at hx
  rw [if_pos ⟨keys ▸ good, fun e => e.1⟩, port_seq g _ (fixed_world ..)] at hx
  obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hx
  rw [act, own, lawWith_call] at ha
  rw [mem_lawWith_pure.1 ha]
  refine ⟨s, known, congrArg some (funext fun c => ?_)⟩
  simp [RobustTools.Veiling.answer, RobustTools.veil, Points.point, RobustTools.only, src.1, src.2]
theorem reading_points (j l : p.Party) (y) (W : J.World C) (sm m) : (reading (C := C) j y).points U 0 W sm m l .word = J.ι (W.2.point U l y) := by
  simp [Summary.points, reading, oneRow, Checks.delta, Checks.folded, Checks.omega, RobustTools.Claim.Plain, RobustTools.Claim.products, RobustTools.Claim.all,
    RobustTools.Claim.start, RobustTools.Claim.wires, Points.fill, RobustTools.veil, Points.point, RobustTools.only, Accounting.masked, withKnown, hand]
theorem prying_points (j l : p.Party) (φ) (W : J.World C) (sm m) (c : Ring) : (prying (C := C) j φ).points U 0 W sm m l c =
    φ c W.1.key (W.2.words, W.2.tally) * (J.Y.points c).phi (J.Y.base c) U.1 ((J.Y.points c).x l) := by
  simp [Summary.points, prying, Checks.delta, Checks.folded, RobustTools.Claim.Plain, RobustTools.Claim.products, RobustTools.Claim.all,
    RobustTools.Claim.start, Points.fill, RobustTools.veil, Points.point, RobustTools.only]
theorem oneRow_valid (ok : J.Ok C) (y : J.RunWire) : Checks.Valid (G := (J.accounting C).toChecks) (oneRow y) := fun c => by
  have : 1 ≤ J.Y.cap := le_trans (by norm_num) ok.ledger.room.1
  cases c <;> simp [oneRow, RobustTools.Claim.Ok, RobustTools.Claim.Plain, RobustTools.Claim.products, RobustTools.Claim.all, this]
theorem oneRow_straight (y : J.RunWire) : Checks.Straight (G := (J.accounting C).toChecks) (oneRow y) := fun c => by
  cases c
  case word =>
    intro q hq
    obtain rfl := List.mem_singleton.1 hq
    exact ⟨nofun, fun u => u (.inr y), Submodule.subset_span (.inr ⟨.inr y, rfl⟩), 0, fun _ _ => (add_zero _).symm⟩
  all_goals exact nofun
theorem oneRow_depth (y : J.RunWire) : Checks.depth (G := (J.accounting C).toChecks) (oneRow y) = 0 :=
  Nat.le_zero.1 (Finset.sup_le fun c _ => by cases c <;> exact le_rfl)
end Unveiled
open Unveiled

variable {U : Sets p.Party p.f} {Q : ℕ} {key : Key} {ε : ℝ}
/-- **The veil is needed on the key modulo `2^17`.** Let the streams of veils be zero, so that an answer in step 4 adds no veil. From the first state, under all fixed oracles and
all other streams, a corrupt prover `j` whose signatures pass signs one row on a wire of the key. Then a holder `l` outside `C⁺` sends the coefficient of the key at this place times a
public unit, in a ring that keeps the values modulo `2^17` apart. -/
theorem both_veil_needed (fine : X.Fine C U.1 ε) (ok : J.Ok C) (w : Hid J C) (g : Fns J C) (m : (J.accounting C).Masks) (b : Keys J.Y) {j l : p.Party} (hj : j ∈ C)
    (hl : l ∉ U.1) (signs : Signs b j) (s : X.R.Slot) (i : Place) :
    let u := J.Y.in₁ (X.R.pts₁.phi (X.R.slot₁ s) U.1 (X.R.pts₁.x l)); let up (x : Short) := J.Y.in₁ (X.R.up₁ x)
    IsUnit u ∧ Injective up ∧ ∀ z ∈ (run U w Q key g (m, 0) (handing l (reading j (keyWire s i))) (State.first J C) b).support,
      ∃ a, z.1.1 = some a ∧ a .word = up (i.elim key.2.1 key.2.2 : ℤ) * u := by
  intro u up
  refine ⟨(Points.isUnit_phi (J.R.isSlot s) hl).map _, fun x y e => ok.course.ring.1 (ok.rings.2.2 ((ok.rings.1 _).trans (e.trans (ok.rings.1 _).symm))), fun z hz => ?_⟩
  obtain ⟨v, known, e⟩ := handing_ends (z := reading j (keyWire s i)) hj (fun h => hl (fine.sub h)) signs ⟨rfl, rfl⟩ (oneRow_valid ok _) (oneRow_straight _)
    (by rw [show (reading (C := C) j (keyWire s i)).claim = oneRow _ from rfl, oneRow_depth]; rfl) z hz
  refine ⟨_, e, (reading_points ..).trans ?_⟩
  cases i <;> simp [keyWire, Stage.point, worldOf, known, Run.blankKnown, Course.trueUnder, Points.fill, ok.rings.1, u, up]
/-- **The veil is needed on the hidden streams of the run.** Under the same premises, a summary with no row and a free wire makes `l` send, in each ring, any function `φ` of the
secret key and of the hidden streams of words and tallies, times a public unit. -/
theorem both_veil_free (fine : X.Fine C U.1 ε) (ok : J.Ok C) (w : Hid J C) (g : Fns J C) (m : (J.accounting C).Masks) (b : Keys J.Y) {j l : p.Party} (hj : j ∈ C)
    (hl : l ∉ U.1) (signs : Signs b j) (φ : (c : Ring) → Option Key → Hid J C → J.Y.carrier c) :
    let u (c : Ring) := (J.Y.points c).phi (J.Y.base c) U.1 ((J.Y.points c).x l)
    (∀ c, IsUnit (u c)) ∧ ∀ z ∈ (run U w Q key g (m, 0) (handing l (prying j φ)) (State.first J C) b).support, z.1.1 = some fun c => φ c (some key) w * u c := by
  intro u
  refine ⟨fun c => Points.isUnit_phi (ok.ledger.fine.2.2 c).1 hl, fun z hz => ?_⟩
  obtain ⟨v, -, e⟩ := handing_ends (z := prying j φ) hj (fun h => hl (fine.sub h)) signs ⟨rfl, rfl⟩
    (fun c => by simp [prying, RobustTools.Claim.Ok, RobustTools.Claim.Plain, RobustTools.Claim.products, RobustTools.Claim.all]) (fun c => nofun)
    (by simp [Checks.depth, prying]) z hz
  exact e.trans (congrArg some (funext fun c => prying_points ..))
/-- **The premises of both controls are met** among 4 holders with one corrupt, under the scheme in which a signature is the text. -/
theorem both_veil_met : ∃ (p : Profile) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (J : X.Joint) (U : Sets p.Party p.f) (j l : p.Party),
    p.N = 4 ∧ p.f = 1 ∧ JointFits J {j} U Guessing.echo 64 ∧ l ∉ U.1 ∧ ∀ b : Keys J.Y, Signs b j := by
  obtain ⟨p, d, X, _, _, e, -, all⟩ := joint_met _ List.mem_cons_self
  simp only [Prod.mk.injEq] at e
  let j : p.Party := ⟨0, by omega⟩
  obtain ⟨U, J, fits⟩ := all Guessing.echo 64 {j} (by rw [card_singleton]; omega)
  obtain ⟨l, -, hl⟩ := exists_mem_notMem_of_card_lt_card (s := U.1) (t := univ) (by rw [U.2, card_univ, Fintype.card_fin]; omega)
  have good : Guessing.Binds J.Y.Γ ∧ ∀ k k' m, ∀ s ∈ (J.Y.Γ.sign k m).support, ∃ σ, s = some σ ∧ J.Y.Γ.checks k' m σ := fits.scheme ▸ (guess_met (J := J) (C := {j})).1
  exact ⟨p, X, ‹_›, ‹_›, J, U, j, l, e.1, e.2.1, fits, hl, fun b => good.2 _ _⟩

end RobustTables.Witness
