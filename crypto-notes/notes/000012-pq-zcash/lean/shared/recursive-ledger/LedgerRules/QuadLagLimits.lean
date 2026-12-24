import LedgerRules.ChildEndBytes
import LedgerRules.ChildCompleteness
import LedgerRules.QuadEpochLag
import LedgerRules.QuadSlotGames
import LedgerRules.SafeBytes
import LedgerRules.LiveAny
set_option linter.deprecated false
/-! lag_build, last_prev, run_complete, readsQuad, and the limits closed_bytes, not_split. -/
namespace LedgerRules.ChainCircuits
open Safe PrunedWindows ChildWeights
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {cv d m K}
/-- a constant schedule is the plain run: lag_once covers hQuad_once when two = false -/
theorem runL_const (l) {vs s} : RunL o P (fun _ => l) cv d m K vs s ↔ Run o {P with lag := l} (hQuad {P with lag := l} false cv d m K) vs s :=
  ⟨fun r => by induction r with | nil => exact .nil | snoc _ f e ih => exact .snoc ih f e,
   fun r => Run.rec (o := o) (P := {P with lag := l}) (Hs := hQuad {P with lag := l} false cv d m K) (motive := fun vs s _ => RunL o P (fun _ => l) cv d m K vs s) .nil (fun _ f e ih => .snoc ih f e) r⟩
/-- the builder's rows check across a change of lag -/
theorem lag_build {lg} (hP : P.Ok) (h0 : P.lag = 0) (hg : ∀ j, lg j + 1 < P.E) {vs s ps rows} (r : RunL o P lg cv d m K vs s)
    (hm : P.C ≤ m) (hw : P.dH - P.lgE ≤ 24) (l : ps.length = P.C) (h : ∀ v ∈ vs, v.pairs.length ≤ wideQuad P false d)
    (e : buildQuad o P false cv d m K (setOf P false vs) ((P.lagAt lg vs.length).x vs.length) ps = some rows) :
    HistOk o P (hQuad P false cv d m K) s ((P.lagAt lg vs.length).x vs.length) ps rows := by
  obtain ⟨w, r, _, j⟩ := runL o hP h0 hg r
  have i := PrunedWindows.run_inv o false hP r
  have xn : (P.lagAt lg vs.length).x vs.length ≤ P.x vs.length := Nat.div_le_div_right (by omega)
  have e' : buildQuad o P false cv d m K (setOf P false vs) ((P.lagAt lg vs.length).x vs.length - false.toNat) ps = some rows := e
  have := buildQuad_ok o false cv d m hP (file_fits o hP i h) (Nat.le_trans xn (Nat.le_trans (Nat.le_of_lt (x_lt hP i.len))
    (Nat.pow_le_pow_right (by omega) hw))) l hm e'
  have c : s.2.cur.getD (zero o) = chQuad o false (setOf P false vs) ((P.lagAt lg vs.length).x vs.length - false.toNat) := j.cur
  rw [← c] at this; exact this
end
/-- R + 1 is needed: the last row's prev is 0 -/
theorem last_prev {L : ChildWeights.Tab} (H : L.Holds) {i} (h : i + 1 = L.R) : ChildWeights.w4 (L.T i) 256 = .z := by
  rw [f_prev H (by omega)]; simp [ChildWeights.w4, ChildWeights.Tab.nx, h]; rfl
/-- completeness on a run: start, Run, blocks within room, builder answers at R => table of R + 1 rows, duties, bits -/
theorem run_complete {P : Par} (net chid pk Kp nonce R R') (hP : P.Ok) (two) (st : (hQuad P two true 13 8 R').start = true) {vs s ps rows}
    (r : Run (opsQuadK net chid pk Kp) P (hQuad P two true 13 8 R') vs s) (h : ∀ v ∈ vs, v.pairs.length ≤ P.room) (l : ps.length = P.C)
    (e : (hQuad P two true 13 8 R).build (opsQuadK net chid pk Kp) vs ps = some rows) :
    let o := opsQuadK net chid pk Kp; let n := P.x vs.length - two.toNat
    let L := mkTab o two (setOf P two vs) pk Kp nonce (R+1) n ps
    L.Holds ∧ L.stSum L.R = L.beK 8 ∧ ChildWeights.w4 L.X 0 = (hQuad P two true 13 8 R').root o s ∧
      ∀ y ∈ ps.zipIdx, ChildWeights.Duty L o ((hQuad P two true 13 8 R').root o s) n (y.1, if owesQuad n y.1 then some y.2 else none) := by
  intro o n L
  obtain ⟨hl, hm, hw, hr⟩ := hQuad_start st
  obtain ⟨w, r', _, j⟩ := runQuad_hist o hP hl r
  have i := PrunedWindows.run_inv o two hP r'
  have xl : P.x vs.length ≤ 2^24 := Nat.le_trans (Nat.le_of_lt (x_lt hP i.len)) (Nat.pow_le_pow_right (by omega) hw)
  have c := child_complete (P := P) (nonce := nonce) (opsQuad_wired net chid pk Kp) (file_fits (d := 13) o hP i fun v m => Nat.le_trans (h v m) hr)
    (n := n) (by omega) (by omega) e
  have rt : (hQuad P two true 13 8 R').root o s = chQuad o two (setOf P two vs) n := j.cur
  rw [rt]
  refine ⟨c.1, ?_, rfl, c.2⟩
  rw [beK_eq (fun j _ => ?_) 8 (by omega)]; exact c.1.sum
  show portX .. = 0 ∨ portX .. = 1
  rw [portX, if_neg (by omega), if_neg (by omega)]; dsimp only
  rw [if_neg (by omega), if_neg (by omega), bU]; split <;> simp
/-- the four duties assemble on bytes at the default dials -/
def PL : Par := { dI := 25, lag := 512, L := 0 }
theorem PL_ok : PL.Ok := ⟨fun _ => rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem dutiesQuad (net chid pk Kp) : Duties (hQuad_law (two := false) (cv := true) (opsQuadK net chid pk Kp) PL_ok nofun 13 8 4096 (opsQuad_ord ..) (opsQuad_num _ _ _ _) (opsQuad_split _ _ _ _ PL_ok) (by decide) (by decide))
    fun mk w => nfAt (opsQuadK net chid pk Kp) PL mk w ≠ zero (opsQuadK net chid pk Kp) ∧ nfAt (opsQuadK net chid pk Kp) PL mk w ≠ oneQuad (val (opsQuadK net chid pk Kp)) :=
  ⟨hQuad_declA _ _ _ _ _ _ _ (opsQuad_ends _ _ _ _) (by decide) fun _ _ h => h, hQuad_prune _ _ _ _ _ _ _ (by decide), hQuad_pub .., hQuad_sync PL_ok (opsQuad_ord ..) nofun (opsQuad_split _ _ _ _ PL_ok) (by decide)⟩
/-- Reads for the file hash -/
theorem readsQuad (net chid pk Kp) : Safe.Reads (opsQuadK net chid pk Kp) net chid Kp (fun c => lanesQuad pk c.1 c.2) (fun c => WfQuad c.1 c.2) :=
  ⟨opsQuad_num _ _ _ _, fun t xs h => by rw [opsQuad_other _ _ _ _ (by unfold ledgerTag at h; omega)]; rfl,
   fun ⟨t, xs⟩ m => by cases m <;> simp [opsQuadK], fun _ _ a b e => have := lanesQuad_inj pk a b e; Prod.ext this.1 this.2⟩
/-- on bytes every closed Q is everything; on free terms Split fails at cv = true -/
theorem closed_bytes {net chid pk Kp Q} (c : Closed (opsQuadK net chid pk Kp) Q) (x : W4) : Q x := by
  have := c.num x.toNat; rwa [show (opsQuadK net chid pk Kp).num x.toNat = x from num_toNat net chid x] at this
theorem not_split (lt) : ¬ Split (symOps lt) PL true := fun h => by
  have := h .nil 0; simp [finOf, nfOf, val, symOps, PL, DomainTagNumber.fin, DomainTagNumber.nf] at this
theorem dutiesD {W} [DecidableEq W] {o : Ops W} {P two cv d m R} (hP : P.Ok) (hl ho hn sp hm hw) (e : Ends o) (hr : P.room ≤ wideQuad P two d) (N : Slot o P (hQuad P two cv d m R))
    {D} (nc : NC o.H (zero o) D) (h1 : ∀ c ∈ D, o.H c.1 c.2 ≠ oneQuad (val o)) (a : P.lgE + 1 < P.dH) (b : P.lgE + P.dI ≤ 2 * P.dH) :
    Duties (hQuad_law (two := two) (cv := cv) o hP hl d m R ho hn sp hm hw) (nfIn N D) :=
  ⟨hQuad_declD hP hl ho hn sp hm hw e hr N.toSound nc h1, hQuad_prune _ _ _ _ _ _ _ a, hQuad_pub .., hQuad_sync hP ho hl sp b⟩
/-- the environment hypotheses have a byte instance -/
def Eb (o : Ops W4) : Env W4 := { seed := fun p => ⟨.ofNat p, 1, 0, 0⟩, coin := fun t i => ⟨.ofNat i, .ofNat t, 2, 0⟩, memo := fun t i => ⟨.ofNat i, .ofNat t, 3, 0⟩, nseed := fun k => ⟨.ofNat k, 4, 0, 0⟩, accts := [(0, 0), (1, 0)], roles := [], knows := fun _ _ => true, lt := o.lt, pub := fun x => o.H 0 [x] }
theorem envQuad (net chid pk Kp) : let o := opsQuadK net chid pk Kp; EnvOk o (Eb o) ∧ ChainCircuits.Knows o (Eb o) (fun _ => True) ∧ IdxInj o (Eb o) :=
  ⟨⟨opsQuad_num _ _ _ _, ⟨lt_irr net chid, lt_tr net chid, fun a b => (Decidable.em (a = b)).imp id (lt_tot net chid a b)⟩, rfl, rfl, by simp [SeedInj, Eb], fun t i j a b e => by
    have := congrArg (·.a.toNat) e; simp [Eb] at this; omega⟩, knows_top fun _ _ => rfl, by simp [IdxInj, Eb]⟩
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.runL_const
#print axioms LedgerRules.ChainCircuits.lag_build
#print axioms LedgerRules.ChainCircuits.last_prev
#print axioms LedgerRules.ChainCircuits.run_complete
#print axioms LedgerRules.ChainCircuits.dutiesQuad
#print axioms LedgerRules.ChainCircuits.readsQuad
#print axioms LedgerRules.ChainCircuits.closed_bytes
#print axioms LedgerRules.ChainCircuits.not_split
#print axioms LedgerRules.ChainCircuits.dutiesD

#print axioms LedgerRules.ChainCircuits.envQuad
