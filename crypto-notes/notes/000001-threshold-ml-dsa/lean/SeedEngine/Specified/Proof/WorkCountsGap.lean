import SeedEngine.Specified.Proof.WorkCountsReads
/-! A step of the simulator evaluates the free function for gaps at one point at most. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Common Finset Function Classical Setting
variable {G : Setting} [G.Chosen]

variable (G) in
/-- The points at which gaps are asked. -/
abbrev GapAt := G.Program × (G.Sets → Option G.Stream) × G.Vals × G.Replies × G.Replies

/-- The matching with the gaps of a table. -/
abbrev gapped (M : G.Matching) (P : G.Program) (t : GapAt G → G.PerTie) : G.Matching :=
  { M with gap := fun a b c d => t (P, a, b, c, d) }

/-- The point that a track asks on a view. -/
def gapPoint (T : G.Track) (P : G.Program) (t : G.Table) (v : G.View) (sums : G.Replies) : GapAt G :=
  (P, known (t.src v.rid), P.open' T.vals, P.replies v.seen, fun p =>
    match P.role p with
    | .kept .. | .opened .. => T.value (.prog p)
    | .sum _ _ _ cut _ => if cut = id then sums p else 0
    | _ => 0)

variable (T : G.Track) (M : G.Matching) (P : G.Program) (tab : G.Table) (v : G.View) (sums : G.Replies) (t : GapAt G → G.PerTie)

theorem gaps_point : T.gaps (gapped M P t) P tab v sums = T.gaps (gapped M P fun _ => t (gapPoint T P tab v sums)) P tab v sums := by
  unfold Track.gaps
  split <;> rfl

theorem delta_point : T.delta (gapped M P t) P tab v sums = T.delta (gapped M P fun _ => t (gapPoint T P tab v sums)) P tab v sums := by
  funext k
  rw [Track.delta, Track.delta, gaps_point]

theorem generators_point : T.generators (gapped M P t) P tab v sums =
    T.generators (gapped M P fun _ => t (gapPoint T P tab v sums)) P tab v sums := by
  funext c i
  rcases i with _ | _ | s
  · cases c <;> simp only [Track.generators]
    rw [delta_point]
  · rfl
  · rfl

theorem sound_point : T.Sound (gapped M P t) P tab v sums = T.Sound (gapped M P fun _ => t (gapPoint T P tab v sums)) P tab v sums := by
  rw [Track.Sound, Track.Sound, gaps_point, delta_point]

theorem sends_gap (X : G.Profile) (s : G.Sim) (j : G.H) (n : ℕ) (L : G.Copy) :
    Reads (V := fun _ : GapAt G => G.PerTie) 1 fun t => sends X (gapped M L.req.prog t) s j n L T := by
  refine reads_congr (reads_one (gapPoint T L.req.prog (s.table L.req.prog) L.view (s.sums L.req.prog T L.view))
    fun y => sends X (gapped M L.req.prog fun _ => y) s j n L T) fun t => ?_
  simp only [sends, sendsVerdict]
  rw [generators_point]

theorem gapOnce : GapOnce := fun G _ X M c s => by
  have side {α : Type} {n : ℕ} {p : (GapAt G → G.PerTie) → G.Acts α} (h : Reads (V := fun _ : GapAt G => G.PerTie) n p) :
      Reads (V := fun _ : GapAt G => G.PerTie) n fun t => acts (p t) := reads_via h _
  cases c with
  | join i n y entry =>
    refine reads_seq _ fun _ => side ?_
    simp only [Setting.simulator]
    split
    · split
      exacts [reads_ite (reads_seq _ fun _ => sends_gap ..) (reads_const _), reads_const _]
    · exact reads_const _
  | reply i n e entry =>
    refine reads_seq _ fun _ => side ?_
    simp only [Setting.simulator]
    split
    · split
      · refine reads_ite (reads_seq _ fun a => ?_) (reads_const _)
        cases a
        · exact reads_const _
        · next L _ _ T _ v =>
          exact reads_ite (reads_seq (follows L.req.prog v T >>= spoils (M L.req.prog) L.req.prog (s.table L.req.prog) v.rid)
            fun T => sends_gap T (M L.req.prog) X s i n { L with view := v }) (sends_gap T (M L.req.prog) X s i n { L with view := v })
      · exact reads_const _
    · exact reads_const _
  | verdict i n y =>
    refine side ?_
    cases e : s.runs i n with
    | live L =>
      cases e' : s.tracks L.view.rid with
      | some T =>
        refine reads_congr (reads_one (gapPoint T L.req.prog (s.table L.req.prog) L.view (s.sums L.req.prog T L.view))
          fun a => Setting.simulator X (fun P => gapped (M P) P fun _ => a) (.verdict i n y) s) fun t => ?_
        simp only [Setting.simulator, e, e']
        rw [sound_point]
      | none => simp only [Setting.simulator, e, e']; exact reads_const _
    | _ => simp only [Setting.simulator, e]; exact reads_const _
  | _ => exact reads_const (front X M _ s)

end SeedEngine.Specified.Proof
