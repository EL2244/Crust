import RobustTools.Proof.BatchFromTools
/-! The layer over the simulator of the wider engine is the simulator of batches. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching}

abbrev Hi (E : Extra G) := Prog (Plus G ⊕ E.Hash) (Two Plus.Ans fun _ => G.Dg)
abbrev Lo (E : Extra G) := Prog (G.Both ⊕ E.Hash) (Two (Both.Ans G) fun _ => G.Dg)
def hi (c : Plus G) : Hi E c.Ans := call (R := Two Plus.Ans fun _ : E.Hash => G.Dg) (.inl c)
def lo (c : G.Both) : Lo E (Both.Ans G c) := call (R := Two (Both.Ans G) fun _ : E.Hash => G.Dg) (.inl c)
variable (E X M) in
/-- The simulator of the wider engine, beside the hashes of tallies and locks. -/
def lowerSim : (c : Plus G ⊕ E.Hash) → G.Sim × Aux G → Lo E (Two Plus.Ans (fun _ => G.Dg) c × G.Sim × Aux G)
  | .inl c, x => (plusFront E.entry X M c x).via lo
  | .inr z, x => (·, x) <$> call (R := Two (Both.Ans G) fun _ : E.Hash => G.Dg) (.inr z)
theorem serve_hi (c : Plus G) (x) : (hi c).serve (lowerSim E X M) x = (plusFront E.entry X M c x).via lo := serve_call ..
theorem serve_hash (z : G.Hash) (x) : (hi (.hash z)).serve (lowerSim E X M) x = (·, x) <$> lo (E := E) (.inr (.hash z)) := by
  refine (serve_hi (.hash z) x).trans ?_
  simp only [plusFront, via_map, via_call]
theorem acts_lo {α : Type} (p : G.Acts α) : (acts p).via (lo (E := E)) = p.via fun c => lo (.inr c) := by
  simp only [acts, via_via, via_call]

/-- The state of the layer behind a state of the simulator of batches. -/
def down (s : E.Sim) : E.Sim :=
  { s with
    base := { (Sim₀ : G.Sim) with known := s.base.known, runs := s.base.runs }
    world := fun rid => (s.world rid).map fun w => (w.1, w.2.1, thin rid w.2.2.car w.2.2.vals) }
/-- The spoiled names are those with drawn streams, and a view with a true verdict is good. -/
def Marked (a : Aux G) (s : E.Sim) : Prop := (∀ n, a.spoiled n ↔ s.world n ≠ none) ∧ ∀ n v, s.verdict n = some (v, True) → a.good v
def Rel (t : Lay E) (x : G.Sim × Aux G) (s : E.Sim) : Prop := t = (down s, False) ∧ x.1 = s.base ∧ Marked x.2 s
/-- The same, before the look. -/
def Pre (t : E.Sim) (x : G.Sim × Aux G) (s : E.Sim) : Prop :=
  { t with base := { t.base with runs := s.base.runs } } = down s ∧ x.1 = s.base ∧ Marked x.2 s

theorem par_done {α : Type} {p : Hi E (α × E.Sim)} {x} {q : Lo E (α × E.Sim)}
    (h : Par (fun a b => a.1.1 = b.1 ∧ Pre a.1.2 a.2 b.2) (p.serve (lowerSim E X M) x) q) :
    Both₂ (lowerSim E X M) Rel (do let r ← p; (r.1, ·) <$> fresh hi (r.2, False)) x q := by
  simp only [Both₂, serve_seq]
  refine h.left fun ⟨⟨a, t⟩, σ, u⟩ ⟨b, s⟩ ⟨e, e₁, e₂, e₃⟩ => ?_
  simp only [fresh, serve_map, serve_seq, serve_hi, plusFront, via_pure, pure_bind, serve_pure, map_pure]
  obtain rfl : σ = s.base := e₂
  exact .pure ⟨e, Prod.ext e₁ (or_self False), rfl, e₃⟩

theorem Pre.still {s : E.Sim} {a} (m : Marked a s) : Pre (down s) (s.base, a) s := ⟨rfl, rfl, m⟩
theorem Pre.base {s : E.Sim} {a} (m : Marked a s) {b : G.Sim} (k : b.known = s.base.known) : Pre (down s) (b, a) { s with base := b } :=
  ⟨by simp only [down, k], rfl, m⟩

/-! ## What the simulator of the engine keeps -/

/-- The known streams stay, and a run that has sent a round holds the request. -/
def Stays (s : G.Sim) (i : G.H) (n : ℕ) (y : G.Request) (r : G.Sent × G.Sim) : Prop :=
  r.2.known = s.known ∧ ∀ m c, r.1 = .round m → r.2.runs i n = .live c → c.req = y
theorem stays_sends (N : G.Matching) (s : G.Sim) (i n) (L : G.Copy) (T : G.Track) : Leaves (Stays s i n L.req) (sends X N s i n L T) := by
  have live {m m' : G.Msg} {c} (e : Setting.put s.runs i n (.live { L with sent := m' }) i n = .live c) : c.req = L.req := by
    rw [Plain.put_self] at e; cases e; rfl
  unfold sends
  dsimp only
  split
  · split
    · exact Ends.seq _ fun _ => Ends.pure ⟨rfl, fun m _ _ e => live (m := m) e⟩
    · exact Ends.pure ⟨rfl, fun m _ _ e => live (m := m) e⟩
  · exact Ends.seq _ fun _ => Ends.seq _ fun _ => Ends.seq _ fun _ => Ends.pure ⟨rfl, nofun⟩
theorem stays_join {s : G.Sim} {i n c} (e : s.runs i n = .joining c) (y) : Leaves (Stays s i n c.req) (Setting.simulator X M (.join i n y) s) := by
  simp only [Setting.simulator, e]
  split
  · split
    · exact Ends.seq _ fun _ => stays_sends ..
    · exact Ends.map' (P := fun r => r.known = s.known) (Ends.map _ fun _ => rfl) fun _ h => ⟨h, nofun⟩
  · exact ⟨rfl, nofun⟩
theorem stays_takes (s : G.Sim) (i n c e) : Leaves (Stays s i n c.req) (takes X M s i n c e) := by
  unfold takes
  dsimp only
  split
  · split
    · refine Ends.seq _ fun o => ?_
      cases o with
      | none => exact ⟨rfl, nofun⟩
      | some v => dsimp only; split <;> exact Ends.seq _ fun T => stays_sends _ s i n { c with view := v } T
    · exact ⟨rfl, nofun⟩
  · exact ⟨rfl, nofun⟩
theorem known_started (s : G.Sim) (i n x rid) : Leaves (·.2.known = s.known) (Setting.simulator X M (.started i n x rid) s) := by
  simp only [Setting.simulator]
  split
  · exact rfl
  · exact Ends.seq _ fun _ => rfl
theorem known_verdict (s : G.Sim) (i n y) : Leaves (·.2.known = s.known) (Setting.simulator X M (.verdict i n y) s) := by
  simp only [Setting.simulator]
  split
  · split
    · refine Ends.seq _ fun _ => ?_
      split
      · exact Ends.seq _ fun _ => rfl
      · exact Ends.map' (P := fun r => r.known = s.known) (Ends.map _ fun _ => rfl) fun _ h => h
    · exact rfl
  · exact rfl

/-! ## The points of the chosen set suffice -/

theorem rebuilt_thin (rid : G.Dg) (T : G.Track) : rebuilt (thin rid T.car T.vals) = rebuilt T := by
  funext car j c x
  simp only [rebuilt, thin, SeedEngine.Points.fill]
  congr 1
  funext k a
  congr 2
  funext b
  exact congrArg _ (sum_congr rfl fun l hl => by rw [if_pos hl])
theorem offset_thin (ok : G.Ok) (s : E.Sim) (rid : G.Dg) (T : G.Track) (b P v) :
    (down s).offset X (thin rid T.car T.vals) b P v = s.offset X T b P v :=
  congrArg Neg.neg (sum_congr rfl fun l hl => by simp only [Track.world, thin, if_pos (ok.within (mem_inter.1 hl).2)]; rfl)
theorem table_down (s : E.Sim) : (down s).table = s.table := by
  funext P rid
  simp only [Extra.Sim.table, down, Option.map_map]
  rfl
theorem world_down {s : E.Sim} {rid} : (down s).world rid = none ↔ s.world rid = none := by simp [down]
theorem unveils_down (ok : G.Ok) (m u) (s : E.Sim) : unveils X m u (down s) = unveils X m u s := by
  unfold unveils
  refine congrArg (fun p => (s.shown u.view.rid).elim (given (unif E.tallies.Blinds) p) .pure) (funext fun β => ?_)
  refine propext (forall₂_congr fun v b => ⟨fun h w y e e' => ?_, fun h w y e e' => ?_⟩)
  · have := h (w.1, w.2.1, thin v.rid w.2.2.car w.2.2.vals) y e (by simp only [down, e', Option.map_some])
    simp only [offset_thin ok] at this
    exact this
  · obtain ⟨w', e'', rfl⟩ := Option.map_eq_some_iff.1 e'
    simp only [offset_thin ok]
    exact h w' y e e''

end RobustTools.Proof.Batch
