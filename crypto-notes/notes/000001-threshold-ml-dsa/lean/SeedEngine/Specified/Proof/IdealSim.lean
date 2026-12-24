import SeedEngine.Specified.Proof.IdealSimParts
/-! A step of the simulator reads its table only at the labels under the name and the digests of the view of its run. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Common Finset Function Classical Setting
open SeedEngine.Keyed.Proof (entries IsFix)
variable {G : Setting} [G.Chosen] {X : G.Profile}

/-- The state of the simulator with other tables. -/
abbrev retable (s : G.Sim) (k : Option (G.Program → G.Table)) : G.Sim := { s with known := k }

omit [G.Chosen] in
/-- A new view keeps the name and has one more reply. -/
theorem advance_leaves {Q : Type} {R : Q → Type} (ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)) (P : G.Program) (j : G.H)
    (v : G.View) (sent : G.Msg) (e : G.Str) :
    Common.Leaves (fun o => ∀ w, o = some w → w.rid = v.rid ∧ w.len = v.len + 1) (advance ask X P j v sent e) := by
  unfold advance
  dsimp only
  split
  · exact nofun
  split_ifs
  · exact nofun
  all_goals
    repeat' refine Keyed.Proof.Ends.seq _ fun _ => ?_
    refine Keyed.Proof.Ends.pure fun w hw => ?_
    split_ifs at hw
    cases hw
    exact ⟨rfl, by simp [View.len]⟩

section Steps
variable {s : G.Sim} {k : Option (G.Program → G.Table)} {L : G.Copy}
  (h : Alike L.view (s.table L.req.prog) ((retable s k).table L.req.prog))
include h

omit [G.Chosen] in
theorem sums_congr (T : G.Track) : s.sums L.req.prog T L.view = (retable s k).sums L.req.prog T L.view := by
  funext p
  simp only [Sim.sums, h.offset]

theorem sendsRound_congr (j : G.H) (n : ℕ) (T : G.Track) : sendsRound s j n L T = sendsRound (retable s k) j n L T := by
  unfold sendsRound
  dsimp only
  refine bind_congr fun las => ?_
  rw [h.offset' _ T las, h.packed _ T las, h.world T]

theorem sendsVerdict_congr (M : G.Matching) (j : G.H) (T : G.Track) (las : G.H → G.Lass) :
    sendsVerdict X M s j L T las = sendsVerdict X M (retable s k) j L T las := by
  simp only [sendsVerdict, h.generators, sums_congr h, h.offsetTo]
  rfl

theorem sends_congr (M : G.Matching) (j : G.H) (n : ℕ) (T : G.Track) :
    (fun r => (r.1, retable r.2 k)) <$> sends X M s j n L T = sends X M (retable s k) j n L T := by
  simp only [sends, sendsRound_congr h, sendsVerdict_congr h]
  split_ifs
  · simp only [map_bind, map_pure]; rfl
  · rfl
  · simp only [map_bind, map_pure]; rfl
  · simp only [map_bind, map_pure]; rfl
end Steps

omit [G.Chosen] in
theorem fails_congr {β : Type} (b : β) (s : G.Sim) (k : Option (G.Program → G.Table)) (i : G.H) (n : ℕ) :
    (fun r => (r.1, retable r.2 k)) <$> (b, ·) <$> fails s i n = (b, ·) <$> fails (retable s k) i n := rfl

variable {M : G.Program → G.Matching} {s : G.Sim} {k : Option (G.Program → G.Table)}

theorem started_congr {i : G.H} {n : ℕ} {x : G.Name} {rid : G.Dg}
    (h : ∀ y, X.parse x = some y → (s.table y.prog).join rid = ((retable s k).table y.prog).join rid) :
    (fun r => (r.1, retable r.2 k)) <$> simulator X M (.started i n x rid) s = simulator X M (.started i n x rid) (retable s k) := by
  simp only [simulator]
  cases e : X.parse x with
  | none => rfl
  | some y => simp only [h y e, map_bind, map_pure]; rfl

theorem join_congr {i : G.H} {n : ℕ} {y : G.Mac}
    (h : ∀ L, s.runs i n = .joining L → Alike L.view (s.table L.req.prog) ((retable s k).table L.req.prog)) :
    (fun r => (r.1, retable r.2 k)) <$> simulator X M (.join i n y) s = simulator X M (.join i n y) (retable s k) := by
  simp only [simulator]
  cases e : s.runs i n with
  | joining L =>
    dsimp only
    cases s.tracks L.view.rid with
    | none => rfl
    | some T =>
      simp only [(h L e).join]
      split_ifs
      · simp only [map_bind, sends_congr (h L e)]
      · rfl
  | _ => rfl

theorem verdict_congr {i : G.H} {n : ℕ} {y : G.Ver}
    (h : ∀ L, s.runs i n = .live L → Alike L.view (s.table L.req.prog) ((retable s k).table L.req.prog)) :
    (fun r => (r.1, retable r.2 k)) <$> simulator X M (.verdict i n y) s = simulator X M (.verdict i n y) (retable s k) := by
  simp only [simulator]
  cases e : s.runs i n with
  | live L =>
    dsimp only
    cases s.tracks L.view.rid with
    | none => rfl
    | some T =>
      dsimp only
      rw [(h L e).world T]
      simp only [(h L e).sound, (h L e).offsetTo, sums_congr (h L e), map_bind]
      refine congrArg _ (funext fun las => ?_)
      have e' : (retable s k).toward = s.toward := rfl
      rw [e']
      split_ifs <;> rfl
  | _ => rfl

/-- What follows the new view in the step for a reply. -/
def afterView (X : G.Profile) (M : G.Program → G.Matching) (s : G.Sim) (i : G.H) (n : ℕ) (L : G.Copy) (T : G.Track) :
    Option G.View → G.Acts (G.Sent × G.Sim)
  | none => (.stop, ·) <$> fails s i n
  | some v => do
    let T ← if i ∈ L.req.prog.preparers then
        follows L.req.prog v T >>= spoils (M L.req.prog) L.req.prog (s.table L.req.prog) v.rid
      else pure T
    sends X (M L.req.prog) s i n { L with view := v } T

theorem reply_eq {i : G.H} {n : ℕ} {e : G.Str} {L : G.Copy} {T : G.Track} (hL : s.runs i n = .live L)
    (hT : s.tracks L.view.rid = some T) (hl : L.view.len < L.req.prog.last) : simulator X M (.reply i n e) s =
      advance (fun c => call (Adv.hash c)) X L.req.prog i L.view L.sent e >>= afterView X M s i n L T := by
  simp only [simulator, hL, hT, if_pos hl]
  refine congrArg _ (funext fun o => ?_)
  cases o <;> rfl

theorem afterView_congr {i : G.H} {n : ℕ} {L : G.Copy} {T : G.Track} {o : Option G.View}
    (h : ∀ v, o = some v → Alike v (s.table L.req.prog) ((retable s k).table L.req.prog)) :
    (fun r => (r.1, retable r.2 k)) <$> afterView X M s i n L T o = afterView X M (retable s k) i n L T o := by
  cases o with
  | none => rfl
  | some v =>
    have e := fun T => sends_congr (X := X) (L := { L with view := v }) (h v rfl) (M L.req.prog) i n T
    simp only [afterView, (h v rfl).spoils]
    split_ifs
    · simp only [map_bind, e]
    · simp only [map_bind, e]

theorem reply_congr {i : G.H} {n : ℕ} {e : G.Str} (h : ∀ L, s.runs i n = .live L → ∀ v : G.View, v.rid = L.view.rid →
    Alike v (s.table L.req.prog) ((retable s k).table L.req.prog)) :
    (fun r => (r.1, retable r.2 k)) <$> simulator X M (.reply i n e) s = simulator X M (.reply i n e) (retable s k) := by
  cases hL : s.runs i n with
  | live L =>
    cases hT : s.tracks L.view.rid with
    | none => simp only [simulator, hL, hT]; rfl
    | some T =>
      by_cases hl : L.view.len < L.req.prog.last
      · rw [reply_eq hL hT hl, reply_eq (s := retable s k) hL hT hl, map_bind]
        exact Keyed.Proof.Ends.congr (advance_leaves ..) fun o ho => afterView_congr fun v hv => h L hL v (ho v hv).1
      · simp only [simulator, hL, hT, if_neg hl]; rfl
  | _ => simp only [simulator, hL]; rfl

theorem aside_congr {i : G.H} {n : ℕ} {p : G.Place} {y} :
    (fun r => (r.1, retable r.2 k)) <$> simulator X M (.aside i n p y) s = simulator X M (.aside i n p y) (retable s k) := by
  simp only [simulator]
  cases s.runs i n with
  | live L => dsimp only; split_ifs <;> rfl
  | _ => rfl

omit [G.Chosen] in
theorem acts_map {α β : Type} (f : α → β) (p : G.Acts α) : f <$> acts p = acts (f <$> p) := (via_map ..).symm

/-- The name in the view of the run that a call moves. -/
def viewName (s : G.Sim) : G.Call → Option G.Dg
  | .join i n .. | .reply i n .. | .verdict i n _ =>
    match s.runs i n with
    | .joining L | .live L => some L.view.rid
    | _ => none
  | _ => none

/-- **A step of the simulator reads seeds under the name of its run only.** -/
theorem front_local {c : G.Call} (hc : ¬ IsFix c) (s : G.Sim) (k k' : Option (G.Program → G.Table))
    (h : ∀ P u, (∀ n U, u = .seed n U → viewName s c = some n) →
      entries (k.getD (Classical.arbitrary _) P) u = entries (k'.getD (Classical.arbitrary _) P) u) :
    (fun r => (r.1, { r.2 with known := k' })) <$> front X M c { s with known := k } = front X M c { s with known := k' } := by
  have near (P : G.Program) (v : G.View) (e : viewName s c = some v.rid) :
      Alike v ((retable s k).table P) ((retable (retable s k) k').table P) := fun u hu => h P u fun n U a => by
    subst a
    exact e.trans (congrArg some (Eq.symm hu))
  cases c with
  | fix k => exact absurd ⟨k, rfl⟩ hc
  | start i x priv =>
    simp only [front, map_bind]
    refine congrArg _ (funext fun a => ?_)
    rcases a with _ | ⟨rid, n⟩
    · rfl
    · have e := started_congr (X := X) (M := M) (s := retable s k) (k := k') (i := i) (n := n) (x := x) (rid := rid) fun y _ =>
        funext₂ fun j l => h y.prog (.join rid j l) nofun
      simp only [← e, ← acts_map, Functor.map_map]
  | join i n y entry =>
    simp only [front, map_bind, acts_map]
    rw [join_congr (s := retable s k) fun L e => near _ _ (by simp only [viewName]; rw [show s.runs i n = _ from e])]
  | reply i n y entry =>
    simp only [front, map_bind, acts_map]
    rw [reply_congr (s := retable s k) fun L e v hv => near _ _ (by simp only [viewName]; rw [show s.runs i n = _ from e, hv])]
  | verdict i n y =>
    simp only [front, acts_map]
    rw [verdict_congr (s := retable s k) fun L e => near _ _ (by simp only [viewName]; rw [show s.runs i n = _ from e])]
  | aside i n p y =>
    simp only [front, acts_map]
    rw [aside_congr (s := retable s k)]
  | _ => rfl

end SeedEngine.Specified.Proof
