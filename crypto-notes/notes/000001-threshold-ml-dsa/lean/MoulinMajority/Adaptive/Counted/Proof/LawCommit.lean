import MoulinMajority.Adaptive.Counted.Proof.LawLate
import MoulinMajority.Adaptive.Proof.LightCommit
import MoulinMajority.Adaptive.Proof.SaneNamed
/-! # Notes against the book: the commit point -/
noncomputable section
namespace MoulinMajority.Adaptive.Stored
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {α β σ : Type} {T : List (SessionId G × Table G)} {C : List (SessionId G × (Party G → OutputShares))} {n : Notes G} {b : Book G}
  {F : Finset (Party G)} {w : World G} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G} {l : List (Party G × Task G)}

section
variable {P : Notes G → Book G → Prop} {P' : α × σ → Notes G → Book G → Prop} {P'' : β × σ → Notes G → Book G → Prop}
  {p : StateT σ (Sims G) α} {q : StateT σ (Over G) α} {s : σ}
theorem Mirrors.seq {f : α → StateT σ (Sims G) β} {g : α → StateT σ (Over G) β} (h : Mirrors P (p s) (q s) P')
    (u : ∀ r, Mirrors (P' r) (f r.1 r.2) (g r.1 r.2) P'') : Mirrors P ((p >>= f) s) ((q >>= g) s) P'' := h.bind u
theorem Mirrors.over (f : α → β) (h : Mirrors P (p s) (q s) fun r => P'' (f r.1, r.2)) : Mirrors P ((f <$> p) s) ((f <$> q) s) P'' :=
  h.bind fun _ => .pure fun _ _ => id
end

theorem par_opening (k : ℕ) (ω : Coins G) : letI := Bad.of F
    Par (fun y y' => y' = { y with k := 0 } ∧ y.k = k ∧ y.crew = a.transcript.task.parties)
      (Sim.opening (w.frozen F F) a κ k ω) (Sim.opening w a κ 0 { ω with T := 0 }) := by
  let _ := Bad.of F
  have one {γ : Type} (j) (z : γ) (f : PartyState G → γ) : ((w.frozen F F).peerRun a.transcript j).elim z (fun b => f ((w.frozen F F).own b)) =
      (w.peerRun a.transcript j).elim z fun b => f (w.own b) := by
    rw [frozen_mate]
    cases w.peerRun a.transcript j with
    | none => rfl
    | some b => exact congrArg f (frozen_own subset_rfl)
  have tot : (w.frozen F F).secrets a κ = w.secrets a κ := by funext x; simp only [World.secrets, fun j => one j 0 (κ.out j)]
  have others : (w.frozen F F).otherDithers a.transcript = w.otherDithers a.transcript := by
    funext h c
    exact sum_congr rfl fun j _ => one j 0 (·.dither c)
  have held (h) : ((w.frozen F F).peerRun a.transcript h).elim ⟨0, 0, 0⟩ (w.frozen F F).own = (w.peerRun a.transcript h).elim ⟨0, 0, 0⟩ w.own :=
    one h _ id
  unfold Sim.opening
  dsimp only
  rw [tot, others, show (w.frozen F F).committed = w.committed from rfl]
  split
  · rw [held]
    split
    · exact .then _ fun _ => .then _ fun _ => .then _ fun _ => .then _ fun _ => .then _ fun _ => .ret ⟨rfl, rfl, rfl⟩
    · exact .then _ fun _ => .ret ⟨rfl, rfl, rfl⟩
    · exact .ret ⟨rfl, rfl, rfl⟩
  · exact .ret ⟨rfl, rfl, rfl⟩
theorem Fits.mark (h : Fits T C n b) {y : Moved G} (e : (names T)[y.k]? = some I) (u : y.crew = I.1.parties) (v) :
    Fits T (C ++ [(I, v)]) { n with moved := n.moved ++ [y] } { b with marks := update b.marks C.length (some { y with k := 0 }) } := by
  refine ⟨h.nodup, h.count, h.coins, fun i => ?_, by simp [h.passed], fun no J x p q => ?_⟩
  · rw [← h.passed]
    rcases lt_trichotomy i n.moved.length with q | rfl | q
    · simp only [update_of_ne q.ne, h.marks, List.getElem?_append_left q]
    · simp only [update_self, List.getElem?_concat_length, Option.map_some]
    · simp only [update_of_ne q.ne', h.marks]
      rw [List.getElem?_eq_none q.le, List.getElem?_eq_none (by simpa using q)]
  rcases lt_or_ge no C.length with x | x
  · exact h.moved no J _ ((List.getElem?_append_left x).symm.trans p) ((List.getElem?_append_left (h.passed ▸ x)).symm.trans q)
  · obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? ((List.getElem?_append_right x).symm.trans p))
    obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? ((List.getElem?_append_right (h.passed ▸ x : n.moved.length ≤ no)).symm.trans q))
    exact ⟨e, u⟩
/-- The draws of a session with streams, in the notes and in the book. -/
theorem Fits.drawn (h : Fits w.tables C n b) {d : Transcript G} (e : d.sid = some I) (m : I ∈ names w.tables) :
    ∃ k ω, w.index d = some k ∧ (names w.tables)[k]? = some I ∧ n.coins[k]? = some ω ∧ b.coins.lookup I = some { ω with T := 0 } :=
  let ⟨k, x, y⟩ := Light.index_of e m; let ⟨ω, u, v, _⟩ := h.coins k I y; ⟨k, ω, x, y, u, v⟩
theorem mirrors_first (e : a.transcript.sid = some I) (m : I ∈ names w.tables) (s : State G) : letI := Bad.of F
    Mirrors (Fits w.tables w.committed) ((Sim.modeAt F F).firstCommit w a κ s) ((around I).firstCommit w a κ s)
      fun r => Fits w.tables (w.committed ++ [(I, r.1)]) := fun n b h => by
  obtain ⟨k, ω, x, y, u, v⟩ := h.drawn e m
  simp only [Sim.modeAt, around, opening, x, u, Option.bind_some, Option.map_some, Option.elim_some, serve_seq, serve_call, Book.answer,
    pure_bind, v, serve_up, serve_pure, ← bind_pure_comp, LawfulMonad.bind_assoc]
  refine (par_opening k ω).bind ?_
  rintro z _ ⟨rfl, rfl, r⟩
  exact .ret ⟨rfl, h.mark y (r.trans (by rw [Light.rid_task e])) _⟩
theorem mirrors_entry {e : Entry G} {v} (q : C[e.runNo]? = some (I, v)) (s : State G) : letI := Bad.of F
    Mirrors (Fits T C) ((Sim.modeAt F F).enter e s) ((around I).enter e s) fun _ => Fits T C := fun n b h => by
  let _ := Bad.of F
  obtain ⟨y, hy⟩ : ∃ y, n.moved[e.runNo]? = some y := ⟨_, List.getElem?_eq_getElem (h.passed ▸ (List.getElem?_eq_some_iff.1 q).1)⟩
  obtain ⟨x, crew⟩ := h.moved _ _ y q hy
  obtain ⟨ω, u, u', -⟩ := h.coins _ _ x
  simp only [Sim.modeAt, around, adding, serve_seq, serve_call, Book.answer, pure_bind, h.marks, hy, u, u', Option.map_some, Option.bind_some,
    Option.getD_some, serve_pure, ← crew]
  exact mirrors_enter F _ s n b h

/-- The book fits the notes at w, and l lists the runs that have begun, whose tasks pass the tests. -/
def Stays (l : List (Party G × Task G)) (w : World G) (n : Notes G) (b : Book G) : Prop :=
  Fits w.tables w.committed n b ∧ w.runs.map (fun a => (a.party, a.transcript.task)) = l ∧ ∀ y ∈ l, y.2.Ok
theorem Mirrors.stays {p : Sims G α} {q : Over G α} {w' : α → World G}
    (h : Mirrors (Fits w.tables w.committed) p q fun r => Fits (w' r).tables (w' r).committed) (e : ∀ r, (w' r).runs = w.runs) :
    Mirrors (Stays l w) p q fun r => Stays l (w' r) := fun n b u => by
  rw [← bind_pure (p n), ← bind_pure (q.serve _ b)]
  exact (h n b u.1).bind fun x y r => .ret ⟨r.1, r.2, e x.1 ▸ u.2⟩
theorem mirrors_commit (e : a.transcript.sid = some I) (m : I ∈ names w.tables) (s : State G) : letI := Bad.of F
    Mirrors (Stays l w) (w.commit (Sim.modeAt F F) a κ s) (w.commit (around I) a κ s) fun r => Stays l r.1.2 := by
  let _ := Bad.of F
  have tail (w : World G) (q : I ∈ w.committed.map (·.1)) (E : Entry G) (x : E.runNo = (w.committed.map (·.1)).idxOf I) (s) :
      Mirrors (Stays l w) (((·, w) <$> (Sim.modeAt F F).enter E) s) (((·, w) <$> (around I).enter E) s) fun r => Stays l r.1.2 := by
    have u := List.getElem?_idxOf q
    rw [← x, List.getElem?_map, Option.map_eq_some_iff] at u
    obtain ⟨⟨J, v⟩, u, rfl⟩ := u
    exact .over _ ((mirrors_entry u s).stays (w' := fun _ => w) fun _ => rfl)
  unfold World.commit
  rw [e]
  dsimp only [Option.elim]
  split_ifs with q
  · exact tail w (Light.lookup_mem q) _ rfl s
  · rw [bind_map_left, bind_map_left]
    exact .seq ((mirrors_first e m s).stays (w' := fun r => { w with committed := w.committed ++ [(I, r.1)] }) fun _ => rfl)
      fun r => tail _ (by simp) _ rfl _
end MoulinMajority.Adaptive.Stored
