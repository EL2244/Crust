import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreKeyFine
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
  Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinMajority.Approvals.Core (μ₀)
open MoulinMajority.Sealed.OnBytes.Core (Plain Heard' Loaded Flows)
variable {g : Fix G} {K : Keys G} {o : Origin G} {H : Path G} {i : Party G} {d d' : Dict G} {z z' : GameState G} {u : Shelf G} {used : Used G}

/-! ## Moves under the host of the game -/
def plays (g : Fix G) (p : Calls G α) (s : Beside G) : PMF (α × Beside G) := fixed g (p.serve codedHost s)
theorem plays_then {p : Calls G α} {a s s'} (f : α → Calls G β) (h : plays g p s = .pure (a, s')) : plays g (p >>= f) s = plays g (f a) s' := by
  unfold plays at *; rw [serve_bind', fixed_bind, h, PMF.pure_bind]
theorem rights_step {x : Step G} {y d' s s'} (h : plays g (x.translate true d) s = .pure ((y, d'), s')) : rights g (deed x) (d, s) = .pure (y, d', s') := by
  show (fixed g (Prog.serve codedHost (x.translate true d >>= _) s)).map _ = _
  rw [show fixed g (Prog.serve codedHost (x.translate true d >>= _) s) = _ from plays_then _ h]; exact PMF.pure_map ..
/-- The list of draws and hashes after a move in the context x. -/
def usedBy (x : Context G) (used : Used G) : Used G := ((x.filter (·.2.2)).map fun o => (o.1.i, o.1.s, o.2.1)).toList ++ used
theorem plays_move {x : Move G} (n : ¬ x.isOra) (c : Context G) {y w s}
    (h : fixed g (MoulinMajority.answer Task.plan (coded (fed false (u, used) c)) x (z.1.late Task.plan x) z.2) = .pure ((y, w), s)) :
    plays g (move x c) (z, u, used) = .pure (y, (w, s), u, usedBy c used) := by
  show fixed g (codedHost (.inl (x, c)) (z, u, used) >>= _) = _
  rw [codedHost, if_neg n]
  show fixed g ((_ <$> (_ <$> _)) >>= _) = _
  rw [bind_map_left, bind_map_left, fixed_bind]
  exact (congrArg (PMF.bind · _) h).trans (PMF.pure_bind ..)
theorem plays_look : plays g (move .look) (z, u, used) = .pure ((z.1.tags, z.1.runs.length), z, u, used) := plays_move (x := .look) nofun none rfl
theorem plays_lateRuns : plays g lateRuns (z, u, used) = .pure (z.2.runs.length, z, u, used) :=
  (plays_then _ (plays_move (x := .online .look) nofun none rfl)).trans (by simp [plays, usedBy]; rfl)

/-! ## Starts -/
theorem task_same (t : Task G) : d.task true t = t := by cases t <;> rfl
theorem leaders_begun (w : World G) (j t k) : leaders (w.begun Task.plan j t) k = leaders w k + if t.IsLeader j ∧ t.cap.1 = k then 1 else 0 := by
  simp [leaders, World.begun, List.countP_append, List.countP_cons]
theorem Tidy.begun (td : Tidy d z) (j t) : Tidy { d with tasks := (z.1.runs.length, t) :: d.tasks } (z.1.begun Task.plan j t, z.2) := by
  have up {I : SessionId G} (h : Sessions.Below z.1.runs.length I) : Sessions.Below (z.1.begun Task.plan j t).runs.length I :=
    fun j c e => (h j c e).trans_le (by simp [World.begun])
  refine ⟨fun a m => ?_, fun a m => ?_, fun x m => up (td.tables x m), td.passed, fun c a e => ?_, td.stored, td.honest, td.waves,
    fun c e => td.beyond c (le_trans (by simp [World.begun]) e), td.ok, td.late⟩
  · rcases List.mem_append.1 m with m | m
    exacts [td.unnamed a m, by cases List.mem_singleton.1 m; exact fun _ _ => rfl]
  · rcases List.mem_append.1 m with m | m
    exacts [fun I e => up (td.rids a m I e), by cases List.mem_singleton.1 m; exact nofun]
  · rcases lt_or_ge c z.1.runs.length with l | l
    · simp only [World.begun, List.getElem?_append_left l] at e
      exact ⟨by rw [List.lookup_cons, beq_false_of_ne l.ne]; exact (td.tasks c a e).1, (td.tasks c a e).2⟩
    · simp only [World.begun, List.getElem?_append_right l] at e
      obtain ⟨l', rfl⟩ := List.getElem?_eq_some_iff.1 e
      obtain rfl : c = z.1.runs.length := by simp at l'; omega
      exact ⟨by simp, by simpa using td.beyond _ le_rfl⟩
theorem deed_start {j t} (known : ∀ k ∈ keyIn t, k ∈ d.stored) (s : z.1.Starts j t (z.2.share t j).isSome) : rights g (deed (.start j t)) (d, z, u, used) =
    .pure (some z.1.runs.length, { d with tasks := (z.1.runs.length, t) :: d.tasks }, (z.1.begun Task.plan j t, z.2), u, used) := by
  refine rights_step ?_
  rw [Step.translate, if_pos known, task_same, plays_then _ plays_look,
    plays_then _ (plays_move (x := .start j t) (y := .sent {}) (w := z.1.begun Task.plan j t) (s := z.2) nofun none (by
      rw [show z.1.late Task.plan (.start j t) = z.1 from rfl, answer_start]
      show fixed g (pure ((if z.1.Starts j t (z.2.share t j).isSome then _ else _), z.2)) = _
      rw [if_pos s]; rfl)), plays_then _ plays_look, if_pos (by simp [World.begun])]
  rfl
theorem starts_low {t : Task G} (ok : t.Ok) (l : List (Party G)) (nd : l.Nodup) (sub : ∀ j ∈ l, j ∈ everyone t \ G.corrupt ∧ (z.2.share t j).isSome)
    (td : Tidy d z) (known : ∀ k ∈ keyIn t, k ∈ d.stored)
    (room : z.1.runs.length + l.length ≤ G.maxRuns ∧ ((∃ j ∈ l, t.IsLeader j) → leaders z.1 t.cap.1 < t.cap.2)) : ∃ res new d',
    rights g (l.mapM fun j => (fun c => (j, c.elim (.inr 0) Sum.inl)) <$> deed (.start j t)) (d, z, u, used) =
      .pure (res, d', ({ z.1 with runs := z.1.runs ++ new }, z.2), u, used) ∧
    Tidy d' ({ z.1 with runs := z.1.runs ++ new }, z.2) ∧ d'.sids = d.sids ∧ new.length = l.length ∧
    (∀ k, leaders { z.1 with runs := z.1.runs ++ new } k ≤ leaders z.1 k + if (∃ j ∈ l, t.IsLeader j) ∧ k = t.cap.1 then 1 else 0) ∧
    (∀ j c, res.lookup j = some (.inl c : ℕ ⊕ ℕ) → z.1.runs.length ≤ c ∧ (z.1.runs ++ new)[c]? = some (freshRun j t)) ∧
    ∀ j ∈ l, ∃ c, res.lookup j = some (.inl c) := by
  induction l generalizing z d with
  | nil => exact ⟨[], [], d, by rw [List.append_nil]; exact rights_pure .., by rwa [List.append_nil], rfl, rfl, fun k => by simp, nofun, nofun⟩
  | cons j l ih =>
    rw [List.length_cons] at room
    have nj := (List.nodup_cons.1 nd).1
    have st : z.1.Starts j t (z.2.share t j).isSome := ⟨ok, (sub j (.head _)).1, by omega, (sub j (.head _)).2, fun u => room.2 ⟨j, .head _, u⟩⟩
    have one {k} (mk' : k ∈ l) (u : t.IsLeader k) (v : t.IsLeader j) : False := nj (by cases u.symm.trans v; exact mk')
    obtain ⟨res, new, d', e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := ih (z := (z.1.begun Task.plan j t, z.2)) (List.nodup_cons.1 nd).2 (fun k u => sub k (.tail _ u))
      (td.begun j t) known ⟨by simp only [World.begun, List.length_append, List.length_singleton]; omega, fun ⟨k, mk', u⟩ => by
        rw [leaders_begun, if_neg fun v => one mk' u v.1]; exact room.2 ⟨k, .tail _ mk', u⟩⟩
    simp only [leaders_begun] at e₅
    simp only [World.begun, List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at e₁ e₂ e₅ e₆
    refine ⟨(j, .inl z.1.runs.length) :: res, freshRun j t :: new, d', ?_, e₂, e₃, by simp [e₄], fun k => (e₅ k).trans ?_, fun k c u => ?_, fun k u => ?_⟩
    · rw [List.mapM_cons, rights_then _ (rights_map _ (deed_start known st))]
      exact (rights_then _ e₁).trans (rights_pure ..)
    · by_cases v : t.IsLeader j
      · have n : ¬ ((∃ j ∈ l, t.IsLeader j) ∧ k = t.cap.1) := fun ⟨⟨k, mk', u⟩, _⟩ => one mk' u v
        rw [if_neg n]
        by_cases e : k = t.cap.1
        · rw [if_pos ⟨v, e.symm⟩, if_pos ⟨⟨j, .head _, v⟩, e⟩]
        · rw [if_neg fun u => e u.2.symm]; omega
      · simp [v]
    · rw [List.lookup_cons] at u; split at u
      · rename_i v; cases u; cases eq_of_beq v; simp
      · exact ⟨(Nat.le_succ _).trans (e₆ k c u).1, (e₆ k c u).2⟩
    · by_cases v : k = j
      · exact ⟨z.1.runs.length, by simp [v]⟩
      · rw [List.lookup_cons, beq_false_of_ne v]; exact e₇ k ((List.mem_cons.1 u).resolve_left v)

/-! ## Replies before the commit point -/
/-- A run changes, with the same names toward honest parties. -/
theorem Tidy.set (td : Tidy d z) {c} {a b : PrepRun G} (ha : z.1.runs[c]? = some a) {w : World G} (runs : w.runs = z.1.runs.set c b)
    (nm : ∀ j ∉ G.corrupt, b.own.1.named j = none) (task : b.transcript.task = a.transcript.task) (rid : ∀ I ∈ b.transcript.sid, Sessions.Below z.1.runs.length I)
    (tb : ∀ x ∈ w.tables, Sessions.Below z.1.runs.length x.1) (ps : ∀ x ∈ w.committed, x.2 = 0) {rids sids}
    (e : rids.lookup c = b.transcript.past.getLast?.map (·.sid)) (e' : ∀ n ≠ c, rids.lookup n = d.rids.lookup n) :
    Tidy { d with rids := rids, sids := sids } (w, z.2) := by
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  have len : w.runs.length = z.1.runs.length := by rw [runs, List.length_set]
  refine ⟨fun x m => ?_, fun x m => ?_, len ▸ tb, ps, fun n x v => ?_, td.stored, td.honest, td.waves,
    fun n v => (e' n (by dsimp only at v; omega)).trans (td.beyond n (len ▸ v)), td.ok, td.late⟩
  · rcases List.mem_or_eq_of_mem_set (runs ▸ m) with m | rfl
    exacts [td.unnamed x m, nm]
  · rw [len]; rcases List.mem_or_eq_of_mem_set (runs ▸ m) with m | rfl
    exacts [td.rids x m, rid]
  · dsimp only at v ⊢; rw [runs] at v
    by_cases k : n = c
    · subst k; rw [List.getElem?_set_self lt] at v; cases v; exact ⟨task ▸ (td.tasks n a ha).1, e⟩
    · rw [List.getElem?_set_ne (Ne.symm k)] at v; exact ⟨(td.tasks n x v).1, (e' n k).trans (td.tasks n x v).2⟩
theorem leaders_set {w w' : World G} {c} {a b : PrepRun G} (ha : w.runs[c]? = some a) (runs : w'.runs = w.runs.set c b) (seat : b.party = a.party)
    (task : b.transcript.task = a.transcript.task) (k) : leaders w' k ≤ leaders w k := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  unfold leaders; rw [runs, List.countP_set l, seat, task]
  have := (List.countP_pos_iff (p := fun a : PrepRun G => decide (a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = k)) (l := w.runs)).2
  split_ifs with c₁
  · have := this ⟨_, List.getElem_mem l, c₁⟩; omega
  · omega
/-- The deed of a reply to a run that has taken one before. -/
theorem deed_reply (td : Tidy d z) {c r p x a y w s} (ha : z.1.runs[c]? = some a) (ne : a.transcript.past ≠ [])
    (h : plays g (move (.reply c r p) x) (z, u, used) = .pure (y, (w, s), u, usedBy x used)) :
    rights g (deed (.reply c r p x)) (d, z, u, used) = let no := code ((a.transcript.past.getLast?.map (·.sid)).getD 0)
      .pure (if z.2.runs.length < s.runs.length then ((y, some z.2.runs.length),
        { d with late := (z.2.runs.length, no, (keyIn a.transcript.task).elim no (·.keyNo)) :: d.late }, (w, s), u, usedBy x used)
        else ((y, none), d, (w, s), u, usedBy x used)) := by
  obtain ⟨e₁, e₂⟩ := td.tasks c a ha
  have n : ¬ (d.rids.lookup c).isNone := by rw [e₂]; simpa using ne
  dsimp only
  split_ifs with l
  all_goals
    refine rights_step ?_
    simp only [Step.translate, e₁]
    rw [if_neg fun v => n v.1, if_neg n, plays_then _ plays_lateRuns, plays_then _ h, plays_then _ plays_lateRuns, e₂]
    first | rw [if_pos l] | rw [if_neg l]
    rfl
/-- The deed of a first reply. -/
theorem deed_first (td : Tidy d z) {c r p x j t y w} (ha : z.1.runs[c]? = some (freshRun j t)) (sid : ∀ v ∈ d.sids.lookup r.sid, v = (t, r.nonces))
    (h : plays g (move (.reply c r p) x) (z, u, used) = .pure (y, (w, z.2), u, usedBy x used)) :
    rights g (deed (.reply c r p x)) (d, z, u, used) =
      .pure ((y, none), { d with rids := (c, r.sid) :: d.rids, sids := (r.sid, t, r.nonces) :: d.sids }, (w, z.2), u, usedBy x used) := by
  obtain ⟨e₁, e₂⟩ := td.tasks c _ ha
  have n : (d.rids.lookup c).isNone := by rw [e₂]; rfl
  refine rights_step ?_
  simp only [Step.translate, e₁]
  rw [if_neg fun ⟨_, v, mv, ne⟩ => ne (sid v mv), if_pos n, plays_then _ plays_lateRuns, plays_then _ h, plays_then _ plays_lateRuns, if_neg (lt_irrefl _)]
  rfl
theorem fixed_each' {n : ℕ} {f : Fin n → Low G α} {v : Fin n → α} (h : ∀ j, fixed g (f j) = .pure (v j)) : fixed g (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (funext fun j => j.elim0)
  | succ n ih =>
    rw [each, fixed_bind, h 0, PMF.pure_bind, fixed_bind, ih fun j => h j.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem low_each {n : ℕ} (f : Fin n → Cells G α) : (up (each n f) : Low G _) = each n fun j => up (f j) := OnBytes.Core.via_each ..
/-- New names count only with the reply to round 2 of a key run. -/
theorem late_same {w : World G} {c r p a} (ha : w.runs[c]? = some a) (h : a.transcript.past.length ≠ 1 ∨ isBatch a.transcript.task) :
    w.late Task.plan (.reply c r p) = w := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  have : w.runs[c].rename Task.plan p.named = w.runs[c] := if_neg fun v => h.elim (· v.1) fun b => v.2.2 (isBatch_iff.symm.trans b)
  simp only [World.late, List.modify_eq_set_getElem?, ha, Option.map_eq_map, Option.map_some, Option.getD_some, this, List.set_getElem_self]
/-- A reply that the run takes, from the world w₀ after the new names. -/
theorem reply_move {n r pr a q w₀ w₁ v y w s} {x : Sown G × Dig × Bool} (e₀ : z.1.late Task.plan (.reply n r pr) = w₀) (ha : w₀.runs[n]? = some a)
    (hr : w₀.hears n r pr = some (.inr q))
    (d₁ : fixed g (w₀.drawn (coded (fed false (u, used) (some x))) ⟨a.transcript.task, r :: a.transcript.past⟩ z.2) = .pure (w₁, z.2))
    (dr : Draws a → x.2.2 = false ∧ u.sown.lookup x.1 = some (seeds g x.1) ∧ v = nth (OnBytes.Core.dithers (narrow g) x.1 x.2.1))
    (nd : ¬ Draws a → v = a.own.2) (st : fixed g (w₁.settle (coded (fed false (u, used) (some x))) n (heard a r pr v) q z.2) = .pure ((y, w), s)) :
    plays g (move (.reply n r pr) (some x)) (z, u, used) = .pure (y, (w, s), u, usedBy (some x) used) := by
  refine plays_move (x := .reply n r pr) Bool.false_ne_true _ ?_
  rw [e₀, answer_reply _ _ _ ha hr]
  have : fixed g (((if Draws a then (coded (fed false (u, used) (some x))).dither w₁ (MoulinMajority.took a r) else pure a.own.2 : StateT (State G) (Low G) _)) z.2) =
      .pure (v, z.2) := by
    split_ifs with c
    · obtain ⟨e₀, e₁, e₂⟩ := dr c
      simp only [coded, fed, Option.filter_some, e₀, e₁, Option.isSome_some, Bool.false_eq_true, not_false_eq_true, and_self, decide_true, if_true, Option.elim_some]
      rw [fixed_map, low_each, fixed_each' (v := OnBytes.Core.dithers (narrow g) x.1 x.2.1) fun j => by simp only [Aid.under, e₁]; rfl, e₂]; exact PMF.pure_map ..
    · rw [nd c]; rfl
  show fixed g (_ >>= _) = _
  rw [fixed_bind, d₁, PMF.pure_bind]
  show fixed g (_ >>= _) = _
  rw [fixed_bind, this, PMF.pure_bind]
  exact st
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Core
