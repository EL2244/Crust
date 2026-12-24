import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreKeyFine
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Approvals.Core (μ₀)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (Plain Heard' Loaded Flows)
variable {g : Fix G} {K : Lens G} {o : Origin G} {H : Path G} {i : Party G} {d d' : Dict G} {z z' : GameState G} {u : Shelf G} {used : Used G}

/-! ## Moves under the host of the game -/
def plays (g : Fix G) (p : Calls G α) (s : Beside G) : PMF (α × Beside G) := fixed g (p.serve codedHost s)
theorem plays_then {p : Calls G α} {a s s'} (f : α → Calls G β) (h : plays g p s = .pure (a, s')) : plays g (p >>= f) s = plays g (f a) s' := by
  unfold plays at *; rw [serve_bind', fixed_bind, h, PMF.pure_bind]
theorem rights_step {x : Step G} {y d' s s'} (h : plays g (x.translate true d) s = .pure ((y, d'), s')) : rights g (deed x) (d, s) = .pure (y, d', s') := by
  show (fixed g (Prog.serve codedHost (x.translate true d >>= _) s)).map _ = _
  rw [show fixed g (Prog.serve codedHost (x.translate true d >>= _) s) = _ from plays_then _ h]; exact PMF.pure_map ..
/-- The list of draws and hashes after a move in the context x. -/
def usedBy (x : Context G) (used : Used G) : Used G := ((x.filter (·.2.2)).map fun o => (o.1.i, o.1.s, o.2.1)).toList ++ used
theorem plays_at (x : Move G) (c : Context G) : plays g (move x c) (z, u, used) = (fixed g (moveAt (plainHooks G) (coded (fed false (u, used) c)) x
    (z.1.late Task.plan x, z.2))).map fun r => (r.1.1, r.2, u, usedAfter x c used) := by
  show fixed g ((_ <$> _) >>= _) = _
  rw [bind_map_left, fixed_bind]; rfl
theorem plays_move {x : Move G} (n : ¬ x.isOra) (c : Context G) {y w s} (v : OnBytes.Core.Usual (z.1.late Task.plan x) x)
    (h : fixed g (Adaptive.answer Task.plan (coded (fed false (u, used) c)) x (z.1.late Task.plan x) z.2) = .pure ((y, w), s)) :
    plays g (move x c) (z, u, used) = .pure (y, (w, s), u, usedBy c used) := by
  rw [plays_at, OnBytes.Core.at_usual (z := (z.1.late Task.plan x, z.2)) _ _ v, fixed_map, h, PMF.pure_map, PMF.pure_map, usedAfter, if_neg n]; rfl
theorem usual_reply {w : World G} {c r} {p : Private G} (h : ∀ j ∉ G.corrupt, p.named j = none) : OnBytes.Core.Usual w (.reply c r p) := by
  show namesAt w c p = p
  unfold namesAt; split_ifs
  · rw [show (fun i => if i ∈ G.corrupt then p.named i else none) = p.named from funext fun j => by split_ifs with c; exacts [rfl, (h j c).symm]]
  · rfl
theorem plays_look : plays g (move .look) (z, u, used) = .pure ((z.1.tags, z.1.runs.length), z, u, used) := plays_move (x := .look) nofun none trivial rfl
theorem plays_lateRuns : plays g lateRuns (z, u, used) = .pure (z.2.runs.length, z, u, used) :=
  (plays_then _ (plays_move (x := .online .look) nofun none trivial rfl)).trans (by simp [plays, usedBy]; rfl)
/-! ## Starts -/
theorem task_same (t : Task G) : d.task true t = t := by cases t <;> rfl
/-- New runs of one task at unequal parties add one led run at most. -/
theorem leaders_append {w : World G} {new : List (PrepRun G)} {t : Task G} (task : ∀ a ∈ new, a.transcript.task = t) (nd : (new.map (·.party)).Nodup) (k) :
    leaders { w with runs := w.runs ++ new } k ≤ leaders w k + if k = t.cap.1 then 1 else 0 := by
  refine Finset.sup_le fun F m => le_trans ?_ (Nat.add_le_add_right (Finset.le_sup (f := fun F => ledAt F k w) m) _)
  simp only [ledAt, List.countP_append, Nat.add_le_add_iff_left]
  split_ifs with e
  · rw [List.countP_eq_length_filter, ← List.length_map (·.party), ← List.toFinset_card_of_nodup (nd.sublist (List.filter_sublist.map _))]
    refine Finset.card_le_one.2 fun a ma b mb => ?_
    obtain ⟨x, mx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ma); obtain ⟨y, my, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 mb)
    obtain ⟨mx, ux⟩ := List.mem_filter.1 mx; obtain ⟨my, uy⟩ := List.mem_filter.1 my
    rw [task x mx, decide_eq_true_iff] at ux; rw [task y my, decide_eq_true_iff] at uy
    exact Option.some.inj (ux.1.symm.trans uy.1)
  · exact (List.countP_eq_zero.2 fun a m u => by rw [task a m, decide_eq_true_iff] at u; exact e u.2.symm).le
theorem Tidy.begun (td : Tidy d z) {j} (hj : j ∉ G.corrupt) (t) : Tidy { d with tasks := (z.1.runs.length, t) :: d.tasks, early := d.early ++ [j] } (z.1.begun Task.plan j t, z.2) := by
  have up {I : SessionId G} (h : Sessions.Below z.1.runs.length I) : Sessions.Below (z.1.begun Task.plan j t).runs.length I :=
    fun j c e => (h j c e).trans_le (by simp [World.begun])
  refine ⟨fun a m => ?_, fun a m => ?_, fun x m => up (td.tables x m), td.passed, fun c a e => ?_, td.stored, by simp [World.begun, td.early], td.later,
    fun a m => ?_, td.waves, fun c e => td.beyond c (le_trans (by simp [World.begun]) e), td.ok, td.thrift, td.late⟩
  · rcases List.mem_append.1 m with m | m
    exacts [td.unnamed a m, by cases List.mem_singleton.1 m; exact fun _ _ _ => rfl]
  · rcases List.mem_append.1 m with m | m
    exacts [fun I e => up (td.rids a m I e), by cases List.mem_singleton.1 m; exact nofun]
  · rcases lt_or_ge c z.1.runs.length with l | l
    · simp only [World.begun, List.getElem?_append_left l] at e
      exact ⟨by rw [List.lookup_cons, beq_false_of_ne l.ne]; exact (td.tasks c a e).1, (td.tasks c a e).2⟩
    · simp only [World.begun, List.getElem?_append_right l] at e
      obtain ⟨l', rfl⟩ := List.getElem?_eq_some_iff.1 e
      obtain rfl : c = z.1.runs.length := by simp at l'; omega
      exact ⟨by simp, by simpa using td.beyond _ le_rfl⟩
  · rcases List.mem_append.1 m with m | m
    exacts [td.idle a m, by cases List.mem_singleton.1 m; exact fun c => (hj c).elim]
theorem deed_start {j t} (known : ∀ k ∈ keyIn t, k ∈ d.stored)
    (s : t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ z.1.runs.length < G.maxRuns ∧ (z.2.share t j).isSome = true) : rights g (deed (.start j t)) (d, z, u, used) =
    .pure (some z.1.runs.length, { d with tasks := (z.1.runs.length, t) :: d.tasks, early := d.early ++ [j] }, (z.1.begun Task.plan j t, z.2), u, used) := by
  have m : plays g (move (.start j t)) (z, u, used) = .pure (.sent {}, (z.1.begun Task.plan j t, z.2), u, used) := by
    rw [plays_at, moveAt, OnBytes.Core.begin_at]
    refine (PMF.pure_map ..).trans ?_
    erw [if_pos s]; rfl
  refine rights_step ?_
  rw [Step.translate, if_pos known, task_same, plays_then _ plays_look, plays_then _ m, plays_then _ plays_look, if_pos (by simp [World.begun])]
  rfl
theorem starts_low {t : Task G} (ok : t.Ok) (l : List (Party G)) (sub : ∀ j ∈ l, j ∈ everyone t \ G.corrupt ∧ (z.2.share t j).isSome)
    (td : Tidy d z) (known : ∀ k ∈ keyIn t, k ∈ d.stored) (room : z.1.runs.length + l.length ≤ G.maxRuns) : ∃ res new d',
    rights g (l.mapM fun j => (fun c => (j, c.elim (.inr 0) Sum.inl)) <$> deed (.start j t)) (d, z, u, used) =
      .pure (res, d', ({ z.1 with runs := z.1.runs ++ new }, z.2), u, used) ∧
    Tidy d' ({ z.1 with runs := z.1.runs ++ new }, z.2) ∧ d'.sids = d.sids ∧ new = l.map (freshRun · t) ∧
    (∀ j c, res.lookup j = some (.inl c : ℕ ⊕ ℕ) → z.1.runs.length ≤ c ∧ (z.1.runs ++ new)[c]? = some (freshRun j t)) ∧
    ∀ j ∈ l, ∃ c, res.lookup j = some (.inl c) := by
  induction l generalizing z d with
  | nil => exact ⟨[], [], d, by rw [List.append_nil]; exact rights_pure .., by rwa [List.append_nil], rfl, rfl, nofun, nofun⟩
  | cons j l ih =>
    rw [List.length_cons] at room
    obtain ⟨res, new, d', e₁, e₂, e₃, e₄, e₆, e₇⟩ := ih (z := (z.1.begun Task.plan j t, z.2)) (fun k u => sub k (.tail _ u))
      (td.begun (mem_sdiff.1 (sub j (.head _)).1).2 t) known (by simp only [World.begun, List.length_append, List.length_singleton]; omega)
    simp only [World.begun, List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at e₁ e₂ e₆
    refine ⟨(j, .inl z.1.runs.length) :: res, freshRun j t :: new, d', ?_, e₂, e₃, by rw [e₄]; rfl, fun k c u => ?_, fun k u => ?_⟩
    · rw [List.mapM_cons, rights_then _ (rights_map _ (deed_start known ⟨ok, (sub j (.head _)).1, by omega, (sub j (.head _)).2⟩))]
      exact (rights_then _ e₁).trans (rights_pure ..)
    · rw [List.lookup_cons] at u; split at u
      · rename_i v; cases u; cases eq_of_beq v; simp
      · exact ⟨(Nat.le_succ _).trans (e₆ k c u).1, (e₆ k c u).2⟩
    · by_cases v : k = j
      · exact ⟨z.1.runs.length, by simp [v]⟩
      · rw [List.lookup_cons, beq_false_of_ne v]; exact e₇ k ((List.mem_cons.1 u).resolve_left v)
/-! ## Replies before the commit point -/
/-- A run changes, with the same names toward honest parties. -/
theorem Tidy.set (td : Tidy d z) {c} {a b : PrepRun G} (ha : z.1.runs[c]? = some a) {w : World G} (runs : w.runs = z.1.runs.set c b)
    (seat : b.party = a.party) (hi : a.party ∉ G.corrupt) (nm : ∀ j ∉ G.corrupt, b.own.1.named j = none) (task : b.transcript.task = a.transcript.task) (rid : ∀ I ∈ b.transcript.sid, Sessions.Below z.1.runs.length I)
    (tb : ∀ x ∈ w.tables, Sessions.Below z.1.runs.length x.1) (ps : ∀ x ∈ w.committed, x.2 = 0) {rids sids wides}
    (e : rids.lookup c = b.transcript.past.getLast?.map (·.sid)) (e' : ∀ n ≠ c, rids.lookup n = d.rids.lookup n) :
    Tidy { d with rids := rids, sids := sids, wides := wides } (w, z.2) := by
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  have len : w.runs.length = z.1.runs.length := by rw [runs, List.length_set]
  refine ⟨fun x m => ?_, fun x m => ?_, len ▸ tb, ps, fun n x v => ?_, td.stored, ?_, td.later, fun x m => ?_, td.waves,
    fun n v => (e' n (by dsimp only at v; omega)).trans (td.beyond n (len ▸ v)), td.ok, td.thrift, td.late⟩
  · rcases List.mem_or_eq_of_mem_set (runs ▸ m) with m | rfl
    exacts [td.unnamed x m, fun _ => nm]
  · rw [len]; rcases List.mem_or_eq_of_mem_set (runs ▸ m) with m | rfl
    exacts [td.rids x m, rid]
  · dsimp only at v ⊢; rw [runs] at v
    by_cases k : n = c
    · subst k; rw [List.getElem?_set_self lt] at v; cases v; exact ⟨task ▸ (td.tasks n a ha).1, e⟩
    · rw [List.getElem?_set_ne (Ne.symm k)] at v; exact ⟨(td.tasks n x v).1, (e' n k).trans (td.tasks n x v).2⟩
  · obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 ha
    have := List.set_getElem_self (as := z.1.runs.map (·.party)) (i := c) (by simpa using l)
    dsimp only; rw [runs, List.map_set, seat, td.early, ← this, List.getElem_map, List.set_set]
  · rcases List.mem_or_eq_of_mem_set (runs ▸ m) with m | rfl
    exacts [td.idle x m, fun c => (hi (seat ▸ c)).elim]
theorem leaders_set {w w' : World G} {c} {a b : PrepRun G} (ha : w.runs[c]? = some a) (runs : w'.runs = w.runs.set c b) (seat : b.party = a.party)
    (task : b.transcript.task = a.transcript.task) (k) : leaders w' k ≤ leaders w k := by
  refine Finset.sup_mono_fun fun F _ => ?_
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  unfold ledAt; rw [runs, List.countP_set l, seat, task]
  have := (List.countP_pos_iff (p := fun a : PrepRun G => decide (@Task.IsLeader (Bad.of F) G a.transcript.task a.party ∧ a.transcript.task.cap.1 = k)) (l := w.runs)).2
  split_ifs with c₁
  · have := this ⟨_, List.getElem_mem l, c₁⟩; omega
  · omega
/-- The deed of a reply to a run that has taken one before. -/
theorem deed_reply (td : Tidy d z) {c r p x a y w s} (ha : z.1.runs[c]? = some a) (ne : a.transcript.past ≠ [])
    (h : plays g (move (.reply c r p) x) (z, u, used) = .pure (y, (w, s), u, usedBy x used)) : ∃ wides,
    rights g (deed (.reply c r p x)) (d, z, u, used) = let no := code ((a.transcript.past.getLast?.map (·.sid)).getD 0)
      .pure (if z.2.runs.length < s.runs.length then ((y, some z.2.runs.length),
        { d with late := (z.2.runs.length, no, (keyIn a.transcript.task).elim no (·.keyNo)) :: d.late, later := d.later ++ [a.party], wides := wides }, (w, s), u, usedBy x used)
        else ((y, none), { d with wides := wides }, (w, s), u, usedBy x used)) := by
  obtain ⟨e₁, e₂⟩ := td.tasks c a ha
  have n : ¬ (d.rids.lookup c).isNone := by rw [e₂]; simpa using ne
  have e₃ : d.early[c]?.toList = [a.party] := by rw [td.early, List.getElem?_map, ha]; rfl
  dsimp only
  split_ifs with l
  all_goals
    apply Exists.intro
    apply rights_step
    simp only [Step.translate, e₁]
    rw [if_neg fun v => n v.1, if_neg n, plays_then _ plays_lateRuns, plays_then _ h, plays_then _ plays_lateRuns, e₂]
    first | rw [if_pos l, e₃] | rw [if_neg l]
    rfl
/-- The deed of a first reply. -/
theorem deed_first (td : Tidy d z) {c r p x j t y w} (ha : z.1.runs[c]? = some (freshRun j t)) (sid : ∀ v ∈ d.sids.lookup r.sid, v = (t, r.nonces))
    (h : plays g (move (.reply c r p) x) (z, u, used) = .pure (y, (w, z.2), u, usedBy x used)) : ∃ wides,
    rights g (deed (.reply c r p x)) (d, z, u, used) =
      .pure ((y, none), { d with rids := (c, r.sid) :: d.rids, sids := (r.sid, t, r.nonces) :: d.sids, wides := wides }, (w, z.2), u, usedBy x used) := by
  obtain ⟨e₁, e₂⟩ := td.tasks c _ ha
  have n : (d.rids.lookup c).isNone := by rw [e₂]; rfl
  apply Exists.intro
  apply rights_step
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
    (hr : w₀.hears n r pr = some (.inr q)) (nm : ∀ j ∉ G.corrupt, pr.named j = none)
    (d₁ : fixed g (w₀.drawn (coded (fed false (u, used) (some x))) ⟨a.transcript.task, r :: a.transcript.past⟩ z.2) = .pure (w₁, z.2))
    (dr : Draws a → x.2.2 = false ∧ u.sown.lookup x.1 = some (seeds g x.1) ∧ v = nth (OnBytes.Core.dithers (narrow g) x.1 x.2.1))
    (nd : ¬ Draws a → v = a.own.2) (st : fixed g (w₁.settle (coded (fed false (u, used) (some x))) n (heard a r pr v) q z.2) = .pure ((y, w), s)) :
    plays g (move (.reply n r pr) (some x)) (z, u, used) = .pure (y, (w, s), u, usedBy (some x) used) := by
  refine plays_move (x := .reply n r pr) Bool.false_ne_true _ (usual_reply nm) ?_
  rw [e₀, answer_reply _ _ _ ha hr]
  have : fixed g (((if Draws a then (coded (fed false (u, used) (some x))).dither w₁ (Adaptive.took a r) else pure a.own.2 : StateT (State G) (Low G) _)) z.2) =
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
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
