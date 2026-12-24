-- Counterpart under static corruption: `MoulinHelped.Proof.Redraw.AfterPass`.
import Common.Hops.Proof.LawSim
import MoulinHelped.Adaptive.Static.Proof.Invariants.Grow
import MoulinHelped.Adaptive.Static.Proof.Redraw.AfterRid
open Common.Hop
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Later
open Classical Finset Shared.Games Moulin.Proof Common Shared.Gauss
open scoped ENNReal
universe u
variable {G : Setup} {ρ : Task G → Plan} {w : World G} {a : PrepRun G} {c k : ℕ} {r : Broadcast G} {p : Private G} {κ : PrepResult G}

theorem val_map {Q α σ : Type} {R : Q → Type} {h h' : (x : Q) → σ → PMF (R x × σ)} {fin fin' : α → σ → ℝ≥0∞} (π : σ → σ)
    (I : σ → Prop) (last : ∀ a s, fin' a (π s) = fin a s) (keep : ∀ x s, I s → ∀ y ∈ (h x s).support, I y.2)
    (same : ∀ x s, I s → h' x (π s) = (h x s).map fun y => (y.1, π y.2)) (A : Prog Q R α) :
    ∀ s, I s → Hop.val h' fin' A (π s) = Hop.val h fin A s := by
  induction A with
  | ret a => intro s _; rw [val_ret, val_ret, last]
  | draw q f ih => intro s i; rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b s i)
  | ask x f ih =>
    intro s i; rw [val_ask, val_ask, same x s i, avg_map]
    exact le_antisymm (avg_le_avg fun y hy => (ih y.1 y.2 (keep x s i y hy)).le)
      (avg_le_avg fun y hy => (ih y.1 y.2 (keep x s i y hy)).ge)

section
variable {m : Type → Type u} [Monad m] [LawfulMonad m] (μ : Mode G m)
omit [LawfulMonad m] in
theorem drawn_old {d : Transcript G} (i : (w.index d).isSome) : w.drawn μ d = pure w := by
  obtain ⟨n, e⟩ := Option.isSome_iff_exists.1 i
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (rid_of_index e)
  simp only [World.drawn, hI, lookup_of_index hI i, if_true]
theorem reply_late {F} (ha : w.runs[c]? = some a) (i : (w.index a.transcript).isSome) (two : 2 ≤ a.transcript.past.length)
    (h : w.hears c r p = some (.inr F)) : answer ρ μ (.reply c r p) w = w.settle μ c (heard a r p a.own.2) F := by
  have hp : a.transcript.past ≠ [] := by rintro e; rw [e] at two; simp at two
  rw [answer_reply ρ μ w ha h, drawn_old μ (by rwa [index_rid (rid_cons r hp)]), pure_bind,
    if_neg (fun t : Draws a => by have := t.1; omega), pure_bind]
end
def closed (a : PrepRun G) (r : Broadcast G) (p : Private G) (κ : PrepResult G) : PrepRun G := { heard a r p a.own.2 with result := some κ }
def shut (w : World G) (c : ℕ) (a : PrepRun G) (r : Broadcast G) (p : Private G) (κ : PrepResult G) : World G :=
  { w with runs := w.runs.set c (closed a r p κ) }
theorem closed_rid (hp : a.transcript.past ≠ []) : (closed a r p κ).transcript.sid = a.transcript.sid := rid_cons r hp
theorem reply_pass {m : Type → Type u} [Monad m] [LawfulMonad m] (μ : Mode G m) {I : SessionId G} (ha : w.runs[c]? = some a)
    (i : (w.index a.transcript).isSome) (two : 2 ≤ a.transcript.past.length) (hI : a.transcript.sid = some I)
    (h : w.hears c r p = some (.inr (.done κ))) : answer ρ μ (.reply c r p) w =
      (shut w c a r p κ).firstAt μ I (closed a r p κ) κ >>= fun w' => (·, w') <$> μ.enter (w'.entryAt I (closed a r p κ) κ) := by
  have hp : a.transcript.past ≠ [] := by rintro e; rw [e] at two; simp at two
  rw [reply_late μ ha i two h, settle_done]
  exact pass_eq μ _ ((closed_rid hp).trans hI)
theorem hears_eq (ha : w.runs[c]? = some a) (hp : a.transcript.past ≠ []) :
    w.hears c r p = a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p := by
  have : a.transcript.past.length ≠ 0 := fun e => hp (List.length_eq_zero_iff.1 e)
  simp only [World.hears, ha, Option.bind_eq_bind, Option.bind_some, this, false_and, if_false]
  cases a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p <;> rfl
theorem take_wait {tags : List (Tag G)} {apart : Party G → Prop} {F} (h : a.take tags apart r p = some (.inr F)) :
    ∃ f l, a.wait = some f ∧ F = f r l := by
  simp only [Run.take] at h
  rcases hk : a.wait with _ | f
  · simp [hk] at h
  rcases hs : a.log.head? with _ | ⟨s, b⟩
  · simp [hk, hs] at h
  simp only [hk, hs] at h
  change some _ = some _ at h
  simp only [Option.some.injEq] at h
  refine ⟨f, if s.spread then p.received false else r.list, rfl, ?_⟩
  generalize (if s.spread = true then p.received false else r.list) = l at h ⊢
  split_ifs at h with h0
  simp only [Option.elim] at h
  split at h <;> simp at h
  exact h.symm
theorem hears_wait {F} (ha : w.runs[c]? = some a) (h : w.hears c r p = some (.inr F)) : ∃ f l, a.wait = some f ∧ F = f r l := by
  simp only [World.hears, ha] at h
  rcases e : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with _ | y
  · simp [e] at h
  · simp only [Option.bind_eq_bind, Option.bind_some, e, Option.pure_def, Option.some.injEq] at h
    split_ifs at h
    exact take_wait (h ▸ e)
theorem two_of_done (hw : w.Tidy ρ) (ha : w.runs[c]? = some a) (h : w.hears c r p = some (.inr (.done κ))) :
    2 ≤ a.transcript.past.length := by
  obtain ⟨f, l, hf, e⟩ := hears_wait ha h
  by_contra lt
  obtain ⟨s, f', e'⟩ := early_fly hw ha (by omega) hf r l
  cases e.trans e'
def plainMode (v : Party G → OutputShares) : Mode G Id where
  table _ := 0
  dither _ _ := 0
  takes _ _ := true
  firstCommit _ _ _ := v
  enter _ := .quiet
  online x := match x with
    | .ora z => (Box.Ora.law z).support_nonempty.choose | .look => default | .next .. => .quiet | .sign .. => .quiet
    | .fastSign .. => .quiet | .fastNext .. => .quiet | .peek .. => .other
theorem atPass_spec (hw : w.Tidy ρ) (h : AtPass k (.reply c r p) w) : ∃ a κ I, w.runs[c]? = some a ∧ w.index a.transcript = some k ∧
    a.transcript.sid = some I ∧ w.committed.lookup I = none ∧ w.hears c r p = some (.inr (.done κ)) ∧ 2 ≤ a.transcript.past.length := by
  obtain ⟨c', r', p', a, κ, e, ha, i, new, take⟩ := h
  cases e
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (rid_of_index i)
  have hears := (hears_eq ha (past_of_rid (rid_of_index i))).trans take
  exact ⟨a, κ, I, ha, i, hI, new I hI, hears, two_of_done hw ha hears⟩
theorem pass_moves {I : SessionId G} (ha : w.runs[c]? = some a) (i : (w.index a.transcript).isSome) (two : 2 ≤ a.transcript.past.length)
    (hI : a.transcript.sid = some I) (new : w.committed.lookup I = none) (h : w.hears c r p = some (.inr (.done κ))) (v : Party G → OutputShares) :
    Moves ρ w (.reply c r p) (.quiet, (shut w c a r p κ).add I v) := by
  refine ⟨plainMode v, (reply_pass _ ha i two hI h).trans ?_⟩
  have : (shut w c a r p κ).committed.lookup I = none := new
  simp only [World.firstAt, this, Option.isSome_none, Bool.false_eq_true, if_false]
  rfl
theorem closed_mem (ha : w.runs[c]? = some a) : closed a r p κ ∈ (shut w c a r p κ).runs :=
  List.mem_set (List.getElem?_eq_some_iff.1 ha).1 _
theorem not_atPass (keeps : Keeps) (passed : AllCommitted) (hG : G.Ok) (hρ : Fitting ρ) (h : w.Sane ρ) (dead : w.Dead k)
    (x : Move G) : ¬ AtPass k x w := fun e => by
  obtain ⟨c, r, p, rfl⟩ : ∃ c r p, x = .reply c r p := let ⟨c, r, p, _, _, e, _⟩ := e; ⟨c, r, p, e⟩
  obtain ⟨a, κ, I, ha, i, hI, new, hears, two⟩ := atPass_spec h.toTidy e
  have mv := pass_moves (ρ := ρ) ha (by simp [i]) two hI new hears 0
  have g := grows_move hG hρ h mv
  refine not_dead passed hG hρ ((keeps G ρ hG hρ).2.1 _ _ _ h mv) (closed_mem ha) rfl ?_ (dead_grow g dead)
  rw [index_rid (closed_rid (past_of_rid (by simp [hI])))]
  exact i

variable {U : Above G} {f f' : First U}
theorem answer_same (hw : w.Tidy ρ) (agree : ∀ w a κ, w.index a.transcript ≠ some k → f w a κ = f' w a κ) (ω : Draw G) (x : Move G)
    (off : ¬ AtPass k x w) : answer ρ ((withFirst ρ f).given k ω) x w = answer ρ ((withFirst ρ f').given k ω) x w := by
  cases x
  case reply c r p =>
    rcases ha : w.runs[c]? with _ | a
    · rw [answer_reply_none, answer_reply_none] <;> simp [World.hears, ha]
    rcases h : w.hears c r p with _ | y | F
    · rw [answer_reply_none _ _ _ h, answer_reply_none _ _ _ h]
    · rw [answer_reply_word _ _ _ ha h, answer_reply_word _ _ _ ha h]
    cases F
    case done κ =>
      have two := two_of_done hw ha h
      have hp : a.transcript.past ≠ [] := by rintro e; rw [e] at two; simp at two
      have i := ((hw.runs c a ha).mate hp).2
      obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (rid_of_past hp)
      rw [reply_pass _ ha i two hI h, reply_pass _ ha i two hI h]
      congr 1
      unfold World.firstAt
      split_ifs with old
      · rfl
      congr 1
      refine agree _ _ _ fun e => off ⟨c, r, p, a, κ, rfl, ha, ?_, fun J hJ => ?_, (hears_eq ha hp).symm.trans h⟩
      · rw [← index_rid (closed_rid (r := r) (p := p) (κ := κ) hp)]; exact e
      · cases hI.symm.trans hJ; exact Option.not_isSome_iff_eq_none.1 old
    case ask z _ => exact z.elim
    all_goals rw [answer_reply _ _ _ ha h, answer_reply _ _ _ ha h]; rfl
  case start j t => rw [answer_start, answer_start]; rfl
  all_goals rfl
theorem firstOf_agree {n n' : ℕ} (hn : n ∈ ({k, k + 1} : Set ℕ)) (hn' : n' ∈ ({k, k + 1} : Set ℕ)) (w : World G) (a κ)
    (i : w.index a.transcript ≠ some k) : firstOf ρ U n w a κ = firstOf ρ U n' w a κ := by
  have t : (∃ m ∈ w.index a.transcript, m < n) ↔ ∃ m ∈ w.index a.transcript, m < n' :=
    exists_congr fun m => and_congr_right fun h => by
      have : m ≠ k := fun t => i (t ▸ h)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn hn'
      omega
  simp only [firstOf, mode', t]
end MoulinHelped.Adaptive.Later
