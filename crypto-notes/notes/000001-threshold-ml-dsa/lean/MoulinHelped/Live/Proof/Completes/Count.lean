import MoulinHelped.Proof.Fast.NameShort
import MoulinHelped.Live.Proof.NoFinding.AfterCommit
import MoulinHelped.Proof.Blame.EarlyEnd
import MoulinHelped.Proof.Blame.EarlyFly
open MoulinMajority
open Common Common.Hop
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {α β : Type} {g : Oracles} {D : Driver G} {m : CoordRuns G} {z : St (later G g)} {s : FaithfulState G}

theorem WpF.of_bind {p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α} {f : α → Prog _ _ β}
    {Q : β → St (later G g) → FaithfulState G → Prop} (h : WpF g D (p.bind f) z s Q) : WpF g D p z s fun a z' s' => WpF g D (f a) z' s' Q := by
  induction p generalizing z s with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => rcases x with x | x; exacts [fun r hr => ih _ (h r hr), fun w s' e => ih _ (h w s' e)]
theorem GivesF.of_map {p : Coordinator G α} {f : α → β} {Q : β → CoordRuns G → St (later G g) → FaithfulState G → Prop} (h : GivesF g D (f <$> p) m z s Q) :
    GivesF g D p m z s fun a => Q (f a) := WpF.of_bind h
theorem _root_.MoulinHelped.Gives.eachIdx {U : Above G} {μ : Mode G (Laws U)} {z : St U} {n : ℕ} {f : Fin n → Coordinator G α} (I : ℕ → CoordRuns G → St U → Prop)
    (Post : Fin n → α → Prop) (turn : ∀ (j : Fin n) m z, I j m z → Gives μ (f j) m z fun y m' z' => I (j + 1) m' z' ∧ Post j y) (h : I 0 m z) :
    Gives μ (each n f) m z fun y m' z' => I n m' z' ∧ ∀ j, Post j (y j) := by
  induction n generalizing m z I with
  | zero => exact ⟨h, fun j => j.elim0⟩
  | succ n ih =>
    refine Gives.bind ((turn 0 m z h).mono fun y m₁ z₁ h₁ => Gives.bind ?_)
    exact (ih (fun k => I (k + 1)) (fun j => Post j.succ) (fun j => turn j.succ) h₁.1).mono fun v m₂ z₂ h₂ => ⟨h₂.1, Fin.cases h₁.2 h₂.2⟩
variable {t : Task G} {v : View G} {opens : Bool} {x : Party G → Coordinator G (Response G)}
theorem GivesF.gather' {R : (Party G → Response G × ℕ × ℕ) → CoordRuns G → St (later G g) → Prop} (hx : ∀ j, Alone (x j))
    (h : Gives (strict G g) (visits t x) m z R) : GivesF g D (MoulinHelped.gather t v opens x) m z s fun y m' z' _ => ∃ y₁ m₁, R y₁ m₁ z' ∧
      (∀ j, (y₁ j).2 = y.2.2 j) ∧ m'.missed = m₁.missed ∪ {j ∈ t.parties | opens ∧ (y₁ j).1 = .quiet} := by
  have al : Alone (visits t x) := Alone.each fun j => by split_ifs; exacts [(hx j).visit, .pure _]
  refine GivesF.bind (p := visits t x) ((GivesF.alone al h).mono fun y m₁ z₁ s₁ ⟨h₁, e⟩ => ?_)
  refine GivesF.bind (GivesF.hear fun w s' hw => GivesF.bind (GivesF.modify (GivesF.pure ⟨y, m₁, h₁, fun _ => rfl, ?_⟩)))
  ext j
  simp only [Driver.act, union_empty, mem_union, mem_filter]
  cases (y j).1 <;> simp

def mark (a : PrepRun G) : Party G × Task G := (a.party, a.transcript.task)
def cnt (k : ℕ) (w : World G) : ℕ := w.runs.countP fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = k
def Same (z z' : St (later G g)) : Prop := z'.1.runs.map mark = z.1.runs.map mark ∧ z'.2.1.attemptsSpent = z.2.1.attemptsSpent
theorem Same.len {z'} (h : Same z z') : z'.1.runs.length = z.1.runs.length := by simpa using congrArg List.length h.1
theorem Same.cnt {z'} (h : Same z z') (k) : Live.cnt k z'.1 = Live.cnt k z.1 := by
  have := congrArg (List.countP fun y : Party G × Task G => y.2.IsLeader y.1 ∧ y.2.cap.1 = k) h.1
  rwa [List.countP_map, List.countP_map] at this
theorem mark_set {l : List (PrepRun G)} {c a b} (h : l[c]? = some a) (e : mark b = mark a) : (l.set c b).map mark = l.map mark := by
  refine List.ext_getElem? fun n => ?_
  by_cases hn : c = n
  · subst hn; rw [List.getElem?_map, List.getElem?_map, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1, h]; exact congrArg some e
  · simp [List.getElem?_set_ne hn]
theorem met_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) : (eval g (State.settle realHooks c p s)).2.attemptsSpent = s.attemptsSpent := by
  induction p generalizing s with
  | done b => rfl
  | fail => rfl
  | send f k => rw [State.settle]; cases s.runs[c]? <;> rfl
  | ask x k ih =>
    rcases ha : s.runs[c]? with _ | a
    · rw [State.settle, ha]; rfl
    · rw [settle_ask ha, ih]; cases x <;> rfl
theorem met_brief (c : ℕ) (x : Vals) (p : PostCommit G Unit) (s : State G) :
    ∀ u ∈ (fixed g (State.fastSettle realHooks c x p s)).support, u.2.attemptsSpent = s.attemptsSpent := by
  induction p generalizing s with
  | ask y k ih =>
    intro u hu
    rw [State.fastSettle] at hu
    rcases ha : s.runs[c]? with _ | a <;> rw [ha, Option.elim] at hu
    · cases (PMF.mem_support_pure_iff ..).1 hu; rfl
    simp only [realHooks, id, fixed_bind, fixed_eval g (noDraw_serve' a y), eval_serve, PMF.pure_bind] at hu
    exact (ih _ _ u hu).trans (by cases y <;> rfl)
  | send f k =>
    intro u hu
    rw [State.fastSettle] at hu
    rcases ha : s.runs[c]? with _ | a <;> rw [ha, Option.elim] at hu
    · cases (PMF.mem_support_pure_iff ..).1 hu; rfl
    rw [fixed_map, PMF.mem_support_map_iff] at hu
    obtain ⟨r, hr, rfl⟩ := hu
    change r ∈ (fixed g (State.padded a f x s)).support at hr
    unfold State.padded at hr
    split_ifs at hr
    · rw [fixed_bind, PMF.mem_support_bind_iff] at hr
      obtain ⟨v, -, hr⟩ := hr
      cases (PMF.mem_support_pure_iff ..).1 hr; rfl
    · cases (PMF.mem_support_pure_iff ..).1 hr; rfl
  | done b => intro u hu; cases (PMF.mem_support_pure_iff ..).1 hu; rfl
  | fail => intro u hu; cases (PMF.mem_support_pure_iff ..).1 hu; rfl
variable (g D) in
def Soft (p : Coordinator G α) : Prop := ∀ m z s, GivesF g D p m z s fun _ m' z' _ => m'.missed = m.missed ∧ Same z z'
namespace Soft
variable {p p' : Coordinator G α}
theorem pure (a : α) : Soft g D (Pure.pure a : Coordinator G α) := fun _ _ _ => GivesF.pure ⟨rfl, rfl, rfl⟩
theorem bind {f : α → Coordinator G β} (h : Soft g D p) (hf : ∀ a, Soft g D (f a)) : Soft g D (p >>= f) := fun m z s =>
  GivesF.bind ((h m z s).mono fun a m' z' s' e => (hf a m' z' s').mono fun _ _ _ _ e' =>
    ⟨e'.1.trans e.1, e'.2.1.trans e.2.1, e'.2.2.trans e.2.2⟩)
theorem map (f : α → β) (h : Soft g D p) : Soft g D (f <$> p) := fun m z s => GivesF.map (h m z s)
theorem ite {c : Prop} [Decidable c] (h : Soft g D p) (h' : Soft g D p') : Soft g D (if c then p else p') := by split_ifs; exacts [h, h']
theorem drawn (p : PMF α) : Soft g D (MoulinHelped.drawn p : Coordinator G α) := fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩
theorem look : Soft g D (move .look) := fun _ _ _ r hr => by rw [step_look, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨rfl, rfl, rfl⟩
theorem seen : Soft g D (move (.online .look)) := fun _ _ _ => (GivesF.of (Gives.after ⟨rfl, rfl, rfl⟩)).mono fun _ _ _ _ => id
theorem oracles (p : X α) : Soft g D (MoulinHelped.oracles p : Coordinator G α) := fun m z s => by
  refine WpF.bind (p := p.via _) ?_
  induction p with
  | ret a => exact ⟨rfl, rfl, rfl⟩
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => intro r hr; rw [late_eq hr]; exact ih _
theorem next (c r p) : Soft g D (move (.online (.next c r p))) := fun _ z _ => (GivesF.of (Gives.after ⟨rfl, rfl, by
  dsimp only
  rw [answer_next]
  split
  · rfl
  · split
    exacts [rfl, rfl, met_settle ..]⟩)).mono fun _ _ _ _ => id
theorem onward (c r x) : Soft g D (move (.online (.fastNext c r x))) := fun _ z _ => (GivesF.of (Gives.after_mem fun u hu => ⟨rfl, rfl, by
  rw [answer_onward] at hu
  split at hu
  · exact (met_brief _ _ _ _ u hu).trans rfl
  · cases (PMF.mem_support_pure_iff ..).1 hu; rfl⟩)).mono fun _ _ _ _ => id
theorem stop (c) : Soft g D (move (.abort c)) := fun _ z _ ⟨x, w', s'⟩ h => by
  rw [mem_step, answer_stop, name_laws_pure] at h
  rcases e : z.1.runs[c]? with _ | a <;> rw [e] at h <;> cases h
  exacts [⟨rfl, rfl, rfl⟩, ⟨rfl, mark_set e rfl, rfl⟩]
theorem each {n : ℕ} {f : Fin n → Coordinator G α} (h : ∀ j, Soft g D (f j)) : Soft g D (Common.each n f) := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ => pure _
theorem visit {x : Coordinator G (Response G)} (h : Soft g D x) : Soft g D (MoulinHelped.visit x) :=
  look.bind fun _ => seen.bind fun _ => h.bind fun _ => look.bind fun _ => seen.bind fun _ =>
    bind (fun _ _ _ => GivesF.modify ⟨rfl, rfl, rfl⟩) fun _ => pure _
theorem gather (h : ∀ j, Soft g D (x j)) : Soft g D (MoulinHelped.gather t v false x) :=
  bind (p := visits t x) (each fun j => ite (h j).visit (pure _)) fun _ m z s => GivesF.bind (GivesF.hear fun _ _ _ =>
    GivesF.bind (GivesF.modify (GivesF.pure ⟨by simp [Driver.act], rfl, rfl⟩)))
theorem ending (h : RoundLog G) (c) : Soft g D (h.discloseAndReplay t c) := by rw [ending_eq]; exact (gather fun _ => stop _).bind fun _ => pure _
theorem short (i S) (p : PostCommit G β) : ∀ v x c, (∀ j, Soft g D (x j)) → Soft g D (fastSession t i S p v x false c) := by
  induction p with
  | ask y k ih => intro v x c h; rw [fastSession]; exact (oracles _).bind fun _ => ih _ _ _ _ h
  | done b => intro v x c h; simp only [fastSession]; exact (gather h).bind fun _ => pure _
  | fail => intro v x c h; simp only [fastSession]; exact (gather h).bind fun _ => pure _
  | send f k ih =>
    intro v x c h
    simp only [fastSession]
    exact (gather h).bind fun y => ite (pure _) (ite (pure _) (ih _ _ _ _ _ fun _ => onward _ _ _))
theorem lateD (keep i S) (p : PostCommit G β) : ∀ v x new c due, (∀ j, Soft g D (x j)) → Soft g D (coordAfterCommitWith keep t i S p v x new false c due) := by
  induction p with
  | ask y k ih => intro v x new c due h; rw [coordAfterCommitWith]; exact (oracles _).bind fun _ => ih _ _ _ _ _ _ h
  | done b => intro v x new c due h; rw [lateD_done]; exact (gather h).bind fun _ => pure _
  | fail => intro v x new c due h; rw [lateD_fail]; exact (gather h).bind fun _ => pure _
  | send f k ih =>
    intro v x new c due h
    rw [lateD_fly]
    refine (gather h).bind fun y => ite (pure _) (ite (pure _) ?_)
    cases tested t f (bodies y.2.1)
    · exact pure _
    · exact ite (pure _) (ih _ _ _ _ _ _ _ fun _ => next _ _ _)
theorem bound (h : RoundLog G) (a) : Soft g D (h.bound t a) := ite (drawn _) (pure _)
theorem further (h : RoundLog G) (key v c b n) : Soft g D (h.further t key v c b n) := by
  unfold RoundLog.further
  refine ite ((oracles _).map _) (ite (pure _) ?_)
  rcases n with _ | _ | _ | _ | n
  exacts [pure _, pure _, drawn _, (oracles _).map _, pure _]
variable (hG : G.Ok) (hρ : Fitting (G := G) Task.plan)
include hG hρ
theorem reply (c r p) : Soft g D (move (.reply c r p)) := fun _ z _ y hy => by
  refine ⟨rfl, ?_, ?_⟩
  · have mv := moves_of hG hρ hy
    rcases hh : z.1.hears c r p with _ | u
    · obtain ⟨μ, h⟩ := mv
      rw [← (Prod.mk.inj ((answer_reply_none _ μ _ hh).symm.trans h)).2]
    rcases ha : z.1.runs[c]? with _ | a
    · simp [World.hears, ha] at hh
    rcases u with u | q
    · obtain ⟨μ, h⟩ := mv
      rw [← (Prod.mk.inj ((answer_reply_word _ μ _ ha hh).symm.trans h)).2]
      exact mark_set ha rfl
    obtain ⟨μ, w₁, v, e, -, -, -, -, h'⟩ := reply_goes mv ha hh
    rw [show y.2.1 = _ from congrArg Prod.snd h', ← e]
    rw [← e] at ha
    cases q with
    | done κ => exact (congrArg _ (pass_runs ..)).trans (mark_set ha rfl)
    | fail => exact mark_set ha rfl
    | send f k => exact mark_set ha rfl
    | ask x k => exact x.elim
  · rcases strict_reply hy with h | ⟨a, b, κ, I, h⟩
    · rw [h.1.above]
    · obtain ⟨u, -, e⟩ := enter_eval h.enter
      rw [show y.2.2.1 = _ from congrArg Prod.snd e, met_settle]; rfl
theorem early (key) (p : PreCommit G (PrepResult G)) : ∀ (h : RoundLog G) v c, h.rounds ≠ [] → Soft g D (coordBeforeCommit t key p h v c) := by
  induction p with
  | ask x => exact x.elim
  | done => exact fun _ _ _ _ => pure _
  | fail => exact fun h _ c _ => (ending h c).map _
  | send f k ih =>
    intro h v c ne
    have n : ¬ h.rounds.length = 0 := by simpa using ne
    rw [early_fly_eq, decide_eq_false n]
    exact (gather fun _ => by rw [RoundLog.hand, if_neg n]; exact reply hG hρ _ _ _).bind fun y => ite (pure _) ((bound _ _).bind fun h₁ =>
      (further _ _ _ _ _ _).bind fun r => ite (pure _) (ite ((ending _ _).map _) (ih _ _ _ _ _ (by simp [RoundLog.push]))))
end Soft

theorem strict_start {j r} (h : r ∈ (step Task.plan (strict G g) (.start j t) z).support) :
    r = if z.1.Starts j t (z.2.1.share t j).isSome then (.sent {}, z.1.begun Task.plan j t, z.2) else (.quiet, z.1, z.2) := by
  obtain ⟨x, w', s'⟩ := r
  rw [mem_step, answer_start] at h
  obtain ⟨u, hu, h⟩ := name_laws_bind.1 h
  cases (PMF.mem_support_pure_iff ..).1 hu
  rw [name_laws_pure] at h
  by_cases st : z.1.Starts j t (z.2.1.share t j).isSome
  · rw [if_pos st]; erw [if_pos st] at h; cases h; rfl
  · rw [if_neg st]; erw [if_neg st] at h; cases h; rfl
theorem leads_one {j ℓ : Party G} (h : t.IsLeader j) (h' : t.IsLeader ℓ) : ℓ = j := by cases h.symm.trans h'; rfl
variable (t) in
def Fits (z : St (later G g)) : Prop := t.Ok ∧ z.1.runs.length + #t.parties ≤ G.maxRuns ∧ cnt t.cap.1 z.1 < t.cap.2 ∧
  ∀ j ∈ t.parties \ G.corrupt, (z.2.1.share t j).isSome
variable (t) in
def Opened (m : CoordRuns G) (z : St (later G g)) (c : Party G → ℕ) (m' : CoordRuns G) (z' : St (later G g)) : Prop :=
  z'.1.runs.length ≤ z.1.runs.length + #t.parties ∧ z.1.runs.length ≤ z'.1.runs.length ∧
  (∀ k, cnt k z'.1 ≤ cnt k z.1 + if t.cap.1 = k then 1 else 0) ∧ z'.2.1.attemptsSpent = z.2.1.attemptsSpent ∧
  (∀ j ∈ t.parties \ G.corrupt, z.1.runs.length ≤ c j) ∧ (Fits t z → m.missed ⊆ G.corrupt → m'.missed ⊆ G.corrupt)
theorem start_counts : GivesF g D (gather t v true fun j => move (.start j t)) m z s fun y m' z' _ => Opened t m z (fun j => (y.2.2 j).1) m' z' := by
  refine (GivesF.gather' (fun _ => .move _) (Gives.eachIdx (fun k m' z' => m'.missed = m.missed ∧ z'.2 = z.2 ∧ z.1.runs.length ≤ z'.1.runs.length ∧
      z'.1.runs.length ≤ z.1.runs.length + #{j ∈ t.parties | j.val < k} ∧
      ∀ κ, cnt κ z'.1 ≤ cnt κ z.1 + if t.cap.1 = κ ∧ ∃ ℓ, t.IsLeader ℓ ∧ ℓ.val < k then 1 else 0)
    (fun j y => j ∈ t.parties \ G.corrupt → z.1.runs.length ≤ y.2.1 ∧ (Fits t z → y.1 ≠ .quiet)) (fun j m₁ z₁ ⟨h1, h2, h3, h4, h5⟩ => ?_)
    ⟨rfl, rfl, le_rfl, by simp, fun _ => by simp⟩)).mono fun y m' z' _ ⟨y₁, m₁, ⟨⟨h1, h2, h3, h4, h5⟩, post⟩, e, e'⟩ => ?_
  swap
  · refine ⟨h4.trans (Nat.add_le_add_left (card_filter_le ..) _), h3, fun k => (h5 k).trans (Nat.add_le_add_left ?_ _), by rw [h2],
      fun j hj => (post j hj).1.trans_eq (congrArg Prod.fst (e j)), fun fit sub j hj => ?_⟩
    · split_ifs with a b <;> first | omega | exact absurd a.1 b
    · rw [e', h1] at hj
      refine (mem_union.1 hj).elim (sub ·) fun hj => by_contra fun hc => ?_
      exact (post j (mem_sdiff.2 ⟨(mem_filter.1 hj).1, hc⟩)).2 fit (mem_filter.1 hj).2.2
  have grow : #{i ∈ t.parties | i.val < j.val} ≤ #{i ∈ t.parties | i.val < j.val + 1} := card_le_card (monotone_filter_right _ fun _ _ h => by omega)
  have up (κ) : (if t.cap.1 = κ ∧ ∃ ℓ, t.IsLeader ℓ ∧ ℓ.val < j.val then 1 else 0) ≤ if t.cap.1 = κ ∧ ∃ ℓ, t.IsLeader ℓ ∧ ℓ.val < j.val + 1 then 1 else 0 := by
    split_ifs with a b <;> first | omega | exact absurd ⟨a.1, a.2.imp fun _ h => ⟨h.1, by omega⟩⟩ b
  split_ifs with hj
  swap
  · exact Gives.pure ⟨⟨h1, h2, h3, by omega, fun κ => (h5 κ).trans (Nat.add_le_add_left (up κ) _)⟩, fun e => absurd e hj⟩
  have lt : #{i ∈ t.parties | i.val < j.val} + 1 ≤ #{i ∈ t.parties | i.val < j.val + 1} := card_lt_card ⟨monotone_filter_right _ fun _ _ h => by omega,
    fun h => by simpa using h (mem_filter.2 ⟨(mem_sdiff.1 hj).1, Nat.lt_succ_self j.val⟩)⟩
  have top : #{i ∈ t.parties | i.val < j.val + 1} ≤ #t.parties := card_filter_le ..
  have zero (hl : t.IsLeader j) (κ) : cnt κ z₁.1 ≤ cnt κ z.1 := by
    have := h5 κ
    rwa [if_neg fun ⟨_, ℓ, h, lt⟩ => by rw [leads_one hl h] at lt; omega] at this
  refine Gives.visit_late (Gives.move fun r hr => ?_)
  rw [strict_start hr]
  split_ifs with st
  · refine ⟨⟨h1, h2, by simp only [World.begun, List.length_append, List.length_singleton]; omega,
      by simp only [World.begun, List.length_append, List.length_singleton]; omega, fun κ => ?_⟩, fun _ => ⟨h3, fun _ => nofun⟩⟩
    have e : cnt κ (z₁.1.begun Task.plan j t) = cnt κ z₁.1 + if t.IsLeader j ∧ t.cap.1 = κ then 1 else 0 := by
      simp [cnt, World.begun, List.countP_cons]
    dsimp only
    rw [e]
    split_ifs with a b b
    · exact Nat.add_le_add_right (zero a.1 κ) _
    · exact absurd ⟨a.2, j, a.1, Nat.lt_succ_self _⟩ b
    · exact (h5 κ).trans (Nat.add_le_add_left (by split_ifs <;> omega) _)
    · have := (h5 κ).trans (Nat.add_le_add_left (up κ) _); rwa [if_neg b] at this
  · refine ⟨⟨h1, h2, h3, by dsimp only; omega, fun κ => (h5 κ).trans (Nat.add_le_add_left (up κ) _)⟩, fun _ => ⟨h3, fun fit _ => st
      ⟨fit.1, sdiff_subset_sdiff subset_union_left (Subset.refl _) hj, by have := fit.2.1; omega, h2 ▸ fit.2.2.2 j hj, fun hl =>
        (zero hl _).trans_lt fit.2.2.1⟩⟩⟩
theorem Opened.soft {c m' z' m'' z''} (h : Opened t m z c m' z') (e : m''.missed = m'.missed ∧ Same z' z'') : Opened t m z c m'' z'' := by
  unfold Opened at h ⊢
  simp only [e.1, e.2.len, e.2.cnt, e.2.2]
  exact h
theorem early_counts (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (key i) : GivesF g D (coordBeforeCommit t key (t.plan.party t i) {} {} 0) m z s
    fun _ m' z' _ => ∃ c, Opened t m z c m' z' := by
  change GivesF g D (coordBeforeCommit t key (.send {} _) {} {} 0) m z s _
  rw [early_fly_eq]
  refine GivesF.bind (start_counts.mono fun y m₁ z₁ s₁ h => GivesF.mono (Q := fun _ m' z' _ => m'.missed = m₁.missed ∧ Same z₁ z') ?_
    fun _ _ _ _ e => ⟨_, h.soft e⟩)
  exact Soft.ite (.pure _) ((Soft.bound _ _).bind fun h₁ => (Soft.further _ _ _ _ _ _).bind fun r => .ite (.pure _) (.ite ((Soft.ending _ _).map _)
    (.early hG hρ _ _ _ _ _ (by simp [RoundLog.push])))) m₁ z₁ s₁
theorem wave_counts {c : Party G → ℕ} {pool : ReadyBatch} {ts msg} (ok : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ τ ∈ ts, pool.image τ ≠ none)
    (room : z.2.1.attemptsSpent + ts.length ≤ G.maxAttempts)
    (ready : ∀ j ∈ t.parties \ G.corrupt, ∃ a, z.2.1.runs[c j]? = some a ∧ a.party = j ∧ a.transcript.task = t ∧ a.result = some (some pool)) :
    GivesF g D (gather t v true fun j => move (.online (.sign (c j) ts msg))) m z s fun _ m' z' _ =>
      z'.1 = z.1 ∧ z'.2.1.attemptsSpent ≤ z.2.1.attemptsSpent + ts.length ∧ (m.missed ⊆ G.corrupt → m'.missed ⊆ G.corrupt) := by
  refine (GivesF.gather' (fun _ => .move _) (Gives.eachIdx (fun k m' (z' : St (later G g)) => m'.missed = m.missed ∧ z'.1 = z.1 ∧
      z'.2.1.attemptsSpent ≤ z.2.1.attemptsSpent + (if ∃ ℓ, t.IsSpender ℓ ∧ ℓ.val < k then ts.length else 0) ∧ ∀ j ∈ t.parties \ G.corrupt, k ≤ j.val →
        ∃ a, z'.2.1.runs[c j]? = some a ∧ a.party = j ∧ a.transcript.task = t ∧ a.result = some (some pool))
    (fun j y => j ∈ t.parties \ G.corrupt → y.1 ≠ .quiet) (fun j m₁ z₁ ⟨h1, h2, h3, h4⟩ => ?_)
    ⟨rfl, rfl, by simp, fun j hj _ => ready j hj⟩)).mono fun y m' z' _ ⟨y₁, m₁, ⟨⟨h1, h2, h3, _⟩, post⟩, e, e'⟩ => ?_
  swap
  · refine ⟨h2, h3.trans (Nat.add_le_add_left (by split_ifs <;> omega) _), fun sub j hj => ?_⟩
    rw [e', h1] at hj
    refine (mem_union.1 hj).elim (sub ·) fun hj => by_contra fun hc => ?_
    exact post j (mem_sdiff.2 ⟨(mem_filter.1 hj).1, hc⟩) (mem_filter.1 hj).2.2
  have up : (if ∃ ℓ, t.IsSpender ℓ ∧ ℓ.val < j.val then ts.length else 0) ≤ if ∃ ℓ, t.IsSpender ℓ ∧ ℓ.val < j.val + 1 then ts.length else 0 := by
    split_ifs with a b <;> first | omega | exact absurd (a.imp fun _ h => ⟨h.1, by omega⟩) b
  refine ite_gives (fun hj => Gives.visit_late (Gives.after ?_))
    fun hj => Gives.pure ⟨⟨h1, h2, by omega, fun j' hj' le => h4 j' hj' (by omega)⟩, fun e => absurd e hj⟩
  have sp : z₁.2.1.Spares (· ≠ c j) _ := spares_answer (g := g) (.sign (c j) ts msg) z₁.2.1
  obtain ⟨a, ha, rfl, rfl, kept⟩ := h4 j hj le_rfl
  have sp' : z₁.2.1.spent a ts ≤ z.2.1.attemptsSpent + if ∃ ℓ, a.transcript.task.IsSpender ℓ ∧ ℓ.val < a.party.val + 1 then ts.length else 0 := by
    unfold State.spent
    by_cases hl : a.transcript.task.IsSpender a.party
    · rw [if_neg fun ⟨ℓ, h, lt⟩ => by cases hl.symm.trans h; omega] at h3
      rw [if_pos hl, if_pos ⟨_, hl, Nat.lt_succ_self _⟩]; omega
    · rw [if_neg hl]; omega
  have op : z₁.2.1.Opens a pool ts := ⟨ok.1, ok.2.1, ok.2.2, sp'.trans ((Nat.add_le_add_left (by split_ifs <;> omega) _).trans room)⟩
  refine ⟨⟨h1, h2, ?_, fun j' hj' le => ?_⟩, fun _ => ?_⟩
  · dsimp only; rw [answer_wave, ha]; dsimp only; rw [kept]; dsimp only; rw [if_pos op, met_settle]; exact sp'
  · obtain ⟨b, hb, h⟩ := h4 j' hj' (by omega)
    refine ⟨b, sp.get (fun e => ?_) hb, h⟩
    rw [e, ha] at hb; cases hb
    rw [h.1] at le; omega
  · dsimp only; rw [answer_wave, ha]; dsimp only; rw [kept]; dsimp only; rw [if_pos op]
    change (eval g (State.settle realHooks _ (.ask _ fun _ => .send _ _) _)).1 ≠ _
    rw [settle_ask (waved_get ..), State.settle, (served_spec ..).1, waved_get]
    nofun
theorem brief_counts {t' : Task G} {c : Party G → ℕ} {pool : ReadyBatch} {ts msg} {plus : Party G → Vals} (all : t'.parties ⊆ t.signers) (ok : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ τ ∈ ts, pool.image τ ≠ none)
    (room : z.2.1.attemptsSpent + ts.length ≤ G.maxAttempts)
    (ready : ∀ j ∈ t'.parties \ G.corrupt, ∃ a, z.2.1.runs[c j]? = some a ∧ a.party = j ∧ a.transcript.task = t ∧ a.result = some (some pool)) :
    GivesF g D (gather t' v true fun j => move (.online (.fastSign (c j) ts msg (plus j)))) m z s fun _ m' z' _ =>
      z'.1 = z.1 ∧ z'.2.1.attemptsSpent ≤ z.2.1.attemptsSpent + ts.length ∧ (m.missed ⊆ G.corrupt → m'.missed ⊆ G.corrupt) := by
  refine (GivesF.gather' (fun _ => .move _) (Gives.eachIdx (fun k m' (z' : St (later G g)) => m'.missed = m.missed ∧ z'.1 = z.1 ∧
      z'.2.1.attemptsSpent ≤ z.2.1.attemptsSpent + (if ∃ ℓ, t.IsSpender ℓ ∧ ℓ.val < k then ts.length else 0) ∧ ∀ j ∈ t'.parties \ G.corrupt, k ≤ j.val →
        ∃ a, z'.2.1.runs[c j]? = some a ∧ a.party = j ∧ a.transcript.task = t ∧ a.result = some (some pool))
    (fun j y => j ∈ t'.parties \ G.corrupt → y.1 ≠ .quiet) (fun j m₁ z₁ ⟨h1, h2, h3, h4⟩ => ?_)
    ⟨rfl, rfl, by simp, fun j hj _ => ready j hj⟩)).mono fun y m' z' _ ⟨y₁, m₁, ⟨⟨h1, h2, h3, _⟩, post⟩, e, e'⟩ => ?_
  swap
  · refine ⟨h2, h3.trans (Nat.add_le_add_left (by split_ifs <;> omega) _), fun sub j hj => ?_⟩
    rw [e', h1] at hj
    refine (mem_union.1 hj).elim (sub ·) fun hj => by_contra fun hc => ?_
    exact post j (mem_sdiff.2 ⟨(mem_filter.1 hj).1, hc⟩) (mem_filter.1 hj).2.2
  have up : (if ∃ ℓ, t.IsSpender ℓ ∧ ℓ.val < j.val then ts.length else 0) ≤ if ∃ ℓ, t.IsSpender ℓ ∧ ℓ.val < j.val + 1 then ts.length else 0 := by
    split_ifs with a b <;> first | omega | exact absurd (a.imp fun _ h => ⟨h.1, by omega⟩) b
  refine ite_gives (fun hj => Gives.visit_late (Gives.after_mem fun u hu => ?_))
    fun hj => Gives.pure ⟨⟨h1, h2, by omega, fun j' hj' le => h4 j' hj' (by omega)⟩, fun e => absurd e hj⟩
  have sp : z₁.2.1.Spares (· ≠ c j) _ := spares_answer_mem (g := g) (.fastSign (c j) ts msg (plus j)) z₁.2.1 u hu
  obtain ⟨a, ha, rfl, rfl, kept⟩ := h4 j hj le_rfl
  have sp' : z₁.2.1.spent a ts ≤ z.2.1.attemptsSpent + if ∃ ℓ, a.transcript.task.IsSpender ℓ ∧ ℓ.val < a.party.val + 1 then ts.length else 0 := by
    unfold State.spent
    by_cases hl : a.transcript.task.IsSpender a.party
    · rw [if_neg fun ⟨ℓ, h, lt⟩ => by cases hl.symm.trans h; omega] at h3
      rw [if_pos hl, if_pos ⟨_, hl, Nat.lt_succ_self _⟩]; omega
    · rw [if_neg hl]; omega
  have op : z₁.2.1.Opens a pool ts := ⟨ok.1, ok.2.1, ok.2.2, sp'.trans ((Nat.add_le_add_left (by split_ifs <;> omega) _).trans room)⟩
  rw [answer_brief, ha] at hu; dsimp only at hu; rw [kept] at hu; dsimp only at hu
  rw [if_pos ⟨op, all (mem_sdiff.1 hj).1⟩] at hu
  refine ⟨⟨h1, h2, (met_brief _ _ _ _ u hu).trans_le sp', fun j' hj' le => ?_⟩, fun _ => ?_⟩
  · obtain ⟨b, hb, h⟩ := h4 j' hj' (by omega)
    refine ⟨b, sp.get (fun e => ?_) hb, h⟩
    rw [e, ha] at hb; cases hb
    rw [h.1] at le; omega
  · obtain ⟨⟨b, e⟩, -⟩ : Fast.Name.Going none a.party _ (.send _ _) u.1 { online := [z₁.2.1.runs.length] } u.2 :=
      Fast.Name.brief_went (plus a.party) (fastSigning a.transcript.task a.party pool ts msg) (briefed_get ..) rfl (fun _ h => by cases h) (List.mem_singleton_self _) u hu
    dsimp only; rw [e]; nofun
end MoulinHelped.Live
