import MoulinHelped.Fallback.Proof.TrueVerdicts
import MoulinHelped.Live.Proof.Link.Short
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback.Calm
open Classical Finset Shared.Games Moulin.Proof Common Link Short
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {α β : Type} {g : Oracles} {m m' : CoordRuns G} {z z' : St (later G g)} {s s' : State G}

theorem sides_step {x : Move G} {r} (h : r ∈ (step Task.plan (strict G g) x z).support) : Sides z.2.1 r.2.2.1 := by
  have still (h : Still z r.2) : Sides z.2.1 r.2.2.1 := by rw [h.above]; exact .of_eq rfl
  cases x with
  | online y => obtain ⟨u, hu, rfl⟩ := late_mem h; exact sides_answer y _ u hu
  | reply c r' p =>
    refine (strict_reply h).elim (still ·.1) fun ⟨_, _, _, _, h⟩ => ?_
    obtain ⟨u, -, e⟩ := enter_eval h.enter
    rw [show r.2.2.1 = _ from congrArg Prod.snd e]
    exact .of_eq (settle_side ..)
  | look => cases (PMF.mem_support_pure_iff ..).1 (step_look (z := z) Task.plan ▸ h); exact .of_eq rfl
  | abort c =>
    obtain ⟨x, w', s'⟩ := r
    rw [mem_step, answer_stop] at h
    rw [show s' = z.2 from (Prod.ext_iff.1 ((PMF.mem_support_pure_iff ..).1 h)).2]; exact .of_eq rfl
  | start j t =>
    obtain ⟨x, w', s'⟩ := r
    rw [mem_step, answer_start] at h
    obtain ⟨u, hu, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    cases (PMF.mem_support_pure_iff ..).1 hu
    rw [show s' = z.2 from (Prod.ext_iff.1 ((PMF.mem_support_pure_iff ..).1 h)).2]; exact .of_eq rfl
theorem sides_steady (s : State G) : Steady (strict G g) fun z => Sides s z.2.1 := fun _ _ h _ hr => h.trans (sides_step hr)
theorem sides_free (h : Free (strict G g) m z z') : Sides z.2.1 z'.2.1 := (sides_steady _).free h (.of_eq rfl)

def SitsW (c : ℕ) (P : OnlineRun G → Bool → Prop) (m : CoordRuns G) (s : State G) : Prop :=
  c ∈ m.online ∧ ∃ a, s.runs[c]? = some a ∧ P a (s.fast.waits.lookup c).isSome
theorem SitsW.lt {c P} (h : SitsW c P m s) : c < s.runs.length := let ⟨_, _, ha, _⟩ := h; (List.getElem?_eq_some_iff.1 ha).1
theorem SitsW.keep {c P K} (h : SitsW c P m s) (sp : s.Spares K s') (le : m.online ⊆ m'.online) (k : K c) : SitsW c P m' s' :=
  let ⟨hc, a, ha, p⟩ := h; ⟨le hc, a, sp.get k ha, by rw [sp.2.2 c h.lt k]; exact p⟩

variable (g) (x : ℕ) (P : OnlineRun G → Bool → Prop)
def Leaves (p : Coordinator G α) (R : α → Prop := fun _ => True) : Prop :=
  ∀ m (z : St (later G g)), SitsW x P m z.2.1 → Gives (strict G g) p m z fun a m' z' => m.Le m' ∧ SitsW x P m' z'.2.1 ∧ R a
variable {g x P}
namespace Leaves
variable {p p' : Coordinator G α} {R : α → Prop}
theorem pure {a : α} (h : R a := by trivial) : Leaves g x P (Pure.pure a : Coordinator G α) R := fun _ _ h' => Gives.pure ⟨.refl _, h', h⟩
theorem bind {f : α → Coordinator G β} {R' : β → Prop} (h : Leaves g x P p R) (hf : ∀ a, R a → Leaves g x P (f a) R') : Leaves g x P (p >>= f) R' :=
  fun m z h' => Gives.bind ((h m z h').mono fun a m' z' e => (hf a e.2.2 m' z' e.2.1).mono fun _ _ _ e' => ⟨e.1.trans e'.1, e'.2⟩)
theorem map (f : α → β) (h : Leaves g x P p) : Leaves g x P (f <$> p) := fun m z h' => Gives.map (h m z h')
theorem ite {c : Prop} [Decidable c] (h : Leaves g x P p R) (h' : Leaves g x P p' R) : Leaves g x P (if c then p else p') R := by
  split_ifs; exacts [h, h']
theorem early {y : Move G} (hy : ∀ y', y ≠ .online y') : Leaves g x P (move y) := fun _ _ h =>
  Gives.move fun _ hr => ⟨.refl _, h.keep (spares_early hy hr fun _ => True) (List.Subset.refl _) trivial, trivial⟩
theorem after {y : OnlineMove G} (hy : ¬ y.Names x) : Leaves g x P (move (.online y)) := fun _ _ h =>
  Gives.after_mem fun u hu => ⟨.refl _, h.keep (spares_answer_mem y _ u hu) (List.Subset.refl _) hy, trivial⟩
theorem start {j : Party G} {t} : Leaves g x P (move (.start j t) : Coordinator G (Response G)) := early nofun
theorem reply {c r} {p : Private G} : Leaves g x P (move (.reply c r p) : Coordinator G (Response G)) := early nofun
theorem stop {c} : Leaves g x P (move (.abort c) : Coordinator G (Response G)) := early nofun
theorem next {c r} {p : Private G} (h : c ≠ x) : Leaves g x P (move (.online (.next c r p)) : Coordinator G (Response G)) := after h.symm
theorem wave {c ts msg} (h : c ≠ x) : Leaves g x P (move (.online (.sign c ts msg)) : Coordinator G (Response G)) := after h.symm
theorem onward {c r v} (h : c ≠ x) : Leaves g x P (move (.online (.fastNext c r v)) : Coordinator G (Response G)) := after h.symm
theorem brief {c ts msg v} (h : c ≠ x) : Leaves g x P (move (.online (.fastSign c ts msg v)) : Coordinator G (Response G)) := after h.symm
theorem hear (v : View G) : Leaves g x P (askCorrupt v) := fun _ _ h =>
  Gives.hear fun _ _ hf => ⟨.refl _, h.keep (spares_free hf) (List.Subset.refl _) h.1, trivial⟩
theorem drawn (p : PMF α) : Leaves g x P (MoulinHelped.drawn p : Coordinator G α) := fun _ _ h => Gives.drawn fun _ => ⟨.refl _, h, trivial⟩
theorem oracles (p : X α) : Leaves g x P (MoulinHelped.oracles p : Coordinator G α) := fun m z h => by
  refine Wp.bind (p := p.via _) ?_
  induction p with
  | ret a => exact ⟨.refl _, h, trivial⟩
  | draw p k ih => exact fun b _ => ih b
  | ask y k ih => intro r hr; rw [late_eq hr]; exact ih _
variable {t : Task G}
theorem gather {v opens} {y : Party G → Coordinator G (Response G)} (h : ∀ j ∈ t.parties \ G.corrupt, Leaves g x P (y j)) :
    Leaves g x P (MoulinHelped.gather t v opens y) fun r => ∀ j ∈ t.parties \ G.corrupt, (r.2.2 j).2 ≠ x := fun m z h₀ =>
  (Gives.gather (μ := strict G g) (fun m z => SitsW x P m z.2.1) (fun _ _ _ => True) (fun _ y _ _ => y.2.2 ≠ x)
    (fun j hj m z hI _ => Gives.visit_late ((h j hj m z hI).mono fun w m₁ z₁ h₁ => ⟨h₁.1.trans (CoordRuns.le_append ..),
      h₁.2.1.keep (.refl (fun _ => True) _) (List.subset_append_left _ _) trivial, hI.lt.ne', fun _ _ _ => ⟨id, fun _ => id⟩⟩))
    (fun m m' z z' hf le hI => ⟨hI.keep (spares_free hf) le.2.1 hI.1, fun _ _ _ => id⟩) h₀ fun _ _ => trivial).mono
    fun _ _ _ ⟨h₀, h₁, _, _, h₂⟩ => ⟨h₀, h₁, h₂⟩
theorem ending (h : RoundLog G) (c) : Leaves g x P (h.discloseAndReplay t c) := by
  rw [ending_eq]; exact (gather fun _ _ => stop).bind fun _ _ => pure
theorem earlyAll (key) (p : PreCommit G (PrepResult G)) : ∀ h v c, Leaves g x P (coordBeforeCommit t key p h v c) := by
  induction p with
  | ask x => exact x.elim
  | done => exact fun _ _ _ => pure
  | fail => exact fun h _ c => (ending h c).map _
  | send f k ih =>
    intro h v c
    rw [early_fly_eq]
    refine (gather fun _ _ => ite start reply).bind fun y _ => ite pure (bind (R := fun _ => True) (ite (drawn _) pure) fun h₁ _ =>
      bind (R := fun _ => True) (ite ((oracles _).map _) (ite pure ?_)) fun r _ => ite pure (ite ((ending _ _).map _) (ih _ _ _ _ _)))
    rcases h.rounds.length with _ | _ | _ | _ | n
    exacts [pure, pure, drawn _, (oracles _).map _, pure]
theorem last_right {A B : Type} {c : Prop} [Decidable c] {a : A} {b q : B} (h : q ∈ (if c then Sum.inl a else Sum.inr b).getRight?) : q = b := by
  split_ifs at h <;> cases h; rfl
theorem late (i S) (p : PostCommit G β) : ∀ v y new opens c due, (∀ j ∈ t.parties \ G.corrupt, Leaves g x P (y j)) → (new = false → ∀ j ∈ t.parties \ G.corrupt, c j ≠ x) →
    ((new = false) ∨ ∃ f k, p.run g = .send f k) →
    Leaves g x P (coordAfterCommit t i S p v y new opens c due) fun r => ∀ q ∈ r.getRight?, ∀ j ∈ t.parties \ G.corrupt, q.2 j ≠ x := by
  induction p with
  | ask y k ih =>
    intro v y new opens c due h hc first m z hz
    rw [coordAfterCommit]
    refine Gives.bind (Gives.oracles_eval (noDraw_serve' ..) ?_)
    rw [eval_serve]
    exact ih _ _ _ _ _ _ _ h hc first m z hz
  | done b =>
    rintro v y new opens c due h hc (e | ⟨_, _, e⟩)
    · rw [late_done]; exact (gather h).bind fun _ _ => pure fun q hq => by rw [last_right hq]; exact hc e
    · cases e
  | fail =>
    rintro v y new opens c due h hc (e | ⟨_, _, e⟩)
    · rw [late_fail]; exact (gather h).bind fun _ _ => pure fun q hq => by rw [last_right hq]; exact hc e
    · cases e
  | send f k ih =>
    intro v y new opens c due h hc _
    rw [late_fly]
    refine (gather h).bind fun r hr => ite (pure nofun) (ite (pure nofun) ?_)
    have ne : ∀ j ∈ t.parties \ G.corrupt, (if new then fun j => (r.2.2 j).2 else c) j ≠ x := by cases new; exacts [hc rfl, hr]
    cases tested t f (bodies r.2.1)
    · exact pure nofun
    · exact ite (pure fun q hq => by cases hq; exact ne) (ih _ _ _ _ _ _ _ _ (fun j hj => next (ne j hj)) (fun _ => ne) (.inl rfl))
theorem of_map {f : α → β} {R : β → Prop} (h : Leaves g x P (f <$> p) R) : Leaves g x P p fun a => R (f a) := fun m z h' => gives_of_map (h m z h')
theorem weak (h : Leaves g x P p R) : Leaves g x P p := fun m z h' => (h m z h').mono fun _ _ _ e => ⟨e.1, e.2.1, trivial⟩
theorem seen (i S) (p : PostCommit G β) {v y new opens c due} (h : ∀ j ∈ t.parties \ G.corrupt, Leaves g x P (y j))
    (hc : new = false → ∀ j ∈ t.parties \ G.corrupt, c j ≠ x) (first : (new = false) ∨ ∃ f k, p.run g = .send f k) :
    Leaves g x P (seenAfterCommit t i S p v y new opens c due) fun r => ∀ q ∈ r.getRight?, ∀ j ∈ t.parties \ G.corrupt, q.2.1 j ≠ x := fun m z hz =>
  (of_map (same_late t i S p v y new opens c due ▸ late i S p v y new opens c due h hc first) m z hz).mono fun r _ _ e =>
    ⟨e.1, e.2.1, fun q hq => by cases r <;> cases hq; exact e.2.2 _ rfl⟩
theorem short (i S) {held} (p : PostCommit G β) : ∀ v y new c, (∀ j ∈ (t.among t.signers).parties \ G.corrupt, Leaves g x P (y j)) →
    (new = false → ∀ j ∈ (t.among t.signers).parties \ G.corrupt, c j ≠ x) → Leaves g x P (seenFourRounds t i S held p v y new c) := by
  induction p with
  | ask y k ih => exact fun v y new c h hc => (oracles _).bind fun _ _ => ih _ _ _ _ _ h hc
  | done b => exact fun v y new c h hc => (gather h).bind fun _ _ => pure
  | fail => exact fun v y new c h hc => (gather h).bind fun _ _ => pure
  | send f k ih =>
    intro v y new c h hc
    rw [seenFourRounds]
    refine (gather h).bind fun r hr => ite pure (ite pure ?_)
    have ne : ∀ j ∈ (t.among t.signers).parties \ G.corrupt, (if new then fun j => (r.2.2 j).2 else c) j ≠ x := by cases new; exacts [hc rfl, hr]
    exact (ih _ _ _ _ _ _ (fun j hj => onward (ne j hj)) fun _ => ne).bind fun _ _ => pure
theorem among_sub : (t.among t.signers).parties ⊆ t.parties := by
  cases t
  exacts [Subset.refl _, Task.keepers_old _, Subset.refl _]
theorem one (b i S) {c : Party G → ℕ} {p ts msg} {a : CorruptReply G} {k} (h : ∀ j ∈ t.parties \ G.corrupt, Leaves g x P (move (.online (.sign (c j) ts msg)) : Coordinator G (Response G)))
    (h' : ∀ j ∈ t.parties \ G.corrupt, Leaves g x P (move (.online (.fastSign (c j) ts msg (sharedPad t a j))) : Coordinator G (Response G))) :
    Leaves g x P (onePhase t b i S c p ts msg a k) :=
  ite (map _ (seen (new := true) _ _ _ h nofun (.inr (signing_flies ..))).weak) (map _ (short _ _ _ _ _ true _ (fun j hj => h' j (mem_sdiff.2 ⟨among_sub (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩)) nofun))
theorem phases (b i S) {c : Party G → ℕ} (hc : ∀ j ∈ t.parties \ G.corrupt, c j ≠ x) (n : ℕ) :
    ∀ p signed M, Leaves g x P (Fallback.phases t b i S c n p signed M) := by
  induction n with
  | zero => exact fun _ _ _ => pure
  | succ n ih =>
    intro p signed M
    rw [phases_succ]
    refine (hear _).bind fun a _ => ?_
    split
    · exact bind (one b i S (fun j hj => wave (hc j hj)) fun j hj => brief (hc j hj)) fun y _ => ite pure ((oracles _).bind fun _ _ => ih _ _ _)
    · exact pure
theorem batch (S : List (Party G)) (i key K n M) : Leaves g x P (Fallback.batch S i key K n M) := by
  rw [Fallback.batch]
  refine (earlyAll _ _ _ _ _).bind fun y _ => ?_
  rcases y with y | ⟨κ, h, c⟩
  · exact pure
  refine bind (seen (new := true) _ _ _ (fun _ _ => reply) nofun (.inr (loading_flies ..))) fun y hy => ?_
  rcases y with y | ⟨_ | p, c, l⟩
  exacts [pure, pure, phases _ _ _ (hy _ rfl) _ _ _ _]
theorem life (key K) (n : ℕ) : ∀ p M, Leaves g x P (Fallback.lifetime key K n p M) := by
  induction n with
  | zero => exact fun _ _ => pure
  | succ n ih =>
    intro p M
    rw [Fallback.lifetime]
    refine (hear _).bind fun a _ => ?_
    split
    · exact bind (batch _ _ _ _ _ _) fun _ _ => bind (ih _ _) fun _ _ => pure
    · exact pure
end Leaves
def Gave (j : Party G) (no : ℕ) (x : Vals) (a : OnlineRun G) : Prop := a.party = j ∧ a.own.1 = no ∧ (∃ p, a.result = some (some p)) ∧ a.own.2 .part = x ∧ a.wait = none
theorem settle_last {c a} (p : PostCommit G (Option ReadyBatch)) (h : s.runs[c]? = some a) (hw : a.wait = none) (dry : Before 0 p) :
    let r := eval g (State.settle realHooks c p s); ∀ b, r.1 = .sent b → ∃ a', r.2.runs[c]? = some a' ∧ Gave a.party a.own.1 b.sum a' := by
  induction p generalizing s with
  | done b =>
    refine fun b' e => ⟨a.ready b, (List.getElem?_modify_eq ..).trans (by rw [h]; rfl), ?_⟩
    simp only [State.settle, h, Option.elim, OnlineRun.deposit, eval_pure] at e
    split_ifs at e with k
    cases e
    obtain ⟨p, rfl⟩ := Option.isSome_iff_exists.1 k.1
    exact ⟨rfl, rfl, ⟨p, rfl⟩, rfl, hw⟩
  | fail => nofun
  | send f k => exact absurd dry.1 (lt_irrefl _)
  | ask x k ih =>
    simp only [State.settle, h, Option.elim, realHooks, id, eval_bind, eval_serve]
    exact ih (x.at g) (s := s.served a x (x.at g)) (by rw [(served_spec a x _).1]; exact h) (dry _)
theorem next_last {j no c d N b l r p} (h : Sits c (IsRun j no d (some (N, b :: l))) m s) (z : N - (b :: l).length = 0) :
    let y := eval g (State.answer realHooks (.next c r p) s); ∀ b', y.1 = .sent b' → ∃ a, y.2.runs[c]? = some a ∧ Gave j no b'.sum a := by
  obtain ⟨hc, a, ha, rfl, rfl, rfl, h⟩ := h
  obtain ⟨hw, hl, dry⟩ := h _ rfl
  intro y
  simp only [y, answer_next, ha]
  rcases take_some s.tags (fun _ => False) r p hw (fun e => by simp [e] at hl) with ⟨x, e, hx⟩ | ⟨k, hk, x, e⟩ <;> rw [e] <;> dsimp only
  · exact fun b' e' => absurd e' (hx b')
  · exact fun b' e' => settle_last (g := g) (k r x) (put_get ha (a.took r)) rfl (z ▸ dry k hk r x) b' e'
theorem gave_answer {c : ℕ} {j no v} {a : OnlineRun G} (x : OnlineMove G) (ha : s.runs[c]? = some a) (h : Gave j no v a) :
    ∀ u ∈ (fixed g (State.answer realHooks x s)).support, ∃ a', u.2.runs[c]? = some a' ∧ Gave j no v a' := by
  intro u hu
  by_cases n : x.Names c
  swap
  · exact ⟨a, (spares_answer_mem x _ u hu).get n ha, h⟩
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  obtain ⟨h1, h2, ⟨pool, hp⟩, h4, h5⟩ := id h
  have same {u : Response G × State G} (e : u ∈ (fixed g (pure (Response.quiet, s) : X _)).support) : ∃ a', u.2.runs[c]? = some a' ∧ Gave j no v a' := by
    cases (PMF.mem_support_pure_iff ..).1 e; exact ⟨a, ha, h⟩
  have left {ts} {b : OnlineRun G} : (s.runs.set c (a.left pool ts) ++ [b])[c]? = some (a.left pool ts) :=
    (List.getElem?_append_left (by rwa [List.length_set])).trans (List.getElem?_set_self lt)
  cases x <;> first | exact n.elim | cases n
  · simp only [answer_next, ha, Run.take, h5] at hu; exact same hu
  · simp only [answer_wave, ha, hp] at hu
    split_ifs at hu
    · rw [fixed_eval g (noDraw_settle ..), PMF.mem_support_pure_iff] at hu
      subst hu
      exact ⟨a.left pool _, ((settle_frame (g := g) s.runs.length _ _).2.2 _ lt.ne).trans left, h1, h2, ⟨_, rfl⟩, h4, h5⟩
    · exact same hu
  · simp only [answer_brief, ha, hp] at hu
    split_ifs at hu
    · exact ⟨a.left pool _, (spares_brief _ _ _ _ u hu).get lt.ne left, h1, h2, ⟨_, rfl⟩, h4, h5⟩
    · exact same hu
  · rw [answer_onward, ha] at hu
    split at hu
    · rename_i e _; cases e
      rcases (brief_step _ _ (onward_get ha _) u hu).2 with ⟨-, hb⟩ | ⟨_, _, -, hb, -⟩ <;> exact ⟨_, hb, h1, h2, ⟨_, hp⟩, h4, h5⟩
    · exact same hu
def Deposited (I : SessionId G) (x : Vals) (j : Party G) (z : St (later G g)) : Prop := ∃ no, Numbered I no z.1 ∧ ∃ (c : ℕ) (a : OnlineRun G), z.2.1.runs[c]? = some a ∧ Gave j no x a
theorem deposited_stays (hG : G.Ok) (I : SessionId G) (x j) : Stays g (Deposited I x j) := fun y z hz r hr => by
  obtain ⟨no, h1, c, a, h2, h3⟩ := hz.2
  refine ⟨reached_steady y z hz.1 r hr, no, h1.grows (grows_step hG (planned G hG) (glob hG (planned G hG) hz.1).sane hr).passed, c, ?_⟩
  by_cases e : ∃ y', y = .online y'
  · obtain ⟨y, rfl⟩ := e
    obtain ⟨u, hu, rfl⟩ := late_mem hr
    exact gave_answer y h2 h3 u hu
  · exact ⟨a, (spares_early (fun y e' => e ⟨y, e'⟩) hr fun _ => True).get trivial h2, h3⟩

variable {t : Task G} {I : SessionId G} {N : ℕ∞} {d : Transcript G} {c : Party G → ℕ}
variable (t I) in
def DoorD (v : View G) (x : Party G → Coordinator G (Response G)) (opens : Bool) (m : CoordRuns G) (z : St (later G g)) : Prop :=
  Gives (strict G g) (gather t v opens x) m z fun y _ z' => ∀ j ∈ t.parties \ G.corrupt, ∀ b, y.2.1 j = .sent b → Deposited I b.sum j z'
theorem door_last (hG : G.Ok) (hz : Reached g z) {l : List (RoundSeen G)} (ne : l ≠ []) (zero : N - l.length = 0) (v v' : View G)
    (h : ∀ j ∈ t.parties \ G.corrupt, At I d (some (N, logs l j)) j (c j) m z) :
    DoorD t I v (fun j => move (.online (.next (c j) v'.broadcast (v'.priv j)))) false m z := by
  refine (Gives.gather (μ := strict G g) (fun _ z => Reached g z) (fun j m z => At I d (some (N, logs l j)) j (c j) m z)
    (fun j y _ z => ∀ b, y.1 = .sent b → Deposited I b.sum j z)
    (fun j hj m z hI hP => Gives.visit_late (Gives.move fun r hr => ?_)) (fun m m' z z' hf le hI => ⟨reached_steady.free hf hI, fun j _ y h b e =>
      ((deposited_stays hG I _ j).free hf ⟨hI, h b e⟩).2⟩) hz h).mono fun y m' z' ⟨_, _, said, hd, hp⟩ j hj b e => hp j hj b (heard_sent hd hj e)
  have st := reached_steady _ _ hI r hr
  have stay (j' x) (h : Deposited I x j' z) := (deposited_stays hG I x j' _ z ⟨hI, h⟩ r hr).2
  rw [late_eq hr] at st stay ⊢
  have sp : z.2.1.Spares (· ≠ c j) _ := spares_answer (g := g) (.next (c j) v'.broadcast (v'.priv j)) z.2.1
  obtain ⟨b₀, l₀, e₀⟩ : ∃ b₀ l₀, logs l j = b₀ :: l₀ := List.exists_cons_of_ne_nil (by simpa [logs] using ne)
  obtain ⟨no, hn, hs⟩ := id hP
  rw [e₀] at hs
  exact ⟨CoordRuns.le_append .., st, fun b e => ⟨no, hn, c j, next_last (g := g) hs (by rw [← e₀]; simpa [logs] using zero) b e⟩, fun j' _ ne' =>
    ⟨fun h => h.keep (K := (· ≠ c j)) (List.prefix_refl _) sp (List.subset_append_left _ _) (show c j' ≠ c j from h.ne hP ne'), fun y h b e => stay _ _ (h b e)⟩⟩
theorem helpers_sent {w : Party G → Response G} {S} (h : ¬ Finding.Nonempty { sortMessages (t.among (t.parties \ t.signers)) w Sends S with
    disputes := (sortMessages t w (fun _ => True) S).disputes }) {j} (hj : j ∈ t.parties \ t.signers) : w j = .sent (bodies w j) := by
  have hj' := Task.mem_among hj (mem_sdiff.1 hj).1
  have n (e : ¬ Sends (w j)) (e' : w j ≠ .quiet) (e'' : ∀ i ∈ S.erase j, w j ≠ .complaint i) : False := by
    refine h (.inl (List.ne_nil_of_mem (a := j) (List.mem_filter.2 ⟨mem_list.2 hj', ?_⟩)))
    simp only [decide_eq_true_eq, not_or, not_exists, not_and]
    exact ⟨e, by cases h : w j <;> simp_all, e''⟩
  rcases e : w j with _ | b | i | _
  · exact (h (.inr (.inr (.inl (List.ne_nil_of_mem (List.mem_filter.2 ⟨mem_list.2 hj', by rw [e]⟩)))))).elim
  · simp [bodies, e, Response.body]
  · by_cases hi : i ∈ S.erase j
    · exact (h (.inr (.inl (List.ne_nil_of_mem ((mem_pairs (due := fun _ => True) (e := {j, i})).2 ⟨j, (mem_sdiff.1 hj).1, i, hi, e, rfl⟩))))).elim
    · exact (n (by simp [e]) (by simp [e]) fun i' hi' e' => by rw [e] at e'; cases e'; exact hi hi').elim
  · exact (n (by simp [e]) (by simp [e]) fun i' _ e' => by rw [e] at e'; cases e').elim
/-- At the end of the opening, each honest helper's last message is its deposit. -/
theorem deposit_rule (hG : G.Ok) {J} (hJ : Stays g J) {i S} (p : PostCommit G ReadyBatch) : ∀ {pre v x new opens c due m z}, Reached g z →
    DoorL t I N (dAt d pre) pre J v x new opens c m z → (N - pre.length = 0 → DoorD t I v x opens m z) → (opens = false ∨ ∃ f k, p.run g = .send f k) →
    Before (N - pre.length) (some <$> p) → Gives (strict G g) (seenAfterCommit t i S p v x new opens c due) m z fun y _ z' => ∀ q ∈ y.getRight?, q.1.isSome →
      q.2.2 ≠ [] ∧ ∀ j ∈ (t.parties \ t.signers) \ G.corrupt, ∀ sn ∈ q.2.2.getLast?, Deposited I (sn.messages j).sum j z' := by
  induction p with
  | done b =>
    rintro pre v x new opens c due m z hz - last (rfl | ⟨f, k, e⟩) bf
    · rw [seen_end t i S _ (some b) (.inr ⟨b, rfl, rfl⟩)]
      refine Gives.bind ((last (bf.resolve_right nofun)).mono fun y _ _ h => Gives.pure fun q hq _ => ?_)
      simp only [Option.isSome_some, if_true] at hq
      split_ifs at hq with e <;> cases hq
      exact ⟨nofun, fun j hj sn hs => by
        cases hs; exact h j (mem_sdiff.2 ⟨(mem_sdiff.1 (mem_sdiff.1 hj).1).1, (mem_sdiff.1 hj).2⟩) _ (helpers_sent e (mem_sdiff.1 hj).1)⟩
    · cases e
  | fail =>
    intro pre v x new opens c due m z _ _ _ _ _
    rw [seen_end t i S _ none (.inl ⟨rfl, rfl⟩)]
    exact Gives.bind (gives_any.mono fun y _ _ _ => Gives.pure fun q hq h => by cases Link.Leaves.last_right hq; cases h)
  | ask y k ih =>
    intro pre v x new opens c due m z hz door last first bf
    rw [seenAfterCommit]
    refine Gives.bind (Gives.oracles_eval (noDraw_serve' ..) ?_)
    rw [eval_serve]
    exact ih _ hz door last first (bf _)
  | send s k ih =>
    intro pre v x new opens c due m z hz door _ _ bf
    rw [seen_fly]
    refine Gives.bind (door.both reached_steady hz fun y m₁ z₁ h₁ ⟨le, hj, h⟩ => ?_)
    refine ite_gives (fun _ => Gives.pure nofun) fun h0 => ite_gives (fun _ => Gives.pure nofun) fun _ => ?_
    have sent {j} (hj : j ∈ t.parties \ G.corrupt) := all_sent h0 (mem_sdiff.1 hj).1
    rcases tested t s (bodies y.2.1) with _ | f
    · exact Gives.pure nofun
    refine ite_gives (fun _ => Gives.pure fun q hq h => by cases hq; cases h) fun _ => ?_
    set v' := formReply t s.spread y.1 (bodies y.2.1) {}
    set sn : RoundSeen G := ⟨bodies y.2.1, v', if s.lists then some f else none⟩
    have at₁ (j) (hj : j ∈ t.parties \ G.corrupt) : At I (dAt d pre) (some (N, logs (pre ++ [sn]) j)) j
        ((if new then fun j => (y.2.2 j).2 else c) j) m₁ z₁ := by
      have := (h j hj).2 _ (sent hj) bf.1
      cases new <;> simpa [logs, sn] using this
    have dr := door_nextL hG hJ h₁ (hj fun j hj => ⟨_, sent hj⟩) (l := pre ++ [sn]) (by simp) v' v' at₁
    rw [show (⟨(dAt d pre).task, v'.broadcast :: (dAt d pre).past⟩ : Transcript G) = dAt d (pre ++ [sn]) by simp [dAt, sn]] at dr
    refine Gives.bind ((ih _ _ (pre := pre ++ [sn]) h₁ dr (fun e => door_last hG h₁ (by simp) e v' v' at₁) (.inl rfl)
      (by rw [List.length_append, List.length_singleton, Nat.cast_succ, ← tsub_tsub]; exact bf.2 _ _)).mono fun r m₂ z₂ h₂ => Gives.pure fun q hq hs => ?_)
    rcases r with r | r <;> cases hq
    obtain ⟨ne, h₃⟩ := h₂ r rfl hs
    exact ⟨nofun, fun j hj sn' e => h₃ j hj sn' (by rwa [List.getLast?_cons_of_ne_nil ne] at e)⟩
end MoulinHelped.Fallback.Calm
