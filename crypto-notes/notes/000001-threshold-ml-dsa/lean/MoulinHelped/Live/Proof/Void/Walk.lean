import MoulinHelped.Live.Proof.NoFinding.AfterCommit
import MoulinHelped.Live.Proof.NoFinding.Clean
import MoulinHelped.Live.Proof.Void.True
import MoulinHelped.Proof.Findings.UnionMine
open MoulinMajority
open Common
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Find
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type} {U : Above G} {μ : Mode G (Laws U)} {m : CoordRuns G} {z : St U} {t : Task G}

structure Closed (P : ∀ {α : Type}, Coordinator G α → Prop) : Prop where
  pure : ∀ {α} (a : α), P (pure a)
  bind : ∀ {α β} {p : Coordinator G α} {f : α → Coordinator G β}, P p → (∀ a, P (f a)) → P (p >>= f)
  hear : ∀ v, P (askCorrupt v)
  drawn : ∀ {α} (p : PMF α), P (drawn p)
  oracles : ∀ {α} (p : X α), P (oracles p)
  miss : ∀ f : CoordRuns G → Finset (Party G), P (modify fun s => { s with missed := f s } : Coordinator G PUnit)
  next : ∀ c r p, P (visit (move (.online (.next c r p))))
  brief : ∀ c ts m x, P (visit (move (.online (.fastSign c ts m x))))
  onward : ∀ c r x, P (visit (move (.online (.fastNext c r x))))
  wave : ∀ c ts m, P (visit (move (.online (.sign c ts m))))
  stop : ∀ c, P (visit (move (.abort c)))
namespace Closed
variable {P : ∀ {α : Type}, Coordinator G α → Prop} (C : Closed @P)
include C
theorem map {p : Coordinator G α} (f : α → β) (h : P p) : P (f <$> p) := bind_pure_comp f p ▸ C.bind h fun _ => C.pure _
omit C in
theorem ite {c : Prop} [Decidable c] {p p' : Coordinator G α} (h : P p) (h' : P p') : P (if c then p else p') := by split_ifs; exacts [h, h']
theorem each {n : ℕ} {f : Fin n → Coordinator G α} (h : ∀ j, P (f j)) : P (Common.each n f) := by
  induction n with
  | zero => exact C.pure _
  | succ n ih => exact C.bind (h 0) fun _ => C.bind (ih fun j => h j.succ) fun _ => C.pure _
theorem gather {v opens} {x : Party G → Coordinator G (Response G)} (h : ∀ j ∈ t.parties \ G.corrupt, P (visit (x j))) : P (MoulinHelped.gather t v opens x) :=
  C.bind (p := visits t x) (C.each fun j => by split_ifs with e; exacts [h j e, C.pure _]) fun _ => C.bind (C.hear _) fun _ =>
    C.bind (C.miss _) fun _ => C.pure _
theorem ending (h : RoundLog G) (c) : P (h.discloseAndReplay t c) := by rw [ending_eq]; exact C.bind (C.gather fun _ _ => C.stop _) fun _ => C.pure _
theorem bound (h : RoundLog G) (a) : P (h.bound t a) := ite (C.drawn _) (C.pure _)
theorem further (h : RoundLog G) (key v c b n) : P (h.further t key v c b n) := by
  refine ite (C.map _ (C.oracles _)) (ite (C.pure _) ?_)
  rcases n with _ | _ | _ | _ | n
  exacts [C.pure _, C.pure _, C.drawn _, C.map _ (C.oracles _), C.pure _]
theorem early (key) (hs : ∀ j ∈ t.parties \ G.corrupt, P (visit (move (.start j t))) ∧ ∀ c r p, P (visit (move (.reply c r p))))
    (p : PreCommit G (PrepResult G)) : ∀ h v c, P (coordBeforeCommit t key p h v c) := by
  induction p with
  | ask x => exact x.elim
  | done => exact fun _ _ _ => C.pure _
  | fail => exact fun h _ c => C.map _ (C.ending h c)
  | send f k ih =>
    intro h v c
    rw [early_fly_eq]
    refine C.bind (C.gather fun j hj => ?_) fun y => ite (C.pure _) (C.bind (C.bound _ _) fun h₁ => C.bind (C.further ..) fun r =>
      ite (C.pure _) (ite (C.map _ (C.ending _ _)) (ih _ _ _ _ _)))
    unfold RoundLog.hand
    split_ifs
    exacts [(hs j hj).1, (hs j hj).2 _ _ _]
theorem lateD (keep i S) (p : PostCommit G β) : ∀ v x new opens c due, (∀ j ∈ t.parties \ G.corrupt, P (visit (x j))) →
    P (coordAfterCommitWith keep t i S p v x new opens c due) := by
  induction p with
  | ask y k ih => intro v x new opens c due h; rw [coordAfterCommitWith]; exact C.bind (C.oracles _) fun _ => ih _ _ _ _ _ _ _ h
  | done b => intro v x new opens c due h; rw [lateD_done]; exact C.bind (C.gather h) fun _ => C.pure _
  | fail => intro v x new opens c due h; rw [lateD_fail]; exact C.bind (C.gather h) fun _ => C.pure _
  | send f k ih =>
    intro v x new opens c due h
    rw [lateD_fly]
    refine C.bind (C.gather h) fun y => ite (C.pure _) (ite (C.pure _) ?_)
    cases tested t f (bodies y.2.1)
    · exact C.pure _
    · exact ite (C.pure _) (ih _ _ _ _ _ _ _ _ fun _ _ => C.next ..)
theorem late (i S) (p : PostCommit G β) (v x new opens c due) (h : ∀ j ∈ t.parties \ G.corrupt, P (visit (x j))) :
    P (coordAfterCommit t i S p v x new opens c due) := late_eq_lateD t i S p v x new opens c due ▸ C.lateD true i S p v x new opens c due h
theorem fast (i S) (p : PostCommit G β) : ∀ v x new c, (∀ j, P (visit (x j))) → P (fastSession t i S p v x new c) := by
  induction p with
  | ask y k ih => intro v x new c h; rw [fastSession]; exact C.bind (C.oracles _) fun _ => ih _ _ _ _ _ h
  | done b => intro v x new c h; simp only [fastSession]; exact C.bind (C.gather fun j _ => h j) fun _ => C.pure _
  | fail => intro v x new c h; simp only [fastSession]; exact C.bind (C.gather fun j _ => h j) fun _ => C.pure _
  | send f k ih =>
    intro v x new c h
    simp only [fastSession]
    exact C.bind (C.gather fun j _ => h j) fun y => ite (C.pure _) (ite (C.pure _) (ih _ _ _ _ _ _ fun _ => C.onward ..))
theorem waves (i S c) (n : ℕ) : ∀ p signed, P (signingSessions t i S c n p signed) := by
  induction n with
  | zero => exact fun _ _ => C.pure _
  | succ n ih =>
    intro p signed
    rw [signingSessions]
    refine C.bind (C.hear _) fun a => ?_
    split
    · refine C.bind (ite (C.map _ (C.fast _ _ _ _ _ _ _ fun _ => C.brief ..)) (C.late _ _ _ _ _ _ _ _ _ fun _ _ => C.wave ..)) fun y => ?_
      cases y
      exacts [C.pure _, C.bind (C.hear _) fun _ => ih _ _]
    · exact C.pure _
theorem loaded (i S n) (y : Finding G ⊕ Option ReadyBatch × (Party G → ℕ)) : P (match y with
    | .inr (some p, c) => signingSessions t i S c n p false | y => Pure.pure (y.getLeft?, false)) := by
  rcases y with y | ⟨_ | p, c⟩
  exacts [C.pure _, C.pure _, C.waves _ _ _ _ _ _]
theorem batch (S : List (Party G)) (i key K n) (hs : ∀ j ∈ S.toFinset \ G.corrupt, P (visit (move (.start j (.batch S.toFinset key K)))) ∧
    ∀ c r p, P (visit (move (.reply c r p)))) : P (MoulinHelped.batch S i key K n) := by
  rw [MoulinHelped.batch]
  refine C.bind (C.early (t := .batch S.toFinset key K) _ hs _ _ _ _) fun y => ?_
  rcases y with y | ⟨κ, h, c⟩
  · exact C.pure _
  refine C.bind (C.late _ _ _ _ _ _ _ _ _ fun j hj => (hs j (sdiff_subset_sdiff ?_ (Subset.refl _) hj)).2 _ _ _) fun y => C.loaded _ _ _ y
  rw [Task.after_old]; exact Task.holders_subset _
end Closed

theorem dg_step {w : World G} {x : Move G} {y : x.Reply × World G} (h : Moves Task.plan w x y) {c b} (hb : y.2.runs[c]? = some b) :
    (∃ a, w.runs[c]? = some a ∧ b.party = a.party ∧ (b.transcript = a.transcript ∨ ∃ r p, x = .reply c r p ∧ b.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩)) ∨
      ∃ j t, x = .start j t ∧ c = w.runs.length ∧ y.2.runs.length = c + 1 ∧ b.transcript = ⟨t, []⟩ := by
  have same (e : y.2.runs = w.runs) : ∃ a, w.runs[c]? = some a ∧ b.party = a.party ∧
    (b.transcript = a.transcript ∨ ∃ r p, x = .reply c r p ∧ b.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩) := ⟨b, e ▸ hb, rfl, .inl rfl⟩
  have set {c' a a'} (ha : w.runs[c']? = some a) (e : y.2.runs = w.runs.set c' a') (hs : a'.party = a.party)
      (hd : a'.transcript = a.transcript ∨ ∃ r p, x = .reply c' r p ∧ a'.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩) : ∃ a, w.runs[c]? = some a ∧ b.party = a.party ∧
      (b.transcript = a.transcript ∨ ∃ r p, x = .reply c r p ∧ b.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩) := by
    rw [e] at hb
    by_cases n : c' = c
    · subst n
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1] at hb
      cases hb; exact ⟨a, ha, hs, hd⟩
    · rw [List.getElem?_set_ne n] at hb; exact ⟨b, hb, rfl, .inl rfl⟩
  cases x with
  | look => obtain ⟨μ, rfl⟩ := h; exact .inl (same rfl)
  | online x => obtain ⟨μ, rfl⟩ := h; exact .inl (same rfl)
  | start j t =>
    rcases start_cases h with ⟨-, rfl⟩ | rfl
    · rcases lt_trichotomy c w.runs.length with l | rfl | l
      · exact .inl ⟨b, (List.getElem?_append_left l).symm.trans hb, rfl, .inl rfl⟩
      · simp only [World.begun, List.getElem?_concat_length, Option.some.injEq] at hb
        exact .inr ⟨j, t, rfl, rfl, by simp [World.begun], hb ▸ rfl⟩
      · rw [List.getElem?_eq_none (by simp [World.begun]; omega)] at hb; cases hb
    · exact .inl (same rfl)
  | abort c' =>
    obtain ⟨μ, rfl⟩ := h
    rw [answer_stop] at same set
    rcases e : w.runs[c']? with _ | a
    · rw [e] at same; exact .inl (same rfl)
    · rw [e] at set; exact .inl (set (a' := { a with wait := none }) e rfl rfl (.inl rfl))
  | reply c' r p =>
    rcases e : w.hears c' r p with _ | x | q
    · obtain ⟨μ, rfl⟩ := h; exact .inl (same (congrArg (·.2.runs) (answer_reply_none _ μ w e)))
    · obtain ⟨a, ha⟩ := hears_inl e
      obtain ⟨μ, rfl⟩ := h
      exact .inl (set (a' := { a with wait := none }) ha (congrArg (·.2.runs) (answer_reply_word _ μ w ha e)) rfl (.inl rfl))
    · obtain ⟨a, ha, -⟩ := hears_inr.1 e
      obtain ⟨μ, w₁, v, h1, -, -, -, -, rfl⟩ := reply_goes h ha e
      rw [← h1] at set
      cases q with
      | ask x => exact x.elim
      | fail => refine .inl (set (a' := heard a r p v) (h1 ▸ ha) rfl ?_ ?_ |>.imp fun _ h => ⟨h1 ▸ h.1, h.2⟩); exacts [rfl, .inr ⟨r, p, rfl, rfl⟩]
      | send s k => refine .inl (set (h1 ▸ ha) (congrArg (·.2.runs) (settle_fly μ w₁ (s := s) (k := k))) ?_ ?_ |>.imp fun _ h => ⟨h1 ▸ h.1, h.2⟩); exacts [rfl, .inr ⟨r, p, rfl, rfl⟩]
      | done κ => refine .inl (set (h1 ▸ ha) (pass_runs ..) ?_ ?_ |>.imp fun _ h => ⟨h1 ▸ h.1, h.2⟩); exacts [rfl, .inr ⟨r, p, rfl, rfl⟩]
def VoidOn (t : Task G) (j : Party G) (γ : List (Got G)) : Prop := (t matches .batch ..) ∧ t.slots = 0 ∧ Disjoint t.parties G.corrupt ∧
  ∃ κ, (t.plan.party t j).after γ = .done κ ∧ ∀ τ < 32, κ.revealed τ = none
theorem VoidOn.seat {j γ} (h : VoidOn t j γ) (i : Party G) : VoidOn t i γ :=
  let ⟨h1, h2, h3, κ, h4, h5⟩ := h
  ⟨h1, h2, h3, κ, (member_done h2).2 ((member_done h2).1 h4), h5⟩
def Calm (m : CoordRuns G) (w : World G) : Prop := w.Sane Task.plan ∧ MineOk m w ∧
  ∀ c ∈ m.prep, ∀ a, w.runs[c]? = some a → ¬ VoidOn a.transcript.task a.party a.transcript.gots
variable (hG : G.Ok) (hρ : Fitting (G := G) Task.plan)
include hG hρ
theorem calm_visit {x : Move G} {f : x.Reply → Response G} (h : Calm m z.1)
    (hx : ∀ c r p, x = .reply c r p → ∀ a, z.1.runs[c]? = some a → ¬ VoidOn a.transcript.task a.party (Transcript.gots ⟨a.transcript.task, r :: a.transcript.past⟩)) :
    Gives μ (visit (f <$> move x)) m z fun _ m' z' => m.Le m' ∧ Calm m' z'.1 ∧ ∃ y, Moves Task.plan z.1 x (y, z'.1) := by
  refine Gives.visit fun z₁ n e₁ => Gives.map (Gives.move fun r hr z₃ n' e₃ => ?_)
  have mv := moves_of hG hρ hr
  have s₁ : z₁.1.Sane Task.plan := e₁ ▸ h.1
  have gr := grows_step hG hρ s₁ hr
  rw [e₃]
  rw [e₁] at mv gr
  refine ⟨CoordRuns.le_append .., ⟨sane_steady hG hρ _ _ s₁ r hr, fun c hc => ?_, fun c hc b hb => ?_⟩, _, mv⟩
  · rcases List.mem_append.1 hc with hc | hc
    exacts [mineOk_grows h.2.1 gr c hc, (List.Ico.mem.1 hc).2]
  rcases dg_step mv hb with ⟨a, ha, sb, db | ⟨r', p, rfl, db⟩⟩ | ⟨j, t, -, -, -, db⟩
  · rw [sb, db]
    refine h.2.2 c ((List.mem_append.1 hc).resolve_right fun hc => ?_) a ha
    exact (List.Ico.mem.1 hc).1.not_gt (List.getElem?_eq_some_iff.1 ha).1
  · rw [sb, db]; exact hx _ _ _ rfl a ha
  · rw [db]; rintro ⟨-, -, -, κ, e, -⟩; cases e
theorem calm_free {z' : St U} (h : Calm m z.1) (hf : Free μ m z z') : Calm m z'.1 := by
  obtain ⟨s, gr⟩ := Find.free_grows hG hρ hf h.1
  refine ⟨s, mineOk_grows h.2.1 gr, fun c hc b hb => ?_⟩
  have ha := List.getElem?_eq_getElem (h.2.1 c hc)
  cases (free_frame hG hρ hf hc ha).symm.trans hb
  exact h.2.2 c hc _ ha
omit hG hρ in
variable (μ) in
def StaysCalm (p : Coordinator G α) : Prop := ∀ m z, Calm m z.1 → Gives μ p m z fun _ m' z' => Calm m' z'.1
theorem stays_visit {x : Move G} {f : x.Reply → Response G} (hx : ∀ c r p, x ≠ .reply c r p) : StaysCalm μ (visit (f <$> move x)) :=
  fun _ _ h => (calm_visit hG hρ h fun c r p e => absurd e (hx c r p)).mono fun _ _ _ h => h.2.1
theorem stays_closed : Closed fun {α} (p : Coordinator G α) => StaysCalm μ p where
  pure _ := fun _ _ h => Gives.pure h
  bind hp hf := fun m z h => Gives.bind ((hp m z h).mono fun a m' z' h' => hf a m' z' h')
  hear _ := fun _ _ h => Gives.hear fun _ _ hf => calm_free hG hρ h hf
  drawn _ := fun _ _ h => Gives.drawn fun _ => h
  oracles _ := fun _ _ h => Gives.oracles fun _ _ e => e ▸ h
  miss _ := fun _ _ h => Gives.modify h
  next c r p := id_map (move (.online (.next c r p)) : Coordinator G _) ▸ stays_visit hG hρ (x := .online (.next c r p)) (f := id) nofun
  brief c ts m x := id_map (move (.online (.fastSign c ts m x)) : Coordinator G _) ▸ stays_visit hG hρ (x := .online (.fastSign c ts m x)) (f := id) nofun
  onward c r x := id_map (move (.online (.fastNext c r x)) : Coordinator G _) ▸ stays_visit hG hρ (x := .online (.fastNext c r x)) (f := id) nofun
  wave c ts m := id_map (move (.online (.sign c ts m)) : Coordinator G _) ▸ stays_visit hG hρ (x := .online (.sign c ts m)) (f := id) nofun
  stop c := id_map (move (.abort c) : Coordinator G _) ▸ stays_visit hG hρ (x := .abort c) (f := id) nofun
theorem stays_start (j t) : StaysCalm μ (visit (move (.start j t))) := id_map (move (.start j t) : Coordinator G _) ▸ stays_visit hG hρ (x := .start j t) (f := id) nofun
theorem calm_gather {v opens} {x : Party G → Coordinator G (Response G)} (h : Gives μ (visits t x) m z fun _ m' z' => Calm m' z'.1) :
    Gives μ (gather t v opens x) m z fun _ m' z' => Calm m' z'.1 :=
  have C := stays_closed (μ := μ) hG hρ
  Gives.bind (p := visits t x) (h.mono fun _ m' z' h' => by exact C.bind (C.hear _) (fun _ => C.bind (C.miss _) fun _ => C.pure _) m' z' h')
theorem calm_one {c r p a} (hI : Calm m z.1) (ha : z.1.runs[c]? = some a)
    (no : ¬ VoidOn a.transcript.task a.party (Transcript.gots ⟨a.transcript.task, r :: a.transcript.past⟩)) : Gives μ (visit (move (.reply c r p))) m z fun _ m' z' =>
      Calm m' z'.1 ∧ ∀ c' ≠ c, ∀ b, z.1.runs[c']? = some b → z'.1.runs[c']? = some b := by
  have := calm_visit (μ := μ) hG hρ (x := .reply c r p) (f := id) hI fun c' r' p' e a' ha' => by
    cases e
    cases ha.symm.trans ha'
    exact no
  rw [id_map] at this
  exact this.mono fun _ m' z' ⟨_, hc, _, mv⟩ => ⟨hc, fun c' n b hb => ((move_frame mv).2 _ (List.getElem?_eq_some_iff.1 hb).1
    (fun r p e => n (Move.reply.inj e).1.symm) nofun).trans hb⟩
theorem calm_reply {h : RoundLog G} {c} {t' : Task G} (sub : t'.parties ⊆ t.parties) (tied : Tied t h c m z.1) (hz : Calm m z.1) {i}
    (no : ¬ VoidOn t i h.gots) (v opens) :
    Gives μ (gather t' v opens fun j => move (.reply (c j) h.last.broadcast (h.last.priv j))) m z fun _ m' z' => Calm m' z'.1 := by
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  have sub' := sdiff_subset_sdiff sub (Subset.refl G.corrupt)
  have gots : Transcript.gots ⟨t, h.last.broadcast :: (h.digest t).past⟩ = h.gots := by
    rw [(digest_gots (t := t) e).2.2.1, (digest_gots (t := t) e).2.2.2]; simp [Transcript.gots]
  refine calm_gather hG hρ ((Gives.each (fun m z => Calm m z.1)
    (fun j _ z => j ∈ t'.parties \ G.corrupt → ∃ a, z.1.runs[c j]? = some a ∧ a.transcript = h.digest t) (fun _ _ _ _ => True) (fun j m₁ z₁ hI hP => ?_) hz
    fun j hj => ?_).mono fun y m' z' h => h.1)
  swap
  · obtain ⟨-, a, ha, -, da, -⟩ := tied.runs j (sub' hj)
    exact ⟨a, ha, da⟩
  split_ifs with hj
  swap
  · exact Gives.pure ⟨hI, trivial, fun _ _ => ⟨id, fun _ => id⟩⟩
  obtain ⟨a, ha, da⟩ := hP hj
  have nv : ¬ VoidOn a.transcript.task a.party (Transcript.gots ⟨a.transcript.task, h.last.broadcast :: a.transcript.past⟩) := fun v => by
    rw [da, show (h.digest t).task = t from rfl, gots] at v
    exact no (v.seat i)
  refine (calm_one hG hρ hI ha nv).mono fun _ m' z' q => ⟨q.1, trivial, fun j' n => ⟨fun hb hj' => ?_, fun _ => id⟩⟩
  obtain ⟨b, hb, db⟩ := hb hj'
  exact ⟨b, q.2 _ (fun e => n (tied_inj tied (sub' hj') (sub' hj) e)) b hb, db⟩
theorem early_calm (hb : t.Batch) (key : KeyInfo) {i : Party G} (p : PreCommit G (PrepResult G)) : ∀ {h v c m z}, Calm m z.1 →
    p = (t.plan.party t i).after h.gots → v = h.last → (h.rounds = [] ∨ Tied t h c m z.1) →
    Gives μ (coordBeforeCommit t key p h v c) m z fun _ m' z' => Calm m' z'.1 := by
  have C := stays_closed (μ := μ) hG hρ
  induction p with
  | ask x => exact x.elim
  | done κ => exact fun hz _ _ _ => Gives.pure hz
  | fail => exact fun hz _ _ _ => C.map _ (C.ending _ _) _ _ hz
  | send s k ih =>
    rintro h v c m z hz hp rfl hs
    have calm : Gives μ (gather t h.last (h.rounds.length = 0) (h.hand t h.last c)) m z fun _ m' z' => Calm m' z'.1 := by
      unfold RoundLog.hand
      rcases hs with h0 | tied
      · simp only [h0, List.length_nil, if_true]
        exact C.gather (fun j _ => stays_start hG hρ j t) m z hz
      · simp only [List.length_eq_zero_iff, tied.some, if_false]
        exact calm_reply hG hρ (Subset.refl _) tied hz (i := i) (fun ⟨_, _, _, κ, e, _⟩ => nomatch hp.trans e) _ _
    rw [early_fly_eq]
    refine Gives.bind (((hand_rule hG hρ hb hz.1 hs ⟨s, k, hp.symm⟩).and calm).mono fun y m₁ z₁ ⟨⟨_, _, h2⟩, hz₁⟩ => ?_)
    dsimp only at h2 ⊢
    generalize (if h.rounds.length = 0 then fun j => (y.2.2 j).1 else c) = c' at h2 ⊢
    by_cases hs : (sortMessages t y.2.1 Sends).Nonempty
    · rw [if_pos hs]; exact Gives.pure hz₁
    rw [if_neg hs]
    refine Gives.bind (bound_rule fun h₁ e₁ => Gives.bind (further_rule fun r z₂ e₂ nn ww => ?_))
    have ef : (h₁.push (bodies y.2.1) (h₁.reply t y.1 (bodies y.2.1) r h.rounds.length)).rounds =
        h.rounds ++ [(bodies y.2.1, h₁.reply t y.1 (bodies y.2.1) r h.rounds.length)] := by rw [RoundLog.push, e₁]
    have tied' := h2 hs _ _ ef (reply_formed e₁ _ _ _ ww) fun h0 => by rw [reply_r]; exact nn h0
    obtain ⟨g1, g2, g3, g4⟩ := digest_gots (t := t) ef
    have g5 : (h₁.push (bodies y.2.1) (h₁.reply t y.1 (bodies y.2.1) r h.rounds.length)).gots.dropLast = h.gots := by
      simp [RoundLog.gots, ef]
    rw [← e₂] at hz₁ tied'
    split_ifs
    · exact Gives.pure hz₁
    · exact C.map _ (C.ending _ _) _ _ hz₁
    · exact ih _ _ hz₁ (by rw [g3, g1, g5, PartySteps.after_append, ← hp]; exact (PartySteps.after_nil _).symm) g4.symm (.inr tied')
theorem early_refused (no : ¬ t.Ok) (key : KeyInfo) (i : Party G) (hz : Calm m z.1) : Gives μ (coordBeforeCommit t key (t.plan.party t i) {} {} 0) m z
    fun y m' z' => Calm m' z'.1 ∧ (y.isRight → t.parties \ G.corrupt = ∅) := by
  have C := stays_closed (μ := μ) hG hρ
  rcases eq_empty_or_nonempty (t.parties \ G.corrupt) with e | ⟨j, hj⟩
  · exact (C.early key (by simp [e]) _ _ _ _ m z hz).mono fun _ _ _ h => ⟨h, fun _ => e⟩
  obtain ⟨k, e⟩ : ∃ k, t.plan.party t i = .send {} k := ⟨_, rfl⟩
  rw [e, early_fly_eq]
  have quiet : Gives μ (gather t {} true fun j => move (.start j t)) m z fun y m' _ => ∃ said, Heard t true y said m' ∧ said j = .quiet :=
    (Gives.gather (fun _ _ => True) (fun _ _ _ => True) (fun _ y _ _ => y.1 = .quiet) (fun j _ m z _ _ => Gives.visit fun z₁ n _ =>
      Gives.move fun r hr _ _ _ => ⟨CoordRuns.le_append .., trivial, ((start_cases (moves_of hG hρ hr)).resolve_left fun h => no h.1.1) |>
        Prod.mk.inj |>.1, fun _ _ _ => ⟨id, fun _ => id⟩⟩) (fun _ _ _ _ _ _ _ => ⟨trivial, fun _ _ _ => id⟩) trivial fun _ _ => trivial).mono
      fun _ _ _ ⟨_, _, said, hd, h⟩ => ⟨said, hd, h j hj⟩
  refine Gives.bind (((C.gather (fun j _ => stays_start hG hρ j t) m z hz).and quiet).mono fun y m₁ z₁ ⟨h₁, said, hd, q⟩ => ?_)
  dsimp only
  rw [if_pos (by_contra fun n => nomatch q ▸ (taken_none hd n hj).2.1)]
  exact Gives.pure ⟨h₁, nofun⟩
omit hG hρ in
theorem early_extends (key : KeyInfo) (p : PreCommit G (PrepResult G)) : ∀ {h v c m z}, h.rounds ≠ [] →
    Gives μ (coordBeforeCommit t key p h v c) m z fun y _ _ => ∀ κ h' c', y = .inr (κ, h', c') → c' = c ∧ h.rounds <+: h'.rounds := by
  induction p with
  | ask x => exact x.elim
  | done κ => exact fun _ => Gives.pure fun _ _ _ e => by cases e; exact ⟨rfl, List.prefix_refl _⟩
  | fail => exact fun _ => Gives.map (Gives.steady (I := fun _ => True) (fun _ _ _ _ _ => trivial) trivial fun _ _ _ _ => nofun)
  | send s k ih =>
    intro h v c m z ne
    rw [early_fly_eq]
    refine Gives.bind (Gives.steady (I := fun _ => True) (fun _ _ _ _ _ => trivial) trivial fun y m₁ z₁ _ => ?_)
    dsimp only
    rw [if_neg (mt List.length_eq_zero_iff.1 ne)]
    split_ifs
    · exact Gives.pure nofun
    refine Gives.bind (bound_rule fun g eg => Gives.bind (further_rule fun r z₂ _ _ _ => ?_))
    split_ifs
    · exact Gives.pure nofun
    · exact Gives.map (Gives.steady (I := fun _ => True) (fun _ _ _ _ _ => trivial) trivial fun _ _ _ _ => nofun)
    · exact (ih _ _ (by simp [RoundLog.push])).mono fun _ _ _ q κ h' c' e =>
        ⟨(q κ h' c' e).1, List.IsPrefix.trans (eg ▸ List.prefix_append _ _) (q κ h' c' e).2⟩
omit hρ in
theorem void_totals {S key K} (ht : t = .batch S key K) (ok : t.Ok) {h c} {w : World G} (hw : w.Sane Task.plan) (tied : Tied t h c m w)
    (planned : Planned) {i} (v : VoidOn t i h.gots) {o : Party G → PartyState G} (ho : ∀ j ∈ t.parties, ∀ a, w.runs[c j]? = some a →
      ∀ y ∈ h.rounds[1]?, (o j).streams = (w.own a).streams ∧ (o j).received = (y.2.priv j).received) : VoidOf K.attempts (totals t o) := by
  obtain ⟨-, hk, dis, κ, done, void⟩ := v
  have hn : t.receivers = ∅ := by rw [ht]; rfl
  have op : Opens t := ⟨ok, hn⟩
  have hon {j} (hj : j ∈ t.parties) : j ∈ t.parties \ G.corrupt := mem_sdiff.2 ⟨hj, disjoint_left.1 dis hj⟩
  have st := (member_done hk).1 done
  obtain ⟨y₀, y₁, y₂, l, e⟩ : ∃ y₀ y₁ y₂ l, h.rounds = y₀ :: y₁ :: y₂ :: l := by
    rcases e : h.rounds with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, l⟩⟩⟩
    any_goals simp [RoundLog.gots, e, Plan.stage, hn, Plan.engineStage] at st
    exact ⟨_, _, _, _, rfl⟩
  have three : 3 ≤ h.rounds.length := by simp [e]
  have haud : ∀ y ∈ h.rounds[2]?, #y.2.broadcast.audited = t.attempts ∧ y.2.broadcast.audited ⊆ range (2 * t.attempts) := fun y hy => by
    obtain rfl : y₂ = y := by simpa [e] using hy
    have : t.plan.Squared t y₂.2.broadcast := by_contra fun n => by simp [RoundLog.gots, e, Plan.stage, hn, Plan.engineStage, n] at st
    exact this.2
  let x : Party G → Response G := fun j => w.runs[c j]?.elim .quiet fun a => .disclosed (w.own a).streams a.own.2
  have run {j} (hj : j ∈ t.parties) : ∃ a, w.runs[c j]? = some a ∧ a.party = j ∧ a.transcript = h.digest t ∧ x j = .disclosed (w.own a).streams a.own.2 := by
    obtain ⟨-, a, ha, sa, da, -⟩ := tied.runs j (hon hj)
    exact ⟨a, ha, sa, da, by simp [x, ha]⟩
  have nok := namedOk_of_tied tied (by omega)
  have hc : h.Clean t x := by
    refine ⟨fun j hj => let ⟨a, _, _, _, e⟩ := run hj; ⟨_, _, e⟩, fun j hj => ?_, fun j hj => ?_, fun j hj j' hs => ?_, fun j hj => ?_⟩
    · exact absurd (mem_inter.1 hj).2 (disjoint_left.1 dis (mem_inter.1 hj).1)
    · exact absurd (mem_inter.1 hj).2 (disjoint_left.1 dis (Task.holders_subset _ ((mem_sort _).1 (List.take_subset _ _ (List.mem_toFinset.1 (mem_inter.1 hj).1)))))
    · have hj' : j' ∈ t.parties := mem_of_mem_erase hs.1
      obtain ⟨a, ha, sa, da, ea⟩ := run hj
      obtain ⟨b, hb, sb, db, eb⟩ := run hj'
      obtain ⟨-, a', ha', -, -, na⟩ := nok j (hon hj)
      obtain ⟨-, b', hb', -, -, nb⟩ := nok j' (hon hj')
      cases ha.symm.trans ha'
      cases hb.symm.trans hb'
      simp only [RoundLog.shownOwn, ea, eb, World.own, na j' (mem_sdiff.1 (hon hj')).2, nb j (mem_sdiff.1 (hon hj)).2, Option.getD_none,
        if_neg (mem_sdiff.1 (hon hj')).2, if_neg (mem_sdiff.1 (hon hj)).2, sa, sb, da, db]
      rfl
    · obtain ⟨a, ha, -, -, ea⟩ := run hj
      exact honest_replay hG op hw tied three (hon hj) ha ea
  have hA := clean_agree hk hc tied.formed (by omega)
  have hR := clean_replies hk hc tied.formed haud
  obtain ⟨K, k, u, T⟩ := K
  obtain rfl : k = 0 := by rw [ht] at hk; exact hk
  have := true_void ht hG ok hA (fun n r h1 h2 => (hR n r h1 h2).1) (i := i) (κ := κ) (by rw [← done, gotsOf, List.map_map]; rfl) void
  convert this using 1
  funext b n
  simp only [totals, through, Finset.sum_apply, Pi.smul_apply]
  refine congrArg Prod.fst (Finset.sum_congr rfl fun j hj => ?_)
  have hj' := (mem_sdiff.1 (core_plain hn hj).2).1
  obtain ⟨a, ha, -, -, ea⟩ := run hj'
  obtain ⟨e1, e2⟩ := ho j hj' a ha y₁ (by simp [e])
  have e3 : (h.shownOwn t x j).received = (y₁.2.priv j).received := by
    simp only [RoundLog.shownOwn, ea]
    rw [fold_plain hk (f := fun y : (Party G → Message G) × View G => (y.2.priv j).received)]
    simp [e]
  have e4 : (h.shownOwn t x j).streams = (w.own a).streams := by simp only [RoundLog.shownOwn, ea]
  simp only [Plan.points, PartyState.curve, e1, e2, e3, e4]
end MoulinHelped.Live
