import MoulinHelped.Live.Proof.Completes.Count
import MoulinHelped.Live.Proof.CoordinatorSame
import MoulinHelped.Live.Proof.Done
import MoulinHelped.Live.Proof.NoFinding.Lifetime
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {α β : Type} {g : Oracles} {D : Driver G} {m : CoordRuns G} {z : St (later G g)} {s s₀ : FaithfulState G}
  {t : Task G} {i : Party G} {S : Finset (Party G)}

theorem anyGives {U : Above G} {μ : Mode G (Laws U)} {z : St U} {p : Coordinator G α} : Gives μ p m z fun _ _ _ => True := Wp.trivial
theorem anyF {p : Coordinator G α} {Q : α → CoordRuns G → St (later G g) → FaithfulState G → Prop} (h : ∀ a m z s, Q a m z s) : GivesF g D p m z s Q :=
  (GivesF.of anyGives).mono fun _ _ _ _ _ => h _ _ _ _

variable (g t i) in
def Sure (P : β → Prop) : PostCommit G β → Prop
  | .ask x k => Sure P (k (x.at g))
  | .send f k => f.echo ≠ ∅ ∧ ∀ a b e, tested t f b = some e → let v := formReply t f.spread a b {}; Sure P (k v.broadcast (hubEntries f v i))
  | .done b => P b
  | .fail => False
theorem late_sure {P : β → Prop} (p : PostCommit G β) : ∀ {v x new opens c due m z}, Sure g t i P p →
    Gives (strict G g) (coordAfterCommit t i S p v x new opens c due) m z fun y _ _ => ∀ b c', y = .inr (b, c') → ∃ b', b = some b' ∧ P b' := by
  induction p with
  | fail => exact False.elim
  | done b =>
    intro v x new opens c due m z h
    rw [late_done]
    refine Gives.bind (anyGives.mono fun y _ _ _ => Gives.pure fun b' c' e => ?_)
    split_ifs at e <;> cases e <;> exact ⟨b, rfl, h⟩
  | ask y k ih =>
    intro v x new opens c due m z h
    rw [coordAfterCommit]
    refine Gives.bind (Gives.oracles_eval (noDraw_serve' ..) ?_)
    rw [eval_serve]
    exact ih _ h
  | send f k ih =>
    intro v x new opens c due m z h
    rw [late_fly]
    refine Gives.bind (anyGives.mono fun y _ _ _ => ite_gives (fun _ => Gives.pure nofun) fun _ => ite_gives (fun _ => Gives.pure nofun) fun _ => ?_)
    rcases e : tested t f (bodies y.2.1) with _ | e'
    · exact Gives.pure nofun
    · exact ite_gives (absurd · h.1) fun _ => ih _ _ (h.2 _ _ _ e)
theorem sure_load (hi : i ∈ t.parties) (key word told) :
    Sure g t i (fun p : ReadyBatch => p.key = key ∧ ∀ τ, p.image τ = none ↔ told τ = none) (openMaskedKey t i key word told) := by
  have ne : t.parties ≠ ∅ := Nonempty.ne_empty ⟨i, hi⟩
  unfold openMaskedKey
  rw [spread_bind]
  refine ⟨ne, fun a b F hF => ?_⟩
  rw [tested, if_pos (.inl rfl)] at hF
  have on (j) (hj : j ∈ t.parties) : codeword t.f (b j).toCoordinator (G.point i) = curve t.f (fun m => codeword t.f (F m) (G.point i)) (G.point j) :=
    (congrArg (codeword t.f · _) (fit_spec hF j hj)).trans (map_curve (symbolsL _ _) ..)
  obtain ⟨c, hc⟩ := fit_of_curve on
  simp only [hubEntries, spreadFlight, formReply, if_true, hc, Option.elim]
  refine ⟨ne, fun a b F hF => ?_⟩
  rw [tested, if_pos (.inl (by simp [listFlight, hi]))] at hF
  obtain ⟨c, hc⟩ := fit_of_curve (l := (formReply t false a b {}).broadcast.list) fun j hj =>
    Eq.trans (by simp [listFlight, formReply, shownAt, hj, ne]) (fit_spec hF j hj)
  change Sure g t i _ (Option.elim (fit _ _ _ _) _ _)
  erw [hc]
  exact ⟨rfl, fun τ => Option.map_eq_none_iff⟩
theorem late_open {R : CoordRuns G → St (later G g) → Prop} (hR : ∀ m z m' z', R m z → m'.missed = m.missed ∧ Same z z' → R m' z') (p : PostCommit G β) :
    ∀ {v x new c due}, (∃ f k, p.run g = .send f k) → GivesF g D (gather t v true x) m z s (fun _ m' z' _ => R m' z') →
    GivesF g D (coordAfterCommit t i S p v x new true c due) m z s fun _ m' z' _ => R m' z' := by
  induction p with
  | fail => rintro _ _ _ _ _ ⟨_, _, e⟩; cases e
  | done b => rintro _ _ _ _ _ ⟨_, _, e⟩; cases e
  | ask y k ih =>
    intro v x new c due e h
    rw [coordAfterCommit]
    refine GivesF.bind ((GivesF.alone (.oracles _) (Gives.oracles_eval (Q := fun a m' z' => a.1 = y.at g ∧ m' = m ∧ z' = z)
      (noDraw_serve' ..) ⟨by rw [eval_serve], rfl, rfl⟩)).mono ?_)
    rintro a _ _ _ ⟨⟨e', rfl, rfl⟩, rfl⟩
    rw [e']
    exact ih _ e h
  | send f k _ =>
    intro v x new c due _ h
    rw [late_fly]
    refine GivesF.bind (h.mono fun y m₁ z₁ s₁ h => GivesF.mono (Q := fun _ m' z' _ => m'.missed = m₁.missed ∧ Same z₁ z') ?_
      fun _ _ _ _ e => hR _ _ _ _ h e)
    refine Soft.ite (.pure _) (.ite (.pure _) ?_) m₁ z₁ s₁
    cases tested t f (bodies y.2.1)
    · exact .pure _
    · exact .ite (.pure _) (late_eq_lateD t i S _ _ _ _ _ _ _ ▸ .lateD _ _ _ _ _ _ _ _ _ fun _ => .next _ _ _)

variable (hG : G.Ok) (hρ : Fitting (G := G) Task.plan)
include hG hρ in
theorem void_steady : Steady (strict G g) fun z => MoulinHelped.Reached g z ∧ Void (z.1, z.2.1) := fun x z ⟨hz, a, ha, hb, hk, hd, κ, hκ, h⟩ r hr => by
  obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
  obtain ⟨b, h1, -, h2, -, -, -, -, h3, -⟩ := (grows_step hG hρ (glob hG hρ hz).sane hr).runs c a hc
  exact ⟨reached_steady x z hz r hr, b, List.mem_of_getElem? h1, h2 ▸ hb, h2 ▸ hk, h2 ▸ hd, κ, (h3 (by rw [hκ]; rfl)).trans hκ, h⟩
include hG hρ in
theorem pass_kept (hb : t.Batch) (h0 : t.slots = 0) (hz : MoulinHelped.Reached g z) {h : RoundLog G} {c κ} (tied : Tied t h c m z.1)
    (done : (t.plan.party t i).after h.gots = .done κ) (bad : ∀ j, (h.last.priv j).spoiled = ∅) {opens} :
    Gives (strict G g) (gather t h.last opens fun j => move (.reply (c j) h.last.broadcast (h.last.priv j))) m z fun _ _ z' =>
      MoulinHelped.Reached g z' ∧ ∃ a ∈ z'.1.runs, a.transcript.task = t ∧ a.result = some κ := by
  have sane := (glob hG hρ hz).sane
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG hb.1
  obtain ⟨-, σ, -, -, -, -, hσ, -⟩ := (tied.runs j₀ hj₀).run h0 sane e
  have st := (member_done h0).1 done
  have two : 2 ≤ l.length := by
    by_contra hn
    obtain ⟨σ, hσ⟩ := Plan.stage_short (P := t.plan) (t := t) (γ := h.gots) (by simp [RoundLog.gots, e]; omega)
    cases st.symm.trans hσ
  have keep {w w' : World G} (gr : w.Grows w') : (∃ a ∈ w.runs, a.transcript.task = t ∧ a.result = some κ) → ∃ a ∈ w'.runs, a.transcript.task = t ∧ a.result = some κ := by
    rintro ⟨a, ha, h1, h2⟩
    obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
    obtain ⟨b, h3, -, h4, -, -, -, -, h5, -⟩ := gr.runs c a hc
    exact ⟨b, List.mem_of_getElem? h3, h4.trans h1, (h5 (by rw [h2]; rfl)).trans h2⟩
  rw [(digest_gots (t := t) e).2.2.2] at bad ⊢
  refine (Gives.gather (fun _ z' => MoulinHelped.Reached g z' ∧ TagsStand t h y c (t.plan.sentAt t i (l.length + 1) σ).echo z'.1)
    (fun j m z => Waits t h (c j) j m z.1) (fun j x m z => ∃ a ∈ z.1.runs, a.transcript.task = t ∧ a.result = some κ)
    (fun j hj m z₁ hI hP => Gives.visit_late (Gives.move fun r hr => ?_))
    (fun m m' z₁ z' hf le hI => have s₁ := (glob hG hρ hI.1).sane; ⟨⟨reached_steady.free hf hI.1,
      hI.2.grows (free_grows hG hρ hf s₁)⟩, fun j _ y => keep (free_grows hG hρ hf s₁)⟩)
    ⟨hz, tied_ready h0 sane e tied hσ i⟩ tied.runs).mono fun y m' z' ⟨_, hI, _, _, hp⟩ => ⟨hI.1, hp j₀ hj₀⟩
  have g₁ := glob hG hρ hI.1
  have gr := grows_step hG hρ g₁.sane hr
  have mv := moves_of hG hρ hr
  refine ⟨le_grown .., ⟨reached_steady _ _ hI.1 r hr, hI.2.grows gr⟩, ?_, fun j' hj' n => ⟨fun h => h.frame mv
    (fun r p e => n (tied_inj tied hj' hj (Move.reply.inj e).1.symm)) nofun (List.subset_append_left _ _), fun y => keep gr⟩⟩
  obtain ⟨-, a, ha, sa, da, -⟩ := id hP
  rcases hears_tied h0 g₁.sane hb e ((tied.formed l.length y (by simp [e])).congr (by simp [e])) (fun hl0 => by simp [hl0] at two) hj hP hσ
    (by rw [(sentAt_echo i _ σ).1]; exact hI.2) with h' | ⟨i', hi', h'⟩
  swap
  · obtain ⟨μ', hy⟩ := mv
    exact absurd (mem_inter.1 hi').2 (clear_reply hG hρ (bad j) m z₁ r hr i'
      (congrArg Prod.fst ((answer_reply_word _ μ' _ ha h').symm.trans hy)).symm)
  rw [(member_done h0).2 st] at h'
  obtain ⟨a', b, κ', I, x⟩ := (strict_reply hr).resolve_left fun n => n.2 κ h'
  obtain rfl : a = a' := Option.some.inj (ha.symm.trans x.get)
  obtain rfl : κ = κ' := PartySteps.done.inj (Sum.inr.inj (Option.some.inj (h'.symm.trans x.hears)))
  obtain ⟨v, -, hb'⟩ := x.form
  exact ⟨b, by rw [x.runs]; exact List.mem_set (List.getElem?_eq_some_iff.1 ha).1 _, by rw [hb', heard, da]; rfl, by rw [hb']⟩
theorem early_runs (key) (p : PreCommit G (PrepResult G)) : ∀ (h : RoundLog G) v c m (z : St (later G g)), h.rounds ≠ [] →
    Gives (strict G g) (coordBeforeCommit t key p h v c) m z fun y _ _ => ∀ κ h' c', y = .inr (κ, h', c') → c' = c := by
  induction p with
  | ask x => exact x.elim
  | done => exact fun _ _ _ _ _ _ => Gives.pure fun _ _ _ e => by cases e; rfl
  | fail => exact fun h _ c _ _ _ => Gives.map (anyGives.mono fun _ _ _ _ => nofun)
  | send f k ih =>
    intro h v c m z ne
    have n : ¬ h.rounds.length = 0 := by simpa using ne
    rw [early_fly_eq]
    simp only [if_neg n]
    exact Gives.bind (anyGives.mono fun y _ _ _ => ite_gives (fun _ => Gives.pure nofun) fun _ => Gives.bind (anyGives.mono fun h₁ _ _ _ =>
      Gives.bind (anyGives.mono fun r _ _ _ => ite_gives (fun _ => Gives.pure nofun) fun _ => ite_gives
        (fun _ => Gives.map (anyGives.mono fun _ _ _ _ => nofun)) fun _ => ih _ _ _ _ _ _ _ (by simp [RoundLog.push]))))
include hG hρ in
theorem early_opened (key i) : GivesF g D (coordBeforeCommit t key (t.plan.party t i) {} {} 0) m z s
    fun y m' z' _ => ∃ c, Opened t m z c m' z' ∧ ∀ κ h' c', y = .inr (κ, h', c') → c' = c := by
  change GivesF g D (coordBeforeCommit t key (.send {} _) {} {} 0) m z s _
  rw [early_fly_eq]
  refine GivesF.bind (start_counts.mono fun y m₁ z₁ s₁ h => GivesF.mono (Q := fun u m' z' _ => (m'.missed = m₁.missed ∧ Same z₁ z') ∧
    ∀ κ h' c', u = .inr (κ, h', c') → c' = fun j => (y.2.2 j).1) (GivesF.and ?_ (GivesF.of ?_)) fun _ _ _ _ e => ⟨_, h.soft e.1, e.2⟩)
  · exact Soft.ite (.pure _) ((Soft.bound _ _).bind fun h₁ => (Soft.further _ _ _ _ _ _).bind fun r => .ite (.pure _)
      (.ite ((Soft.ending _ _).map _) (.early hG hρ _ _ _ _ _ (by simp [RoundLog.push])))) m₁ z₁ s₁
  · exact ite_gives (fun _ => Gives.pure nofun) fun _ => Gives.bind (anyGives.mono fun h₁ _ _ _ =>
      Gives.bind (anyGives.mono fun r _ _ _ => ite_gives (fun _ => Gives.pure nofun) fun _ => ite_gives
        (fun _ => Gives.map (anyGives.mono fun _ _ _ _ => nofun)) fun _ => early_runs _ _ _ _ _ _ _ (by simp [RoundLog.push])))

theorem short_open {R : CoordRuns G → St (later G g) → Prop} (hR : ∀ m z m' z', R m z → m'.missed = m.missed ∧ Same z z' → R m' z') (p : PostCommit G β) :
    ∀ {v x c}, (∃ f k, p.run g = .send f k) → GivesF g D (gather (t.among t.signers) v true x) m z s (fun _ m' z' _ => R m' z') →
    GivesF g D (fastSession t i S p v x true c) m z s fun _ m' z' _ => R m' z' := by
  induction p with
  | fail => rintro _ _ _ ⟨_, _, e⟩; cases e
  | done b => rintro _ _ _ ⟨_, _, e⟩; cases e
  | ask y k ih =>
    intro v x c e h
    rw [fastSession]
    refine GivesF.bind ((GivesF.alone (.oracles _) (Gives.oracles_eval (Q := fun a m' z' => a.1 = y.at g ∧ m' = m ∧ z' = z)
      (noDraw_serve' ..) ⟨by rw [eval_serve], rfl, rfl⟩)).mono ?_)
    rintro a _ _ _ ⟨⟨e', rfl, rfl⟩, rfl⟩
    rw [e']
    exact ih _ e h
  | send f k _ =>
    intro v x c _ h
    simp only [fastSession]
    refine GivesF.bind (h.mono fun y m₁ z₁ s₁ h => GivesF.mono (Q := fun _ m' z' _ => m'.missed = m₁.missed ∧ Same z₁ z') ?_
      fun _ _ _ _ e => hR _ _ _ _ h e)
    exact Soft.ite (.pure _) (.ite (.pure _) (.short _ _ _ _ _ _ fun _ => .onward _ _ _)) m₁ z₁ s₁
def Before : PostCommit G β → ℕ → Prop
  | .ask _ k, n => ∀ y, Before (k y) n
  | .send f k, n + 1 => (∀ v, f.step = .release v → False) ∧ ∀ r l, Before (k r l) n
  | _, _ => True
theorem before_zero (p : PostCommit G β) : Before p 0 := by
  induction p with
  | ask x k ih => exact ih
  | _ => trivial
theorem before_short (p ts msg) : Before (fastSigning t i p ts msg) 3 := by
  refine fun mu => ⟨nofun, fun r l pick => ?_⟩
  change Before (require _ >>= _) 2
  unfold require
  split_ifs
  exacts [⟨nofun, fun _ _ => ⟨nofun, fun _ _ => before_zero _⟩⟩, trivial]
def Summed (t : Task G) (n : ℕ) (l : List (RoundSeen G)) : Prop := (∀ sn ∈ l, ∀ j, (sn.view.priv j).received = 0) ∧
  ∀ e < n, (l.getD e ⟨fun _ => {}, {}, none⟩).view.broadcast.sum = ∑ j ∈ t.signers, ((l.getD e ⟨fun _ => {}, {}, none⟩).messages j).sum +
    (l.getD e ⟨fun _ => {}, {}, none⟩).fitted.getD 0 0
theorem summed_nil (n : ℕ) : Summed t n [] := ⟨nofun, fun _ _ => ((add_zero _).trans (sum_eq_zero fun _ _ => rfl)).symm⟩
theorem short_sums (nb : ¬ isKeygen s₀.t) (st : s₀.t.afterCommit = t) (hk : (t.among t.signers).parties = t.signers) {hub : OutputShares}
    (dp : hub = fun x => if x = .part then s₀.deposit else 0) (p : PostCommit G β) :
    ∀ {n v x new c m z s}, (∀ j, Alone (forgetCommands (x j))) → Before p n → Follow g D i s₀ p v s →
    GivesF g D (forgetCommands (Recording.fastSession t i S hub p v x new c 0)) m z s fun y _ _ _ => Summed t n y.2 := by
  induction p with
  | done b => intro n v x new c m z s _ _ _; simp only [Recording.fastSession, drop_bind]; exact GivesF.bind (anyF fun _ _ _ _ => GivesF.pure (summed_nil n))
  | fail => intro n v x new c m z s _ _ _; simp only [Recording.fastSession, drop_bind]; exact GivesF.bind (anyF fun _ _ _ _ => GivesF.pure (summed_nil n))
  | ask y k ih =>
    intro n v x new c m z s hx bf fo
    rw [Recording.fastSession, drop_bind, drop_oraclesS]
    refine GivesF.bind ((GivesF.alone (.oracles _) (Gives.oracles_eval (Q := fun a m' z' => a.1 = y.at g ∧ m' = m ∧ z' = z)
      (noDraw_serve' ..) ⟨by rw [eval_serve], rfl, rfl⟩)).mono ?_)
    rintro a _ _ _ ⟨⟨e', rfl, rfl⟩, rfl⟩
    rw [e']
    exact ih _ hx (bf _) fo
  | send f k ih =>
    intro n v x new c m z s hx bf fo
    rw [Recording.fastSession, drop_bind, drop_gather]
    refine GivesF.bind ((GivesF.gathered hx).mono fun ⟨a, y, at'⟩ m₁ z₁ s₁ gt => ?_)
    obtain ⟨u, l, kp, ld, rfl⟩ := gt.elim fun w hw => fo _ _ _ hw.1
    have same : (u.afterShortRound i).t = u.t ∧ (u.afterShortRound i).lead = u.lead ∧ (u.afterShortRound i).deposit = u.deposit := by
      unfold FaithfulState.afterShortRound; split <;> exact ⟨rfl, rfl, rfl⟩
    obtain ⟨sum, plus⟩ := gt.sum (by rw [same.1, l.t, st, hk])
    rw [same.1, same.2.1, same.2.2, l.t, st, kp.2, ← dp, ld] at sum
    dsimp only at sum plus ⊢
    split
    · exact GivesF.pure (summed_nil n)
    split
    next h1 =>
      rw [if_pos rfl]
      refine GivesF.pure ⟨fun sn hs j => by cases List.mem_singleton.1 hs; rfl, fun e he => ?_⟩
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      exact (bf.1 _ h1).elim
    next h1 =>
      rw [plus, if_neg Bool.false_ne_true, drop_bind]
      refine GivesF.bind ((ih _ _ (n := n - 1) (fun j => drop_onward' (c := _) _ _ ▸ .move _) ?_ (follow_next nb l kp ld h1 _ rfl)).mono
        fun q _ _ _ h => GivesF.pure ⟨fun sn hs j => (List.mem_cons.1 hs).elim (fun e => by rw [e]; rfl) (h.1 sn · j), fun e he => ?_⟩)
      · rcases n with _ | n
        exacts [before_zero _, bf.2 _ _]
      · rcases e with _ | e
        exacts [sum, h.2 e (by omega)]
variable {o : Party G → OutputShares} {key : KeyInfo} {u : ℕ → Vals} {msg : Bytes}
def AllAt (D : Driver G) (msg : Bytes) : Prop := ∀ p, D.request p = some ((List.range 32).filter (p.image · ≠ none), msg)
theorem waves_spent (hD : AllAt D msg) {br c n p signed} (h : Ready t o s₀ n p signed s) (none' : ∀ τ < 32, p.image τ = none) :
    GivesF g D (forgetCommands (Recording.sessions t br i S c n p signed)) m z (s.awaitRequest i) fun y m' z' s' =>
      y = ((none, signed), []) ∧ m' = m ∧ z' = z ∧ Over s₀ (none, signed) s' := by
  have e : (List.range 32).filter (p.image · ≠ none) = [] := List.filter_eq_nil_iff.2 fun τ hτ => by simp [none' τ (List.mem_range.1 hτ)]
  rcases n with _ | n
  · rw [FaithfulState.awaitRequest, if_pos h.fuel]; exact GivesF.pure ⟨rfl, rfl, rfl, h.over⟩
  rw [Recording.sessions, drop_bind, drop_hearS, FaithfulState.awaitRequest, if_neg (by rw [h.fuel]; nofun)]
  refine GivesF.bind (GivesF.hear fun w s₁ hw => ?_)
  obtain ⟨-, e₁⟩ := Prod.mk.inj (says_pure hw)
  simp only [h.pool, Option.elim, hD p, e] at e₁
  simp only [Driver.act, h.pool, Option.bind_some, hD p, e]
  simp only [Option.filter, ne_eq, not_true_eq_false, false_and, decide_false, Bool.false_eq_true, if_false] at e₁ ⊢
  subst e₁
  exact GivesF.pure ⟨rfl, rfl, rfl, Ready.over ⟨h.key, h.plan, h.picked, h.left, h.share, h.task, h.batch, h.fuel, rfl, h.mark, h.keep⟩⟩
theorem wave_rule (sign : SignAlike) (hD : AllAt D msg) (hG : G.Ok) (ok : t.Ok) (hn : t.receivers = ∅)
    (ho : LinedOn t fun j => Function.update (o j) .part 0) (hS : t.parties ⊆ S) (clean : Disjoint S G.corrupt) (hk : (t.among t.signers).parties = t.signers)
    {c : Party G → ℕ} {d : Transcript G} (hd : d.task = t) {br n p} (h : Ready t o s₀ (n + 1) p false s) (dp : br.hub = fun x => if x = .part then s.deposit else 0)
    (some' : ∃ τ < 32, p.image τ ≠ none)
    (ready : ∀ j ∈ t.parties \ G.corrupt, c j ∈ m.online ∧ ∃ a, z.2.1.runs[c j]? = some a ∧ a.party = j ∧ a.transcript = d ∧ a.own.2 = o j ∧ a.result = some (some p))
    (room : z.2.1.attemptsSpent + 32 ≤ G.maxAttempts) (calm : m.missed ⊆ G.corrupt) :
    GivesF g D (forgetCommands (Recording.sessions t br i S c (n + 1) p false)) m z (s.awaitRequest i) fun y m' z' s' => Bad g key u z' ∨
      (∃ b, y.1 = (none, b) ∧ Over s₀ (none, b) s') ∧
        (∃ seen, y.2 = [⟨br, c, (List.range 32).filter (p.image · ≠ none), msg, p, seen, D.fast⟩] ∧ (D.fast → Summed t 3 seen)) ∧
        m'.missed ⊆ G.corrupt ∧ z'.1.runs.map mark = z.1.runs.map mark ∧ z'.2.1.attemptsSpent ≤ z.2.1.attemptsSpent + 32 := by
  set ts := (List.range 32).filter (p.image · ≠ none) with hts
  have good : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ τ ∈ ts, p.image τ ≠ none := by
    obtain ⟨τ, h1, h2⟩ := some'
    exact ⟨List.ne_nil_of_mem (List.mem_filter.2 ⟨List.mem_range.2 h1, by simpa using h2⟩), List.pairwise_lt_range.filter _,
      fun τ hτ => by simpa using (List.mem_filter.1 hτ).2⟩
  have len : ts.length ≤ 32 := (List.length_filter_le ..).trans (by simp)
  rw [Recording.sessions, drop_bind, drop_hearS, FaithfulState.awaitRequest, if_neg (by rw [h.fuel]; nofun)]
  refine GivesF.bind (GivesF.hear fun w s₁ hw => ?_)
  obtain ⟨-, e₁⟩ := Prod.mk.inj (says_pure hw)
  simp only [h.pool, Option.elim, hD p, ← hts] at e₁
  simp only [Driver.act, h.pool, Option.bind_some, hD p, ← hts]
  rw [Option.filter, if_pos (decide_eq_true good)] at e₁ ⊢
  dsimp only at e₁ ⊢
  set p' : ReadyBatch := { p with image := fun τ => if τ ∈ ts then none else p.image τ }
  have nb : ¬ isKeygen s₁.t := e₁ ▸ h.batch
  have st : s₁.t.afterCommit = t := e₁ ▸ h.task
  let R (m' : CoordRuns G) (z' : St (later G g)) : Prop :=
    m'.missed ⊆ G.corrupt ∧ z'.1.runs.map mark = z.1.runs.map mark ∧ z'.2.1.attemptsSpent ≤ z.2.1.attemptsSpent + 32
  have hR : ∀ m z m' z', R m z → m'.missed = m.missed ∧ Same z z' → R m' z' := fun _ _ _ _ h e => ⟨e.1 ▸ h.1, e.2.1.trans h.2.1, e.2.2 ▸ h.2.2⟩
  have rest {m₂ z₂ u' seen} (l : Like { s₁ with pool := some p' } u') (cn : R m₂ z₂) (sm : D.fast → Summed t 3 seen) :
      GivesF g D (forgetCommands (do
        let a ← Recording.askCorrupt {} none
        let q ← Recording.sessions t br i S c n p' (false ∨ a.signed)
        pure (q.1, (⟨br, c, ts, msg, p, seen, D.fast⟩ : SessionRecord G) :: q.2))) m₂ z₂ { u' with phase := .tell i } fun y m' z' s' => Bad g key u z' ∨
        (∃ b, y.1 = (none, b) ∧ Over s₀ (none, b) s') ∧ (∃ seen, y.2 = [⟨br, c, ts, msg, p, seen, D.fast⟩] ∧ (D.fast → Summed t 3 seen)) ∧ R m' z' := by
    rw [drop_bind, drop_hearS]
    refine GivesF.bind (GivesF.hear fun w s₃ hw => ?_)
    obtain ⟨-, rfl⟩ := Prod.mk.inj (says_pure hw)
    subst e₁
    rw [drop_bind]
    refine GivesF.bind (GivesF.mono (waves_spent (o := o) (s₀ := s₀) hD ⟨l.key.trans h.key, l.plan.trans h.plan, l.picked.trans h.picked, l.left.trans h.left,
      (l.share nb).trans h.share, (congrArg _ l.t).trans h.task, l.t ▸ nb, l.fuel.trans (by simp [h.fuel]), l.pool,
      by simp [l.signed, h.mark, Driver.act], fun j hj => absurd (mem_inter.1 hj).2 (disjoint_left.1 clean (hS (mem_inter.1 hj).1))⟩ fun τ hτ => ?_) ?_)
    · by_cases e : τ ∈ ts
      · exact if_pos e
      · refine (if_neg e).trans (by_contra fun n => e (List.mem_filter.2 ⟨List.mem_range.2 hτ, by simpa using n⟩))
    · rintro _ _ _ s₄ ⟨rfl, rfl, rfl, ov⟩
      exact GivesF.pure (.inr ⟨⟨_, rfl, ov⟩, ⟨_, rfl, sm⟩, cn⟩)
  have primed (j) (hj : j ∈ t.parties \ G.corrupt) : Primed o d j (c j) p m z.2.1 :=
    let ⟨h1, a, h2, h3, h4, h5, h6⟩ := ready j hj; .inl ⟨h1, a, h2, h3, h4, h5, .inr (.inl h6)⟩
  rw [drop_bind]
  by_cases fast : D.fast = true
  · have ph : s₁.phase = .opening i ts msg := e₁ ▸ rfl
    have pl : s₁.pool = some p := e₁ ▸ rfl
    rw [if_pos fast, drop_map]
    have A := (brief_ruleF (g := g) (D := D) (m := m) (z := z) (plus := 0) fast clean hk hS hd good.2.2 ph pl st nb primed).and
      (short_open (R := R) hR _ ⟨_, _, rfl⟩ ((brief_counts (t := t) hk.le good (by omega) fun j hj =>
        let ⟨_, a, h2, h3, h4, _, h6⟩ := ready j (sdiff_subset_sdiff (hk.le.trans t.keepers_old) (Subset.refl _) hj); ⟨a, h2, h3, h4 ▸ hd, h6⟩).mono
          fun _ _ _ _ h => ⟨h.2.2 calm, by rw [h.1], by omega⟩))
    rw [← drop_fast t i S br.hub _ _ _ _ _ 0 _ fun j => drop_brief' _ _ _ _] at A
    refine GivesF.bind (GivesF.map (((GivesF.of_map A).and (short_sums (s₀ := { s₁ with pool := some p' }) nb st hk (e₁ ▸ dp) _
      (fun j => drop_brief' (c := _) _ _ _ ▸ .move _) (before_short p ts msg) (st ▸ follow_open fast ph pl nb {}))).mono
      fun ⟨y, seen⟩ m₂ z₂ s₂ ⟨⟨h₂, cn⟩, sm⟩ => ?_))
    obtain ⟨rfl, -, u', l, -, rfl⟩ := h₂.resolve_left fun off => off cn.1
    exact rest l cn fun _ => sm
  have six : D.fast = false := eq_false_of_ne_true fast
  rw [if_neg fast]
  refine GivesF.bind (GivesF.mono (GivesF.of_map (drop_late t i S _ _ _ _ _ _ _ _ _ (fun j => drop_wave' _ _ _) ▸ GivesF.and
    (late_eq_lateD t i S _ _ _ _ _ _ _ ▸ late_ruleF (s₀ := { s₁ with pool := some p' }) (wv := true) (fun _ => none) _ hS true
      (fun e => absurd e nb) (fun _ => ⟨e₁ ▸ h.task, fun _ _ => False.elim⟩) _ (door_wave (key := key) (u := u) ts msg hd good.2.2 primed)
      (fun _ => .move _) (fun _ => clear_wave)
      (fun said w s' _ hs => ?_) nofun (sign G g t i o p ts msg hG ok hn ho) (.inr (signing_flies ..)) (fun y hy => ?_) rfl)
    (late_open (R := R) hR _ (signing_flies ..)
      ((wave_counts good (by omega) fun j hj => let ⟨_, a, h2, h3, h4, _, h6⟩ := ready j hj; ⟨a, h2, h3, h4 ▸ hd, h6⟩).mono
        fun _ _ _ _ h => ⟨h.2.2 calm, by rw [h.1], by omega⟩)))) fun y m₂ z₂ s₂ ⟨h₂, cn⟩ => ?_)
  · subst e₁
    simp only [Says, FaithfulState.step, Option.elim, h.task, six, Bool.false_eq_true, if_false] at hs
    have e := says_goOn hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    refine ⟨_, ?_, rfl, rfl⟩
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun n => if_neg n⟩, fun _ => rfl,
      fun j hj => ⟨h.keep j hj, rfl, fun e => absurd e h.batch⟩⟩
  · cases hy; exact Nat.lt_succ_self _
  rcases h₂ with bad | ⟨-, off⟩ | h₂
  · exact (GivesF.of (Gives.steady (bad_steady key u) bad fun _ _ _ h => h)).mono fun _ _ _ _ => .inl
  · exact absurd cn.1 off
  rcases y with y | ⟨b, c', seen⟩
  · exact h₂.elim
  obtain ⟨-, -, lead, q, u', ri, rfl, fin⟩ := h₂
  rcases b with _ | b
  swap
  · exact fin.2.1.elim
  have tell : u'.placed true i = { u' with phase := .tell i } := by
    rcases fin with e | ⟨f, k, e, e0⟩
    · exact waved_last (f := {}) (k := fun _ _ => .fail) (.inl ((ri.lead nb).trans e))
    · exact waved_last (.inr ⟨(ri.lead nb).trans e, e0⟩)
  rw [tell]
  exact rest ri.like cn fun e => absurd e fast
end MoulinHelped.Live
