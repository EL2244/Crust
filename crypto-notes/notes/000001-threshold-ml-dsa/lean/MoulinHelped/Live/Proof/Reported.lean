import MoulinHelped.Live.Network
import MoulinHelped.Live.Proof.Commit
import MoulinHelped.Live.Proof.CoordinatorSame
import MoulinHelped.Live.Proof.Link.AfterCommit
import MoulinHelped.Live.Proof.NoFinding.Alike
import MoulinHelped.Live.Proof.NoFinding.Key
import MoulinHelped.Live.Proof.NoFinding.Opens
open MoulinMajority
open Common Common.Hop
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {α β γ δ : Type} {g : Oracles} {D : Driver G} {m : CoordRuns G} {z : St (Mid G g)}

variable (g) in
def WpQ : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α → St (Mid G g) → (α → St (Mid G g) → Prop) → Prop
  | .ret a, z, Q => Q a z
  | .draw p k, z, Q => ∀ b ∈ p.support, WpQ (k b) z Q
  | .ask (.inl x) k, z, Q => ∀ r ∈ (step Task.plan (midMode g) x z).support, WpQ (k r.1) r.2 Q
  | .ask (.inr _) k, z, Q => ∀ a : CorruptReply G, (a.spoil = fun _ => ∅) → a.mute = ∅ → WpQ (k a) z Q
def isEarly : Move G ⊕ CoordRuns G × View G → Bool | .inl (.online _) | .inl .look | .inr _ => false | _ => true
section
variable {p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α} {Q Q' : α → St (Mid G g) → Prop}
theorem WpQ.mono (h : WpQ g p z Q) (hQ : ∀ a z', Q a z' → Q' a z') : WpQ g p z Q' := by
  induction p generalizing z with
  | ret a => exact hQ _ _ h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => rcases x with x | x; exacts [fun r hr => ih _ (h r hr), fun a e e' => ih _ (h a e e')]
theorem WpQ.bind {f : α → Prog _ _ β} {Q : β → St (Mid G g) → Prop} (h : WpQ g p z fun a z' => WpQ g (f a) z' Q) : WpQ g (p.bind f) z Q := by
  induction p generalizing z with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => rcases x with x | x; exacts [fun r hr => ih _ (h r hr), fun a e e' => ih _ (h a e e')]
theorem WpQ.and (h : WpQ g p z Q) (h' : WpQ g p z Q') : WpQ g p z fun a z' => Q a z' ∧ Q' a z' := by
  induction p generalizing z with
  | ret a => exact ⟨h, h'⟩
  | draw p k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih => rcases x with x | x; exacts [fun r hr => ih _ (h r hr) (h' r hr), fun a e e' => ih _ (h a e e') (h' a e e')]
theorem WpQ.of (h : Wp (midMode g) p z Q) : WpQ g p z Q := by
  induction p generalizing z with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => rcases x with x | x; exacts [fun r hr => ih _ (h r hr), fun a _ _ => ih _ (h a z .refl)]
theorem online_same (y : OnlineMove G) : step Task.plan (midMode g) (.online y) z = step Task.plan (strict G g) (.online y) z := by
  rw [step_after]; erw [step_after]
  change PMF.map _ ((fixed g (State.answer midHooks y z.2.1)).map _) = PMF.map _ ((fixed g (State.answer realHooks y z.2.1)).map _)
  rw [show State.answer midHooks y z.2.1 = State.answer realHooks y z.2.1 from answer_wide _ (fun _ => drawWideMask) y _]
  rfl
theorem WpQ.late (hp : Law.Calls isEarly p 0) (h : Wp (strict G g) p z Q) : WpQ g p z Q := by
  induction p generalizing z with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (hp b hb) (h b hb)
  | ask x k ih =>
    rcases x with x | x
    · refine fun r hr => ih _ (Law.calls_mono (hp.2 _) (Nat.sub_le ..)) (h r ?_)
      cases x with
      | online y => exact online_same y ▸ hr
      | look => rw [step_look] at hr; erw [step_look]; exact hr
      | _ => exact absurd hp.1 (by simp [isEarly])
    · exact fun a _ _ => ih _ (hp.2 _) (h a z .refl)
theorem via_supportM (p : X α) : ∀ r ∈ (lawWith (step Task.plan (midMode g)) (p.via fun x => call (Move.online (.ora x))) z).support,
    r.2 = z ∧ r.1 ∈ (fixed g p).support := by
  induction p with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨rfl, (PMF.mem_support_pure_iff ..).2 rfl⟩
  | draw p k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ⟨(ih b r hr).1, (PMF.mem_support_bind_iff ..).2 ⟨b, hb, (ih b r hr).2⟩⟩
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [late_eqM hy] at hr
    exact ih _ r hr
theorem WpQ.sound {H : (x : Move G ⊕ CoordRuns G × View G) → FaithfulState G → Prog (Move G) Move.Reply (Two Move.Reply (fun _ => CorruptReply G) x × FaithfulState G)}
    (hl : ∀ x s, H (.inl x) s = (·, s) <$> call x) (ha : ∀ x s, H (.inr x) s = s.answer D x.2) (h : WpQ g p z Q) (s : FaithfulState G) :
    ∀ r ∈ (lawWith (step Task.plan (midMode g)) (p.serve H s) z).support, Q r.1.1 r.2 := by
  induction p generalizing z s with
  | ret a => intro r hr; rw [Prog.serve, lawWith, PMF.support_pure] at hr; subst hr; exact h
  | draw p k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (h b hb) s r hr
  | ask x k ih =>
    intro r hr
    rw [Prog.serve, lawWith_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases x with x | x
    · rw [hl] at hy
      obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      have e : y = ((u.1, s), u.2) := (PMF.mem_support_pure_iff ..).1 hy
      subst e
      exact ih _ (h u hu) s r hr
    · rw [ha] at hy
      obtain ⟨e, hy⟩ := via_supportM _ y hy
      rw [fixed_map, PMF.mem_support_map_iff] at hy
      obtain ⟨⟨w, s'⟩, -, e'⟩ := hy
      rw [e, ← e'] at hr
      exact ih _ (h _ rfl rfl) s' r hr
end
variable (g) in
def GivesQ (p : Coordinator G α) (m : CoordRuns G) (z : St (Mid G g)) (Q : α → CoordRuns G → St (Mid G g) → Prop) : Prop := WpQ g (p m) z fun r => Q r.1 r.2
section
variable {p : Coordinator G α} {Q Q' : α → CoordRuns G → St (Mid G g) → Prop}
theorem GivesQ.mono (h : GivesQ g p m z Q) (hQ : ∀ a m' z', Q a m' z' → Q' a m' z') : GivesQ g p m z Q' := WpQ.mono h fun _ _ => hQ _ _ _
theorem GivesQ.and (h : GivesQ g p m z Q) (h' : GivesQ g p m z Q') : GivesQ g p m z fun a m' z' => Q a m' z' ∧ Q' a m' z' := WpQ.and h h'
theorem GivesQ.pure {a : α} (h : Q a m z) : GivesQ g (Pure.pure a) m z Q := h
theorem GivesQ.bind {f : α → Coordinator G β} {Q : β → CoordRuns G → St (Mid G g) → Prop} (h : GivesQ g p m z fun a m' z' => GivesQ g (f a) m' z' Q) :
    GivesQ g (p >>= f) m z Q := WpQ.bind h
theorem GivesQ.of (h : Gives (midMode g) p m z Q) : GivesQ g p m z Q := WpQ.of h
theorem GivesQ.ite {c : Prop} [Decidable c] {p p' : Coordinator G α} (h : c → GivesQ g p m z Q) (h' : ¬ c → GivesQ g p' m z Q) :
    GivesQ g (if c then p else p') m z Q := by
  split_ifs with e
  exacts [h e, h' e]
theorem lost_keepsQ (h : z.2.2 = true) : GivesQ g p m z fun a m' z' => z'.2.2 = true ∨ Q a m' z' :=
  (GivesQ.of (Gives.steady (I := fun z => z.2.2 = true) (fun x z hz r hr => mid_lost_stays x z hz r hr) h fun _ _ _ h => h)).mono fun _ _ _ => .inl
def Later (p : Coordinator G α) : Prop := ∀ m, Law.Calls isEarly (p m) 0
theorem Later.bind {f : α → Coordinator G β} (h : Later p) (hf : ∀ a, Later (f a)) : Later (p >>= f) := fun m =>
  Law.calls_bind.2 (Law.spends_of_calls (h m) le_rfl fun a n _ => Law.calls_mono (hf a.1 a.2) (Nat.zero_le n))
theorem Later.after (x : OnlineMove G) : Later (move (.online x)) := fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem Later.each {n : ℕ} {f : Fin n → Coordinator G α} (h : ∀ j, Later (f j)) : Later (Common.each n f) := by
  induction n with
  | zero => exact fun _ => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ _ => trivial
variable {t : Task G} {v : View G} {opens : Bool} {x : Party G → Coordinator G (Response G)}
theorem Later.visits (h : ∀ j, Later (x j)) : Later (Live.visits t x) := Later.each fun j => by
  have look : Later (move (G := G) .look) := fun _ => ⟨le_rfl, fun _ => trivial⟩
  split_ifs
  · exact look.bind fun _ => (Later.after _).bind fun _ => (h j).bind fun _ => look.bind fun _ => (Later.after _).bind fun _ _ => trivial
  · exact fun _ => trivial
theorem Later.gather (h : ∀ j, Later (x j)) : Later (MoulinHelped.gather t v opens x) :=
  Later.bind (p := Live.visits t x) (.visits h) fun _ _ => ⟨le_rfl, fun _ => trivial⟩
theorem GivesQ.late (hp : Later p) (h : Gives (strict G g) p m z Q) : GivesQ g p m z Q := WpQ.late (hp m) h
theorem GivesQ.gather {R : (Party G → Response G × ℕ × ℕ) → St (Mid G g) → Prop} (h : GivesQ g (visits t x) m z fun y _ z' => R y z') :
    GivesQ g (MoulinHelped.gather t v opens x) m z fun y _ z' => (y.1.spoil = fun _ => ∅) ∧ y.1.mute = ∅ ∧
      ∃ y₁, R y₁ z' ∧ ∀ j ∉ G.corrupt, y₁ j = (y.2.1 j, y.2.2 j) :=
  GivesQ.bind (p := visits t x) (h.mono fun y _ _ h₁ a e e' => ⟨e, e', y, h₁, fun j hj => Prod.ext (by simp [e', hj]) rfl⟩)
end

variable {t : Task G} {o : Party G → OutputShares} {i : Party G}
variable (g t i o) in
def AlikeW (fin : β → (Party G → PostCommit G γ) → Prop) : PostCommit G β → (Party G → PostCommit G γ) → Prop
  | .ask x k, q => AlikeW fin (k (x.at g)) q
  | .send s k, q => s.echo ⊆ t.parties ∧ ∃ (s' : Party G → Outgoing G OutputShares) (k' : Party G → Broadcast G → (Party G → Vals) → PostCommit G γ),
      (∀ j, (q j).run g = .send (s' j) (k' j) ∧ (j ∈ t.parties → Shaped t s (s' j) j ((s' j).body (o j)))) ∧
      ∀ a b f, tested t s b = some f → let v := formReply t s.spread a b {}
        AlikeW fin (k v.broadcast (hubEntries s v i)) fun j => k' j v.broadcast (hubEntries s v j)
  | .done b, q => fin b q
  | .fail, _ => True
section
variable {fin : β → (Party G → PostCommit G γ) → Prop}
theorem AlikeW.map (ψ : γ → δ) {fin' : β → (Party G → PostCommit G δ) → Prop} (hf : ∀ b q, fin b q → fin' b fun j => ψ <$> q j)
    {p : PostCommit G β} {q : Party G → PostCommit G γ} (h : AlikeW g t o i fin p q) : AlikeW g t o i fin' p fun j => ψ <$> q j := by
  induction p generalizing q with
  | ask x k ih => exact ih _ h
  | fail => trivial
  | done b => exact hf b q h
  | send s k ih =>
    obtain ⟨h1, s', k', h2, h3⟩ := h
    exact ⟨h1, s', fun j r l => ψ <$> k' j r l, fun j => ⟨by rw [run_map_late, (h2 j).1]; rfl, (h2 j).2⟩, fun a b f e => ih _ _ (h3 a b f e)⟩
theorem alike_listW {x₀ : OutputShares → Vals} {x : Party G → OutputShares → Vals} {step} {step' : Party G → Step} {k : (ℕ → Vals) → PostCommit G β}
    {k' : Party G → (ℕ → Vals) → PostCommit G γ} (h : ∀ c, AlikeW g t o i fin (k c) (k' · c)) :
    AlikeW g t o i fin (.send (listFlight t i x₀ step) fun _ l => (fit G.point t.parties t.f l).elim .fail k)
      fun j => .send (listFlight t j (x j) (step' j)) fun _ l => (fit G.point t.parties t.f l).elim .fail (k' j) := by
  refine ⟨Subset.refl _, _, _, fun j => ⟨rfl, fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩⟩, fun a b f _ => ?_⟩
  simp only [hubEntries, listFlight, Bool.false_eq_true, if_false]
  cases fit G.point t.parties t.f (formReply t false a b {}).broadcast.list
  · trivial
  · exact h _
theorem keyAlikeW (ok : t.Ok) (hn : t.receivers = ∅) (rid r) (no of : ℕ) : AlikeW g t o i (fun _ q => ∃ K sh, ∀ j, q j = stores t K sh) (keyTests t i rid r)
    fun j => (fun _ => none) <$> keyRest t j rid no of r := by
  refine AlikeW.map (fin := fun _ q => ∃ K sh, ∀ j, q j = storing t.parties K sh) (q := fun j => keyRest t j rid no of r) _
    (fun _ q ⟨K, sh, h⟩ => ⟨K, sh, fun j => show (fun _ => none) <$> q j = _ by rw [h j]; rfl⟩) ?_
  simp only [keyTests, keyRest_eq, opened_bind]
  refine alike_listW fun c => ?_
  simp only [spread_bind']
  refine ⟨Subset.refl _, _, _, fun j => ⟨rfl, fun _ => ⟨rfl, rfl, fun i hi => if_pos hi⟩⟩, fun a b F hF => ?_⟩
  rw [tested, if_pos (.inl rfl)] at hF
  have own (j : Party G) : ∃ c, fit G.point t.parties t.f (fun i => codeword t.f (b i).toCoordinator (G.point j)) = some c :=
    fit_of_curve (c := fun m => codeword t.f (F m) (G.point j)) fun i hi =>
      (congrArg (codeword t.f · _) (fit_spec hF i hi)).trans (map_curve (symbolsL _ _) ..)
  choose e he using own
  simp only [hubEntries, spreadFlight, formReply, if_true, he, Option.elim]
  refine alike_listW fun c => ?_
  simp only [st_require_bind]
  split_ifs
  rotate_left
  exacts [trivial, trivial, by
    simp only [tested_eq, testedKey, testedGap, testedTest, tagList_eq ok hn, PartySteps.st_bind_assoc]
    simp only [opened_bind]
    refine alike_listW fun _ => ?_
    refine alike_listW fun _ => ?_
    refine alike_listW fun _ => ?_
    refine alike_listW fun _ => ?_
    simp only [st_require_bind]
    unfold require
    split_ifs
    exacts [⟨_, _, fun _ => rfl⟩, trivial]]
end

variable {key : KeyInfo} {d : Transcript G} {c : Party G → ℕ}
theorem wentQ (hn : G.members key.committee = ∅) {v q} {x : Party G → Coordinator G (Response G)} (door : Door t g o d key 0 v x false false c none True q m z)
    (hx : ∀ j, Later (x j)) (cl : ∀ j, Clear g (x j)) (does : Does g t o q x m z) :
    GivesQ g (gather t v false x) m z fun y m' z' => z'.2.2 = true ∨ (y.1.spoil = fun _ => ∅) ∧
      ∀ j ∈ t.parties \ G.corrupt, Settled o d j (c j) ((q j).run g) (y.2.1 j) m' z'.2.1 ∧ Did t o q j z'.2.1 := by
  refine ((GivesQ.late (.gather hx) door).and (GivesQ.gather (R := fun y z' => (∀ j ∈ t.parties \ G.corrupt, ∀ i, (y j).1 = .complaint i → i ∉ G.corrupt) ∧
    ∀ j ∈ t.parties \ G.corrupt, (∃ i, (y j).1 = .complaint i) ∨ Did t o q j z'.2.1) (GivesQ.late (.visits hx) ((clear_visits cl).and does)))).mono
    fun y m' z' ⟨⟨_, h⟩, sp, mu, y₁, ⟨un, dd⟩, same⟩ => h.imp (·.resolve_right (by simp [hn])) fun ⟨said, hd, raw⟩ => ⟨sp, fun j hj => ?_⟩
  have hc := (mem_sdiff.1 hj).2
  have sd : y.2.1 j = said j := by rw [hd.1 j, mu]; simp [hc]
  have e : (y₁ j).1 = said j := by rw [same j hc]; exact sd
  rcases raw j hj with h | ⟨⟨i', hi', h⟩, -⟩ | h
  · cases h.1
  · exact absurd (mem_inter.1 hi').2 (un j hj i' (e.trans h))
  · exact ⟨sd ▸ h.2.2, (dd j hj).resolve_left fun ⟨i, e'⟩ => settled_word h.2.2 i (e.symm.trans e')⟩
theorem late_ruleQ (hn : G.members key.committee = ∅) (fin : β → (Party G → PostCommit G (Option ReadyBatch)) → Prop) (keep : Bool) (p : PostCommit G β) :
    ∀ {v x due d q m z}, Door t g o d key 0 v x false false c none True q m z → (∀ j, Later (x j)) → (∀ j, Clear g (x j)) →
    Does g t o q x m z → AlikeW g t o i fin p q →
    GivesQ g (coordAfterCommitWith keep t i t.parties p v x false false c due) m z fun y m' z' => z'.2.2 = true ∨ ∀ b c', y = .inr (some b, c') →
      ∃ q d, fin b q ∧ ∀ j ∈ t.parties \ G.corrupt, (∃ x, Settled o d j (c j) ((q j).run g) x m' z'.2.1) ∧ Did t o q j z'.2.1 := by
  induction p with
  | done b =>
    intro v x due d q m z door hx cl does alike
    rw [lateD_done]
    refine GivesQ.bind ((wentQ hn door hx cl does).mono fun y m' z' h => GivesQ.pure (h.imp_right fun h b' c' e => ?_))
    obtain ⟨rfl, -⟩ : b = b' ∧ True := by split_ifs at e <;> cases e <;> exact ⟨rfl, trivial⟩
    exact ⟨q, d, alike, fun j hj => ⟨⟨_, (h.2 j hj).1⟩, (h.2 j hj).2⟩⟩
  | fail =>
    intro v x due d q m z door hx cl does _
    rw [lateD_fail]
    refine GivesQ.bind ((wentQ hn door hx cl does).mono fun y m' z' _ => GivesQ.pure (.inr fun b' c' e => ?_))
    split_ifs at e <;> cases e
  | ask y k ih =>
    intro v x due d q m z door hx cl does alike
    rw [coordAfterCommitWith]
    refine GivesQ.bind (GivesQ.of (givesM_oracles (noDraw_serve' ..) ?_))
    rw [eval_serve]
    exact ih _ door hx cl does alike
  | send f k ih =>
    intro v x due d q m z door hx cl does alike
    rw [lateD_fly]
    refine GivesQ.bind ((wentQ hn door hx cl does).mono fun y m₁ z₁ h => ?_)
    rcases h with lost | ⟨sp, h⟩
    · exact lost_keepsQ lost
    obtain ⟨sub, s', k', h', next⟩ := alike
    refine GivesQ.ite (fun _ => GivesQ.pure (.inr nofun)) fun _ => GivesQ.ite (fun _ => GivesQ.pure (.inr nofun)) fun _ => ?_
    rcases e : tested t f (bodies y.2.1) with _ | c'
    · exact GivesQ.pure (.inr nofun)
    refine GivesQ.ite (fun _ => GivesQ.pure (.inr nofun)) fun _ => ?_
    have flown (j) (hj : j ∈ t.parties \ G.corrupt) : Settled o d j (c j) (.send (s' j) (k' j)) (y.2.1 j) m₁ z₁.2.1 := (h' j).1 ▸ (h j hj).1
    have hb (j) (hj : j ∈ t.parties \ G.corrupt) : bodies y.2.1 j = (s' j).body (o j) := by
      obtain ⟨-, a, -, -, -, -, e, -⟩ := flown j hj
      rw [bodies, e]; rfl
    have sh (j) (hj : j ∈ t.parties \ G.corrupt) := (h' j).2 (mem_sdiff.1 hj).1
    exact ih _ _ (door_next y.1 sub trivial sh hb nofun fun j hj => ⟨nofun, _, flown j hj⟩) (fun _ => .after _)
      (fun _ => clear_next (by simp [formReply, sp])) (does_next y.1 sub sh hb fun j hj => ⟨_, flown j hj⟩) (next y.1 _ c' e)

theorem early_ruleM (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (op : Opens t) (key : KeyInfo) (p : PreCommit G (PrepResult G)) :
    ∀ (h : RoundLog G) c m (z : St (Mid G g)), z.1.Sane Task.plan → p = (t.plan.party t i).after h.gots → (h.rounds = [] ∨ Tied t h c m z.1) →
    Gives (midMode g) (coordBeforeCommit t key p h h.last c) m z fun y m' z' => ∀ κ h c, y = .inr (κ, h, c) →
      Tied t h c m' z'.1 ∧ (t.plan.party t i).after h.gots = .done κ := by
  have any {p : Coordinator G (Finding G)} {m} {z : St (Mid G g)} : Gives (midMode g) (Sum.inl <$> p) m z fun y m' z' =>
      ∀ κ h c, y = .inr (κ, h, c) → Tied t h c m' z'.1 ∧ (t.plan.party t i).after h.gots = .done κ :=
    Gives.map (Gives.steady (I := fun _ => True) (fun _ _ _ _ _ => trivial) trivial fun _ _ _ _ => nofun)
  induction p with
  | ask x k => exact x.elim
  | done κ =>
    intro h c m z _ e tied
    refine Gives.pure fun _ _ _ e₀ => ?_
    cases e₀
    refine ⟨tied.resolve_left fun e' => ?_, e.symm⟩
    simp only [RoundLog.gots, e', List.map_nil, PartySteps.after_nil] at e
    cases e
  | fail => exact fun _ _ _ _ _ _ _ => any
  | send s k ih =>
    intro h c m z hz e tied
    rw [early_fly_eq]
    refine Gives.bind ((hand_rule_o hG hρ op hz tied ⟨s, k, e.symm⟩).both (sane_steady hG hρ) hz fun y m₁ z₁ hz₁ ⟨_, _, h2⟩ => ?_)
    dsimp only at h2 ⊢
    generalize (if h.rounds.length = 0 then fun j => (y.2.2 j).1 else c) = c' at h2 ⊢
    by_cases hs : (sortMessages t y.2.1 Sends).Nonempty
    · rw [if_pos hs]; exact Gives.pure nofun
    rw [if_neg hs]
    refine Gives.bind (bound_rule fun h₁ e₁ => Gives.bind (further_rule fun r z₂ e₂ nn ww => ?_))
    have ef : (h₁.push (bodies y.2.1) (h₁.reply t y.1 (bodies y.2.1) r h.rounds.length)).rounds =
        h.rounds ++ [(bodies y.2.1, h₁.reply t y.1 (bodies y.2.1) r h.rounds.length)] := by rw [RoundLog.push, e₁]
    have tied' := h2 hs _ _ ef (reply_formed e₁ _ _ _ ww) fun h0 => by rw [reply_r]; exact nn h0
    obtain ⟨g1, g2, g3, g4⟩ := digest_gots (t := t) ef
    have g5 : (h₁.push (bodies y.2.1) (h₁.reply t y.1 (bodies y.2.1) r h.rounds.length)).gots.dropLast = h.gots := by
      simp [RoundLog.gots, ef]
    rw [← e₂] at hz₁ tied'
    split_ifs with a1 a2
    · exact Gives.pure nofun
    · exact any
    · have := ih _ _ _ c' m₁ z₂ hz₁ (by rw [g3, g1, g5, PartySteps.after_append, ← e]; exact (PartySteps.after_nil _).symm) (.inr tied')
      rwa [g4] at this
def madeIn (l : List (SessionId G)) (no : ℕ) : ℕ := (l.take no).countP (·.1 matches .keygen _)
theorem door_keyM (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {ρ} (ht : t = .keygen ρ) (op : Opens t) (sane : z.1.Sane Task.plan) {h : RoundLog G}
    (tied : Tied t h c m z.1) {κ : PrepResult G} (done : (t.plan.party t i).after h.gots = .done κ) : ∃ no of, ∃ d : Transcript G,
      Gives (midMode g) (gather t h.last false fun j => move (.reply (c j) h.last.broadcast (h.last.priv j))) m z fun y m' z' =>
        ∃ said, Heard t false y said m' ∧ ∀ j ∈ t.parties \ G.corrupt, Blames t j (said j) ∨ ∃ K,
          Settled (fun _ => K) d j (y.2.2 j).2 ((fun _ => none) <$> keygenFinish t j (h.rounds.head?.elim 0 (·.2.broadcast.sid)) no of) (said j) m' z'.2.1 := by
  have h0 : t.slots = 0 := by rw [ht]; rfl
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG op.1
  obtain ⟨a₀, σ, -, -, -, -, hσ, -⟩ := (tied.runs j₀ hj₀).run h0 sane e
  have st := (member_done h0).1 done
  have two : 2 ≤ l.length := by
    by_contra hn
    obtain ⟨σ, hσ⟩ := Plan.stage_short (P := t.plan) (t := t) (γ := h.gots) (by simp [RoundLog.gots, e]; omega)
    cases st.symm.trans hσ
  obtain ⟨d, hd⟩ : ∃ d : Transcript G, d = ⟨t, y.2.broadcast :: (h.digest t).past⟩ := ⟨_, rfl⟩
  have dt : d.task = t := by rw [hd]
  obtain ⟨I, hI₀⟩ : ∃ I, d.sid = some I := Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 (by rw [hd]; simp))
  have rid : h.rounds.head?.elim 0 (·.2.broadcast.sid) = (d.reply 1).sid := by
    have : d.past.reverse = h.rounds.map (·.2.broadcast) := by simp [hd, RoundLog.digest, e]
    rw [Transcript.reply, this, List.getD_eq_getElem?_getD, List.getElem?_map, List.head?_eq_getElem?]
    cases h.rounds[0]? <;> rfl
  obtain ⟨L₀, hL₀⟩ : ∃ L₀, L₀ = z.1.committed.map (·.1) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = if I ∈ L₀ then L₀ else L₀ ++ [I] := ⟨_, rfl⟩
  have inL : I ∈ L := by rw [hL]; split_ifs with h; exacts [h, by simp]
  obtain ⟨q, hq⟩ : ∃ q : Party G → PostCommit G (Option ReadyBatch), ∀ j,
    (fun _ => none) <$> keygenFinish t j (d.reply 1).sid (L.idxOf I) (madeIn L (L.idxOf I)) = q j := ⟨_, fun _ => rfl⟩
  refine ⟨L.idxOf I, madeIn L (L.idxOf I), d, ?_⟩
  rw [(digest_gots (t := t) e).2.2.2, rid]
  simp only [hq]
  refine (Gives.gather (fun m z' => z'.1.Sane Task.plan ∧ TagsStand t h y c (t.plan.sentAt t i (l.length + 1) σ).echo z'.1 ∧
      (2 ≤ h.rounds.length → NamedOk t h c m z'.1))
    (fun j m z' => Waits t h (c j) j m z'.1 ∧ (z'.1.committed.map (·.1) = L₀ ∨ z'.1.committed.map (·.1) = L))
    (fun j x m (z : St (Mid G g)) => Blames t j x.1 ∨ ∃ K, Settled (fun _ => K) d j x.2.2 (q j) x.1 m z.2.1)
    (fun j hj m z₁ hI hP => givesM_visit (Gives.move fun r hr => ?_))
    (fun m m' z₁ z' hf le hI => ⟨⟨(sane_steady hG hρ).free hf hI.1, hI.2.1.grows (free_grows hG hρ hf hI.1),
      fun two => NamedOk.mono (hI.2.2 two) (fun c' hc' a ha => free_frame hG hρ hf hc' ha) le.1⟩,
      fun j _ y => Or.imp_right fun ⟨u, h⟩ => ⟨u, h.keep (spares_freeM hf) le.2.1 h.1⟩⟩)
    ⟨sane, tied_ready h0 sane e tied hσ i, namedOk_of_tied tied⟩ fun j hj => ⟨tied.runs j hj, .inl hL₀.symm⟩).mono
      fun y m' z' ⟨_, _, said, hd, hp⟩ => ⟨said, hd, hp⟩
  obtain ⟨hP, hpass⟩ := hP
  have gr := grows_step hG hρ hI.1 hr
  have mv := moves_of hG hρ hr
  obtain ⟨-, a, ha, sa, da, -⟩ := id hP
  have cross {a' b κ' I' x} (x' : CrossesM z₁ (c j) y.2.broadcast (y.2.priv j) a' b κ' I' x r.2) : b.transcript = d ∧ b.party = j ∧ I' = I ∧
      r.2.1.committed.map (·.1) = L := by
    obtain rfl : a = a' := Option.some.inj (ha.symm.trans x'.get)
    obtain ⟨v, -, hb'⟩ := x'.form
    have db : b.transcript = d := by rw [hb', heard, da, hd]; rfl
    obtain rfl : I' = I := Option.some.inj (x'.rid.symm.trans (db ▸ hI₀))
    refine ⟨db, by rw [hb']; exact sa, rfl, ?_⟩
    have mem : (z₁.1.committed.lookup I').isSome ↔ I' ∈ z₁.1.committed.map (·.1) := by simp [List.lookup_isSome_iff]
    rcases x'.first with ⟨h1, h2, -⟩ | ⟨h1, ⟨v, h2⟩, -⟩ <;> rcases hpass with e | e
    · rw [h2, hL, if_pos (e ▸ mem.1 h1), e]
    · rw [h2, e]
    · have n : I' ∉ L₀ := fun n => by have := mem.2 (e ▸ n); rw [h1] at this; cases this
      rw [h2, hL, if_neg n, ← e]; simp
    · have := mem.2 (e ▸ inL); rw [h1] at this; cases this
  have pass : r.2.1.committed.map (·.1) = L₀ ∨ r.2.1.committed.map (·.1) = L := by
    rcases mid_reply hr with ⟨n, -⟩ | ⟨a', b, κ', I', x⟩
    · rw [n.passed]; exact hpass
    · exact .inr (cross x).2.2.2
  refine ⟨le_grown .., ⟨sane_steady hG hρ _ _ hI.1 r hr, hI.2.1.grows gr, fun two' => NamedOk.mono (NamedOk.reply (hI.2.2 two') hj (fun a' ha' => by
      cases ha.symm.trans ha'
      intro e'
      have := (digest_gots (t := t) e).2.1
      rw [← da, e'] at this
      simp at this; omega) mv) (fun _ _ _ => id) (List.subset_append_left _ _)⟩, ?_, fun j' hj' n => ⟨fun h => ⟨h.1.frame mv
    (fun r p e => n (tied_inj tied hj' hj (Move.reply.inj e).1.symm)) nofun (List.subset_append_left _ _), pass⟩, fun y =>
      Or.imp_right fun ⟨u, h⟩ => ⟨u, h.keep (spares_earlyM (x := .reply _ _ _) nofun hr fun _ => True) (List.subset_append_left _ _) trivial⟩⟩⟩
  rcases hears_tied_o h0 hI.1 op hI.2.2 e ((tied.formed l.length y (by simp [e])).congr (by simp [e]))
    (fun hl0 => by simp [hl0] at two) hj hP hσ (by rw [(sentAt_echo i _ σ).1]; exact hI.2.1) with h' | ⟨i, hi, h'⟩
  swap
  · obtain ⟨μ', hy⟩ := mv
    exact .inl ⟨i, hi, (congrArg Prod.fst ((answer_reply_word _ μ' _ ha h').symm.trans hy)).symm⟩
  rw [(member_done h0).2 st] at h'
  obtain ⟨a', b, κ', I', x⟩ := (mid_reply hr).resolve_left fun n => n.2 κ h'
  obtain ⟨db, sb, rfl, eL⟩ := cross x
  obtain ⟨u', er⟩ := enter_evalM x.enter
  generalize he : r.2.1.entryAt I' b κ' = e' at er
  have e1 : e'.party = j := by rw [← he]; exact sb
  have e2 : e'.transcript = d := by rw [← he]; show b.transcript.afterCommit = d; rw [db, Transcript.after_plain (dt ▸ h0)]
  have e3 : e'.runNo = L.idxOf I' ∧ e'.keyNo = madeIn L (L.idxOf I') := by
    rw [← he, ← eL]; exact ⟨rfl, by simp only [World.entryAt, madeIn, ← List.map_take, List.countP_map]; rfl⟩
  have flow : e'.flow = q j := by rw [← hq]; simp only [Entry.flow, e1, e2, e3.1, e3.2, dt, ht]
  have len := (settle_frame (g := g) z₁.2.1.runs.length e'.flow (z₁.2.1.add (e'.run z₁.2.1 u'))).2.1
  rw [← er] at len
  have := MoulinHelped.settle_spec (g := g) (o := fun _ => (e'.run z₁.2.1 u').own.2) (m := { m with
      prep := m.prep ++ List.Ico z₁.1.runs.length r.2.1.runs.length
      online := m.online ++ List.Ico z₁.2.1.runs.length r.2.2.1.runs.length }) e'.flow (add_get z₁.2.1 _) rfl rfl
    (by dsimp only at len; simp [len, State.add])
  rw [← er, flow] at this
  refine .inr ⟨(e'.run z₁.2.1 u').own.2, ?_⟩
  rw [show (q j).run g = q j by rw [← hq]; rfl, show (e'.run z₁.2.1 u').transcript = d from e2, show (e'.run z₁.2.1 u').party = j from e1] at this
  exact this

theorem making_ruleM (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {i : Party G} (hi : i ∈ G.members D.committee) (hz : z.1.Sane Task.plan) :
    GivesQ g (coordKeygen D i) m z fun y _ z' => z'.2.2 = true ∨ ∀ key ∈ y, ∃ j, (j, key) ∈ z'.2.1.reports := by
  obtain ⟨t, ht⟩ : ∃ t : Task G, t = .keygen D.committee := ⟨_, rfl⟩
  have ok : t.Ok := by
    subst ht
    exact ⟨Subset.refl _, ⟨i, hi⟩, ((hG.2 D.committee).2.2.resolve_left (Nonempty.ne_empty ⟨i, hi⟩)).2.1, trivial⟩
  have op : Opens t := ⟨ok, by rw [ht]; rfl⟩
  obtain ⟨none', hn⟩ : ∃ key : KeyInfo, G.members key.committee = ∅ :=
    ⟨⟨0, 0, univ.sup G.committee + 1, 0, 0⟩, eq_empty_of_forall_notMem fun j hj =>
      absurd (le_sup (f := G.committee) (mem_univ j)) (by have := (mem_filter.1 hj).2; dsimp only at this; omega)⟩
  rw [coordKeygen, ← ht]
  refine GivesQ.bind (GivesQ.of ((early_ruleM (i := i) hG hρ op _ _ {} 0 m z hz (PartySteps.after_nil _).symm (.inl rfl)).both (sane_steady hG hρ) hz
    (Q' := fun y m' z' => z'.1.Sane Task.plan ∧ ∀ κ h c, y = .inr (κ, h, c) → Tied t h c m' z'.1 ∧ (t.plan.party t i).after h.gots = .done κ)
    fun _ _ _ h h' => ⟨h, h'⟩) |>.mono fun y m₁ z₁ ⟨h₁, h⟩ => ?_)
  rcases y with y | ⟨κ, h', c⟩
  · exact GivesQ.pure (.inr nofun)
  obtain ⟨tied, done⟩ := h κ h' c rfl
  obtain ⟨no, of, d, dr⟩ := door_keyM hG hρ ht op h₁ tied done
  refine GivesQ.bind (((GivesQ.of dr).and (GivesQ.gather (R := fun _ _ => True) (GivesQ.of (Gives.steady (I := fun _ => True)
    (fun _ _ _ _ _ => trivial) trivial fun _ _ _ _ => trivial)))).mono fun y m₂ z₂ ⟨⟨said, hd₂, raw⟩, sp, _⟩ => ?_)
  refine GivesQ.ite (fun _ => GivesQ.pure (.inr nofun)) fun h0 => ?_
  choose! o on using fun j (hj : j ∈ t.parties \ G.corrupt) => (raw j hj).resolve_left (taken_none hd₂ h0 hj).2.2.1
  set rid := h'.rounds.head?.elim 0 (·.2.broadcast.sid)
  obtain ⟨f', k', e', sh, k1⟩ : ∃ (f' : Party G → Outgoing G OutputShares) (k' : Party G → Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)),
      (∀ j, (fun _ => none) <$> keygenFinish t j rid no of = .send (f' j) (k' j)) ∧ (∀ j, Shaped t {} (f' j) j ((f' j).body (o j))) ∧
      ∀ j r l, k' j r l = (fun _ => none) <$> keyRest t j rid no of r :=
    ⟨_, _, fun _ => rfl, fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩, fun _ _ _ => rfl⟩
  have flown (j) (hj : j ∈ t.parties \ G.corrupt) : Settled o d j (y.2.2 j).2 (.send (f' j) (k' j)) (said j) m₂ z₂.2.1 := by
    have := on j hj
    rw [e'] at this
    exact this
  have hb (j) (hj : j ∈ t.parties \ G.corrupt) : (y.2.1 j).body = (f' j).body (o j) := by
    obtain ⟨-, a, -, -, -, -, e, -⟩ := flown j hj
    rw [(taken_none hd₂ h0 hj).1, e]; rfl
  have q1 (v : View G) : (fun j => k' j v.broadcast (hubEntries {} v j)) = fun j => (fun _ => none) <$> keyRest t j rid no of v.broadcast :=
    funext fun j => k1 ..
  refine GivesQ.bind ((late_ruleQ hn _ false _
    (door_any (f := {}) _ (empty_subset _) (fun j _ => sh j) hb (summed_list fun i hi j hj => by rw [hb i hi]; exact (sh i).2.2 j hj)
      (fun _ _ hi => (mem_filter.1 hi).1) fun j hj => ⟨_, flown j hj⟩) (fun _ => .after _)
    (fun _ => clear_next (by simp [summedOverAll, formReply, sp])) (does_fly hG ok fun j => by rw [k1]; exact ⟨_, _, rfl⟩)
    (q1 _ ▸ keyAlikeW ok op.2 rid _ no of)).mono fun y₃ m₃ z₃ h₃ => ?_)
  rcases h₃ with lost | h₃
  · exact lost_keepsQ lost
  rcases y₃ with y₃ | ⟨_ | b, c₃⟩
  · exact GivesQ.pure (.inr nofun)
  · exact GivesQ.pure (.inr nofun)
  obtain ⟨q, d₃, ⟨K, share, hq⟩, rest⟩ := h₃ b c₃ rfl
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG ok
  have head := ((rest j₀ hj₀).2.1 K share fun j _ => hq j).2
  refine GivesQ.bind ((GivesQ.of (givesM_after (x := .look) (Q := fun a m' z' => a.2.2.head?.map (·.2) = some K ∧ m' = m₃ ∧ z' = z₃)
    ⟨by simpa [State.answer, List.head?_map, Function.comp_def] using head, rfl, rfl⟩)).mono ?_)
  rintro a m₅ z₅ ⟨ea, e1, e2⟩
  rw [e1, e2]
  have fl (j) (hj : j ∈ t.parties \ G.corrupt) : ∃ x, Settled o d₃ j (y.2.2 j).2 (.send { echo := t.parties } fun _ _ => reports K) x m₃ z₃.2.1 := by
    have := (rest j hj).1
    rw [hq j] at this
    exact this
  refine GivesQ.bind ((wentQ hn (door_next (S := t.parties) (fr := none) (P := True) (f := { echo := t.parties })
      (f' := fun _ => { echo := t.parties }) (k' := fun _ _ _ => reports K) (b := fun _ => {}) (d := d₃) y.1 (Subset.refl _) trivial
      (fun _ _ => ⟨rfl, rfl, fun _ _ => rfl⟩) (fun _ _ => rfl) nofun fun j hj => ⟨nofun, fl j hj⟩) (fun _ => .after _)
    (fun _ => clear_next (by simp [formReply, sp])) (does_next (f := { echo := t.parties }) (f' := fun _ => { echo := t.parties })
      (k' := fun _ _ _ => reports K) (b := fun _ => {}) y.1 (Subset.refl _) (fun _ _ => ⟨rfl, rfl, fun _ _ => rfl⟩) (fun _ _ => rfl) fl)).mono
    fun y₄ m₄ z₄ h₄ => GivesQ.pure (h₄.imp_right fun h₄ key e => ?_))
  cases ea.symm.trans e
  exact ⟨j₀, (h₄.2 j₀ hj₀).2.2 K fun _ _ => rfl⟩

theorem steady_law {I : St (Mid G g) → Prop} (hI : Steady (midMode g) I) (p : Prog (Move G) Move.Reply α) (hz : I z) :
    ∀ r ∈ (lawWith (step Task.plan (midMode g)) p z).support, I r.2 := fun r hr =>
  hI.free (free_of_calls (m := {}) (calls_none (fun x => decide_eq_false (by
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [CoordRuns.Holds])) p) r hr) hz
theorem reports_stepM {x : Move G} {r} (h : r ∈ (step Task.plan (midMode g) x z).support) : z.2.1.reports ⊆ r.2.2.1.reports := by
  by_cases hx : ∃ y, x = .online y
  · obtain ⟨y, rfl⟩ := hx
    exact reports_step (g := g) (z := z) (x := .online y) (r := r) (online_same y ▸ h)
  rcases mid_step h with h | ⟨-, -, x', v, h'⟩ | ⟨c, r', p, a, b, κ, I, x', h⟩
  · rewrite [h.above]; exact List.Subset.refl _
  · refine reports_step (g := g) (z := z) (x := .online x') (r := (v, z.1, r.2.2.1, z.2.2)) ?_
    rw [← online_same, step_after]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, h', rfl⟩, rfl⟩
  · obtain ⟨u, e⟩ := enter_evalM h.enter
    rw [show r.2.2.1 = _ from congrArg Prod.snd e]
    exact reports_settle _ _ (State.add ..)
variable (D) in
def Told (key : KeyInfo) (z : St (Mid G g)) : Prop := z.2.2 = true ∨ key.committee ≠ D.committee ∨ ∃ j, (j, key) ∈ z.2.1.reports
theorem told_steady (key : KeyInfo) : Steady (midMode g) (Told D key) := fun x z hz r hr =>
  hz.imp (mid_lost_stays x z · r hr) (Or.imp_right fun ⟨j, h⟩ => ⟨j, reports_stepM hr h⟩)
theorem keyed_ruleM (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {i : Party G} (hi : i ∈ G.members D.committee) (n : ℕ) : ∀ {z : St (Mid G g)} {s},
    z.1.Sane Task.plan → ∀ r ∈ (lawWith (step Task.plan (midMode g)) (FaithfulState.keygenRuns D i n s) z).support, Told D r.1.key r.2 := by
  induction n with
  | zero => intro z s _ r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact .inr (.inl (Nat.succ_ne_self _))
  | succ n ih =>
    intro z s hz r hr
    rw [FaithfulState.keygenRuns] at hr
    erw [lawWith_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases WpQ.sound (fun _ _ => rfl) (fun _ _ => rfl) (making_ruleM (m := {}) hG hρ hi hz) _ y hy with lost | h
    · exact .inl (steady_law (I := fun z => z.2.2 = true) (fun x z hz r hr => mid_lost_stays x z hz r hr) _ lost r hr)
    rcases e : y.1.1.1 with _ | key <;> rw [e] at hr
    · exact ih (steady_law (sane_steady hG hρ) _ hz y hy) r hr
    · cases (PMF.mem_support_pure_iff ..).1 hr
      exact .inr (.inr (h key e))
theorem fixed_mid (p : Prog (Move G) Move.Reply α) (z : World G × State G × Bool) :
    fixed g (p.serve middleHost z) = lawWith (step Task.plan (midMode g)) p z := by
  induction p generalizing z with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b z)
  | ask x k ih =>
    refine (fixed_bind g (middleHost x z) _).trans ?_
    rw [fixed_midHost]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem reported (hG : G.Ok) (D : Driver G) (n : ℕ) (g : Oracles) :
    ∀ r ∈ (fixed g ((network D n ()).serve middleHost (World.empty, GameState.init.2, false))).support, r.2.2.2 = false →
      r.1.1.1.committee = D.committee → ∃ j, (j, r.1.1.1) ∈ r.2.2.1.reports := by
  intro r hr kept home
  have hρ := planned G hG
  rw [fixed_mid, network, Cheaters.withRecords] at hr
  erw [lawWith_bind] at hr
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  have told : Told D y.1.1.1 y.2 := by
    rw [Cheaters.withFirstBatches] at hy
    erw [lawWith_map] at hy
    obtain ⟨y, hy₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    clear hy hr
    have hy := hy₁
    clear hy₁
    change y ∈ (lawWith _ (Prog.serve _ (.ask (.inr ({}, {}, none)) fun a : CorruptReply G => (fun l => ((a.key, l.1), l.2)) <$> firstBatches a.key
      (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n (startFrom (G := G) a) {}) _) _).support at hy
    rw [Prog.serve] at hy
    erw [lawWith_bind] at hy
    obtain ⟨x, hx, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    dsimp only [Cheaters.lift, faithful] at hx
    rw [if_pos ⟨rfl, rfl, rfl⟩] at hx
    erw [lawWith_map] at hx
    obtain ⟨⟨s, z⟩, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    have first : Told D s.key z := by
      rcases e : ((G.members D.committee).sort (· ≤ ·)).head? with _ | i <;> rw [e] at hs
      · cases (PMF.mem_support_pure_iff ..).1 hs; exact .inr (.inl (Nat.succ_ne_self _))
      · exact keyed_ruleM hG hρ ((mem_sort _).1 (List.mem_of_mem_head? e)) _ (Glob.sane (glob (g := g) hG hρ .refl)) _ hs
    have later := steady_law (told_steady s.key) _ first y hy
    erw [serve_map', lawWith_map] at hy
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact later
  obtain ⟨⟨tale, ws⟩, z⟩ := y
  have later := steady_law (told_steady tale.1) _ told r hr
  erw [lawWith_bind] at hr
  obtain ⟨u, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  cases (PMF.mem_support_pure_iff ..).1 hr
  rcases later with e | e | e
  · rw [kept] at e; cases e
  · exact absurd home e
  · exact e
end MoulinHelped.Live
