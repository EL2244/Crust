import MoulinHelped.Live.Proof.Completes.Session
import MoulinHelped.Live.Proof.Keygen.Entry
import MoulinHelped.Live.Proof.NoFinding.Clean
import MoulinHelped.Live.Proof.NoFinding.Key
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {β : Type} {g : Oracles} {D : Driver G} {z : St (later G g)} {t : Task G} {m : CoordRuns G} {s s₀ : FaithfulState G}

def Yields (P : β → Prop) : Program Affine β → Prop | .done b => P b | .fail => True | .step _ k => ∀ r, Yields P (k r)
theorem yields_bind {α : Type} {P : β → Prop} {f : α → Program Affine β} (h : ∀ a, Yields P (f a)) (p : Program Affine α) : Yields P (p >>= f) := by
  induction p with
  | done a => exact h a
  | fail => trivial
  | step c k ih => exact fun r => ih r
theorem yields_reach {P : β → Prop} {p : Program Affine β} (h : Yields P p) {n seen} {γ : List (Got G)} {b seen' γ'}
    (e : reach p n seen γ = some (.inl (b, seen', γ'))) : P b := by
  induction p generalizing n seen γ with
  | done a => cases e; exact h
  | fail => cases e
  | step c k ih => rcases γ with _ | ⟨x, γ⟩; exacts [(nomatch e), ih _ (h _) e]
theorem made_zero {ρ} (ht : t = .keygen ρ) {γ : List (Got G)} {κ : PrepResult G} (h : t.plan.stage t γ = some (.inr κ)) (j o) :
    κ.out j o .pad = 0 ∧ κ.out j o .wideMask = 0 := by
  subst ht
  rcases γ with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, γ⟩⟩⟩
  · simp [Plan.stage] at h
  · simp [Plan.stage] at h
  · simp [Plan.stage, Task.receivers, Plan.engineStage] at h
  simp only [Plan.stage, if_pos (show (Task.keygen ρ : Task G).receivers = ∅ from rfl), Plan.engineStage] at h
  split_ifs at h
  rcases e' : reach ((Task.keygen ρ : Task G).plan.program (signsOf g₃.1.sum) (candidateOf (.keygen ρ) g₃.1)) (Task.keygen ρ : Task G).plan.start
    (squares (Task.keygen ρ : Task G).plan g₃.1) γ with _ | ⟨⟨out, seen, γ'⟩⟩ | ⟨⟨c, cur, s⟩⟩ <;> rw [e'] at h
  · cases h
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, rfl⟩ := checkStage_inr h
    have z : out.shared .pad = 0 ∧ out.shared .wideMask = 0 := yields_reach (P := fun out : Outputs Affine => out.shared .pad = 0 ∧ out.shared .wideMask = 0)
      (by refine yields_bind (fun _ => yields_bind (fun _ => yields_bind (fun _ => ?_) _) _) _; exact ⟨rfl, rfl⟩) e'
    constructor <;> funext k <;> simp [Plan.ended, Plan.eval, z.1, z.2] <;> rfl
  · simp at h

theorem key_door (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {ρ} (ht : t = .keygen ρ) (op : Opens t) (hz : MoulinHelped.Reached g z) (hs : s₀.t = t)
    {h : RoundLog G} {c i κ} (tied : Tied t h c m z.1) (done : (t.plan.party t i).after h.gots = .done κ) (fol : Follows t s₀ h s) :
    let rid := h.rounds.head?.elim 0 (·.2.broadcast.sid)
    ∃ no of, ∃ d : Transcript G, d.task = t ∧ z.1.committed.length ≤ no ∧
      Gives (strict G g) (gather t h.last false fun j => move (.reply (c j) h.last.broadcast (h.last.priv j))) m z fun y m' z' =>
        ∃ o said, Heard t false y said m' ∧ LinedOn t o ∧ ∑ j ∈ t.parties, o j .pad = 0 ∧
          (∀ j ∈ t.parties ∩ G.corrupt, s.commit (views h) j = (o j, (fun _ => none) <$> keygenFinish t j rid 0 0) ∧ o j .wideMask = 0) ∧ ∀ j ∈ t.parties \ G.corrupt,
            Blames t j (said j) ∨ Settled o d j (y.2.2 j).2 ((fun _ => none) <$> keygenFinish t j rid no of) (said j) m' z'.2.1 ∧
              no < z'.1.committed.length ∧ ∃ a, z'.2.1.runs[(y.2.2 j).2]? = some a ∧ a.own.1 = no := by
  intro rid
  have hk : t.slots = 0 := by rw [ht]; rfl
  have st := (member_done hk).1 done
  have hs' : s.t = .keygen ρ := (follows_t fol hs).trans ht
  have hd (j : Party G) : s.stepsAfter (views h) j = .done κ := by rw [next_of_follows hs fol]; exact (member_done hk).2 st
  have en (j : Party G) : s.commit (views h) j = (κ.out j (s.holds (views h) j) + Pi.single .pad (padOver j t.parties (s.holds (views h) j).streams .online),
      (fun _ => none) <$> keygenFinish t j rid 0 0) := by rw [commit_keygen hs' (hd j), rid_views, ← ht]
  obtain ⟨no, of, d, dt, le, door⟩ := door_new hG hρ ht op hz tied done (joint h c z.1 s) (fun j hj => if_neg (mem_sdiff.1 hj).2)
  have three : 3 ≤ h.rounds.length := by
    by_contra hn
    obtain ⟨σ, hσ⟩ := Plan.stage_short (P := t.plan) (t := t) (γ := h.gots) (by simp [RoundLog.gots]; omega)
    cases st.symm.trans hσ
  have cl := cleanRule G t h c m z.1 s₀ s hG hρ op (glob hG hρ hz).sane hs tied fol three
  obtain ⟨cc, hcc⟩ := Find.points_curve hG op.1 op.2 (Find.clean_agree hk cl tied.formed (by omega)) true
  have zero := made_zero ht st
  obtain ⟨out, r₃, hκ, hout⟩ := done_ended (hρ t op.1 hk) op.2 st
  have lin : LinedOn t (keyPoints t κ (joint h c z.1 s)) := by
    rw [hκ]
    exact (lined_key hout r₃ ⟨cc, fun j hj => by
      rw [joint_shown hk hs tied fol three hj]; exact hcc j (by simp [Task.dealtTo, op.2, hj])⟩).on
  refine ⟨no, of, d, dt, le, door.mono fun y m' z' ⟨said, hd', hp⟩ => ?_⟩
  have pick (j : Party G) : ∃ u : Vals, (j ∈ G.corrupt → u = 0) ∧ (j ∈ t.parties \ G.corrupt → Blames t j (said j) ∨
      Settled (fun _ => widened (keyPoints t κ (joint h c z.1 s) j) u) d j (y.2.2 j).2
        ((fun _ => none) <$> keygenFinish t j rid no of) (said j) m' z'.2.1 ∧
        no < z'.1.committed.length ∧ ∃ a, z'.2.1.runs[(y.2.2 j).2]? = some a ∧ a.own.1 = no) := by
    by_cases hj : j ∈ t.parties \ G.corrupt
    · rcases hp j hj with b | ⟨u, hu⟩
      · exact ⟨0, fun _ => rfl, fun _ => .inl b⟩
      · exact ⟨u, fun hc => absurd hc (mem_sdiff.1 hj).2, fun _ => .inr hu⟩
    · exact ⟨0, fun _ => rfl, fun h => absurd h hj⟩
  choose u hu0 hu using pick
  refine ⟨fun j => widened (keyPoints t κ (joint h c z.1 s) j) (u j), said, hd', ?_, ?_, fun j hj => ?_, hu⟩
  · obtain ⟨c', hc'⟩ := lin
    exact ⟨c', fun j hj x h1 h2 => by
      rw [← hc' j hj x h1 h2]; simp only [widened, Pi.add_apply, Pi.single_eq_of_ne h2, add_zero]⟩
  · rw [← Find.pads_cancel_of (joint_keys hs tied fol (by omega)) .online]
    exact sum_congr rfl fun j _ => by simp [widened, keyPoints, (zero j _).1]
  · have hc := (mem_inter.1 hj).2
    rw [en]
    exact ⟨by simp only [hu0 j hc, widened, Pi.single_zero, add_zero, keyPoints, joint, if_pos hc],
      by simp [hu0 j hc, widened, keyPoints, (zero j _).2]⟩

variable (D) in
def makingTail (i : Party G) (h : RoundLog G) (c : Party G → ℕ) : Coordinator G (Option KeyInfo) := do
  let t : Task G := .keygen D.committee
  let v := h.rounds.getLast?.elim {} (·.2)
  let y ← gather t v false fun j => move (.reply (c j) v.broadcast (v.priv j))
  if (sortMessages t y.2.1 (· matches .sent _)).Nonempty then pure none else
  let c (j : Party G) := (y.2.2 j).2
  let next (v : View G) (j : Party G) : Coordinator G (Response G) := move (.online (.next (c j) v.broadcast (v.priv j)))
  let v := summedOverAll t (fun j => (y.2.1 j).body) (formReply t false y.1 (fun j => (y.2.1 j).body) {})
  let .inr (some _, _) ← coordAfterCommitWith false t i t.parties (keyTests t i (h.rounds.head?.elim 0 (·.2.broadcast.sid)) v.broadcast) v (next v) false false c none | pure none
  let key := (← move (.online .look)).2.2.head?.map (·.2)
  let v := formReply t false y.1 (fun _ => {}) {}
  let _ ← gather t v false (next v)
  pure key
variable (D) in
def afterEarly (i : Party G) : Finding G ⊕ PrepResult G × RoundLog G × (Party G → ℕ) → Coordinator G (Option KeyInfo × Bool)
  | .inl _ => fun m => pure ((none, decide (m.missed ⊆ G.corrupt)), m)
  | .inr y => (·, false) <$> makingTail D i y.2.1 y.2.2
variable (D) in
def makingI (i : Party G) : Coordinator G (Option KeyInfo × Bool) :=
  coordBeforeCommit (.keygen D.committee) ⟨0, 0, 0, 0, 0⟩ ((Task.keygen D.committee : Task G).plan.party (.keygen D.committee) i) {} {} 0 >>= afterEarly D i
theorem making_eq (i : Party G) : coordKeygen D i = Prod.fst <$> makingI D i := by
  rw [coordKeygen, makingI, _root_.map_bind]
  congr 1; funext y
  rcases y with y | ⟨κ, h, c⟩
  · rfl
  · simp only [afterEarly, Functor.map_map, id_map']; rfl
variable (g) in
def Flawed (ρ no : ℕ) (s : State G) : Prop := Spoilt g ρ no s ∨ Wraps ρ no s
theorem flawed_steady (ρ no) : Steady (strict G g) fun z => Flawed g ρ no z.2.1 := fun x z hz r hr =>
  hz.imp (fun ⟨o, h, e⟩ => (hold_steady ρ no o x z (hold_of h) r hr).spoilt e) fun ⟨o, h, e⟩ => (hold_steady ρ no o x z (hold_of h) r hr).wraps e
theorem taken_sent {w : Party G → Response G} (h : ∀ j ∈ t.parties, ∃ b, w j = .sent b) : ¬ (sortMessages t w (· matches .sent _)).Nonempty := by
  rintro (n | n | n | n)
  · exact n (List.filter_eq_nil_iff.2 fun j hj => by obtain ⟨b, e⟩ := h j (mem_list.1 hj); rw [e]; simp)
  · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ n
    obtain ⟨j, hj, i, -, e, -⟩ := mem_pairs.1 he
    obtain ⟨b, e'⟩ := h j hj
    cases e.symm.trans e'
  · exact n (List.filter_eq_nil_iff.2 fun j hj => by obtain ⟨b, e⟩ := h j (mem_list.1 hj); rw [e]; nofun)
  · cases n
theorem tail_soft (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (i h c) : Soft g D (makingTail D i h c) := by
  refine (Soft.gather fun _ => .reply hG hρ _ _ _).bind fun y => .ite (.pure _) ((Soft.lateD _ _ _ _ _ _ _ _ _ fun _ => .next _ _ _).bind fun r => ?_)
  split
  · exact Soft.seen.bind fun _ => (Soft.gather fun _ => .next _ _ _).bind fun _ => .pure _
  · exact .pure _
theorem tail_rule (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {i : Party G} (hi : i ∈ G.members D.committee) (hz : MoulinHelped.Reached g z)
    (ph : s₀.phase = .early i) (st : s₀.t = .keygen D.committee) {h c κ} (tied : Tied (.keygen D.committee) h c m z.1)
    (done : ((Task.keygen D.committee : Task G).plan.party (.keygen D.committee) i).after h.gots = .done κ) (f : Follows (.keygen D.committee) s₀ h s) :
    GivesF g D (makingTail D i h c) m z s fun y _ z' _ => z'.2.2 = true ∨ y ≠ none ∨
      ∃ no, z.1.committed.length ≤ no ∧ no < z'.1.committed.length ∧ Flawed g D.committee no z'.2.1 := by
  obtain ⟨t, ht⟩ : ∃ t : Task G, t = .keygen D.committee := ⟨_, rfl⟩
  have ok : t.Ok := by
    subst ht
    exact ⟨Subset.refl _, ⟨i, hi⟩, ((hG.2 D.committee).2.2.resolve_left (Nonempty.ne_empty ⟨i, hi⟩)).2.1, trivial⟩
  have op : Opens t := ⟨ok, by rw [ht]; rfl⟩
  have old : t.parties = G.members D.committee := by rw [ht]; rfl
  have tf : t.f = G.f D.committee := by rw [ht]; rfl
  have mk : isKeygen s₀.t := by rw [st]; rfl
  obtain ⟨none', hn⟩ : ∃ key : KeyInfo, G.members key.committee = ∅ :=
    ⟨⟨0, 0, univ.sup G.committee + 1, 0, 0⟩, eq_empty_of_forall_notMem fun j hj =>
      absurd (le_sup (f := G.committee) (mem_univ j)) (by have := (mem_filter.1 hj).2; dsimp only at this; omega)⟩
  have bad {z : St (later G g)} (h : Bad g none' 0 z) : z.2.2 = true := h.resolve_right (by simp [hn])
  rw [makingTail, ← ht]
  rw [← ht] at tied done f st
  have lk := f.like
  obtain ⟨no, of, d, hd, le, dr⟩ := key_door hG hρ ht op hz st tied done f
  refine GivesF.bind ((((GivesF.of dr).and (GivesF.unblamed (fun _ => .move _) fun j => clear_reply hG hρ (last_clean f tied.some j))).both
    reached_steady hz fun y m₂ z₂ s₂ hz₂ ⟨⟨o, said, hd₂, ho, pad, en, raw⟩, ga, un⟩ => ?_))
  have sp := ga.mute.2
  have sd := fun j => ga.said hd₂ (j := j)
  have on (j) (hj : j ∈ t.parties \ G.corrupt) := (raw j hj).resolve_left fun ⟨i, hi, e⟩ =>
    un j hj i ((sd j (mem_sdiff.1 hj).2).trans e) (mem_inter.1 hi).2
  obtain ⟨w, hw, -, hc⟩ := ga
  obtain ⟨rfl, rfl⟩ := says_pass f tied.some ph st done (fun j k e hj => by
    split_ifs at hj with e
    exact settled_unshown (on j e).1 _ _ ((sd j (mem_sdiff.1 e).2).symm.trans hj)) hw
  set rid := h.rounds.head?.elim 0 (·.2.broadcast.sid)
  set nos : Party G → ℕ := fun j => if j ∈ G.corrupt then 0 else no
  set ofs : Party G → ℕ := fun j => if j ∈ G.corrupt then 0 else of
  obtain ⟨f', k', e', sh, k1, sm⟩ : ∃ (f' : Party G → Outgoing G OutputShares) (k' : Party G → Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)),
      (∀ j, (fun _ => none) <$> keygenFinish t j rid (nos j) (ofs j) = .send (f' j) (k' j)) ∧ (∀ j, Shaped t {} (f' j) j ((f' j).body (o j))) ∧
      (∀ j r l, k' j r l = (fun _ => none) <$> keyRest t j rid (nos j) (ofs j) r) ∧ ∀ j, ((f' j).body (o j)).sum =
        cut (4269, 2629) (cat (1301, 1301) (((1, -1) : Twin) • (weightIn t.dealers.toFinset j • movedValues (o j) - o j .wideMask))
          (weightIn t.dealers.toFinset j • tagRelations (o j)) + o j .pad) :=
    ⟨_, _, fun _ => rfl, fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩, fun _ _ _ => rfl, fun _ => rfl⟩
  have flown (j) (hj : j ∈ t.parties \ G.corrupt) : Settled o d j (y.2.2 j).2 (.send (f' j) (k' j)) (said j) m₂ z₂.2.1 := by
    have := (on j hj).1
    rwa [show keygenFinish t j rid no of = keygenFinish t j rid (nos j) (ofs j) by simp [nos, ofs, (mem_sdiff.1 hj).2], e'] at this
  have en' (j) (hj : j ∈ t.parties ∩ G.corrupt) : s.commit (views h) j = (o j, .send (f' j) (k' j)) := by
    have e := (en j hj).1
    rwa [show keygenFinish t j rid 0 0 = keygenFinish t j rid (nos j) (ofs j) by simp [nos, ofs, (mem_inter.1 hj).2], e'] at e
  have all (j) (hj : j ∈ t.parties) : y.2.1 j = .sent ((f' j).body (o j)) := by
    by_cases hj' : j ∈ G.corrupt
    · rw [hc j hj']; simp only [FaithfulState.messages, FaithfulState.gone, en' j (mem_inter.2 ⟨hj, hj'⟩)]; rfl
    · obtain ⟨-, a, -, -, -, -, e, -⟩ := flown j (mem_sdiff.2 ⟨hj, hj'⟩)
      rw [sd j hj', e]
  have hb (j) (hj : j ∈ t.parties \ G.corrupt) : (y.2.1 j).body = (f' j).body (o j) := by rw [all j (mem_sdiff.1 hj).1]; rfl
  have hold : Hold D.committee no o z₂.2.1 := hold_of fun j hj => by
    rw [← old] at hj
    obtain ⟨-, a, ha, h1, h2, h3, -⟩ := flown j hj
    obtain ⟨-, -, a', ha', e⟩ := on j hj
    cases ha.symm.trans ha'
    exact ⟨a, List.mem_of_getElem? ha, h1, Prod.ext e h3, by rw [h2, hd, ht]⟩
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG ok
  have lt := (on j₀ hj₀).2.1
  refine GivesF.ite (fun e => absurd e (taken_sent fun j hj => ⟨_, all j hj⟩)) fun _ => ?_
  generalize hu : FaithfulState.gone g _ _ _ = u₁
  have ri : Rides g t o s₀ (.send {} fun r _ => (fun _ => none) <$> caught (keyTests t i rid r)) (fun j => .send (f' j) (k' j)) u₁ := by
    subst hu
    exact ⟨⟨lk.key, lk.plan, lk.picked, lk.left, lk.fuel, lk.signed, lk.t, lk.pool, fun n => absurd mk n⟩, fun n => absurd mk n,
      fun j hj => ⟨congrArg Prod.fst (en' j hj), congrArg (PartySteps.run g) (congrArg Prod.snd (en' j hj)), fun _ => ⟨_, rfl⟩⟩⟩
  have q1 (v : View G) : (fun j => k' j v.broadcast (hubEntries {} v j)) = fun j => (fun _ => none) <$> keyRest t j rid (nos j) (ofs j) v.broadcast :=
    funext fun j => k1 ..
  have sum := first_sum hG op ho pad fun j hj => (en j hj).2
  dsimp only at sum
  rw [← show (summedOverAll t (fun j => (y.2.1 j).body) (formReply t false y.1 (fun j => (y.2.1 j).body) {})).broadcast.sum = _ from
    sum_congr rfl fun j hj => by dsimp only; rw [all j hj, ← sm j]; rfl] at sum
  dsimp only
  rw [lateD_caught]
  refine GivesF.bind (GivesF.map (((late_ruleF (s₀ := s₀) (wv := false) (key := none') (u := 0) (fun _ => none) _ (Subset.refl _) false (fun _ => rfl) nofun _
    (door_any (f := {}) _ (empty_subset _) (fun j _ => sh j) hb (summed_list fun i hi j hj => by rw [hb i hi]; exact (sh i).2.2 j hj)
      (fun _ _ hi => (mem_filter.1 hi).1) fun j hj => ⟨_, flown j hj⟩) (fun _ => .move _)
    (fun _ => clear_next (by simp [summedOverAll, formReply, sp])) (reacts_next ri rfl (fun j _ => ⟨rfl, (sh j).2.1⟩) (fun _ => rfl) (absurd mk) _)
    (fun _ => does_fly hG ok fun j => by rw [k1]; exact ⟨_, _, rfl⟩)
    (q1 _ ▸ key_true hG ok op.2 ho sum.1 sum.2) (.inl ⟨rfl, rfl⟩) nofun hd).and (GivesF.of (lateD_some _ (echoes_key ok op.2 _ _)))).both
    (I := fun z => MoulinHelped.Reached g z ∧ Hold D.committee no o z.2.1 ∧ no < z.1.committed.length) (fun x z h r hr => ⟨reached_steady x z h.1 r hr,
      hold_steady _ _ _ x z h.2.1 r hr, h.2.2.trans_le (grows_step hG hρ (glob hG hρ h.1).sane hr).passed.length_le⟩) ⟨hz₂, hold, lt⟩
    fun y₃ m₃ z₃ s₃ kept ⟨h₃, ne⟩ => ?_))
  rcases h₃ with lost | ⟨e, -⟩ | h₃
  · exact lost_keeps (bad lost)
  · cases e
  rcases y₃ with y₃ | ⟨_ | _ | b, c₃⟩
  · exact h₃.elim
  · exact absurd rfl (ne _)
  · obtain ⟨-, -, lead, q, u₃, -, -, -, fin, -⟩ := h₃
    refine GivesF.pure (.inr (.inr ⟨no, le, kept.2.2, ?_⟩))
    replace fin := And.intro fin.1 trivial
    rw [old, tf] at fin
    by_cases fine : KeyFine g (secretOf (G.members D.committee) (G.f D.committee) o)
    exacts [.inr (kept.2.1.wraps fun w => fin.1 rfl ⟨fine, w⟩), .inl (kept.2.1.spoilt fine)]
  · obtain ⟨-, -, lead, q, u₃, -, -, -, ⟨-, fin⟩, d₃, -, rest⟩ := h₃
    obtain ⟨rho, T, share, fin⟩ := fin nofun
    have head := ((rest j₀ hj₀).2.1 ⟨no, of, t.committee, rho, T⟩ share fun j hj => by
      rw [fin j]; simp only [nos, ofs, if_neg (mem_sdiff.1 hj).2]; rfl).2
    refine GivesF.bind ((GivesF.of (Gives.after (x := .look) (Q := fun a _ _ => a.2.2.head?.map (·.2) ≠ none) ?_)).mono
      fun a _ _ _ e => GivesF.bind (anyF fun _ _ _ _ => GivesF.pure (.inr (.inl e))))
    have : (z₃.2.1.stored.head?.map (·.2.1)) ≠ none := by rw [head]; nofun
    simpa [State.answer, List.head?_map, Function.comp_def] using this
end MoulinHelped.Live
