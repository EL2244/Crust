import MoulinMajority.Live.Proof.NoFinding.AfterCommit
import MoulinMajority.Proof.Blame.Life
open Common
noncomputable section
namespace MoulinMajority.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {α β : Type} {g : Oracles} {D : Driver G} {m : CoordRuns G} {z : St (later G g)} {s s₀ : FaithfulState G}

variable (g) in
def Rises (p : Coordinator G α) : Prop := ∀ m z, Gives (strict G g) p m z fun _ m' _ => m.missed ⊆ m'.missed
namespace Rises
variable {p p' : Coordinator G α}
theorem pure (a : α) : Rises g (Pure.pure a : Coordinator G α) := fun _ _ => Gives.pure (Subset.refl _)
theorem bind {f : α → Coordinator G β} (h : Rises g p) (hf : ∀ a, Rises g (f a)) : Rises g (p >>= f) := fun m z =>
  Gives.bind ((h m z).mono fun a m' z' e => (hf a m' z').mono fun _ _ _ e' => e.trans e')
theorem map (f : α → β) (h : Rises g p) : Rises g (f <$> p) := fun m z => Gives.map (h m z)
theorem ite {c : Prop} [Decidable c] (h : Rises g p) (h' : Rises g p') : Rises g (if c then p else p') := by split_ifs; exacts [h, h']
theorem move (x : Move G) : Rises g (MoulinMajority.move x) := fun _ _ => Gives.move fun _ _ => Subset.refl _
theorem hear (v : View G) : Rises g (askCorrupt v) := fun _ _ => Gives.hear fun _ _ _ => Subset.refl _
theorem oracles (p : X α) : Rises g (MoulinMajority.oracles p : Coordinator G α) := fun _ _ => Gives.oracles fun _ _ _ => Subset.refl _
theorem each {n : ℕ} {f : Fin n → Coordinator G α} (h : ∀ j, Rises g (f j)) : Rises g (Common.each n f) := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ => pure _
theorem visit {x : Coordinator G (Response G)} (h : Rises g x) : Rises g (MoulinMajority.visit x) :=
  (move _).bind fun _ => (move _).bind fun _ => h.bind fun _ => (move _).bind fun _ => (move _).bind fun _ =>
    bind (fun _ _ => Gives.modify (Subset.refl _)) fun _ => pure _
variable {t : Task G}
theorem gather {v opens} {x : Party G → Coordinator G (Response G)} (h : ∀ j, Rises g (x j)) : Rises g (MoulinMajority.gather t v opens x) :=
  bind (p := visits t x) (each fun j => ite (h j).visit (pure _)) fun _ => (hear _).bind fun _ =>
    bind (fun _ _ => Gives.modify (subset_union_left.trans subset_union_left)) fun _ => pure _
theorem ending (h : RoundLog G) (c) : Rises g (h.discloseAndReplay t c) := by rw [ending_eq]; exact (gather fun _ => move _).bind fun _ => pure _
theorem early (key) (p : PreCommit G (PrepResult G)) : ∀ h v c, Rises g (coordBeforeCommit t key p h v c) := by
  induction p with
  | ask x => exact x.elim
  | done => exact fun _ _ _ => pure _
  | fail => exact fun h _ c => (ending h c).map _
  | send f k ih =>
    intro h v c
    rw [early_fly_eq]
    refine (gather fun _ => ite (move _) (move _)).bind fun y => ite (pure _) (bind (fun m z => bound_rule fun _ _ => Subset.refl _) fun h₁ =>
      bind (fun m z => further_rule fun _ _ _ _ _ => Subset.refl _) fun r => ite (pure _) (ite ((ending _ _).map _) (ih _ _ _ _ _)))
theorem late (i S) (p : PostCommit G β) : ∀ v x new opens c due, (∀ j, Rises g (x j)) → Rises g (coordAfterCommit t i S p v x new opens c due) := by
  induction p with
  | ask y k ih => intro v x new opens c due h; rw [coordAfterCommit]; exact (oracles _).bind fun _ => ih _ _ _ _ _ _ _ h
  | done b => intro v x new opens c due h; rw [late_done]; exact (gather h).bind fun _ => pure _
  | fail => intro v x new opens c due h; rw [late_fail]; exact (gather h).bind fun _ => pure _
  | send f k ih =>
    intro v x new opens c due h
    rw [late_fly]
    refine (gather h).bind fun y => ite (pure _) (ite (pure _) ?_)
    cases tested t f (bodies y.2.1)
    · exact pure _
    · exact ite (pure _) (ih _ _ _ _ _ _ _ _ fun _ => move _)
theorem waves (i S c) (n : ℕ) : ∀ p signed, Rises g (signingSessions t i S c n p signed) := by
  induction n with
  | zero => exact fun _ _ => pure _
  | succ n ih =>
    intro p signed
    rw [signingSessions]
    refine (hear _).bind fun a => ?_
    split
    · refine (late _ _ _ _ _ _ _ _ _ fun _ => move _).bind fun y => ?_
      cases y
      exacts [pure _, (hear _).bind fun _ => ih _ _]
    · exact pure _
theorem batch (S : List (Party G)) (i key K n) : Rises g (MoulinMajority.batch S i key K n) := by
  rw [MoulinMajority.batch]
  refine (early _ _ _ _ _).bind fun y => ?_
  rcases y with y | ⟨κ, h, c⟩
  · exact pure _
  refine (late _ _ _ _ _ _ _ _ _ fun _ => move _).bind fun y => ?_
  rcases y with y | ⟨_ | p, c⟩
  exacts [pure _, pure _, waves _ _ _ _ _ _]
theorem life (key : KeyInfo) (K n : ℕ) : ∀ p : Selector G, Rises g (lifetime key K n p) := by
  induction n with
  | zero => exact fun _ => pure _
  | succ n ih =>
    intro p
    rw [lifetime]
    refine (hear _).bind fun a => ?_
    split
    · exact (batch _ _ _ _ _).bind fun _ => (ih _).bind fun _ => pure _
    · exact pure _
end Rises
variable {key : KeyInfo} {u : ℕ → Vals}
variable (g key u) in
def Off (m : CoordRuns G) (z : St (later G g)) : Prop := Bad g key u z ∨ ¬ m.missed ⊆ G.corrupt
theorem Off.keeps {p : Coordinator G α} (h : Off g key u m z) (hp : Rises g p) {Q : α → CoordRuns G → St (later G g) → FaithfulState G → Prop} :
    GivesF g D p m z s fun a m' z' s' => Off g key u m' z' ∨ Q a m' z' s' := by
  rcases h with h | h
  · exact (GivesF.of (Gives.steady (bad_steady key u) h fun _ _ _ h => h)).mono fun _ _ _ _ h => .inl (.inl h)
  · exact (GivesF.of (hp m z)).mono fun _ _ _ _ e => .inl (.inr fun e' => h (e.trans e'))

def Over (s₀ : FaithfulState G) (y : Option (Finding G) × Bool) (s : FaithfulState G) : Prop :=
  let p := if y.2 then { s₀.plan with failed := false } else s₀.plan
  s.phase = .pick ∧ s.key = s₀.key ∧ s.left = s₀.left ∧ s.share = s₀.share ∧ s.plan = y.1.elim p (p.note s₀.key.committee s₀.picked) ∧
    ∀ f ∈ y.1, f = {}
variable {t : Task G} {o : Party G → OutputShares} {i : Party G} {S : Finset (Party G)}
variable (t o) in
structure Ready (s₀ : FaithfulState G) (n : ℕ) (p : ReadyBatch) (signed : Bool) (s : FaithfulState G) : Prop where
  (key : s.key = s₀.key) (plan : s.plan = s₀.plan) (picked : s.picked = s₀.picked) (left : s.left = s₀.left) (share : s.share = s₀.share)
  (task : s.t.afterCommit = t) (batch : ¬ isKeygen s.t) (fuel : s.fuel = n) (pool : s.pool = some p) (mark : s.signed = signed)
  keep : ∀ j ∈ t.parties ∩ G.corrupt, s.keep j = o j
theorem Ready.over {n p signed} (h : Ready t o s₀ n p signed s) : Over s₀ (none, signed) (s.batchOver none) :=
  ⟨rfl, h.key, h.left, h.share, by simp [FaithfulState.batchOver, h.plan, h.mark], nofun⟩
theorem says_pure {β : Type} {a y : β} (h : y ∈ (fixed g (pure a : X β)).support) : y = a := (PMF.mem_support_pure_iff ..).1 h
theorem waves_ruleF (sign : SignAlike) (hG : G.Ok) (ok : t.Ok) (ho : LinedOn t o) (hS : t.parties ⊆ S) {c : Party G → ℕ} {d : Transcript G}
    (hd : d.task = t) (n : ℕ) : ∀ {p signed m z s}, Ready t o s₀ n p signed s → (∀ j ∈ t.parties \ G.corrupt, Idle o d j (c j) (some p) m z.2.1) →
      GivesF g D (signingSessions t i S c n p signed) m z (s.awaitRequest i) fun y m' z' s' => Off g key u m' z' ∨ Over s₀ y s' := by
  induction n with
  | zero => intro p signed m z s h _; rw [FaithfulState.awaitRequest, if_pos h.fuel]; exact GivesF.pure (.inr h.over)
  | succ n ih =>
    intro p signed m z s h rest
    rw [signingSessions, FaithfulState.awaitRequest, if_neg (by rw [h.fuel]; nofun)]
    refine GivesF.bind (GivesF.hear fun w s₁ hw => ?_)
    obtain ⟨-, e₁⟩ := Prod.mk.inj (says_pure hw)
    simp only [h.pool, Option.elim] at e₁
    simp only [Driver.act, h.pool, Option.bind_some]
    generalize (D.request p).filter _ = y at e₁ ⊢
    rcases y with _ | ⟨ts, msg⟩
    · subst e₁; exact GivesF.pure (.inr (Ready.over ⟨h.key, h.plan, h.picked, h.left, h.share, h.task, h.batch, h.fuel, rfl, h.mark, h.keep⟩))
    dsimp only at e₁ ⊢
    set p' : ReadyBatch := { p with image := fun τ => if τ ∈ ts then none else p.image τ }
    refine GivesF.bind ((late_eq_lateD t i S _ _ _ _ _ _ _ ▸ late_ruleF (s₀ := { s₁ with pool := some p' }) (wv := true) (fun _ => none) _ hS true
      (fun e => absurd e (e₁ ▸ h.batch)) _ (door_wave (key := key) (u := u) ts msg hd rest) (fun _ => .move _) (fun _ => clear_wave)
      (fun said w s' _ hs => ?_) nofun (sign G g t i o p ts msg hG ok ho) (.inr (signing_flies ..)) fun y hy => ?_).mono fun y m₂ z₂ s₂ h₂ => ?_)
    · subst e₁
      simp only [Says, FaithfulState.step, Option.elim, h.task] at hs
      have e := says_goOn hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      refine ⟨_, ?_, rfl, rfl⟩
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun n => if_neg n⟩, fun _ => rfl,
        fun j hj => ⟨h.keep j hj, rfl, fun e => absurd e h.batch⟩⟩
    · cases hy; exact Nat.lt_succ_self _
    rcases or_assoc.2 (h₂.imp_right (Or.imp_left And.right)) with off | h₂
    · refine Off.keeps off ?_
      cases y
      exacts [.pure _, (Rises.hear _).bind fun _ => .waves _ _ _ _ _ _]
    rcases y with y | ⟨b, c'⟩
    · exact h₂.elim
    obtain ⟨-, fr, lead, q, u', ri, rfl, fin⟩ := h₂
    have nb : ¬ isKeygen s₁.t := e₁ ▸ h.batch
    rcases b with _ | b
    swap
    · exact fin.2.1.elim
    have tell : u'.placed true i = { u' with phase := .tell i } := by
      rcases fin with e | ⟨f, k, e, e0⟩
      · exact waved_last (f := {}) (k := fun _ _ => .fail) (.inl ((ri.lead nb).trans e))
      · exact waved_last (.inr ⟨(ri.lead nb).trans e, e0⟩)
    rw [tell]
    refine GivesF.bind (GivesF.hear fun w s₃ hw => ?_)
    obtain ⟨-, rfl⟩ := Prod.mk.inj (says_pure hw)
    have l := ri.like
    subst e₁
    exact ih ⟨l.key.trans h.key, l.plan.trans h.plan, l.picked.trans h.picked, l.left.trans h.left, (l.share nb).trans h.share,
      (congrArg _ l.t).trans h.task, l.t ▸ nb, l.fuel.trans (by simp [h.fuel]), l.pool, by simp [l.signed, h.mark, Driver.act],
      fun j hj => (ri.seats j hj).1⟩ fun j hj => .inr (fr j hj _ rfl)

theorem views_push {h : RoundLog G} (f : Follows t s₀ h s) (ne : h.rounds ≠ []) (said) :
    (views h).dropLast ++ [{ ({ h.last with said := said } : View G) with said := fun _ => .quiet }] = views h := by
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left ne
  have := (f.plain y (by simp [e])).1
  simp [views, RoundLog.last, e, ← this]
theorem says_pass {h : RoundLog G} {κ said w s'} (f : Follows t s₀ h s) (ne : h.rounds ≠ []) (ph : s₀.phase = .early i) (ht : s₀.t = t)
    (done : (t.plan.party t i).after h.gots = .done κ) (ns : ∀ j k d, said j ≠ Response.disclosed k d)
    (hs : Says g D s { h.last with said := said } w s') :
    let u := FaithfulState.gone g { s with keep := fun j => (s.commit (views h) j).1 } (fun j => (s.commit (views h) j).2) (s.commit (views h) i).2
    w = u.messages ∧ s' = u.afterOpeningRound i := by
  have e1 : s.phase = .early i := by rw [f.same]; exact ph
  have e2 : s.views = some (views h).dropLast := by rw [f.same]; exact if_neg ne
  have e3 : s.stepsAfter (views h) i = .done κ := by
    rw [← done, FaithfulState.stepsAfter, show s.t = t by rw [f.same]; exact ht, views, List.map_map]; rfl
  simp only [Says, FaithfulState.step, e1, e2, views_push f ne, e3, if_true] at hs
  rw [if_neg (by rintro ⟨j, hj⟩; split at hj; exacts [ns _ _ _ ‹_›, nomatch hj])] at hs
  simp only [← e1, ← e2] at hs
  have e := says_goOn hs
  exact Prod.mk.inj e
theorem Follows.like {h : RoundLog G} (f : Follows t s₀ h s) : Like s₀ s := by
  rw [f.same]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
theorem last_clean {h : RoundLog G} (f : Follows t s₀ h s) (ne : h.rounds ≠ []) (j) : (h.last.priv j).spoiled = ∅ := by
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left ne
  have := (f.plain y (by simp [e])).2 j
  simpa [RoundLog.last, e] using this
theorem batch_ruleF (early : EarlyRule) (door : LoadDoor) (load : LoadAlike) (sign : SignAlike) (hG : G.Ok)
    (hρ : Fitting (G := G) Task.plan) {S : List (Party G)} {K : Size} (ht : t = .batch S.toFinset key K) (ok : t.Ok) (hz : Reached g z)
    (hi : i ∈ t.signers) {n : ℕ} (ph : s₀.phase = .early i) (st : s₀.t = t) (vs : s₀.views = none) (fu : s₀.fuel = n) (sg : s₀.signed = false)
    (sh : ∀ j ∈ t.parties ∩ G.corrupt, s₀.share j = curve t.f u (G.point j)) :
    GivesF g D (batch S i key K n) m z s₀ fun y m' z' s' => Off g key u m' z' ∨ Over s₀ y s' := by
  have hb : t.Batch := ⟨ok, _, _, _, ht⟩
  have okA := ok.after hG
  have hS : t.afterCommit.parties ⊆ t.parties := by rw [Task.after_old]; exact Task.keepers_subset _
  have nb : ¬ isKeygen s₀.t := by rw [st, ht]; nofun
  rw [batch, ← ht]
  refine GivesF.bind ((early G g D t key i m z s₀ hG hρ ⟨ok, hb.new⟩ hi hz ph st vs).both reached_steady hz fun y m₁ z₁ s₁ h₁ h => ?_)
  rcases y with y | ⟨κ, h', c⟩
  · refine GivesF.pure ?_
    by_cases hm : m₁.missed ⊆ G.corrupt
    · obtain ⟨rfl, T, l, rfl⟩ := h hb hm
      exact .inr ⟨rfl, rfl, rfl, rfl, by simp [FaithfulState.batchOver, sg], fun f hf => by cases hf; rfl⟩
    · exact .inl (.inr hm)
  obtain ⟨tied, done, f⟩ := h
  have lk := f.like
  obtain ⟨o, d, hd, dr, ho, ld, en⟩ := door G g t i h' c κ m₁ z₁ s₀ s₁ hG hρ ⟨ok, hb.new⟩ hi h₁ st tied done f _ key K u ht
    fun j hj => (congrFun (lk.share nb) j).trans (sh j hj)
  refine GivesF.bind ((late_eq_lateD t.afterCommit i t.parties _ _ _ _ _ _ _ ▸ late_ruleF (s₀ := s₀) (wv := false) some _ hS true (fun _ => rfl) _ dr
    (fun _ => .move _) (fun j => clear_reply hG hρ (last_clean f tied.some j)) (fun said w s' ns hs => ?_) nofun
    (load G g t.afterCommit i o key _ κ.revealed hG okA ho) (.inr (loading_flies ..)) nofun).mono fun y m₂ z₂ s₂ h₂ => ?_)
  · obtain ⟨rfl, rfl⟩ := says_pass f tied.some ph st done ns hs
    refine ⟨_, ?_, rfl, rfl⟩
    exact ⟨⟨lk.key, lk.plan, lk.picked, lk.left, lk.fuel, lk.signed, lk.t, lk.pool, fun n => (if_neg (lk.t ▸ n)).trans (lk.share n)⟩,
      fun _ => congrArg (PartySteps.run g) ld, fun j hj => ⟨congrArg Prod.fst (en j hj), congrArg (PartySteps.run g) (congrArg Prod.snd (en j hj)),
        fun e => absurd e nb⟩⟩
  rcases or_assoc.2 (h₂.imp_right (Or.imp_left And.right)) with off | h₂
  · refine Off.keeps off ?_
    rcases y with y | ⟨_ | p, c⟩
    exacts [.pure _, .pure _, .waves _ _ _ _ _ _]
  rcases y with y | ⟨b, c'⟩
  · exact h₂.elim
  obtain ⟨-, -, lead, q, u', ri, rfl, fin⟩ := h₂
  have l := ri.like
  have nu : ¬ isKeygen u'.t := l.t ▸ nb
  rcases b with _ | p
  · have : u'.placed false i = u'.batchOver none := by
      rcases fin with e | ⟨f, k, e, e0⟩
      · exact loaded_last (f := {}) (k := fun _ _ => .fail) nu (.inl ((ri.lead nb).trans e))
      · exact loaded_last nu (.inr ⟨(ri.lead nb).trans e, e0⟩)
    rw [this]
    exact GivesF.pure (.inr ⟨rfl, l.key, l.left, l.share nb, by simp [FaithfulState.batchOver, l.signed, sg, l.plan], nofun⟩)
  obtain ⟨rfl, fin, d', hd', rest⟩ := fin
  rw [show u'.placed false i = _ from loaded_done nu (ri.lead nb)]
  refine waves_ruleF sign hG okA ho hS (hd'.trans hd) n ⟨l.key, l.plan, l.picked, l.left, l.share nb, congrArg _ (l.t.trans st), nu,
    l.fuel.trans fu, rfl, l.signed.trans sg, fun j hj => (ri.seats j hj).1⟩ fun j hj => ?_
  obtain ⟨⟨x, hc, a, ha, h1, h2, h3, h4⟩, -⟩ := rest j hj
  rw [fin j (mem_sdiff.1 hj).1] at h4
  exact .inr ⟨hc, a, ha, h1, h2, h3, .inr h4.2⟩

theorem size_ok (D : Driver G) : 4 ≤ D.size ∧ D.size ≤ 32 ∧ 4 ∣ D.size := by
  unfold Driver.size
  split_ifs with h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h <;> rw [h] <;> decide
  · decide
theorem life_ruleF (early : EarlyRule) (door : LoadDoor) (load : LoadAlike) (sign : SignAlike) (hG : G.Ok)
    (hρ : Fitting (G := G) Task.plan) (n : ℕ) : ∀ {p : Selector G} {m z s}, Reached g z → p.Inv key.committee G.corrupt → s.phase = .pick → s.key = key →
    s.plan = p → s.left = n → (∀ j ∈ G.members key.committee ∩ G.corrupt, s.share j = curve (G.f key.committee) u (G.point j)) →
    GivesF g D (lifetime key D.size n p) m z s fun y m' z' _ => Off g key u m' z' ∨ ∀ x ∈ y.2, ¬ x.2.Nonempty := by
  have hC : #(G.corrupt ∩ G.members key.committee) ≤ G.f key.committee := by rw [inter_comm]; exact (hG.2 _).2.1
  have hk := size_ok D
  induction n with
  | zero => exact fun _ _ _ _ _ _ _ => GivesF.pure (.inr nofun)
  | succ n ih =>
    intro p m z s hz hp ph sk sp sl sh
    rw [lifetime]
    refine GivesF.bind (GivesF.hear fun w s₁ hw => ?_)
    simp only [Says, FaithfulState.step, ph, sk, sp] at hw
    obtain ⟨-, e₁⟩ := Prod.mk.inj (says_pure hw)
    simp only [Driver.act]
    split
    swap
    · exact GivesF.pure (.inr nofun)
    rename_i p₁ i W e
    rw [e] at e₁
    have e1 : (p.pick key.committee D.search).1 = p₁ := congrArg Prod.fst e
    have e2 : (p.pick key.committee D.search).2 = some (i :: W) := congrArg Prod.snd e
    obtain ⟨inv, picked, -⟩ := pickInv G key.committee G.corrupt p D.search hp
    have pk := picked _ e2
    have ok : (Task.batch (i :: W).toFinset key ((if p₁.failed then 4 else D.size : ℕ) : Size)).Ok :=
      ⟨fun j hj => (pk.2.1 j (List.mem_toFinset.1 hj)).1, ⟨i, by simp [Task.parties]⟩, pick_size hp e2, by
        dsimp only; split_ifs
        exacts [⟨by decide, by decide, by decide, .inl ⟨rfl, rfl⟩⟩, ⟨hk.1, hk.2.1, hk.2.2, .inl ⟨rfl, rfl⟩⟩]⟩
    subst e1
    obtain ⟨okw, keep, -⟩ := Packed.Bound.widen_task e2 ok
    dsimp only at e₁
    generalize (p.pick key.committee D.search).1.widen key.committee (i :: W) = sw at okw keep e₁ ⊢
    rcases sw with ⟨S, k', w'⟩
    dsimp only at okw keep e₁ ⊢
    refine GivesF.bind ((batch_ruleF (s₀ := s₁) (u := u) early door load sign hG hρ rfl okw hz
      (by rw [keep]; exact List.mem_toFinset.2 List.mem_cons_self) (by rw [e₁]) (by rw [e₁]) (by rw [e₁]) (by rw [e₁]; simp [sl]) (by rw [e₁])
      fun j hj => by rw [e₁]; exact sh j (inter_subset_inter okw.1 (Subset.refl _) hj)).both reached_steady hz fun ⟨y, b⟩ m₂ z₂ s₂ h₂ h => ?_)
    rcases h with off | ⟨o1, o2, o3, o4, o5, o6⟩
    · exact Off.keeps off ((Rises.life _ _ _ _).bind fun _ => .pure _)
    have inv' : (p.after key.committee D.search b).Inv key.committee G.corrupt := by cases b; exacts [inv, inv.failed false]
    have pk' : Picked key.committee (p.after key.committee D.search b) (i :: W) := by cases b <;> exact pk
    subst e₁
    have inv'' : (y.elim (p.after key.committee D.search b) ((p.after key.committee D.search b).note key.committee (i :: W))).Inv key.committee G.corrupt := by
      rcases y with _ | y
      · exact inv'
      · cases o6 y rfl
        exact noteInv G _ _ G.corrupt _ _ {} hG hC inv' pk' ⟨nofun, nofun, ⟨List.nodup_nil, nofun⟩, nofun⟩
    refine GivesF.bind ((ih h₂ inv'' o1 o2 o5 (o3.trans (by simp [sl])) fun j hj => (congrFun o4 j).trans (sh j hj)).mono
      fun r m₃ z₃ s₃ h₃ => GivesF.pure (h₃.imp_right fun h₃ x hx => ?_))
    rcases List.mem_append.1 hx with hx | hx
    · rcases y with _ | y
      · cases hx
      · cases o6 y rfl
        cases List.mem_singleton.1 hx
        simp [Finding.Nonempty]
    · exact h₃ x hx
end MoulinMajority.Live
