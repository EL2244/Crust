import Nunatak.Engine.Proof.Honest.Halves
import Nunatak.Engine.Proof.Honest.Dealt
/-! # What live states of the engine hold of the runs whose signers are both honest -/
noncomputable section
namespace Nunatak.Engine.Honest
open Classical Finset Function Common Nunatak.Protocol Tools Hosts Inputs
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
variable {F : Field₂} {M : EtaMac}

theorem gOf_spec {c : Corruption} {z : RState F M} (hz : z.Good c) (p : Party) (plan : Plan)
    (ht : ∀ x ∈ plan.old, ∃ g, (p, x.1, x.2.val, plan.roles, g) ∈ z.kept) (j : ℕ) :
    (plan.oldAt j = none → z.gOf p plan j = 0) ∧ ∀ x, plan.oldAt j = some x →
      ∃ e ∈ z.kept, e.2.1 = x.1 ∧ e.2.2.1 = x.2.val ∧ e.2.2.2.1 = plan.roles ∧ e.2.2.2.2 = z.gOf p plan j := by
  refine ⟨fun h => by simp only [RState.gOf, h], fun x ho => ?_⟩
  have hx : x ∈ plan.old := by
    unfold Plan.oldAt at ho; split_ifs at ho; exact List.mem_of_getElem? ho
  obtain ⟨g, hg⟩ := ht x hx
  simp only [RState.gOf, ho]
  rcases hf : z.kept.find? _ with _ | k
  · exact absurd (List.find?_eq_none.1 hf _ hg) (by simp)
  · have := List.find?_some hf
    simp only [decide_eq_true_eq] at this
    obtain ⟨rq, a₁, a₂, -⟩ := hz.kept k (List.mem_of_find?_eq_some hf)
    obtain ⟨rq', b₁, b₂, -⟩ := hz.kept _ hg
    obtain rfl : rq = rq' := hz.names.one _ a₁ _ b₁ this.2.1
    exact ⟨k, List.mem_of_find?_eq_some hf, this.2.1, this.2.2, a₂.trans b₂.symm, rfl⟩
theorem ends_keep {α : Type} {p : Ask F M α} {key : B32} (hp : Avoids (EndIn (· ≠ key)) p) {T T' : Table F M} {a : α}
    (h : (a, T') ∈ (lr p T).support) {k i tr} (e : (T' (.mac k (.fin i tr))).isSome) : k = key ∨ (T (.mac k (.fin i tr))).isSome := by
  by_cases hk : k = key
  · exact .inl hk
  · exact .inr (avoids_keeps _ hp h (z := .mac k (.fin i tr)) hk ▸ e)
theorem ends_same {α : Type} {p : Ask F M α} (hp : Avoids IsEnd p) {T T' : Table F M} {a : α}
    (h : (a, T') ∈ (lr p T).support) {k i tr} (e : (T' (.mac k (.fin i tr))).isSome) : (T (.mac k (.fin i tr))).isSome :=
  avoids_keeps _ hp h (z := .mac k (.fin i tr)) trivial ▸ e
theorem real_plain (I : Inputs F M) (x : Part F M) : (Play.real : Play F M).plain I x = I.unpad x := by
  simp only [Play.real]
theorem shape_of_accepts {I : Inputs F M} {P : Part F M} {st : RunState F M} {b : Body F} {T T' : Table F M} {a : Prop}
    (h : (a, T') ∈ (lr (I.accepts P st b) T).support) (ha : a) : shapeOk I.total st b := by
  rw [accepts_eq] at h
  refine lawWith_leaves (P := fun a : Prop => a → shapeOk I.total st b) ?_ _ _ h ha
  exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ =>
    leaves_pure fun h => h.1
theorem hidden_of_both {c : Corruption} {roles : Roles} (h : BothHonest c roles) : hiddenKey c (roles 0) := fun hc => by
  rw [← (dealer_of_both hc h).2]; exact Equiv.apply_symm_apply _ _

namespace Setup
variable [EarlyRule] (S : Setup F M) (Θ : SeedTable F M)
/-- The inputs of a run in the engine. -/
abbrev own (r : Run F M) (rq : Request) (sd : Sid) : Inputs F M := Run.inputs F M S.a.2 r rq sd (S.seeds Θ rq sd)
/-- What a live state holds of a run whose signers are both honest. -/
structure RunOk (u : U F M) (r : Run F M) : Prop where
  none : r.st.part = none → r.gs = none
  part : ∀ rq sd P, r.request = some rq → r.sid = some sd → r.st.part = some P → ∃ gs, r.gs = some gs ∧
    Sound u.2 (S.own Θ r rq sd) P gs ((S.seeds Θ rq sd (pieceOf (1 - r.me)) sd).coins r.me) r.st ∧
    (¬ S.c.At rq.plan.roles 0 → ∃ out, replay u.2 (S.deal Θ rq sd) = some out ∧
      (S.own Θ r rq sd).unpad (sideOf r.me out) = some P)
  done : r.done → r.st.mine.filterMap (·.fin) ≠ []
  old : ∀ j, (r.plan.oldAt j = Option.none → r.gOld j = 0) ∧ ∀ x, r.plan.oldAt j = some x →
    ∃ e ∈ u.1.1.kept, e.2.1 = x.1 ∧ e.2.2.1 = x.2.val ∧ e.2.2.2.1 = r.plan.roles ∧ e.2.2.2.2 = r.gOld j
/-- A kept rounding is the one that a done run of its name computes. -/
def KeptOk (z : RState F M) (e : Kept) : Prop :=
  ∃ r ∈ z.runs, r.done ∧ r.sid = some e.2.1 ∧ ∀ rq, r.request = some rq →
    e.2.2.2.2 = (S.own Θ r rq e.2.1).gFresh r.st (toCap e.2.2.1)
/-- What live states of the engine hold. -/
structure Held (u : U F M) : Prop where
  good : u.1.1.Good S.c
  keyed : Keyed Θ u
  runs : ∀ r ∈ u.1.1.runs, BothHonest S.c r.plan.roles → S.RunOk Θ u r
  kept : ∀ e ∈ u.1.1.kept, BothHonest S.c e.2.2.2.1 → S.KeptOk Θ u.1.1 e
  dealt : ∀ d ∈ u.1.1.dealt, replay u.2 (S.deal Θ d.1 d.2.1) = some d.2.2
variable {S Θ} {z z' : RState F M} {st st' : EagerState F M} {T T' : Table F M} {r : Run F M} {rq : Request} {sd : Sid}
omit [EarlyRule] in
theorem RunOk.mono {u u' : U F M} (h : S.RunOk Θ u r) (hT : Extends u.2 u'.2) (hk : u.1.1.kept ⊆ u'.1.1.kept) : S.RunOk Θ u' r :=
  ⟨h.none, fun rq sd P a b c => let ⟨gs, d₁, d₂, d₃⟩ := h.part rq sd P a b c
    ⟨gs, d₁, d₂.mono hT, fun hc => let ⟨o, e₁, e₂⟩ := d₃ hc; ⟨o, replayMono _ _ _ _ hT e₁, e₂⟩⟩, h.done,
    fun j => ⟨(h.old j).1, fun x hx => let ⟨e, a, b⟩ := (h.old j).2 x hx; ⟨e, hk a, b⟩⟩⟩
omit [EarlyRule] in
theorem key_held (hz : z.Good S.c) (hk : Keyed Θ ((z, st), T)) (hF : S.Fetched Θ z st rq sd) (hn : (rq, sd) ∈ z.names)
    (hh : hiddenKey S.c (rq.plan.roles 0)) : (S.seeds Θ rq sd 2 sd).exchangeMac ∈ st.hiddenKeys := by
  obtain ⟨rq', a, b⟩ := hk.2 _ _ (hF.1 hh)
  obtain rfl : rq' = rq := hz.names.one _ a _ hn rfl
  have hh' : hiddenKey S.c (rq'.plan.roles (lacking 2)) := hh
  refine b ?_
  simp only [pieceLackedBy, Equiv.symm_apply_apply, fetched, cutAt, ite_self, SeedView.of, tableView, hh', if_true]
  exact List.mem_singleton.2 rfl
omit [EarlyRule] in
theorem kept_same {u : U F M} (h : S.Held Θ u) {e e' : Kept} (he : e ∈ u.1.1.kept) (he' : e' ∈ u.1.1.kept)
    (hb : BothHonest S.c e.2.2.2.1) (h₁ : e.2.1 = e'.2.1) (h₂ : e.2.2.1 = e'.2.2.1) (h₃ : e.2.2.2.1 = e'.2.2.2.1) :
    e.2.2.2.2 = e'.2.2.2.2 := by
  obtain ⟨r, a₁, a₂, a₃, a₄⟩ := h.kept e he hb
  obtain ⟨r', b₁, b₂, b₃, b₄⟩ := h.kept e' he' (h₃ ▸ hb)
  obtain ⟨rq, n₁, n₂, -⟩ := h.good.kept e he
  rw [← h₁] at b₃ b₄
  obtain ⟨q₁, q₂⟩ := plan_eq h.good a₁ n₁ a₃
  obtain ⟨q₃, q₄⟩ := plan_eq h.good b₁ n₁ b₃
  rw [a₄ rq q₁, b₄ rq q₃, h₂]
  by_cases hm : r.me = r'.me
  · rw [h.good.unique a₁ b₁ hm a₃ b₃]
  rw [n₂] at hb
  have full {r : Run F M} (a₁ : r ∈ u.1.1.runs) (a₂ : r.done) (a₃ : r.sid = some e.2.1) (q₁ : r.request = some rq)
      (q₂ : r.plan = rq.plan) : Full (S.own Θ r rq e.2.1) r.st := by
    have ok := h.runs r a₁ (q₂ ▸ hb)
    rcases hP : r.st.part with _ | P
    · simp [(h.good.noPart r a₁ hP).2.2] at a₂
    · obtain ⟨gs, -, s, -⟩ := ok.part rq _ P q₁ a₃ hP
      exact s.levelFull (s.endLevels (ok.done a₂))
  have f₁ := full a₁ a₂ a₃ q₁ q₂; have f₂ := full b₁ b₂ b₃ q₃ q₄
  have e₁ : halvesOf r.st false = halvesOf r'.st true :=
    ((h.good.bodies r a₁ r' b₁ rq _ q₁ a₃ b₃ (Ne.symm hm) hb.1 hb.2).flatMap _).eq_of_length (f₁.2.trans f₂.1.symm)
  have e₂ : halvesOf r'.st false = halvesOf r.st true :=
    ((h.good.bodies r' b₁ r a₁ rq _ q₃ b₃ a₃ hm hb.1 hb.2).flatMap _).eq_of_length (f₂.2.trans f₁.1.symm)
  have e₃ : opened r.st = opened r'.st := by funext o k c; simp only [opened, e₁, e₂, add_comm]
  unfold gFresh openedOn
  rw [e₃]; rfl
omit [EarlyRule] in
/-- At a relay between two honest runs, the two runs form a pair. -/
theorem pair_of {u : U F M} (h : S.Held Θ u) (hr : r ∈ u.1.1.runs) (hb : BothHonest S.c r.plan.roles) (hq : r.request = some rq)
    (hs : r.sid = some sd) {P : Part F M} (hP : r.st.part = some P) {b : Body F} (ho : Relayed u.1.1 r sd b) :
    ∃ r' P' gs, r' ∈ u.1.1.runs ∧ r'.me = 1 - r.me ∧ r'.sid = some sd ∧ r'.request = some rq ∧ r'.plan = r.plan ∧
      r'.st.part = some P' ∧ u.1.1.otherPart r sd P = P' ∧
      Pair u.2 (S.own Θ r rq sd) (S.own Θ r' rq sd) P P' gs r.st r'.st b := by
  obtain ⟨r', a₁, a₂, a₃, a₄, a₅⟩ := ho
  have hp := (Run.request_some hq).1
  obtain ⟨q₁, q₂⟩ := plan_eq h.good a₁ (named_of_run h.good hr hq hs) a₃
  obtain ⟨P', hP'⟩ := Option.isSome_iff_exists.1 (h.good.sentPart r' a₁ fun h0 => by simp [h0] at a₄)
  have ok := h.runs r hr hb
  have ok' := h.runs r' a₁ (q₂ ▸ hp ▸ hb)
  obtain ⟨gs, g₁, s₁, -⟩ := ok.part rq sd P hq hs hP
  obtain ⟨gs', g₂, s₂, -⟩ := ok'.part rq sd P' q₁ a₃ hP'
  obtain rfl : gs = gs' := Option.some.inj (g₁.symm.trans (a₅.symm.trans g₂))
  have hm : 1 - r'.me = r.me := by rw [a₂]; simp
  have hb' : BothHonest S.c rq.plan.roles := hp ▸ hb
  refine ⟨r', P', gs, a₁, a₂, a₃, q₁, q₂.trans hp, hP', ?_, rfl, rfl, rfl, a₂, rfl, fun n _ => ?_, hp ▸ (h.good.honest r hr).2.2,
    by simpa only [Run.inputs, a₂] using s₁, by simpa only [Run.inputs, Inputs.other, hm, ← a₂] using s₂,
    h.good.bodies r hr r' a₁ rq sd hq hs a₃ (a₂ ▸ one_sub_ne _) hb'.1 hb'.2,
    h.good.bodies r' a₁ r hr rq sd q₁ a₃ hs (a₂ ▸ (one_sub_ne _).symm) hb'.1 hb'.2, a₄⟩
  · unfold RState.otherPart
    rcases hf : u.1.1.runs.find? _ with _ | y
    · exact absurd (List.find?_eq_none.1 hf _ a₁) (by simp [a₂, a₃])
    · have := List.find?_some hf
      simp only [decide_eq_true_eq] at this
      rw [h.good.unique (List.mem_of_find?_eq_some hf) a₁ (this.1.trans a₂.symm) this.2 a₃]
      simp [hP']
  · show r'.gOld n = r.gOld n
    have hpl : r'.plan = r.plan := q₂.trans hp
    rcases hx : r.plan.oldAt n with _ | x
    · rw [(ok.old n).1 hx, (ok'.old n).1 (hpl ▸ hx)]
    · obtain ⟨e, b₁, b₂, b₃, b₄, b₅⟩ := (ok.old n).2 x hx
      obtain ⟨e', c₁, c₂, c₃, c₄, c₅⟩ := (ok'.old n).2 x (hpl ▸ hx)
      rw [← b₅, ← c₅, kept_same h b₁ c₁ (b₄ ▸ hb) (b₂.trans c₂.symm) (b₃.trans c₃.symm) (b₄.trans (hpl.symm ▸ c₄.symm))]
omit [EarlyRule] in
theorem keptOk_set {i : ℕ} {r' : Run F M} (hi : z.runs[i]? = some r) (hr : z'.runs = z.runs.set i r')
    (h : r.done → r.sid.isSome → r' = { r with st := { r.st with failed := r'.st.failed } }) {e : Kept} (he : S.KeptOk Θ z e) :
    S.KeptOk Θ z' e := by
  obtain ⟨y, a₁, a₂, a₃, a₄⟩ := he
  by_cases e' : y = r
  · subst e'
    refine ⟨r', hr ▸ List.mem_set (List.getElem?_eq_some_iff.1 hi).1 _, ?_⟩
    rw [h a₂ (by simp [a₃])]
    exact ⟨a₂, a₃, fun rq hq => (a₄ rq hq).trans (congrFun (gFresh_eq _ fun _ => rfl) _)⟩
  · exact ⟨y, hr ▸ List.mem_set_of_ne' a₁ hi e', a₂, a₃, a₄⟩

/-- Each small move of the engine keeps what live states hold. -/
theorem held_move {u u' : U F M} (m : S.Move Θ Play.real u u') (hl : u'.1.1.Live) (h : S.Held Θ u) : S.Held Θ u' := by
  have hg := m.good decodes_real h.good hl
  have hT := m.grows
  have hn := m.names
  have hl₀ := live_of_prefix m.slips hl
  have dealt (e : u'.1.1.dealt = u.1.1.dealt) : ∀ d ∈ u'.1.1.dealt, replay u'.2 (S.deal Θ d.1 d.2.1) = some d.2.2 :=
    fun d hd => replayMono _ _ _ _ hT (h.dealt d (e ▸ hd))
  have keyed (e₁ : u'.1.2.readSeeds = u.1.2.readSeeds) (e₂ : u'.1.2.hiddenKeys = u.1.2.hiddenKeys)
      (e₃ : u'.1.1.forgerKeys = u.1.1.forgerKeys) (e₄ : ∀ k i tr, (u'.2 (.mac k (.fin i tr))).isSome →
        (k ∈ u.1.2.hiddenKeys ∨ k ∈ u.1.1.forgerKeys) ∨ (u.2 (.mac k (.fin i tr))).isSome) : Keyed Θ u' :=
    ⟨fun k i tr e => e₂ ▸ e₃ ▸ (e₄ k i tr e).elim id (h.keyed.1 k i tr),
      fun p sd e => let ⟨rq, a, b⟩ := h.keyed.2 p sd (e₁ ▸ e); ⟨rq, hn a, e₂ ▸ b⟩⟩
  have runs {i : ℕ} {r r' : Run F M} (hr : u'.1.1.runs = u.1.1.runs.set i r') (hk : u.1.1.kept ⊆ u'.1.1.kept)
      (h' : BothHonest S.c r'.plan.roles → S.RunOk Θ u' r') : ∀ y ∈ u'.1.1.runs, BothHonest S.c y.plan.roles → S.RunOk Θ u' y :=
    fun y hy hb => (List.mem_or_eq_of_mem_set (hr ▸ hy)).elim (fun a => (h.runs y a hb).mono hT hk) fun a => a ▸ h' (a ▸ hb)
  have key {rq : Request} {sd : Sid} (hF : S.Fetched Θ u.1.1 u.1.2 rq sd) (hnm : (rq, sd) ∈ u.1.1.names) :
      (S.seeds Θ rq sd 2 sd).exchangeMac ∈ u.1.2.hiddenKeys ∨ (S.seeds Θ rq sd 2 sd).exchangeMac ∈ u.1.1.forgerKeys := by
    by_cases hh : hiddenKey S.c (rq.plan.roles 0)
    · exact .inl (key_held h.good h.keyed hF hnm hh)
    · exact .inr (hF.2.1 hh)
  cases m.kind with
  | note a b c d =>
    exact ⟨hg, d h.good hl h.keyed, fun r hr hb => (h.runs r (a ▸ hr) hb).mono hT (b ▸ fun _ x => x),
      fun e he hb => by have := h.kept e (b ▸ he) hb; unfold KeptOk at *; rwa [a], dealt c⟩
  | add r a₁ a₂ a₃ a₄ a₅ =>
    refine ⟨hg, keyed rfl rfl rfl fun _ _ _ => .inr, fun y hy hb => ?_, fun e he hb => ?_, h.dealt⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact (h.runs y hy hb).mono hT fun _ x => x
      · obtain rfl := List.mem_singleton.1 hy
        exact ⟨fun _ => a₃, fun _ _ _ _ _ e => by simp [a₁] at e, fun e => by simp [a₂] at e,
          fun j => a₄ ▸ gOf_spec h.good _ _ a₅ j⟩
    · obtain ⟨y, b₁, b₂⟩ := h.kept e he hb; exact ⟨y, List.mem_append_left _ b₁, b₂⟩
  | adopt i r n₂ sd hi ho =>
    have hm := List.mem_of_getElem? hi
    have hs := h.good.otherName r hm ho
    refine ⟨hg, keyed rfl rfl rfl fun _ _ _ => .inr, runs (r := r) rfl (fun _ x => x) fun hb => ?_,
      fun e he hb => keptOk_set hi rfl (fun _ e => by simp [hs] at e) (h.kept e he hb), h.dealt⟩
    have ok := h.runs r hm hb
    exact ⟨ok.none, fun _ _ _ _ _ e => by simp [(h.good.noName r hm hs).1] at e, ok.done, ok.old⟩
  | deal rq sd out hd =>
    refine ⟨hg, keyed rfl rfl rfl fun k i tr e => .inr ?_, fun r hr hb => (h.runs r hr hb).mono hT fun _ x => x, h.kept,
      fun d hd' => ?_⟩
    · exact ends_same (plain_dealer ..).2 hd e
    · rcases List.mem_append.1 hd' with a | a
      · exact replayMono _ _ _ _ hT (h.dealt d a)
      · obtain rfl := List.mem_singleton.1 a
        exact replayRecords _ _ _ (plain_dealer ..).1 _ hd
  | fail i r hi a₁ a₂ a₃ a₄ =>
    refine ⟨hg, keyed rfl rfl a₄ fun _ _ _ => .inr, runs (r := r) a₁ (a₂ ▸ fun _ x => x) fun hb => ?_,
      fun e he hb => keptOk_set hi a₁ (fun _ _ => rfl) (h.kept e (a₂ ▸ he) hb), dealt a₃⟩
    have ok := (h.runs r (List.mem_of_getElem? hi) hb).mono hT (a₂ ▸ fun _ x => x)
    exact ⟨ok.none, fun rq sd P a b c => let ⟨gs, d₁, d₂, d₃⟩ := ok.part rq sd P a b c; ⟨gs, d₁, d₂.fail, d₃⟩, ok.done, ok.old⟩
  | @part z st T T₁ T' i r rq sd x P gs st' hi hq hs hP hf hx hF hgv hpl hd hst =>
    have hm := List.mem_of_getElem? hi
    have hnm := named_of_run h.good hm hq hs
    obtain ⟨n₁, n₂, n₃⟩ := h.good.noPart r hm hP
    simp only [inp, pick_real, real_view, real_plain] at hpl hd hst
    have hst₀ : ({ r.st with part := some P } : RunState F M) = ⟨some P, [], [], r.st.failed⟩ := by simp only [n₁, n₂]
    have s₀ : Sound T₁ (S.own Θ r rq sd) P gs ((S.seeds Θ rq sd (pieceOf (1 - r.me)) sd).coins r.me) { r.st with part := some P } :=
      hst₀ ▸ Sound.init (replayRecords _ _ _ (plain_digests ..).1 _ hd) _ _
    refine ⟨hg, keyed rfl rfl rfl fun k i tr e => ?_, runs (r := r) rfl (fun _ x => x) fun hb => ?_,
      fun e he hb => keptOk_set hi rfl (fun e => by simp [n₃] at e) (h.kept e he hb), dealt rfl⟩
    · have d₁ (e : (T₁ (.mac k (.fin i tr))).isSome) : (T (.mac k (.fin i tr))).isSome :=
        ends_same (plain_digests ..).2 hd e
      rcases hst with ⟨-, out, ho, -⟩ | ⟨-, rfl, -⟩
      · exact (ends_keep (avoids_nextBody _ _ _ (not_not.2 rfl)) ho e).imp (fun a : k = _ => a ▸ key hF hnm) d₁
      · exact .inr (d₁ e)
    have ok := h.runs r hm hb
    have hs' : st'.part = some P ∧ Sound T' (S.own Θ r rq sd) P gs ((S.seeds Θ rq sd (pieceOf (1 - r.me)) sd).coins r.me) st' := by
      rcases hst with ⟨hme, out, ho, rfl⟩ | ⟨-, rfl, rfl⟩
      · exact ⟨rfl, (s₀.mono (grows ho)).send (by simp [n₁, n₂, Run.inputs, hme]) (replayRecords _ _ _ (noDraw_nextBody ..) _ ho)⟩
      · exact ⟨rfl, s₀⟩
    refine ⟨fun e => by simp [hs'.1] at e, fun rq' sd' P' a b c => ?_, fun e => by simp [n₃] at e, ok.old⟩
    obtain rfl : rq = rq' := Option.some.inj (hq.symm.trans a)
    obtain rfl : sd = sd' := Option.some.inj (hs.symm.trans b)
    obtain rfl : P = P' := Option.some.inj (hs'.1.symm.trans c)
    refine ⟨gs, rfl, hs'.2, fun hc => ?_⟩
    obtain ⟨d, d₁, rfl, rfl, d₄⟩ := hgv hl₀ hc
    have e : sideOf r.me d.2.2 = x := by
      unfold sideOf
      rcases x with p | p
      · rw [if_pos (hx.1 rfl)]; exact d₄.symm
      · rw [if_neg fun e => by simpa using hx.2 e]; exact d₄.symm
    exact ⟨d.2.2, replayMono _ _ _ _ hT (h.dealt d d₁), by rw [e]; exact hpl⟩
  | @take z z' st st₂ T T' i r rq sd P b out st' hi hq hs hP hf hdn hF ho ht a₁ a₂ a₃ a₄ a₅ a₆ =>
    have hm := List.mem_of_getElem? hi
    have hnm := named_of_run h.good hm hq hs
    simp only [inp, oth, pick_real, real_view] at ht a₂
    have hk : z.kept ⊆ z'.kept := by
      rw [a₂]; split
      · exact List.subset_append_left _ _
      · exact fun _ x => x
    obtain ⟨f₁, -, -, f₄, -⟩ := ht.facts
    refine ⟨hg, keyed a₅ a₆ a₄ fun k i tr e => ?_, runs (r := r) a₁ hk fun hb => ?_, fun e he hb => ?_, dealt a₃⟩
    · have av := avoids_accepts (ks := (· ≠ (S.seeds Θ rq sd 2 sd).exchangeMac)) (S.own Θ r rq sd) P r.st (not_not.2 rfl) b
      have an (s) := avoids_nextBody (ks := (· ≠ (S.seeds Θ rq sd 2 sd).exchangeMac)) (S.own Θ r rq sd) P s (not_not.2 rfl)
      refine Or.imp_left (fun a : k = _ => a ▸ key hF hnm) ?_
      cases ht with
      | refuse h₁ => exact ends_keep av h₁ e
      | last h₁ => exact ends_keep av h₁ e
      | stuck h₁ _ _ h₂ => exact (ends_keep (an _) h₂ e).elim .inl (ends_keep av h₁)
      | send h₁ _ _ h₂ => exact (ends_keep (an _) h₂ e).elim .inl (ends_keep av h₁)
    · have ok := h.runs r hm hb
      obtain ⟨gs, g₁, -, g₃⟩ := (ok.mono hT hk).part rq sd P hq hs hP
      obtain ⟨r', P', gs', -, b₂, -, -, -, -, -, pr⟩ := pair_of h hm hb hq hs hP (ho hb)
      obtain ⟨gs'', g₁', s₁, -⟩ := ok.part rq sd P hq hs hP
      obtain rfl : gs = gs'' := Option.some.inj (g₁.symm.trans g₁')
      have tc : ∀ x ∈ b.coin, x.1 = shown ((S.seeds Θ rq sd (pieceOf (1 - r.me)) sd).coins r.me)
          ⟨(coinsIn r.st).length % 5, Nat.mod_lt _ (by norm_num)⟩ := fun x hx => by
        rw [pr.trueCoin x hx]; simp only [Run.inputs, b₂]
      refine ⟨fun e => by simp [f₁, hP] at e, fun rq' sd' P' a b' c => ?_, fun e => ?_, (ok.mono hT hk).old⟩
      · obtain rfl : rq = rq' := Option.some.inj (hq.symm.trans a)
        obtain rfl : sd = sd' := Option.some.inj (hs.symm.trans b')
        obtain rfl : P = P' := Option.some.inj (hP.symm.trans (f₁.symm.trans c))
        refine ⟨gs, g₁, ?_, g₃⟩
        cases ht with
        | refuse h₁ => exact (s₁.mono hT).fail
        | last h₁ ha => exact (s₁.mono hT).took (shape_of_accepts h₁ ha) tc
        | stuck h₁ ha => exact ((s₁.mono hT).took (shape_of_accepts h₁ ha) tc).fail
        | send h₁ ha _ h₂ =>
          exact ((s₁.mono hT).took (shape_of_accepts h₁ ha) tc).send (by simpa using pr.lengths.1)
            (replayRecords _ _ _ (noDraw_nextBody ..) _ h₂)
      · exact (of_decide_eq_true e).1.1
    · rw [a₂] at he
      have old (he : e ∈ z.kept) := keptOk_set hi a₁ (fun e => by simp [hdn] at e) (h.kept e he hb)
      split at he
      · rename_i hd
        rcases List.mem_append.1 he with he | he
        · exact old he
        · obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
          refine ⟨{ r with st := st', done := decide (st'.delivered ∧ ¬ st'.failed) },
            a₁ ▸ List.mem_set (List.getElem?_eq_some_iff.1 hi).1 _, by simp [hd.2, (f₄ hd.1).1, hf], hs, fun rq' e => ?_⟩
          obtain rfl : rq = rq' := Option.some.inj (hq.symm.trans e)
          rfl
      · exact old he
omit [EarlyRule] in
theorem held_start : S.Held Θ startEager :=
  ⟨RState.good_init _, ⟨fun _ _ _ h => by simp [startEager] at h, fun _ _ h => by simp [startEager, EagerState.init] at h⟩,
    fun _ h => by simp [startEager, RState.init] at h, fun _ h => by simp [startEager, RState.init] at h,
    fun _ h => by simp [startEager, RState.init] at h⟩
theorem held_fetch (h : S.Held Θ ((z, st), T)) (hn : (rq, sd) ∈ z.names) (hl : (S.readZ Θ rq sd z st).Live) :
    S.Held Θ ((S.readZ Θ rq sd z st, st.fetch S.c Θ rq sd), T) := held_move (move_fetch rq sd fun _ => hn) hl h
end Setup
end Nunatak.Engine.Honest
