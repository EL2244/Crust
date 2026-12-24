import Gyre.Async.Proof.Model.Top
open Gyre.Async.Opening.Echo

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Gyre.Async
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
def State.Start (σ : State P A) : Prop := σ.procs = [] ∧ σ.net = [] ∧ ∀ y ∈ σ.sigs, ∃ o, y.x = .out o
inductive Ctx.From (c : Ctx K A P) (F : Faults) : State P A → Prop
  | refl {σ} : σ.Start → c.From F σ
  | tail {a b} : c.From F a → (∃ act, c.step F act a = some b) → c.From F b
def Ctx.AlwaysF (c : Ctx K A P) (Q : State P A → Prop) : Prop := c.Good → ∀ σ, c.From Faults.none σ → Q σ
def Ctx.AlwaysNoLuckF (c : Ctx K A P) (Q : State P A → Prop) : Prop := c.Good → ∀ σ, c.From Faults.none σ → c.NoLuck σ → Q σ
end Gyre.Async

section BasicStepPort
namespace Gyre.Async
namespace Basic
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
section reach
variable (c : Ctx K A P) (F : Faults)
theorem reach_stepF {s s' : State P A} {act : Act P A} (hs : c.From F s) (h : c.step F act s = some s') :
    c.From F s' :=
  Ctx.From.tail hs ⟨act, h⟩

theorem reach_inductF {Q : State P A → Prop} (h0 : ∀ σ : State P A, σ.Start → Q σ)
    (hs : ∀ s s' act, c.From F s → Q s → c.step F act s = some s' → Q s') :
    ∀ σ, c.From F σ → Q σ := by
  intro σ hσ
  induction hσ with
  | refl h => exact h0 _ h
  | tail hr hst ih =>
    obtain ⟨act, hact⟩ := hst
    exact hs _ _ act hr ih hact

theorem reach_induct_withF {I Q : State P A → Prop} (hI : ∀ σ, c.From F σ → I σ) (h0 : ∀ σ : State P A, σ.Start → Q σ)
    (hs : ∀ s s' act, c.From F s → I s → I s' → Q s → c.step F act s = some s' → Q s') :
    ∀ σ, c.From F σ → Q σ :=
  reach_inductF c F h0 fun s s' act hr hq hst => hs s s' act hr (hI s hr) (hI s' (reach_stepF c F hr hst)) hq hst

theorem shape_reachF : ∀ σ, c.From F σ → RowsOk c F σ := by
  refine reach_inductF c F (fun _ hs a x h => by simp [hs.1] at h) fun s s' act _ hs h a x' hx' => ?_
  cases hn : s.procs[a]? with
  | none =>
    obtain ⟨_, hc, _, _, _, hl⟩ := step_new h hn hx'
    exact ⟨hc, hl⟩
  | some x =>
    obtain ⟨x1, hx1, hl⟩ := step_later h hn
    rw [hx'] at hx1
    cases hx1
    obtain ⟨h1, h2⟩ := hs a x hn
    exact ⟨by rw [hl.party]; exact h1, fun hf => hl.life.trans (h2 hf)⟩

theorem life_indexF {σ : State P A} (hσ : c.From Faults.none σ) {a : ℕ} {x : Proc P A}
    (hx : σ.procs[a]? = some x) : x.life = a :=
  (shape_reachF c Faults.none σ hσ a x hx).2 rfl

theorem proc_honestF {σ : State P A} (hσ : c.From F σ) {x : Proc P A} (hx : x ∈ σ.procs) :
    c.cor x.party = false := by
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx
  exact (shape_reachF c F σ hσ a x ha).1

end reach
end Basic
end Gyre.Async
end BasicStepPort

section BasicInvPort
namespace Gyre.Async
namespace Basic
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
theorem logsOk_reachF (c : Ctx K A P) : ∀ σ, c.From Faults.none σ → LogsOk σ := by
  refine reach_inductF c Faults.none (fun _ hs x hx => by simp [hs.1] at hx) fun s s' act _ hs h x' hx' w e he => ?_
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx'
  cases hn : s.procs[a]? with
  | none =>
    rw [(step_new h hn ha).2.2.2.2.1 w] at he
    cases he
  | some x =>
    rcases logs_origin h hn ha he with he | ⟨_, _, hv⟩
    · exact hs x (List.mem_of_getElem? hn) w e he
    · simp only [none_apply, Bool.false_or] at hv
      exact valid_ok hv

theorem loc_reachF (c : Ctx K A P) : ∀ σ, c.From Faults.none σ → ∀ x ∈ σ.procs, Loc c x :=
  reach_induct_withF c Faults.none (logsOk_reachF c) (fun _ hs x hx => by simp [hs.1] at hx)
    fun _ _ _ _ hl _ hs h => loc_step h hl hs

theorem net_reachF (c : Ctx K A P) : ∀ σ, c.From Faults.none σ → NetInv σ := by
  refine reach_induct_withF c Faults.none (I := fun σ => ∀ x ∈ σ.procs, Loc c x) (loc_reachF c)
    (fun _ hs y hy => by simp [hs.2.1] at hy) ?_
  intro s s' act _ _ hL' hs h y hy
  obtain ⟨l, hl, hnew⟩ := net_origin h
  rw [hl] at hy
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨x, hx, hp, hok⟩ := hs y hy
    obtain ⟨x', hx', hlat⟩ := step_later h hx
    exact ⟨x', hx', hlat.party.trans hp, netOk_mono hok hlat⟩
  · obtain ⟨b, x, r, rfl, hx, hr, hp, hm⟩ := hnew y hy
    obtain ⟨x0, r0, hx0, hr0, rfl⟩ := step_loc h
    rw [hx] at hx0
    cases hx0
    rw [hr] at hr0
    cases hr0
    have hs' := add_self (s := s) r hx
    exact ⟨_, hs', hp.symm, post_netOk (hL' _ (List.mem_of_getElem? hs')) hr hm⟩

theorem gotFrom_reachF (c : Ctx K A P) : ∀ σ, c.From Faults.none σ → GotFrom c σ := by
  refine reach_induct_withF c Faults.none (I := NetInv) (net_reachF c) (fun _ hs x hx => by simp [hs.1] at hx) ?_
  intro s s' act _ hnet _ hs h x' hx' s0 h0 pay hg
  have later : ∀ {z : Proc P A}, z ∈ s.procs → ∃ z' ∈ s'.procs, Later z z' := by
    intro z hz
    obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 hz
    obtain ⟨z', hz', hl⟩ := step_later h hb
    exact ⟨z', List.mem_of_getElem? hz', hl⟩
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx'
  rcases mem_origin h ha hg with ⟨x, hx, hg⟩ | ⟨x, fs, hx, hA, hg⟩
  · obtain ⟨x1, hx1, hl⟩ := step_later h hx
    rw [ha] at hx1
    cases hx1
    rcases hs x (List.mem_of_getElem? hx) s0 h0 pay hg with ⟨sh, hj⟩ | hc | ⟨z, hz, hp, ⟨sh, hj⟩, hpay⟩
    · exact Or.inl ⟨sh, hl.mem _ hj⟩
    · exact Or.inr (Or.inl hc)
    · obtain ⟨z', hz', hlz⟩ := later hz
      exact Or.inr (Or.inr ⟨z', hz', by rw [hlz.party]; exact hp, ⟨sh, hlz.mem _ hj⟩,
        hpay.imp_right fun ⟨l, sh', hl1, hl2⟩ => ⟨l, sh', hl.mem _ hl1, hlz.mem _ hl2⟩⟩)
  · have hx0 := (running_some.1 hx).1
    obtain ⟨x1, hx1, hl⟩ := step_later h hx0
    rw [ha] at hx1
    cases hx1
    cases act with
    | loc a0 b =>
      obtain ⟨_, r, hr, rfl⟩ := hA
      obtain ⟨y, hy, rfl⟩ := act_got_own hr hg
      exact Or.inl ⟨y.2, hl.mem _ (live_some hy).2⟩
    | arrive a0 idx =>
      obtain ⟨_, m, hm, hmx, rfl⟩ := hA
      obtain ⟨fr, hfr, rfl, rfl, rfl, ⟨y, hy, hyd, _⟩, hq, _⟩ := take_got hg
      simp only [none_apply, Bool.false_or, decide_eq_true_eq] at hq
      obtain ⟨z, hz, hzp, hok⟩ := hnet m (List.mem_of_getElem? hm)
      have hmx2 : m.x = (x.party, .frame fr) := Prod.ext hmx hfr
      rw [hmx2] at hok
      obtain ⟨⟨sh, hj⟩, _, _, hpay⟩ := hok
      obtain ⟨z', hz', hlz⟩ := later (List.mem_of_getElem? hz)
      refine Or.inr (Or.inr ⟨z', hz', by rw [hlz.party, hzp]; exact hq, ⟨sh, hlz.mem _ hj⟩, ?_⟩)
      exact hpay.imp_right fun hs' => ⟨fr.dst, y.2, hyd ▸ hl.mem _ (live_some hy).2, hlz.mem _ hs'⟩
    | inject a0 q m =>
      obtain ⟨_, hq, rfl⟩ := hA
      obtain ⟨fr, rfl, rfl, rfl, rfl, _, hp, _⟩ := take_got hg
      simp only [none_apply, Bool.false_or, decide_eq_true_eq] at hp
      simp only [none_apply, Bool.false_or] at hq
      exact Or.inr (Or.inl ⟨q, hp, hq⟩)
    | approve a0 t =>
      obtain ⟨_, _, rfl⟩ := hA
      simp at hg
    | start => exact hA.elim
    | stop => exact hA.elim
    | read => exact hA.elim

end Basic
end Gyre.Async
end BasicInvPort

section BasicClaimsPort
namespace Gyre.Async
namespace Basic
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
theorem frame_sourceF (c : Ctx K A P) {σ : State P A} (hσ : c.From Faults.none σ) {x : Proc P A}
    (hx : x ∈ σ.procs) {s : Sid P A} {h : ℕ} {pay : Pay P A} (hg : .got s h pay ∈ x.mem) (hp : pay ≠ .hello)
    (hh : c.honest s h = true) : (∃ sh, .joined s h sh ∈ x.mem) ∨
      ∃ w ∈ σ.procs, s.party h = some w.party ∧ (∃ sh, .joined s h sh ∈ w.mem) ∧
        ∃ l sh, .joined s l sh ∈ x.mem ∧ .made s l pay ∈ w.mem := by
  rcases gotFrom_reachF c σ hσ x hx s h _ hg with hj | ⟨q, hq, hc⟩ | ⟨w, hw, hpw, hj, hpay⟩
  · exact .inl hj
  · unfold Ctx.honest at hh
    rw [hq] at hh
    simp [hc] at hh
  · obtain ⟨l, sh, hl, hs⟩ := hpay.resolve_left hp
    exact .inr ⟨w, hw, hpw, hj, l, sh, hl, (loc_reachF c σ hσ w hw).1 _ hs⟩

theorem echo_sourceF (c : Ctx K A P) {σ : State P A} (hσ : c.From Faults.none σ) {x : Proc P A}
    (hx : x ∈ σ.procs) {e : Entry P A} (hex : .echoed e ∈ x.mem) {s : Sid P A} {h : ℕ}
    (hg : .got s h (.echo e) ∈ x.mem) (hh : c.honest s h = true) :
    ∃ w ∈ σ.procs, s.party h = some w.party ∧ .echoed e ∈ w.mem := by
  have hL := loc_reachF c σ hσ
  rcases frame_sourceF c hσ hx hg (by simp) hh with ⟨sh, hj⟩ | ⟨w, hw, hp, -, l, -, -, hm⟩
  · exact ⟨x, hx, party_positionIn ((hL x hx).1 _ hj).1, hex⟩
  · exact ⟨w, hw, hp, ((hL w hw).1 _ hm).2 e rfl⟩

theorem joined_committeeOkF (c : Ctx K A P) {σ : State P A} (hσ : c.From Faults.none σ) {x : Proc P A}
    (hx : x ∈ σ.procs) {s : Sid P A} {j : ℕ} {sh : Share A} (hj : .joined s j sh ∈ x.mem) :
    c.committeeOk s.committee = true ∧ Ctx.openOk Faults.none s = true := by
  have hL := loc_reachF c σ hσ x hx
  obtain ⟨_, _, hok, _, hopen, _⟩ := hL.1 _ hj
  exact ⟨hL.1 _ hok, hopen⟩

theorem held_okF (c : Ctx K A P) {σ : State P A} (hσ : c.From Faults.none σ) {x : Proc P A}
    (hx : x ∈ σ.procs) {e : Entry P A} (hh : .held e ∈ x.mem) :
    EntryOk e ∧ ∃ s k, e.dec = some (s, k) ∧ ∃ j sh, .joined s j sh ∈ x.mem := by
  have hL := loc_reachF c σ hσ x hx
  obtain ⟨s, k, hd, hj, hok, -⟩ := hL.1 _ (hL.1 _ hh).1
  exact ⟨hok, s, k, hd, hj⟩

theorem oneProcess_ofF (c : Ctx K A P) {σ : State P A} (hσ : c.From Faults.none σ) : σ.OneProcess := by
  intro a b x y hx hy s j sh j' sh' h1 h2 hor
  have hLx := loc_reachF c σ hσ x (List.mem_of_getElem? hx)
  have hLy := loc_reachF c σ hσ y (List.mem_of_getElem? hy)
  have hab : a = b := by
    rcases hor with rfl | rfl
    · obtain ⟨_, hl1, _⟩ := hLx.1 _ h1
      obtain ⟨_, hl2, _⟩ := hLy.1 _ h2
      rw [life_indexF c hσ hx] at hl1
      rw [life_indexF c hσ hy] at hl2
      rw [hl1] at hl2
      exact Option.some.inj hl2
    · rfl
  subst hab
  rw [hx] at hy
  cases hy
  exact ⟨rfl, hLx.2.joined s j sh j' sh' h1 h2⟩

theorem same_processF (c : Ctx K A P) {σ : State P A} (hσ : c.From Faults.none σ) {x y : Proc P A}
    (hx : x ∈ σ.procs) (hy : y ∈ σ.procs) (hp : x.party = y.party) {s : Sid P A} {j j' : ℕ} {sh sh' : Share A}
    (hj : .joined s j sh ∈ x.mem) (hj' : .joined s j' sh' ∈ y.mem) : x = y := by
  have hL := loc_reachF c σ hσ
  obtain ⟨hsx, _⟩ := (hL x hx).1 _ hj
  obtain ⟨hsy, _⟩ := (hL y hy).1 _ hj'
  rw [hp, hsy] at hsx
  cases hsx
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 hy
  obtain ⟨rfl, -, -⟩ := oneProcess_ofF c hσ a b x y ha hb s _ sh _ sh' hj hj' (Or.inl rfl)
  rw [ha] at hb
  exact Option.some.inj hb

end Basic
namespace Ctx
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable (c : Ctx K A P)
open Gyre.Async.Basic
theorem always_oneProcessF : c.AlwaysF State.OneProcess := fun _ _ hσ => oneProcess_ofF c hσ

theorem always_oneEchoF : c.AlwaysF State.OneEcho := by
  intro _ σ hσ x hx y hy hp e e' h1 h2 hd
  have hL := loc_reachF c σ hσ
  obtain ⟨s, k, hd1, ⟨j, sh, hj⟩, _⟩ := (hL x hx).1 _ h1
  obtain ⟨s', k', hd2, ⟨j', sh', hj'⟩, _⟩ := (hL y hy).1 _ h2
  have e1 : (s, k) = (s', k') := Option.some.inj (hd1.symm.trans (hd.trans hd2))
  simp only [Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  obtain rfl := same_processF c hσ hx hy hp hj hj'
  exact (hL x hx).2.echoed e e' h1 h2 hd

theorem always_oneDealingF : c.AlwaysF State.OneDealing := by
  intro _ σ hσ x hx y hy hp s keys H keys' H' h1 h2 hb
  have hL := loc_reachF c σ hσ
  obtain ⟨j, sh, hj⟩ := (hL x hx).1 _ h1
  obtain ⟨j', sh', hj'⟩ := (hL y hy).1 _ h2
  obtain rfl := same_processF c hσ hx hy hp hj hj'
  exact (hL x hx).2.dealt s keys H keys' H' h1 h2 hb

theorem always_oneDecisionF : c.AlwaysF State.OneDecision := by
  intro hG σ hσ e e' h1 h2 hd
  obtain ⟨x, hx, h1⟩ := h1
  obtain ⟨x', hx', h2⟩ := h2
  have hL := loc_reachF c σ hσ
  obtain ⟨hex, s, k, hd1, hs, hn, ht, hq⟩ := (hL x hx).1 _ h1
  obtain ⟨hex', s', k', hd2, hs', hn', ht', hq'⟩ := (hL x' hx').1 _ h2
  have e1 : (s, k) = (s', k') := Option.some.inj (hd1.symm.trans (hd.trans hd2))
  simp only [Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  obtain ⟨s0, k0, hd0, ⟨j, sh, hj⟩, _⟩ := (hL x hx).1 _ hex
  have e0 : (s0, k0) = (s, k) := Option.some.inj (hd0.symm.trans hd1)
  simp only [Prod.mk.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  have hro := joined_committeeOkF c hσ hx hj
  obtain ⟨h, ha, hb, hh⟩ := quorum_honest hro.1 hro.2 hn (fun h hh => (hq h hh).1) ht hn' (fun h hh => (hq' h hh).1) ht'
  obtain ⟨w, hw, hpw, hew⟩ := echo_sourceF c hσ hx hex (hq h ha).2 hh
  obtain ⟨w', hw', hpw', hew'⟩ := echo_sourceF c hσ hx' hex' (hq' h hb).2 hh
  rw [hpw] at hpw'
  exact always_oneEchoF c hG σ hσ w hw w' hw' (Option.some.inj hpw') e e' hew hew' hd

theorem always_afterHoldF : c.AlwaysF State.AfterHold := by
  intro _ σ hσ x hx s st run pub hu
  obtain ⟨hj, ⟨h1, h2, h3, h4⟩, -, h5⟩ := (loc_reachF c σ hσ x hx).1 _ hu
  exact ⟨hj, h1, h2, h3, h4, h5⟩

theorem always_heldCountsF : c.AlwaysF (Ctx.HeldCounts Faults.none) := by
  intro _ σ hσ s b D ⟨x, hx, hh⟩
  exact ⟨⟨x, hx, ((loc_reachF c σ hσ x hx).1 _ hh).1⟩, (held_okF c hσ hx hh).1.1⟩

theorem always_joinedOkF : c.AlwaysF c.JoinedOk := by
  intro _ σ hσ s ⟨j, sh, x, hx, hj⟩
  have hL := loc_reachF c σ hσ x hx
  obtain ⟨_, _, hok, hok', hopen, -, hsh⟩ := hL.1 _ hj
  refine ⟨hL.1 _ hok, fun hk => hL.1 _ (hok'.resolve_left hk), hopen, fun o ho => ⟨x, hx, (hsh o ho).1⟩, fun hk => ?_⟩
  have hsrc : s.src ≠ [] := fun e => by simpa [hk] using (openOk_spec hopen).1.1.2 e
  unfold Sid.key
  cases ho : s.out with
  | none =>
    unfold Sid.out at ho
    split at ho
    · contradiction
    · cases ho
  | some o => exact (hsh o ho).2.2.2 hk

end Ctx

end Gyre.Async
end BasicClaimsPort

section DealingRepairPort
namespace Gyre.Async
namespace Dealing
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A} {pid : ℕ} {x : Proc P A} {r : Res P A}
theorem onHeld_of_heldPrevF (hG : c.Good) (hσ : c.From Faults.none σ) (hxm : x ∈ σ.procs) {s : Sid P A}
    {H : Header P A} {z : Proc P A} (hz : z ∈ σ.procs) (hP : HeldPrev c z s H)
    (hp : (c.prevFor Faults.none x s H.b).isSome = true) : c.onHeld Faults.none x s H = true := by
  obtain ⟨prev, hp⟩ := Option.isSome_iff_exists.1 hp
  obtain ⟨hlen, ds', h1', rfl⟩ := prevFor_spec hp
  obtain ⟨ds, h1, h2⟩ := hP
  have hl : ds'.length = ds.length := by
    rw [shapes_length] at hlen
    rw [hlen, Header.b, h2, shapes_length]
    omega
  have e : ds' = ds := List.ext_getElem hl fun k hk' hk => by
    have e := Ctx.always_oneDecisionF c hG σ hσ _ _ ⟨x, hxm, h1' k _ (List.getElem?_eq_getElem hk')⟩ ⟨z, hz, h1 k _ (List.getElem?_eq_getElem hk)⟩ rfl
    exact (Entry.deal.inj e).2.2
  exact decide_eq_true (by rw [hp, e, h2])

theorem fail_corruptF (hG : c.Good) (hσ : c.From Faults.none σ) (h : Inv c σ) (hxm : x ∈ σ.procs) {s : Sid P A}
    {b i l : ℕ} {H : Header P A} {q : P} {lvs : List (Leaf P A)} (hz : Ctx.countedHere Faults.none x s b i = some H)
    (hq : s.party i = some q) (hp : (c.prevFor Faults.none x s b).isSome = true)
    (hok : c.stubsOk Faults.none s i H l lvs = true) (hfail : c.testHere Faults.none x s i H l lvs = false)
    (hO : OneHeld c) : c.cor q = true := by
  by_contra hc
  have hon : c.honest s i = true := by simpa [Ctx.honest, hq] using hc
  obtain ⟨sts, hd, hro, hcz⟩ := countedHere_spec h hxm hz
  obtain ⟨⟨keys, sh, hH⟩, z, hzm, hP⟩ := dealt_honest h (counted_dealt h hd hro (mem_positions.1 (party_position hq)).1 hcz hon)
  rw [← (countedAt_spec hcz).1] at hp
  rw [Ctx.testHere, onHeld_of_heldPrevF hG hσ hxm hzm hP hp, honest_stubs_agree hH hok] at hfail
  cases hfail

theorem actOk_rebuildF (hG : c.Good) (hσ : c.From Faults.none σ) (h : Inv c σ) (hx : σ.running pid = some x)
    {s : Sid P A} {b i : ℕ} {hs : List ℕ} (ha : c.actRebuild Faults.none x s b i hs = some r) : ActOk c σ pid x r := by
  simp only [Ctx.actRebuild, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Faults.none, Bool.false_or,
    Bool.false_eq_true, if_false, List.append_nil, Bool.and_eq_true, Ctx.testHd] at ha
  obtain ⟨y, hy, H, hz, q, hq, ⟨⟨⟨-, hp⟩, hok⟩, -⟩, ha⟩ := ha
  split at ha
  · rename_i ht
    cases ha
    rw [Ctx.testHere, Bool.and_eq_true] at ht
    refine actOk_facts h hx fun w hw => ?_
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ⟨⟨onHeld_spec ht.1, y.1, y.2, live_joined hy, _, hok, ht.2, rfl⟩, fun k => k⟩
    · rw [List.mem_singleton.1 hw]
      exact ⟨⟨onHeld_spec ht.1, y.1, y.2, live_joined hy, Or.inr (Or.inr (Or.inl ⟨_, hok, ht.2, rfl⟩))⟩, fun k => k⟩
  · rename_i ht
    cases ha
    have hcq := fail_corruptF hG hσ h (running_mem hx) hz hq hp (stubsOk_of_leavesOk hok) (Bool.eq_false_iff.2 ht)
    refine actOk_facts h hx fun w hw => ?_
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ⟨⟨hcq, hq⟩, fun k => k⟩
    · obtain ⟨l, _, rfl⟩ := List.mem_map.1 hw
      refine toPosition_ok ⟨fun hO => not_honest hq (hcq hO), fun lf hlf => ?_⟩
      obtain ⟨-, -, -, -, h1, -, h2, -⟩ := leafOk_spec ((leavesOk_spec hok).2.2 lf hlf)
      exact ⟨h1, h2⟩

theorem actOk_confirmF (hG : c.Good) (hσ : c.From Faults.none σ) (h : Inv c σ) (hx : σ.running pid = some x)
    {s : Sid P A} {b i l : ℕ} (ha : c.actConfirm Faults.none x s b i l = some r) : ActOk c σ pid x r := by
  simp only [Ctx.actConfirm, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    Bool.and_eq_true, Faults.none, Bool.false_or, Bool.not_eq_true', Bool.false_eq_true, if_false] at ha
  obtain ⟨y, hy, H, hz, q, hq, lvs, -, ⟨⟨⟨hp, -⟩, hok⟩, hfail⟩, rfl⟩ := ha
  refine actOk_facts h hx fun w hw => ?_
  rw [List.mem_singleton.1 hw]
  exact ⟨⟨fail_corruptF hG hσ h (running_mem hx) hz hq hp hok hfail, hq⟩, fun k => k⟩

theorem actOk_helpedF (hG : c.Good) (hσ : c.From Faults.none σ) (h : Inv c σ) (hx : σ.running pid = some x) {s : Sid P A}
    {b i : ℕ} {hs : List ℕ} (ha : c.actHelped Faults.none x s b i hs = some r) : ActOk c σ pid x r := by
  simp only [Ctx.actHelped, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ha
  obtain ⟨y, hy, H, hz, ⟨⟨⟨⟨⟨-, hP⟩, hset⟩, hlen⟩, hall⟩, hdeg⟩, rfl⟩ := ha
  obtain ⟨sts, hd, hc⟩ := Option.bind_eq_some_iff.1 hz
  refine actOk_facts h hx fun w hw => ?_
  rw [List.mem_singleton.1 hw]
  refine ⟨⟨onHeld_spec hP, y.1, y.2, live_joined hy, Or.inr (Or.inr (Or.inr ⟨hs, _, hset, hlen, hdeg,
    fun hO l hl hon => ?_, rfl⟩))⟩, fun k => k⟩
  obtain ⟨xs, e⟩ := Option.isSome_iff_exists.1 (hall l hl)
  obtain ⟨j, sh, hj, hk⟩ := h.facts x (running_mem hx) _ (relayFrom_mem e)
  obtain ⟨rfl, -⟩ := (h.once x (running_mem hx)).2 _ _ _ _ _ hj (live_joined hy)
  obtain ⟨-, z, hzm, sts', H', h1, h2, h3⟩ := hk hon
  obtain rfl : sts' = sts :=
    (Entry.deal.inj (Ctx.always_oneDecisionF c hG σ hσ _ _ ⟨z, hzm, h1⟩ ⟨x, running_mem hx, gateDeal_mem hd⟩ rfl)).2.2
  obtain rfl : H' = H := Option.some.inj (h2.symm.trans hc)
  rw [e]
  exact h3

end Dealing
end Gyre.Async
end DealingRepairPort

section DealingStepPort
namespace Gyre.Async
namespace Dealing
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A} {pid : ℕ} {x : Proc P A} {r : Res P A}
theorem act_okF (hG : c.Good) (hσ : c.From Faults.none σ) (h : Inv c σ) (hx : σ.running pid = some x)
    {b : Local P A} (ha : c.act Faults.none (c.auth σ) x b = some r) : ActOk c σ pid x r := by
  cases b with
  | deal a =>
    cases a with
    | deal s b keys N => exact actOk_deal h hx ha
    | good s i H => exact actOk_good h hx ha
    | state s b left undone => exact actOk_state h hx ha
    | ask s b i => exact actOk_ask h hx ha
    | answer s b l => exact actOk_answer h hx ha
    | forward s b i l => exact actOk_forward h hx ha
    | rebuild s b i hs => exact actOk_rebuildF hG hσ h hx ha
    | confirm s b i l => exact actOk_confirmF hG hσ h hx ha
    | help s b i => exact actOk_help h hx ha
    | relay s b i l hs => exact actOk_relay h hx ha
    | helped s b i hs => exact actOk_helpedF hG hσ h hx ha
  | arith a =>
    obtain ⟨y, -, hA⟩ := Calc.adds (au := c.auth σ) ha
    exact actOk_plain h hx (fun z hz => plain_of_arith (hA.arith z hz)) (by simp [hA.posts]) (by simp [hA.sigs])
  | attempts a =>
    cases a with
    | result s k =>
      simp only [Ctx.act, Ctx.actAttempt, Ctx.actResult, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
      obtain ⟨_, _, _, _, _, _, rfl⟩ := ha
      exact actOk_plain h hx (by simp [Plain]) (by simp) (by simp)
  | out a =>
    obtain ⟨h1, h2, h3⟩ := Output.actOut_adds ha
    refine actOk_plain h hx (fun z hz => ?_) (fun m hm fr e => absurd e (h2 m hm fr)) h3
    have := h1 z hz
    cases z <;> trivial
  | join s => exact actOk_join h hx ha
  | echo s k => exact actOk_echo h hx ha
  | hold s k => exact actOk_hold h hx ha
  | send s l pay => exact actOk_send h hx ha

theorem inv_stepF (hG : c.Good) (hσ : c.From Faults.none σ) (h : Inv c σ) {a : Act P A} {σ' : State P A}
    (hs : c.step Faults.none a σ = some σ') : Inv c σ' := by
  cases a with
  | start p life =>
    simp only [Ctx.step] at hs
    split at hs
    · cases hs
    · rename_i hp
      cases hs
      have he : ∀ l, Ext σ { σ with procs := σ.procs ++ l } := fun l =>
        ⟨fun z hz => ⟨z, List.mem_append_left _ hz, Grows.refl z⟩, fun _ hy => hy⟩
      refine ⟨fun z hz => ?_, fun z hz y hy => ?_, fun z hz => ?_, fun y hy => netOk_mono (he _) (h.net y hy),
        fun y hy => sigOk_mono (he _) (h.sigs y hy), fun z hz w e hm => ?_⟩
      all_goals rcases List.mem_append.1 hz with hz | hz
      · exact h.honest z hz
      · rw [List.mem_singleton.1 hz]
        simpa using hp
      · exact factOk_mono (he _) (Grows.refl z) (h.facts z hz y hy)
      · rw [List.mem_singleton.1 hz] at hy
        simp at hy
      · exact h.once z hz
      · rw [List.mem_singleton.1 hz]
        exact ⟨fun _ _ _ _ h1 => by simp at h1, fun _ _ _ _ _ h1 => by simp at h1⟩
      · exact logOk_mono (he _) (h.logs z hz w e hm)
      · rw [List.mem_singleton.1 hz] at hm
        simp at hm
  | stop pid =>
    simp only [Ctx.step, Option.map_eq_some_iff] at hs
    obtain ⟨x, hx, rfl⟩ := hs
    exact inv_set (x' := { x with up := false }) (newNet := []) (newSigs := []) h (running_spec hx)
      ⟨rfl, rfl, fun _ h => h, fun _ _ h => h⟩ rfl rfl (List.append_nil _).symm (fun y hy => Or.inl hy)
      (h.once x (running_mem hx)) (by simp) (by simp) (fun w e he => Or.inl he)
  | approve pid y =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at hs
    obtain ⟨x, hx, hy, rfl⟩ := hs
    refine inv_add h hx (actOk_facts h hx fun z hz => ?_)
    rw [List.mem_singleton.1 hz]
    refine ⟨fun rr e => ?_, fun k => k⟩
    subst e
    simpa [Ctx.mayApprove, Faults.none] using hy
  | loc pid b =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
    obtain ⟨x, hx, r, hr, rfl⟩ := hs
    exact inv_add h hx (act_okF hG hσ h hx hr)
  | arrive pid idx =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at hs
    obtain ⟨x, hx, y, hy, -, rfl⟩ := hs
    exact inv_add h hx (take_ok h hx (fun fr H e hH _ => Or.inl (net_dealt h (List.mem_of_getElem? hy) e hH))
      fun fr i b xs e hp _ _ => net_relay h (List.mem_of_getElem? hy) e hp)
  | inject pid q m =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Faults.none,
      Bool.false_or] at hs
    obtain ⟨x, hx, hq, rfl⟩ := hs
    exact inv_add h hx (take_ok h hx (fun fr H _ _ hp => Or.inr (not_honest hp hq))
      fun fr i b xs _ _ hp hon => by rw [not_honest hp hq] at hon; cases hon)
  | read pid w e =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Faults.none,
      Bool.false_or] at hs
    obtain ⟨x, hx, hv, rfl⟩ := hs
    have hlog : ∀ w' e', e' ∈ (if w' = w then x.logs w ++ [e] else x.logs w') ↔ e' ∈ x.logs w' ∨ (w' = w ∧ e' = e) := by
      intro w' e'
      split
      · rename_i hw
        simp [hw]
      · rename_i hw
        simp [hw]
    refine inv_set (x' := { x with logs := fun w' => if w' = w then x.logs w ++ [e] else x.logs w' }) (newNet := [])
      (newSigs := []) h (running_spec hx) ⟨rfl, rfl, fun _ h => h, fun w' e' he' => (hlog w' e').2 (Or.inl he')⟩ rfl rfl
      (List.append_nil _).symm (fun y hy => Or.inl hy) (h.once x (running_mem hx)) (by simp) (by simp)
      fun w' e' he' => ((hlog w' e').1 he').imp_right fun k : w' = w ∧ e' = e => k.2 ▸ valid_logOk hv

theorem inv_reachF (hG : c.Good) {σ : State P A} (hr : c.From Faults.none σ) : Inv c σ := by
  induction hr with
  | refl h =>
    refine ⟨by simp [h.1], by simp [h.1], by simp [h.1], by simp [h.2.1], fun y hy st e => ?_, by simp [h.1]⟩
    obtain ⟨o, ho⟩ := h.2.2 y hy
    simp [ho] at e
  | tail hp hst ih =>
    obtain ⟨a, ha⟩ := hst
    exact inv_stepF hG hp ih ha

end Dealing
end Gyre.Async
end DealingStepPort

section DealingClaimsPort
namespace Gyre.Async
namespace Ctx
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

theorem noLuck_oneFamilyF (c : Ctx K A P) : c.AlwaysNoLuckF (c.OneFamily Faults.none) := by
  intro hG σ hr hnl s b sts he d hd
  have h := Dealing.inv_reachF hG hr
  have hl := hnl.1 s b sts he d hd
  obtain ⟨x, hx, he⟩ := he
  obtain ⟨hdo, hro⟩ := h.facts x hx _ he s b sts rfl
  obtain ⟨hi, hc⟩ := Dealing.counted_mem hd
  have hS := Dealing.counted_sound hG h hdo hro (Dealing.members_bounds hi).1 hc hl
  refine ⟨hS.2, fun y hy j sh xs hj hp => ?_⟩
  obtain ⟨-, j', sh', hj', hfrom⟩ := h.facts y hy _ hp
  obtain ⟨rfl, -⟩ := (h.once y hy).2 _ _ _ _ _ hj hj'
  exact Dealing.ptsFrom_true hG (Top.oneDecision c hG) hro hdo.2.2 hS (Dealing.tight_of_noLuck hl
    (Dealing.counted_passers hG h hdo hro (Dealing.members_bounds hi).1 hc)) hfrom

theorem always_keysBoundF (c : Ctx K A P) : c.AlwaysF c.KeysBound := by
  intro hG σ hr x hx s j sh hj
  have h := Dealing.inv_reachF hG hr
  obtain ⟨-, hro, -, -, hm⟩ := h.facts x hx _ hj
  refine ⟨fun i H key item hg hij => ?_, fun keys H hd l hl hlj => ?_, fun i H k hk => ?_⟩
  · obtain ⟨-, j', sh', hj', hor⟩ := h.facts x hx _ hg
    obtain ⟨rfl, -⟩ := (h.once x hx).2 _ _ _ _ _ hj hj'
    rcases hor with ⟨e, -⟩ | hp
    · exact absurd e.symm hij
    · exact ⟨(Dealing.headLeaves_of_pass hG hro hm hp).1.symm, Dealing.hashedKey_of_pass hp⟩
  · obtain ⟨-, j', sh', hj', hH⟩ := h.facts x hx _ hd
    obtain ⟨rfl, -⟩ := (h.once x hx).2 _ _ _ _ _ hj hj'
    exact ⟨(Dealing.headLeaves_of_pass hG hro hm (Dealing.honest_pass hG hH hl hlj)).1.symm,
      Dealing.hashedKey_of_pass (Dealing.honest_pass hG hH hl hlj)⟩
  · obtain ⟨-, j', sh', hj', lvs, -, ha, rfl⟩ := h.facts x hx _ hk
    obtain ⟨rfl, -⟩ := (h.once x hx).2 _ _ _ _ _ hj hj'
    exact (Dealing.hashedKey_of_agree ha).symm

theorem always_pointsOnHeldF (c : Ctx K A P) : c.AlwaysF (c.PointsOnHeld Faults.none) :=
  fun hG σ hr x hx s i H xs hp => ((Dealing.inv_reachF hG hr).facts x hx _ hp).1

end Ctx
end Gyre.Async
end DealingClaimsPort

section OpeningStepPort
namespace Gyre.Async
namespace Opening
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A}
variable (c) in
structure RowsF : Prop where
  oneProcess : c.AlwaysF State.OneProcess
  oneDecision : c.AlwaysF State.OneDecision
  oneProof : c.AlwaysF State.OneProof
  joinedOk : c.AlwaysF c.JoinedOk
  oneFamily : c.AlwaysNoLuckF (c.OneFamily Faults.none)
  keysBound : c.AlwaysF c.KeysBound
  pointsOnHeld : c.AlwaysF (c.PointsOnHeld Faults.none)

theorem inv_reachF (R : RowsF c) (hG : c.Good) : ∀ σ, c.From Faults.none σ → c.NoLuck σ → Inv c σ := by
  intro σ hR
  induction hR with
  | refl h => exact fun _ => ⟨by simp [h.1, h.2.1], by simp [h.1, h.2.1], by simp [h.1, h.2.1], by simp [h.1, h.2.1]⟩
  | @tail a b hab hstep ih =>
    intro hN
    obtain ⟨act, hact⟩ := hstep
    have hNa := Basic.noLuck_step hact hN
    exact step_ok ⟨hG, ih hNa, R.oneProcess hG a hab, R.oneDecision hG a hab, R.oneProof hG a hab,
      R.joinedOk hG a hab, R.oneFamily hG a hab hNa, R.keysBound hG a hab, R.pointsOnHeld hG a hab⟩ hact hN

end Opening
end Gyre.Async
end OpeningStepPort

section OpeningEchoPort
namespace Gyre.Async
namespace Opening
namespace Echo
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {x x' : Proc P A} {s : Sid P A}
section Reach
variable {c : Ctx K A P} {σ σ' : State P A}
theorem inv_reachF (c : Ctx K A P) : ∀ σ, c.From Faults.none σ → Inv c σ :=
  Basic.reach_inductF c Faults.none (fun _ h => ⟨by simp [h.1, h.2.1], by simp [h.1, h.2.1], by simp [h.1, h.2.1]⟩)
    fun _ _ _ _ I h => inv_step I h

end Reach
section Quorum
theorem held_commonF (c : Ctx K A P) (hP : c.AlwaysF State.OneProcess) (hJ : c.AlwaysF c.JoinedOk) (hG : c.Good)
    {σ : State P A}
    (hσ : c.From Faults.none σ) {x x' : Proc P A} (hx : x ∈ σ.procs) (hx' : x' ∈ σ.procs) {s : Sid P A}
    {p p' : Pay P A} (he : echoPay p = true) (he' : echoPay p' = true) (hh : HoldOk x s p) (hh' : HoldOk x' s p') :
    ∃ y ∈ σ.procs, PayMade y s p ∧ PayMade y s p' := by
  have I := inv_reachF c σ hσ
  obtain ⟨⟨j, sh, hj⟩, hs, k1, k2, k3⟩ := hh
  obtain ⟨-, hs', k1', k2', k3'⟩ := hh'
  obtain ⟨hr, -, ho, -⟩ := hJ hG σ hσ s ⟨j, sh, x, hx, hj⟩
  obtain ⟨h, m1, m2, hon⟩ := honest_common c hr ho k1 (fun h k => (k3 h k).1) k2 k1' (fun h k => (k3' h k).1) k2'
  obtain ⟨y, hy, -, ⟨sy, jy⟩, py⟩ := I.got x hx s h p (k3 h m1).2 he hon
  obtain ⟨y', hy', -, ⟨sy', jy'⟩, py'⟩ := I.got x' hx' s h p' (k3' h m2).2 he' hon
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hy
  obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 hy'
  obtain ⟨rfl, -, -⟩ := hP hG σ hσ a b y y' ha hb s h sy h sy' jy jy' (Or.inl rfl)
  obtain rfl : y = y' := Option.some.inj (ha.symm.trans hb)
  exact ⟨y, hy, py, py'⟩

end Quorum
end Echo
end Opening
namespace Ctx
open Gyre.Async.Opening Gyre.Async.Opening.Echo
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable (c : Ctx K A P)
theorem always_oneDigestF (hP : c.AlwaysF State.OneProcess) (hJ : c.AlwaysF c.JoinedOk) : c.AlwaysF State.OneDigest := by
  intro hG σ hσ
  have I := Async.Opening.Echo.inv_reachF c σ hσ
  refine ⟨fun dg dg' ⟨x, hx, k⟩ ⟨x', hx', k'⟩ es et => ?_, fun x hx s st j pf k => (I.mine x hx).proved s st j pf k⟩
  have hh' := (I.mine x' hx').digestHeld dg' k'
  rw [← es] at hh'
  obtain ⟨y, hy, ⟨p1, -⟩, ⟨p2, -⟩⟩ := held_commonF c hP hJ hG hσ hx hx' rfl rfl ((I.mine x hx).digestHeld dg k) hh'
  exact (I.mine y hy).digestOnce dg dg' p1 p2 es et

theorem always_oneProofF (hP : c.AlwaysF State.OneProcess) (hJ : c.AlwaysF c.JoinedOk) : c.AlwaysF State.OneProof := by
  intro hG σ hσ
  have I := Async.Opening.Echo.inv_reachF c σ hσ
  refine ⟨fun s st run j pf pf' ⟨x, hx, k⟩ ⟨x', hx', k'⟩ => ?_,
    fun x hx s st run j pf k => (I.mine x hx).endsOn s st run j pf k⟩
  obtain ⟨y, hy, p1, p2⟩ := held_commonF c hP hJ hG hσ hx hx' rfl rfl ((I.mine x hx).proofHeld s st run j pf k)
    ((I.mine x' hx').proofHeld s st run j pf' k')
  exact (I.mine y hy).proofOnce s st run j pf pf' p1 p2

end Ctx
end Gyre.Async
end OpeningEchoPort

section OpeningClaimsPort
namespace Gyre.Async
namespace Ctx
open Gyre.Async.Opening
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P}
theorem noLuck_usedPrescribedF (R : RowsF c) : c.AlwaysNoLuckF (c.UsedPrescribed Faults.none) :=
  fun hG σ hR hN _ _ _ _ ⟨x, hx, k⟩ => ((Async.Opening.inv_reachF R hG σ hR hN).facts x hx _ k).1

end Ctx
end Gyre.Async
end OpeningClaimsPort
