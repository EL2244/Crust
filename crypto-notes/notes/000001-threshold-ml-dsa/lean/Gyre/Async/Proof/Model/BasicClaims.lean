import Gyre.Async.Proof.Model.BasicInv
import Gyre.Async.Proof.Model.Iface
import Gyre.Async.Statement.Model.Claims

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Basic

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

theorem frame_source (c : Ctx K A P) {σ : State P A} (hσ : c.Reachable Faults.none σ) {x : Proc P A}
    (hx : x ∈ σ.procs) {s : Sid P A} {h : ℕ} {pay : Pay P A} (hg : .got s h pay ∈ x.mem) (hp : pay ≠ .hello)
    (hh : c.honest s h = true) : (∃ sh, .joined s h sh ∈ x.mem) ∨
      ∃ w ∈ σ.procs, s.party h = some w.party ∧ (∃ sh, .joined s h sh ∈ w.mem) ∧
        ∃ l sh, .joined s l sh ∈ x.mem ∧ .made s l pay ∈ w.mem := by
  rcases gotFrom_reach c σ hσ x hx s h _ hg with hj | ⟨q, hq, hc⟩ | ⟨w, hw, hpw, hj, hpay⟩
  · exact .inl hj
  · unfold Ctx.honest at hh
    rw [hq] at hh
    simp [hc] at hh
  · obtain ⟨l, sh, hl, hs⟩ := hpay.resolve_left hp
    exact .inr ⟨w, hw, hpw, hj, l, sh, hl, (loc_reach c σ hσ w hw).1 _ hs⟩

theorem echo_source (c : Ctx K A P) {σ : State P A} (hσ : c.Reachable Faults.none σ) {x : Proc P A}
    (hx : x ∈ σ.procs) {e : Entry P A} (hex : .echoed e ∈ x.mem) {s : Sid P A} {h : ℕ}
    (hg : .got s h (.echo e) ∈ x.mem) (hh : c.honest s h = true) :
    ∃ w ∈ σ.procs, s.party h = some w.party ∧ .echoed e ∈ w.mem := by
  have hL := loc_reach c σ hσ
  rcases frame_source c hσ hx hg (by simp) hh with ⟨sh, hj⟩ | ⟨w, hw, hp, -, l, -, -, hm⟩
  · exact ⟨x, hx, party_positionIn ((hL x hx).1 _ hj).1, hex⟩
  · exact ⟨w, hw, hp, ((hL w hw).1 _ hm).2 e rfl⟩

theorem joined_committeeOk (c : Ctx K A P) {σ : State P A} (hσ : c.Reachable Faults.none σ) {x : Proc P A}
    (hx : x ∈ σ.procs) {s : Sid P A} {j : ℕ} {sh : Share A} (hj : .joined s j sh ∈ x.mem) :
    c.committeeOk s.committee = true ∧ Ctx.openOk Faults.none s = true := by
  have hL := loc_reach c σ hσ x hx
  obtain ⟨_, _, hok, _, hopen, _⟩ := hL.1 _ hj
  exact ⟨hL.1 _ hok, hopen⟩

theorem held_ok (c : Ctx K A P) {σ : State P A} (hσ : c.Reachable Faults.none σ) {x : Proc P A}
    (hx : x ∈ σ.procs) {e : Entry P A} (hh : .held e ∈ x.mem) :
    EntryOk e ∧ ∃ s k, e.dec = some (s, k) ∧ ∃ j sh, .joined s j sh ∈ x.mem := by
  have hL := loc_reach c σ hσ x hx
  obtain ⟨s, k, hd, hj, hok, -⟩ := hL.1 _ (hL.1 _ hh).1
  exact ⟨hok, s, k, hd, hj⟩

theorem oneProcess_of (c : Ctx K A P) {σ : State P A} (hσ : c.Reachable Faults.none σ) : σ.OneProcess := by
  intro a b x y hx hy s j sh j' sh' h1 h2 hor
  have hLx := loc_reach c σ hσ x (List.mem_of_getElem? hx)
  have hLy := loc_reach c σ hσ y (List.mem_of_getElem? hy)
  have hab : a = b := by
    rcases hor with rfl | rfl
    · obtain ⟨_, hl1, _⟩ := hLx.1 _ h1
      obtain ⟨_, hl2, _⟩ := hLy.1 _ h2
      rw [life_index c hσ hx] at hl1
      rw [life_index c hσ hy] at hl2
      rw [hl1] at hl2
      exact Option.some.inj hl2
    · rfl
  subst hab
  rw [hx] at hy
  cases hy
  exact ⟨rfl, hLx.2.joined s j sh j' sh' h1 h2⟩

theorem same_process (c : Ctx K A P) {σ : State P A} (hσ : c.Reachable Faults.none σ) {x y : Proc P A}
    (hx : x ∈ σ.procs) (hy : y ∈ σ.procs) (hp : x.party = y.party) {s : Sid P A} {j j' : ℕ} {sh sh' : Share A}
    (hj : .joined s j sh ∈ x.mem) (hj' : .joined s j' sh' ∈ y.mem) : x = y := by
  have hL := loc_reach c σ hσ
  obtain ⟨hsx, _⟩ := (hL x hx).1 _ hj
  obtain ⟨hsy, _⟩ := (hL y hy).1 _ hj'
  rw [hp, hsy] at hsx
  cases hsx
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 hy
  obtain ⟨rfl, -, -⟩ := oneProcess_of c hσ a b x y ha hb s _ sh _ sh' hj hj' (Or.inl rfl)
  rw [ha] at hb
  exact Option.some.inj hb

end Basic

namespace Ctx

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable (c : Ctx K A P)

open Gyre.Async.Basic

theorem always_oneProcess : c.Always State.OneProcess := fun _ _ hσ => oneProcess_of c hσ

theorem always_oneEcho : c.Always State.OneEcho := by
  intro _ σ hσ x hx y hy hp e e' h1 h2 hd
  have hL := loc_reach c σ hσ
  obtain ⟨s, k, hd1, ⟨j, sh, hj⟩, _⟩ := (hL x hx).1 _ h1
  obtain ⟨s', k', hd2, ⟨j', sh', hj'⟩, _⟩ := (hL y hy).1 _ h2
  have e1 : (s, k) = (s', k') := Option.some.inj (hd1.symm.trans (hd.trans hd2))
  simp only [Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  obtain rfl := same_process c hσ hx hy hp hj hj'
  exact (hL x hx).2.echoed e e' h1 h2 hd

theorem always_oneDealing : c.Always State.OneDealing := by
  intro _ σ hσ x hx y hy hp s keys H keys' H' h1 h2 hb
  have hL := loc_reach c σ hσ
  obtain ⟨j, sh, hj⟩ := (hL x hx).1 _ h1
  obtain ⟨j', sh', hj'⟩ := (hL y hy).1 _ h2
  obtain rfl := same_process c hσ hx hy hp hj hj'
  exact (hL x hx).2.dealt s keys H keys' H' h1 h2 hb

theorem always_oneDecision : c.Always State.OneDecision := by
  intro hG σ hσ e e' h1 h2 hd
  obtain ⟨x, hx, h1⟩ := h1
  obtain ⟨x', hx', h2⟩ := h2
  have hL := loc_reach c σ hσ
  obtain ⟨hex, s, k, hd1, hs, hn, ht, hq⟩ := (hL x hx).1 _ h1
  obtain ⟨hex', s', k', hd2, hs', hn', ht', hq'⟩ := (hL x' hx').1 _ h2
  have e1 : (s, k) = (s', k') := Option.some.inj (hd1.symm.trans (hd.trans hd2))
  simp only [Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  obtain ⟨s0, k0, hd0, ⟨j, sh, hj⟩, _⟩ := (hL x hx).1 _ hex
  have e0 : (s0, k0) = (s, k) := Option.some.inj (hd0.symm.trans hd1)
  simp only [Prod.mk.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  have hro := joined_committeeOk c hσ hx hj
  obtain ⟨h, ha, hb, hh⟩ := quorum_honest hro.1 hro.2 hn (fun h hh => (hq h hh).1) ht hn' (fun h hh => (hq' h hh).1) ht'
  obtain ⟨w, hw, hpw, hew⟩ := echo_source c hσ hx hex (hq h ha).2 hh
  obtain ⟨w', hw', hpw', hew'⟩ := echo_source c hσ hx' hex' (hq' h hb).2 hh
  rw [hpw] at hpw'
  exact always_oneEcho c hG σ hσ w hw w' hw' (Option.some.inj hpw') e e' hew hew' hd

theorem always_echoedFirst : c.Always c.EchoedFirst := by
  intro _ σ hσ s st run pub ⟨x, hx, hu⟩ hst
  have hL := loc_reach c σ hσ
  obtain ⟨_, ⟨_, _, hmsg, _⟩, _⟩ := (hL x hx).1 _ hu
  obtain ⟨hne, hall⟩ := hmsg hst
  have hlen : 0 < pub.msgs.length := List.length_pos_of_ne_nil hne
  obtain ⟨m, hlast⟩ : ∃ m, pub.msgs[pub.msgs.length - 1]? = some m :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hm : pub.msg = some m := by
    unfold Pub.msg
    rw [List.getLast?_eq_getElem?]
    exact hlast
  have hh := hall _ m hlast
  rw [Nat.sub_add_cancel hlen] at hh
  obtain ⟨hex, s1, k1, hd1, hs, hn, ht, hq⟩ := (hL x hx).1 _ hh
  simp only [Entry.dec, Option.some.injEq, Prod.mk.injEq] at hd1
  obtain ⟨rfl, -⟩ := hd1
  obtain ⟨s0, k0, hd0, ⟨j0, sh0, hj0⟩, hok, _⟩ := (hL x hx).1 _ hex
  simp only [Entry.dec, Option.some.injEq, Prod.mk.injEq] at hd0
  obtain ⟨rfl, -⟩ := hd0
  have hro := joined_committeeOk c hσ hx hj0
  refine ⟨hok, m, hm, hs.filter (c.honest s), ?_, ?_, fun j hj => ?_⟩
  · simp only [memberSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨hn.filter _, fun h hh => (hq h (List.mem_filter.1 hh).1).1⟩
  · exact (Nat.sub_le_sub_right ht _).trans (honest_count hro.1 hn fun h hh => (hq h hh).1)
  obtain ⟨hj1, hj2⟩ := List.mem_filter.1 hj
  obtain ⟨w, hw, hpw, hew⟩ := echo_source c hσ hx hex (hq j hj1).2 hj2
  obtain ⟨s2, k2, hd2, _, _, happ⟩ := (hL w hw).1 _ hew
  simp only [Entry.dec, Option.some.injEq, Prod.mk.injEq] at hd2
  obtain ⟨rfl, -⟩ := hd2
  exact ⟨hj2, w, hw, hpw, hew, happ _ _ m rfl⟩

theorem always_afterHold : c.Always State.AfterHold := by
  intro _ σ hσ x hx s st run pub hu
  obtain ⟨hj, ⟨h1, h2, h3, h4⟩, -, h5⟩ := (loc_reach c σ hσ x hx).1 _ hu
  exact ⟨hj, h1, h2, h3, h4, h5⟩

theorem always_usedCounted : c.Always (c.UsedCounted Faults.none) := by
  intro _ σ hσ s st run pub ⟨x, hx, hu⟩
  obtain ⟨-, ⟨-, h2, -⟩, h3, -⟩ := (loc_reach c σ hσ x hx).1 _ hu
  exact ⟨fun b D hb => (held_ok c hσ hx (h2 b D hb)).1.1, h3⟩

theorem always_heldCounts : c.Always (Ctx.HeldCounts Faults.none) := by
  intro _ σ hσ s b D ⟨x, hx, hh⟩
  exact ⟨⟨x, hx, ((loc_reach c σ hσ x hx).1 _ hh).1⟩, (held_ok c hσ hx hh).1.1⟩

theorem always_fixCounted : c.Always Ctx.FixCounted := by
  intro _ σ hσ s js ⟨x, hx, hh⟩
  exact (held_ok c hσ hx hh).1.2

theorem always_joinedOk : c.Always c.JoinedOk := by
  intro _ σ hσ s ⟨j, sh, x, hx, hj⟩
  have hL := loc_reach c σ hσ x hx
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

section OwnApproval

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

namespace Basic

theorem joined_task (c : Ctx K A P) : ∀ σ, c.Reachable Faults.none σ → ∀ (a : ℕ) x, σ.procs[a]? = some x →
    ∀ s j sh, .joined s j sh ∈ x.mem → .ok (.task s.hd.kind s.hd.tag s.out s.committee s.hd.target) ∈ x.mem := by
  refine reach_induct c Faults.none (fun a x hx => by simp [State.init] at hx) ?_
  intro σ σ' act _ ih h a x' hx' s j sh hj
  have later : ∀ {x : Proc P A}, σ.procs[a]? = some x → ∀ y ∈ x.mem, y ∈ x'.mem := fun hx y hy => by
    obtain ⟨x'', k1, k2⟩ := step_later h hx
    rw [hx'] at k1
    cases k1
    exact k2.mem y hy
  rcases mem_origin h hx' hj with ⟨x, hx, hm⟩ | ⟨x, fs, hx, hA, hm⟩
  · exact later hx _ (ih a x hx s j sh hm)
  · have hx0 := (running_some.1 hx).1
    cases act with
    | approve a0 t =>
      obtain ⟨-, -, rfl⟩ := hA
      simp at hm
    | loc a0 b =>
      obtain ⟨-, r, hr, rfl⟩ := hA
      have hk := act_kinds hr _ hm
      rcases act_cases hr with hG | ⟨s0, rfl, h0⟩ | ⟨s0, k, rfl, -⟩ | ⟨s0, k, rfl, -⟩ | ⟨s0, l, pay, rfl, -⟩
      · rcases b with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | (_ | _ | _ | _ | _) | s0 | _ | _ | _ <;>
          simp [factKind, actKinds, dealKinds, calcKinds, outKinds] at hk
        obtain ⟨j0, sh0, -, -, -, -, happ, -, rfl⟩ := actJoin_some (show c.actJoin Faults.none x s0 = some r from hr)
        obtain ⟨rfl, -, -⟩ : s = s0 ∧ j = j0 ∧ sh = sh0 := by simpa using hm
        simp only [none_apply, Bool.false_or, Bool.false_eq_true, ite_false, Proc.approvesTask, Proc.has,
          Bool.and_eq_true, decide_eq_true_eq] at happ
        exact later hx0 _ happ.2
      · obtain ⟨j0, sh0, -, -, -, -, happ, -, rfl⟩ := actJoin_some h0
        obtain ⟨rfl, -, -⟩ : s = s0 ∧ j = j0 ∧ sh = sh0 := by simpa using hm
        simp only [none_apply, Bool.false_or, Bool.false_eq_true, ite_false, Proc.approvesTask, Proc.has,
          Bool.and_eq_true, decide_eq_true_eq] at happ
        exact later hx0 _ happ.2
      all_goals simp [factKind, actKinds] at hk
    | arrive a0 idx =>
      obtain ⟨-, m, -, -, rfl⟩ := hA
      simpa [factKind] using take_kinds _ hm
    | inject a0 q m =>
      obtain ⟨-, -, rfl⟩ := hA
      simpa [factKind] using take_kinds _ hm
    | start => exact hA.elim
    | stop => exact hA.elim
    | read => exact hA.elim

end Basic

open Gyre.Async.Basic in
theorem Ctx.always_ownApproval (c : Ctx K A P) : c.Always State.OwnApproval := by
  intro _ σ hσ x hx s st run pub hu
  have hL := (loc_reach c σ hσ x hx).1
  obtain ⟨⟨j, sh, hj⟩, ⟨-, -, hm, -⟩, -⟩ := hL _ hu
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx
  refine ⟨joined_task c σ hσ a x ha s j sh hj, fun hn => ⟨(hm hn).1, fun m hmem => ?_⟩⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hmem
  obtain ⟨s', k, hd, -, -, happ⟩ := hL _ (hL _ ((hm hn).2 i m hi)).1
  obtain ⟨rfl, -⟩ : s = s' ∧ Dec.msg (i + 1) = k := by simpa [Entry.dec] using hd
  exact happ _ _ _ rfl

end OwnApproval

end Gyre.Async
