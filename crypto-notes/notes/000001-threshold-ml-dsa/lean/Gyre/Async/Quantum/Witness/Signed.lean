import Gyre.Async.Proof.Approval
import Gyre.Async.Quantum.Proof.Hashed.Keyed
import Gyre.Async.Quantum.Witness.Spec
import Gyre.Async.Witness.Strong.Show
/-! # A result is a valid signature, and this fact survives closing the roots and changing the tables -/
open Gyre.Async.Approval Gyre.Async.Circuit Gyre.Async.Game Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Witness
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Basic Gyre.Async.Rename Classical
section
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {c : Ctx K A P}
theorem result_from : ∀ σ, c.Reachable .none σ → ∀ x ∈ σ.procs, ∀ s j z, .result s j z ∈ x.mem → ∃ r pub xs m,
    .used s (.lam r) 1 pub ∈ x.mem ∧ .opened s (.lam r) xs ∈ x.mem ∧ pub.msg = some m ∧ j = pub.msgs.length ∧
      c.attemptResult s (c.shapeOn .none s pub) m (valsAt ((.lam r, xs) :: pub.vals)) r = some z := by
  refine reach_induct c .none nofun fun σ σ' a _ ih h x' hx' s j z hy => ?_
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx'
  have later {x} (hx : σ.procs[n]? = some x) : ∀ y ∈ x.mem, y ∈ x'.mem := by
    obtain ⟨x'', e, l⟩ := step_later h hx
    obtain rfl := Option.some.inj (hn.symm.trans e)
    exact l.mem
  rcases mem_origin h hn hy with ⟨x, hx, k⟩ | ⟨x, fs, hx, hA, k⟩
  · obtain ⟨r, pub, xs, m, h1, h2, h3⟩ := ih x (List.mem_of_getElem? hx) s j z k
    exact ⟨r, pub, xs, m, later hx _ h1, later hx _ h2, h3⟩
  cases a with
  | approve => obtain ⟨-, -, rfl⟩ := hA; simp at k
  | arrive => obtain ⟨-, _, -, -, rfl⟩ := hA; simpa [factKind] using take_kinds _ k
  | inject => obtain ⟨-, -, rfl⟩ := hA; simpa [factKind] using take_kinds _ k
  | loc pid b =>
    obtain ⟨rfl, r, hr, rfl⟩ := hA
    have hk := act_kinds hr _ k
    cases b with
    | attempts b =>
      obtain ⟨s', r⟩ := b
      simp only [Ctx.act, Ctx.actAttempt, Ctx.actResult, Ctx.outcome, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
      obtain ⟨-, -, _, ⟨pub, h1, xs, h2, m, h3, rfl⟩, sg, h4, rfl⟩ := hr
      cases List.mem_singleton.1 k
      exact ⟨r, pub, xs, m, later (running_some.1 hx).1 _ (Opening.startedOn_mem h1),
        later (running_some.1 hx).1 _ (Opening.openedAt_mem h2), h3, rfl, h4⟩
    | deal b => cases b <;> simp [actKinds, dealKinds, factKind] at hk
    | out b => cases b <;> simp [actKinds, outKinds, factKind] at hk
    | _ => simp [actKinds, calcKinds, factKind] at hk
  | _ => exact hA.elim
end
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {u : Public} {H : Bytes → Common.Out}
  {c c' : Ctx Fq (V L) ℕ} {σ : State ℕ (V L)} {κ : Key} {f : Forgery}
theorem held_mem {y x s j m} (hy : y ∈ keysIn p u c σ) (hx : x ∈ σ.procs) (hm : .held (.msg s j m) ∈ x.mem)
    (e : y.1 = p.keyAt u s) : p.enc m ∈ y.2 := by
  obtain ⟨⟨s', st, pub⟩, -, k⟩ := List.mem_filterMap.1 hy
  cases st <;> cases k
  exact List.mem_flatMap.2 ⟨x, hx, List.mem_filterMap.2 ⟨_, hm, if_pos ⟨congrArg Key.rho e.symm, congrArg Key.t e.symm⟩⟩⟩
theorem held_enc {y b} (hy : y ∈ keysIn p u c σ) (hb : b ∈ y.2) : ∃ m, b = p.enc m := by
  obtain ⟨⟨s, st, pub⟩, -, e⟩ := List.mem_filterMap.1 hy
  cases st <;> cases e
  obtain ⟨w, -, hb⟩ := List.mem_flatMap.1 hb
  obtain ⟨fact, -, hb⟩ := List.mem_filterMap.1 hb
  split at hb
  · split at hb
    · exact ⟨_, (Option.some.inj hb).symm⟩
    · cases hb
  · cases hb
attribute [local irreducible] PrH signature Circuit.verify Setup.ready Setup.keyAt in
theorem signed_of (hc : ∀ s, c.circ.result s = (p.base H (p.keyAt u s)).result s) (hG : c.Good) (hr : c.Reachable .none σ)
    {s j z} (hz : σ.Had (.result s j z)) (hl : s.src.length = 3) (hp : s.committee.ps.any p.cor)
    (hk : p.keyAt u s = κ) (hy : ∃ y ∈ keysIn p u c σ, y.1 = κ) : ∃ f, Signed p u H c σ κ f := by
  subst hk
  obtain ⟨⟨x, hx, hz⟩, y, hy, e⟩ := And.intro hz hy
  obtain ⟨r, pub, xs, m, h1, h2, h3, rfl, h4⟩ := result_from σ hr x hx s j z hz
  obtain ⟨hne, hall⟩ := (Top.afterHold c hG σ hr x hx _ _ _ _ h1).2.2.2.1 rfl
  have hm := hall (pub.msgs.length - 1) _ (List.getLast?_eq_getElem?.symm.trans h3)
  rw [Nat.sub_add_cancel (List.length_pos_of_ne_nil hne)] at hm
  rw [Ctx.attemptResult, hc] at h4
  obtain ⟨rd, h5, h4⟩ := Option.bind_eq_some_iff.1 h4
  have h6 := (Option.ite_none_right_eq_some.1 h4).1.2
  rw [show valsAt (valsOn (valsAt ((Step.lam r, xs) :: pub.vals)) (.lam r :: _)) (.lam r) = xs by simp [valsAt, valsOn]] at h6
  refine ⟨_, x, hx, s, m, ⟨r, pub, xs, z, rd, hm, h1, h3, h2, hz, h5,
    (Strong.PrH_map_eq_one (Strong.distH_signature ..) _).2 (decide_eq_true rfl)⟩, hl, hp, rfl,
    ⟨y, hy, e, held_mem hy hx hm e⟩, backed_of_held hr hx hm ⟨rfl, rfl, rfl⟩, Strong.valid_sigH h6⟩
theorem Signed.open {O : Opn ℕ (V L)} (R : O.Rel c c') (h : Signed p u H c σ κ f) : Signed p u H c' (O.state σ) κ f := by
  obtain ⟨x, hx, s, m, ⟨r, pub, xs, z, rd, h1, h2, h3, h4, h5, h6⟩, hl, hp, e, hy, hb, hv⟩ := h
  have := Keep.inj_of R
  have mem {x : Proc ℕ (V L)} {w} (k : w ∈ x.mem) : O.fact x.party w ∈ (O.proc x).mem := List.mem_map_of_mem k
  refine ⟨O.proc x, List.mem_map_of_mem hx, s, m, ⟨r, O.pub pub, xs, z, rd, mem h1, mem h2, h3, mem h4, mem h5, ?_⟩, hl, hp,
    e, by rwa [Keyed.keys_open R], ?_, hv⟩
  · rw [Keep.shapeOn_pub R, Keep.circ_eq R]
    exact h6
  obtain ⟨s, i, m, js, b1, b2, b3, b4, b5, b6⟩ := hb
  have hon : c'.honest = c.honest := by funext s j; rw [Ctx.honest, Keep.cor_eq R]; rfl
  refine ⟨s, i, m, js, b1, b2, b3, b4, hon ▸ b5, fun j hj k => ?_⟩
  obtain ⟨w, hw, k1, k2, key, k3, k4⟩ := b6 j hj (hon ▸ k)
  exact ⟨O.proc w, List.mem_map_of_mem hw, k1, mem k2, key, k3, mem k4⟩
theorem Outputs.close {O : Opn ℕ (V L)} (R : O.Rel c c') {x s m} (h : Outputs p u H c' (O.proc x) s m f) : Outputs p u H c x s m f := by
  obtain ⟨r, pub, xs, z, rd, h1, h2, h3, h4, h5, h6⟩ := h
  have := Keep.inj_of R
  obtain ⟨⟨y1, k1, e1⟩, ⟨y2, k2, e2⟩, ⟨y4, k4, e4⟩, y5, k5, e5⟩ :=
    And.intro (List.mem_map.1 h1) (And.intro (List.mem_map.1 h2) (And.intro (List.mem_map.1 h4) (List.mem_map.1 h5)))
  cases y2 <;> cases e2
  rename_i pub
  cases y4 <;> cases e4
  cases y5 <;> cases e5
  cases y1 <;> try cases e1
  rename_i y
  obtain rfl : y = .msg s pub.msgs.length m := by cases y <;> cases e1 <;> rfl
  rw [Keep.shapeOn_pub R, Keep.circ_eq R] at h6
  exact ⟨r, pub, xs, z, rd, k1, k2, h3, k4, k5, h6⟩
/-- With no luck, the outputs of a state are at most as many as its attempts that reached step 8. -/
theorem outputs_few (hG : c.Good) (hr : c.Reachable .none σ) (hL : c.NoLuck σ) {ns : List (Sd L × Step)}
    (hn : ∀ s r run pub, σ.Had (.used s (.lam r) run pub) → (s, .lam r) ∈ ns) (g : Fin (ns.length + 1) → Forgery)
    (inj : Function.Injective g) : ∃ i, ∀ x ∈ σ.procs, ∀ s m, ¬ Outputs p u H c x s m (g i) := by
  by_contra! all
  choose x hx s m r pub xs z rd h1 h2 h3 h4 h5 h6 h7 using all
  choose pl hp using fun i => List.mem_iff_get.1 (hn _ _ _ _ ⟨_, hx i, h2 i⟩)
  obtain ⟨i, j, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt pl (by simp)
  obtain ⟨e1, e2⟩ := Prod.mk.inj ((hp i).symm.trans (e ▸ hp j))
  have e3 := Step.lam.inj e2
  have e4 : pub i = pub j := (Top.oneChallenge c hG σ hr hL _ (r j) _ _ _ _ _ _ rfl rfl ⟨_, hx i, e1 ▸ e3 ▸ h2 i⟩ ⟨_, hx j, h2 j⟩).2.2.2.2 rfl
  have e5 : xs i = xs j := Top.oneOutcome c hG σ hr hL _ _ _ _ ⟨_, hx i, e1 ▸ e3 ▸ h4 i⟩ ⟨_, hx j, h4 j⟩
  have e6 : m i = m j := Option.some.inj ((h3 i).symm.trans (e4 ▸ h3 j))
  have k6 := h6 i; have k7 := h7 i
  rw [e1, e3, e4, e5] at k6 k7
  rw [e6, Option.some.inj (k6.symm.trans (h6 j))] at k7
  exact ne (inj ((of_decide_eq_true ((Strong.PrH_map_eq_one (Strong.distH_signature ..) _).1 k7)).trans
    (of_decide_eq_true ((Strong.PrH_map_eq_one (Strong.distH_signature ..) _).1 (h7 j))).symm))
theorem Signed.calls (e : c' = withCalls c c') (h : Signed p u H c σ κ f) : Signed p u H c' σ κ f := by
  obtain ⟨x, hx, s, m, ho, hl, hp, hk, hy, k⟩ := h
  refine ⟨x, hx, s, m, ?_, hl, hp, hk, by rwa [Keyed.keys_calls e], ?_⟩ <;> rw [e]
  exacts [ho, k]
theorem Signed.msg (h : Signed p u H c σ κ f) : ∃ m, f.msg = p.enc m :=
  let ⟨_, _, _, _, _, _, _, _, ⟨_, hy, _, hm⟩, _⟩ := h; held_enc hy hm
end Gyre.Async.Hashed.Witness
