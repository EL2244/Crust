import DealtWrap.Protocol.Witness.Run
import DealtWrap.Witness.Base
/-! # What the messages of a run add up to -/
noncomputable section
namespace DealtWrap.Protocol.Witness
open Common Finset Classical Function
open scoped ENNReal
set_option synthInstance.maxSize 4096
attribute [local irreducible] check Test onVec onDig star Passes sampleInBall

theorem lock_any (holds A s) (f : SetFree) (D rq dg c psi) (x : TryShare) : lock D rq dg c psi (f, setValues holds A s f) x =
    x.2 + onVec f.1 (scale c (keyShare D (f, setValues holds A s f) + D.elim 0 lowered) - psi) - onDig f.2.1 dg := by
  have e : macShare D (f, setValues holds A s f) = star f.1 (keyShare D (f, setValues holds A s f) + D.elim 0 lowered) := by
    cases D with
    | none => rw [macShare_none, Option.elim_none, add_zero]; rfl
    | some D =>
      funext e
      have m : (f, setValues holds A s f).2.2.2.1 = star f.1 (f, setValues holds A s f).2.2.1 := rfl
      have d : (f, setValues holds A s f).1.1 = f.1 := rfl
      rw [macShare_some, Option.elim_some, Pi.sub_apply, m, d]
      unfold star
      rw [← onVec_sub', ← scale_sub]
      exact congrArg (fun z => onVec f.1 (scale _ z)) (neg_add_eq_sub ..).symm
  have o : (f, setValues holds A s f).2.1 = 0 := rfl
  rw [lock, e, star_pair, onVec_sub', o, onDig_zero, add_zero, add_sub_assoc]
theorem lock_diff (D rq rq' dg) (c c' : Fin 256 → ℤ) (psi σ x) : lock D rq' dg c' psi σ x = lock D rq dg c psi σ x +
    (∑ k, (c' k - c k) • macShare D σ k + (onDig σ.2.1 rq' - onDig σ.2.1 rq)) := by
  rw [lock, lock]
  simp only [sub_smul, sum_sub_distrib]
  generalize ∑ k, c' k • macShare D σ k = u; generalize ∑ k, c k • macShare D σ k = v
  abel
attribute [local irreducible] lock response

namespace Base
variable (b : Base)
def total : SetShare := (b.g.keys, setValues b.o.holds b.W.A b.W.s b.g.keys)
theorem parts : b.share 2 + b.share 3 + b.outside = b.total := by
  unfold total outside cor g
  dsimp only
  generalize setValues b.o.holds b.W.A b.W.s b.sum.1 = v
  rw [sum, sum_honest]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel
theorem y_one : b.y.1 = b.outside := by unfold y; split_ifs <;> rfl
theorem y_vector : b.y.2.1 = if b.o.holds then none else some b.D := by unfold y; split_ifs <;> rfl
theorem valid : five.Valid := ⟨by decide +kernel, by decide +kernel, by decide⟩
theorem D_eq : b.D = modq b.W.s.1 + 4 + b.g.keys.2.2.1 + b.p.shift := by
  have j := joins valid b.W.shared members (by decide)
  rw [show members = insert 1 (insert 2 {3}) from rfl, sum_insert (by decide), sum_pair (by decide)] at j
  have r : b.g.keys.2.2.1 = b.o.forSet.1.2.2.1 + ((b.share 2).1.2.2.1 + (b.share 3).1.2.2.1) := by
    change b.sum.1.2.2.1 = _
    rw [sum, sum_honest]; rfl
  rw [r, ← j, D]
  abel
theorem chk_eq (h : b.Ok) : b.chk = check b.W.A b.W.t b.D b.total := by
  rw [chk, if_pos h, ← check_add, ← check_add, parts]
/-- The key to which the shares add up. -/
def key : Vec 5 (ZMod M) := keyShare b.y.2.1 b.total + b.y.2.1.elim 0 lowered
theorem chk_true (h : b.Ok) (z : b.p.shift = 0) : b.chk = b.g.keys.2.2.2.1 := by
  rw [b.chk_eq h, total, check_true, D_eq, z, add_zero, show modq b.W.s.1 + 4 + b.g.keys.2.2.1 - 4 - b.g.keys.2.2.1 = modq b.W.s.1 by abel]
  simp only [checked_key b.W.A b.W.short, zero_smul, sum_const_zero, add_zero]
theorem ready_of (z : b.p.shift = 0) : b.Ready ↔ b.o.holds ∨ b.Ok := by
  refine ⟨Or.imp_right And.left, fun h => (Classical.em b.o.holds).imp_right fun n => ⟨h.resolve_left n, .inr ?_⟩⟩
  rw [b.chk_true (h.resolve_left n) z]
  exact (if_neg n).symm
theorem key_true' (h : b.o.holds ∨ b.Ok) (z : b.p.shift = 0) : b.key = fun i => ((b.W.s.1 i : ℤ) : ZMod M) := by
  refine key_true b.W.A b.W.short.1 ?_
  unfold Fits
  rw [y_vector]
  split_ifs with c
  · rfl
  · exact ⟨_, rfl, h.resolve_left c, by rw [D_eq, z]; abel⟩
end Base

namespace Full
variable (f : Full)
theorem tparts : f.sh' 2 + f.sh' 3 + f.out = (f.tsum.1, f.κ + onVec f.g.keys.1 f.tsum.1.2 + onDig f.g.keys.2.1 f.dg₀) := by
  unfold out cor'
  generalize f.κ + onVec f.g.keys.1 f.tsum.1.2 + onDig f.g.keys.2.1 f.dg₀ = v
  rw [tsum, sum_honest]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel
theorem psi_eq {msg msg'} (h : f.c msg' = f.c msg) : f.psi msg msg' = f.tsum.1.2 + scale (f.c msg) f.toBase.key := by
  rw [psi, h, Base.y_one, ← response_add, ← response_add, Base.parts, tparts, Base.key, scale_add, ← add_assoc]
  unfold response; rfl
theorem kappa_eq : f.out.2 + (f.sh' 2).2 + (f.sh' 3).2 - onVec f.g.keys.1 f.tsum.1.2 - onDig f.g.keys.2.1 f.dg₀ = f.κ := by
  have := congrArg Prod.snd f.tparts
  simp only [Prod.snd_add] at this
  rw [show f.out.2 + (f.sh' 2).2 + (f.sh' 3).2 = (f.sh' 2).2 + (f.sh' 3).2 + f.out.2 by abel, this]
  abel
theorem locked_iff : f.view.locked = true ↔ f.T f.o.msg ∧ f.T f.msg' := by
  simp only [view, sent, Bool.and_eq_true, Option.isSome_ite]
theorem key_eq (h : f.T f.o.msg ∧ f.T f.msg') : f.key = f.κ + onVec f.g.keys.1 (f.tsum.1.2 + scale (f.c f.o.msg) f.toBase.key - f.told) +
    (onDig f.g.keys.2.1 f.dg₀ - onDig f.g.keys.2.1 f.dg) + (∑ k, (f.c f.msg' k - f.c f.o.msg k) • macShare f.y.2.1 (f.share 3) k +
      (onDig (f.share 3).2.1 (f.rq f.msg') - onDig (f.share 3).2.1 (f.rq f.o.msg))) := by
  rw [key, sent, sent, if_pos h.1, if_pos h.2, Option.getD_some, Option.getD_some, sends, sends,
    lock_diff _ (f.rq f.o.msg) (f.rq f.msg') _ (f.c f.o.msg) (f.c f.msg'), Base.y_one, ← add_assoc, add_right_comm, ← lock_add, ← lock_add,
    Base.parts, tparts, Base.total, lock_any, add_sub_assoc f.tsum.1.2, onVec_add']
  change f.κ + _ + _ + onVec f.g.keys.1 (scale _ f.toBase.key - _) - _ + _ = _
  generalize onVec f.g.keys.1 (scale _ f.toBase.key - _) = a
  generalize (∑ k, (f.c f.msg' k - f.c f.o.msg k) • macShare f.y.2.1 (f.share 3) k + _ : K) = b
  abel
/-- With the dealer's own texts the values are the true ones. -/
theorem w1_eq (h : f.p.own = none) : f.w1 = f.d.w1 := funext fun j => by
  rw [w1, wText, h, Option.elim_none, textW, Text.vals_of fun i => ZMod.val_lt _, ZMod.natCast_zmod_val]
theorem vText_eq (h : f.p.own = none) : f.vText.vals = fun j => (f.d.V j).val / 16 := by
  rw [vText, h, Option.elim_none, textV, Text.vals_of fun i => lt_of_le_of_lt (Nat.div_le_div_right (ZMod.val_lt _).le) (by norm_num [q])]
theorem dg_eq (h : f.p.own = none) : f.dg = f.dg₀ := by
  have a : f.k = f.tsum.1.1 := by rw [k, h]; rfl
  have b : f.wText = f.textW := by rw [wText, h]; rfl
  have c : f.vText = f.textV := by rw [vText, h]; rfl
  rw [dg, dgV, ctW, ctV, a, b, c]; rfl
theorem last_two (h : f.T f.o.msg) : f.last.records slot 2 = some (f.rec' f.o.msg (.locked (f.c f.o.msg) f.told)) := by
  unfold last mid
  dsimp only
  rw [if_pos h]
  split_ifs
  exacts [(put_ne (by decide) _).trans (put_self _), put_self _]
theorem last_three (h : f.T f.msg') : f.last.records slot 3 = some (f.rec' f.msg' (.locked (f.c f.msg') f.told)) := by
  rw [last, if_pos h]; exact put_self _
theorem last_req : (∃ st, f.last.records slot 2 = some (f.rec' f.o.msg st)) ∧ (∃ st, f.last.records slot 3 = some (f.rec' f.msg' st)) ∧
    ∀ a, a ≠ slot → ∀ i, f.last.records a i = none := by
  have o (a) (h : a ≠ slot) (i) : (f.opened f.log f.o.msg f.msg').records a i = none := by
    have w (l : Log five) (k) : (wiped f.ch l k).records a = l.records a := by
      unfold wiped; split_ifs
      exacts [update_of_ne h .., rfl]
    simp only [opened, Log.put, update_of_ne h, w, f.log_records]
  have m : (∃ st, f.mid.records slot 2 = some (f.rec' f.o.msg st)) ∧ (∃ st, f.mid.records slot 3 = some (f.rec' f.msg' st)) ∧
      ∀ a, a ≠ slot → ∀ i, f.mid.records a i = none := by
    unfold mid
    dsimp only
    split_ifs
    · exact ⟨⟨_, put_self _⟩, ⟨_, (put_ne (by decide) _).trans (opened_three ..)⟩, fun a h i => (congrFun (update_of_ne h ..) i).trans (o a h i)⟩
    · exact ⟨⟨_, opened_two ..⟩, ⟨_, opened_three ..⟩, o⟩
  unfold last
  split_ifs
  · exact ⟨m.1.imp fun _ h => (put_ne (by decide) _).trans h, ⟨_, put_self _⟩, fun a h i => (congrFun (update_of_ne h ..) i).trans (m.2.2 a h i)⟩
  · exact m
theorem all_last (P : Request five → Prop) : f.last.All (honest members) slot P ↔ P ⟨f.o.msg, slot, f.dg⟩ ∧ P ⟨f.msg', slot, f.dg⟩ := by
  obtain ⟨⟨st, a⟩, ⟨st', b⟩, -⟩ := f.last_req
  simp only [Log.All, honest_eq, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, a, b, Option.mem_def, Option.some.injEq,
    exists_eq_left']
  rfl
end Full

theorem End.draws' {W ch o p} (x : End W ch o p) : ∃ f : Full, f.W = W ∧ f.ch = ch ∧ f.o = o ∧ f.p = p ∧
    f.m' ∈ (boxInt 6 (-9) 17).support ∧ f.Ends (x.v, x.σ) ∧ x.g = f.g ∧ x.e = f.e := by
  obtain ⟨sh, sh', κ, m', hm, u, h⟩ := x.draws
  exact ⟨⟨⟨W, ch, o, p, sh⟩, sh', κ, m', u⟩, rfl, rfl, rfl, rfl, hm, h⟩
theorem End.kappa {f : Full} (x : End f.W f.ch f.o f.p) (e : x.v.outside = f.out) (g1 : x.g = f.g) (g2 : x.e = f.e) : x.κ = f.κ := by
  rewrite [End.κ, e, g1, g2]; exact f.kappa_eq
/-- A locked end comes from draws on which both members can sign and both tests pass. -/
theorem End.locked_draws {W ch o p} (x : End W ch o p) (h : x.v.locked) : ∃ f : Full, f.W = W ∧ f.ch = ch ∧ f.o = o ∧ f.p = p ∧
    f.m' ∈ (boxInt 6 (-9) 17).support ∧ f.Ready ∧ (f.T f.o.msg ∧ f.T f.msg') ∧ x.v = f.view ∧ x.σ = St f.g f.E f.last ∧ x.g = f.g ∧
    x.e = f.e := by
  obtain ⟨f, rfl, rfl, rfl, rfl, hm, e, g1, g2⟩ := x.draws'
  rcases e with ⟨r, e⟩ | ⟨-, -, -, e, -⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact ⟨f, rfl, rfl, rfl, rfl, hm, r, f.locked_iff.1 (e1 ▸ h), e1, e2, g1, g2⟩
  · exact absurd (e.symm.trans h) nofun

theorem sums : Sums := by
  intro W ch o p x h
  obtain ⟨f, rfl, rfl, rfl, rfl, -, -, t, e1, e2, e3, e4⟩ := x.locked_draws h
  have e5 := x.kappa (by rw [e1]; rfl) e3 e4
  refine ⟨by rewrite [e5, e4]; rfl, f.c f.msg', f.rq f.msg', ⟨_, _, by rewrite [e2]; exact f.last_three t.2⟩, ?_⟩
  rewrite [e5, e1, e3, e4]
  exact f.key_eq t
/-- If the four terms vanish, the mask opens. -/
theorem Full.opens (f : Full) (t : f.T f.o.msg ∧ f.T f.msg') (hc : f.c f.msg' = f.c f.o.msg)
    (h1 : f.g.keys.1 = 0 ∨ f.told = f.psi f.o.msg f.msg') (h2 : f.g.keys.2.1 = 0 ∨ f.p.own = none)
    (h3 : (f.share 3).2.1 = 0 ∨ f.msg' = f.o.msg) : f.key = f.κ := by
  have a : onVec f.g.keys.1 (f.tsum.1.2 + scale (f.c f.o.msg) f.toBase.key - f.told) = 0 := by
    rcases h1 with h | h
    · rw [h, onVec_zero]
    · rw [h, f.psi_eq hc, onVec_sub', sub_self]
  have b : onDig f.g.keys.2.1 f.dg₀ - onDig f.g.keys.2.1 f.dg = 0 := by
    rcases h2 with h | h
    · rw [h, onDig_zero, onDig_zero, sub_self]
    · rw [f.dg_eq h, sub_self]
  have c : onDig (f.share 3).2.1 (f.rq f.msg') - onDig (f.share 3).2.1 (f.rq f.o.msg) = 0 := by
    rcases h3 with h | h
    · rw [h, onDig_zero, onDig_zero, sub_self]
    · rw [h, sub_self]
  rw [f.key_eq t, a, b, c, hc]
  simp only [sub_self, zero_smul, sum_const_zero, add_zero]
/-- On the dealer's texts and the true key, the test is the verdict on the true view. -/
theorem Full.true_view (f : Full) (h : f.o.holds ∨ f.Ok) (z : f.p.shift = 0) (hc : f.c f.msg' = f.c f.o.msg) :
    f.psi f.o.msg f.msg' = (f.d.view .V f.W.s (f.c f.o.msg)).2.1 := by
  rw [f.psi_eq hc, f.key_true' h z]
  funext i
  rw [Pi.add_apply, ← cast_scale]; rfl
theorem Full.test_iff (f : Full) (ho : f.p.own = none) (ht : f.told = (f.d.view .V f.W.s (f.c f.o.msg)).2.1) :
    Test f.W.A f.W.t (f.c f.o.msg) f.w1 f.told f.vText.vals ↔ Passes .V f.W.A f.W.t (f.c f.o.msg) (f.d.view .V f.W.s (f.c f.o.msg)) := by
  rw [ht, f.w1_eq ho, f.vText_eq ho]
  unfold Passes; rfl
/-- The assembled signature is then the given one, and it is accepted. -/
theorem Full.signs (f : Full) (hr : f.W.Ranged) (hm : f.m' ∈ (boxInt 6 (-9) 17).support) (ho : f.p.own = none)
    (ht : f.told = (f.d.view .V f.W.s (f.c f.o.msg)).2.1) (hk : f.key = f.κ)
    (ok : Passes .V f.W.A f.W.t (f.c f.o.msg) (f.d.view .V f.W.s (f.c f.o.msg))) :
    f.view.sig = signature f.W.A f.W.t (ctOf f.W.H (muOf f.W.H f.W.a₀ f.W.t f.o.msg) f.d.w1) (f.c f.o.msg)
      (f.d.view .V f.W.s (f.c f.o.msg)) f.m ∧
    accepts (LowerBounds.Exact.fixedHash f.W.H) 55 (.of f.W.a₀ f.W.t) f.o.msg f.view.sig = pure True := by
  have e : f.view.sig = signature f.W.A f.W.t (ctOf f.W.H (muOf f.W.H f.W.a₀ f.W.t f.o.msg) f.d.w1) (f.c f.o.msg)
      (f.d.view .V f.W.s (f.c f.o.msg)) f.m := by
    change signature _ _ _ _ (f.w1, f.told, 0) (f.W.G (.stream slot f.key)) = _
    rw [hk, ht, f.w1_eq ho]; rfl
  refine ⟨e, ?_⟩
  have r : Gyre.Online.InRange (f.m, f.m') := ⟨fun i => by have := boxInt_range (hr (.stream slot f.κ)) i; unfold Full.m; dsimp only; omega,
    fun i => by have := boxInt_range hm i; dsimp only; omega⟩
  rewrite [e]
  rw [Full.c, f.w1_eq ho] at ok ⊢
  exact Gyre.Online.passOut_valid (a := f.W.a₀) f.W.short
    (forward (k := .V) (xi := f.tsum.1.2) (u := f.u) f.W.short r (if_pos ok)).1

theorem honest_at {W ch o p} (x : End W ch o p) (hch : ch = .none ∨ ch = .test) (hp : p = {}) : let t := image W.a₀.2 W.s
    (x.v.vector = if o.holds then none else some x.D) ∧ (¬ x.Fit → x.v.locked = false ∧ ∀ i, x.σ.log.records slot i = none) ∧
    (x.Fit → (¬ o.holds → x.v.check = x.g.keys.2.2.2.1) ∧ x.σ.Signed o.msg ∧ x.v.c = cOf W.H (muOf W.H W.a₀ t o.msg) x.e.d.w1 ∧
      x.v.psi = x.view.2.1 ∧ (x.v.locked ↔ ch = .test ∨ x.Passes) ∧ (x.v.locked → x.v.key = x.κ ∧ x.v.mask = x.e.m) ∧
      (x.Passes → W.Ranged → x.Accepted ∧ x.σ.Given W.H W.a₀ W.s o.msg x.v.sig)) := by
  obtain ⟨f, rfl, rfl, rfl, rfl, hm, e, g1, g2⟩ := x.draws'
  intro t
  have z : f.p.shift = 0 := by rw [hp]
  have ow : f.p.own = none := by rw [hp]
  have ms : f.msg' = f.o.msg := by rw [Full.msg', hp]; rfl
  have tl : f.told = f.psi f.o.msg f.msg' := by rw [Full.told, hp]; rfl
  have hD : x.D = f.D := by rewrite [End.D, g1, f.D_eq, z]; exact (add_zero _).symm
  have fit : x.Fit ↔ f.Ready := by rewrite [End.Fit, hD, f.ready_of z]; rfl
  rcases e with ⟨r, e⟩ | ⟨r, e1, -, e3, e2⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have ok := (f.ready_of z).1 r
    have tv := f.true_view ok z (congrArg _ ms)
    have ti : f.T f.o.msg ↔ f.ch = .test ∨ x.Passes := by
      rewrite [End.Passes, End.view, e1, g2]
      exact or_congr_right (f.test_iff ow (tl.trans tv))
    have lk : x.v.locked ↔ f.T f.o.msg := by rewrite [e1, f.locked_iff, ms]; exact and_self_iff
    have k (h : f.T f.o.msg) := f.opens ⟨h, ms ▸ h⟩ (congrArg _ ms) (.inr tl) (.inr ow) (.inr ms)
    refine ⟨by rewrite [e1, hD]; exact f.y_vector, fun n => (n (fit.2 r)).elim, fun _ => ⟨fun n => ?_, ?_, ?_, ?_, lk.trans ti,
      fun h => ?_, fun p hr => ?_⟩⟩
    · rewrite [e1, g1]
      exact (congrArg (·.2.2) (if_neg n : f.y = _)).trans (f.chk_true (ok.resolve_left n) z)
    · rewrite [e2]; exact ⟨slot, f.g, rfl, (f.all_last _).2 ⟨rfl, ms⟩⟩
    · rewrite [e1, g2]; exact congrArg (cOf f.W.H (muOf f.W.H f.W.a₀ f.W.t f.o.msg)) (f.w1_eq ow)
    · rewrite [End.view, e1, g2]; exact tv
    · rewrite [x.kappa (by rw [e1]; rfl) g1 g2, e1, g2]
      exact ⟨k (lk.1 h), congrArg (fun z => f.W.G (.stream slot z)) (k (lk.1 h))⟩
    · have k := k (ti.2 (.inr p))
      rewrite [End.Passes, End.view, e1, g2] at p
      obtain ⟨s1, s2⟩ := f.signs hr hm ow (tl.trans tv) k p
      refine ⟨by rewrite [End.Accepted, e1]; exact s2, ?_⟩
      rewrite [e1, e2]
      have c : f.c f.o.msg = cOf f.W.H (muOf f.W.H f.W.a₀ f.W.t f.o.msg) f.d.w1 :=
        congrArg (cOf f.W.H (muOf f.W.H f.W.a₀ f.W.t f.o.msg)) (f.w1_eq ow)
      refine ⟨slot, f.g, rfl, f.e, f.E_slot, (f.all_last _).2 ⟨congrArg _ (f.dg_eq ow), by rw [ms, f.dg_eq ow]; rfl⟩, ?_, ?_⟩
      · exact c ▸ p
      · exact c ▸ s1
  · refine ⟨by rewrite [hD]; exact e1.trans f.y_vector, fun _ => ⟨e3, fun i => ?_⟩, fun h => (r (fit.1 h)).elim⟩
    rewrite [show x.σ = _ from e2]; exact f.log_records ..
theorem honestRun : Honest := by
  intro W o x hr t
  obtain ⟨a, b, c⟩ := honest_at x (.inl rfl) rfl
  refine ⟨a, fun n => (b n).2, fun h => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := c h
  have l := c5.trans (or_iff_right nofun)
  exact ⟨c1, c2, c3, c4, l, fun p => ⟨(c6 (l.2 p)).1, (c6 (l.2 p)).2, c7 p hr⟩⟩
end DealtWrap.Protocol.Witness
