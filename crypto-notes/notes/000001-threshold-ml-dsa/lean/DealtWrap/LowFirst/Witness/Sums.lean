import DealtWrap.LowFirst.Witness.Run
import DealtWrap.LowFirst.Proof.Join
import DealtWrap.Protocol.Witness.Twins
import DealtWrap.Main
/-! # What the messages of a run add up to, and the honest run -/
noncomputable section
namespace DealtWrap.LowFirst.Witness
open Common Finset Classical Function DealtWrap.Protocol
open DealtWrap.Protocol.Witness (five members slot honest_eq sum_honest two three lock_any)
open scoped ENNReal
set_option synthInstance.maxSize 4096
attribute [local irreducible] check Test onVec onDig Protocol.star sampleInBall lock response Inside stored

namespace Full
variable (f : Full)
abbrev tv : DealtWrap.View := f.d.view .L f.W.s f.c
theorem tparts : f.sh' 2 + f.sh' 3 + f.mine.1 = (f.tsum.1, f.κ + onVec f.sum.1.1 f.tsum.1.2 + onDig f.sum.1.2.1 f.dg₀) := by
  unfold mine cor
  generalize f.κ + onVec f.sum.1.1 f.tsum.1.2 + onDig f.sum.1.2.1 f.dg₀ = v
  rw [tsum, sum_honest]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel
theorem fits (h : f.Ok) : Fits false f.W.s f.sum.1 (some f.D) := by
  unfold Fits
  rw [if_neg Bool.false_ne_true]
  exact ⟨_, rfl, h, by rw [D_eq]; abel⟩
theorem psi_eq (h : f.Ok) : f.psi = f.tv.2.1 := by
  rw [psi, ← response_add, ← response_add, parts, tparts]
  exact response_true f.W.A f.W.short.1 (f.fits h) f.c _
theorem low_eq : f.low = f.tv.2.2 := by
  have e : f.W.t - f.W.A.app (f.D - 4) = modq f.W.s.2 - f.W.A.app f.sum.1.2.2.1 := by
    rw [D_eq, show modq f.W.s.1 + 4 + f.sum.1.2.2.1 - 4 = modq f.W.s.1 + f.sum.1.2.2.1 by abel, app_add,
      show f.W.t = f.W.A.app (modq f.W.s.1) + modq f.W.s.2 from rfl]; abel
  rw [low, e, lowOut, sum_honest, mine, msum, sum_honest]
  change _ = f.d.x - 16 • scale f.c (modq f.W.s.2)
  simp only [lowShare, Prod.fst_add, sub_eq_add_neg, ← scaleHom_apply f.c, map_add, map_neg, smul_add, smul_neg]
  abel
theorem key_eq (h : f.Ok) (l : f.L) : f.key = f.κ + (onDig f.sum.1.2.1 f.dg₀ - onDig f.sum.1.2.1 f.dg) := by
  rw [key, sent, sent, if_pos l, if_pos l, Option.getD_some, Option.getD_some, ← lock_add, ← lock_add, parts, tparts, total,
    lock_true f.W.A f.W.short.1 (f.fits h), f.psi_eq h, onVec_sub']
  have : f.tv.2.1 = f.tsum.1.2 + fun l => ((scale f.c f.W.s.1 l : ℤ) : ZMod M) := rfl
  rw [this, onVec_add']
  dsimp only
  abel
theorem kappa_eq : f.mine.1.2 + (f.sh' 2).2 + (f.sh' 3).2 - onVec f.sum.1.1 f.tsum.1.2 - onDig f.sum.1.2.1 f.dg₀ = f.κ := by
  have := congrArg Prod.snd f.tparts
  simp only [Prod.snd_add] at this
  rw [show f.mine.1.2 + (f.sh' 2).2 + (f.sh' 3).2 = (f.sh' 2).2 + (f.sh' 3).2 + f.mine.1.2 by abel, this]
  abel
theorem msum_eq : f.mine.2.2 + (f.mores 2).2 + (f.mores 3).2 = f.msum.2 := by
  simp only [mine, msum, sum_honest, Prod.snd_add, add_zero, add_assoc]
theorem free_eq (h : f.F) : f.free = f.msum.2 := by rw [free, gives, gives, if_pos h, if_pos h]; exact f.msum_eq
theorem locked_iff : f.view.locked = true ↔ f.L := by simp only [view, sent, Bool.and_eq_true, Option.isSome_ite, and_self]
theorem freed_iff : f.view.freed = true ↔ f.F := by simp only [view, gives, Bool.and_eq_true, Option.isSome_ite, and_self]
theorem vals_V : f.textV.vals = fun j => (f.d.V j).val / 16 :=
  Text.vals_of fun _ => lt_of_le_of_lt (Nat.div_le_div_right (ZMod.val_lt _).le) (by norm_num [q])
variable {f} (ho : f.p.own = none)
theorem w1_eq (ho : f.p.own = none) : f.w1 = f.d.w1 := funext fun j => by
  rw [w1, wText, ho, Option.elim_none, textW, Text.vals_of fun i => ZMod.val_lt _, ZMod.natCast_zmod_val]
theorem ctV_eq (ho : f.p.own = none) : f.ctV = f.ctV₀ := by rw [ctV, ho]; rfl
theorem dgV_eq (ho : f.p.own = none) : f.dgV = f.dgV₀ := by rw [dgV, ho]; rfl
theorem dg_eq (ho : f.p.own = none) : f.dg = f.dg₀ := by
  rw [dg, dgV_eq ho, ctW, show f.k = f.tsum.1.1 by rw [k, ho]; rfl, show f.wText = f.textW by rw [wText, ho]; rfl]; rfl
theorem key_true (ho : f.p.own = none) (h : f.Ok) (l : f.L) : f.key = f.κ := by rw [f.key_eq h l, dg_eq ho, sub_self, add_zero]
theorem top_true (ho : f.p.own = none) (h : f.Ok) (l : f.L) : f.view.top = f.textV := by
  change f.ctV - f.W.G (.padL slot f.key) = _
  rw [key_true ho h l, ctV_eq ho]; exact add_sub_cancel_right ..
theorem shown_true (hp : f.p = {}) (h : f.Ok) (l : f.L) : f.shown = (f.κ, f.ctV₀) := by
  have ho : f.p.own = none := by rw [hp]
  rw [shown, key_true ho h l, ctV_eq ho, hp]; rfl
theorem passes_iff' (i : Inside f.tv.2.1) : Passes .L f.W.A f.W.t f.c f.tv ↔
    Test f.W.A f.W.t f.c f.d.w1 f.tv.2.1 fun j => (f.d.V j).val / 16 := by
  unfold Inside at i
  rw [Passes, show stored .L f.W.A f.W.t f.c f.tv = f.d.V from Main.sameStored f.W.A f.W.s _ _ _ _ f.W.short.1 i]
  rfl
theorem inside_of {A t c w psi top} (h : Test A t c w psi top) : Inside psi := by unfold Test at h; unfold Inside; exact h.1
/-- In an honest run step 4 is answered on a lock if the test is dropped or the true view passes. -/
theorem F_iff (hp : f.p = {}) (h : f.Ok) (hc : f.ch ≠ .inside) : f.F ↔ f.L ∧ (f.ch = .test ∨ Passes .L f.W.A f.W.t f.c f.tv) := by
  refine and_congr_right fun l => ?_
  rw [shown_true hp h l, dgV_eq (by rw [hp]), w1_eq (by rw [hp]), f.psi_eq h, show f.ctV₀ - f.W.G (.padL slot f.κ) = f.textV from
    add_sub_cancel_right .., vals_V, passes_iff' (f.psi_eq h ▸ l.resolve_left hc)]
  exact and_iff_right (.inr rfl)
theorem all_last (P : Request five → Prop) (h : P ⟨f.o.msg, slot, f.dg⟩) : f.last.All (honest members) slot P := fun i hi => by
  have hi : i = 2 ∨ i = 3 := by simpa [honest_eq] using hi
  unfold last
  split_ifs
  · rcases hi with rfl | rfl
    exacts [⟨_, (put_ne _ _ (by decide) _).trans (put_self ..), h⟩, ⟨_, put_self .., h⟩]
  · exact ⟨_, (f.opened_at hi).1, h⟩
/-- On a pass the mask opens, and the signature is accepted and given. -/
theorem gives_out (f : Full) (hc : f.ch = .none) (hp : f.p = {}) (hr : f.m ∈ (boxInt 5 (-288) 575).support)
    (hm : f.m' ∈ (boxInt 6 (-9) 17).support) (ok : f.Ok) (p : Passes .L f.W.A f.W.t f.c f.tv) : f.mask = f.m ∧
    accepts (LowerBounds.Exact.fixedHash f.W.H) 55 (.of f.W.a₀ f.W.t) f.o.msg f.view.sig = pure True ∧
      (St f.g f.E f.last).Given f.W.H f.W.a₀ f.W.s f.o.msg f.view.sig := by
  have ho : f.p.own = none := by rw [hp]
  have l : f.L := .inr (by rw [f.psi_eq ok]; unfold Passes at p; exact inside_of p)
  have F : f.F := (F_iff hp ok (by rw [hc]; nofun)).2 ⟨l, .inr p⟩
  have c : f.c = cOf f.W.H (muOf f.W.H f.W.a₀ f.W.t f.o.msg) f.d.w1 := by rw [Full.c, w1_eq ho]
  have m : f.mask = f.m := by rw [mask, key_true ho ok l, f.free_eq F]; rfl
  have e : f.view.sig = signature f.W.A f.W.t (ctOf f.W.H (muOf f.W.H f.W.a₀ f.W.t f.o.msg) f.d.w1) f.c f.tv f.m := by
    change signature _ _ _ _ (f.w1, f.psi, 0) f.mask = _
    rw [m, f.psi_eq ok, w1_eq ho, signature, signature]; rfl
  have r : Gyre.Online.InRange (f.m, f.m') := ⟨fun i => by have := boxInt_range hr i; dsimp only; omega,
    fun i => by have := boxInt_range hm i; dsimp only; omega⟩
  refine ⟨m, ?_, slot, f.g, rfl, f.e, f.E_slot, all_last _ (congrArg _ (dg_eq ho)), c ▸ p, c ▸ e⟩
  rewrite [e]
  rw [tv, c] at p ⊢
  exact Gyre.Online.passOut_valid (a := f.W.a₀) f.W.short (forward (k := .L) (xi := f.tsum.1.2) (u := f.u) f.W.short r (if_pos p)).1
end Full

theorem End.fit {f : Full} (x : End f.W f.ch f.o f.p) (g1 : x.g = f.g) : x.Fit ↔ f.Ok := by rw [End.Fit, g1, Full.Ok, f.D_eq]; rfl
/-- An end at which a member has answered comes from draws on which the set can sign. -/
theorem End.live {W ch o p} (x : End W ch o p) (h : x.Fit ∨ x.v.locked ∨ x.v.freed) : ∃ f : Full, f.W = W ∧ f.ch = ch ∧ f.o = o ∧ f.p = p ∧
    f.m' ∈ (boxInt 6 (-9) 17).support ∧ f.Ok ∧ x.v = f.view ∧ x.σ = St f.g f.E f.last ∧ x.g = f.g ∧ x.e = f.e := by
  obtain ⟨f, rfl, rfl, rfl, rfl, hm, e, g1, g2⟩ := x.draws
  rcases e with ⟨r, e⟩ | ⟨r, e, e', -⟩
  · exact ⟨f, rfl, rfl, rfl, rfl, hm, r, (Prod.mk.inj e).1, (Prod.mk.inj e).2, g1, g2⟩
  · rcases h with h | h | h
    exacts [(r ((x.fit g1).1 h)).elim, absurd (e.symm.trans h) nofun, absurd (e'.symm.trans h) nofun]
theorem honestRun : Honest := by
  intro W o x hr t
  refine ⟨fun n i => ?_, fun h => ?_⟩
  · obtain ⟨f, rfl, hc, rfl, hp, -, e, g1, -⟩ := x.draws
    rcases e with ⟨r, -⟩ | ⟨-, -, -, e⟩
    · exact (n (by rw [End.Fit, g1]; exact fun j => f.D_eq ▸ r j)).elim
    · rw [show x.σ = _ from e]; rfl
  obtain ⟨f, rfl, hc, rfl, hp, hm, ok, e1, e2, g1, g2⟩ := x.live (.inl h)
  have ho : f.p.own = none := by rw [hp]
  have L : f.L ↔ Inside f.tv.2.1 := by rw [Full.L, hc, f.psi_eq ok]; exact or_iff_right nofun
  have F : f.F ↔ Passes .L f.W.A f.W.t f.c f.tv := by
    rw [Full.F_iff hp ok (by rw [hc]; nofun), hc, or_iff_right (by nofun), L]
    exact and_iff_right_of_imp fun p => by unfold Passes at p; exact Full.inside_of p
  have c : f.c = cOf f.W.H (muOf f.W.H f.W.a₀ f.W.t f.o.msg) f.d.w1 := by rw [Full.c, Full.w1_eq ho]
  rewrite [End.Passes, End.Opened, End.Accepted, End.κV, End.κ, End.view, e1, e2, g1, g2]
  refine ⟨⟨slot, f.g, rfl, Full.all_last _ rfl⟩, c, Prod.ext (f.psi_eq ok) f.low_eq, f.locked_iff.trans L, fun l => ?_,
    f.freed_iff.trans F, fun p => ?_⟩
  · exact ⟨(Full.key_true ho ok (f.locked_iff.1 l)).trans f.kappa_eq.symm, by rw [Full.top_true ho ok (f.locked_iff.1 l)]; exact f.vals_V⟩
  have out := f.gives_out hc hp (by rw [Full.m, hc]; exact hr (.mask slot f.κ f.msum.2)) hm ok p
  exact ⟨(f.free_eq (F.2 p)).trans f.msum_eq.symm, out.1, out.2⟩

theorem meets : Meets := by
  intro H o i
  constructor <;> refine Prog.Calls.map ?_ <;> repeat first | exact trivial | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩
theorem apart : Apart := by
  intro S H a₀ s points σ G
  refine ⟨fun n members holds known more h => ?_, fun i a g hg => ⟨fun u psi ct y hy => ?_, fun u => ⟨fun psi => ?_, fun κ ct y hy => ?_⟩⟩⟩
  · rw [answer, if_neg fun c => h.elim (fun b => c.2.2.2 ⟨b, rfl⟩) fun b => c.2.2.2 ⟨c.2.2.1.resolve_right b, rfl⟩]
  all_goals
    simp only [answer, show σ.sets a.1 = some g from hg] at *
    rcases he : σ.entries a with _ | e <;> rcases hr : σ.log.records a i with _ | ⟨_, _, _ | _ | _⟩ <;> simp only [he, hr] at * <;>
      first
        | rfl
        | exact congrArg pure (if_neg fun c => u c.1)
        | (cases (PMF.mem_support_pure_iff ..).1 hy; first | rfl | exact congrArg Prod.fst (if_neg fun c => c.2.2 u) | exact if_neg fun c => u c.2.2)
end DealtWrap.LowFirst.Witness
