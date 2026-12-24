import Gyre.Async.Proof.Fallback.MapInjBase
import Gyre.Async.Proof.Keys.MapTab
import Gyre.Async.Proof.Signing.MapInjBase
import Gyre.Async.Proof.Signing.MapStepFactsKeygen
open Gyre.Async.Base Gyre.Async.Fallback Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Base Gyre.Async.Game Classical
open Gyre.Async.Fallback (pubM dealsM Shown NoHashes had_shown had_proved had_held dealtBy_view)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω₂ : Ω I} {a : Foe L} {n : ℕ}

theorem game_off (p : Game.Setup L) (u H τ υ π π₂) : p.game u H τ υ π =
    { p.game u H (offStreams τ) υ π₂ with strm := (p.game u H τ υ π).strm, pad := (p.game u H τ υ π).pad } := rfl

section View
variable {p : Game.Setup L} {σ : State ℕ (V L)}
def ungive : Fact ℕ (V L) → Fact ℕ (V L) | .given q s _ => .given q s [] | .decoded s _ => .decoded s [] | y => y
omit [Field L] [Algebra Fq L] in
theorem ungive_eq {y z : Fact ℕ (V L)} (h : (∀ q s v, y ≠ .given q s v) ∧ ∀ s v, y ≠ .decoded s v) : ungive z = y ↔ z = y := by
  constructor
  · rintro rfl
    cases z <;> first | rfl | exact absurd rfl (h.1 _ _ _) | exact absurd rfl (h.2 _ _)
  · rintro rfl
    cases z <;> first | rfl | exact absurd rfl (h.1 _ _ _) | exact absurd rfl (h.2 _ _)
theorem mem_hide {x : Proc ℕ (V L)} : x ∈ (p.hide σ).procs ↔ ∃ z ∈ (p.blank₂ σ).procs, { z with mem := z.mem.map ungive } = x :=
  List.mem_map
theorem had_hide {y : Fact ℕ (V L)} (h : (∀ q s v, y ≠ .given q s v) ∧ ∀ s v, y ≠ .decoded s v := by simp) :
    (p.hide σ).Had y ↔ (p.blank₂ σ).Had y := by
  constructor
  · rintro ⟨w, hw, hy⟩
    obtain ⟨x, hx, rfl⟩ := mem_hide.1 hw
    obtain ⟨z, hz, e⟩ := List.mem_map.1 hy
    exact ⟨x, hx, (ungive_eq h).1 e ▸ hz⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨_, mem_hide.2 ⟨x, hx, rfl⟩, List.mem_map.2 ⟨y, hy, (ungive_eq h).2 rfl⟩⟩
theorem dealtBy_hide {s i ks H} : DealtBy (p.hide σ) s i ks H ↔ DealtBy (p.blank₂ σ) s i ks H := by
  constructor
  · rintro ⟨w, hw, ⟨sh, hj⟩, hd⟩
    obtain ⟨x, hx, rfl⟩ := mem_hide.1 hw
    obtain ⟨z, hz, e⟩ := List.mem_map.1 hj
    obtain ⟨z', hz', e'⟩ := List.mem_map.1 hd
    exact ⟨x, hx, ⟨sh, (ungive_eq (by simp)).1 e ▸ hz⟩, (ungive_eq (by simp)).1 e' ▸ hz'⟩
  · rintro ⟨x, hx, ⟨sh, hj⟩, hd⟩
    exact ⟨_, mem_hide.2 ⟨x, hx, rfl⟩, ⟨sh, List.mem_map.2 ⟨_, hj, rfl⟩⟩, List.mem_map.2 ⟨_, hd, rfl⟩⟩
end View
theorem noHashes (hE : E.Fit) {σ} (h : Inside E ω σ) (hn : (E.c ω).NoLuck σ) : NoHashes σ := by
  have hG := (Env.good (ω := ω) hE).1
  have hR := from_of_reach h.reach
  have H := Rows.premises hG hR hn
  rintro s st j pf (hp | ⟨x, hx, k⟩)
  · obtain ⟨x, hx, k, sh, hj, hh⟩ := Opening.proved_position H.inv hp
    obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨-, -, -, ⟨pub', dg, -, -, -, -, -, e⟩, -⟩ :=
      H.inv.facts x hx _ (Checks.proved_got hG σ hR b x hb _ _ _ _ k) rfl hh
    rw [e, Ctx.checkOn, Ctx.mkCheck]
  · have k1 : .proofEchoed s st 1 j pf ∈ x.mem := H.inv.facts x hx _ k
    exact (((Checks.mem_inv (E.c ω) σ hR x hx).ok _ k1).1 rfl).1

structure Alike (E : Env L) (σ σ₂ : State ℕ (V L)) : Prop where
  had : ∀ y, Shown y → σ.Had y = σ₂.Had y
  held : heldOf σ = heldOf σ₂
  dealtBy : DealtBy σ = DealtBy σ₂
  dealt : dealtOf σ = dealtOf σ₂
  pub : pubOf σ = pubOf σ₂
  dig : digOf σ = digOf σ₂
  proof : proofOf σ = proofOf σ₂
  pubM : pubM σ = pubM σ₂
  dealsM : dealsM σ = dealsM σ₂
  proofM : proofM E σ = proofM E σ₂
  coms : comsOf σ = comsOf σ₂
  fix : fixOf σ = fixOf σ₂
  keygen : keygenOf σ = keygenOf σ₂
theorem Alike.symm {σ σ₂ : State ℕ (V L)} (h : Alike E σ σ₂) : Alike E σ₂ σ :=
  ⟨fun y hy => (h.had y hy).symm, h.held.symm, h.dealtBy.symm, h.dealt.symm, h.pub.symm, h.dig.symm, h.proof.symm,
    h.pubM.symm, h.dealsM.symm, h.proofM.symm, h.coms.symm, h.fix.symm, h.keygen.symm⟩
theorem alike_of_hide {σ σ₂ : State ℕ (V L)} (h : E.p.hide σ = E.p.hide σ₂) (h1 : NoHashes σ) (h2 : NoHashes σ₂) :
    Alike E σ σ₂ := by
  have hb y (hy : (∀ q s v, y ≠ .given q s v) ∧ ∀ s v, y ≠ .decoded s v) :
      (E.p.blank₂ σ).Had y = (E.p.blank₂ σ₂).Had y := propext (by rw [← had_hide hy, h, had_hide hy])
  have had y (hy : Shown y) : σ.Had y = σ₂.Had y := propext (by
    rw [← had_shown (p := E.p.toSetup) hy, hb y (by cases y <;> first | exact hy.elim | simp), had_shown hy])
  have hd : DealtBy σ = DealtBy σ₂ := by
    funext s i ks H
    exact propext (by rw [← dealtBy_view (p := E.p.toSetup), ← dealtBy_hide, h, dealtBy_hide, dealtBy_view])
  have e1 e : σ.Had (.held e) = σ₂.Had (.held e) := had _ trivial
  have e2 s st r pub : σ.Had (.used s st r pub) = σ₂.Had (.used s st r pub) := had _ trivial
  have e3 dg : σ.Had (.digestHeld dg) = σ₂.Had (.digestHeld dg) := had _ trivial
  have e4 s st j pf : (σ.Had (.proved s st 1 j pf) ∨ σ.Had (.proofHeld s st 1 j pf)) =
      (σ₂.Had (.proved s st 1 j pf) ∨ σ₂.Had (.proofHeld s st 1 j pf)) :=
    propext (by rw [← h1.view (p := E.p.toSetup), hb _ (by simp), hb (.proofHeld ..) (by simp), h2.view])
  have e5 s st j pf : (∃ pf', (σ.Had (.proved s st 2 j pf') ∨ σ.Had (.proofHeld s st 2 j pf')) ∧ pf = E.p.veil s j pf') =
      ∃ pf', (σ₂.Had (.proved s st 2 j pf') ∨ σ₂.Had (.proofHeld s st 2 j pf')) ∧ pf = E.p.veil s j pf' := by
    simp only [or_and_right, exists_or, ← had_proved, ← had_held]
    rw [hb _ (by simp), hb (.proofHeld ..) (by simp)]
  have e6 : comsOf σ = comsOf σ₂ := by funext s; simp only [comsOf, e2]
  refine ⟨had, ?_, hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, e6, ?_, ?_⟩
  · funext s; simp only [heldOf, e1]
  · funext s b i; simp only [dealtOf, hd]
  · funext s k; simp only [pubOf, e2]
  · funext s k; simp only [digOf, e3]
  · funext s k j; simp only [proofOf, e4]
  · funext s k; simp only [pubM, e2]
  · funext s; simp only [dealsM, e2]
  · funext s k j; simp only [proofM, e5]
  · funext s; simp only [fixOf, e1]
  · funext κ; simp only [keygenOf, e6]

structure Twins (E : Env L) (a : Foe L) (n : ℕ) (ω ω₂ : Ω I) : Prop where
  (fit : E.Fit) (plain : Plain a) (enough : Enough E I a) (fine : Fine E ω a n) (fine₂ : Fine E ω₂ a n)
  (image : Φ E a n ω = Φ E a n ω₂)
  (alike : Alike E (realAt E ω a n).st (realAt E ω₂ a n).st)
  (list : made E ω a n = made E ω₂ a n)
  (share : ∀ s i sh sh₂, (realAt E ω a n).st.Had (.joined s i sh) → (realAt E ω₂ a n).st.Had (.joined s i sh₂) →
    (E.move ω (E.chg a n ω)).share s i sh = (E.move ω₂ (E.chg a n ω₂)).share s i sh₂)
theorem joined_moved {μ : Both.Move₃ Fq (V L) ℕ} {σ : State ℕ (V L)} {s i z} :
    (μ.state σ).Had (.joined s i z) ↔ ∃ sh, σ.Had (.joined s i sh) ∧ μ.share s i sh = z := by
  constructor
  · rintro ⟨w, hw, hy⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    obtain ⟨y, hy', e⟩ := List.mem_map.1 hy
    cases y <;> simp only [Both.Move₃.fact, Both.Move₂.fact, reduceCtorEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := Fact.joined.inj e
    exact ⟨_, ⟨x, hx, hy'⟩, rfl⟩
  · rintro ⟨sh, ⟨x, hx, hy⟩, rfl⟩
    exact ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, List.mem_map.2 ⟨_, hy, rfl⟩⟩
theorem twins_of (hE : E.Fit) (hp : Plain a) (hS : Enough E I a) (h : Fine E ω a n) (h₂ : Fine E ω₂ a n)
    (e : Φ E a n ω = Φ E a n ω₂) (hl : made E ω a n = made E ω₂ a n)
    (hv : E.p.hide (realAt E ω a n).st = E.p.hide (realAt E ω₂ a n).st)
    (hs : (E.move ω (E.chg a n ω)).state (realAt E ω a n).st = (E.move ω₂ (E.chg a n ω₂)).state (realAt E ω₂ a n).st) :
    Twins E a n ω ω₂ := by
  refine ⟨hE, hp, hS, h, h₂, e, alike_of_hide hv (noHashes hE (inside hE n) h.luck) (noHashes hE (inside hE n) h₂.luck),
    hl, fun s i sh sh₂ k ⟨y, hy, k₂⟩ => ?_⟩
  obtain ⟨sh', ⟨x, hx, k'⟩, e'⟩ := joined_moved.1 (hs ▸ joined_moved.2 ⟨sh, k, rfl⟩)
  obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨b', hb'⟩ := List.mem_iff_getElem?.1 hy
  rw [← e', (Top.oneProcess _ (Env.good (ω := ω₂) hE).1 _ (inside hE n).reach b b' x y hb hb' s i sh' i sh₂ k' k₂ (.inl rfl)).2.2]
theorem Twins.symm (h : Twins E a n ω ω₂) : Twins E a n ω₂ ω :=
  ⟨h.fit, h.plain, h.enough, h.fine₂, h.fine, h.image.symm, h.alike.symm, h.list.symm,
    fun s i sh sh₂ k k₂ => (h.share s i sh₂ sh k₂ k).symm⟩
theorem Twins.hash (h : Twins E a n ω ω₂) : ω.H = ω₂.H := by
  rw [← linked_hash (E := E) (a := a) (n := n), h.image, linked_hash]
theorem Twins.calls (h : Twins E a n ω ω₂) : ω.υ = ω₂.υ := by
  rw [← (linked_kept (E := E) (a := a) (n := n)).1, h.image, linked_kept.1]
theorem Twins.off (h : Twins E a n ω ω₂) : offStreams ω.τ = offStreams ω₂.τ := by
  funext x
  have e1 := linked_rest h.fit h.plain h.enough h.fine x
  have e2 := linked_rest h.fit h.plain h.enough h.fine₂ x
  rw [h.image] at e1
  cases x <;> first | rfl | exact (e1 (by simp)).symm.trans (e2 (by simp))
theorem Twins.ctx (h : Twins E a n ω ω₂) : ∃ S Q, E.c ω = { E.c ω₂ with strm := S, pad := Q } := by
  refine ⟨(E.c ω).strm, (E.c ω).pad, ?_⟩
  have e1 := game_off E.p E.u ω.H ω.τ ω.υ ω.π ω₂.π
  have e2 := game_off E.p E.u ω₂.H ω₂.τ ω₂.υ ω₂.π ω₂.π
  rw [h.off, h.hash, h.calls] at e1
  rw [Env.c, Env.c, h.hash, h.calls]
  generalize E.p.game E.u ω₂.H ω.τ ω₂.υ ω.π = c at e1 ⊢
  generalize E.p.game E.u ω₂.H ω₂.τ ω₂.υ ω₂.π = c₂ at e2 ⊢
  generalize E.p.game E.u ω₂.H (offStreams ω₂.τ) ω₂.υ ω₂.π = z at e1 e2
  rw [e2]
  exact e1
theorem Twins.box (h : Twins E a n ω ω₂) : E.box ω = E.box ω₂ := by
  have e τ : boxOf E.p τ ω.υ (E.p.circuit E.u ω.H) = boxOf E.p (offStreams τ) ω.υ (E.p.circuit E.u ω.H) := rfl
  rw [Env.box, Env.box, ← h.hash, ← h.calls, e, h.off, ← e]
theorem Twins.at (h : Twins E a n ω ω₂) {x : Place (V L)} (hx : ∀ s b i l κ u, x ≠ .stream s b i l κ u) : ω.τ x = ω₂.τ x := by
  have := congrFun h.off x
  cases x <;> first | exact this | exact absurd rfl (hx _ _ _ _ _ _)
theorem Twins.keys (h : Twins E a n ω ω₂) : Base.keys ω.τ = Base.keys ω₂.τ := by
  funext s b i
  simp only [Base.keys, h.at (x := .key _ _ _ _) (by simp)]
theorem Twins.hid (h : Twins E a n ω ω₂) : Base.hid ω.τ = Base.hid ω₂.τ := by
  funext s b i l
  simp only [Base.hid, h.keys, h.at (x := .offset _ _ _ _) (by simp)]
theorem Twins.layout (h : Twins E a n ω ω₂) : (E.c ω).layout = (E.c ω₂).layout := by
  obtain ⟨S, Q, e⟩ := h.ctx
  rw [e]
  rfl
theorem Twins.traded (h : Twins E a n ω ω₂) :
    Traded E ω (realAt E ω a n).st = Traded E ω₂ (realAt E ω₂ a n).st := by
  funext s b i l u
  have this H : Usable (E.c ω) s H u = Usable (E.c ω₂) s H u := by
    cases u <;> simp only [Usable, h.layout]
  simp only [Traded, h.alike.dealt, this]
theorem Twins.raw_untraded (h : Twins E a n ω ω₂) {x : Place (V L)}
    (hx : ∀ s b i l u, Traded E ω (realAt E ω a n).st s b i l u → x ≠ .stream s b i l (Base.hid ω.τ s b i l) u) :
    ω.raw x = ω₂.raw x := by
  have e := congrArg (fun w : Ω I => w.raw x) h.image
  have hx₂ : ∀ s b i l u, Traded E ω₂ (realAt E ω₂ a n).st s b i l u → x ≠ .stream s b i l (Base.hid ω₂.τ s b i l) u := by
    rw [← h.traded, ← h.hid]; exact hx
  exact (raw_rest hx).symm.trans (e.trans (raw_rest hx₂))
theorem Twins.untraded (h : Twins E a n ω ω₂) {s b i l κ u}
    (hx : ¬ (Traded E ω (realAt E ω a n).st s b i l u ∧ κ = Base.hid ω.τ s b i l)) :
    ω.τ (.stream s b i l κ u) = ω₂.τ (.stream s b i l κ u) := by
  have e := congrArg (fun w : Ω I => w.τ (.stream s b i l κ u)) h.image
  have hx₂ := hx
  rw [h.traded, h.hid] at hx₂
  have r {w : Ω I} {σ pl T} (hw : ¬ (Traded E w σ s b i l u ∧ κ = Base.hid w.τ s b i l)) :
      Ω.τ (Φtab E w σ pl, T) (.stream s b i l κ u) = w.τ (.stream s b i l κ u) :=
    tab_rest fun s' b' i' l' u' ht e => by
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := Place.stream.inj e
      exact hw ⟨ht, rfl⟩
  exact (r hx).symm.trans (e.trans (r hx₂))
end Gyre.Async.Coupling
