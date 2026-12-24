import Ml87.Glaze.Moulin.Proof.Engine.RedrawGate
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RedrawGateName
-- A copy of `MoulinUnaided.Proof.Shared.RedrawGate`, cut to what is used here, with no constant changed.
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {i : ℕ} {u u' : Secrets}
  {H : Bytes → Out} {U : Upper F} {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ}
  {takes : Moulin.Engine.Task G → U.σ → Prop}
variable {w : World G} {c : ℕ} {a : Run G}
theorem hid_eq (h : Reach ρ S (mode (F := F) ρ S π i u false) w) (ha : AtGate w i a) : hid ρ (S a.dg.1) i u i a = u := by
  obtain ⟨κ, hk⟩ := Option.isSome_iff_exists.1 ha.2.2.1
  refine Prod.ext (funext fun v => ?_) (if_pos ⟨rfl, ha.2.1⟩)
  have e := values_inl (scene ρ (S a.dg.1) a.dg.1) κ.σ (a.parts ρ (S a.dg.1)) v
  rw [values_eq (i := i) (u := u) (c := i) hk, (ended h ha.1 hk).fresh rfl ha.2.1, sub_add_cancel, exact_inl] at e
  exact e
theorem keeps_self (_hG : G.Ok) (h : Reach ρ S (mode (F := F) ρ S π i u false) w) (ha : AtGate w c a) :
    (past ρ (S a.dg.1) w a).Agrees (hid ρ (S a.dg.1) i u c a) (hid ρ (S a.dg.1) i u c a) := by
  obtain ⟨κ, hk⟩ := Option.isSome_iff_exists.1 ha.2.2.1
  obtain ⟨k, hr, -, h1, h2⟩ := (ended h ha.1 hk).sound ha.2.1
  have e := values_eq (ρ := ρ) (s := S a.dg.1) (i := i) (u := u) (c := c) hk
  rw [Run.parts, Option.mem_def.1 hr, Option.getD_some] at e
  rw [e] at h1 h2
  refine ⟨fun p x hs => ?_, fun y hy => ?_, fun r hr => ⟨?_, fun _ _ => rfl⟩⟩
  · rw [past_cells hk]; exact h1 p x hs
  · rw [past_seen hk] at hy; exact h2 y hy
  · have := says_true h ha hk hr
    rw [← past_last (ρ := ρ) (s := S a.dg.1) (w := w) hk] at this
    exact fun j hj => (congrArg (said _) (congrFun (holds_eq h ha hk hr) (some j))).trans (this j hj)
theorem past_ok (hG : G.Ok) (h : Reach ρ S (mode (F := F) ρ S π i u false) w) (ha : AtGate w c a)
    {κ : Kept G} (hk : a.kept = some κ) {out} (ho : κ.out = some out) : (past ρ (S a.dg.1) w a).Ok out := by
  have ht := (h.sane.seat a (List.mem_of_getElem? ha.1)).1
  have hm := (head_honest ha.2.1).1
  obtain ⟨g, out', ho', hr⟩ := (ended h ha.1 hk).ran (mem_sdiff.1 hm).1
  obtain rfl : g = κ.h.g := (ran_coin ((h.ok _ ht).lists _ _) hr).symm
  obtain rfl : out = out' := Option.some.inj (ho.symm.trans ho')
  refine ⟨hG, ht, h.ok _ ht, hm, fun j hj => ⟨?_, if_neg fun e => hj (mem_sdiff.1 (mem_of_mem_erase e)).1⟩, ?_⟩
  · rw [past_some, heldAt, if_neg fun e : j ∈ a.dg.1.old \ G.C => hj (mem_sdiff.1 e).1, ite_self]
  · rw [past_cells hk, past_seen hk, past_last hk, past_coin hk]; exact hr
theorem own_law (blind : ∀ v w (e e' : Outputs G), e.t = e'.t → e.told = e'.told → (∀ j ∈ e.t.old \ G.C, e.shares j = e'.shares j ∧
      e.wide j = e'.wide j) → (e.t.to.isSome → e.given = e'.given) → U.enter v e w = U.enter v e' w)
    (h : Reach ρ S (mode (F := F) ρ S π i u false) w) (ha : AtGate w c a)
    (v : F.W) (y : U.σ) : lawU H U ((real ρ).pass w c a v) y =
      enters H U v (entry (past ρ (S a.dg.1) w a) (a.kept.bind (·.out)) (hid ρ (S a.dg.1) i u c a)) y := by
  obtain ⟨κ, hk⟩ := Option.isSome_iff_exists.1 ha.2.2.1
  have e : lawU H U ((real ρ).pass w c a v) y = enters H U v (w.entry ρ (S a.dg.1) a) y := by
    change lawU H U ((w.entry ρ (S a.dg.1) a).elim _ _) y = _
    cases w.entry ρ (S a.dg.1) a with
    | none => rfl
    | some e => exact lawU_enter H U v e y
  rw [e, hk, Option.bind_some]
  rcases hout : κ.out with _ | o <;>
    simp only [World.entry, entry, hk, hout, bind, pure, Option.bind_some, Option.bind_none, enters, Option.map_some,
      Option.map_none, Option.elim_some]
  refine congrArg (distM H) (blind v y _ _ rfl rfl (fun j hj => ⟨?_, ?_⟩) fun ht => ?_)
  · exact List.map_congr_left fun f _ => (share_name h ha hk (mem_sdiff.1 hj).2 f).symm
  · change _ = ((past ρ (S a.dg.1) w a).loose (hid ρ (S a.dg.1) i u c a) (some j)).2.2
    rw [loose_name h ha hk hj]
    change ((w.run a.dg j).bind (·.kept)).elim 0 (·.lo.2.2) = _
    cases (w.run a.dg j).bind (·.kept) <;> rfl
  · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 ht
    exact funext fun j => (congrFun (holds_eq h ha hk hr) (some j)).symm
theorem real_law (C : Ctx ρ H U base coins takes) (h : Reach ρ S (mode (F := F) ρ S π i u false) w) (ha : AtGate w c a)
    (v : F.W) (y : U.σ) : lawU H U ((real ρ).pass w c a v) y =
      enters H U v (entry (past ρ (S a.dg.1) w a) (a.kept.bind (·.out)) (hid ρ (S a.dg.1) i u c a)) y :=
  own_law C.law.honest h ha v y
theorem boxed_eq (h : Reach ρ S (mode (F := F) ρ S π i u false) w) (ha : AtGate w c a) {κ : Kept G} (hk : a.kept = some κ) :
    w.past ρ (S a.dg.1) a κ = past ρ (S a.dg.1) w a ∧ a.hid ρ (S a.dg.1) κ = hid ρ (S a.dg.1) i u c a :=
  ⟨by rw [past, hk, Option.getD_some],
    by rw [Run.hid, hid, hk, (ended h ha.1 hk).lo (mem_sdiff.1 (head_honest ha.2.1).1).1]; rfl⟩
theorem boxed_law (C : Ctx ρ H U base coins takes) {y : U.σ} (h : Inv ρ S π i u U base (w, y)) (ha : AtGate w c a)
    (v : F.W) : lawU H U (w.finalCall ρ (S a.dg.1) a v) y = (given prior ((past ρ (S a.dg.1) w a).Agrees (hid ρ (S a.dg.1) i u c a))).bind
      fun z => enters H U v (entry (past ρ (S a.dg.1) w a) (a.kept.bind (·.out)) z) y := by
  obtain ⟨κ, hk⟩ := Option.isSome_iff_exists.1 ha.2.2.1
  have hz := keeps_self C.ok h.1 ha
  have hh : (honest (past ρ (S a.dg.1) w a).t.old).head? = some (past ρ (S a.dg.1) w a).h := ha.2.1
  obtain ⟨e1, e2⟩ := boxed_eq h.1 ha hk
  rw [hk, Option.bind_some]
  rcases hout : κ.out with _ | o <;> simp only [World.finalCall, hk, hout, lawU_inTop]
  · simp only [entry, enters, Option.map_none, Option.elim_none, PMF.bind_const]; rfl
  rw [e1, e2]
  refine (C.law.gate v (past ρ (S a.dg.1) w a) _ o y rfl (past_ok C.ok h.1 ha hk hout) hh rfl hz fun r hr => ?_).trans ?_
  · rw [holds_eq h.1 ha hk hr, past_last hk]
    exact fair h.1 ha hk hr h.2
  · simp only [entry, enters, Option.map_some, Option.elim_some]
end MoulinUnaided.Engine.Shared.Redraw
