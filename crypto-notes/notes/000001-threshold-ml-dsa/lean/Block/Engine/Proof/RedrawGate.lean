import Block.Engine.Proof.RedrawGateName
open Common Moulin.Base
noncomputable section
namespace MoulinBlock.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {π : Trapdoor G} {i : ℕ} {u u' : Secrets}
  {H : Bytes → Out} {U : Upper F} {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ}
  {takes : Task G → U.σ → Prop}
variable {w : World G} {c : ℕ} {a : Run G}
theorem exact_inl (L : Layout G) (z : Spot → Fq) (x : Spot) : L.exact z (.inl x) = z x :=
  Sum.elim_inl z (fun x : Fin 728 × Cell => z ((L.pairs.getD x.1 0).1, x.2) * z ((L.pairs.getD x.1 0).2, x.2)) x
theorem hid_eq (h : Reach ρ s (mode (F := F) ρ s π i u false) w) (ha : AtGate w i a) : hid ρ s i u i a = u := by
  obtain ⟨κ, hk⟩ := Option.isSome_iff_exists.1 ha.2.2.1
  refine Prod.ext (funext fun v => ?_) (if_pos ⟨rfl, ha.2.1⟩)
  have e := values_inl (scene ρ s a.dg.1) κ.σ (a.parts ρ s) v
  rw [values_eq (i := i) (u := u) (c := i) hk, (ended h ha.1 hk).fresh rfl ha.2.1, sub_add_cancel, exact_inl] at e
  exact e
section
variable {κ : Kept G} (hk : a.kept = some κ)
include hk
theorem past_last : (past ρ s w a).last = κ.h := by simp only [past, World.past, hk, Option.getD_some]
theorem past_cells : (past ρ s w a).cells = κ.cells := by simp only [past, World.past, hk, Option.getD_some]
theorem past_seen : (past ρ s w a).seen = κ.seen := by simp only [past, World.past, hk, Option.getD_some]
theorem past_signs : (past ρ s w a).signs = κ.signs := by simp only [past, World.past, hk, Option.getD_some]
theorem past_coin : (past ρ s w a).g₀ = κ.h.g := by
  simp only [past, World.past, hk, Option.getD_some]
end
theorem ran_coin {β : Type} {p : Rounds G (Option β)} : ∀ {say h₀ seen b h}, p.Lists say → p.Ran h₀ seen b h → h.g = h₀.g := by
  induction p with
  | done b => rintro _ _ _ _ _ - ⟨-, -, rfl⟩; rfl
  | step t y v k ih => rintro _ _ _ _ _ ⟨rfl, -, l⟩ ⟨g, y, vals, rest, -, -, r⟩; have := ih _ (l _) r; exact this
theorem keeps_self (_hG : G.Ok) (h : Reach ρ s (mode (F := F) ρ s π i u false) w) (ha : AtGate w c a) :
    (past ρ s w a).Agrees (hid ρ s i u c a) (hid ρ s i u c a) := by
  obtain ⟨κ, hk⟩ := Option.isSome_iff_exists.1 ha.2.2.1
  obtain ⟨k, hr, -, h1, h2⟩ := (ended h ha.1 hk).sound ha.2.1
  have e := values_eq (ρ := ρ) (s := s) (i := i) (u := u) (c := c) hk
  rw [Run.parts, Option.mem_def.1 hr, Option.getD_some] at e
  rw [e] at h1 h2
  refine ⟨fun p x hs => ?_, fun y hy => ?_, fun r hr => ⟨?_, fun _ _ => rfl⟩⟩
  · rw [past_cells hk]; exact h1 p x hs
  · rw [past_seen hk] at hy; exact h2 y hy
  · have := says_true h ha hk hr
    rw [← past_last (ρ := ρ) (s := s) (w := w) hk] at this
    exact fun j hj => (congrArg (said _) (congrFun (holds_eq h ha hk hr) (some j))).trans (this j hj)
theorem past_ok (C : Ctx ρ H U base coins takes) (h : Reach ρ s (mode (F := F) ρ s π i u false) w) (ha : AtGate w c a)
    {κ : Kept G} (hk : a.kept = some κ) {out} (ho : κ.out = some out) : (past ρ s w a).Ok out := by
  have ht := (h.sane.seat a (List.mem_of_getElem? ha.1)).1
  have hm := (head_honest ha.2.1).1
  obtain ⟨g, out', ho', hr⟩ := (ended h ha.1 hk).ran (mem_sdiff.1 hm).1
  obtain rfl : g = κ.h.g := (ran_coin ((C.rules _ ht).lists _ _ _) hr).symm
  obtain rfl : out = out' := Option.some.inj (ho.symm.trans ho')
  refine ⟨C.ok, ht, C.rules _ ht, hm, fun j hj => ⟨?_, if_neg fun e => hj (mem_sdiff.1 (mem_of_mem_erase e)).1⟩, ?_⟩
  · rw [past_some, heldAt, if_neg fun e : j ∈ a.dg.1.old \ G.C => hj (mem_sdiff.1 e).1, ite_self]
  · rw [past_cells hk, past_seen hk, past_last hk, past_coin hk, past_signs hk]; exact hr
theorem real_law (C : Ctx ρ H U base coins takes) (h : Reach ρ s (mode (F := F) ρ s π i u false) w) (ha : AtGate w c a)
    (v : F.W) (y : U.σ) : lawU H U ((real ρ s).pass w c a v) y =
      enters H U v (entry (past ρ s w a) (a.kept.bind (·.out)) (hid ρ s i u c a)) y := by
  obtain ⟨κ, hk⟩ := Option.isSome_iff_exists.1 ha.2.2.1
  have e : lawU H U ((real ρ s).pass w c a v) y = enters H U v (w.entry ρ s a) y := by
    change lawU H U ((w.entry ρ s a).elim _ _) y = _
    cases w.entry ρ s a with
    | none => rfl
    | some e => exact lawU_enter H U v e y
  rw [e, hk, Option.bind_some]
  rcases hout : κ.out with _ | o <;>
    simp only [World.entry, entry, hk, hout, bind, pure, Option.bind_some, Option.bind_none, enters, Option.map_some,
      Option.map_none, Option.elim_some]
  refine congrArg (distM H) (C.law.honest v y _ _ rfl rfl (fun j hj => ⟨?_, ?_⟩) fun ht => ?_)
  · exact List.map_congr_left fun f _ => (share_name h ha hk (mem_sdiff.1 hj).2 f).symm
  · change _ = ((past ρ s w a).loose (hid ρ s i u c a) (some j)).2.2
    rw [loose_name h ha hk hj]
    change ((w.run a.dg j).bind (·.kept)).elim 0 (·.lo.2.2) = _
    cases (w.run a.dg j).bind (·.kept) <;> rfl
  · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 ht
    exact funext fun j => (congrFun (holds_eq h ha hk hr) (some j)).symm
theorem boxed_law (C : Ctx ρ H U base coins takes) {y : U.σ} (h : Inv ρ s π i u U base (w, y)) (ha : AtGate w c a)
    (v : F.W) : lawU H U (w.finalCall ρ s a v) y = (given prior ((past ρ s w a).Agrees (hid ρ s i u c a))).bind
      fun z => enters H U v (entry (past ρ s w a) (a.kept.bind (·.out)) z) y := by
  obtain ⟨κ, hk⟩ := Option.isSome_iff_exists.1 ha.2.2.1
  have hz := keeps_self C.ok h.1 ha
  have hh : (honest (past ρ s w a).t.old).head? = some (past ρ s w a).h := ha.2.1
  have e1 : w.past ρ s a κ = past ρ s w a := by rw [past, hk, Option.getD_some]
  have e2 : a.hid ρ s κ = hid ρ s i u c a := by
    rw [Run.hid, hid, hk, (ended h.1 ha.1 hk).lo (mem_sdiff.1 (head_honest ha.2.1).1).1]; rfl
  rw [hk, Option.bind_some]
  rcases hout : κ.out with _ | o <;> simp only [World.finalCall, hk, hout, lawU_inTop]
  · simp only [entry, enters, Option.map_none, Option.elim_none, PMF.bind_const]; rfl
  rw [e1, e2]
  refine (C.law.gate v (past ρ s w a) _ o y rfl (past_ok C h.1 ha hk hout) hh rfl hz fun r hr => ?_).trans ?_
  · rw [holds_eq h.1 ha hk hr, past_last hk]
    exact fair h.1 ha hk hr h.2
  · simp only [entry, enters, Option.map_some, Option.elim_some]
end MoulinBlock.Engine.Redraw
