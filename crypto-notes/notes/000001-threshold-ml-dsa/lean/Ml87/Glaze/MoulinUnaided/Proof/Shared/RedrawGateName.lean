import Ml87.Glaze.Moulin.Proof.Engine.RedrawGateName
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RedrawGateView
-- A copy of `MoulinUnaided.Proof.Shared.RedrawGateName`, cut to what is used here, with no constant changed.
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {i : ℕ} {u : Secrets}
  {w : World G} {c : ℕ} {a : Run G} {κ : Kept G}
attribute [local irreducible] Form.on
variable (h : Reach ρ S (mode (F := F) ρ S π i u false) w) (ha : AtGate w c a) (hk : a.kept = some κ)
include h ha hk
theorem heldAt_self : heldAt w a a.party = κ.σ := by
  rw [heldAt, if_pos (head_honest ha.2.1).1, run_self h.sane (List.mem_of_getElem? ha.1) (ended h ha.1 hk).ne]
  simp [hk]
theorem name_eq : (past ρ (S a.dg.1) w a).name (hid ρ (S a.dg.1) i u c a) = Redraw.named (hubAt ρ (S a.dg.1) w a κ) (heldAt w a) := by
  suffices key : ∀ o, (if o = some a.party then (ρ.lay a.dg.1).exact (hid ρ (S a.dg.1) i u c a).1 -
      ∑ o' with o' ≠ some a.party, (past ρ (S a.dg.1) w a).σ o' else (past ρ (S a.dg.1) w a).σ o) =
      o.elim (hubAt ρ (S a.dg.1) w a κ) (heldAt w a) from
    funext fun f => congrArg (fun g : Option (Party G) → Var → Moulin.Engine.Fq => ((fun o => f.on (g o), f.2) : Sh G)) (funext key)
  intro o
  split_ifs with ho
  · subst ho
    have e : ∑ o' with o' ≠ some a.party, (past ρ (S a.dg.1) w a).σ o' = hubAt ρ (S a.dg.1) w a κ + (∑ j, heldAt w a j - κ.σ) := by
      rw [filter_ne', sum_erase _ (by rw [past_some, if_pos rfl]), Fintype.sum_option, past_none hk,
        ← add_sum_erase _ _ (mem_univ a.party), ← add_sum_erase _ (heldAt w a) (mem_univ a.party), heldAt_self h ha hk,
        past_some, if_pos rfl, zero_add, add_sub_cancel_left]
      exact congrArg _ (sum_congr rfl fun j hj => by rw [past_some, if_neg (ne_of_mem_erase hj)])
    rw [e, ← values_eq hk, Option.elim_some, heldAt_self h ha hk, hubAt]; abel
  · rcases o with _ | j
    · exact past_none hk
    · exact (past_some j).trans (if_neg fun e => ho (congrArg some e))
theorem share_name {j : Party G} (hj : j ∉ G.C) (f : Form) :
    share a.dg.1.old j ((past ρ (S a.dg.1) w a).name (hid ρ (S a.dg.1) i u c a) f) =
      (scene ρ (S a.dg.1) a.dg.1).share j (((w.run a.dg j).bind (·.kept)).elim 0 (·.σ)) f := by
  suffices e : heldAt w a j = ((w.run a.dg j).bind (·.kept)).elim 0 (·.σ) by
    rw [name_eq h ha hk, share_apply, Scene.share, named_fst, named_snd, Option.elim_some, e]; congr
  by_cases ho : j ∈ a.dg.1.old
  · exact if_pos (mem_sdiff.2 ⟨ho, hj⟩)
  · rw [outside_zero h ho]; exact if_neg fun e => ho (mem_sdiff.1 e).1

theorem loose_name {j : Party G} (hj : j ∈ a.dg.1.old \ G.C) :
    (past ρ (S a.dg.1) w a).loose (hid ρ (S a.dg.1) i u c a) (some j) = ((w.run a.dg j).bind (·.kept)).elim 0 (·.lo) := by
  unfold Account.loose
  split_ifs with hs
  · obtain rfl : j = a.party := Option.some.inj hs
    rw [run_self h.sane (List.mem_of_getElem? ha.1) (ended h ha.1 hk).ne, Option.bind_some, hk, Option.elim_some,
      (ended h ha.1 hk).lo (mem_sdiff.1 hj).1]; rfl
  · exact (past_lo_some j).trans (if_pos (mem_erase.2 ⟨fun e => hs (congrArg some e), hj⟩))

theorem seals_eq {r : ℕ} (hr : a.dg.1.to = some r) (j : Party G) (o : Option (Party G)) : sealsAt w a.dg j o =
    sealOf (ρ.lay a.dg.1) (G.t r - 1) (heldAt w a j) ((past ρ (S a.dg.1) w a).loose (hid ρ (S a.dg.1) i u c a) (some j)) o := by
  by_cases hj : j ∈ a.dg.1.old \ G.C
  · obtain ⟨c', b, κ', hc, hb, rfl, hd, hk', he⟩ := member_ended h ha (j := j)
      (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩) (mem_sdiff.1 hj).1
    obtain ⟨τ, hτ, e⟩ := he.seals (hd ▸ (mem_sdiff.1 hj).1)
    rw [← he.lo (hd ▸ (mem_sdiff.1 hj).1), hd] at e
    rw [hd] at hτ
    rw [sealsAt, if_pos hj, h.sane.nearTag_eq (Option.isSome_iff_exists.2 ⟨τ, hτ⟩), hτ, loose_name h ha hk hj, heldAt,
      if_pos hj, hb]
    simp only [Option.elim_some, e, Scene.dealing, scene, hr, Scene.share, Option.bind_some, hk', base, on_one, sealOf]
    refine congrArg (·, _) (funext fun p => ?_)
    refine congrArg (· + _) (add_eq_left.2 ?_)
    exact (ite_congr rfl (fun _ => rfl) fun _ => rfl).trans (ite_self 0)
  · have hs : j ≠ a.party := fun e => hj (e ▸ (head_honest ha.2.1).1)
    have hl : (past ρ (S a.dg.1) w a).loose (hid ρ (S a.dg.1) i u c a) (some j) = 0 :=
      (if_neg fun e => hs (Option.some.inj e)).trans (if_neg fun e => hj (mem_of_mem_erase e))
    rw [sealsAt, if_neg hj, heldAt, if_neg hj, hl, sealOf_loose]; rfl
theorem point_eq {r : ℕ} (hr : a.dg.1.to = some r) (o o' : Option (Party G)) :
    (past ρ (S a.dg.1) w a).dealt (hid ρ (S a.dg.1) i u c a) o' o = w.point ρ (S a.dg.1) a.dg o o' := by
  have e : (past ρ (S a.dg.1) w a).dealt (hid ρ (S a.dg.1) i u c a) o' o = sealOf (ρ.lay a.dg.1) (G.t r - 1)
      (o'.elim (hubAt ρ (S a.dg.1) w a κ) (heldAt w a)) ((past ρ (S a.dg.1) w a).loose (hid ρ (S a.dg.1) i u c a) o') o := by
    unfold Account.dealt
    rw [show (past ρ (S a.dg.1) w a).t.to = some r from hr, Option.elim_some, name_eq h ha hk]
    simp only [named_fst, base, on_one]; rfl
  rw [e]
  rcases o' with _ | j
  · have hp : w.runs.find? (fun b => b.Leads ∧ b.dg.rid.near = a.dg.rid.near) = some a := by
      refine find_run h.sane (List.mem_of_getElem? ha.1) (ended h ha.1 hk).ne (by simp [ha.2.1]) fun b hb => ?_
      simp only [decide_eq_true_eq] at hb
      have e : b.dg.1 = a.dg.1 := Digest.fst_of_near (d := b.dg.rid) (d' := a.dg.rid) hb.2
      exact ⟨Option.some.inj ((e ▸ hb.1 : (honest a.dg.1.old).head? = some b.party).symm.trans ha.2.1), hb.2⟩
    have hh : (honest a.dg.1.old).head? = some a.party := ha.2.1
    have hf : (univ.filter fun j => some j ≠ some a.party) = univ.erase a.party := by ext j; simp
    have hl : (past ρ (S a.dg.1) w a).loose (hid ρ (S a.dg.1) i u c a) none = 0 := if_neg nofun
    rw [point_none, hp, hh, hf, hl, sealOf_loose]
    refine congrArg (·, (0 : Low → Common.Fq)) (funext fun p => ?_)
    rw [sum_congr rfl fun j _ => by rw [seals_eq h ha hk hr j none, sealOf_none], base, on_one, Option.elim_none, hubAt,
      Pi.sub_apply, Finset.sum_apply, values_inl, ← add_sum_erase _ _ (mem_univ a.party), heldAt_self h ha hk,
      Sum.elim_inl, Option.elim_some]
    abel
  · rw [point_some, seals_eq h ha hk hr j o, Option.elim_some]
theorem holds_eq {r : ℕ} (hr : a.dg.1.to = some r) : (past ρ (S a.dg.1) w a).points (hid ρ (S a.dg.1) i u c a) = w.points ρ (S a.dg.1) a.dg := by
  funext o
  rcases o with _ | j
  · exact sum_congr rfl fun o' _ => point_eq h ha hk hr none o'
  · have e : ∑ o ∈ insert none ((past ρ (S a.dg.1) w a).t.old.image some), (past ρ (S a.dg.1) w a).dealt (hid ρ (S a.dg.1) i u c a) o (some j) =
        w.dealt ρ (S a.dg.1) a.dg (some j) := sum_congr rfl fun o' _ => point_eq h ha hk hr (some j) o'
    rw [Account.points, Account.holds, e, past_off, add_sub_cancel]
theorem says_true {r : ℕ} (hr : a.dg.1.to = some r) : Says r κ.h.g (w.holds a.dg) κ.h.y := fun j hj => by
  have hn : a.dg.1.new = G.on r := by rw [Task.new, hr]; rfl
  obtain ⟨c', b, κ', hc, rfl, hd, hk', he⟩ := seat_ended h ha (j := j)
    (mem_sdiff.2 ⟨mem_union_right _ (hn ▸ (mem_sdiff.1 hj).1), (mem_sdiff.1 hj).2⟩)
  replace hd := Digest.near_of_held hd
  have ht := Digest.fst_of_near hd
  have hb : b.party ∈ b.dg.1.new := by rw [ht, hn]; exact (mem_sdiff.1 hj).1
  obtain ⟨-, g, ⟨y, hy, ey⟩, -⟩ := (ended h ha.1 hk).four (by simp [hr])
  obtain ⟨-, g', ⟨y', hy', ey'⟩, hs⟩ := he.four (by simp [ht, hr])
  have := holds_self h.sane (List.mem_of_getElem? hc) he.ne hb
  rw [World.holds_of_near (Digest.rid_of_near hd)] at this
  rw [upto_near hd, ht] at g'
  have e := said_of_near hd.symm hy (ht ▸ hy')
  rw [this, ← he.given, Option.some.inj (g.symm.trans g'), ← hs hb, ey, ey', e]
theorem fair {r : ℕ} (hr : a.dg.1.to = some r) {st : Tossed G} (hl : Listed ρ S w st) :
    Fair st r κ.h.g (w.points ρ (S a.dg.1) a.dg) := by
  obtain ⟨hb, g, -⟩ := (ended h ha.1 hk).four (by simp [hr])
  obtain ⟨v, hv, h0, h1⟩ := hl.2 _ _ g
  have e := rid_upto (d := a.dg) (n := before a.dg.1) (by unfold before; omega) hb.le
  have e1 : (upto a.dg (before a.dg.1)).near.1 = a.dg.1 := Digest.near_fst _
  have e2 : (upto a.dg (before a.dg.1)).near.rid.near = a.dg.rid.near := by rw [Digest.near_rid_near, e]
  have hn : a.dg.1.new = G.on r := by rw [Task.new, hr]; rfl
  rw [e1, hr] at hv
  refine ⟨v, hv, h0.trans ?_, fun j hj => (h1 j (by rw [e1, hn]; exact hj)).trans ?_⟩
  · rw [World.points_of_near e2, e1]
  · rw [World.holds_of_near e2]; rfl
end MoulinUnaided.Engine.Shared.Redraw
