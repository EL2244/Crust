import Ml87.Glaze.Moulin.Proof.Engine.RedrawGateView
import Moulin.Proof.First.Alg.Poly
-- A copy of `Moulin.Proof.Engine.RedrawGateName`, cut to what is used here, with no constant changed.
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {π : Trapdoor G} {i : ℕ} {u : Secrets}
  {w : World G} {c : ℕ} {a : Run G} {κ : Kept G}

theorem on_one (v : Var) (σ : Var → Fq) : (one v).on σ = σ v := by
  simp [Form.on, one, Pi.single_apply]
attribute [local irreducible] Form.on
theorem share_apply (P : Finset (Party G)) (j : Party G) (x : Sh G) :
    share P j x = x.1 (some j) + if ∀ i ∈ P, j ≤ i then x.2 else 0 := by
  unfold share; split_ifs <;> simp <;> rfl

def heldAt (w : World G) (a : Run G) (j : Party G) : Var → Fq :=
  if j ∈ a.dg.1.old \ G.C then ((w.run a.dg j).bind (·.kept)).elim 0 (·.σ) else 0
variable (ρ s) in
def hubAt (w : World G) (a : Run G) (κ : Kept G) : Var → Fq :=
  (scene ρ s a.dg.1).values κ.σ (a.parts ρ s) - ∑ j, heldAt w a j
def named (hub : Var → Fq) (σ : Party G → Var → Fq) (f : Form) : Sh G := (fun o => f.on (o.elim hub σ), f.2)
theorem named_fst (hub : Var → Fq) (σ : Party G → Var → Fq) (f : Form) (o) :
    (named hub σ f).1 o = f.on (o.elim hub σ) := rfl
theorem named_snd (hub : Var → Fq) (σ : Party G → Var → Fq) (f : Form) : (named hub σ f).2 = f.2 := rfl
theorem past_off (j) : (past ρ s w a).off j = w.points ρ s a.dg (some j) - w.dealt ρ s a.dg (some j) := rfl
def sealsAt (w : World G) (d : Digest G) (j : Party G) : Points G :=
  if j ∈ d.1.old \ G.C then (w.nearTag .one d.rid j).elim 0 (·.dealing) else 0
theorem point_some (d : Digest G) (o j) : w.point ρ s d o (some j) = sealsAt w d j o := rfl
theorem point_none (d : Digest G) (o) : w.point ρ s d o none = (fun p => (base (ρ.lay d.1) d.1 p).on (Sum.elim (fun x =>
    cell ((w.runs.find? fun a => a.Leads ∧ a.dg.rid.near = d.rid.near).elim 0 (·.parts ρ s) (.ph x.1)) x.2) 0) -
    ∑ j with some j ≠ (honest d.1.old).head?, (sealsAt w d j none).1 p, 0) := rfl
theorem past_lo_some (j : Party G) : (past ρ s w a).lo (some j) = if j ∈ (a.dg.1.old \ G.C).erase a.party then
    ((w.run a.dg j).bind (·.kept)).elim 0 (·.lo) else 0 := rfl
def sealOf (L : Layout G) (n : ℕ) (σ : Var → Fq) (lo : Inputs) (o : Option (Party G)) : Dealt :=
  (fun p => σ (.inl (L.base p)) + ∑ e ∈ range n, o.elim 0 node ^ (e + 1) * nth lo.1 e p,
   fun l => (lo.2.2 l : Common.Fq) + ∑ e ∈ range n, o.elim 0 nodeq ^ (e + 1) * nth lo.2.1 e l)
theorem nth_zero {n : ℕ} {ι K : Type} [Zero K] (e : ℕ) (p : ι) : nth (0 : Fin n → ι → K) e p = 0 := by
  unfold nth; split <;> rfl
theorem sealOf_loose (L : Layout G) (n σ o) : sealOf L n σ 0 o = (fun p => σ (.inl (L.base p)), 0) :=
  Prod.ext (funext fun p => by simp [sealOf, nth_zero]) (funext fun l => by simp [sealOf, nth_zero])
theorem sealOf_none (L : Layout G) (n σ lo p) : (sealOf L n σ lo none).1 p = σ (.inl (L.base p)) := by simp [sealOf]
theorem values_inl (D : Scene G) (σ v x) : D.values σ v (.inl x) = σ (.inl x) + cell (v (.ph x.1)) x.2 :=
  let f (x : Spot) := σ (.inl x) + cell (v (.ph x.1)) x.2
  Sum.elim_inl f (fun x : Fin 192 × Cell => f ((D.pair x.1).1, x.2) * f ((D.pair x.1).2, x.2)) x
theorem past_none (hk : a.kept = some κ) : (past ρ s w a).σ none = hubAt ρ s w a κ := by
  simp only [past, World.past, hk, Option.getD_some]; rfl
theorem past_some (j : Party G) : (past ρ s w a).σ (some j) = if j = a.party then 0 else heldAt w a j := rfl
theorem values_eq (hk : a.kept = some κ) :
    (scene ρ s a.dg.1).values κ.σ (a.parts ρ s) = (ρ.lay a.dg.1).exact (hid ρ s i u c a).1 := by
  funext v; rcases v with x | x <;> simp only [hid, hk] <;> rfl
variable (h : Reach ρ s (mode (F := F) ρ s π i u false) w) (ha : AtGate w c a) (hk : a.kept = some κ)
include h ha hk
theorem heldAt_self : heldAt w a a.party = κ.σ := by
  rw [heldAt, if_pos (head_honest ha.2.1).1, run_self h.sane (List.mem_of_getElem? ha.1) (ended h ha.1 hk).ne]
  simp [hk]
theorem name_eq : (past ρ s w a).name (hid ρ s i u c a) = named (hubAt ρ s w a κ) (heldAt w a) := by
  suffices key : ∀ o, (if o = some a.party then (ρ.lay a.dg.1).exact (hid ρ s i u c a).1 -
      ∑ o' with o' ≠ some a.party, (past ρ s w a).σ o' else (past ρ s w a).σ o) =
      o.elim (hubAt ρ s w a κ) (heldAt w a) from
    funext fun f => congrArg (fun g : Option (Party G) → Var → Fq => ((fun o => f.on (g o), f.2) : Sh G)) (funext key)
  intro o
  split_ifs with ho
  · subst ho
    have e : ∑ o' with o' ≠ some a.party, (past ρ s w a).σ o' = hubAt ρ s w a κ + (∑ j, heldAt w a j - κ.σ) := by
      rw [filter_ne', sum_erase _ (by rw [past_some, if_pos rfl]), Fintype.sum_option, past_none hk,
        ← add_sum_erase _ _ (mem_univ a.party), ← add_sum_erase _ (heldAt w a) (mem_univ a.party), heldAt_self h ha hk,
        past_some, if_pos rfl, zero_add, add_sub_cancel_left]
      exact congrArg _ (sum_congr rfl fun j hj => by rw [past_some, if_neg (ne_of_mem_erase hj)])
    rw [e, ← values_eq hk, Option.elim_some, heldAt_self h ha hk, hubAt]; abel
  · rcases o with _ | j
    · exact past_none hk
    · exact (past_some j).trans (if_neg fun e => ho (congrArg some e))
theorem share_name {j : Party G} (hj : j ∉ G.C) (f : Form) :
    share a.dg.1.old j ((past ρ s w a).name (hid ρ s i u c a) f) =
      (scene ρ s a.dg.1).share j (((w.run a.dg j).bind (·.kept)).elim 0 (·.σ)) f := by
  suffices e : heldAt w a j = ((w.run a.dg j).bind (·.kept)).elim 0 (·.σ) by
    rw [name_eq h ha hk, share_apply, Scene.share, named_fst, named_snd, Option.elim_some, e]; congr
  by_cases ho : j ∈ a.dg.1.old
  · exact if_pos (mem_sdiff.2 ⟨ho, hj⟩)
  · rw [outside_zero h ho]; exact if_neg fun e => ho (mem_sdiff.1 e).1

theorem loose_name {j : Party G} (hj : j ∈ a.dg.1.old \ G.C) :
    (past ρ s w a).loose (hid ρ s i u c a) (some j) = ((w.run a.dg j).bind (·.kept)).elim 0 (·.lo) := by
  unfold Account.loose
  split_ifs with hs
  · obtain rfl : j = a.party := Option.some.inj hs
    rw [run_self h.sane (List.mem_of_getElem? ha.1) (ended h ha.1 hk).ne, Option.bind_some, hk, Option.elim_some,
      (ended h ha.1 hk).lo (mem_sdiff.1 hj).1]; rfl
  · exact (past_lo_some j).trans (if_pos (mem_erase.2 ⟨fun e => hs (congrArg some e), hj⟩))

theorem seals_eq {r : ℕ} (hr : a.dg.1.to = some r) (j : Party G) (o : Option (Party G)) : sealsAt w a.dg j o =
    sealOf (ρ.lay a.dg.1) (G.t r - 1) (heldAt w a j) ((past ρ s w a).loose (hid ρ s i u c a) (some j)) o := by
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
    have hl : (past ρ s w a).loose (hid ρ s i u c a) (some j) = 0 :=
      (if_neg fun e => hs (Option.some.inj e)).trans (if_neg fun e => hj (mem_of_mem_erase e))
    rw [sealsAt, if_neg hj, heldAt, if_neg hj, hl, sealOf_loose]; rfl
theorem point_eq {r : ℕ} (hr : a.dg.1.to = some r) (o o' : Option (Party G)) :
    (past ρ s w a).dealt (hid ρ s i u c a) o' o = w.point ρ s a.dg o o' := by
  have e : (past ρ s w a).dealt (hid ρ s i u c a) o' o = sealOf (ρ.lay a.dg.1) (G.t r - 1)
      (o'.elim (hubAt ρ s w a κ) (heldAt w a)) ((past ρ s w a).loose (hid ρ s i u c a) o') o := by
    unfold Account.dealt
    rw [show (past ρ s w a).t.to = some r from hr, Option.elim_some, name_eq h ha hk]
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
    have hl : (past ρ s w a).loose (hid ρ s i u c a) none = 0 := if_neg nofun
    rw [point_none, hp, hh, hf, hl, sealOf_loose]
    refine congrArg (·, (0 : Low → Common.Fq)) (funext fun p => ?_)
    rw [sum_congr rfl fun j _ => by rw [seals_eq h ha hk hr j none, sealOf_none], base, on_one, Option.elim_none, hubAt,
      Pi.sub_apply, Finset.sum_apply, values_inl, ← add_sum_erase _ _ (mem_univ a.party), heldAt_self h ha hk,
      Sum.elim_inl, Option.elim_some]
    abel
  · rw [point_some, seals_eq h ha hk hr j o, Option.elim_some]
theorem holds_eq {r : ℕ} (hr : a.dg.1.to = some r) : (past ρ s w a).points (hid ρ s i u c a) = w.points ρ s a.dg := by
  funext o
  rcases o with _ | j
  · exact sum_congr rfl fun o' _ => point_eq h ha hk hr none o'
  · have e : ∑ o ∈ insert none ((past ρ s w a).t.old.image some), (past ρ s w a).dealt (hid ρ s i u c a) o (some j) =
        w.dealt ρ s a.dg (some j) := sum_congr rfl fun o' _ => point_eq h ha hk hr (some j) o'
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
theorem fair {r : ℕ} (hr : a.dg.1.to = some r) {st : Tossed G} (hl : Listed ρ s w st) :
    Fair st r κ.h.g (w.points ρ s a.dg) := by
  obtain ⟨hb, g, -⟩ := (ended h ha.1 hk).four (by simp [hr])
  obtain ⟨v, hv, h0, h1⟩ := hl.2 _ _ g
  have e := rid_upto (d := a.dg) (n := before a.dg.1) (by unfold before; omega) hb.le
  have e1 : (upto a.dg (before a.dg.1)).near.1 = a.dg.1 := Digest.near_fst _
  have e2 : (upto a.dg (before a.dg.1)).near.rid.near = a.dg.rid.near := by rw [Digest.near_rid_near, e]
  have hn : a.dg.1.new = G.on r := by rw [Task.new, hr]; rfl
  rw [e1, hr] at hv
  refine ⟨v, hv, h0.trans ?_, fun j hj => (h1 j (by rw [e1, hn]; exact hj)).trans ?_⟩
  · rw [World.points_of_near e2]
  · rw [World.holds_of_near e2]; rfl
end Moulin.Engine.Redraw
