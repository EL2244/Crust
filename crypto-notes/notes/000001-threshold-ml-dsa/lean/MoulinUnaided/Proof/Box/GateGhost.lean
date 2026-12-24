import MoulinUnaided.Proof.Box.GateHand
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Gate
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {O : Table} {D D' : Duo G}

theorem truth_move (K : Known) (n : Noise) (z : Conversion Fp) {v : Moved} (u : Fin 21 → Fp) {wb : Fin 21 → ℤ} (hg : K.g = v.g)
    (hω : K.t.ω = v.ω) (hy : K.t.yq = z.told v u) (hX : v.Xi = weigh v.g K.s.1 + wb) :
    (K.move n (z.aim v K.t.d.v.s.1 u)).truth z = (K.base, K.t.yq - weighed K.g (modP K.s).1, K.t.ω) := by
  rw [move_aim K n z u hg hω hy hX, hω, hy, hg]
  refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun l => ?_) (funext fun l => ?_))
  · simp only [Conversion.truth, Conversion.plus, Row.plus, Row.put, Pi.add_apply, Pi.sub_apply, Sum.elim_inl]
    ring
  · have e : third (Fin.divNat (m := 7) (n := 3) l) (Fin.modNat (m := 7) l) = l := pair_div (m := 7) (n := 3) l
    have hw : weighed v.g (modP K.s).1 l = (weigh v.g K.s.1 l : Fp) := weighed_cast Fp _ _ l
    simp only [Conversion.truth, Conversion.plus, Conversion.told, Row.plus, Row.put, Pi.add_apply, Pi.sub_apply, Sum.elim_inr, maskB_apply, e,
      hX, Int.cast_add, hw]
    ring
  · have e : rowed 4 3 Fp v.ω (Fin.divNat (m := 4) (n := 3) l) (Fin.modNat (m := 4) l) = v.ω l :=
      congrArg v.ω (pair_div (m := 4) (n := 3) l)
    simp only [Conversion.truth, Conversion.plus, Row.plus, Row.put, Pi.add_apply, Pi.sub_apply, e]
    ring
theorem ghost_new {u : Run G} {h : Party G} (hr : D'.1.s.runs = D.1.s.runs ++ [u]) (hl : lead u.parties = some h) (n : Noises G)
    (z : Conversion Fp) {v : Moved} (a : Fin 21 → Fp) {wb : Fin 21 → ℤ} {t : Told} (ht : D'.1.told D.1.s.runs.length = t)
    (hg : O (.tie u.sid t.ω) = v.g) (hω : t.ω = v.ω) (hy : t.yq = z.told v a) (hX : v.Xi = weigh v.g (D'.holder u.of).s.1 + wb)
    (hm : (∃ y, D'.1.s.place D.1.s.runs.length h = ⟨[], .made (z.aim v t.d.v.s.1 a) y⟩) ∨
      ∃ y, D'.1.s.place D.1.s.runs.length h = ⟨[], .resharing y (z.aim v t.d.v.s.1 a)⟩) :
    ((D'.plus O n).newest h).map (·.truth z) = D'.ghost O D.1.s.runs.length := by
  subst ht
  have hu : D'.1.s.runs[D.1.s.runs.length]? = some u := by rw [hr]; simp
  have e : (D'.plus O n).runs.length - 1 = D.1.s.runs.length := by rw [Duo.plus_runs, hr]; simp
  rw [Duo.ghost, hu, State.newest, e, Duo.plus_member, Duo.onMember_lead O n hu hl]
  rcases hm with ⟨y, hm⟩ | ⟨y, hm⟩
  all_goals
    rw [hm]
    exact congrArg some (truth_move (D'.known O n D.1.s.runs.length u) _ z a hg hω hy hX)
theorem support_all {α : Type} {p : PMF α} {Q : α → Prop} (h : avg p (fun a => if Q a then 0 else 1) = 0) :
    ∀ a ∈ p.support, Q a := fun a ha => by_contra fun e => one_ne_zero ((if_neg e).symm.trans (mean_zero h a ha))
end MoulinUnaided.Box.Gate

namespace MoulinUnaided.Box
open MoulinUnaided.Box.Gate Finset Function Shared.Games Common
theorem ghosts : Ghosts := fun G O D _ f x hx => by
  cases x with
  | keygen N =>
    obtain ⟨⟨h, o⟩, hc⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ hx : (D.1.s.canKeygen N).isSome)
    have h1 := (canMake_some hc).1
    have hh := mem_sdiff.1 (lead_mem h1)
    have key (e wm ω wb qm x n) : D.1.s.ghost (.keygen N) ((bothMake O D N h o e wm ω wb qm x).2.plus O n) =
        (bothMake O D N h o e wm ω wb qm x).2.ghost O D.1.s.runs.length := by
      rw [State.ghost, State.named, hc]
      refine ghost_new (u := .keygen D.1.s.made N.ρ N.rid) rfl h1 n _ (v := shows O (keyOf e) N.rid wm ω wb) x.1 (wb := wb)
        (update_self _ _ _) rfl rfl rfl ?_ ?_
      · have e0 : ((bothMake O D N h o e wm ω wb qm x).2.holder D.1.s.made).s = keyOf e :=
          congrArg (·.s) (holder_set (by simp [← f.counts.1]) _)
        exact congrArg (fun s : Pair => weigh (O (.tie N.rid ω)) s.1 + wb) e0.symm
      · have e1 : (bothMake O D N h o e wm ω wb qm x).2.1.s.place D.1.s.runs.length h = _ := congrFun (update_self _ _ _) h
        simp only [e1, if_neg hh.2, if_pos hh.1, if_true, first_zero]
        exact .inl ⟨_, rfl⟩
    refine support_all ?_
    rw [both_make f hc]
    simp only [key, implies_true, if_true, mean_const]
  | reshare P k N =>
    obtain ⟨⟨h, o⟩, hc⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ hx : (D.1.s.canReshare P k N).isSome)
    obtain ⟨h1, -, -, ht, -⟩ := canHand_some hc
    have hh := mem_sdiff.1 (lead_mem h1)
    have key (wm ω wb π x n) : D.1.s.ghost (.reshare P k N) ((bothHand O D P k N h o wm ω wb π x).2.plus O n) =
        (bothHand O D P k N h o wm ω wb π x).2.ghost O D.1.s.runs.length := by
      rw [State.ghost, State.named, hc]
      refine ghost_new (u := .reshare P k N.ρ N.rid) rfl h1 n _ (v := shows O (D.holder k.of).s N.rid wm ω wb) x.2.1 (wb := wb)
        (update_self _ _ _) rfl rfl rfl ?_ ?_
      · exact congrArg (fun s : Pair => weigh _ s.1 + wb) (holder_hand (has_key f h1 ht).lt wm ω wb π x k.of).1.symm
      · have e1 : (bothHand O D P k N h o wm ω wb π x).2.1.s.place D.1.s.runs.length h = _ := congrFun (update_self _ _ _) h
        simp only [e1, if_neg hh.2, if_pos hh.1, if_true]
        exact .inr ⟨_, rfl⟩
    refine support_all ?_
    rw [both_hand f hc]
    simp only [key, implies_true, if_true, mean_const]
  | _ => cases hx
end MoulinUnaided.Box
