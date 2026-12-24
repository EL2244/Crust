import Common.Hops.Proof.LawVal
import Shared.Games.Base.Mean
import Moulin.Proof.Chain.WitSpec
import Moulin.Proof.Gauss.Core.BuiltLeaf
import Moulin.Proof.Gauss.Core.SisKeep
open Common.Hop
noncomputable section
namespace Moulin.Proof.Chain
open Classical Finset Function Shared.Games Common Moulin.Proof.Box
open Shared.Gauss.Core (support_fixed leaves_any leaves_ite leaves_mono)
attribute [local irreducible] least moved first pickOffset
variable {α β : Type} (C : Caps) (g : (z : Ora) → z.Ans) (m : Bytes)
abbrev H (y : Bytes) : X Out := call (Ora.h y)
instance countableAns (z : Ora) : Countable z.Ans := by cases z <;> infer_instance
theorem noDraw_mu (k : PK) : NoDraw (digest H k m) := noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial
theorem verify_still (k : PK) (σ : Sig) : NoDraw (verify H k m σ) :=
  noDraw_bind (noDraw_bind (noDraw_mu m k) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial) fun _ =>
    noDraw_bind (noDraw_call _) fun _ => trivial
theorem noDraw_forges (k mus σ) : NoDraw (forges H k mus m σ) :=
  noDraw_bind (verify_still m k σ) fun _ => noDraw_bind (noDraw_mu m k) fun _ => trivial
theorem forges_seen (k mus σ) (h : Hop.eval g (digest H k m) ∈ mus) : Hop.eval g (forges H k mus m σ) = false := by
  rw [forges, eval_bind, eval_bind, eval_pure]
  generalize Hop.eval g (verify H k m σ) = ok
  generalize Hop.eval g (digest H k m) = mu at h
  exact decide_eq_false fun e => e.2 h
def Held (b : Prop) (l : List KeyState) : Prop :=
  ∃ k, l[0]? = some k ∧ k.shown.isSome ∧ (b → ∀ x ∈ k.live, Hop.eval g (digest H x.1 m) ∈ k.tries.mus)
theorem use_keeps (r s pk u t) : Leaves (fun v => ∀ y ∈ v, ∀ mu ∈ t.mus, mu ∈ y.2.mus) (use C H r s pk u t) := by
  cases u with
  | block no a => simp only [use]; exact leaves_ite (fun _ _ _ => by rintro _ ⟨⟩; exact fun _ => id) fun _ => nofun
  | commit no i x aw sh =>
    simp only [use]; split
    · exact leaves_ite (fun _ => leaves_any _ fun _ => leaves_any _ fun _ => by
        rintro _ ⟨⟩; exact fun _ => List.mem_cons_of_mem _) fun _ => nofun
    · exact nofun
  | test no i c => simp only [use]; split; exacts [by rintro _ ⟨⟩; exact fun _ => id, nofun]
  | release no i =>
    simp only [use]; split
    · split_ifs <;> rintro _ ⟨⟩ <;> exact fun _ => id
    · exact nofun
theorem step_keeps (x k) (h : k.shown.isSome) : Leaves (fun v => ∀ y ∈ v, y.2.shown = k.shown ∧ y.2.live = k.live ∧
    ∀ mu ∈ k.tries.mus, mu ∈ y.2.tries.mus) (step C x k) := by
  cases x with
  | mask j rid => simp only [step]; exact leaves_ite (fun _ _ => by rintro _ ⟨⟩; exact ⟨rfl, rfl, fun _ => id⟩) fun _ => nofun
  | seed j => simp only [step]; split; exacts [fun _ => by rintro _ ⟨⟩; exact ⟨rfl, rfl, fun _ => id⟩, nofun]
  | sums j =>
    simp only [step]; split
    exacts [leaves_any _ fun _ => leaves_any _ fun _ y e => Option.some.inj e ▸ ⟨rfl, rfl, fun _ => id⟩, nofun]
  | publish => simp only [step]; split; exacts [by simp_all, nofun]
  | use u =>
    simp only [step]; split
    · exact leaves_bind (use_keeps ..) fun | none, _ => nofun | some y, e => by rintro _ ⟨⟩; exact ⟨rfl, rfl, e y rfl⟩
    · exact nofun
theorem answer_keeps {b} (x l) (h : Held g m b l) : Leaves (fun v => Held g m b v.2) (answer C (step C) x l) := by
  obtain ⟨k, e, s, t⟩ := h
  cases x with
  | ora z => exact leaves_map _ fun _ => ⟨k, e, s, t⟩
  | key cls =>
    simp only [answer]
    exact leaves_ite (fun _ _ => ⟨k, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e, s, t⟩) fun _ => ⟨k, e, s, t⟩
  | under κ x =>
    simp only [answer]; split
    · next k' e' =>
      rcases κ with _ | κ
      · obtain rfl : k' = k := Option.some.inj (e'.symm.trans e)
        exact leaves_bind (step_keeps C x k' s) fun
          | none, _ => ⟨k', e, s, t⟩
          | some y, u => ⟨y.2, List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, (u y rfl).1 ▸ s,
            fun hb x hx => (u y rfl).2.2 _ (t hb x ((u y rfl).2.1 ▸ hx))⟩
      · exact leaves_map _ fun | none => ⟨k, e, s, t⟩ | some y => ⟨k, (List.getElem?_set_ne (by omega)).trans e, s, t⟩
    · exact ⟨k, e, s, t⟩
theorem serve_keeps {b} (p : Prog Call Call.Reply α) (l) (h : Held g m b l) :
    Leaves (fun v => Held g m b v.2) (p.serve (answer C (step C)) l) := by
  induction p generalizing l with
  | ret a => exact h
  | draw q k ih => exact fun x => ih x l h
  | ask x k ih => exact leaves_bind (answer_keeps C g m x l h) fun r u => ih r.1 r.2 u
abbrev O := OptionT (Prog Call Call.Reply)
def Gives (P : List KeyState → Prop) (p : O α) (l : List KeyState) : Prop :=
  ∀ r ∈ (fixed g (p.run.serve (answer C (step C)) l)).support, r.1.isSome → P r.2
variable {C g m}
theorem Gives.bind {P Q} {p : O α} {f : α → O β} {l} (h : Gives C g Q p l) (h' : ∀ a l', Q l' → Gives C g P (f a) l') :
    Gives C g P (p >>= f) l := fun r hr e => by
  have hr : r ∈ (fixed g ((p.run.bind fun | some a => (f a).run | none => pure none).serve (answer C (step C)) l)).support := hr
  rw [Law.serve_bind] at hr
  obtain ⟨⟨_ | a, l'⟩, u, v⟩ := (PMF.mem_support_bind_iff ..).1 ((fixed_bind g ..).symm.trans rfl ▸ hr)
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 v; cases e
  · exact h' a l' (h _ u rfl) r v e
theorem Gives.any (p : O α) (l) : Gives C g (fun _ => True) p l := fun _ _ _ => trivial
theorem Gives.held {b} (p : O α) {l} (h : Held g m b l) : Gives C g (Held g m b) p l :=
  fun r hr _ => support_fixed g (serve_keeps C g m p.run l h) r hr
theorem gives_step {P} {x : Step} {l} (h : ∀ k, l[0]? = some k → ∀ y, some y ∈ (fixed g (step C x k)).support → P (l.set 0 y.2)) :
    Gives C g P (OptionT.mk (call (Call.under 0 x))) l := fun r hr e => by
  have hr : r ∈ (fixed g (answer C (step C) (.under 0 x) l >>= pure)).support := hr
  rw [bind_pure] at hr; simp only [answer] at hr; split at hr
  · next k ek =>
    obtain ⟨_ | y, u, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((fixed_map g ..) ▸ hr)
    · cases e
    · exact h k ek y u
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; cases e
theorem gives_opens (l) : Gives C g (Held g m False) (OptionT.mk (call (Call.under 0 .publish))) l :=
  gives_step fun k e y u => ⟨y.2, List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, by
    refine support_fixed (E := fun v => ∀ y ∈ v, y.2.shown.isSome) g ?_ _ u y rfl
    simp only [step]; split; exacts [fun _ _ => by rintro _ ⟨⟩; rfl, nofun], False.elim⟩
theorem gives_next {l no i aw sh} (h : Held g m False l) :
    Gives C g (Held g m True) (OptionT.mk (call (Call.under 0 (.use (.commit no i m aw sh))))) l :=
  gives_step fun k e y u => by
    obtain ⟨k', e', s, -⟩ := h
    obtain rfl : k' = k := Option.some.inj (e'.symm.trans e)
    have keep := support_fixed g (step_keeps C _ k' s) _ u y rfl
    refine ⟨y.2, List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, keep.1 ▸ s, fun _ x hx => ?_⟩
    rw [keep.2.1] at hx
    simp only [step, Option.mem_def.1 hx, use] at u
    obtain ⟨v, u, ev⟩ := (PMF.mem_support_map_iff ..).1 ((fixed_map g ..) ▸ u)
    split at u
    · split_ifs at u
      · rw [fixed_bind, fixed_eval g (noDraw_mu m _), PMF.pure_bind, fixed_bind] at u
        obtain ⟨p, -, u⟩ := (PMF.mem_support_bind_iff ..).1 u
        obtain rfl := (PMF.mem_support_pure_iff ..).1 u
        cases ev; exact List.mem_cons_self
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 u; cases ev
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 u; cases ev
theorem honest_held (cls a l) : Gives C g (Held g m True) (honest cls a m) l := by
  unfold honest
  iterate 4 refine Gives.bind (Gives.any _ _) fun _ _ _ => ?_
  refine Gives.bind (gives_opens (m := m) _) fun _ _ h => ?_
  iterate 4 refine Gives.bind (Gives.held _ h) fun _ _ h => ?_
  exact Gives.bind (gives_next h) fun _ _ h => Gives.held _ h
theorem leaves_option {P : β → Prop} (p : O α) {f : α → O β} (h : ∀ a, Leaves (fun v => ∀ y ∈ v, P y) (f a).run) :
    Leaves (fun v => ∀ y ∈ v, P y) (p >>= f).run := leaves_any p.run fun | some a => h a | none => nofun
theorem honest_message (cls a) : Leaves (fun v => ∀ y ∈ v, y.1 = m) (honest cls a m).run := by
  unfold honest
  iterate 15 refine leaves_option _ fun _ => ?_
  rintro _ ⟨⟩; rfl
theorem leaves_serve {σ Q' : Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Call Call.Reply α} (h : Leaves P p)
    (host : (x : Call) → σ → Prog Q' R' (x.Reply × σ)) (s) : Leaves (fun v => P v.1) (p.serve host s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw q k ih => exact fun x => ih x (h x) s
  | ask x k ih => exact leaves_any _ fun r => ih r.1 (h r.1) r.2
theorem serve_map' {σ Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (f : α → β) (p : Prog Q R α)
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s) : (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s :=
  Law.serve_bind p (fun a => .ret (f a)) s
theorem shut (C cls a m) : (signs C).chance (handed (honest cls a m)) = 0 := by
  rw [signs, chance_on, ENNReal.toReal_eq_zero_iff]
  refine .inl (le_antisymm ((lazy_le _ _ (pure false) (pure false) 0 0 fun g => ?_).trans (by simp [lazy_pure])) zero_le)
  refine le_trans (le_of_eq ?_) zero_le
  change fixed g ((handed (honest cls a m) ()).serve (answer C (step C)) [] >>= fun r => verdict r.1 r.2) true = 0
  rw [handed, serve_map', bind_map_left, fixed_bind, bind_true]
  refine le_antisymm ((avg_le_avg fun ⟨o, l⟩ hr => ?_).trans (avg_const _ 0).le) zero_le
  rcases o with _ | ⟨m', σ⟩
  · exact le_of_eq (PMF.pure_apply_of_ne _ _ (by simp))
  obtain rfl : m' = m := support_fixed g (leaves_serve (honest_message cls a) _ _) _ hr _ rfl
  obtain ⟨k, e, -, t⟩ := honest_held cls a [] _ hr rfl
  obtain ⟨cls', s, runs, shown, _ | ⟨pk, T⟩, tries⟩ := k <;> simp only [verdict, Option.map_some, e]
  · exact le_of_eq (PMF.pure_apply_of_ne _ _ (by simp))
  · have t : Hop.eval g (digest H pk m') ∈ tries.mus := t trivial (pk, T) rfl
    have e (x : Bool) : (forges H pk tries.mus m' σ >>= fun f => pure (f || x)) = (· || x) <$> forges H pk tries.mus m' σ := rfl
    rw [e, fixed_map, fixed_eval g (noDraw_forges m' pk tries.mus σ), forges_seen g m' pk _ σ t, PMF.pure_map]
    exact le_of_eq (PMF.pure_apply_of_ne _ _ (by simp))
end Moulin.Proof.Chain
