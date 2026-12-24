import MoulinMajority.Witness.AllKeys.Base
import MoulinMajority.Witness.AllKeys.Claims
open Common.Hop Moulin Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.AllKeys.Witness
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Shared.Gauss.Core (support_fixed leaves_any leaves_ite leaves_mono)
open Shared.Gauss.Live (mem_bind mem_pure mem_map mem_lazy)
open Moulin.Proof.Chain (table table_mem full offset mu0 gv0 coin0 tries0 tries0_y signs0 key_zero any_mem mem_sample image_zero H serve_map' noDraw_mu noDraw_forges mem_eval ring_left)
variable {σ α β : Type}
attribute [local irreducible] least moved first pickOffset

def nb (l : List KeyState) : ℕ := (l.map (·.tries.blocks.length)).sum
def nm (l : List KeyState) : ℕ := (l.map (·.tries.mus.length)).sum
def Grows (t t' : Box.Attempts) : Prop := t.blocks.length ≤ t'.blocks.length ∧ t.mus.length ≤ t'.mus.length
theorem put_len (t : Box.Attempts) (no i τ) : (t.put no i τ).blocks.length = t.blocks.length := by simp [Attempts.put]
theorem use_grows (C : Caps) (r s pk u t) : Leaves (fun v => ∀ y ∈ v, Grows t y.2) (IdealSigner.use C H r s pk u t) := by
  cases u with
  | block no a =>
    simp only [IdealSigner.use]
    exact leaves_ite (fun _ _ _ => by rintro _ ⟨⟩; exact ⟨by simp, le_rfl⟩) fun _ => nofun
  | commit no i x W =>
    simp only [IdealSigner.use]; split
    · exact leaves_ite (fun _ => leaves_any _ fun _ => leaves_any _ fun _ => by
        rintro _ ⟨⟩; exact ⟨by simp [put_len], by simp⟩) fun _ => nofun
    · exact nofun
  | test no i c => simp only [IdealSigner.use]; split; exacts [by rintro _ ⟨⟩; exact ⟨by simp [put_len], le_rfl⟩, nofun]
  | release no i =>
    simp only [IdealSigner.use]; split
    · split_ifs <;> rintro _ ⟨⟩ <;> exact ⟨by simp [put_len], le_rfl⟩
    · exact nofun
theorem step_grows (C : Caps) (x k) : Leaves (fun v => ∀ y ∈ v, Grows k.tries y.2.tries) (IdealSigner.step C x k) := by
  cases x with
  | mask j rid => simp only [IdealSigner.step]; exact leaves_ite (fun _ _ => by rintro _ ⟨⟩; exact ⟨le_rfl, le_rfl⟩) fun _ => nofun
  | seed j => simp only [IdealSigner.step]; split; exacts [fun _ => by rintro _ ⟨⟩; exact ⟨le_rfl, le_rfl⟩, nofun]
  | sums j =>
    simp only [IdealSigner.step]; split
    exacts [leaves_any _ fun _ => leaves_any _ fun _ y e => Option.some.inj e ▸ ⟨le_rfl, le_rfl⟩, nofun]
  | publish => simp only [IdealSigner.step]; split; exacts [fun _ _ => by rintro _ ⟨⟩; exact ⟨le_rfl, le_rfl⟩, nofun]
  | use u =>
    simp only [IdealSigner.step]; split
    · exact leaves_bind (use_grows ..) fun | none, _ => nofun | some y, e => by rintro _ ⟨⟩; exact e y rfl
    · exact nofun
theorem sum_set_le {f : KeyState → ℕ} : ∀ {l : List KeyState} {κ : ℕ} {k k' : KeyState}, l[κ]? = some k → f k ≤ f k' →
    (l.map f).sum ≤ ((l.set κ k').map f).sum
  | [], _, _, _, e, _ => nomatch e
  | a :: l, 0, k, k', e, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e; subst e
    simp only [List.set_cons_zero, List.map_cons, List.sum_cons]; omega
  | a :: l, κ + 1, k, k', e, h => by
    simp only [List.getElem?_cons_succ] at e
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
    exact Nat.add_le_add_left (sum_set_le e h) _
theorem le_sum_set {f : KeyState → ℕ} : ∀ {l : List KeyState} {κ : ℕ} {k k' : KeyState}, l[κ]? = some k →
    f k' ≤ ((l.set κ k').map f).sum
  | [], _, _, _, e => nomatch e
  | a :: l, 0, k, k', e => by simp only [List.set_cons_zero, List.map_cons, List.sum_cons]; omega
  | a :: l, κ + 1, k, k', e => by
    simp only [List.getElem?_cons_succ] at e
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
    exact (le_sum_set e).trans (Nat.le_add_left _ _)
theorem box_grows (C : Caps) (x l) : Leaves (fun r => nb l ≤ nb r.2 ∧ nm l ≤ nm r.2) (box C x l) := by
  cases x with
  | ora z => exact leaves_map _ fun _ => ⟨le_rfl, le_rfl⟩
  | key cls =>
    simp only [box, IdealSigner.answer]
    exact leaves_ite (fun _ => leaves_map _ fun _ => ⟨by simp [nb], by simp [nm]⟩) fun _ => ⟨le_rfl, le_rfl⟩
  | under κ x =>
    simp only [box, IdealSigner.answer]; split
    · next k e => exact leaves_bind (step_grows C x k) fun
        | none, _ => ⟨le_rfl, le_rfl⟩
        | some y, g => ⟨sum_set_le e (g y rfl).1, sum_set_le e (g y rfl).2⟩
    · exact ⟨le_rfl, le_rfl⟩
theorem hostP_grows (C : Caps) (x l) : Leaves (fun r => nb l ≤ nb r.2 ∧ nm l ≤ nm r.2) (hostP C x l) := by
  rcases x with z | cls | ⟨κ, _ | _ | _ | _ | u⟩
  any_goals exact box_grows C _ l
  simp only [hostP]; exact leaves_ite (fun _ => box_grows C _ l) fun _ => ⟨le_rfl, le_rfl⟩

def Gives (h : (x : IdealSigner.Call) → σ → X (x.Reply × σ)) (g : (z : Ora) → z.Ans) (P : σ → Prop) (p : OptionT (Prog IdealSigner.Call IdealSigner.Call.Reply) α)
    (s : σ) : Prop := ∀ r ∈ (fixed g (p.run.serve h s)).support, r.1.isSome → P r.2
variable {h : (x : IdealSigner.Call) → σ → X (x.Reply × σ)} {g : (z : Ora) → z.Ans}
theorem Gives.bind {P Q : σ → Prop} {p : OptionT (Prog IdealSigner.Call IdealSigner.Call.Reply) α} {f : α → OptionT (Prog IdealSigner.Call IdealSigner.Call.Reply) β} {s}
    (u : Gives h g Q p s) (v : ∀ a s', Q s' → Gives h g P (f a) s') : Gives h g P (p >>= f) s := fun r hr e => by
  have hr : r ∈ (fixed g ((p.run.bind fun | some a => (f a).run | none => pure none).serve h s)).support := hr
  rw [Law.serve_bind] at hr
  obtain ⟨⟨_ | a, s'⟩, u', v'⟩ := (PMF.mem_support_bind_iff ..).1 ((Shared.Gauss.Live.fixed_bind g ..).symm.trans rfl ▸ hr)
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 v'; cases e
  · exact v a s' (u _ u' rfl) r v' e
theorem Gives.pure' {P : σ → Prop} {s} (hs : P s) (a : α) : Gives h g P (pure a) s := fun r hr _ => by
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hs
theorem Gives.discard {P : σ → Prop} {p : OptionT (Prog IdealSigner.Call IdealSigner.Call.Reply) α} {s} (u : Gives h g P p s) :
    Gives h g P (Functor.discard p) s := Gives.bind u fun _ _ hs => Gives.pure' hs _
theorem serve_holds {Q : σ → Prop} (hk : ∀ x s, Q s → Leaves (fun r => Q r.2) (h x s)) (p : Prog IdealSigner.Call IdealSigner.Call.Reply α) {s}
    (hs : Q s) : Leaves (fun v => Q v.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw q k ih => exact fun x => ih x hs
  | ask x k ih => exact leaves_bind (hk x s hs) fun r u => ih r.1 u
theorem Gives.keep {Q : σ → Prop} (hk : ∀ x s, Q s → Leaves (fun r => Q r.2) (h x s)) (p : OptionT (Prog IdealSigner.Call IdealSigner.Call.Reply) α)
    {s} (hs : Q s) : Gives h g Q p s := fun r hr _ => support_fixed g (serve_holds hk p.run hs) r hr
theorem Gives.any (p : OptionT (Prog IdealSigner.Call IdealSigner.Call.Reply) α) (s : σ) : Gives h g (fun _ => True) p s := fun _ _ _ => trivial
theorem Gives.at {P : σ → Prop} {κ x s} (hl : Leaves (fun r => r.1.isSome → P r.2) (h (.under κ x) s)) :
    Gives h g P (stepAt κ x) s := fun r hr e => by
  have hr : r ∈ (fixed g (h (.under κ x) s >>= pure)).support := hr
  rw [bind_pure] at hr
  exact support_fixed g hl r hr e

theorem leaves_both {Z : Type} {V : Z → Type} {P Q : α → Prop} {p : Prog Z V α} (u : Leaves P p) (v : Leaves Q p) :
    Leaves (fun a => P a ∧ Q a) p := by
  induction p with
  | ret a => exact ⟨u, v⟩
  | draw q k ih => exact fun b => ih b (u b) (v b)
  | ask z k ih => exact fun b => ih b (u b) (v b)

structure Counts (C : Caps) (h : (x : IdealSigner.Call) → σ → X (x.Reply × σ)) (fb fm : σ → ℕ) : Prop where
  grow : ∀ x s, Leaves (fun r => fb s ≤ fb r.2 ∧ fm s ≤ fm r.2) (h x s)
  bup : ∀ κ no a s, Leaves (fun r => r.1.isSome → 1 ≤ fb r.2) (h (.under κ (.use (.block no a))) s)
  mup : ∀ κ no i m W s, Leaves (fun r => r.1.isSome → 1 ≤ fm r.2) (h (.under κ (.use (.commit no i m W))) s)
  bnone : ∀ κ no a s, C.blocks ≤ fb s → Leaves (fun r => r.1 = none) (h (.under κ (.use (.block no a))) s)
  mnone : ∀ κ no i m W s, C.opens ≤ fm s → Leaves (fun r => r.1 = none) (h (.under κ (.use (.commit no i m W))) s)
section
variable {C : Caps} {fb fm : σ → ℕ} (c : Counts C h fb fm)
include c
theorem Counts.keepB (x s) (hs : 1 ≤ fb s) : Leaves (fun r => 1 ≤ fb r.2) (h x s) :=
  leaves_mono (c.grow x s) fun _ r => hs.trans r.1
theorem Counts.keepB' (x s) (hs : C.blocks ≤ fb s) : Leaves (fun r => C.blocks ≤ fb r.2) (h x s) :=
  leaves_mono (c.grow x s) fun _ r => hs.trans r.1
theorem Counts.keepM' (x s) (hs : C.opens ≤ fm s) : Leaves (fun r => C.opens ≤ fm r.2) (h x s) :=
  leaves_mono (c.grow x s) fun _ r => hs.trans r.2
theorem Counts.none (s) (a : Both Fp)
    (hs : (C.blocks = 1 ∧ 1 ≤ fb s) ∨ (C.opens = 1 ∧ 1 ≤ fm s)) : Gives h g (fun _ => False) (oneAttempt .c128 1 a) s := by
  unfold oneAttempt
  rcases hs with ⟨e, hs⟩ | ⟨e, hs⟩
  · have hs : C.blocks ≤ fb s := e ▸ hs
    iterate 4 refine Gives.bind (Gives.discard (Gives.keep (c.keepB') _ hs)) fun _ _ hs => ?_
    exact Gives.bind (Gives.discard (Gives.at (leaves_mono (c.bnone 1 0 (fun _ => a) _ hs) fun r e h' => by rw [e] at h'; cases h')))
      fun _ _ (f : False) => f.elim
  · have hs : C.opens ≤ fm s := e ▸ hs
    iterate 5 refine Gives.bind (Gives.discard (Gives.keep (c.keepM') _ hs)) fun _ _ hs => ?_
    exact Gives.bind (Gives.discard (Gives.at (leaves_mono (c.mnone 1 0 0 [] 0 _ hs) fun r e h' => by rw [e] at h'; cases h')))
      fun _ _ (f : False) => f.elim
theorem Counts.keepBoth (x s) (hs : 1 ≤ fb s ∧ 1 ≤ fm s) : Leaves (fun r => 1 ≤ fb r.2 ∧ 1 ≤ fm r.2) (h x s) :=
  leaves_mono (c.grow x s) fun _ r => ⟨hs.1.trans r.1, hs.2.trans r.2⟩
theorem Counts.first (s) (a : Both Fp) : Gives h g (fun s => 1 ≤ fb s ∧ 1 ≤ fm s) (oneAttempt .c32 0 a) s := by
  unfold oneAttempt
  iterate 4 refine Gives.bind (Gives.discard (Gives.any _ _)) fun _ _ _ => ?_
  refine Gives.bind (Gives.discard (Gives.at (P := fun s => 1 ≤ fb s) (c.bup 0 0 (fun _ => a) _))) fun _ _ hb => ?_
  refine Gives.bind (Gives.discard (Gives.at (P := fun s => 1 ≤ fb s ∧ 1 ≤ fm s) (leaves_mono (leaves_both (c.keepB _ _ hb) (c.mup 0 0 0 [] 0 _))
    fun _ r e => ⟨r.1, r.2 e⟩))) fun _ _ hbm => ?_
  refine Gives.bind (Gives.discard (Gives.keep (c.keepBoth) _ hbm)) fun _ _ hbm => ?_
  exact Gives.discard (Gives.keep (c.keepBoth) _ hbm)
theorem Counts.tries (hc : C.blocks = 1 ∨ C.opens = 1) (a : Both Fp) (s : σ) (o : Box.Output) :
    Gives h g (fun _ => False) (do oneAttempt .c32 0 a; oneAttempt .c128 1 a; pure o : OptionT (Prog IdealSigner.Call IdealSigner.Call.Reply) Box.Output) s :=
  Gives.bind (c.first s a) fun _ s' hs' => Gives.bind (c.none s' a (hc.imp (fun e => ⟨e, hs'.1⟩) fun e => ⟨e, hs'.2⟩))
    fun _ _ f => False.elim f
end

theorem use_block_up (C : Caps) (r s pk no a t) :
    Leaves (fun v => ∀ y ∈ v, 1 ≤ y.2.blocks.length) (IdealSigner.use C H r s pk (.block no a) t) := by
  simp only [IdealSigner.use]; exact leaves_ite (fun _ _ _ => by rintro _ ⟨⟩; simp) fun _ => nofun
theorem use_next1_up (C : Caps) (r s pk no i m W t) :
    Leaves (fun v => ∀ y ∈ v, 1 ≤ y.2.mus.length) (IdealSigner.use C H r s pk (.commit no i m W) t) := by
  simp only [IdealSigner.use]; split
  · exact leaves_ite (fun _ => leaves_any _ fun _ => leaves_any _ fun _ => by rintro _ ⟨⟩; simp) fun _ => nofun
  · exact nofun
theorem step_up (C : Caps) (u k) {f : Box.Attempts → ℕ}
    (hu : ∀ pk, Leaves (fun v => ∀ y ∈ v, 1 ≤ f y.2) (IdealSigner.use C H k.cls.row k.s pk u k.tries)) :
    Leaves (fun v => ∀ y ∈ v, 1 ≤ f y.2.tries) (IdealSigner.step C (.use u) k) := by
  simp only [IdealSigner.step]; split
  · exact leaves_bind (hu _) fun | none, _ => nofun | some y, e => by rintro _ ⟨⟩; exact e y rfl
  · exact nofun
theorem box_up (C : Caps) (κ u l) {f : Box.Attempts → ℕ}
    (hs : ∀ k, Leaves (fun v => ∀ y ∈ v, 1 ≤ f y.2.tries) (IdealSigner.step C (.use u) k)) :
    Leaves (fun r => r.1.isSome → 1 ≤ (r.2.map fun k => f k.tries).sum) (box C (.under κ (.use u)) l) := by
  simp only [box, IdealSigner.answer]; split
  · next k e => exact leaves_bind (hs k) fun
      | none, _ => fun e => nomatch e
      | some y, u => fun _ => (u y rfl).trans (le_sum_set (f := fun k => f k.tries) e)
  · exact fun e => nomatch e
theorem hostP_counts (C : Caps) : Counts C (hostP C) nb nm where
  grow := hostP_grows C
  bup κ no a l := by
    simp only [hostP]
    exact leaves_ite (fun _ => box_up C κ (.block no a) l (f := fun t => t.blocks.length) fun k => step_up C _ k (f := fun t => t.blocks.length) fun _ => use_block_up ..)
      fun _ => fun e => nomatch e
  mup κ no i m W l := by
    simp only [hostP]
    exact leaves_ite (fun _ => box_up C κ (.commit no i m W) l (f := fun t => t.mus.length) fun k => step_up C _ k (f := fun t => t.mus.length) fun _ => use_next1_up ..)
      fun _ => fun e => nomatch e
  bnone κ no a l h := by
    simp only [hostP]
    rw [if_neg (by show ¬ (((l.map KeyState.tries).map (·.blocks.length)).sum < C.blocks); rw [List.map_map]; exact Nat.not_lt.2 h)]
    exact rfl
  mnone κ no i m W l h := by
    simp only [hostP]
    rw [if_neg (by show ¬ (((l.map KeyState.tries).map (·.mus.length)).sum < C.opens); rw [List.map_map]; exact Nat.not_lt.2 h)]
    exact rfl
theorem pool_zero (C : Caps) (hc : C.blocks = 1 ∨ C.opens = 1) (a : Both Fp) : (pooled C).chance (twoAttempts a) = 0 := by
  rw [pooled_on, chance_on, ENNReal.toReal_eq_zero_iff]
  refine .inl (le_antisymm ((lazy_le _ _ (pure false) (pure false) 0 0 fun g => ?_).trans (by simp [lazy_pure])) zero_le)
  refine le_trans (le_of_eq ?_) zero_le
  change fixed g ((twoAttempts a ()).serve (hostP C) [] >>= fun r => verdict r.1 r.2) true = 0
  simp only [twoAttempts]
  rw [serve_map', bind_map_left, fixed_bind, bind_true]
  refine le_antisymm ((avg_le_avg fun ⟨o, l⟩ hr => ?_).trans (avg_const _ 0).le) zero_le
  rcases o with _ | o
  · exact le_of_eq (PMF.pure_apply_of_ne _ _ (by simp))
  · exact ((hostP_counts C).tries hc a [] ⟨none, [(1, 0)]⟩ _ hr rfl).elim
end MoulinMajority.AllKeys.Witness
