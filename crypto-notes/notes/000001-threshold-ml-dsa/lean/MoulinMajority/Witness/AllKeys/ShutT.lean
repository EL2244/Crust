import MoulinMajority.Witness.AllKeys.Bare
import MoulinMajority.Witness.AllKeys.Shut
open Common.Hop Shared.Gauss Moulin Moulin.Proof.Box MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.AllKeys.Witness
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Shared.Gauss.Core (support_fixed leaves_any leaves_ite leaves_mono)
open Shared.Gauss.Live (mem_bind mem_pure mem_map mem_lazy)
open Moulin.Proof.Chain (table table_mem full offset mu0 gv0 coin0 tries0 tries0_y signs0 key_zero any_mem mem_sample image_zero H serve_map' noDraw_mu noDraw_forges mem_eval ring_left)
open Common (Nothing)
variable {α β : Type} {C : Caps}
attribute [local irreducible] least moved first pickOffset

def nbS (L : List Seen) : ℕ := (L.map (·.attempts.blocks.length)).sum
def nmS (L : List Seen) : ℕ := (L.map (·.attempts.mus.length)).sum
theorem sum_set_leS {f : Seen → ℕ} : ∀ {l : List Seen} {κ : ℕ} {k k' : Seen}, l[κ]? = some k → f k ≤ f k' →
    (l.map f).sum ≤ ((l.set κ k').map f).sum
  | [], _, _, _, e, _ => nomatch e
  | a :: l, 0, k, k', e, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e; subst e
    simp only [List.set_cons_zero, List.map_cons, List.sum_cons]; omega
  | a :: l, κ + 1, k, k', e, h => by
    simp only [List.getElem?_cons_succ] at e
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
    exact Nat.add_le_add_left (sum_set_leS e h) _
theorem le_sum_setS {f : Seen → ℕ} : ∀ {l : List Seen} {κ : ℕ} {k k' : Seen}, l[κ]? = some k →
    f k' ≤ ((l.set κ k').map f).sum
  | [], _, _, _, e => nomatch e
  | a :: l, 0, k, k', e => by simp only [List.set_cons_zero, List.map_cons, List.sum_cons]; omega
  | a :: l, κ + 1, k, k', e => by
    simp only [List.getElem?_cons_succ] at e
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
    exact (le_sum_setS e).trans (Nat.le_add_left _ _)
theorem sum_modify {f : Seen → ℕ} (g : Seen → Seen) (hg : ∀ a, f (g a) = f a) :
    ∀ (l : List Seen) (κ : ℕ), ((l.modify κ g).map f).sum = (l.map f).sum
  | [], κ => by simp
  | a :: l, 0 => by simp [List.modify, hg]
  | a :: l, κ + 1 => by simp [List.modify] at *; exact sum_modify g hg l κ
theorem sim_grows (r pk T) (u : IdealSigner.Use) (t : Box.Attempts) (set) :
    Leaves (fun v => ∀ x ∈ v, Grows t x.2.1) (simulate C r pk T u (t, set)) := by
  cases u with
  | block no a =>
    simp only [simulate]
    exact leaves_ite (fun _ => leaves_map _ fun _ => by rintro _ ⟨⟩; exact ⟨by simp, le_rfl⟩) fun _ => nofun
  | commit no i m W =>
    simp only [simulate]; split
    · exact leaves_ite (fun _ => leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ =>
        leaves_any _ fun _ => by rintro _ ⟨⟩; exact ⟨by simp [put_len], by simp⟩) fun _ => nofun
    · exact nofun
  | test no i c =>
    simp only [simulate]; split
    · exact leaves_map _ fun _ => by rintro _ ⟨⟩; exact ⟨by simp [put_len], le_rfl⟩
    · exact nofun
  | release no i =>
    simp only [simulate]; split
    · split_ifs
      · exact leaves_map _ fun _ => by rintro _ ⟨⟩; exact ⟨by simp [put_len], le_rfl⟩
      · exact nofun
    · exact nofun
theorem sim_block_up (r pk T no a) (t : Box.Attempts) (set) :
    Leaves (fun v => ∀ x ∈ v, 1 ≤ x.2.1.blocks.length) (simulate C r pk T (.block no a) (t, set)) := by
  simp only [simulate]
  exact leaves_ite (fun _ => leaves_map _ fun _ => by rintro _ ⟨⟩; simp) fun _ => nofun
theorem sim_next1_up (r pk T no i m W) (t : Box.Attempts) (set) :
    Leaves (fun v => ∀ x ∈ v, 1 ≤ x.2.1.mus.length) (simulate C r pk T (.commit no i m W) (t, set)) := by
  simp only [simulate]; split
  · exact leaves_ite (fun _ => leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ =>
      leaves_any _ fun _ => by rintro _ ⟨⟩; simp) fun _ => nofun
  · exact nofun
theorem hostT_grows (x : IdealSigner.Call) (st : St) :
    Leaves (fun r => nbS st.1 ≤ nbS r.2.1 ∧ nmS st.1 ≤ nmS r.2.1) (hostT C x st) := by
  rcases x with (y | rho | ⟨rid, ω⟩) | cls | ⟨κ, ⟨j, rid⟩ | (_ | j) | j | _ | u⟩
  · exact leaves_map _ fun _ => ⟨le_rfl, le_rfl⟩
  · exact fun _ => ⟨le_rfl, le_rfl⟩
  · exact fun _ => ⟨le_rfl, le_rfl⟩
  · intro v; cases v <;> simp [Leaves, nbS, nmS]
  · exact fun _ => ⟨le_rfl, le_rfl⟩
  · intro v; cases v with
    | none => exact ⟨le_rfl, le_rfl⟩
    | some ω => exact ⟨(sum_modify (f := fun k => k.attempts.blocks.length) (fun x => { x with rho := rhoOf ω }) (fun _ => rfl) st.1 κ).ge,
        (sum_modify (f := fun k => k.attempts.mus.length) (fun x => { x with rho := rhoOf ω }) (fun _ => rfl) st.1 κ).ge⟩
  · exact fun _ => ⟨le_rfl, le_rfl⟩
  · exact fun _ => ⟨le_rfl, le_rfl⟩
  · intro v
    dsimp only
    split
    · next b Tz k e =>
      split_ifs
      · exact fun _ => ⟨sum_set_leS e le_rfl, sum_set_leS e le_rfl⟩
      · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨le_rfl, le_rfl⟩
  · simp only [hostT, toBare]
    split
    · next cls rho pk T t e =>
      split_ifs
      · exact leaves_bind (Core.leaves_via _ (sim_grows _ _ _ u t _)) fun
          | none, _ => ⟨le_rfl, le_rfl⟩
          | some x, g => ⟨sum_set_leS e (g x rfl).1, sum_set_leS e (g x rfl).2⟩
      · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨le_rfl, le_rfl⟩
theorem hostT_block_up (κ no a) (st : St) :
    Leaves (fun r => r.1.isSome → 1 ≤ nbS r.2.1) (hostT C (.under κ (.use (.block no a))) st) := by
  simp only [hostT, toBare]; split
  · next cls rho pk T t e =>
    split_ifs
    · exact leaves_bind (Core.leaves_via _ (sim_block_up _ _ _ no a t _)) fun
        | none, _ => fun e => nomatch e
        | some x, g => fun _ => (g x rfl).trans (le_sum_setS (f := fun k => k.attempts.blocks.length) (k' := ⟨cls, rho, some (pk, T), x.2.1⟩) e)
    · exact fun e => nomatch e
  · exact fun e => nomatch e
theorem hostT_next1_up (κ no i m W) (st : St) :
    Leaves (fun r => r.1.isSome → 1 ≤ nmS r.2.1) (hostT C (.under κ (.use (.commit no i m W))) st) := by
  simp only [hostT, toBare]; split
  · next cls rho pk T t e =>
    split_ifs
    · exact leaves_bind (Core.leaves_via _ (sim_next1_up _ _ _ no i m W t _)) fun
        | none, _ => fun e => nomatch e
        | some x, g => fun _ => (g x rfl).trans (le_sum_setS (f := fun k => k.attempts.mus.length) (k' := ⟨cls, rho, some (pk, T), x.2.1⟩) e)
    · exact fun e => nomatch e
  · exact fun e => nomatch e
theorem hostT_block_none (κ no a) (st : St) (h : C.blocks ≤ nbS st.1) :
    Leaves (fun r => r.1 = none) (hostT C (.under κ (.use (.block no a))) st) := by
  simp only [hostT, toBare]; split
  · rw [if_neg (by show ¬ (((st.1.map Seen.attempts).map (·.blocks.length)).sum < C.blocks); rw [List.map_map]; exact Nat.not_lt.2 h)]
    exact rfl
  · exact rfl
theorem hostT_next1_none (κ no i m W) (st : St) (h : C.opens ≤ nmS st.1) :
    Leaves (fun r => r.1 = none) (hostT C (.under κ (.use (.commit no i m W))) st) := by
  simp only [hostT, toBare]; split
  · rw [if_neg (by show ¬ (((st.1.map Seen.attempts).map (·.mus.length)).sum < C.opens); rw [List.map_map]; exact Nat.not_lt.2 h)]
    exact rfl
  · exact rfl

def hT' (C : Caps) (x : IdealSigner.Call) (s : St) : Prog IdealSigner.Call IdealSigner.Call.Reply (x.Reply × St) := (hostT C x s).via flat
def NH (C : Caps) : (x : IdealSigner.Call) → St × List KeyState → Box.X (x.Reply × St × List KeyState) := Law.nest (hT' C) (box (bare C))
theorem nh_leaves {x : IdealSigner.Call} {s : St × List KeyState} {P : x.Reply × St → Prop} (h : Leaves P (hostT C x s.1)) :
    Leaves (fun r => P (r.1, r.2.1)) (NH C x s) :=
  leaves_bind (leaves_serve (Core.leaves_via flat h) _ _) fun _ u => u
theorem NH_counts : Counts C (NH C) (fun s => nbS s.1.1) (fun s => nmS s.1.1) where
  grow x s := nh_leaves (hostT_grows x s.1)
  bup κ no a s := nh_leaves (hostT_block_up κ no a s.1)
  mup κ no i m W s := nh_leaves (hostT_next1_up κ no i m W s.1)
  bnone κ no a s h := nh_leaves (hostT_block_none κ no a s.1 h)
  mnone κ no i m W s h := nh_leaves (hostT_next1_none κ no i m W s.1 h)
theorem serve_flat (p : Prog IdealSigner.Call IdealSigner.Call.Reply α) (s : St) : (p.serve (hostT C) s).via flat = p.serve (hT' C) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    show ((hostT C x s).bind fun r => (k r.1).serve (hostT C) r.2).via flat = (hT' C x s).bind fun r => (k r.1).serve (hT' C) r.2
    rw [via_bind']; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem out_none (hc : C.blocks = 1 ∨ C.opens = 1) (a : Both Fp) (g : (z : Box.Ora) → z.Ans) {o : Box.Output} {l : List KeyState}
    (hr : (o, l) ∈ (fixed g (((toBare C).run (twoAttempts a) ()).serve (box (bare C)) [])).support) : o = ⟨none, []⟩ := by
  let q : OptionT (Prog IdealSigner.Call IdealSigner.Call.Reply) Box.Output := do oneAttempt .c32 0 a; oneAttempt .c128 1 a; pure ⟨none, [(1, 0)]⟩
  let f : Option Box.Output → Box.Output := (·.getD ⟨none, []⟩)
  change (o, l) ∈ (fixed g ((aside (fun e : Empty => e.elim)
    (((f <$> q.run).serve (hostT C) ([], fun _ => none) >>= fun r => .ret r.1 : Prog (IdealSigner.Call ⊕ Empty) (Two IdealSigner.Call.Reply Nothing) Box.Output))).serve
    (box (bare C)) [])).support at hr
  rw [aside_flat] at hr
  change (o, l) ∈ (fixed g (((((f <$> q.run).serve (hostT C) ([], fun _ => none)).bind fun r => .ret r.1).via flat).serve
    (box (bare C)) [])).support at hr
  rw [via_bind', Law.serve_bind] at hr
  obtain ⟨r1, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 ((Live.fixed_bind g ..).symm.trans rfl ▸ hr)
  have e2 : (o, l) = (r1.1.1, r1.2) := (PMF.mem_support_pure_iff ..).1 h2
  rw [serve_flat, serve_map', serve_map', fixed_map] at h1
  obtain ⟨r2, h3, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
  have h4 : ((r2.1.1, r2.1.2, r2.2)) ∈ (fixed g (q.run.serve (NH C) (([], fun _ => none), []))).support := by
    rw [NH, Law.serve_serve]; exact Live.mem_map _ h3
  cases e : r2.1.1 with
  | none =>
    have h5 : o = f r2.1.1 := congrArg Prod.fst e2
    rw [h5, e]; rfl
  | some v => exact (NH_counts.tries hc a _ ⟨none, [(1, 0)]⟩ _ h4 (by simp [e])).elim
theorem forge_zero (hc : C.blocks = 1 ∨ C.opens = 1) (a : Both Fp) : forging C ((toBare C).run (twoAttempts a)) = 0 := by
  unfold forging
  rw [signs_on, chance_on, ENNReal.toReal_eq_zero_iff]
  refine .inl (le_antisymm ((lazy_le _ _ (pure false) (pure false) 0 0 fun g => ?_).trans (by simp [lazy_pure])) zero_le)
  refine le_trans (le_of_eq ?_) zero_le
  change fixed g (((toBare C).run (twoAttempts a) ()).serve (box (bare C)) [] >>= fun r => verdict r.1 r.2) true = 0
  rw [fixed_bind, bind_true]
  refine le_antisymm ((avg_le_avg fun ⟨o, l⟩ hr => ?_).trans (avg_const _ 0).le) zero_le
  obtain rfl := out_none hc a g hr
  exact le_of_eq (PMF.pure_apply_of_ne _ _ (by simp))
end MoulinMajority.AllKeys.Witness
