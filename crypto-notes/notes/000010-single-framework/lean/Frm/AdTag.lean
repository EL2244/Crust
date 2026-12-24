import Frm.AdPadMain
import Frm.AdMvKey
namespace Frm.Ad.Pad
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
open Frm.Ad.Sum (Par Done)
open Frm.Ad.Mv (E_plus)

section
variable {σ Q D Ix T α : Type} [DecidableEq Ix] {u : List T} {ε : Rat}
/-- A test of a hidden entry of a table drawn at first use may be refused unread, at the cost ε of a guess. -/
theorem hidden_le (hu : u ≠ []) (hε : ∀ t, (unif u).E (fun v => ind (decide (v = t))) ≤ ε) (imp imp' : σ → Q → Prog Ix T (D × σ))
    (Hid : σ → Ix → Prop) (pot : σ → Rat) (pn : ∀ s, 0 ≤ pot s)
    (step : ∀ s q, (imp' s q = imp s q ∧ ∀ τ r, ((imp s q).run (lazy u) τ).Supp r →
        pot r.1.2 ≤ pot s ∧ ∀ x, Hid r.1.2 x → Hid s x ∧ look r.2 x = look τ x) ∨
      ∃ x t a a', Hid s x ∧ imp s q = .ask x (fun v => .ret (if v = t then a' else a)) ∧ imp' s q = .ret a ∧ pot a.2 + ε ≤ pot s ∧
        ∀ y, Hid a.2 y → Hid s y)
    (W : Prog Q D α) {g : α → Rat} (hg : Test g) : ∀ s τ, (∀ x, Hid s x → look τ x = none) →
      (W.run (wrap imp (lazy u)) (s, τ)).E (fun r => g r.1) ≤ (W.run (wrap imp' (lazy u)) (s, τ)).E (fun r => g r.1) + pot s := by
  induction W with
  | ret x => intro s τ _; simp only [E_ret]; have := pn s; grind
  | coin d k ih =>
    intro s τ h; simp only [E_coin]
    exact Rat.le_trans (E_mono _ fun b => ih b s τ h) (E_plus _ (pn s) fun _ _ => Rat.le_refl)
  | ask q k ih =>
    intro s τ h
    rw [E_ask, E_ask, E_wrap, E_wrap]
    rcases step s q with ⟨e, a⟩ | ⟨x, t, a, a', hx, e, e', p, m⟩
    · rw [e]
      exact Rat.le_trans (E_mono_supp fun r hr => ih _ _ _ fun x y => ((a τ r hr).2 x y).2.trans (h x ((a τ r hr).2 x y).1))
        (E_plus _ (pn s) fun r hr => (a τ r hr).1)
    · let V := fun τ => ((k a.1).run (wrap imp (lazy u)) (a.2, τ)).E fun r => g r.1
      have via : ∀ τ, V τ = (((k a.1).via imp a.2).run (lazy u) τ).E fun r => g r.1.1 := fun τ =>
        (E_run_via imp (lazy u) (k a.1) a.2 τ fun r => g r.1).symm
      have pre : (unif u).E (fun v => V ((x, v) :: τ)) = V τ := by
        simp only [via]
        exact ((run_lazy_presample hu _ τ x fun r : α × σ => g r.1).trans (E_lazy_none (h x hx) _)).symm
      have i := ih a.1 a.2 τ fun y z => h y (m y z)
      rw [e, e', E_ask, E_ret, E_lazy_none (h x hx)]
      have b : (unif u).E (fun v => ((Prog.ret (if v = t then a' else a)).run (lazy u) ((x, v) :: τ)).E fun r =>
          ((k r.1.1).run (wrap imp (lazy u)) (r.1.2, r.2)).E fun r => g r.1) ≤ (unif u).E fun v => V ((x, v) :: τ) + ind (decide (v = t)) :=
        E_mono _ fun v => by
          rw [E_ret]
          have n : 0 ≤ V ((x, v) :: τ) := E_nonneg _ fun r => (hg r.1).1
          by_cases c : v = t
          · have : ((k a'.1).run (wrap imp (lazy u)) (a'.2, (x, v) :: τ)).E (fun r => g r.1) ≤ 1 :=
              E_le_const _ (by decide) fun r _ => (hg r.1).2
            simp only [c, if_true, decide_true, ind_true] at this n ⊢; grind
          · simp only [c, if_false, decide_false, ind_false, Rat.add_zero]; exact Rat.le_refl
      rw [E_add, pre] at b
      have := hε t
      dsimp only [V] at b i ⊢
      grind
end

variable {Pt L N X O H B A C T : Type} [IntModule N] [IntModule X] [IntModule O]
/-- Sender, receiver and label of a tag. -/
abbrev Ix (Pt L : Type) := Pt × Pt × L
/-- Read a tag, or hand a value to the receiver as the tag. -/
inductive GA (Pt L T : Type) | read (x : Ix Pt L) | hand (x : Ix Pt L) (t : T)
/-- The sender has asked and so sent its tag, or one of the two holders is corrupted. -/
def Shown (c : List Pt) (K : List (Pt × L)) (x : Ix Pt L) : Prop := x.1 ∈ c ∨ x.2.1 ∈ c ∨ (x.1, x.2.2) ∈ K
/-- The state lists the tags that were accepted and counts the tests, at most e. With strict a tag that was not shown is refused
(a device of the proof). -/
noncomputable def tagP (e : Nat) (strict : Prop) (c : List Pt) (K : List (Pt × L)) (t : List (Ix Pt L) × Nat) :
    GA Pt L T → Prog (Ix Pt L) T ((Option T ⊕ Bool) × (List (Ix Pt L) × Nat))
  | .read x => if Shown c K x then .ask x fun v => .ret (.inl (some v), t) else .ret (.inl none, t)
  | .hand x y => if t.2 < e then (if strict ∧ ¬ Shown c K x then .ret (.inr false, (t.1, t.2 + 1)) else
      .ask x fun v => .ret (if v = y then (.inr true, (x :: t.1, t.2 + 1)) else (.inr false, (t.1, t.2 + 1)))) else .ret (.inr false, t)
abbrev TT (Pt L T : Type) := (List (Ix Pt L) × Nat) × Table (Ix Pt L) T

variable (u : List T) (e : Nat) (pass : List (Ix Pt L) → A → Prop) (no : C)
/-- **Dealt tags.** One tag, uniform on u, for each sender, receiver and label. A call of Z is passed on if the accepted tags allow it. -/
@[reducible] noncomputable def tags (strict : Prop) (Z : Host Pt L X H B A C) : Host Pt L X H B (GA Pt L T ⊕ A) ((Option T ⊕ Bool) ⊕ C) where
  σ := TT Pt L T × Z.σ
  init := Z.init.map fun s => ((([], 0), []), s)
  hon c s q := (Z.hon c s.2 q).map fun r => (r.1, (s.1, r.2))
  adv c s q := match q with
    | .inl x => (wrap (tagP e strict c (Z.log s.2)) (lazy u) s.1 x).map fun r => (.inl r.1, (r.2, s.2))
    | .inr a => if pass s.1.1.1 a then (Z.adv c s.2 a).map fun r => (.inr r.1, (s.1, r.2)) else .pure (.inr no, s)
  val s := Z.val s.2
  log s := Z.log s.2
  keepH c s q r h := by obtain ⟨y, hy, rfl⟩ := supp_map h; exact Z.keepH _ _ _ _ hy
  keepA c s q r h := by
    cases q with
    | inl x => obtain ⟨y, _, rfl⟩ := supp_map h; exact ⟨rfl, fun _ a => a⟩
    | inr a =>
      dsimp only at h; split at h
      · obtain ⟨y, hy, rfl⟩ := supp_map h; exact Z.keepA _ _ _ _ hy
      · cases supp_pure h; exact ⟨rfl, fun _ a => a⟩
/-- **The simulator** holds the tags. It reads the corrupt set and the log. -/
@[reducible] noncomputable def tagSim (O : Type) : Simu ((Sum.IA L ⊕ (GA Pt L T ⊕ A)) ⊕ Unit) ((Sum.IC Pt L O ⊕ ((Option T ⊕ Bool) ⊕ C)) ⊕ List Pt)
    ((Sum.IA L ⊕ A) ⊕ Unit) ((Sum.IC Pt L O ⊕ C) ⊕ List Pt) :=
  ⟨TT Pt L T, (([], 0), []), fun t q => match q with
    | .inl (.inl i) => .ask (.inl (.inl i)) fun b => match b with | .inl (.inl y) => .ret (.inl (.inl y), t) | _ => Prog.fail
    | .inl (.inr (.inl x)) => .ask (.inr ()) fun a => .ask (.inl (.inl .log)) fun b => match a, b with
      | .inr c, .inl (.inl (.log K)) => .coin (wrap (tagP e True c K) (lazy u) t x) fun r => .ret (.inl (.inr (.inl r.1)), r.2)
      | _, _ => Prog.fail
    | .inl (.inr (.inr a)) => if pass t.1.1 a then .ask (.inl (.inr a)) fun b => match b with
        | .inl (.inr y) => .ret (.inl (.inr (.inr y)), t) | _ => Prog.fail
      else .ret (.inl (.inr (.inr no)), t)
    | .inr _ => .ask (.inr ()) fun a => match a with | .inr c => .ret (.inr c, t) | _ => Prog.fail⟩

variable (P : Par Pt L N X O) (fit : List Pt → Prop) (Z : Host Pt L X H B A C)
theorem Shown.mono {c c' : List Pt} {K K' : List (Pt × L)} {x} (h : Shown c K x) (a : c ⊆ c') (b : K ⊆ K') : Shown c' K' x :=
  h.imp (a ·) (Or.imp (a ·) (b ·))
noncomputable def imp (strict : Prop) (s : List Pt × (List (Ix Pt L) × Nat) × Z.σ) :
    (H ⊕ Pt) ⊕ ((Sum.IA L ⊕ (GA Pt L T ⊕ A)) ⊕ Unit) → Prog (Ix Pt L) T
      (((B ⊕ Unit) ⊕ ((Sum.IC Pt L O ⊕ ((Option T ⊕ Bool) ⊕ C)) ⊕ List Pt)) × (List Pt × (List (Ix Pt L) × Nat) × Z.σ))
  | .inl (.inl h) => .coin (Z.hon s.1 s.2.2 h) fun r => .ret (.inl (.inl r.1), (s.1, s.2.1, r.2))
  | .inl (.inr i) => if fit (i :: s.1) then .ret (.inl (.inr ()), (i :: s.1, s.2)) else .coin (.zero : Dist Empty) Empty.elim
  | .inr (.inl (.inl .log)) => .ret (.inr (.inl (.inl (.log (Z.log s.2.2)))), s)
  | .inr (.inl (.inl (.look l))) => .ret (.inr (.inl (.inl (.val (if Done P s.1 (Z.log s.2.2) l then some (P.φ l (Z.val s.2.2)) else none)))), s)
  | .inr (.inl (.inr (.inl x))) => (tagP e strict s.1 (Z.log s.2.2) s.2.1 x).map fun r => (.inr (.inl (.inr (.inl r.1))), (s.1, r.2, s.2.2))
  | .inr (.inl (.inr (.inr a))) => if pass s.2.1.1 a then .coin (Z.adv s.1 s.2.2 a) fun r => .ret (.inr (.inl (.inr (.inr r.1))), (s.1, s.2.1, r.2))
      else .ret (.inr (.inl (.inr (.inr no))), s)
  | .inr (.inr _) => .ret (.inr (.inr s.1), s)
theorem out_imp (strict : Prop) {α : Type} (W) (g : α → Rat) : (Prog.out W (sums P fit (tags u e pass no strict Z)).sys).E g =
    Z.init.E fun s => (W.run (wrap (imp e pass no P fit Z strict) (lazy u)) (([], ([], 0), s), [])).E fun r => g r.1 := by
  rw [Comp.E_out]
  refine (E_map _ _ _).trans ((E_map _ _ _).trans (E_congr _ fun s => ?_))
  refine Prog.run_map (st := wrap (imp e pass no P fit Z strict) (lazy u)) (st' := (sums P fit (tags u e pass no strict Z)).sys.step)
    (fun s => (s.1.1, (s.1.2.1, s.2), s.1.2.2)) (fun ⟨⟨c, t, s⟩, τ⟩ q G => ?_) W (([], ([], 0), s), []) _
  rw [E_wrap]
  rcases q with (q | i) | (((_ | l) | x | a) | _) <;> simp only [imp]
  · refine (E_map _ _ _).trans ?_; simp only [sums, Fam.dyn, E_map, E_coin, E_ret]
  · refine (E_map _ _ _).trans ?_
    by_cases f : fit (i :: c) <;> simp only [Fam.dyn, sums, f, if_true, if_false, E_pure, E_ret, E_coin, E_zero_dist]
  · refine (E_map _ _ _).trans ?_; simp only [sums, Fam.dyn, E_map, E_pure, E_ret]
  · refine (E_map _ _ _).trans ?_; simp only [sums, Fam.dyn, E_map, E_pure, E_ret]
  · refine (E_map _ _ _).trans ?_; simp only [sums, Fam.dyn, E_map, E_wrap, E_run_map]
  · refine (E_map _ _ _).trans ?_
    by_cases f : pass t.1 a <;> simp only [sums, Fam.dyn, f, if_true, if_false, E_pure, E_ret, E_coin, E_map]
  · refine (E_map _ _ _).trans ?_; simp only [sums, Fam.dyn, E_map, E_pure, E_ret]
theorem tags_strict {ε : Rat} (hu : u ≠ []) (h0 : 0 ≤ ε) (hε : ∀ t, (unif u).E (fun v => ind (decide (v = t))) ≤ ε) :
    Le (e * ε) (sums P fit (tags u e pass no False Z)) (sums P fit (tags u e pass no True Z)) := fun β W g hg => by
  have pn : ∀ k : Nat, 0 ≤ ((e - k : Nat) : Rat) * ε := fun _ => Rat.mul_nonneg Rat.natCast_nonneg h0
  have up : ∀ k : Nat, ((e - (k + 1) : Nat) : Rat) * ε ≤ ((e - k : Nat) : Rat) * ε := fun k => Mv.pot_le e h0 (Nat.le_succ k)
  rw [out_imp u e pass no P fit Z False, out_imp u e pass no P fit Z True]
  refine Rat.le_trans (E_mono _ fun s => ?_) (E_plus (p := fun _ => e * ε) _ (pn 0) fun _ _ => Rat.le_refl)
  refine hidden_le hu hε (imp e pass no P fit Z False) (imp e pass no P fit Z True) (fun s x => ¬ Shown s.1 (Z.log s.2.2) x) (fun s => ((e - s.2.1.2 : Nat) : Rat) * ε) (fun _ => pn _)
    (fun ⟨c, t, s⟩ q => ?_) W hg ([], ([], 0), s) [] fun _ _ => rfl
  have lz : ∀ {τ : Table (Ix Pt L) T} {x r}, (lazy u τ x).Supp r → Shown c (Z.log s) x → ∀ y, ¬ Shown c (Z.log s) y →
      look r.2 y = look τ y := fun {τ x r} h a y b => by
    unfold lazy at h; split at h
    · cases supp_pure h; rfl
    · obtain ⟨_, _, rfl⟩ := supp_map h
      exact if_neg fun e : x = y => b (e ▸ a)
  rcases q with (q | i) | (((_ | l) | (x | ⟨x, y⟩) | a) | _)
  · refine .inl ⟨rfl, fun τ r h => ?_⟩
    obtain ⟨z, hz, h⟩ := supp_bind h; cases supp_pure h
    exact ⟨Rat.le_refl, fun x n => ⟨fun a => n (a.mono (fun _ a => a) (Z.keepH _ _ _ _ hz).2), rfl⟩⟩
  · refine .inl ⟨rfl, fun τ r h => ?_⟩
    simp only [imp] at h; split at h
    · cases supp_pure h; exact ⟨Rat.le_refl, fun x n => ⟨fun a => n (a.mono (fun _ a => List.mem_cons_of_mem _ a) fun _ a => a), rfl⟩⟩
    · obtain ⟨z, _⟩ := supp_bind h; exact z.elim
  · exact .inl ⟨rfl, fun τ r h => by cases supp_pure h; exact ⟨Rat.le_refl, fun _ n => ⟨n, rfl⟩⟩⟩
  · exact .inl ⟨rfl, fun τ r h => by cases supp_pure h; exact ⟨Rat.le_refl, fun _ n => ⟨n, rfl⟩⟩⟩
  · refine .inl ⟨rfl, fun τ r h => ?_⟩
    simp only [imp, tagP] at h; split at h
    · next a => obtain ⟨z, hz, h⟩ := supp_bind h; cases supp_pure h; exact ⟨Rat.le_refl, fun y n => ⟨n, lz hz a y n⟩⟩
    · cases supp_pure h; exact ⟨Rat.le_refl, fun _ n => ⟨n, rfl⟩⟩
  · by_cases lt : t.2 < e
    · by_cases a : Shown c (Z.log s) x
      · refine .inl ⟨by simp only [imp, tagP, a, not_true_eq_false, and_false], fun τ r h => ?_⟩
        simp only [imp, tagP, lt, if_true, false_and, if_false] at h
        obtain ⟨z, hz, h⟩ := supp_bind h; cases supp_pure h
        exact ⟨by dsimp only; split <;> exact up _, fun y n => ⟨n, lz hz a y n⟩⟩
      · refine .inr ⟨x, y, (.inr (.inl (.inr (.inl (.inr false)))), (c, (t.1, t.2 + 1), s)),
          (.inr (.inl (.inr (.inl (.inr true)))), (c, (x :: t.1, t.2 + 1), s)), a, ?_, ?_, ?_, fun _ n => n⟩
        · simp only [imp, tagP, lt, if_true, false_and, if_false, Prog.map, Prog.bind]
          exact congrArg _ (funext fun v => by split <;> rfl)
        · simp only [imp, tagP, lt, a, if_true, not_false_eq_true, and_self, Prog.map, Prog.bind]
        · dsimp only; rw [show e - t.2 = e - (t.2 + 1) + 1 by omega, Rat.natCast_add]; grind
    · refine .inl ⟨by simp only [imp, tagP, lt, if_false], fun τ r h => ?_⟩
      simp only [imp, tagP, lt, if_false] at h
      cases supp_pure h; exact ⟨Rat.le_refl, fun _ n => ⟨n, rfl⟩⟩
  · refine .inl ⟨rfl, fun τ r h => ?_⟩
    simp only [imp] at h; split at h
    · obtain ⟨z, hz, h⟩ := supp_bind h; cases supp_pure h
      exact ⟨Rat.le_refl, fun x n => ⟨fun a => n (a.mono (fun _ a => a) (Z.keepA _ _ _ _ hz).2), rfl⟩⟩
    · cases supp_pure h; exact ⟨Rat.le_refl, fun _ n => ⟨n, rfl⟩⟩
  · exact .inl ⟨rfl, fun τ r h => by cases supp_pure h; exact ⟨Rat.le_refl, fun _ n => ⟨n, rfl⟩⟩⟩

/-- **Dealt tags stand in for the test that the senders have asked**, with error ε for each of e tests: if Z and its variant with the
calls ad agree wherever accepted tags that were all shown allow the call. -/
theorem tags_realize {ε : Rat} (hu : u ≠ []) (h0 : 0 ≤ ε) (hε : ∀ t, (unif u).E (fun v => ind (decide (v = t))) ≤ ε)
    (ad : List Pt → Step Z.σ A C) (hk) (same : ∀ c s got a, (∀ x ∈ got, Shown c (Z.log s) x) → pass got a → ad c s a = Z.adv c s a) :
    Realizes (e * ε) (sums P fit (tags u e pass no False { Z with adv := ad, keepA := hk })) (tagSim u e pass no O) (sums P fit Z) := by
  refine (tags_strict u e pass no P fit _ hu h0 hε).trans0 (Le.of_sim
    (fun (s : List Pt × TT Pt L T × Z.σ) (t : TT Pt L T × List Pt × Z.σ) => t = (s.2.1, s.1, s.2.2) ∧ ∀ x ∈ s.2.1.1.1, Shown s.1 (Z.log s.2.2) x)
    (fun (f : List Pt × TT Pt L T × Z.σ → Rat) (f' : TT Pt L T × List Pt × Z.σ → Rat) h _ => ?_)
    (fun ⟨c, t, s⟩ _ q ⟨x, i⟩ (f : _ × List Pt × TT Pt L T × Z.σ → Rat) (f' : _ × TT Pt L T × List Pt × Z.σ → Rat) k _ => ?_)
    fun ⟨c, t, s⟩ _ q ⟨x, i⟩ (f : _ × List Pt × TT Pt L T × Z.σ → Rat) (f' : _ × TT Pt L T × List Pt × Z.σ → Rat) k _ => ?_)
  · refine Rat.le_trans (le_of_eq' ((E_map _ _ _).trans (E_map _ _ _))) (Rat.le_trans ?_ (le_of_eq' ((E_map _ _ _).trans (E_map _ _ _)).symm))
    exact E_mono _ fun _ => h _ _ ⟨rfl, fun _ a => nomatch a⟩
  · subst x
    cases q with
    | inl q =>
      refine Rat.le_trans ?_ (le_of_eq' (E_map _ _ _).symm)
      simp only [sums, Fam.dyn, E_map]
      exact E_mono_supp fun r hr => k _ _ _ ⟨rfl, fun x a => (i x a).mono (fun _ a => a) (Z.keepH _ _ _ _ hr).2⟩
    | inr j =>
      refine Rat.le_trans ?_ (le_of_eq' (E_map _ _ _).symm)
      by_cases a : fit (j :: c) <;> simp only [Fam.dyn, sums, a, if_true, if_false, E_pure, E_zero_dist]
      · exact k _ _ _ ⟨rfl, fun x a => (i x a).mono (fun _ a => List.mem_cons_of_mem _ a) fun _ a => a⟩
      · exact Rat.le_refl
  · subst x
    show (lo P fit (tags u e pass no True { Z with adv := ad, keepA := hk }) (c, t, s) q).E f ≤
      (wrap (tagSim u e pass no O).step (lo P fit Z) (t, (c, s)) q).E f'
    rw [E_wrap]
    rcases q with ((_ | l) | x | a) | _
    · simp only [lo_log, tagSim, E_ask, E_ret]; exact k _ _ _ ⟨rfl, i⟩
    · simp only [lo_look, tagSim, E_ask, E_ret]; exact k _ _ _ ⟨rfl, i⟩
    · simp only [lo_src, lo_log, lo_who, tagSim, E_ask, E_ret, E_coin]
      refine Rat.le_trans (le_of_eq' (E_map _ _ _)) (E_mono_supp fun r hr => k _ _ _ ⟨rfl, ?_⟩)
      obtain ⟨z, hz, rfl⟩ := supp_map hr
      cases x <;> simp only [tagP, true_and] at hz <;> repeat' split at hz
      · obtain ⟨_, _, h⟩ := supp_bind hz; cases supp_pure h; exact i
      · cases supp_pure hz; exact i
      · cases supp_pure hz; exact i
      · next n =>
        obtain ⟨_, _, h⟩ := supp_bind hz; cases supp_pure h
        dsimp only; split
        · exact fun y a => (List.mem_cons.1 a).elim (fun e => e ▸ Classical.not_not.1 n) (i y)
        · exact i
      · cases supp_pure hz; exact i
    · rw [lo_src]
      by_cases p : pass t.1.1 a
      · simp only [tags, tagSim, p, if_true, E_ask, lo_src, E_ret, E_map, same c s _ a i p]
        exact E_mono_supp fun r hr => k _ _ _ ⟨rfl, fun x a => (i x a).mono (fun _ a => a) (Z.keepA _ _ _ _ hr).2⟩
      · simp only [tags, tagSim, p, if_false, E_pure, E_ret]; exact k _ _ _ ⟨rfl, i⟩
    · exact Rat.le_trans (le_of_eq' (lo_who P fit _ _ _)) (by simp only [lo_who, tagSim, E_ask, E_ret]; exact k _ _ _ ⟨rfl, i⟩)
end Frm.Ad.Pad
