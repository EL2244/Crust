import Model.AC.Game
import Model.SK.TabE
import Model.PB.Supp
/-! The calls that the layer of labels makes, and what it keeps. -/
namespace E2E.AC
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AK E2E.SB E2E.SK E2E.SK.N E2E.SC
variable {K : Kem1} {α β : Type}

/-- All calls have P and all results have p. -/
def Wk (P : BQX K → Prop) (p : α → Prop) : XP K α → Prop
  | .ret x => p x
  | .ask q k => P q ∧ ∀ a, Wk P p (k a)
  | .coin _ k => ∀ b, Wk P p (k b)
def isDer (b : Prop) : KN K → Prop | .der .. => b | _ => False
/-- A draw under this name is that of a party in F. -/
def Ex (F : List Party) (n : KN K) : Prop := ∀ q c, n = .der (.hedge q) c → q ∈ F
/-- With b false, only the list of corrupted parties is read. -/
structure LB (b : Prop) (F : List Party) (s : LSt K) : Prop where
  corrupted : s.n.corrupted = F
  made : ∀ e ∈ s.mk', ¬ isDer b e.2
  memo : ∀ e ∈ s.memo, ¬ isDer b e.2.2
  encs : ∀ e ∈ s.n.encs, ¬ isDer b e.2.2
  lab : ∀ e ∈ s.n.lab, b → Ex F e.1
theorem lb_any (s : LSt K) : LB False s.n.corrupted s :=
  have a : ∀ n : KN K, ¬ isDer False n := fun n => by cases n <;> exact id
  ⟨rfl, fun _ _ => a _, fun _ _ => a _, fun _ _ => a _, fun _ _ => nofun⟩
abbrev LI (F : List Party) (s : LSt K) : Prop := LB True F s
def nonX : BQX K → Nat | .q x => x.isNon | _ => 0
def nonA : BQA K → Nat | .q x => x.isNon | .adv (.key _ (.nonce ..)) => 1 | _ => 0
def corruptedA (F : List Party) : BQA K → List Party | .corruption p => p :: F | _ => F
section
variable {P : BQX K → Prop} {p : α → Prop} {F : List Party} {s : LSt K} {b : Prop}
theorem wk_fail : Wk P p Prog.fail := fun b => b.elim
theorem wk_ret {x} (h : p x) : Wk P p (.ret x) := h
theorem Wk.bind {p' : β → Prop} {T : XP K α} {f : α → XP K β} (h : Wk P p T) (hf : ∀ x, p x → Wk P p' (f x)) : Wk P p' (T.bind f) := by
  induction T with
  | ret x => exact hf x h
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem Wk.run {σ : Type} {st : Step σ (BQX K) (BAX K)} {I : σ → Prop} (hI : ∀ u q r, P q → I u → (st u q).Supp r → I r.2) {T : XP K α}
    (h : Wk P p T) {u r} (i : I u) (hr : (T.run st u).Supp r) : p r.1 ∧ I r.2 := by
  induction T generalizing u with
  | ret x => cases supp_pure hr; exact ⟨h, i⟩
  | ask q k ih => obtain ⟨a, ha, hr⟩ := supp_bind hr; exact ih a.1 (h.2 _) (hI _ _ _ h.1 i ha) hr
  | coin d k ih => obtain ⟨a, _, hr⟩ := supp_bind hr; exact ih a (h a) i hr
theorem wk_low {q f} (a : P q) (h : ∀ x, Wk P p (f x)) : Wk P p (AK.low q f) := ⟨a, fun y => by cases y <;> first | exact h _ | exact wk_fail⟩
theorem wk_lowH {q f} (a : P q) (h : ∀ x, Wk P p (f x)) : Wk P p (lowH q f) := wk_low a fun y => by cases y <;> first | exact h _ | exact wk_fail
theorem wk_lowB {q f} (a : P (.q q)) (h : ∀ x, Wk P p (f x)) : Wk P p (lowB q f) := wk_low a fun y => by cases y <;> first | exact h _ | exact wk_fail
theorem wk_named {f} (a : P .trees) (h : ∀ x, Wk P p (f x)) : Wk P p (named s f) := ⟨a, fun y => by cases y <;> first | exact h _ | exact wk_fail⟩
theorem wk_send (a : ∀ e : Await, P (.q e.call)) {f} (h : Wk P p f) : ∀ l, Wk P p (sendL l f)
  | [] => h
  | e :: l => wk_lowB (a e) fun _ => wk_send a h l
variable (I : LB b F s)
include I
theorem wk_own {j f} (h : ∀ t x, LB b F t → Wk P p (f t x)) : Wk P p (own s j f) := fun _ => h _ _ ⟨I.1, I.2, I.3, I.4, I.5⟩
theorem wk_half {u c f} (h : ∀ t x, LB b F t → Wk P p (f t x)) : Wk P p (halfL s u c f) := by
  unfold halfL; split
  · exact h _ _ ⟨I.1, I.2, I.3, I.4, I.5⟩
  · exact wk_own I fun _ _ a => h _ _ a
theorem wk_ownAll {l f} (h : ∀ t x, LB b F t → Wk P p (f t x)) : Wk P p (ownAll l s f) := by
  induction l generalizing s f with
  | nil => exact h _ _ I
  | cons j l ih => exact wk_own I fun _ _ a => ih a fun _ _ y => h _ _ y
theorem wk_label {l f} (h : ∀ t, LB b F t → Wk P p (f t)) : Wk P p (labelL l s f) := by
  induction l generalizing s with
  | nil => exact h _ I
  | cons n l ih =>
    rw [labelL]; split
    · next c =>
      refine wk_ownAll I fun _ _ a => ih ⟨a.1, a.2, a.3, a.4, fun e m => (List.mem_cons.1 m).elim (fun z _ q d y => ?_) (a.5 e)⟩
      subst z; have y : n = _ := y; subst y
      exact I.corrupted ▸ c.1
    · exact ih I
theorem LB.set {h n} (a : ¬ isDer b n) : LB b F { s with mk' := (h, n) :: s.mk' } :=
  ⟨I.1, fun e m => (List.mem_cons.1 m).elim (fun z => z ▸ a) (I.2 e), I.3, I.4, I.5⟩
theorem LB.fin {k h n} (a : ¬ isDer b n) : LB b F { s with memo := (k, h, n) :: s.memo, mk' := (h, n) :: s.mk' } :=
  ⟨I.1, (I.set a).2, fun e m => (List.mem_cons.1 m).elim (fun z => z ▸ a) (I.3 e), I.4, I.5⟩
theorem boxL_wk (q : BQA K) : Wk (nonX · ≤ nonA q) (fun r => LB b (corruptedA F q) r.2) (boxL s q) := by
  have z : ∀ {n : Nat}, 0 ≤ n := Nat.zero_le _
  have pad : ∀ {c : Call K} (t : LSt K) (x : Big), LB b F t → Wk (K := K) (nonX · ≤ nonA (.adv c)) (fun r : BAA K × LSt K => LB b F r.2)
      (lowH .pad fun h => .ret (BAA.adv x h, t)) := fun t _ a => wk_lowH z fun _ => a
  have v0 : ∀ v, ¬ isDer b (.val v : KN K) := fun _ => id
  have b0 : ∀ v, ¬ isDer b (.base v : KN K) := fun _ => id
  cases q with
  | corruption p =>
    refine Wk.bind (p := fun r => LB b (p :: F) r.2) ⟨z, fun a => ⟨z, fun g => wk_named z fun l => ?_⟩⟩ fun r a =>
      wk_send (fun _ => z) (wk_ret ?_) _
    · split
      · refine wk_label (b := b) (F := p :: F) ?_ fun _ a => wk_ret a
        exact ⟨congrArg _ I.1, I.2, I.3, I.4, fun e m v q c y => List.mem_cons_of_mem _ (I.5 e m v q c y)⟩
      · exact wk_fail
    · exact ⟨a.1, a.2, a.3, a.4, a.5⟩
  | adv c =>
    cases c with
    | pub c => exact wk_lowB z fun _ => pad _ _ I
    | key v d =>
      simp only [boxL]; split
      · refine wk_named z fun l => ?_
        split
        · exact wk_lowH z fun _ => wk_low z fun y => by cases y <;> first | exact wk_fail | exact wk_own I fun _ _ a => a
        split
        · exact wk_lowB (by cases d <;> first | exact z | exact Nat.le_refl 1) fun _ => pad _ _ I
        split
        · exact wk_own I fun _ _ a => pad _ _ a
        · exact wk_own I fun _ _ a => pad _ _ a
      · split
        · exact wk_own I fun _ _ a => pad _ _ a
        · exact wk_lowB z fun _ => pad _ _ I
  | q x =>
    cases x with
    | tell h => exact I
    | enc sv tk i j p =>
      simp only [boxL]
      refine wk_named z fun l => wk_low z fun a => ?_
      refine ⟨z, fun k => ⟨z, fun g => ?_⟩⟩
      dsimp only; split
      · refine wk_ret ?_
        dsimp only; split
        · next c e => exact I.set (I.encs _ (look_mem e))
        · exact ⟨I.1, (I.set (b0 _)).2, I.3, fun e m => (List.mem_cons.1 m).elim (fun y => y ▸ b0 _) (I.4 e), I.5⟩
      · exact wk_fail
    | encTo sv tk i j e =>
      simp only [boxL]
      exact wk_named z fun l => wk_own I fun _ _ a => wk_low z fun y => by cases y <;> first | exact wk_fail | exact a.set (v0 _)
    | dec p ct =>
      simp only [boxL]
      refine wk_lowH z fun h => ?_
      refine ⟨z, fun k => ?_⟩
      dsimp only; split
      · exact I.set (b0 _)
      · exact I.set (v0 _)
      · exact wk_fail
    | pair a a' i j cx lo hi =>
      simp only [boxL]; split
      · next m e => exact wk_lowH (by split <;> split <;> exact z) fun _ => I.set (I.memo _ (look_mem e))
      refine wk_half I fun _ _ u => wk_half u fun _ _ u => ?_
      split
      · exact wk_lowH z fun _ => u.fin (by split <;> exact id)
      split
      · next e y =>
        have y := List.find?_some y
        have y := (of_decide_eq_true y).2
        exact wk_named z fun _ => wk_lowH z fun _ => u.fin fun d => by
          cases c : e.1 <;> rw [c] at d y <;> first | exact d | skip
          next k => cases k <;> cases y
      · exact wk_lowH z fun _ => u.fin (v0 _)
    | vkey th i w l =>
      simp only [boxL]
      refine wk_low z fun _ => wk_send (fun _ => z) (wk_ret ?_) _
      exact ⟨I.1, I.2, I.3, I.4, I.5⟩
    | _ => exact wk_low (Nat.le_refl _) fun _ => I
end

variable {cd : Codec} {nk cm : Nat} {s₀ : ISt K}
noncomputable def stX (cd : Codec) (nk cm : Nat) : Step (ISt K × KX K) (BQX K) (BAX K) := (boxX (early (boxI cd true)) nk cm).step
theorem stX_q {u : ISt K × KX K} {x r} {p : BA K × ISt K → Prop} (h : AllS p (early (boxI cd true) u.1 x)) (hr : (stX cd nk cm u (.q x)).Supp r) :
    ∃ y, r.1 = .a y ∧ p (y, r.2.1) := by
  cases x with
  | enc =>
    simp only [stX, boxX] at hr; split at hr
    · exact (PB.supp_zero hr).elim
    · obtain ⟨z, hz, rfl⟩ := supp_map hr; exact ⟨_, rfl, all_supp h hz⟩
  | _ => obtain ⟨z, hz, rfl⟩ := supp_map hr; exact ⟨_, rfl, all_supp h hz⟩
theorem stX_all {I : ISt K → Prop} {u : ISt K × KX K} {q r} (h0 : I u.1) (h1 : ∀ x, q = .q x → AllS (I ·.2) (early (boxI cd true) u.1 x))
    (h2 : ∀ e n, I (ISt.push { u.1 with encs := e } n)) (h3 : ∀ n (f : ISt K → BA K), AllS (I ·.2) (u.1.expose n fun t => .ret (f t, t)))
    (hr : (stX cd nk cm u q).Supp r) : I r.2.1 := by
  have go : ∀ T : KP K (BA K × ISt K), AllS (I ·.2) T → ((T.run (kemX K nk cm) u.2).map fun r => (BAX.a r.1.1, r.1.2, r.2)).Supp r → I r.2.1 :=
    fun T a b => by obtain ⟨z, hz, rfl⟩ := supp_map b; exact all_supp a hz
  cases q with
  | q x => exact let ⟨_, _, a⟩ := stX_q (h1 x rfl) hr; a
  | pad | give | dup => refine go _ ?_ hr; exact h2 _ _
  | «open» h => exact go _ (h3 _ _) hr
  | plant =>
    simp only [stX, boxX] at hr; split at hr
    · exact (PB.supp_zero hr).elim
    split at hr <;> refine go _ ?_ hr <;> exact h2 _ _
  | trees | log => cases supp_pure hr; exact h0
  | key p =>
    simp only [stX, boxX, withKey] at hr; split at hr
    · cases supp_pure hr; exact h0
    split at hr
    · exact (PB.supp_zero hr).elim
    · obtain ⟨_, _, hr⟩ := supp_bind hr; cases supp_pure hr; exact h0
theorem allS_mono {Q A : Type} {p p' : α → Prop} (h : ∀ x, p x → p' x) {T : Prog Q A α} (a : AllS p T) : AllS p' T := by
  induction T with
  | ret x => exact h x a
  | ask q k ih => exact fun y => ih y (a y)
  | coin d k ih => exact fun y z => ih y (a y z)
theorem stX_aft {u : ISt K × KX K} {q r} (h : Aft s₀ u.1) (hr : (stX cd nk cm u q).Supp r) : Aft s₀ r.2.1 :=
  stX_all h (fun x _ => allS_mono (fun _ a => a.1) (N.E.early_all cd h x)) (fun _ _ => h.same) (fun n _ => N.expose_all h n fun _ a => a) hr
theorem stX_kp {u : ISt K × KX K} {q r} (n : nonX q ≤ 0) (h : Kp s₀ u.1) (hr : (stX cd nk cm u q).Supp r) : Kp s₀ r.2.1 := by
  refine stX_all h (fun x e => ?_) (fun _ _ => h.same) (fun n _ => SC.expose_all h n fun _ a => a) hr
  subst e
  have b := allS_mono (fun _ a => a.1) (SC.boxI_all cd true h x (Nat.le_zero.1 n))
  unfold early; split
  · split
    · intro y _; dsimp only; split
      · exact AllS.fail _
      · exact h.same
    · exact b
  · split
    · next v => exact fun y _ => h.new (fun _ _ z => by have := v.1; rw [z] at this; cases this) rfl rfl
    · exact b
  · exact b

end E2E.AC
