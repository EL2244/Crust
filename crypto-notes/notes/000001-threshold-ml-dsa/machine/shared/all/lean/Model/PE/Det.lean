import Model.PE.Hist
namespace E2E.PE
open MM Skel Skel.Dist Classical
variable {Ω σ Q A α : Type}
namespace Mach
variable (M : Mach Ω σ Q A)
def toP : PMach Ω σ Q A := ⟨M.s0, fun ω s q => some (M.step ω s q)⟩
noncomputable def guard (bad : Ω → σ → Q → Prop) : PMach Ω σ Q A :=
  ⟨M.s0, fun ω s q => if bad ω s q then none else some (M.step ω s q)⟩
def st (ω : Ω) : Hist Q A → σ
  | [] => M.s0
  | x :: h => (M.step ω (st ω h) x.1).2
def next (adv : Hist Q A → Q) (ω : Ω) (h : Hist Q A) : Hist Q A := (adv h, (M.step ω (M.st ω h) (adv h)).1) :: h
def exec (adv : Hist Q A → Q) (ω : Ω) : Nat → Hist Q A
  | 0 => []
  | n + 1 => M.next adv ω (exec adv ω n)
def Hits (bad : Ω → σ → Q → Prop) (adv : Hist Q A → Q) (N : Nat) (ω : Ω) : Prop :=
  ∃ t, t < N ∧ bad ω (M.st ω (M.exec adv ω t)) (adv (M.exec adv ω t))

theorem toP_step (ω s q) : M.toP.step ω s q = some (M.step ω s q) := rfl
theorem guard_step (bad ω s q) : (M.guard bad).step ω s q = if bad ω s q then none else some (M.step ω s q) := rfl
theorem at'_toP {ω : Ω} {h : Hist Q A} {s : σ} (e : M.toP.at' ω h = some s) : s = M.st ω h := by
  induction h generalizing s with
  | nil => exact (Option.some.inj e).symm
  | cons x h ih =>
    simp only [PMach.at', Option.bind_eq_some_iff, toP_step] at e
    obtain ⟨s0, e0, r, e1, e2⟩ := e
    cases e1; split at e2
    · cases e2; rw [ih e0]; rfl
    · cases e2
theorem at'_guard {bad : Ω → σ → Q → Prop} {ω : Ω} {h : Hist Q A} {s : σ} (e : (M.guard bad).at' ω h = some s) :
    M.toP.at' ω h = some s := by
  induction h generalizing s with
  | nil => exact e
  | cons x h ih =>
    simp only [PMach.at', Option.bind_eq_some_iff, guard_step] at e
    obtain ⟨s0, e0, r, e1, e2⟩ := e
    split at e1
    · cases e1
    · cases e1; simp only [PMach.at', ih e0, toP_step, Option.bind_some]; exact e2

def HitFrom (bad : Ω → σ → Q → Prop) (adv : Hist Q A → Q) (ω : Ω) : Nat → Hist Q A → Prop
  | 0, _ => False
  | n + 1, h => bad ω (M.st ω h) (adv h) ∨ HitFrom bad adv ω n (M.next adv ω h)
theorem HitFrom.mono {M : Mach Ω σ Q A} {bad adv ω} {n m : Nat} {h} (x : M.HitFrom bad adv ω n h) (hm : n ≤ m) :
    M.HitFrom bad adv ω m h := by
  induction n generalizing m h with
  | zero => cases x
  | succ n ih => cases m with
    | zero => omega
    | succ m => exact x.imp id fun y => ih y (by omega)
theorem HitFrom.congr {M : Mach Ω σ Q A} {bad adv adv' ω} {n : Nat} {h} (x : M.HitFrom bad adv ω n h)
    (e : ∀ l, adv (l ++ h) = adv' (l ++ h)) : M.HitFrom bad adv' ω n h := by
  induction n generalizing h with
  | zero => cases x
  | succ n ih =>
    have e0 : adv h = adv' h := e []
    refine x.imp (e0 ▸ id) fun y => ?_
    have : M.next adv' ω h = M.next adv ω h := by unfold next; rw [e0]
    rw [this]
    exact ih y fun l => by have := e (l ++ [(adv h, (M.step ω (M.st ω h) (adv h)).1)]); simpa [next] using this
theorem hits_of_hitFrom {bad adv ω} {n : Nat} (t : Nat) (x : M.HitFrom bad adv ω n (M.exec adv ω t)) :
    M.Hits bad adv (t + n) ω := by
  induction n generalizing t with
  | zero => cases x
  | succ n ih =>
    rcases x with x | x
    · exact ⟨t, by omega, x⟩
    · have := ih (t + 1) x; rwa [show t + 1 + n = t + (n + 1) by omega] at this

theorem _root_.List.le_sum_of_mem' {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := ih h; simp; omega
theorem exists_max {β : Type} (d : Dist β) (F : β → Rat) (hF : ∀ b, 0 ≤ F b) : d.E F = 0 ∨ ∃ b, d.E F ≤ F b := by
  have : ∀ l : List (β × Rat), l = [] ∨ ∃ b, ∀ p ∈ l, F p.1 ≤ F b := fun l => by
    induction l with
    | nil => exact .inl rfl
    | cons x l ih =>
      refine .inr ?_
      rcases ih with rfl | ⟨b, hb⟩
      · exact ⟨x.1, by simp⟩
      · by_cases c : F x.1 ≤ F b
        · exact ⟨b, by simpa [c] using hb⟩
        · refine ⟨x.1, fun p hp => ?_⟩
          rcases List.mem_cons.1 hp with rfl | hp
          · exact Rat.le_refl
          · have := hb p hp; grind
  rcases this d.atoms with e | ⟨b, hb⟩
  · exact .inl (by unfold E; rw [e]; rfl)
  · refine .inr ⟨b, Rat.le_trans (E_mono_supp (g := fun _ => F b) fun x ⟨w, hw, _⟩ => hb _ hw) ?_⟩
    rw [E_const]
    have := Rat.mul_le_mul_of_nonneg_right d.mass_le_one (hF b)
    rwa [Rat.one_mul] at this

variable [FinT Ω] (bad : Ω → σ → Q → Prop)
noncomputable def gap (g : α → Rat) (T : Prog Q A α) (h : Hist Q A) (ω : Ω) : Rat :=
  if (M.guard bad).Agrees ω h then M.toP.val g T h ω - (M.guard bad).val g T h ω else 0
noncomputable def hit (adv : Hist Q A → Q) (n : Nat) (h : Hist Q A) (ω : Ω) : Rat :=
  ind (decide ((M.guard bad).Agrees ω h ∧ M.HitFrom bad adv ω n h))

theorem gap_le [Nonempty Q] {g : α → Rat} (hg : Test g) (T : Prog Q A α) (h : Hist Q A) :
    ∃ adv n, (unifT Ω).E (M.gap bad g T h) ≤ (unifT Ω).E (M.hit bad adv n h) := by
  have hit0 : ∀ adv n h, 0 ≤ (unifT Ω).E (M.hit bad adv n h) := fun _ _ _ => E_nonneg _ fun _ => ind_nonneg _
  induction T generalizing h with
  | ret x =>
    refine ⟨fun _ => Classical.ofNonempty, 0, Rat.le_trans (E_mono _ (g := fun _ => 0) fun ω => ?_) (by rw [E_zero]; exact hit0 _ _ _)⟩
    unfold gap; split
    · rename_i c
      have c' : M.toP.Agrees ω h := by
        obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 c
        unfold PMach.Agrees; rw [M.at'_guard e]; rfl
      rw [PMach.val_ret, PMach.val_ret]; simp only [c, c']; grind
    · exact Rat.le_refl
  | coin d k ih =>
    have e : ∀ ω, M.gap bad g (.coin d k) h ω = d.E fun b => M.gap bad g (k b) h ω := fun ω => by
      unfold gap; split
      · rw [PMach.val_coin, PMach.val_coin, E_sub]
      · rw [E_zero]
    rw [E_congr _ e, E_comm]
    let A := fun b => choose (ih b h); let N := fun b => choose (choose_spec (ih b h))
    have hA : ∀ b, (unifT Ω).E (M.gap bad g (k b) h) ≤ (unifT Ω).E (M.hit bad (A b) (N b) h) :=
      fun b => choose_spec (choose_spec (ih b h))
    rcases exists_max d (fun b => (unifT Ω).E (M.hit bad (A b) (N b) h)) (fun _ => hit0 _ _ _) with z | ⟨b, hb⟩
    · exact ⟨fun _ => Classical.ofNonempty, 0, Rat.le_trans (E_mono _ hA) (by rw [z]; exact hit0 _ _ _)⟩
    · exact ⟨_, _, Rat.le_trans (E_mono _ hA) hb⟩
  | ask q k ih =>
    obtain ⟨U0, h1⟩ := M.toP.exists_ans h q
    obtain ⟨U, hn, hV⟩ := exists_cover U0
    let A := fun a => choose (ih a ((q, a) :: h)); let N := fun a => choose (choose_spec (ih a ((q, a) :: h)))
    have hA : ∀ a, (unifT Ω).E (M.gap bad g (k a) ((q, a) :: h)) ≤ (unifT Ω).E (M.hit bad (A a) (N a) ((q, a) :: h)) :=
      fun a => choose_spec (choose_spec (ih a _))
    let adv : Hist Q _ → Q := fun h' => if h'.length ≤ h.length then q else
      match h'[h'.length - h.length - 1]? with | some x => A x.2 h' | none => q
    have adv0 : adv h = q := by simp [adv]
    have advS : ∀ a l, A a (l ++ (q, a) :: h) = adv (l ++ (q, a) :: h) := fun a l => by
      have e1 : (l ++ (q, a) :: h).length - h.length - 1 = l.length := by simp; omega
      have e2 : ¬ (l ++ (q, a) :: h).length ≤ h.length := by simp; omega
      simp only [adv, e1, e2, if_false, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    let B : Ω → Rat := fun ω => ind (decide ((M.guard bad).Agrees ω h ∧ bad ω (M.st ω h) q))
    have key : ∀ ω s, (M.guard bad).at' ω h = some s → s = M.st ω h ∧ (M.step ω s q).1 ∈ U ∧
        ∀ a, (M.guard bad).Agrees ω ((q, a) :: h) ↔ (¬ bad ω s q ∧ (M.step ω s q).1 = a) := fun ω s e => by
      refine ⟨M.at'_toP (M.at'_guard e), hV _ (h1 ω _ (by unfold PMach.ans; rw [M.at'_guard e]; rfl)), fun a => ?_⟩
      unfold PMach.Agrees; simp only [PMach.at', e, Option.bind_some, guard_step]
      by_cases c : bad ω s q <;> simp [c]
    have keyN : ∀ ω a, (M.guard bad).at' ω h = none → ¬ (M.guard bad).Agrees ω ((q, a) :: h) := fun ω a e => by
      unfold PMach.Agrees; simp [PMach.at', e]
    refine ⟨adv, (U.map N).sum + 1, ?_⟩
    have s1 : ∀ ω, M.gap bad g (.ask q k) h ω ≤ B ω + Skel.lsum U fun a => M.gap bad g (k a) ((q, a) :: h) ω := fun ω => by
      cases e : (M.guard bad).at' ω h with
      | none =>
        have c : ¬ (M.guard bad).Agrees ω h := by unfold PMach.Agrees; simp [e]
        simp only [gap, B, c, keyN ω _ e, if_false, Skel.lsum_zero, false_and, decide_false, ind_false]; grind
      | some s =>
        obtain ⟨k1, k2, k3⟩ := key ω s e
        have c : (M.guard bad).Agrees ω h := by unfold PMach.Agrees; simp [e]
        by_cases cb : bad ω s q
        · simp only [gap, B, c, k3, cb, ← k1, if_true, not_true, false_and, if_false, Skel.lsum_zero, and_self, decide_true, ind_true]
          have a1 := (M.guard bad).val_nonneg (fun x => (hg x).1) (.ask q k) h ω
          have a2 : M.toP.val g (.ask q k) h ω ≤ 1 := by
            unfold PMach.val; split
            · exact E_test_le_one _ fun r => hg r.1
            · decide
          grind
        · simp only [gap, B, c, k3, cb, ← k1, if_true, not_false_eq_true, true_and, and_false, decide_false, ind_false]
          have a0 : Skel.lsum U (fun a => if (M.step ω s q).1 = a then
              M.toP.val g (k a) ((q, a) :: h) ω - (M.guard bad).val g (k a) ((q, a) :: h) ω else 0) = _ :=
            (Skel.lsum_congr fun a _ => by simp only [eq_comm]).trans (lsum_ite_eq hn k2 fun a =>
              M.toP.val g (k a) ((q, a) :: h) ω - (M.guard bad).val g (k a) ((q, a) :: h) ω)
          rw [a0]
          simp only [PMach.val, PMach.at', e, M.at'_guard e, Option.bind_some, toP_step, guard_step, cb, if_true, if_false, Prog.run,
            PMach.stepD, E_bind, E_pure]
          grind
    have s2 : ∀ ω, B ω + Skel.lsum U (fun a => M.hit bad (A a) (N a) ((q, a) :: h) ω) ≤ M.hit bad adv ((U.map N).sum + 1) h ω := fun ω => by
      cases e : (M.guard bad).at' ω h with
      | none =>
        have c : ¬ (M.guard bad).Agrees ω h := by unfold PMach.Agrees; simp [e]
        simp only [hit, B, c, keyN ω _ e, Skel.lsum_zero, false_and, decide_false, ind_false]; grind
      | some s =>
        obtain ⟨k1, k2, k3⟩ := key ω s e
        have c : (M.guard bad).Agrees ω h := by unfold PMach.Agrees; simp [e]
        by_cases cb : bad ω s q
        · simp only [hit, B, c, k3, cb, ← k1, HitFrom, adv0, not_true, false_and, Skel.lsum_zero, and_self, decide_true, ind_true,
            decide_false, ind_false, true_or]; grind
        · have a0 : Skel.lsum U (fun a => M.hit bad (A a) (N a) ((q, a) :: h) ω) =
              M.hit bad (A (M.step ω s q).1) (N (M.step ω s q).1) ((q, (M.step ω s q).1) :: h) ω :=
            (Skel.lsum_congr fun a _ => by
              by_cases ca : a = (M.step ω s q).1
              · simp only [ca, if_true]
              · have : ¬ (M.step ω s q).1 = a := fun x => ca x.symm
                simp only [hit, k3, ca, this, and_false, false_and, decide_false, ind_false, if_false]).trans
              (lsum_ite_eq hn k2 fun a => M.hit bad (A a) (N a) ((q, a) :: h) ω)
          rw [a0]
          simp only [hit, B, c, k3, cb, ← k1, HitFrom, adv0, next, not_false_eq_true, and_self, true_and, and_false, decide_false,
            ind_false, false_or]
          by_cases c2 : M.HitFrom bad (A (M.step ω s q).1) ω (N (M.step ω s q).1) ((q, (M.step ω s q).1) :: h)
          · have hle : N (M.step ω s q).1 ≤ (U.map N).sum := List.le_sum_of_mem' (List.mem_map_of_mem k2)
            have := (c2.congr (advS _)).mono hle
            simp only [c2, this]; grind
          · simp only [c2, decide_false, ind_false]; have := ind_nonneg (decide (M.HitFrom bad adv ω (U.map N).sum ((q, (M.step ω s q).1) :: h))); grind
    refine Rat.le_trans (E_mono _ s1) (Rat.le_trans ?_ (E_mono _ s2))
    rw [E_add, E_add, E_lsum, E_lsum]
    exact Rat.add_le_add_left.2 (Skel.lsum_le fun a _ => hA a)

theorem guard_close [Nonempty Ω] {a b : Nat} (hb : 0 < b)
    (H : ∀ adv N, PrLe (M.Hits bad adv N) a b) : SysClose ((a : Rat) / b) M.toP.sys (M.guard bad).sys := by
  intro α T g hg
  have ab : (0 : Rat) ≤ (a : Rat) / b := div_nonneg' (by exact_mod_cast Nat.zero_le _) (by exact_mod_cast Nat.zero_le _)
  rw [PMach.out_eq, PMach.out_eq]
  have e : (unifT Ω).E (M.gap bad g T []) = (unifT Ω).E (M.toP.val g T []) - (unifT Ω).E ((M.guard bad).val g T []) := by
    rw [← E_sub]; exact E_congr _ fun ω => if_pos rfl
  by_cases hq : Nonempty Q
  · obtain ⟨adv, n, h1⟩ := M.gap_le bad hg T []
    have h2 : (unifT Ω).E (M.hit bad adv n []) ≤ (unifT Ω).Pr fun ω => decide (M.Hits bad adv n ω) :=
      E_mono _ fun ω => by
        unfold hit
        by_cases c : M.HitFrom bad adv ω n []
        · have := M.hits_of_hitFrom 0 c
          rw [Nat.zero_add] at this
          simp only [this, decide_true, ind_true]; exact ind_le_one _
        · simp only [c, and_false, decide_false, ind_false]; exact ind_nonneg _
    have h3 := pr_of_prLe hb (H adv n)
    grind
  · have : ∀ (T : Prog Q A α) s, (T.run M.toP.stepD s).E (fun r => g r.1) = (T.run (M.guard bad).stepD s).E fun r => g r.1 := by
      intro T; induction T with
      | ret x => intro s; rfl
      | ask q k _ => exact absurd ⟨q⟩ hq
      | coin d k ih => intro s; simp only [Prog.run, E_bind]; exact E_congr _ fun b => ih b s
    have e2 : (unifT Ω).E (M.toP.val g T []) = (unifT Ω).E ((M.guard bad).val g T []) := E_congr _ fun ω => this T _
    grind
end Mach
end E2E.PE
