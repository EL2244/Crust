import MoulinMajority.Sealed.Identify.Proof.ValuesBase
/-! # What the log shows of party j, and the numbers of online phases -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding Memory Need Out)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash wants_hash eval_inner)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {j : Party G}
/-- Process p of party j was started or copied. -/
def Made (j : Party G) (p : ℕ) (u : List (Event (layered D))) : Prop :=
  ∃ run y n, (∃ t s, .step j run (.inr (.start p t s)) y n ∈ u) ∨ ∃ q, .step j run (.inr (.copy q p)) y n ∈ u
/-- Each process of j was started or copied, and each request that j approved is armed. -/
def Logged (j : Party G) (z : St D) : Prop := (∀ p a, proc z j p = some a → Made j p z.1.log.events) ∧
  ∀ r run y n, .step j run (.inl (.sign r)) y n ∈ z.1.log.events → r ∈ (z.1.state j).2.armed
theorem step_desk (g : (x : Want G) → x.Ans) (d : Desk G V) (i l x) : let d' := (eval g (d.step i D l x)).2
    d.armed ⊆ d'.armed ∧ (∀ r, x = .inl (.sign r) → r ∈ d'.armed) ∧ ∀ p, (d'.procs p).isSome → (d.procs p).isSome ∨ (∃ t s, x = .inr (.start p t s)) ∨ ∃ q, x = .inr (.copy q p) := by
  rcases x with x | ⟨q, t, s⟩ | ⟨q, q'⟩ | ⟨q, y⟩
  · cases x
    case sign r => exact ⟨List.subset_cons_self .., fun _ e => by cases e; exact .head _, fun _ => .inl⟩
    all_goals exact ⟨List.Subset.refl _, nofun, fun _ => .inl⟩
  · rw [Desk.step]; split
    · rw [eval_map]
      refine ⟨List.Subset.refl _, nofun, fun p u => ?_⟩
      by_cases e : p = q
      exacts [.inr (.inl ⟨t, s, by rw [e]⟩), .inl (by simpa only [update_of_ne e] using u)]
    · exact ⟨List.Subset.refl _, nofun, fun _ => .inl⟩
  · rw [Desk.step, eval_pure]; dsimp only; split
    · refine ⟨List.Subset.refl _, nofun, fun p u => ?_⟩
      by_cases e : p = q'
      exacts [.inr (.inr ⟨q, by rw [e]⟩), .inl (by simpa only [update_of_ne e] using u)]
    · exact ⟨List.Subset.refl _, nofun, fun _ => .inl⟩
  · rw [Desk.step]
    cases e : d.procs q with
    | none => exact ⟨List.Subset.refl _, nofun, fun _ => .inl⟩
    | some a =>
      dsimp only; rw [eval_bind]
      cases eval g (a.take i D l d.armed y) with
      | none => exact ⟨List.Subset.refl _, nofun, fun _ => .inl⟩
      | some u =>
        refine ⟨List.Subset.refl _, nofun, fun p v => .inl ?_⟩
        by_cases c : p = q
        · rw [c, e]; rfl
        · simpa only [eval_pure, update_of_ne c] using v
theorem logged_steady {o : Table G} : Steady o (Logged (D := D) j) := by
  refine ⟨fun x z b => ?_, fun _ _ b => b⟩
  obtain e | ⟨i, run, y, -, -, e⟩ := does_cases (o := o) x z <;> rw [e]
  · exact b
  have old {p} : Made j p z.1.log.events → Made j p (z.1.log.add (.step i run y (stepAt o z.1 i y).1 [])).events :=
    fun ⟨a, b, c, u⟩ => ⟨a, b, c, u.imp (fun ⟨t, s, u⟩ => ⟨t, s, .tail _ u⟩) fun ⟨q, u⟩ => ⟨q, .tail _ u⟩⟩
  by_cases c : j = i
  · subst c
    obtain ⟨h₁, h₂, h₃⟩ := step_desk (D := D) (wants o j (z.1.state j).1) (z.1.state j).2 j (z.1.state j).1.1 y
    refine ⟨fun p a ha => ?_, fun r run' y' n u => ?_⟩
    · unfold proc at ha; dsimp only at ha; rw [update_self] at ha
      rcases h₃ p (by exact Option.isSome_iff_exists.2 ⟨a, ha⟩) with u | ⟨t, s, rfl⟩ | ⟨q, rfl⟩
      · obtain ⟨a', u⟩ := Option.isSome_iff_exists.1 u; exact old (b.1 p a' u)
      · exact ⟨_, _, _, .inl ⟨t, s, .head _⟩⟩
      · exact ⟨_, _, _, .inr ⟨q, .head _⟩⟩
    · dsimp only; rw [update_self]
      rcases List.mem_cons.1 u with u | u
      · cases u; exact h₂ r rfl
      · exact h₁ (b.2 r run' y' n u)
  · refine ⟨fun p a ha => old (b.1 p a (by unfold proc at ha ⊢; dsimp only at ha; rwa [update_of_ne c] at ha)), fun r run' y' n u => ?_⟩
    dsimp only; rw [update_of_ne c]
    rcases List.mem_cons.1 u with u | u
    · cases u; exact (c rfl).elim
    · exact b.2 r run' y' n u
theorem grows_steady {o : Table G} (l : List (Event (layered D))) : Steady o fun z : St D => l <:+ z.1.log.events := by
  refine ⟨fun x z b => ?_, fun _ _ b => b⟩
  obtain e | ⟨i, run, y, -, -, e⟩ := does_cases (o := o) x z <;> rw [e]
  exacts [b, b.trans (List.suffix_cons ..)]
/-- Party j took the order x in the state z₁, on the way to z'. -/
def Took (w : World D) (j : Party G) (x : Order G V) (z₁ z' : St D) : Prop :=
  Base w z₁ ∧ Logged j z₁ ∧ (.step j 0 (.inr x) (stepAt w.o z₁.1 j (.inr x)).1 [] :: z₁.1.log.events) <:+ z'.1.log.events
theorem tells_log {n : ℕ} (e : Fin n → Party G) (inj : Injective e) (s : Finset (Party G)) (hs : ∀ i ∈ s, i ∉ G.corrupt) (x : Party G → Order G V) (b : Base w z)
    (lg : Logged j z) : Gives w.o (each n fun k => if e k ∈ s then tell (e k) (x (e k)) else pure .nothing) m z fun y m' z' => m' = m ∧
      (∀ x' a n, .step j 0 (.inr x') a n ∈ z'.1.log.events → .step j 0 (.inr x') a n ∈ z.1.log.events ∨ x' = x j ∧ j ∈ s ∧ ∃ k, e k = j ∧ y k = a.1) ∧
      ∀ k, e k = j → j ∈ s → ∃ z₁ : St D, z₁.1.state j = z.1.state j ∧ Calm j z z₁ ∧ Took w j (x j) z₁ z' ∧ y k = (stepAt w.o z₁.1 j (.inr (x j))).1.1 := by
  induction n generalizing z with
  | zero => exact Gives.pure ⟨rfl, fun _ _ _ => .inl, nofun⟩
  | succ n ih =>
    have ne (k : Fin n) : e k.succ ≠ e 0 := fun u => Fin.succ_ne_zero k (inj u)
    have inj' : Injective fun k : Fin n => e k.succ := fun _ _ u => Fin.succ_injective _ (inj u)
    refine Gives.bind ?_
    beta_reduce
    by_cases u : e 0 ∈ s
    · rw [if_pos u]
      have d := does_on (o := w.o) (z := z) (run := 0) (x := .inr (x (e 0))) (fun v => hs _ u ((b.bad _).1 v)) nofun
      refine Gives.map (Gives.move (Gives.bind (((ih _ inj' (base_steady.1 _ _ b) (logged_steady.1 _ _ lg)).both (grows_steady _) (List.suffix_refl _))
        fun y m' z' gr ⟨eqm, new, v⟩ => Gives.pure ⟨eqm, fun x' a n c => ?_, fun k => ?_⟩)))
      · rcases new x' a n c with c | ⟨c₁, c₂, k, c₃, c₄⟩
        · rw [d] at c ⊢
          refine (List.mem_cons.1 c).symm.imp_right fun c => ?_
          cases c; exact ⟨rfl, u, 0, rfl, rfl⟩
        · exact .inr ⟨c₁, c₂, k.succ, c₃, c₄⟩
      refine Fin.cases (fun ek _ => ?_) (fun k ek js => ?_) k
      · subst ek; rw [d] at gr ⊢; exact ⟨z, rfl, fun _ _ _ c => c, ⟨b, lg, gr⟩, rfl⟩
      · obtain ⟨z₁, a₁, cm, a₂⟩ := v k ek js
        refine ⟨z₁, a₁.trans ?_, fun y a n c => calm_does (fun ⟨_, c⟩ => by cases c; exact ne k ek) y a n (cm y a n c), a₂⟩
        rw [d]; exact update_of_ne (ek ▸ ne k) ..
    · rw [if_neg u]
      refine Gives.pure (Gives.bind ((ih _ inj' b lg).mono fun y m' z' ⟨eqm, new, v⟩ => Gives.pure ⟨eqm, fun x' a n c =>
        (new x' a n c).imp_right fun ⟨c₁, c₂, k, c₃⟩ => ⟨c₁, c₂, k.succ, c₃⟩, fun k => ?_⟩))
      exact Fin.cases (fun ek js => (u (ek ▸ js)).elim) (fun k ek js => v k ek js) k
/-- Party j is counted late in a round only if it said nothing to an order that opens. -/
theorem gather_named {s : Finset (Party G)} {v : Seen G V} {opens : Bool} {x : Party G → Order G V} (hj : j ∉ G.corrupt) (b : Base w z) (lg : Logged j z) :
    Gn w.o j (gather s v opens x) m z fun _ m' z' => (j ∈ m'.missed → j ∈ m.missed ∨ opens ∧ j ∈ s ∧ ∃ z₁, Calm j z z₁ ∧ Took w j (x j) z₁ z' ∧
      (stepAt w.o z₁.1 j (.inr (x j))).1.1 = .nothing ∧ ∀ p a, (j, p) ∈ m.procs → proc z j p = some a → proc z₁ j p = some a) ∧ (j ∈ m.missed → j ∈ m'.missed) ∧
      ∀ x', .step j 0 (.inr x') (.nothing, none) [] ∈ z'.1.log.events → .step j 0 (.inr x') (.nothing, none) [] ∈ z.1.log.events ∨
        x' = x j ∧ j ∈ s ∧ (opens → j ∈ m'.missed) := by
  refine Gn.bind (Gn.hear fun a₀ z₀ n₀ f₀ c₀ => Gn.bind (Gives.toN ?_))
  have b₀ := base_steady.2 (m, v) _ (base_steady.free f₀ b)
  refine (tells_log id injective_id ((s \ G.corrupt) \ a₀.mute) (fun i u => (mem_sdiff.1 (mem_sdiff.1 u).1).2) x b₀
    ((logged_steady (o := w.o)).2 _ _ (logged_steady.free f₀ lg))).mono fun y m₁ z₁ ⟨eqm, new, u⟩ => ?_
  subst eqm
  refine Gn.bind (Gn.hear fun a z₂ n f c₂ => ⟨fun late => ?_, fun u => mem_union_left _ (mem_union_left _ (mem_union_left _ u)), fun x' c => ?_⟩)
  swap
  · rcases new x' _ _ (c₂ x' _ _ c) with c | ⟨c₁, c₂, k, rfl, c₄⟩
    · exact .inl (c₀ x' _ _ c)
    · have ks := (mem_sdiff.1 (mem_sdiff.1 c₂).1).1
      exact .inr ⟨c₁, ks, fun op => mem_union_right _ (mem_filter.2 ⟨ks, op, by rw [show y (id k) = .nothing from c₄]⟩)⟩
  rcases mem_union.1 late with late | late
  · exact .inl (((mem_union.1 ((mem_union.1 late).resolve_right n)).resolve_right n₀))
  obtain ⟨js, op, e⟩ := mem_filter.1 late
  obtain ⟨z₃, same, c₃, ⟨b₃, l₃, gr⟩, said⟩ := u j rfl (mem_sdiff.2 ⟨mem_sdiff.2 ⟨js, hj⟩, n₀⟩)
  refine .inr ⟨op, js, z₃, fun y a n c => c₀ y a n (c₃ y a n c), ⟨b₃, l₃, ((grows_steady _).free f gr :)⟩, ?_, fun p q hp ha => ?_⟩
  · rw [← said]; revert e; cases y j <;> simp
  · unfold proc; rw [same]; exact free_proc (z' := z₀) b f₀ hp hj ha

/-! ## The numbers of phases -/
theorem leaves_eval {Z : Type} {W : Z → Type} (g : (z : Z) → W z) {P : α → Prop} {p : Prog Z W α} (u : Leaves P p) : P (eval g p) := by
  induction p with
  | ret a => exact u
  | draw q k ih => exact ih _ (u _)
  | ask x k ih => exact ih _ (u _)
/-- The memory b has the phases of a, but at 0 and k. -/
def Beside (k : ℕ) (a b : Memory G) : Prop := ∀ n, 0 < n → n ≠ k → b.phases n = a.phases n
theorem step_beside (g : (x : Need G) → x.Ans) (level i l cn) (a : Memory G) (k x) : Beside k a (eval g (Sessions.step (V := V) level i l cn a k x)).2 := by
  have same : Beside k a a := fun _ _ _ => rfl
  have up (b) : Beside k a { a with phases := update a.phases k b } := fun n _ e => update_of_ne e ..
  have up0 (y b) : Beside k a ⟨y, update a.phases 0 b⟩ := fun n e _ => update_of_ne e.ne' ..
  unfold Sessions.step
  split
  · unfold Sessions.begin
    refine iteInduction (motive := fun p => Beside 0 a (eval g p : Out G × Memory G).2) (fun _ => ?_) fun _ => same
    simp only [eval_bind, eval_pure]; exact same
  · cases a.phases 0 with
    | none => exact same
    | some b =>
      dsimp only [Option.elim]; unfold Sessions.sign
      split
      · split
        · simp only [eval_bind, eval_pure]; exact fun n e e' => (update_of_ne e' ..).trans (update_of_ne e.ne' ..)
        · exact same
      · exact same
  · split
    · exact same
    split
    · unfold Sessions.replyAfter; rw [eval_bind]
      split
      · simp only [eval_bind, eval_pure]; exact up _
      · exact same
    split
    · unfold Sessions.replyBefore; dsimp only; rw [eval_bind]
      split
      · exact same
      · exact same
      · split
        · unfold Sessions.commit; dsimp only
          split
          · simp only [eval_bind, eval_pure]; exact up0 _ _
          · exact same
        · rw [eval_map]; exact same
    · exact same
  · exact same
  · exact same
/-- The input opens or moves no phase with a number below n. -/
def Above (n : ℕ) : Input G V → Prop | .sign k _ | .online k .. => n ≤ k | _ => True
theorem took_above {n armed a x y b} (u : Above (G := G) (V := V) n x) (e : took w armed j a x = some (y, b)) : ∀ k, 0 < k → k ≤ n → b.memory.phases k = a.memory.phases k := by
  have inner (a' : Proc G) (cn old new k x) : Beside k a'.memory (eval (wants w.o j (w.st j)) (a'.inner j D (w.st j).1 cn old new k x)).2 := by
    rw [eval_inner]; exact step_beside _ _ _ _ _ _ _ _
  intro k k0 kn
  unfold took Proc.take at e
  split at e
  · cases e
  cases x <;> dsimp only at e
  · split at e
    swap; · cases e
    unfold Proc.begin at e; rw [eval_bind] at e
    split at e
    · cases e; rfl
    · simp only [eval_bind, eval_pure] at e; cases e; exact inner _ _ _ _ _ _ k k0 k0.ne'
  · split at e
    swap; · cases e
    unfold Proc.reply at e; dsimp only at e; rw [eval_bind] at e
    split at e
    · cases e; rfl
    have tail (q : Steps G Bool) (f : Bool → Steps G (Option (Word G × Proc G))) (hf : ∀ v, eval (wants w.o j (w.st j)) (f v) = some (y, b) → b.memory.phases k = a.memory.phases k) :
        eval (wants w.o j (w.st j)) (q >>= f) = some (y, b) → b.memory.phases k = a.memory.phases k := fun v => hf _ (eval_bind .. ▸ v)
    split at e <;> refine tail _ _ (fun v e => ?_) e <;> split at e
    any_goals (cases e; rfl)
    all_goals
      simp only [eval_bind] at e
      split at e
      · simp only [eval_bind, eval_pure] at e; cases e; exact inner _ _ _ _ _ _ k k0 k0.ne'
      · cases e; exact inner _ _ _ _ _ _ k k0 k0.ne'
      · split at e <;> cases e <;> exact inner _ _ _ _ _ _ k k0 k0.ne'
  · split at e
    swap; · cases e
    unfold Proc.handed at e; dsimp only at e; rw [eval_bind] at e; cases e; rfl
  · split at e
    swap; · cases e
    unfold Proc.stop at e; split at e
    · cases e
    · simp only [eval_bind] at e; cases e; rfl
  · split at e
    swap; · cases e
    unfold Proc.sign at e; split at e
    swap; · cases e
    simp only [eval_bind, eval_pure] at e
    split at e <;> cases e
    exact inner _ _ _ _ _ _ k k0 (by have : n ≤ _ := u; omega)
  · unfold Proc.online at e; split at e
    swap; · cases e
    split at e
    swap; · cases e
    simp only [eval_bind, eval_pure] at e; cases e
    exact inner _ _ _ _ _ _ k k0 (by have : n ≤ _ := u; omega)
end MoulinMajority.Sealed.Identify.Sure
