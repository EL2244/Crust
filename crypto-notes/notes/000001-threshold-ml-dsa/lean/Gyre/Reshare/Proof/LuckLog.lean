import Gyre.Engine.Proof.LuckLog
import Gyre.Reshare.Proof.Took
import Gyre.Engine.Proof.Carry
import Gyre.Engine.Proof.LuckRelay
import Common.Tools.Calls
/-! # Each challenge in a transcript was read by an honest call of the hash -/
noncomputable section
namespace Gyre.Reshare.Luck
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Engine.Luck (Code Log Paths paths_bind paths_map paths_pure paths_grow calls_foldlM calls_mapM)
variable {p : Setup} (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

abbrev isHash : Move p → Bool := (· matches .hash _)
abbrev host (ω : Coins p) : Move p → State p × Unit →
    Code (HashIn p) (PadIn p) (Ext Fq) Fq (List Fq × State p × Unit) :=
  hostPlain Γ H E ω
/-- The calls that gave the challenges of one process are in the log. -/
def Seen (l : Log (HashIn p) (Ext Fq)) (x : Proc p) : Prop :=
  ((x.members = none → x.view = []) ∧ (∀ k ∈ x.own, k.points = none) ∧
    ∀ M ∈ x.members, ∀ i, (M i).isSome → i ∈ x.task.com.members) ∧ ∀ M ∈ x.members,
  (∀ D h V, x.view = .dealt D h :: V → ∀ i, ∀ k ∈ h i, k.points.isSome → ⟨((x.task, M), .inl (i, k.points)), k.gamma⟩ ∈ l) ∧
  ∀ V r, V ++ [.coin r] <+: x.view → ⟨((x.task, M), .inr V), r⟩ ∈ l
def Logged (s : State p × Unit) (l : Log (HashIn p) (Ext Fq)) : Prop := ∀ x ∈ s.1.procs, Seen l x
theorem Seen.mono {l l' : Log (HashIn p) (Ext Fq)} {x : Proc p} (h : Seen l x) (i : l ⊆ l') : Seen l' x :=
  ⟨h.1, fun M hM => ⟨fun D g V e j k hk c => i ((h.2 M hM).1 D g V e j k hk c), fun V r e => i ((h.2 M hM).2 V r e)⟩⟩
theorem seen_set {l : Log (HashIn p) (Ext Fq)} {xs : List (Proc p)} (h : ∀ x ∈ xs, Seen l x) {n : ℕ} {y : Proc p}
    (hy : Seen l y) : ∀ x ∈ xs.set n y, Seen l x := fun x hx =>
  (List.mem_or_eq_of_mem_set hx).elim (h x) fun e => e ▸ hy
theorem Seen.halt {l : Log (HashIn p) (Ext Fq)} {x : Proc p} (h : Seen l x) : Seen l { x with halted := true } := h
theorem Seen.next {l : Log (HashIn p) (Ext Fq)} {x : Proc p} (h : Seen l x) {M} (hM : x.members = some M) (e : Event p)
    (h₁ : ∀ D g, e = .dealt D g → ∀ i, ∀ k ∈ g i, k.points.isSome → ⟨((x.task, M), .inl (i, k.points)), k.gamma⟩ ∈ l)
    (h₂ : ∀ r, e = .coin r → ⟨((x.task, M), .inr x.view), r⟩ ∈ l) : Seen l { x with view := x.view ++ [e] } := by
  refine ⟨⟨fun c => by simp [hM] at c, h.1.2⟩, fun M' hM' => ?_⟩
  obtain rfl : M = M' := by simpa [hM] using hM'
  refine ⟨fun D g V c => ?_, fun V r c => ?_⟩
  · rcases hv : x.view with _ | ⟨a, W⟩
    · simp only [hv, List.nil_append, List.cons.injEq] at c; exact h₁ D g c.1
    · simp only [hv, List.cons_append, List.cons.injEq] at c
      exact (h.2 M hM).1 D g W (by rw [hv, c.1])
  · rcases List.prefix_concat_iff.1 c with c | c
    · obtain ⟨rfl, c⟩ := List.append_inj' c rfl
      exact h₂ r (by simpa using c.symm)
    · exact (h.2 M hM).2 V r c
theorem Seen.plain {l : Log (HashIn p) (Ext Fq)} {x : Proc p} (h : Seen l x) {M} (hM : x.members = some M) (e : Event p)
    (h₁ : ∀ D g, e ≠ .dealt D g) (h₂ : ∀ r, e ≠ .coin r) : Seen l { x with view := x.view ++ [e] } :=
  h.next hM e (fun D g c => (h₁ D g c).elim) fun r c => (h₂ r c).elim
theorem paths_each {n : ℕ} (c : Fin n → Prop) [DecidablePred c] (f : Fin n → HashIn p) (l : Log (HashIn p) (Ext Fq)) :
    Paths (Z := PadIn p) (F := Fq) false (each n fun i => if c i then hashG (Q := Empty) (R := fun _ => Unit) (f i) else pure 0) l
      fun γ l' => l ⊆ l' ∧ ∀ i, c i → ⟨f i, γ i⟩ ∈ l' := by
  induction n generalizing l with
  | zero => exact ⟨List.Subset.refl _, fun i => i.elim0⟩
  | succ n ih =>
    refine paths_bind.2 ?_
    dsimp only
    by_cases h0 : c 0
    · rw [if_pos h0]
      refine fun y => paths_bind.2 ((ih (fun i => c i.succ) (fun i => f i.succ) (⟨f 0, y⟩ :: l)).imp fun γ l' h => ?_)
      exact ⟨List.Subset.trans (List.subset_cons_self _ _) h.1, Fin.cases (fun _ => h.1 (List.mem_cons_self ..)) h.2⟩
    · rw [if_neg h0]
      refine paths_bind.2 ((ih (fun i => c i.succ) (fun i => f i.succ) l).imp fun γ l' h => ?_)
      exact ⟨h.1, Fin.cases (fun c => absurd c h0) h.2⟩
theorem step_logged (ω : Coins p) (n : ℕ) (x : Proc p) (M : Members p) (mv : Move p) (s : State p)
    (l : Log (HashIn p) (Ext Fq)) (hs : Logged (s, ()) l) (hx : Seen l x) (hM : x.members = some M) :
    Paths (Z := PadIn p) (F := Fq) false (step (Q := Empty) (R := fun _ => Unit) Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω n x
      (x.task, M) mv s ()) l fun r l' => Logged r.2 l' := by
  have keep {β : Type} (c : Code (HashIn p) (PadIn p) (Ext Fq) Fq β) : Paths false c l fun _ l' => Logged (s, ()) l' :=
    (paths_grow false c l).imp fun _ _ i y hy => (hs y hy).mono i
  unfold step
  dsimp only
  split
  · rw [paths_pure]; split
    · exact hs
    · exact seen_set hs hx.halt
  · rw [paths_pure]; split <;> exact hs
  · split
    · exact hs
    · refine paths_bind.2 ((paths_each _ _ l).imp fun γ l' h => ?_)
      rw [paths_pure]; split
      · rename_i c
        refine seen_set (fun y hy => (hs y hy).mono h.1) ((hx.mono h.1).next hM _ (fun D g e i k hk hp => ?_) (by simp))
        cases e
        have c := c.2.2 i
        split at c
        · obtain ⟨hi, k', hk', f, -⟩ := c
          obtain rfl : k' = k := by rw [Option.mem_def] at hk hk'; exact Option.some.inj (hk'.symm.trans hk)
          split at f
          · have := h.2 i (mem_inter.2 ⟨‹_›, hx.1.2.2 M hM i hi⟩)
            rw [Option.mem_def.1 hk] at this
            rw [f.2.1]; exact this
          · obtain ⟨m, -, y, hy, -, o⟩ := f
            simp [(hs y (List.mem_of_getElem? hy)).1.2.1 k' o] at hp
        · simp [c] at hk
      · exact seen_set (fun y hy => (hs y hy).mono h.1) (hx.mono h.1).halt
  · split
    · exact hs
    · split
      · split
        · exact paths_map.2 (keep _)
        · exact hs
      · rw [paths_pure]; split
        · exact seen_set hs (hx.plain hM _ (by simp) (by simp))
        · exact hs
      · refine paths_map.2 fun y => ?_
        exact seen_set (fun z hz => (hs z hz).mono (List.subset_cons_self _ _))
          ((hx.mono (List.subset_cons_self _ _)).next hM _ (by simp) fun r e => by cases e; exact List.mem_cons_self ..)
      · exact hs
      · rw [paths_pure]; split
        · exact seen_set hs (hx.plain hM _ (by simp) (by simp))
        · exact hs
      · exact seen_set hs (hx.plain hM _ (by simp) (by simp))
      · split <;> exact hs
      · split
        · exact seen_set hs (hx.plain hM _ (by simp) (by simp))
        · split <;> exact seen_set hs (hx.plain hM _ (by simp) (by simp))
      · rw [paths_pure]; split
        · split <;> exact seen_set hs (hx.plain hM _ (by simp) (by simp))
        · exact hs
      · exact hs
theorem host_logged (ω : Coins p) (mv : Move p) (s : State p × Unit) (l : Log (HashIn p) (Ext Fq)) (hs : Logged s l) :
    Paths (isHash mv) (host Γ H E ω mv s) l fun r l' => Logged r.2 l' := by
  obtain ⟨s, ⟨⟩⟩ := s
  have keep {β : Type} (b) (c : Code (HashIn p) (PadIn p) (Ext Fq) Fq β) : Paths b c l fun _ l' => Logged (s, ()) l' :=
    (paths_grow b c l).imp fun _ _ i y hy => (hs y hy).mono i
  unfold host hostPlain answer
  split
  · rename_i e; cases e; exact paths_map.2 (keep _ _)
  · rename_i e; cases e; dsimp only; split
    · exact paths_map.2 (keep _ _)
    · exact hs
  · rename_i e; cases e; rw [paths_pure]
    have add (c : Prop) [Decidable c] (y : Proc p) (hy : Seen l y) :
        Logged (if c then { s with procs := s.procs ++ [y] } else s, ()) l := by
      split
      · exact fun x hx => (List.mem_append.1 hx).elim (hs x) fun hx => List.mem_singleton.1 hx ▸ hy
      · exact hs
    exact add _ _ ⟨⟨fun _ => rfl, by simp, by simp⟩, by simp⟩
  · rename_i e; cases e; rw [paths_pure]
    split
    · dsimp only; split
      · generalize pick _ _ _ = o
        cases o <;> exact hs
      · exact hs
    · exact hs
  · rename_i mv _ _ _ _ nh _ _ _ e; cases e
    have b : isHash mv = false := by cases mv <;> first | rfl | exact (nh _ rfl).elim
    rw [b]
    rcases hx : s.procs[mv.proc]? with _ | x
    · exact hs
    have sx := hs x (List.mem_of_getElem? hx)
    split
    · exact hs
    · cases ‹some x = some _›
      split
      · rename_i c
        refine paths_bind.2 ((paths_grow _ _ l).imp fun _ _ i => seen_set (fun y hy => (hs y hy).mono i) ?_)
        have v : x.view = [] := sx.1.1 c.1
        exact ⟨⟨by simp, fun k hk => by cases hk; rfl, fun M hM => by cases hM; exact c.2.2.1⟩, fun M _ => ⟨fun D g V e => by simp [v] at e, fun V r e => by simp [v] at e⟩⟩
      · exact hs
    · cases ‹some x = some _›
      rcases hM : x.members with _ | M
      · exact hs
      · exact step_logged Γ H E ω _ x M _ s l hs sx hM

/-! ## The host's own calls of the hash -/
abbrev toHash : Empty ⊕ Ask p → Bool | .inr (.inl _) => true | _ => false
abbrev drives : Move p → Bool := fun x => !(x matches .hash _ || x matches .pad _)
theorem calls_each {Q β : Type} {R : Q → Type} {o : Q → Bool} {n : ℕ} (f : Fin n → Prog Q R β) (c : Fin n → ℕ)
    (h : ∀ i, (f i).Calls o (c i)) : (each n f).Calls o (∑ i, c i) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact (h 0).bind_le (fun _ => (ih (fun i => f i.succ) (fun i => c i.succ) fun i => h i.succ).bind_le (b := 0)
      (fun _ => .pure _ 0) le_rfl) le_rfl
/-- Each process has a task that passed the public checks. -/
def Checked (s : State p × Unit) : Prop := ∀ (n : ℕ) (x : Proc p), s.1.procs[n]? = some x → x.task.Ok
theorem host_checked (ω : Coins p) (mv : Move p) (s : State p × Unit) (hs : Checked s) :
    Leaves (fun y => Checked y.2) (host Γ H E ω mv s) := by
  refine leaves_mono (fun y h n x hx => ?_) (leaves_self _)
  cases (change_of_next Γ H E ω (s := s.1) ⟨mv, y.1, h⟩).moved hx with
  | old h1 => exact hs _ _ h1
  | fresh _ _ _ a => exact a
  | @dealt x _ _ h1 => exact hs _ x h1
  | @halted x h1 => exact hs _ x h1
  | @stepped x _ _ hA => exact hs _ x hA.proc
theorem one_le {x : Task p} (h : x.Ok) : 1 ≤ p.T := by
  obtain ⟨⟨a, b, c, -⟩, -⟩ := h; omega
theorem step_calls (ω : Coins p) (n : ℕ) (x : Proc p) (sid : Sid p) (mv : Move p) (s : State p) (ok : sid.1.Ok) :
    (step (Q := Empty) (R := fun _ => Unit) Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω n x sid mv s ()).Calls toHash p.T := by
  have one := one_le ok
  unfold step
  dsimp only
  split
  · trivial
  · trivial
  · refine .ite trivial (Prog.Calls.bind_le (b := 0) (calls_each _ (fun i => if i ∈ p.C ∩ sid.1.com.members then 1 else 0)
      fun i => by split; exacts [.call_one _, trivial]) (fun _ => trivial) ?_)
    rw [add_zero, ← card_filter, filter_mem_eq_inter, univ_inter]
    exact (card_le_card inter_subset_right).trans ok.1.1
  · refine .ite trivial ?_
    split
    · refine .ite (.map (.mono (calls_mapM _ (fun i => ?_) _) (Nat.zero_le _))) trivial
      split
      · exact .ite (calls_foldlM _ (fun _ _ => .map (.call_zero rfl 0)) _ _) trivial
      · trivial
    · trivial
    · exact .map (.mono (.call_one _) one)
    all_goals first | trivial | (split <;> trivial) | (split <;> first | trivial | (split <;> trivial))
theorem host_calls (ω : Coins p) (mv : Move p) (s : State p × Unit) (hs : Checked s) (hm : isHash mv = false) :
    (host Γ H E ω mv s).Calls toHash (p.T * (drives mv).toNat) := by
  obtain ⟨s, ⟨⟩⟩ := s
  unfold host hostPlain answer
  split
  · cases hm
  · rename_i e; cases e; exact .ite (.map (.call_zero rfl _)) trivial
  · trivial
  · trivial
  · rename_i mv _ _ _ _ nh np _ _ e; cases e
    have b : drives mv = true := by cases mv <;> first | rfl | exact (nh _ rfl).elim | exact (np _ rfl).elim
    rw [b, Bool.toNat_true, mul_one]
    rcases hx : s.procs[mv.proc]? with _ | x
    · trivial
    have ok := hs _ x hx
    split
    · trivial
    · cases ‹some x = some _›
      exact .ite (Prog.Calls.bind_le (a := 1) (b := 0) (.call_one _) (fun _ => trivial) (one_le ok)) trivial
    · cases ‹some x = some _›
      rcases x.members with _ | M
      · trivial
      · exact step_calls Γ H E ω _ x _ _ s ok
end Gyre.Reshare.Luck
