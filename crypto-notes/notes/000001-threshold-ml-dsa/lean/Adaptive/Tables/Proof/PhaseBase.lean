import Adaptive.Tables.Statement.Phases
import Adaptive.Tables.Proof.PhaseRel
import Adaptive.Tables.Proof.CellTop
/-! # The games (P, V): their hosts, and the steps of the telescope on fixed tables -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Matrix Reset Quantum.Phases Box
open scoped ENNReal
variable {K G α : Type} {RG : G → Type} {M : Box K} (C : M.Cells)

/-- Two states read a call alike if the same encapsulations may own each of its strings. -/
theorem entry_congr {s s' : M.State} {p : Fin M.ν → M.Place} {x : M.X} (h : ∀ j k, p j = .str k → ∀ e,
    (e ∈ s.seen ∧ M.may s.pub x j e ∧ s.key e = k ↔ e ∈ s'.seen ∧ M.may s'.pub x j e ∧ s'.key e = k)) : s.entry p x = s'.entry p x := by
  refine Prod.ext (funext fun j => ?_) rfl
  cases hj : p j <;> simp only [State.entry, State.symbol, hj]
  rw [pick_congr (h j _ hj)]
theorem host_congr {Z G' : Type} {R' : G' → Type} {pt pt' : M.State → (Fin M.ν → M.Place) → M.X → Z} (dc)
    (up : (y : G) → Prog (G' ⊕ Z) (Two R' fun _ => M.Y) (RG y)) {c : M.Call G} {s : M.State}
    (h : ∀ p x, c = .hash p x → pt s p x = pt' s p x) : host pt dc up c s = host pt' dc up c s := by
  cases c with
  | hash p x => simp only [host]; rw [h p x rfl]
  | _ => rfl
theorem onPoint_empty (s : M.State) : C.onPoint ∅ s = (C.whole s).entry := by
  funext p x; exact entry_congr fun j k _ e => by simp [Cells.whole]
theorem on_ne {P m : ℕ} (V W : Set C.Γ) (h : m ≠ P) : C.onIn P V m = C.onIn P W m := by simp [Cells.onIn, h]
theorem on_eq (P : ℕ) (V : Set C.Γ) : C.onIn P V P = V := by simp [Cells.onIn]
theorem on_univ {P m : ℕ} (h : m ≤ P) : C.onIn P Set.univ m = Set.univ := by
  unfold Cells.onIn; split_ifs <;> first | rfl | omega
/-- All members of the cell count as exposed. -/
def CellOpen (γ : C.Γ) (s : M.State) : Prop := ∀ e, C.cell e = γ → e ∈ (C.whole s).seen
theorem point_insert {γ : C.Γ} (V : Set C.Γ) {s : M.State} {p x} (hc : ¬ C.onHidden (G := G) {γ} s (.hash p x)) :
    C.onPoint (insert γ V) s p x = C.onPoint V s p x := by
  refine entry_congr fun j k hj e => ⟨fun ⟨u, v, w⟩ => ⟨?_, v, w⟩, fun ⟨u, w⟩ => ⟨u.imp_right .inr, w⟩⟩
  by_contra n
  rcases u with u | u | u
  · exact n (.inl u)
  · exact hc ⟨e, u, fun o => n (.inl o), j, hj.trans (congrArg _ w.symm), v⟩
  · exact n (.inr u)
theorem open_hidden {γ : C.Γ} {s : M.State} (o : CellOpen C γ s) (c : M.Call G) : ¬ C.onHidden {γ} s c := by
  rintro ⟨e, u, w⟩
  cases c with
  | hash p x => exact w.1 (o e u)
  | _ => exact w
theorem hidden_insert (γ : C.Γ) (V : Set C.Γ) (s : M.State) (c : M.Call G) :
    C.onHidden (insert γ V) s c ↔ C.onHidden {γ} s c ∨ C.onHidden V s c :=
  ⟨fun ⟨e, u, w⟩ => u.elim (fun u => .inl ⟨e, u, w⟩) fun u => .inr ⟨e, u, w⟩,
    fun u => u.elim (fun ⟨e, u, w⟩ => ⟨e, .inl u, w⟩) fun ⟨e, u, w⟩ => ⟨e, .inr u, w⟩⟩
/-- The calls that expose a cell. -/
def quits (γ : C.Γ) (c : M.Call G) : Prop := (∃ e, C.cell e = γ ∧ c = .sender e) ∨ c = .receiver (C.home γ)
theorem quits_cut {γ : C.Γ} {c : M.Call G} (h : quits C γ c) : Exposure c := h.imp (fun ⟨e, _, u⟩ => ⟨e, u⟩) fun u => ⟨_, u⟩
theorem hidden_strings {V : Set C.Γ} {s : M.State} {c : M.Call G} (h : C.onHidden V s c) : strings c = true := by
  obtain ⟨e, -, w⟩ := h
  cases c with
  | hash p x => obtain ⟨-, j, hj, -⟩ := w; exact decide_eq_true ⟨j, _, hj⟩
  | _ => exact w.elim
theorem cut_not_hidden {V : Set C.Γ} {s : M.State} {c : M.Call G} (h : Exposure c) : ¬ C.onHidden V s c := by
  rintro ⟨e, -, w⟩; rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact w
/-- The hosts and the reading calls of the game (P, V), and its run. -/
abbrev hostsP (P : ℕ) (V : Set C.Γ) (m : ℕ) (b : Bool) := plain (C.onPoint (if b then ∅ else C.onIn P V m)) RG
abbrev haltP (P : ℕ) (V : Set C.Γ) (m : ℕ) : M.State → M.Call G → Prop := C.onHidden (C.onIn P V m)
abbrev runP {S : Regs} (P : ℕ) (V : Set C.Γ) (q : M.Call G → Prop) (t : Tree S (M.Call G) (Call.Reply M RG) α) (s : M.State) (m fr) :=
  phased (hostsP C P V) (haltP C P V) Exposure (strings · = true) q P t s m fr

variable {S : Regs} {ε : Type} (E : (y : G ⊕ (Fin M.ν → M.E ⊕ K) × M.X) → ε → PMF (Two RG (fun _ => M.Y) y × ε))
  (val : ε → Prog (G ⊕ (Fin M.ν → M.E ⊕ K) × M.X) (Two RG fun _ => M.Y) S.V → S.V)
theorem swap_T (γ : C.Γ) (V : Set C.Γ) (P : ℕ) (t : Tree S (M.Call G) (Call.Reply M RG) α) (s : M.State) (ψ) (x : ε) :
    let X (W : Set C.Γ) (q : M.Call G → Prop) := fm (S := twin S) E val (runP C P W q t s 0 false) (Textbook.ind (· = true)) ψ x
    X (insert γ V) (fun _ => False) + X V (quits C γ) = X V (fun _ => False) + X (insert γ V) (quits C γ) := by
  have pt (m) (b : Bool) (s : M.State) (c : M.Call G) (h : ¬ C.onHidden {γ} s c) :
      hostsP (RG := RG) C P (insert γ V) m b c s = hostsP C P V m b c s := by
    refine host_congr _ _ fun p x hc => ?_
    cases b; swap; · rfl
    by_cases hm : m = P
    · simp only [hm, on_eq, Bool.false_eq_true, if_false]; exact point_insert C V (hc ▸ h)
    · rw [on_ne C _ V hm]
  refine swap_quit E val Exposure (strings · = true) (hostsP C P (insert γ V)) (hostsP C P V) (haltP C P (insert γ V)) (haltP C P V) P
    (quit := quits C γ) (dead := CellOpen C γ) (fun x => quits_cut C) (fun m hm => ?_) (fun m b s c o => pt m b s c (open_hidden C o c))
    (fun m s c o => ?_) (fun m b c s o => leaves_mono (host_keeps _ _ _ c s) fun r w e he => ?_) (fun m s c q => ?_)
    (fun m s c u => pt m false s c (cut_not_hidden C u)) (fun s c u => u.elim (hidden_strings C) (hidden_strings C))
    (fun s c u _ => pt P false s c fun w => u ?_) (fun m s c q => ⟨cut_not_hidden C (quits_cut C q), cut_not_hidden C (quits_cut C q)⟩)
    t s 0 false ψ x ((Nat.eq_zero_or_pos P).elim (fun w => .inr ⟨w.symm, rfl⟩) .inl)
  · exact ⟨funext fun b => by simp only [hostsP, on_ne C _ V hm], by simp only [haltP, on_ne C _ V hm]⟩
  · by_cases hm : m = P
    · simp only [haltP, hm, on_eq, hidden_insert, open_hidden C o c, false_or]
    · simp only [haltP, on_ne C _ V hm]
  · obtain ⟨e', u, v⟩ := o e he; exact ⟨e', w.2.2.2 u, v⟩
  · rcases q with ⟨e, he, rfl⟩ | rfl
    · exact fun e' he' => ⟨e, .inl rfl, he.trans he'.symm⟩
    · exact fun e' he' => ⟨e', .inr ((C.dest_cell e').trans (congrArg _ he')), rfl⟩
  · simp only [haltP, on_eq, hidden_insert]; exact .inl w
theorem hidden_empty (s : M.State) (c : M.Call G) : ¬ C.onHidden ∅ s c := fun ⟨_, u, _⟩ => u
/-- The game (P + 1, ∅) reads what the game (P, univ) reads. -/
theorem next_T (P : ℕ) {t : Tree S (M.Call G) (Call.Reply M RG) α} {o ok q d n} (ht : t.Caps o ok q d n) (s u v x) :
    fm (S := twin S) E val (runP C P Set.univ (fun _ => False) t s 0 false) (Textbook.ind (· = true)) (pair u v) x =
      fm (S := twin S) E val (runP C (P + 1) ∅ (fun _ => False) t s 0 false) (Textbook.ind (· = true)) (pair u v) x := by
  have same (m) (hm : m < P + 1) : C.onIn (P + 1) ∅ m = C.onIn P Set.univ m := by
    rw [on_univ C (Nat.lt_succ_iff.1 hm)]; exact if_pos hm
  refine next_phase E val Exposure _ _ _ _ _ P (fun m hm => funext fun b => ?_) (fun m hm => ?_) ?_ (fun s c => ?_) ht 0 P.succ_pos _ _ _ _ _
  · simp only [hostsP, same m hm]
  · simp only [haltP, same m hm]
  · simp only [hostsP, on_eq, ite_self]
  · simp only [haltP, on_eq]; exact hidden_empty C s c
/-- The game (0, ∅) never reads |0> - |1>. -/
theorem zero_T {t : Tree S (M.Call G) (Call.Reply M RG) α} {o ok q d n} (ht : t.Caps o ok q d n) (s ψ x) :
    fm (S := twin S) E val (runP C 0 ∅ (fun _ => False) t s 0 false) (Textbook.ind (· = true)) (pair ψ ψ) x = 0 := by
  rw [one_host E val Exposure _ _ _ 0 (by simp only [hostsP, on_eq, ite_self])
    (fun s c => by simp only [haltP, on_eq]; exact hidden_empty C s c) ht false s ψ ψ x]
  simp [Textbook.M, mass]
/-- With at most F cuts, the run with the bit between the symbol game and the table game reads no more than the game
(F, univ): nothing on a tangled state, and else the same. -/
theorem dual_T (F : ℕ) {t : Tree S (M.Call G) (Call.Reply M RG) α} (hc : Tree.Cuts Exposure (strings · = true) t false F) (s ψ x) :
    fm (S := twin S) E val (dual (fun b => if b then plain (fun s => (C.whole s).entry) RG else plain (fun s => symbols (C.whole s)) RG)
      C.covered t s) (Textbook.ind (· = true)) (pair ψ ψ) x ≤ if ¬ Distinct s.pub then 0 else
    fm (S := twin S) E val (runP C F Set.univ (fun _ => False) t s 0 false) (Textbook.ind (· = true)) (pair ψ ψ) x := by
  have keep (pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X) (c s) :
      Leaves (fun r => r.2.Tangled ↔ State.Tangled s) (plain pt RG c s) :=
    leaves_mono (host_keeps _ _ _ c s) fun r u => by simp only [State.Tangled, Distinct, u.1, u.2.1]
  by_cases g : s.Tangled
  · rw [dual_gap, gap_zero E val _ (I := State.Tangled) (fun c s i => host_congr _ _ fun p x _ => by
        unfold symbols; rw [if_pos (show (C.whole s).Tangled from i)])
      (fun c s i => leaves_mono (keep _ c s) fun r u => u.2 i) t s ψ x g, zero_mul]
    exact zero_le
  rw [if_neg fun u => g (.inr u)]
  let h (b : Bool) := plain (C.onPoint (if b then ∅ else Set.univ)) RG
  have one (a : Bool → _) (hl) := phased_dual E val Exposure (strings · = true) a hl (fun _ => a) (fun _ => hl) F (fun _ _ => rfl)
    (fun _ _ => rfl) hc (n := 0) (by omega) s (pair ψ ψ) x
  have two := phased_dual E val Exposure (strings · = true) h (C.onHidden Set.univ) (hostsP C F Set.univ) (haltP C F Set.univ) F
    (fun m hm => funext fun b => by simp only [hostsP, h, on_univ C hm]) (fun m hm => by simp only [haltP, on_univ C hm]) hc (n := 0)
    (by omega) s (pair ψ ψ) x
  refine le_of_eq ((one _ _).symm.trans (Eq.trans ?_ ((one h _).trans two.symm)))
  refine dead_same E val _ _ _ _ _ _ F (dead := (¬ ·.Tangled)) _ (fun m b s c i => ?_) (fun m s c i => ?_) (fun m b c s i => ?_) t s 0 false _ x g
  · cases b
    · refine host_congr _ _ fun p x _ => ?_
      unfold symbols; rw [if_neg (show ¬ (C.whole s).Tangled from i)]
      exact entry_congr fun j k _ e => by simp [Cells.whole]
    · exact host_congr _ _ fun p x _ => (congrFun₂ (onPoint_empty C s) p x).symm
  · exact ⟨fun ⟨_, e, u⟩ => ⟨e, trivial, u⟩, fun ⟨e, _, u⟩ => ⟨i, e, u⟩⟩
  · cases b <;> exact leaves_mono (keep _ c s) fun r u w => i (u.1 w)
end Adaptive.Tables
