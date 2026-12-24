import MoulinMajority.Sealed.Identify.Proof.FindRowBase
import MoulinMajority.Sealed.Identify.Proof.FindSplitCode
import Common.Hops.Proof.LawVia
/-! # Means along the coordinator's code, where each call gets its worst answer -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Row
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sealed.Identify.Split
open scoped ENNReal
variable {G : Setup} {V α β Q : Type} {D : Form G V} {R : Q → Type} {k : ℕ} {c : ℝ≥0∞}

abbrev all (D : Form G V) : Fair D := fun _ _ => True
theorem top_bind (Φ : β → ℝ≥0∞) (p : Prog Q R α) (f : α → Prog Q R β) : top Φ (p.bind f) = top (fun a => top Φ (f a)) p := by
  induction p with
  | ret a => rfl
  | draw q κ ih => exact congrArg (avg q) (funext ih)
  | ask x κ ih => exact congrArg iSup (funext ih)
theorem pre_bind (Ψ : Shot G → Dig → Fn G → β → ℝ≥0∞) (Φ : β → ℝ≥0∞) (p : Prog (Q ⊕ Shot G) (Two R fun _ => Dig) α) (f : α → Prog _ _ β) :
    pre k Ψ Φ (p.bind f) = pre k (fun s u F a => top (Ψ s u F) (f a)) (fun a => pre k Ψ Φ (f a)) p := by
  induction p with
  | ret a => rfl
  | draw q κ ih => exact congrArg (avg q) (funext ih)
  | ask x κ ih =>
    rcases x with x | x
    · exact congrArg iSup (funext ih)
    · show ite _ _ _ = ite _ _ _
      split_ifs
      exacts [congrArg (avg _) (funext fun u => congrArg (avg _) (funext fun F => top_bind ..)), congrArg iSup (funext ih)]
theorem top_le {Φ : α → ℝ≥0∞} (h : ∀ a, Φ a ≤ c) (p : Prog Q R α) : top Φ p ≤ c := by
  induction p with
  | ret a => exact h a
  | draw q κ ih => exact (avg_le_avg fun b _ => ih b).trans (avg_const ..).le
  | ask x κ ih => exact iSup_le ih
theorem pre_moves {Ψ : Shot G → Dig → Fn G → α → ℝ≥0∞} {Φ : α → ℝ≥0∞} (h : ∀ a, Φ a ≤ c) (p : Prog Q R α) :
    pre k Ψ Φ (p.via fun m => (.ask (.inl m) .ret : Prog (Q ⊕ Shot G) (Two R fun _ => Dig) _)) ≤ c := by
  induction p with
  | ret a => exact h a
  | draw q κ ih => exact (avg_le_avg fun b _ => ih b).trans (avg_const ..).le
  | ask x κ ih => exact iSup_le ih
/-- The same mean on the coordinator's own code. -/
def lead (k : ℕ) (Ψ : Shot G → Dig → Fn G → α → ℝ≥0∞) (Φ : α → ℝ≥0∞) : Code D α → ℝ≥0∞
  | .ret a => Φ a
  | .draw p κ => avg p fun b => lead k Ψ Φ (κ b)
  | .ask (.inl _) κ => ⨆ r, lead k Ψ Φ (κ r)
  | .ask (.inr x) κ => (x.2.salt.filter (·.h.no = k)).elim (⨆ a, lead k Ψ Φ (κ a)) fun s =>
      ⨆ a : Answer G, avg (unif Dig) fun u => avg (unif (Fn G)) fun F => top (Ψ s u F) (κ { a with salt := u })
theorem lead_bind (Ψ : Shot G → Dig → Fn G → β → ℝ≥0∞) (Φ : β → ℝ≥0∞) (p : Code D α) (f : α → Code D β) :
    lead k Ψ Φ (p.bind f) = lead k (fun s u F a => top (Ψ s u F) (f a)) (fun a => lead k Ψ Φ (f a)) p := by
  induction p with
  | ret a => rfl
  | draw q κ ih => exact congrArg (avg q) (funext ih)
  | ask x κ ih =>
    rcases x with x | x
    · exact congrArg iSup (funext ih)
    · show Option.elim _ _ _ = Option.elim _ _ _
      generalize x.2.salt.filter (·.h.no = k) = o
      cases o
      exacts [congrArg iSup (funext ih), congrArg iSup (funext fun a => congrArg (avg _) (funext fun u => congrArg (avg _) (funext fun F => top_bind ..)))]
variable {σ : Type} (act : Held G × Seen G V → σ → Prog (Threshold.Move (layered D)) Threshold.Move.Reply (Answer G × σ))
abbrev hand : (x : Threshold.Move (layered D) ⊕ Held G × Seen G V) → σ → Opened D (Two Threshold.Move.Reply (fun _ => Answer G) x × σ)
  | .inl x, s => .ask (.inl x) fun y => .ret (y, s)
  | .inr x, s => do
    let y ← (act x s).via fun m => .ask (.inl m) .ret
    x.2.salt.elim (pure y) fun u => .ask (.inr u) fun v => .ret ({ y.1 with salt := v }, y.2)
theorem top_serve (Φ : α → ℝ≥0∞) (p : Code D α) : ∀ s, top (fun y => Φ y.1) (p.serve (hand act) s) ≤ top Φ p := by
  induction p with
  | ret a => exact fun _ => le_rfl
  | draw q κ ih => exact fun s => avg_le_avg fun b _ => ih b s
  | ask x κ ih =>
    intro s
    refine (top_bind _ (hand act x s) _).trans_le (top_le (fun r => ?_) _)
    exact (ih r.1 r.2).trans (le_iSup (fun r => top Φ (κ r)) r.1)
theorem lead_serve (Ψ : Shot G → Dig → Fn G → α → ℝ≥0∞) (Φ : α → ℝ≥0∞) (p : Code D α) :
    ∀ s, pre k (fun x u F y => Ψ x u F y.1) (fun y => Φ y.1) (p.serve (hand act) s) ≤ lead k Ψ Φ p := by
  induction p with
  | ret a => exact fun _ => le_rfl
  | draw q κ ih => exact fun s => avg_le_avg fun b _ => ih b s
  | ask x κ ih =>
    rcases x with x | ⟨m, v⟩
    · exact fun s => iSup_mono fun r => ih r s
    intro s
    refine (pre_bind ..).trans_le ((pre_bind ..).trans_le (pre_moves (fun y => ?_) _))
    show _ ≤ Option.elim _ _ _
    cases e : v.salt with
    | none => exact (ih y.1 y.2).trans (le_iSup (fun a => lead k Ψ Φ (κ a)) y.1)
    | some u =>
      show ite _ _ _ ≤ _
      split_ifs with n
      · rw [Option.filter_some, if_pos (decide_eq_true n)]
        exact le_iSup_of_le y.1 (avg_le_avg fun w _ => avg_le_avg fun F _ => top_serve act _ _ _)
      · rw [Option.filter_some, if_neg (by simpa using n)]
        exact iSup_le fun w => (ih _ y.2).trans (le_iSup (fun a => lead k Ψ Φ (κ a)) _)
theorem top_walk {Φ : α → ℝ≥0∞} {P : α → Trace G → Prop} (h : ∀ a L, P a L → Φ a ≤ c) (p : Code D α) : ∀ L, Walk (all D) p L P → top Φ p ≤ c := by
  induction p with
  | ret a => exact fun L u => h a L u
  | draw q κ ih => exact fun L u => (avg_le_avg fun b m => ih b L (u b m)).trans (avg_const ..).le
  | ask x κ ih =>
    rcases x with x | x
    exacts [fun L u => iSup_le fun r => ih r L (u r trivial), fun L u => iSup_le fun a => ih a _ (u a)]
theorem reply_some (x : Threshold.Move (layered D)) : Nonempty x.Reply := by
  rcases x with z | _ | _ | ⟨_, x⟩
  exacts [⟨(Oracle.law G z).support_nonempty.some⟩, ⟨none⟩, ⟨none⟩, x.elim]
theorem walk_ends (a₀ : Answer G) {P : α → Trace G → Prop} (p : Code D α) : ∀ L, Walk (all D) p L P → ∃ a L', P a L' ∧ L ⊆ L' := by
  induction p with
  | ret a => exact fun L u => ⟨a, L, u, List.Subset.refl _⟩
  | draw q κ ih => exact fun L u => ih _ L (u _ q.support_nonempty.some_mem)
  | ask x κ ih =>
    rcases x with x | x
    · exact fun L u => ih _ L (u (reply_some x).some trivial)
    · intro L u
      obtain ⟨a, L', y, z⟩ := ih a₀ _ (u a₀)
      refine ⟨a, L', y, fun w m => z ?_⟩
      cases x.2.salt
      exacts [m, .tail _ m]
theorem lead_walk {Ψ : Shot G → Dig → Fn G → α → ℝ≥0∞} {Φ : α → ℝ≥0∞} {P : α → Trace G → Prop}
    (h : ∀ a L, P a L → (∀ x ∈ L, x.1.h.no ≠ k) ∧ Φ a ≤ c) (p : Code D α) : ∀ L, Walk (all D) p L P → lead k Ψ Φ p ≤ c := by
  induction p with
  | ret a => exact fun L u => (h a L u).2
  | draw q κ ih => exact fun L u => (avg_le_avg fun b m => ih b L (u b m)).trans (avg_const ..).le
  | ask x κ ih =>
    rcases x with x | x
    · exact fun L u => iSup_le fun r => ih r L (u r trivial)
    intro L u
    show Option.elim _ _ _ ≤ _
    cases e : x.2.salt.filter (·.h.no = k) with
    | none => exact iSup_le fun a => ih a _ (u a)
    | some s =>
      refine iSup_le fun a => ?_
      obtain ⟨e₁, e₂⟩ := Option.filter_eq_some_iff.1 e
      obtain ⟨b, L', y, z⟩ := walk_ends a _ _ (u a)
      rw [e₁] at z
      exact ((h b L' y).1 _ (z (.head _)) (of_decide_eq_true e₂)).elim

/-! ## Code with state -/
def Top (Φ : α → Held G → ℝ≥0∞) (p : Coordinator D α) (m : Held G) : ℝ≥0∞ := top (fun r => Φ r.1 r.2) (p m)
def Lead (k : ℕ) (Ψ : Shot G → Dig → Fn G → α → Held G → ℝ≥0∞) (Φ : α → Held G → ℝ≥0∞) (p : Coordinator D α) (m : Held G) : ℝ≥0∞ :=
  lead k (fun s u F r => Ψ s u F r.1 r.2) (fun r => Φ r.1 r.2) (p m)
variable {p : Coordinator D α} {f : α → Coordinator D β} {m : Held G} {L : Trace G}
theorem Top.bind (Φ : β → Held G → ℝ≥0∞) : Top Φ (p >>= f) m = Top (fun a => Top Φ (f a)) p m := top_bind ..
theorem Lead.bind (Ψ : Shot G → Dig → Fn G → β → Held G → ℝ≥0∞) (Φ : β → Held G → ℝ≥0∞) :
    Lead k Ψ Φ (p >>= f) m = Lead k (fun s u F a => Top (Ψ s u F) (f a)) (fun a => Lead k Ψ Φ (f a)) p m := lead_bind ..
theorem Top.gives {Φ : α → Held G → ℝ≥0∞} {P} (h : Split.Gives (all D) p m L P) (u : ∀ a m' L', P a m' L' → Φ a m' ≤ c) : Top Φ p m ≤ c :=
  top_walk (P := fun r : α × Held G => P r.1 r.2) (fun r L => u r.1 r.2 L) (p m) L h
theorem Lead.gives {Ψ} {Φ : α → Held G → ℝ≥0∞} {P} (h : Split.Gives (all D) p m [] P) (u : ∀ a m' L', P a m' L' → (∀ x ∈ L', x.1.h.no ≠ k) ∧ Φ a m' ≤ c) :
    Lead k Ψ Φ p m ≤ c := lead_walk (P := fun r : α × Held G => P r.1 r.2) (fun r L => u r.1 r.2 L) (p m) [] h
theorem Top.keeps {Φ : β → Held G → ℝ≥0∞} {P} (h : Split.Keeps (all D) p P) (u : ∀ a m', P a → m'.salts = m.salts → m'.shown = m.shown → Top Φ (f a) m' ≤ c) :
    Top Φ (p >>= f) m ≤ c := (Top.bind Φ).trans_le (Top.gives (h m []) fun a m' _ x => u a m' x.1 x.2.1 x.2.2.1)
theorem Top.drawn {Φ : β → Held G → ℝ≥0∞} (q : PMF α) : Top Φ (drawn q >>= f) m = avg q fun a => Top Φ (f a) m := rfl
end MoulinMajority.Sealed.Identify.Row
