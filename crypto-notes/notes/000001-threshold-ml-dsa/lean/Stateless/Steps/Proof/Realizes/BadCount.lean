import Stateless.Steps.Proof.Realizes.Grow
/-! # The counted points of an operation

The ideal answer to an operation reads at most `Op.cost` counted points of the main table. So a potential on the tables that rises by
at most `δ` at a counted point rises by at most `Q δ` in a run whose operations cost `Q`. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open scoped ENNReal
open Nunatak.Engine (B32 B64)

section General
variable {Q α β ι σ : Type} {R : Q → Type} {o : Q → Bool}
theorem calls_foldlM {f : β → ι → Prog Q R β} {k : ℕ} (hf : ∀ b i, (f b i).Calls o k) (l : List ι) (b : β) :
    (l.foldlM f b).Calls o (l.length * k) := by
  induction l generalizing b with
  | nil => exact .pure _ _
  | cons i l ih => exact (hf b i).bind_le ih (by rw [List.length_cons]; ring_nf; rfl)
/-- A potential that rises by at most `c x * δ` in the mean at a call `x`, on states of an invariant with a budget. -/
theorem mean_lawWith_le_spent {h : (x : Q) → σ → PMF (R x × σ)} {Ψ : σ → ℝ≥0∞} {δ : ℝ≥0∞} {Inv : ℕ → σ → Prop} {c : Q → ℕ}
    (hi : ∀ x s n, c x ≤ n → Inv n s → ∀ r ∈ (h x s).support, Inv (n - c x) r.2)
    (hh : ∀ x s n, c x ≤ n → Inv n s → mean (h x s) (fun r => Ψ r.2) ≤ Ψ s + c x * δ)
    {p : Prog Q R α} {n : ℕ} (hp : p.Spent c n) {s : σ} (hs : Inv n s) :
    mean (lawWith h p s) (fun r => Ψ r.2) ≤ Ψ s + n * δ := by
  induction p generalizing s n with
  | ret a => exact (mean_pure _ _).le.trans le_self_add
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b _ => ih b (hp b) hs)
  | ask x k ih =>
    calc _ = mean (h x s) fun r => mean (lawWith h (k r.1) r.2) fun r => Ψ r.2 := mean_bind _ _ _
      _ ≤ mean (h x s) fun r => Ψ r.2 + (n - c x : ℕ) * δ := mean_mono _ fun r hr => ih r.1 (hp.2 _) (hi x s n hp.1 hs r hr)
      _ ≤ Ψ s + c x * δ + (n - c x : ℕ) * δ := by rw [mean_add_const]; gcongr; exact hh x s n hp.1 hs
      _ = Ψ s + n * δ := by rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hp.1]

variable {P : Setup} {Memo : Type} {h : Hook P Q R Memo} (hr : ∀ x, (h.ro x).Calls o 1)
include hr
theorem calls_weightsAt (VP h₀ : B64) : (weightsAt h VP h₀).Calls o 1 := (hr _).bind fun _ => .pure _ 0
theorem calls_chain (salt : B32) (VP : B64) (lv) : (chain h salt VP lv).Calls o 12 :=
  (hr _).bind (b := 11) fun _ => (calls_weightsAt hr _ _).bind (b := 10) fun _ =>
    (calls_foldlM (k := 2) (fun _ _ => (hr _).bind fun _ => (hr _).bind fun _ => .pure _ 0) _ _).bind fun _ => .pure _ 0
variable (hd : ∀ x, (h.draw x).Calls o 0)
include hd
theorem calls_prove (k₁ k₂ : KeyName) (salt : B32) (VP : B64) (T₁ T₂ : Side) : (prove h k₁ k₂ salt VP T₁ T₂).Calls o 12 :=
  (hd _).bind (b := 12) fun _ => (hd _).bind (b := 12) fun _ => (calls_chain hr _ _ _).bind fun _ => .pure _ 0
theorem calls_verifyTwo (k₂ : KeyName) (salt : B32) (VP : B64) (ms : Levels P) (T : Side) :
    (verifyTwo h k₂ salt VP ms T).Calls o 12 :=
  (hd _).bind (b := 12) fun _ => (calls_chain hr _ _ _).bind fun _ => .pure _ 0
end General

variable {P : Setup}
/-- The calls of the tables that count as calls of the oracles. -/
def Base.counts : Base P → Bool | .inl x => x.counts | .inr _ => false
/-- A step of the ideal answers reads at most `n` counted points. -/
structure Step.Reads {α : Type} (p : Step P α) (n : ℕ) : Prop where calls : ∀ g, (p.run g).Calls Base.counts n
namespace Step.Reads
variable {α β : Type} {p p' : Step P α} {a b n : ℕ} {f : α → Step P β}
theorem mono (h : p.Reads a) (l : a ≤ b) : p.Reads b := ⟨fun g => (h.1 g).mono l⟩
theorem ret (v : α) : Step.Reads (pure v : Step P α) n := ⟨fun _ => trivial⟩
theorem bind (h : p.Reads a) (hf : ∀ v, (f v).Reads b) : (p >>= f).Reads (a + b) := ⟨fun g => (h.1 g).bind fun r => (hf r.1).1 r.2⟩
theorem first (h : p.Reads n) (hf : ∀ v, (f v).Reads 0) : (p >>= f).Reads n := h.bind hf
theorem next (h : p.Reads 0) (hf : ∀ v, (f v).Reads n) : (p >>= f).Reads n := (h.bind hf).mono (Nat.zero_add n).le
theorem map {f : α → β} (h : p.Reads n) : (f <$> p).Reads n := ⟨fun g => (h.1 g).bind fun _ => .pure _ 0⟩
theorem lift {q : OnBase P α} (h : q.Calls Base.counts n) : Step.Reads (liftM q : Step P α) n := ⟨fun g => by
  rw [st_lift]; exact h.map⟩
theorem cond {c : Prop} [Decidable c] (h : p.Reads n) (h' : p'.Reads n) : (if c then p else p').Reads n := by split <;> assumption
theorem gets : Step.Reads (get : Step P _) 0 := ⟨fun _ => trivial⟩
theorem sets (g : Log P × Kept P) : Step.Reads (set g : Step P _) 0 := ⟨fun _ => trivial⟩
theorem modifies (f : Log P × Kept P → Log P × Kept P) : Step.Reads (modify f : Step P _) 0 := ⟨fun _ => trivial⟩
theorem clashes : Step.Reads (clash : Step P _) 0 := ⟨fun _ => trivial⟩
theorem stores (VP : B64) (ρ : Proof P) : Step.Reads (keep VP ρ) 0 := ⟨fun _ => trivial⟩
end Step.Reads
theorem calls_pt (x : Pt P) : (pt x).Calls Base.counts 1 := .call_one _
theorem calls_free {x : Pt P} (h : x.counts = false) : (pt x).Calls Base.counts 0 :=
  Prog.Calls.call_zero (R := Base.Reply P) (o := Base.counts) (x := .inl x) h _
theorem calls_pub (x : Call P) : (pub x).Calls Base.counts 1 := .call_one _
theorem calls_cell (x : Cell P) : (cell x).Calls Base.counts 0 := .call _

section Answers
open Step.Reads
variable (J : Party) (held : Held P)
theorem calls_simTwo (k₁ k₂ V₀ VP T₁ T₂) : (simTwo held k₁ k₂ V₀ VP T₁ T₂).Calls Base.counts 12 :=
  (calls_free rfl).bind (b := 12) fun _ => (calls_chain (h := open' held) calls_pub _ _ _).bind fun _ => .pure _ 0
theorem calls_simOne (k₁ k₂ V₀ VP T₁ T₂) : (simOne held k₁ k₂ V₀ VP T₁ T₂).Calls Base.counts 12 :=
  (calls_cell _).bind (b := 12) fun _ => (calls_pt _).bind (b := 11) fun _ =>
    (calls_weightsAt (h := open' held) calls_pub _ _).bind (b := 10) fun _ =>
    (Prog.Calls.each (a := 2) fun _ => (calls_pt _).bind fun _ => (calls_pub _).map).bind (b := 0) fun _ =>
    (calls_free rfl).bind fun _ => .pure _ 0
theorem reads_padOf (i l V b) : (padOf J held i l V b).Reads 0 :=
  .cond (ret _) ((lift (calls_free rfl)).next fun _ => gets.next fun _ => (modifies _).next fun _ => ret _)
theorem reads_viewOf (y V V₀ k sh) : (viewOf J held y V V₀ k sh).Reads 1 :=
  .cond (lift (calls_pub _)) ((lift (calls_cell _)).next fun _ => (lift (calls_pt _)).first fun _ => gets.next fun _ =>
    .cond ((sets _).next fun _ => ret _) (.cond (ret _) (clashes.next fun _ => ret _)))
theorem reads_proveAt (k₁ k₂ V₀ VP T₁ T₂) : (proveAt J held k₁ k₂ V₀ VP T₁ T₂).Reads 12 := by
  refine .cond (lift (calls_prove (h := open' held) calls_pub (fun _ => .pure _ _) ..)) (gets.next fun g => ?_)
  split
  · exact .cond (ret _) (clashes.next fun _ => ret _)
  · exact .cond (.cond ((lift (calls_simTwo ..)).first fun _ => (stores ..).next fun _ => ret _)
      ((lift (calls_simOne ..)).first fun _ => (modifies _).next fun _ => (stores ..).next fun _ => ret _))
      (clashes.next fun _ => ret _)
theorem reads_firstAt (k₁ VP c T) : (firstAt J held k₁ VP c T).Reads 1 := by
  refine .cond (lift ((calls_weightsAt (h := open' held) calls_pub _ _).bind fun _ => .pure _ 0)) (gets.next fun g => ?_)
  split
  · exact .cond (ret _) (clashes.next fun _ => ret _)
  · exact clashes.next fun _ => ret _
theorem reads_secondAt (k₂ V₀ VP ms T) : (secondAt J held k₂ V₀ VP ms T).Reads 12 := by
  refine .cond (lift (calls_verifyTwo (h := open' held) calls_pub (fun _ => .pure _ _) ..)) (gets.next fun g => ?_)
  split
  · exact .cond (ret _) (clashes.next fun _ => ret _)
  · exact clashes.next fun _ => ret _
/-- **The cost of an operation bounds its counted points.** -/
theorem reads_answer (Memo : Type) (x : Core P) : (answer J held x).Reads (Op.cost (Memo := Memo) (.inl x)) := by
  cases x with
  | ro x => exact lift (calls_pub x)
  | stream j V => exact .cond (lift (.call _)) (ret _)
  | issue x => exact .cond (ret _) ((lift (calls_cell _)).next fun _ => (modifies _).next fun _ => ret _)
  | check x t =>
    exact .cond (ret _) ((lift (calls_cell _)).next fun _ => gets.next fun _ => .cond (ret _) ((modifies _).next fun _ => ret _))
  | «seal» i l V b => exact (reads_padOf ..).map
  | «unseal» i l V c => exact (reads_padOf ..).map
  | etaMac j V η =>
    refine .cond (ret _) ((lift (calls_free rfl)).next fun _ => (lift (calls_cell _)).next fun _ => gets.next fun g => ?_)
    split
    · exact (modifies _).next fun _ => ret _
    · exact .cond (ret _) (clashes.next fun _ => ret _)
  | etaCheck j V η t =>
    refine .cond (ret _) (gets.next fun g => ?_)
    split
    · exact clashes.next fun _ => ret _
    · exact .cond (lift (calls_free rfl)).map ((modifies _).next fun _ => ret _)
  | proveD => exact reads_proveAt ..
  | proveE => exact (reads_viewOf ..).bind fun _ => (reads_proveAt ..).map
  | first => exact reads_firstAt ..
  | secondD => exact reads_secondAt ..
  | secondE => exact (reads_viewOf ..).bind fun _ => (reads_secondAt ..).map
/-- The same for the program that a step runs. -/
theorem calls_answer (Memo : Type) (x : Core P) (g : Log P × Kept P) :
    ((answer J held x).run g).Calls Base.counts (Op.cost (Memo := Memo) (.inl x)) := (reads_answer J held Memo x).1 g
end Answers

/-- **A potential on the tables**, with an invariant whose budget counts the counted points left. -/
theorem mean_ideal_le {J : Party} {held : Held P} {Cl : Table P → B64 → Inst P → Prop} {Memo τ α : Type}
    (e : (x : Ext P Memo) → τ → PMF (Ext.Reply P x × τ)) {Ψ : Tabs P → ℝ≥0∞} {δ : ℝ≥0∞} {Inv : ℕ → Tabs P → Prop}
    (mono : ∀ m n β, m ≤ n → Inv n β → Inv m β)
    (hi : ∀ z β n, z.counts.toNat ≤ n → Inv n β → ∀ r ∈ (base Cl z β).support, Inv (n - z.counts.toNat) r.2)
    (hh : ∀ z β n, z.counts.toNat ≤ n → Inv n β → mean (base Cl z β) (fun r => Ψ r.2) ≤ Ψ β + z.counts.toNat * δ)
    {p : Code P Memo α} {Q : ℕ} (hp : p.Spent Op.cost Q) {σ : St P} (hs : Inv Q σ.2) (t : τ) :
    mean (lawWith (world (ideal J held Cl) e) p (σ, t)) (fun r => Ψ r.2.1.2) ≤ Ψ σ.2 + Q * δ := by
  refine mean_lawWith_le_spent (Ψ := fun u : St P × τ => Ψ u.1.2) (Inv := fun n u => Inv n u.1.2) (fun x u n l i r hr => ?_)
    (fun x u n l i => ?_) hp (s := (σ, t)) hs
  · rcases x with x | x <;> obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
      obtain ⟨m, k⟩ := lawWith_inv_calls (Inv := fun m β => Inv (m + (n - Op.cost (Memo := Memo) (.inl x))) β)
        (fun z β m l' i' y hy => by
          have := hi z β _ (l'.trans (Nat.le_add_right _ _)) i' y hy
          rwa [Nat.sub_add_comm l'] at this)
        (calls_answer J held Memo x u.1.1).law (s := u.1.2) (by rwa [Nat.add_sub_cancel' l]) w hw
      exact mono _ _ _ (Nat.le_add_left _ _) k
    · exact i
  · rcases x with x | x
    · simp only [world, ideal, under, mean_map]
      exact mean_lawWith_le_calls hi hh (calls_answer J held Memo x u.1.1).law ((calls_answer J held Memo x u.1.1).mono l).law i
    · simp only [world, mean_map, mean_const]
      exact le_self_add
end Stateless.Steps.Ops
