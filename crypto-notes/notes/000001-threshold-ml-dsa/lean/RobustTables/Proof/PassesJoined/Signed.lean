import RobustTables.Proof.PassesJoined.Watch
import RobustTables.Proof.Blame.Signed

/-! # Signatures rarely fail -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
open RobustTables.Sworn (under_inv)
open RobustTables.Blame.Signing (logged_key logged_signed safely_inv safe_lift mem_each)
set_option linter.unusedSectionVars false
namespace Signing
section Tower
variable {Z τ α β : Type} {A : Z → Type} (ex : (z : J.Extra C) → Prog Z A z.Val) (H : (z : Z) → τ → PMF (A z × τ))
/-- The calls that sign nothing. -/
def Unsigned : (Z ⊕ J.Y.Γ.Call p.N) ⊕ Groups.Act (J.accounting C) → Prop | .inl (.inr (.sign ..)) => False | _ => True
theorem safe_talk {Z' : Type} {V : Z' → Type} {ok : Z' → Prop} {hash : ℕ → J.Y.Dg → (J.accounting C).Part → Prog Z' V (J.Y.Dg × (J.accounting C).Coins)}
    (h : ∀ r d e, Safely ok (fun _ => True) (hash r d e)) (S : J.toJoint.Statement) (n d t) :
    Safely ok (fun _ => True) (Checks.talk (G := (J.accounting C).toChecks) S hash (fun t => sample (Accounting.drawn S t)) n d t) := by
  induction n generalizing d t with
  | zero => trivial
  | succ n ih => exact (Blame.Safely.sample _).bind fun e _ => (h ..).bind fun a _ => Blame.Safely.ite (fun _ => trivial) fun _ => ih ..
theorem tower_signed {z} (h : Unsigned z) (u : Log J C × Keys J.Y × τ) : ∀ r ∈ (tower ex H z u).support,
    r.2.2.1.signed = u.2.1.signed ∧ r.2.2.1.key = u.2.1.key := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  refine safely_inv (ok := fun z => ∀ j m, z ≠ .inr (.sign j m)) (I := fun s : Keys J.Y × τ => s.1.signed = u.2.1.signed ∧ s.1.key = u.2.1.key) (P := fun _ => True)
    (fun z s a i r hr => let ⟨b, c⟩ := logged_signed H a s r hr; ⟨b.trans i.1, c.trans i.2⟩) ?_ ⟨rfl, rfl⟩ y hy
  rcases z with z | z
  · exact ⟨by rintro j m rfl; exact h, fun _ => trivial⟩
  · cases z with
    | prove => exact (safe_talk (fun _ _ _ => safe_lift (fun _ _ _ => nofun) _) ..).bind fun _ _ => trivial
    | answer => exact fun _ => trivial
variable (b : Keys J.Y) (j : p.Party) (W : α → Bytes → Prop) (δ : ℝ≥0∞)
/-- The code signs a text for which its result does not meet `W` with a chance of at most `δ`. -/
def Seldom (c : J.Over C Z A α) : Prop := ∀ u : Log J C × Keys J.Y × τ, u.2.1.signed = b.signed → u.2.1.key = b.key →
  mean (lawWith (tower ex H) c u) (fun r => ind (∃ m, r.2.2.1.signed = (j, m) :: b.signed ∧ ¬ W r.1 m)) ≤ δ
variable {ex H b j W δ}
theorem Seldom.pure (a : α) : Seldom ex H b j W δ (pure a) := fun u e _ =>
  (mean_pure _ _).le.trans ((ind_neg fun ⟨_, x, _⟩ => List.cons_ne_self _ _ (x.symm.trans e)).le.trans zero_le)
theorem Seldom.after {c : J.Over C Z A β} (hc : Safely Unsigned (fun _ => True) c) {f : β → J.Over C Z A α} (h : ∀ a, Seldom ex H b j W δ (f a)) :
    Seldom ex H b j W δ (c >>= f) := fun u e k => by
  rw [mean_lawWith_seq]
  refine mean_le _ fun r hr => ?_
  have := safely_inv (I := fun s : Log J C × Keys J.Y × τ => s.2.1.signed = b.signed ∧ s.2.1.key = b.key)
    (fun z s a i r hr => let ⟨x, y⟩ := tower_signed ex H a s r hr; ⟨x.trans i.1, y.trans i.2⟩) hc ⟨e, k⟩ r hr
  exact h r.1 r.2 this.1 this.2
theorem Seldom.sign {m : Bytes} (f : Option J.Y.Γ.Sig → α) (rare : mean (J.Y.Γ.sign (b.key j).2 m) (fun o => ind (¬ ∃ σ ∈ o, J.Y.Γ.checks (b.key j).1 m σ)) ≤ δ)
    (good : ∀ σ, J.Y.Γ.checks (b.key j).1 m σ → W (f (some σ)) m) : Seldom ex H b j W δ (f <$> service (.sign j m)) := fun ⟨L, b', t⟩ e k => by
  rw [mean_lawWith_map, Knitting.tower_sign, mean_map, show b'.key = b.key from k]
  refine (mean_mono _ fun o _ => ind_mono fun ⟨m', x, y⟩ ⟨σ, a, c⟩ => y ?_).trans rare
  obtain rfl : m = m' := (Prod.mk.inj (List.cons.inj x).1).2
  cases a
  exact good σ c
theorem safe_port (c : Prog Z A α) : Safely (Unsigned (J := J) (C := C)) (fun _ => True) (port c) :=
  Blame.Watching.safely_via (ok := fun | .inl _ => True | .inr _ => False) (k := fun z => call (R := Two (Two A _) _) (.inl z))
    (by rintro (z | z) e; exacts [⟨trivial, fun _ => trivial⟩, e.elim]) (safe_lift (fun _ => trivial) c)
variable (rare : ∀ m, mean (J.Y.Γ.sign (b.key j).2 m) (fun o => ind (¬ ∃ σ ∈ o, J.Y.Γ.checks (b.key j).1 m σ)) ≤ δ) (U : Sets p.Party p.f) (E : Ports J C Z A)
include rare
theorem seldom_prove (F : J.Board) (O : J.Oath C) (c) :
    Seldom ex H b j (fun r m => ∃ t σ, r.1 = some (t, some σ) ∧ J.Y.Γ.checks (b.key j).1 m σ) δ (proving U E F O j c) := by
  unfold proving
  cases O.fixed with
  | none => exact .pure _
  | some k =>
    cases O.proved j c with
    | some r => exact .pure _
    | none =>
      simp only [Option.elim_some, Option.elim_none]
      split
      · exact .pure _
      refine .after (safe_port _) fun S => ?_
      cases S.filter fun S => decide (Allowed C S) with
      | none => exact .pure _
      | some S =>
      simp only [Option.elim_some]
      refine .after (safe_port _) fun W => .after (safe_port _) fun st => ?_
      refine .after (c := act (.prove ..)) ⟨trivial, fun _ => trivial⟩ fun t => ?_
      cases t with
      | none => exact .pure _
      | some t =>
        simp only [Option.elim_some, LawfulMonad.bind_assoc]
        refine .after (safe_port _) fun sm => ?_
        rw [bind_pure_comp, Functor.map_map]
        exact .sign _ (rare _) fun σ h => ⟨t, σ, rfl, h⟩
theorem seldom_sign (O : J.Oath C) (l d mine ψ) :
    Seldom ex H b j (fun r : _ × J.Oath C => fun m => ∃ σ, r.1 = some σ ∧ J.Y.Γ.checks (b.key j).1 m σ) δ ((·, O) <$> signing E j l d mine ψ) := by
  unfold signing
  split
  · exact .pure _
  simp only [_root_.map_bind]
  refine .after (safe_port _) fun a => .after (safe_port _) fun a' => ?_
  split
  swap
  · exact .pure _
  simp only [_root_.map_bind]
  exact .after (safe_port _) fun D => .sign _ (rare _) fun σ h => ⟨σ, rfl, h⟩
end Tower

variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C}
theorem step_key (k) (x) (u : Sim J C) (e : u.book.key = k) : ∀ r ∈ (onDeed U w Q key g x u).support, r.2.book.key = k := fun r hr =>
  under_inv (P := fun s : Log J C × Keys J.Y × Note J C × Low J C × Unit => s.2.1.key = k)
    (under_inv (P := fun s : Keys J.Y × Note J C × Low J C × Unit => s.1.key = k) (logged_key _ k) _) _ x (Watching.levelled u) e (r.1, Watching.levelled r.2)
    (Watching.onDeed_flat x u ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
/-- One call. -/
theorem step_fails {δ : ℝ≥0∞} (u : Sim J C) (rare : ∀ j m, mean (J.Y.Γ.sign (u.book.key j).2 m) (fun o => ind (¬ ∃ σ ∈ o, J.Y.Γ.checks (u.book.key j).1 m σ)) ≤ δ) (x) :
    mean (onDeed U w Q key g x u) (fun r => ind (Fails u.book r.2.book x r.1)) ≤ ((match x with | .inr x => !x.Tries | _ => false : Bool).toNat : ℝ≥0∞) * δ := by
  have e : mean (onDeed U w Q key g x u) (fun r => ind (Fails u.book r.2.book x r.1)) =
      mean (Onward.right U w Q key g x (Watching.levelled u)) fun r => ind (Fails u.book r.2.2.2.1 x r.1) := by
    rw [← Watching.onDeed_flat, mean_map]; rfl
  have none (h : ∀ b r, ¬ Fails u.book b x r) {n} : mean (onDeed U w Q key g x u) (fun r => ind (Fails u.book r.2.book x r.1)) ≤ n :=
    (mean_le _ fun r _ => (ind_neg (h _ _)).le).trans zero_le
  have one (d : ℝ≥0∞) : d ≤ ((true.toNat : ℕ) : ℝ≥0∞) * d := by simp
  rcases x with z | x
  · exact none fun _ _ => id
  cases x with
  | prove j c =>
    rw [e]
    erw [right_deed U w Q key g (x := .prove j c) fun _ => nofun]
    rw [mean_map]
    exact (seldom_prove (rare j) U _ _ _ c (u.log, u.book, u.note, u.low, ()) rfl rfl).trans (one _)
  | sign j l d mine ψ =>
    rw [e]
    erw [right_deed U w Q key g (x := .sign j l d mine ψ) fun _ => nofun]
    rw [mean_map]
    exact (seldom_sign (rare j) _ _ l d mine ψ (u.log, u.book, u.note, u.low, ()) rfl rfl).trans (one _)
  | _ => exact none fun _ _ => id
end Signing
open Signing

theorem signed : Signed := fun p X J _ _ _ C U w Q ε key g _ _ α A test h h' m δ signs hA => by
  rw [watched, fixed_bind, fixed_sample, mean_bind]
  refine mean_le _ fun b hb => ?_
  obtain ⟨k, hk, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  rw [watchedFrom, fixed_bind, mean_bind, Watching.fixed_watch]
  simp only [fixed_map, mean_map, mean_const]
  have keys (j) : k j ∈ J.Y.Γ.keygen.support := mem_each hk j
  refine (Luck.mean_le_two (o := fun | .inr x => !x.Tries | _ => false) (o' := fun _ => false) (Ψ := fun u : Sim J C => ind u.failed) (δ := .ofReal δ) (δ' := 0)
    (Inv := fun u => u.book.key = k) (step_key k) (fun x u e => ?_) hA.2.2 (Prog.Calls.none _ 0).law rfl).trans (by simp [Sim.start])
  refine (mean_mono (g' := fun r => ind u.failed + ind (Fails u.book r.2.book x r.1)) _ fun r hr => ?_).trans ?_
  · rw [Watching.step_failed hr]; exact ind_or_le _ _
  · rw [mean_add, mean_const, mul_zero, add_zero]
    exact add_le_add le_rfl (step_fails u (fun j t => by rw [e, mean_ind]; exact signs.2 _ (keys j) t) x)

end RobustTables.Passes.Onward
