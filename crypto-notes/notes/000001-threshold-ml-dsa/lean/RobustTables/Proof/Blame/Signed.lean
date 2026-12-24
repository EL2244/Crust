import RobustTables.Proof.Blame.WatchRun
import RobustTables.Proof.Blame.WatchRecord
import RobustTables.Proof.Luck.Flat

/-! # Signatures rarely fail -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Signing
section Tower
variable {Z τ α β : Type} {A : Z → Type} (ex : (z : Y.Extra C) → Prog Z A z.Val) (H : (z : Z) → τ → PMF (A z × τ))
/-- The keys stay. -/
theorem logged_key (k) (z) (u : Keys Y × τ) (e : u.1.key = k) : ∀ r ∈ (under H (logged (Y := Y)) z u).support, r.2.1.key = k := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases z with z | z
  · obtain ⟨w, -, rfl⟩ := mem_lawWith_map.1 hy; exact e
  · cases z with
    | sign => obtain ⟨w, -, rfl⟩ := mem_lawWith_map.1 hy; exact e
    | _ => cases mem_lawWith_pure.1 hy; exact e
/-- The calls that sign nothing. -/
def Unsigned : (Z ⊕ Y.Γ.Call p.N) ⊕ (Y.accounting C).Act → Prop | .inl (.inr (.sign ..)) => False | _ => True
theorem logged_signed {z} (h : ∀ j m, z ≠ .inr (.sign j m)) (u : Keys Y × τ) : ∀ r ∈ (under H (logged (Y := Y)) z u).support,
    r.2.1.signed = u.1.signed ∧ r.2.1.key = u.1.key := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases z with z | z
  · obtain ⟨w, -, rfl⟩ := mem_lawWith_map.1 hy; exact ⟨rfl, rfl⟩
  · cases z with
    | sign => exact (h _ _ rfl).elim
    | _ => cases mem_lawWith_pure.1 hy; exact ⟨rfl, rfl⟩
theorem safely_inv {Z' σ : Type} {V : Z' → Type} {K : (z : Z') → σ → PMF (V z × σ)} {ok : Z' → Prop} {I : σ → Prop} {P : α → Prop}
    (h : ∀ z s, ok z → I s → ∀ r ∈ (K z s).support, I r.2) {c : Prog Z' V α} (hc : Safely ok P c) {s} (i : I s) : ∀ r ∈ (lawWith K c s).support, I r.2 := by
  induction c generalizing s with
  | ret a => intro r hr; cases mem_lawWith_pure.1 hr; exact i
  | draw l k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hc b) i r hr
  | ask z k ih => intro r hr; obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih y.1 (hc.2 _) (h z s hc.1 i y hy) r hr
theorem safe_lift {Z' : Type} {V : Z' → Type} {ok : Z ⊕ Z' → Prop} (h : ∀ z, ok (.inl z)) (c : Prog Z A α) : Safely ok (fun _ => True) (lift (V := V) c) :=
  Watching.safely_via (ok := fun _ => True) (k := fun z => call (R := Two A V) (.inl z)) (fun z _ => And.intro (h z) fun _ => trivial)
    (Watching.safely_all (fun _ => trivial) c)
theorem safe_talk {Z' : Type} {V : Z' → Type} {ok : Z' → Prop} {hash : ℕ → Y.Dg → (Y.accounting C).Part → Prog Z' V (Y.Dg × (Y.accounting C).Coins)}
    (h : ∀ r d e, Safely ok (fun _ => True) (hash r d e)) (S : Y.Statement) (n d t) :
    Safely ok (fun _ => True) (Checks.talk (G := (Y.accounting C).toChecks) S hash (fun t => sample (Accounting.drawn S t)) n d t) := by
  induction n generalizing d t with
  | zero => trivial
  | succ n ih => exact (Safely.sample _).bind fun e _ => (h ..).bind fun a _ => Safely.ite (fun _ => trivial) fun _ => ih ..
theorem tower_signed {z} (h : Unsigned z) (u : Log Y C × Keys Y × τ) : ∀ r ∈ (tower ex H z u).support,
    r.2.2.1.signed = u.2.1.signed ∧ r.2.2.1.key = u.2.1.key := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  refine safely_inv (ok := fun z => ∀ j m, z ≠ .inr (.sign j m)) (I := fun w : Keys Y × τ => w.1.signed = u.2.1.signed ∧ w.1.key = u.2.1.key) (P := fun _ => True)
    (fun z s a i r hr => let ⟨b, c⟩ := logged_signed H a s r hr; ⟨b.trans i.1, c.trans i.2⟩) ?_ ⟨rfl, rfl⟩ y hy
  rcases z with z | z
  · exact ⟨by rintro j m rfl; exact h, fun _ => trivial⟩
  · cases z with
    | prove => exact (safe_talk (fun _ _ _ => safe_lift (fun _ _ _ => nofun) _) ..).bind fun _ _ => trivial
    | answer => exact fun _ => trivial
variable (b : Keys Y) (j : p.Party) (W : α → Bytes → Prop) (δ : ℝ≥0∞)
/-- The code signs a text for which its result does not meet `W` with a chance of at most `δ`. -/
def Seldom (c : Y.Over C Z A α) : Prop := ∀ u : Log Y C × Keys Y × τ, u.2.1.signed = b.signed → u.2.1.key = b.key →
  mean (lawWith (tower ex H) c u) (fun r => ind (∃ m, r.2.2.1.signed = (j, m) :: b.signed ∧ ¬ W r.1 m)) ≤ δ
variable {ex H b j W δ}
theorem Seldom.pure (a : α) : Seldom ex H b j W δ (pure a) := fun u e _ =>
  (mean_pure _ _).le.trans ((ind_neg fun ⟨_, x, _⟩ => List.cons_ne_self _ _ (x.symm.trans e)).le.trans zero_le)
theorem Seldom.after {c : Y.Over C Z A β} (hc : Safely Unsigned (fun _ => True) c) {f : β → Y.Over C Z A α} (h : ∀ a, Seldom ex H b j W δ (f a)) :
    Seldom ex H b j W δ (c >>= f) := fun u e k => by
  rw [mean_lawWith_seq]
  refine mean_le _ fun r hr => ?_
  have := safely_inv (I := fun w : Log Y C × Keys Y × τ => w.2.1.signed = b.signed ∧ w.2.1.key = b.key)
    (fun z s a i r hr => let ⟨x, y⟩ := tower_signed ex H a s r hr; ⟨x.trans i.1, y.trans i.2⟩) hc ⟨e, k⟩ r hr
  exact h r.1 r.2 this.1 this.2
theorem Seldom.sign {m : Bytes} (f : Option Y.Γ.Sig → α) (rare : mean (Y.Γ.sign (b.key j).2 m) (fun o => ind (¬ ∃ σ ∈ o, Y.Γ.checks (b.key j).1 m σ)) ≤ δ)
    (good : ∀ σ, Y.Γ.checks (b.key j).1 m σ → W (f (some σ)) m) : Seldom ex H b j W δ (f <$> service (.sign j m)) := fun ⟨L, b', t⟩ e k => by
  rw [mean_lawWith_map, tower_sign, mean_map, show b'.key = b.key from k]
  refine (mean_mono _ fun o _ => ind_mono fun ⟨m', x, y⟩ ⟨σ, a, c⟩ => y ?_).trans rare
  obtain rfl : m = m' := (Prod.mk.inj (List.cons.inj x).1).2
  cases a
  exact good σ c
theorem safe_port (c : Prog Z A α) : Safely (Unsigned (Y := Y) (C := C)) (fun _ => True) (port c) :=
  Watching.safely_via (ok := fun | .inl _ => True | .inr _ => False) (k := fun z => call (R := Two (Two A _) _) (.inl z))
    (by rintro (z | z) e; exacts [⟨trivial, fun _ => trivial⟩, e.elim]) (safe_lift (fun _ => trivial) c)
variable (rare : ∀ m, mean (Y.Γ.sign (b.key j).2 m) (fun o => ind (¬ ∃ σ ∈ o, Y.Γ.checks (b.key j).1 m σ)) ≤ δ) (C' : Finset p.Party) (E : Ports Y C Z A)
include rare
theorem seldom_prove (F : X.Front) (O : Y.Oath C) (c) :
    Seldom ex H b j (fun r m => ∃ t σ, r.1 = some (t, some σ) ∧ Y.Γ.checks (b.key j).1 m σ) δ (proving C' E F O j c) := by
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
      refine .after (safe_port _) fun told => ?_
      split
      swap
      · exact .pure _
      refine .after (safe_port _) fun W => .after (safe_port _) fun S => .after (safe_port _) fun st => ?_
      refine .after (c := act (.prove ..)) ⟨trivial, fun _ => trivial⟩ fun t => ?_
      cases t with
      | none => exact .pure _
      | some t =>
        simp only [Option.elim_some, LawfulMonad.bind_assoc]
        refine .after (safe_port _) fun sm => ?_
        rw [bind_pure_comp, Functor.map_map]
        exact .sign _ (rare _) fun σ h => ⟨t, σ, rfl, h⟩
theorem seldom_sign (O : Y.Oath C) (l d mine ψ) :
    Seldom ex H b j (fun r : _ × Y.Oath C => fun m => ∃ σ, r.1 = some σ ∧ Y.Γ.checks (b.key j).1 m σ) δ ((·, O) <$> signing E j l d mine ψ) := by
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

variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : Fns Y C}
theorem step_key (k) (x) (u : Sim Y C) (e : u.book.key = k) : ∀ r ∈ (onDeed C' Q key g x u).support, r.2.book.key = k := fun r hr =>
  under_inv (P := fun w : Log Y C × Keys Y × Note Y C × X.State × Unit => w.2.1.key = k)
    (under_inv (P := fun w : Keys Y × Note Y C × X.State × Unit => w.1.key = k) (logged_key _ k) _) _ x (Watching.flat u) e (r.1, Watching.flat r.2)
    (Watching.onDeed_flat x u ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
/-- One call. -/
theorem step_fails {δ : ℝ≥0∞} (u : Sim Y C) (rare : ∀ j m, mean (Y.Γ.sign (u.book.key j).2 m) (fun o => ind (¬ ∃ σ ∈ o, Y.Γ.checks (u.book.key j).1 m σ)) ≤ δ) (x) :
    mean (onDeed C' Q key g x u) (fun r => ind (Fails u.book r.2.book x r.1)) ≤ ((match x with | .inr x => !x.Tries | _ => false : Bool).toNat : ℝ≥0∞) * δ := by
  have e : mean (onDeed C' Q key g x u) (fun r => ind (Fails u.book r.2.book x r.1)) =
      mean (Sworn.right C' Q key g x (Watching.flat u)) fun r => ind (Fails u.book r.2.2.2.1 x r.1) := by
    rw [← Watching.onDeed_flat, mean_map]; rfl
  have none (h : ∀ b r, ¬ Fails u.book b x r) {n} : mean (onDeed C' Q key g x u) (fun r => ind (Fails u.book r.2.book x r.1)) ≤ n :=
    (mean_le _ fun r _ => (ind_neg (h _ _)).le).trans zero_le
  have one (d : ℝ≥0∞) : d ≤ ((true.toNat : ℕ) : ℝ≥0∞) * d := by simp
  rcases x with z | x
  · exact none fun _ _ => id
  cases x with
  | prove j c =>
    rw [e]
    erw [right_deed (x := .prove j c) fun _ => nofun]
    rw [mean_map]
    exact (seldom_prove (rare j) C' _ _ _ c (u.log, u.book, u.note, u.state, ()) rfl rfl).trans (one _)
  | sign j l d mine ψ =>
    rw [e]
    erw [right_deed (x := .sign j l d mine ψ) fun _ => nofun]
    rw [mean_map]
    exact (seldom_sign (rare j) _ _ l d mine ψ (u.log, u.book, u.note, u.state, ()) rfl rfl).trans (one _)
  | _ => exact none fun _ _ => id
theorem mem_each {α : Type} {n : ℕ} {f : Fin n → PMF α} {v : Fin n → α} (h : v ∈ (each n f).support) : ∀ i, v i ∈ (f i).support := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨w, hw, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact Fin.cases ha (ih hw)
end Signing
open Signing

theorem signed : Signed := fun p X Y C C' Q ε key g _ _ α A test h h' m δ signs hA => by
  rw [watched, fixed_bind, fixed_sample, mean_bind]
  refine mean_le _ fun b hb => ?_
  obtain ⟨k, hk, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  rw [watchedFrom, fixed_bind, mean_bind, Watching.fixed_watch]
  simp only [fixed_map, mean_map, mean_const]
  have keys (j) : k j ∈ Y.Γ.keygen.support := mem_each hk j
  refine (Luck.mean_le_two (o := fun | .inr x => !x.Tries | _ => false) (o' := fun _ => false) (Ψ := fun u : Sim Y C => ind u.failed) (δ := .ofReal δ) (δ' := 0)
    (Inv := fun u => u.book.key = k) (step_key k) (fun x u e => ?_) hA.2.2 (Prog.Calls.none _ 0).law rfl).trans (by simp [Sim.start])
  refine (mean_mono (g' := fun r => ind u.failed + ind (Fails u.book r.2.book x r.1)) _ fun r hr => ?_).trans ?_
  · rw [Watching.step_failed hr]; exact ind_or_le _ _
  · rw [mean_add, mean_const, mul_zero, add_zero]
    exact add_le_add le_rfl (step_fails u (fun j t => by rw [e, mean_ind]; exact signs.2 _ (keys j) t) x)

end RobustTables.Blame
