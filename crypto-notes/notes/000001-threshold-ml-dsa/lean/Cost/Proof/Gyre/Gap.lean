import Cost.Statement.Gyre
import Cost.Proof.Stock.Runs
/-! # Programs whose laws lie within a gap, and layers with no oracle of their own -/
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
namespace Cost.Gyre
open Classical Common Val Ladder
open Data (code)
open scoped ENNReal
variable {Q Q' I α β γ I' α' σ : Type} {R : Q → Type} {R' : Q' → Type} {ε ε' : ℝ≥0∞}

def Gap (ε : ℝ≥0∞) (p p' : Prog Q R β) : Prop := ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) s (φ : β × σ → ℝ≥0∞),
  (∀ a, φ a ≤ 1) → avg (lawWith h p s) φ ≤ avg (lawWith h p' s) φ + ε
namespace Gap
theorem refl (p : Prog Q R β) : Gap 0 p p := fun _ _ _ _ _ => le_self_add
theorem mono {p p' : Prog Q R β} (u : Gap ε p p') (e : ε ≤ ε') : Gap ε' p p' := fun σ h s φ hφ =>
  (u σ h s φ hφ).trans (add_le_add_right e _)
theorem symm {p p' : Prog Q R β} (u : Gap ε p p') : Gap ε p' p := fun σ h s => avg_flip (u σ h s)
theorem trans {p p' p'' : Prog Q R β} (u : Gap ε p p') (u' : Gap ε' p' p'') : Gap (ε + ε') p p'' := fun σ h s φ hφ =>
  (u σ h s φ hφ).trans ((add_le_add_left (u' σ h s φ hφ) _).trans_eq (by rw [add_assoc, add_comm ε']))
theorem avg_add (l : PMF β) {φ ψ : β → ℝ≥0∞} (H : ∀ a ∈ l.support, φ a ≤ ψ a + ε) : avg l φ ≤ avg l ψ + ε :=
  (avg_mono l H).trans_eq (by simp only [avg, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, l.tsum_coe, one_mul])
theorem bind {p p' : Prog Q R α} {f f' : α → Prog Q R β} (u : Gap ε p p') (u' : ∀ a, Gap ε' (f a) (f' a)) :
    Gap (ε + ε') (p.bind f) (p'.bind f') := fun σ h s φ hφ => by
  rw [Common.lawWith_bind, Common.lawWith_bind, avg_bind, avg_bind]
  refine (u σ h s _ fun r => avg_le_one _ hφ).trans ?_
  refine (add_le_add_left (avg_add _ fun r _ => u' r.1 σ h r.2 φ hφ) _).trans_eq ?_
  rw [add_assoc, add_comm ε']; rfl
theorem left {p p' : Prog Q R α} (u : Gap ε p p') (f : α → Prog Q R β) : Gap ε (p.bind f) (p'.bind f) :=
  (u.bind fun a => refl (f a)).mono (add_zero _).le
theorem right (p : Prog Q R α) {f f' : α → Prog Q R β} (u : ∀ a, Gap ε (f a) (f' a)) : Gap ε (p.bind f) (p.bind f') :=
  ((refl p).bind u).mono (zero_add _).le
/-- Hosts that lie within ε at each marked call. -/
theorem serve {o : Q → Bool} {h h' : (x : Q) → σ → Prog Q' R' (R x × σ)} (u : ∀ x s, Gap (if o x then ε else 0) (h x s) (h' x s)) :
    ∀ {p : Prog Q R β} {n : ℕ}, p.Calls o n → ∀ s, Gap (n * ε) (p.serve h s) (p.serve h' s)
  | .ret a, _, _, s => (refl _).mono zero_le
  | .draw l k, _, c, s => right (sample l) fun b => serve u (c b) s
  | .ask x k, n, c, s => ((u x s).bind fun r => serve u (c.2 r.1) r.2).mono (by
      have := c.1
      cases e : o x
      · simp
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp [e] at this; omega⟩
        simp [add_mul, add_comm])
theorem pr {p p' : Prog Q R Prop} {x : ℝ} (hx : 0 ≤ x) (u : Gap (.ofReal x) p p') (E : Env Q R) : E.Pr p ≤ E.Pr p' + x :=
  Ladder.pr_le_add_const E hx fun s => by
    have e (y : Prog Q R Prop) : Ladder.win E.answer y s = avg (lawWith E.answer y s) fun r => if r.1 then 1 else 0 := by
      rw [Ladder.win, PMF.map_apply, avg]; exact tsum_congr fun r => by by_cases c : r.1 <;> simp [c]
    rw [e, e]; exact u _ _ s _ fun r => by split_ifs <;> simp
end Gap
theorem avg_prop (l : PMF Prop) (φ : Prop → ℝ≥0∞) : avg l φ = l True * φ True + l False * φ False := by
  rw [avg, tsum_fintype, show (Finset.univ : Finset Prop) = {True, False} from Fintype.univ_Prop, Finset.sum_pair (by simp)]
theorem prop_sum (l : PMF Prop) : l True + l False = 1 := by
  have := avg_prop l fun _ => 1
  simp only [avg, mul_one, l.tsum_coe] at this; exact this.symm
theorem gap_coin {l l' : PMF Prop} (h : l' True ≤ l True) (h' : l True ≤ l' True + ε) : Gap ε (sample l : Prog Q R Prop) (sample l') :=
  fun σ g s φ hφ => by
    rw [Ladder.lawWith_sample, Ladder.lawWith_sample, avg_map, avg_map, avg_prop, avg_prop]
    have f : l False ≤ l' False := (ENNReal.add_le_add_iff_left (l'.apply_ne_top True)).1 (by
      rw [prop_sum l', ← prop_sum l]; exact add_le_add_left h _)
    calc _ ≤ (l' True + ε) * φ (True, s) + l' False * φ (False, s) := by gcongr
      _ ≤ _ := by rw [add_mul, add_right_comm]; exact add_le_add_right (mul_le_of_le_one_right' (hφ _)) _

/-! ## Layers -/
variable [Data Q'] [∀ x, Data (R' x)]
/-- Calls go by their codes, replies have at most 2^16 bits, and each call is charged ζ. -/
def port (R' : Q' → Type) [∀ x, Data (R' x)] (ζ : ℕ) : Port Q' R' where
  call x u := u = .inl (code x)
  reply x r w := w = code r ∧ w.size ≤ 2 ^ 16
  fee _ := ζ
def up' (R' : Q' → Type) (x : Q') : Prog (Q' ⊕ Empty) (Two R' Void) (R' x) := call (R := Two R' Void) (.inl x)
abbrev low' (E : Library) (R' : Q' → Type) [∀ x, Data (R' x)] : Port (Q' ⊕ Empty) (Two R' Void) :=
  Port.low E R' (2 ^ 16) Empty.elim fun _ _ => ()
theorem lifted' {H g ζ} {P : β → γ → ℕ → Prop} {p : Prog Q' R' β} {m : Run γ} (h : Sim 0 (port R' ζ) P p m) :
    Sim 0 (low' (library H g ζ) R') P (p.via (up' R')) m := by
  induction h with
  | ret h => exact .ret h
  | @ask P x u k k' hc _ ih => exact Sim.ask (J := low' (library H g ζ) R') (x := Sum.inl x) hc fun r w hr => ih r w hr
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih
omit [Data Q'] [∀ x, Data (R' x)] in
theorem aside_up' (ν : (z : Empty) → PMF (Void z)) (p : Prog Q' R' β) : aside ν (p.via (up' R')) = p := by
  have : ∀ T, (p.via (up' R')).serve (keeps ν) T = p.bind fun a => .ret (a, T) := fun T => by
    induction p with
    | ret a => rfl
    | draw l k ih => exact congrArg _ (funext ih)
    | ask x k ih => exact congrArg _ (funext ih)
  rw [aside, this]; exact (bind_bind _ _ _).trans (Sim.bind_ret p)
def hosted (first : I' → Prog Q' R' (I × σ)) (host : (x : Q) → σ → Prog Q' R' (R x × σ)) (last : α → σ → Prog Q' R' α') :
    Layer I R α I' R' α' :=
  ⟨σ, Empty, Void, fun _ => .pure (), fun i => (first i).via (up' R'), fun x s => (host x s).via (up' R'), fun a s => (last a s).via (up' R')⟩
omit [Data Q'] [∀ x, Data (R' x)] in
theorem run_hosted (first : I' → Prog Q' R' (I × σ)) (host : (x : Q) → σ → Prog Q' R' (R x × σ)) (last : α → σ → Prog Q' R' α')
    (A : I → Prog Q R α) (i : I') :
    (hosted first host last).run A i = first i >>= fun y => (A y.1).serve host y.2 >>= fun r => last r.1 r.2 := by
  have sv (p : Prog Q R α) (s : σ) : p.serve (fun x s => (host x s).via (up' R')) s = (p.serve host s).via (up' R') := by
    induction p generalizing s with
    | ret a => rfl
    | draw l k ih => exact congrArg _ (funext fun b => ih b s)
    | ask x k ih => exact (congrArg _ (funext fun r : R x × σ => ih r.1 r.2)).trans (via_bind _ _ _).symm
  refine .trans (congrArg (aside _) ?_) (aside_up' (fun _ => .pure ()) _)
  refine .trans ?_ (via_bind _ _ _).symm
  refine congrArg (Prog.bind _) (funext fun y => .trans ?_ (via_bind _ _ _).symm)
  exact congrArg (Prog.bind · _) (sv (A y.1) y.2)
def answers (host : Gyre.Online.Ask → σ → Prog Q' R' (Gyre.Online.Shown × σ)) : (x : Empty ⊕ Gyre.Online.Ask) → σ → Prog Q' R' (Shows x × σ)
  | .inl e, _ => e.elim | .inr x, s => host x s
variable [Data α'] [Nonempty α'] [Inj α'] [Inj Q']
/-- Code for the first step, for each attempt and for the last step makes a reduction. -/
theorem plays {H g ζ} {first : Instance → Prog Q' R' (Instance × σ)} {host : Gyre.Online.Ask → σ → Prog Q' R' (Gyre.Online.Shown × σ)}
    {last : Bytes × Sig → σ → Prog Q' R' α'} {c₁ c₂ c₃ : Code} {S : Rep σ} {n N w T f : ℕ} {n₂ n₃ b : ℕ → ℕ}
    (h₁ : ∀ i, Ex (library H g ζ) 0 (port R' ζ) (code i) (first i) (both (sized (2 ^ 18)) S) c₁ n)
    (h₂ : ∀ x s t, S s t → Ex (library H g ζ) 0 (port R' ζ) (pair (code (.inr x : Empty ⊕ Gyre.Online.Ask)) t) (host x s)
      (both (sized (2 ^ 18)) S) c₂ (n₂ (code x.2).size))
    (h₃ : ∀ a s t, S s t → Ex (library H g ζ) 0 (port R' ζ) (pair (code a) t) (last a s) (sized (b (code a).size)) c₃ (n₃ (code a).size))
    (mono : Monotone n₂) (hf : n₂ w + w + 2 ^ 16 ≤ f) (hT : ∀ k ≤ w, n + 2 ^ 18 + (N * f + (n₃ k + k + b k)) ≤ T) {B : Player}
    (hN : ∀ k, (B k).Calls Sum.isRight N) (hw : Short B w) :
    Runs R' α' (library H g ζ) ⟨c₁, .id, c₂, c₃⟩ B T ∧ ∀ i, Close (2 ^ 16) 0
      (first i >>= fun y => (B y.1).serve (answers host) y.2 >>= fun r => last r.1 r.2)
      (around R' α' (library H g ζ) ⟨c₁, .id, c₂, c₃⟩ B i) := by
  have sz (x : Gyre.Online.Ask) : (code (.inr x : Empty ⊕ Gyre.Online.Ask)).size ≤ (code x.2).size + 2 ^ 16 := by
    have := size_six x.1; change _ + ((code x.1).size + (code x.2).size + 1) + 1 ≤ _; simp only [Val.size, Nat.size_one]; omega
  have key : ∀ a b c d e f k : ℕ, a + c ≤ d → b ≤ e + f → a + b + c + 0 ≤ d + e + f + k := by omega
  have key' : ∀ a b c d e f k : ℕ, a + d ≤ e → c ≤ f → a + b + c + d ≤ e + b + f + k := by omega
  have C : Certified (library H g ζ) 0 ⟨c₁, .id, c₂, c₃⟩ Sum.isLeft
      (hosted (R := Shows) first (answers host) last) (low' (library H g ζ) R')
      (fun k s t => k = 0 ∧ S s t) (2 ^ 18) (n + 2 ^ 18) (2 ^ 18) (fun _ => 0)
      (Sum.elim (fun _ => 0) fun x => n₂ (code x.2).size + (code x.2).size + 2 ^ 16)
      fun a => n₃ (code a).size + (code a).size + b (code a).size := ⟨
    fun i hi => (lifted' (h₁ i).out).mono fun y z g ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, 0, ⟨rfl, h2⟩, by omega⟩,
    fun x s t k hx _ => by cases x with | inl e => exact e.elim | inr _ => exact Bool.noConfusion hx,
    fun x s t k _ hS => by
      cases x with
      | inl e => exact e.elim
      | inr x => exact (lifted' (h₂ x s t hS.2).out).mono fun y z g ⟨⟨h1, h2⟩, h3⟩ =>
          ⟨h1, 0, ⟨rfl, h2⟩, key _ _ _ _ _ _ _ h3 (sz x)⟩,
    fun a s t k hS => (lifted' (h₃ a s t hS.2).out).mono fun y z g ⟨h1, h2⟩ => ⟨h1.1, key' _ _ _ _ _ _ _ h2 h1.2⟩⟩
  have top : n + 2 ^ 18 + N * f ≤ T := by have := hT 0 (Nat.zero_le _); omega
  have K := C.sound (A := B) (N := N * f + (T - (n + 2 ^ 18 + N * f))) Lands.rfl
    (fun z => z.elim) (fun z => z.elim) fun k => Charged.of_calls (fun x hx hb => by
      cases x with
      | inl e => exact e.elim
      | inr x =>
        have e : (code x.2).size ≤ w := by simpa using hb
        have := mono e; simp only [Sum.elim_inr]; omega)
      (by simpa using Ladder.law_calls_of_calls (hN k)) (hw k).1
      (spends_mono (fun a (u : (code a).size ≤ w) => by have := hT _ u; omega) (hw k).2)
  rw [show n + 2 ^ 18 + (N * f + (T - (n + 2 ^ 18 + N * f))) = T by omega] at K
  refine ⟨K.1 _ fun _ _ _ _ _ => trivial, fun i => ?_⟩
  have := K.2 i (size_instance i)
  rwa [zero_mul, run_hosted] at this
end Cost.Gyre
