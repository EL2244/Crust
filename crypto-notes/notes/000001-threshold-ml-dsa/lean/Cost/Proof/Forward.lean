import Cost.Statement.Ladder
import Cost.Proof.Sound
import Cost.Proof.Below
import Cost.Proof.BoxDraw
import Cost.Proof.StepCase
import Cost.Proof.Control.Data
import Cost.Proof.Control.Size
import Common.Ladder.Proof.Law
/-! # Reductions that pass each query on

Such a reduction is given by a first and a last program. If code plays both, the reduction runs within their steps, and has
the law of the first program, the adversary and the last program in a row. -/
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Cost.Ladder
open Classical Common Val Circuit Function
open Data (code)
open scoped ENNReal
variable (O : Oracles) {I α I' α' β γ σ : Type}

instance : Faithful O.Z := ⟨O.query_inj⟩
instance (z) : Faithful (O.V z) := ⟨O.answer_inj z⟩
instance : Faithful Sig := ⟨fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by
  simpa using code_inj (α := Bytes × Vec 5 Fq × Vec 6 Bool) e⟩
instance : Dice O.library := ⟨fun _ => ⟨rfl, rfl⟩⟩
instance : Flips O.library := ⟨fun _ => ⟨rfl, rfl⟩⟩
theorem Oracles.reply_fits : ∀ (x : O.Q) (r : O.R x), (code r).size ≤ O.ρ
  | .inl _, r => (out_size r).le.trans O.hash_fits | .inr z, r => O.fits z r
/-- Calls and replies go by their codes, and a call is charged its toll. -/
def Oracles.port : Port O.Q O.R where
  call x u := u = .inl (code x)
  reply x r w := w = code r
  fee x := O.toll (code x).size
/-- No private oracle. -/
abbrev Void : Empty → Type := fun _ => Unit
def up (x : O.Q) : Prog (O.Q ⊕ Empty) (Two O.R Void) (O.R x) := call (R := Two O.R Void) (.inl x)
abbrev low : Port (O.Q ⊕ Empty) (Two O.R Void) := Port.low O.library O.R O.ρ Empty.elim fun _ _ => ()
variable {O}
theorem lifted {P : β → γ → ℕ → Prop} {p : Prog O.Q O.R β} {m : Run γ} (h : Sim 0 O.port P p m) :
    Sim 0 (low O) P (p.via (up O)) m := by
  induction h with
  | ret h => exact .ret h
  | @ask P x u k k' hc _ ih => exact Sim.ask (J := low O) (x := Sum.inl x) hc fun r w hr => ih r w hr.1
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih
theorem serve_up (p : Prog O.Q O.R β) (s : σ) :
    p.serve (fun x s => (·, s) <$> up O x) s = (p.via (up O)).bind fun a => .ret (a, s) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem keeps_up (ν : (z : Empty) → PMF (Void z)) (p : Prog O.Q O.R β) (T) :
    (p.via (up O)).serve (keeps ν) T = p.bind fun a => .ret (a, T) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem aside_up (ν : (z : Empty) → PMF (Void z)) (p : Prog O.Q O.R β) : aside ν (p.via (up O)) = p := by
  rw [aside, keeps_up]; exact (bind_bind _ _ _).trans (Sim.bind_ret p)
/-- The layer of a first and a last program. -/
def passing (first : I' → Prog O.Q O.R (I × σ)) (last : α → σ → Prog O.Q O.R α') : Layer I O.R α I' O.R α' :=
  ⟨σ, Empty, Void, fun _ => .pure (), fun i => (first i).via (up O), fun x s => (·, s) <$> up O x,
    fun a s => (last a s).via (up O)⟩
theorem run_passing (first : I' → Prog O.Q O.R (I × σ)) (last : α → σ → Prog O.Q O.R α') (A : I → Prog O.Q O.R α) (i : I') :
    (passing first last).run A i = first i >>= fun y => A y.1 >>= fun a => last a y.2 := by
  refine .trans (congrArg (aside _) ?_) (aside_up (fun _ => .pure ()) _)
  refine .trans ?_ (via_bind _ _ _).symm
  refine congrArg (Prog.bind _) (funext fun y => .trans ?_ (via_bind _ _ _).symm)
  exact (congrArg (Prog.bind · _) (serve_up (A y.1) y.2)).trans (bind_bind _ _ _)
/-- The four programs: queries are passed on, and no other call occurs. -/
def passOn (c c' : Code) : Reduction := ⟨c, .comp .ask .fst, .id, c'⟩
theorem size_passOn (c c' : Code) : (passOn c c').size = c.size + c'.size + 4 := by
  simp [passOn, Reduction.size, Code.size]; omega
theorem wired_passOn (c c' : Code) (s : Val) (L : Lent) (a g : ℕ) (t : Shape) (x : Laid) (hx : x ∈ called L g none t) :
    Wired L a g (passOn c c') (.known (num 0)) t (fun d => (x.back d).1 + 3) s := by
  refine ⟨rfl, ?_⟩
  have pre : x.pre = 1 := by
    obtain ⟨u, -, e⟩ := Option.bind_eq_some_iff.1 hx
    cases e; rfl
  have e : lay L a g .ask t = some x := hx
  simp only [passOn, lay, laid, Shape.fill, Shape.part, Shape.left, Option.bind_eq_bind, Option.bind_some, Option.mem_def] at e ⊢
  rw [e]
  refine ⟨_, rfl, fun d => ?_⟩
  simp only [pre]
  split
  · omega
  · omega
  · split <;> simp <;> omega
theorem same_of_close {p p' : Prog O.Q O.R β} (h : Close O.ρ 0 p p') : Ladder.Same p p' := fun σ g s => by
  have one (φ : β × σ → ℝ≥0∞) (hφ : ∀ a, φ a ≤ 1) : avg (lawWith g p s) φ = avg (lawWith g p' s) φ :=
    le_antisymm (by simpa using h σ g s (fun x _ r _ => O.reply_fits x r.1) φ hφ)
      (by simpa using h.symm σ g s (fun x _ r _ => O.reply_fits x r.1) φ hφ)
  ext y
  have := one (fun r => if r = y then 1 else 0) fun r => by split_ifs <;> simp
  simpa [avg] using this
theorem charged {o fee} {out : α → ℕ} {f : α → Prop} {N : ℕ} (ho : ∀ x, o x = true) (h : ∀ a, f a → out a ≤ N) :
    ∀ {p : Prog O.Q O.R α}, Law.Spends (fun _ => false) p 0 (fun a _ => f a) → Charged o fee out p N
  | .ret a, u => h a u
  | .draw _ _, u => fun b hb => charged ho h (u b hb)
  | .ask x _, u => by
    change ite _ _ _
    rw [if_pos (ho x)]; exact fun r => charged ho h (u.2 r)
variable [Data I] [Nonempty I] [Data α] [Data I'] [Data α'] [Nonempty α'] [Faithful I] [Faithful α']
theorem quick_passOn (c c' : Code) (s : Val) : O.Forwards (passOn c c') s := by
  refine ⟨fun y _ => ⟨⟨y, rfl⟩, fun x e r hr => ?_⟩, fun L a t x hx => wired_passOn c c' s L a O.g t x hx⟩
  obtain rfl := code_inj e
  exact ⟨by show 1 + (code x).size + 1 + ((code x).size + O.toll (code x).size) ≤ O.toll (code x).size + 2 * (code x).size + 2; omega,
    ⟨r, rfl⟩, hr⟩
/-- Code that plays the first and the last program makes a reduction that runs within their steps. -/
theorem passes {first : I' → Prog O.Q O.R (I × σ)} {last : α → σ → Prog O.Q O.R α'} {c c' : Code} {S : Rep σ}
    {n b w T : ℕ} {n' : ℕ → ℕ} (small : ∀ i : I', (code i).size ≤ 2 ^ 18)
    (h : ∀ i, Ex O.library 0 O.port (code i) (first i) (both (sized (2 ^ 18)) S) c n)
    (h' : ∀ a s t, S s t → Ex O.library 0 O.port (pair (code a) t) (last a s) (sized b) c' (n' (code a).size))
    (hT : ∀ k ≤ w, n + 2 ^ 18 + (n' k + k + b) ≤ T) {A : I → Prog O.Q O.R α} (hA : O.Brief A w) :
    O.Runs I' α' (passOn c c') A T ∧
      ∀ i, Ladder.Same (O.run α' (passOn c c') A i) (first i >>= fun y => A y.1 >>= fun a => last a y.2) := by
  have C : Certified O.library 0 (passOn c c') (fun _ => true) (passing first last) (low O) (fun k s t => k = 0 ∧ S s t)
      (2 ^ 18) (n + 2 ^ 18) (2 ^ 18 + O.ρ) (fun y => O.toll (code y).size + 2 * (code y).size + 2) (fun _ => 0)
      fun a => n' (code a).size + (code a).size + b := ⟨
    fun i hi => (lifted (h i).out).mono fun y z g ⟨⟨h1, h2⟩, h3⟩ =>
      ⟨⟨h1.1, h1.2.trans (Nat.le_add_right _ _)⟩, 0, ⟨rfl, h2⟩, by omega⟩,
    fun x s t k _ _ => Sim.ask (J := low O) (x := Sum.inl x) rfl fun r u hr => Sim.ret ⟨⟨hr.1, hr.2.trans (Nat.le_add_left _ _)⟩, rfl, by
      change 1 + (code x).size + 1 + _ + (0 + O.toll (code x).size) ≤ _; omega⟩,
    fun x s t k hx => absurd rfl hx,
    fun a s t k hS => (lifted (h' a s t hS.2).out).mono fun y z g ⟨h1, h2⟩ => ⟨h1.1, by have := h1.2; omega⟩⟩
  have top : n + 2 ^ 18 ≤ T := by have := hT 0 (Nat.zero_le _); omega
  have H := C.sound (N := T - (n + 2 ^ 18)) (A := A) Lands.rfl (fun z => z.elim) (fun z => z.elim) fun i =>
    charged (fun _ => rfl) (fun a (u : (code a).size ≤ w) => by have := hT _ u; omega) (hA i)
  rw [Nat.add_sub_cancel' top] at H
  refine ⟨⟨H.1 _ fun _ _ t _ _ => quick_passOn c c' t, 
    (passOn c c').pointwise_below _ (m := anyCall) (inferInstanceAs (Plain anyCall (.comp .ask .fst) _)) rfl⟩, fun i => ?_⟩
  rw [← run_passing]
  exact (same_of_close (zero_mul (T : ℝ≥0∞) ▸ H.2 i (small i))).symm
omit [Data I] [Nonempty I] [Data α] [Data I'] [Data α'] [Nonempty α'] [Faithful I] [Faithful α']
variable {W : World}
theorem mlwe_same {χ} {D D' : W.Distinguisher (Vec 6 Fq)} (h : ∀ a t, Ladder.Same (D a t) (D' a t)) : W.mlwe χ D = W.mlwe χ D' :=
  congrArg₂ (· - ·) (Ladder.Same.pr (.right _ fun a => .right _ fun _ => h a _) _)
    (Ladder.Same.pr (.right _ fun a => .right _ fun _ => h a _) _)
theorem stmsis_same {b₁ b₂} {B B' : Rho × Mat → Vec 6 Fq → W.Prog World.Target} (h : ∀ a t, Ladder.Same (B a t) (B' a t)) :
    W.stmsis b₁ b₂ B = W.stmsis b₁ b₂ B' := Ladder.Same.pr (.right _ fun a => .right _ fun t => .left (h a t) _) _
theorem msis_same {b₁ b₂} {B B' : Rho × Mat → W.Prog (Vec 5 Fq × Vec 6 Fq)} (h : ∀ a, Ladder.Same (B a) (B' a)) :
    W.msis b₁ b₂ B = W.msis b₁ b₂ B' := Ladder.Same.pr (.right _ fun a => .left (h a) _) _
end Cost.Ladder
