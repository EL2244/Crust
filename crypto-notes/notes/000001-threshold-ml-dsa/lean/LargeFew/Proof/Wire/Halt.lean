import LargeFew.Proof.Wire.Boards

/-! # A caller that stops at the first reply that is not strict, and the board between the true messages and the made ones -/
noncomputable section
namespace LargeFew.Wire
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name)
open scoped ENNReal
variable {p : Profile} {R : Rings p}

section Halt
variable {X σ ρ : Type} {Y : X → Type} (ok : (x : X) → Y x → Prop)
/-- The caller wins at once at a reply that does not meet ok. -/
def halt : Prog X Y Prop → Prog X Y Prop
  | .ret a => .ret a
  | .draw l k => .draw l fun b => halt (k b)
  | .ask x k => .ask x fun r => if ok x r then halt (k r) else .ret True
variable {ok}
theorem fair_halt {P : ρ → X → Prop} {after} {D : Prog X Y Prop} {B : ρ} (h : Fair P ok after D B) : Fair P (fun _ _ => True) after (halt ok D) B := by
  induction D generalizing B with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => refine ⟨h.1, fun r _ => ?_⟩; dsimp only; split_ifs with c; exacts [ih r (h.2 r c), trivial]
theorem calls_halt {o : X → Bool} {D : Prog X Y Prop} {n} (h : Law.Calls o D n) : Law.Calls o (halt ok D) n := by
  induction D generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => refine ⟨h.1, fun r => ?_⟩; dsimp only; split_ifs; exacts [ih r (h.2 r), trivial]
theorem win_eq (h : (x : X) → σ → OnCells R (Y x × σ)) (s : σ) (D : Prog X Y Prop) :
    win h s D = mean (lawWith (under (ro Table.law) h) D (s, fun _ => none)) fun r => ind r.1 := mean_lawWith_serve ..
theorem le_halt (h : (x : X) → σ → OnCells R (Y x × σ)) (s : σ) (D : Prog X Y Prop) : win h s D ≤ win h s (halt ok D) := by
  rw [win_eq, win_eq]
  generalize ((s, fun _ => none) : σ × Tab (Table.Val (R := R))) = u
  induction D generalizing u with
  | ret a => rfl
  | draw l k ih => simp only [halt, lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b u
  | ask x k ih =>
    simp only [halt, lawWith, mean_bind]
    refine mean_mono _ fun r _ => ?_
    split_ifs
    · exact ih _ _
    · rw [lawWith, mean_pure, ind_pos trivial]; exact mean_ind_le_one ..
theorem halt_eq (h : (x : X) → σ → OnCells R (Y x × σ)) (strict : ∀ x u, ∀ r ∈ (under (ro Table.law) h x u).support, ok x r.1) (s : σ) (D : Prog X Y Prop) :
    win h s (halt ok D) = win h s D := by
  rw [win_eq, win_eq]
  generalize ((s, fun _ => none) : σ × Tab (Table.Val (R := R))) = u
  induction D generalizing u with
  | ret a => rfl
  | draw l k ih => simp only [halt, lawWith, mean_bind, ih]
  | ask x k ih =>
    simp only [halt, lawWith, mean_bind]
    exact le_antisymm (mean_mono _ fun r hr => by rw [if_pos (strict x u r hr), ih]) (mean_mono _ fun r hr => by rw [if_pos (strict x u r hr), ih])
end Halt

variable (C C' : Finset p.Helper) (Cs : Finset p.Signer)
namespace Sum
/-- The rules hold along all replies. -/
abbrev Always {α : Type} (k : ℕ) (D : Prog (Post R) Post.Reply α) (B : Rec R) : Prop := Fair (fun B => Rec.Allows C Cs B k) (fun _ _ => True) Rec.after D B
/-- Sums.closing, where the sums in bodies read the true bit under a fresh λ' and fresh factors, and no lock is set. -/
def closing (M : Sums R) (J : Job R) (j : p.Signer) (v : View p) : Bare R (Msg R × Sums R) := do
  let l := v.list; let H := l.signers \ Cs; let σ ← Sums.rest C J.named.points l.coin.1; let r := terms σ v; let y := said R v
  let W ← sample (unif (Fin 16 → R.P)); let E ← sample (unif (Fin 16 → R.P × R.K))
  let M := { M with
    masked := update M.masked l fun i => if Masks v i then withNumber (W i) (J.number v i) else M.masked l i
    opened := update M.opened l fun i => if Opens v i then E i else M.opened l i }
  let ξ : p.Signer → Xi R.w R.s ← each p.N' fun o => if o ∈ H ∧ ∃ i, Answers v i then look (.xi v o) else pure 0
  let key ← sample (unif (Fin 16 → R.P)); let β ← sample (unif (Fin 16 → p.Signer → R.P)); let t ← sample (unif (p.Signer → p.Signer → R.P))
  let ω (i : Fin 16) := (y.2 i).1 - (M.opened l i).1 + key i * (M.masked l i - (said R (before v)).1 i)
  let t := Sums.split H j (fun o => R.wide.top (ξ o) + (∑ i : Fin 16, if Answers v i then β i o * ω i else 0) - r.2.2.1 o) t
  let key₂ ← sample (unif (Fin 16 → R.K)); let β₂ ← sample (unif (Fin 16 → p.Signer → Bool → R.K))
  let k : Fin 16 → p.Signer → Bool → R.K ← each 16 fun i => each p.N' fun o => if Answers v i ∧ o ∈ H then do
      let a : R.K ← if p.chain then look (.sigma v i o false) else pure 0
      let b : R.K ← look (.sigma v i o true); pure fun c => if c then b else a
    else pure 0
  let u (i : Fin 16) (o : p.Signer) (c : Bool) : R.K := let a := (M.opened l i).2 - if J.Passes v i then key₂ i else 0
    k i o c + β₂ i o c * ((y.2 i).2 + a + if c then key₂ i else 0)
  pure ((M.masked l - r.1, M.opened l - r.2.1, fun o => ∑ i ∈ H, cut (t i o), u - r.2.2.2), M)
/-- The response of j. The first honest signer takes what the others leave of Z. -/
def response' (J : Job R) (j : p.Signer) (v : View p) (i : ℕ) : Bare R (Vec 5 Fq) := do
  let x := v.list.coin.1; let H := v.list.signers \ Cs
  let σ ← Sums.rest C J.named.points x; let r : p.Helper → p.Signer → Rows R ← look (.streams x)
  let Z := modq (∑ t, J.vault.noise x (v.list.at i).attempt t).1 + modq (scale (chal v i) J.key.2.1)
  let z := Sums.split H (H.min.getD j) (Z - response σ v i) (fun l => response (weigh x C (r · l)) v i) j
  (z + ·) <$> look (.hash (.lock v i j (← look (.sigma v i j true))))
/-- Rows, terms and padded values as the translator makes them, on true verdicts, with true locks. -/
def fresh : (x : Post R) → Sums R × (p.Req → Option (Job R)) → OnCells R (x.Reply × Sums R × (p.Req → Option (Job R)))
  | .other z, s => (·, s) <$> call (R := Table.Val) z
  | .hash z, s => onCells ((·, s) <$> look (.hash z))
  | .hand a x J Ω done, s => onCells ((fun r => (r.1, r.2, update s.2 x ((s.2 x).or (some J)))) <$> s.1.handing C done Ω a x)
  | .step j v _ d, s => onCells do
    let (m, M) ← ((s.2 v.list.coin.1).filter fun _ => d.isSome).elim ((·, s.1) <$> sample (unif (Msg R))) fun J =>
      (fun r => (r.1 - ∑ l ∈ (v.list.signers \ Cs).erase j, s.1.sent v l, r.2)) <$> closing C Cs s.1 J j v
    pure ((only v m, 0) + (← bodies v j), { M with sent := update M.sent v (update (M.sent v) j m) }, s.2)
  | .respond j v i, s => onCells ((·, s) <$> (s.2 v.list.coin.1).elim (pure 0) fun J => response' C Cs J j v i)
  | .show j v i k _, s => onCells ((fun y => (k = y, s)) <$> look (.sigma v i j true))
end Sum
/-- Coins and MACs, where the rules hold along all replies of tests. -/
def StepCoins : Prop := ∀ (p : Profile) (R : Rings p) (C : Finset p.Helper) (Cs : Finset p.Signer) (D : Prog (Toss.Post R) Toss.Post.Reply Prop) (g u : ℕ),
  Fair (Toss.Rec.Allows C Cs) (fun _ _ => True) (Toss.Rec.after Cs) D {} → Toss.Calls D g u →
  let n : ℝ≥0∞ := g + (p.most + p.T + 1) * u
  win (Toss.real C Cs) {} D ≤ win (Toss.lean C Cs) {} D + (u / 2 ^ 256 + n / 2 ^ 256 + 4 * n ^ 2 / 2 ^ 512)
/-- Rows, pads and what a batch draws for a kit. It is exact. -/
def StepFresh : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Signer) (D : Prog (Sum.Post R) Sum.Post.Reply Prop) (k : ℕ),
  Fine R C Cs C' → Sum.Always C Cs k D {} → win (Sum.real C C' Cs) {} D ≤ win (Sum.fresh C Cs) ({}, fun _ => none) D
/-- Keys, bodies and locks. -/
def StepLocks : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Signer) (D : Prog (Sum.Post R) Sum.Post.Reply Prop) (g u k : ℕ),
  Fine R C Cs C' → Sum.Always C Cs k D {} → Sum.Calls D g u →
  win (Sum.fresh C Cs) ({}, fun _ => none) D ≤ win (Sum.lean C Cs) {} D +
    ((g + u) / 2 ^ 256 + (R.s + 2) * k * g / 2 ^ (R.w * (R.s + 1)) + 3 * k / Fintype.card R.K)

end LargeFew.Wire
