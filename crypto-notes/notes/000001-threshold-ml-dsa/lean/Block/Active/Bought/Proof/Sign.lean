import Block.Active.Bought.Proof.Steps
/-! # The load and the attempt with one honest signer -/
set_option maxRecDepth 8000
noncomputable section
namespace Block.Active.Bought
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Suite MoulinBlock.Active
open Block.Joined (Params kit Members Job Entry rules keyingOf batchOf dealtOf pubOf trim Slot Lives Takes enrol handed taskOf Live layout)
open MoulinBlock.Engine (Crs Piece Kept Tossed scene)
open MoulinBlock.EngineWire (Limits)
open MoulinBlock.EngineWire.Played (nonces)
open Block.Joined.Layout (coinOf unlisted)
open IdealSigner (Oracle)
open MoulinUnaided.Played Block.Middle
open Block.Witness (mem_pure mem_unif One set_set set_runs lift_zero table sig0 accepts_table pick0)
open Block.Joined.Path (two two_zero two_one two_set shift_eq fixed_map')
open MoulinUnaided.Joined.Path (upto liftVec_neg phase_neg unpack_pack)
open MoulinTracked.Signer (row)
open MoulinBlock.EngineWire.Played (Ends Holds top trimmed)
open Block.Active.Played hiding loaded request keygen sign opening signing relay signed Plays Passes Meets taking
set_option linter.unusedSectionVars false
variable [Params]
variable {T : Tools G₃} {σ : Streams T} {s g : ℕ → Fetched} {me me₀ : Fetched} {x : Draw} {X : Batch} {old : ℕ} {b : Prep} {p : Pick}
/-- The shares of parties 0 and 2 sum to the values of `X`, and pads clear the nonce of party 2. -/
structure Tried (g : ℕ → Fetched) (me : Fetched) (X : Batch) : Prop where
  load : (g 0).batch.1 + me.batch.1 = X.M
  rows : (g 0).batch.2.1 + me.batch.2.1 = (X.total row).2.1
  first : (g 0).batch.2.2 a₀ + me.batch.2.2 a₀ = (X.total row).2.2 a₀
  vals : (X.tries a₀).x = 0 ∧ (X.tries a₀).r = 0 ∧ (X.tries a₀).E = 2 ^ 41
  pub : me.pub a₀ = (g 0).pub a₀
  nonce : (g 0).nonce true a₀ = -(g 0).pub a₀ ∧ me.nonce false a₀ = 0
  rest : (g 0).dithers a₀ = 0 ∧ (g 0).pads.2 = 0
  own : me.dithers a₀ = 0 ∧ me.pads.2 = 0
attribute [local irreducible] Moulin.pick in
theorem can_open (msg : Bytes) (F : Fine σ.tab x.A x.s msg p) (y : Attempt) (d W) (hW : unpack W + y.pub = 0) (c : Cfg T) :
    Gets σ (OptionT.mk (Prog.via oracle (digest (call <| Oracle.hash ·) ⟨(keyOn x).1, x.A, (keyOn x).2⟩ msg >>= fun mu =>
      y.openV false (call <| Oracle.hash ·) row d x.A mu W))) c fun r c' => r = (p, ∑ k, vCoef row p.c d k * y.test k + 0) ∧ c' = c := by
  have n : NoDraw (digest (call <| Oracle.hash ·) ⟨(keyOn x).1, x.A, (keyOn x).2⟩ msg >>= fun mu =>
      y.openV false (call <| Oracle.hash ·) row d x.A mu W : Prog Oracle Oracle.Answer _) := Hop.noDraw_bind
    (show NoDraw (digest (call <| Oracle.hash ·) _ msg : Prog Oracle Oracle.Answer _) from fun _ _ => trivial) fun _ => Hop.noDraw_bind
    (Block.Middle.noDraw_pickOf (V := Oracle.Answer) (hash := (call <| Oracle.hash ·)) (fun _ _ => trivial) _ _ _) fun _ => Hop.noDraw_pure _
  exact (can_plain n c).mono fun r c' q => ⟨_, q.1.trans (by simp only [Attempt.openV, Hop.eval_bind, Hop.eval_pure, hW, picked F]; rfl), rfl, q.2⟩
theorem can_sign (msg : Bytes) (F : Fine σ.tab x.A x.s msg p) (ne : 2 ≠ old) (K : Keyed s me₀ x) (Y : Tried g me X) {u : Rest T} (hl : u.2.1 2 a₀) {c : Cfg T} {N l notes}
    (hn : b.named 2 = some (bat x old, N)) (hd : b.drawn 2 = some g) (hf : ∀ i, (i, 2, false) ∉ b.fetched)
    (U : Idle old l 16) (h1 : l.hist 2 = []) (A : Lone (cmd x old msg) u c 2 notes (held old s x 0) l b) :
    Gets σ (sign (keyOn x) old Witness.level me x.M (modq x.s.1) msg) c fun _ c' => ∃ k, k 0 = 5 ∧ Told (cmd x old msg) c'.log k
      ((0, 4, .signature (sig x.A x.s p)) :: (0, 3, .release []) :: notes) := by
  have one := one (x := x) (old := old) msg
  have duo (a L) : Duo ⟨2, bat x old, a, L⟩ := ⟨rfl, rfl⟩
  let y := X.tries a₀; let ρ := row; let pub := (g 0).pub a₀
  have l₀ : (g 0).lifted true a₀ = (-liftVec kit.size.lift₁ pub.1 0, -liftVec kit.size.lift₂ pub.2 0) := by
    rw [Fetched.lifted, Y.nonce.1, Y.rest.1]; exact Prod.ext (liftVec_neg ..) (liftVec_neg ..)
  have l₂ : me.lifted false a₀ = 0 := by
    rw [Fetched.lifted, Y.nonce.2, Y.own.1]; exact Prod.ext (funext fun _ => lift_zero _) (funext fun _ => lift_zero _)
  let W : Fin 768 → Fp := packed x.A ((g 0).lifted true a₀)
  have hW : unpack W + pubDigits x.A pub = 0 := by
    simp only [W, packed, l₀, unpack_pack, pubDigits]
    rw [← zero_sub (liftVec _ pub.1 0), app_sub, app_zero, zero_sub, ← neg_add]; exact phase_neg _
  have mw : ((g 0).batch.2.2 a₀).2.2 + (me.batch.2.2 a₀).2.2 = y.mw := congrArg (·.2.2) Y.first
  have ts : ((g 0).batch.2.2 a₀).2.1 + (me.batch.2.2 a₀).2.1 = y.test ρ X.M.1 := congrArg (·.2.1) Y.first
  have rs : ((g 0).batch.2.2 a₀).1 + (me.batch.2.2 a₀).1 = ((X.total ρ).2.2 a₀).1 := congrArg (·.1) Y.first
  refine (can_oracle _ _).lift.then ?_; rintro _ _ ⟨rfl, rfl⟩
  rw [F.mat]
  refine (can_summed (m := none) A one (.inl ⟨rfl, rfl⟩) (by exact trivial) (duo _ _) (by simp [level, ne]) U h1
    (b₀ msg F (N := N) ne (by simp [Prep.may, hn, hf, Task.S]) hd)).then ?_
  rintro _ c ⟨rfl, l, h1, U, A⟩
  rw [first_0, (K.wide 0 (by omega)).2]
  generalize e : (g 0).batch.first _ _ + me.batch.first _ _ = d
  have hD : d .load = x.M - X.M := by
    simp only [← e, BatchShare.first, Pi.add_apply, Field.of_self, Field.of_ne (show Field.load ≠ .dw by decide), add_zero]
    rw [← add_sub_add_comm, ← add_smul, weights Fp (by decide), one_smul, Y.load]
  have hw : d .dw a₀ = W - y.mw := by
    simp only [← e, BatchShare.first, Pi.add_apply, Field.of_self, Field.of_ne (show Field.dw ≠ .load by decide), zero_add, l₂, Witness.packed_zero]
    rw [← mw]; abel
  generalize d .load = D at hD
  generalize d .dw = dw at hw
  have hD₁ : X.M.1 + D.1 = keyVec x.s := by rw [hD, Prod.fst_sub, K.key, add_sub_cancel]; rfl
  refine (can_checked A one rfl (duo _ _) (by simp [level, ne]) rfl U h1 (by
    rw [← BatchShare.check_add, BatchShare.check, Prod.snd_add, Prod.fst_add, Y.rows]
    refine (Batch.check_total X ρ D).trans (sum_eq_zero fun j _ => ?_)
    have := keyError_true x.s x.M.2.1 D j
    rw [← K.key, hD, sub_sub_cancel] at this
    rw [hD, this, mul_zero]) (b₁ D dw) (b₂ _) fun _ _ => b₃ D dw).then ?_
  rintro h c ⟨l, hh, U, A⟩
  refine (can_summed (m := some 2) (j := 25) A one (.inl ⟨rfl, rfl⟩) (by exact hl) (duo _ _) (by simp [level, ne]) (U.mono (show 16 + 1 + 1 ≤ 25 by decide))
    hh (o₀ D dw msg F)).then ?_
  rintro _ c₁ ⟨rfl, l, hh, U, A⟩
  have eW : (tr g x old 0).openW ((bat x old).first 0) (dw a₀) + (me.attempt false x.A a₀).openW false (dw a₀) = W := by
    simp only [Attempt.openW, Fetched.attempt, first_0, hw, if_true, Bool.false_eq_true, if_false, ← mw]; abel
  simp only [← Field.of_add, Field.of_self, eW]
  have hW₂ : unpack W + (me.attempt false x.A a₀).pub = 0 := by rw [← hW]; exact congrArg (unpack W + pubDigits _ ·) Y.pub
  refine (can_open msg F _ D.1 W hW₂ c₁).then ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine (can_summed (m := none) A one (.inr ⟨rfl, rfl⟩) (by exact trivial) (duo _ _) (by simp [level, ne]) U hh (o₁ D dw msg F W hW)).then ?_
  rintro _ c₂ ⟨rfl, l, hh, U, A⟩
  have eV : (∑ k, vCoef ρ p.c D.1 k * (tr g x old 0).test k + if (bat x old).first 0 then vConst ρ p.c D.1 else 0) +
      (∑ k, vCoef ρ p.c D.1 k * (me.attempt false x.A a₀).test k + 0) = vConst ρ p.c D.1 + ∑ k, vCoef ρ p.c D.1 k * y.test ρ X.M.1 k := by
    simp only [first_0, if_true, add_zero, ← ts, Fetched.attempt, Pi.add_apply, mul_add, sum_add_distrib]
    ring
  have v41 : vConst ρ p.c D.1 + ∑ k, vCoef ρ p.c D.1 k * y.test ρ X.M.1 k =
      (linearForm p.c (cross row 0 x.s) (gram row x.s) : ℤ) + 2 ^ 41 := by
    rw [Try.sum_test y scales p.c hD₁, Y.vals.1, Y.vals.2.2, Y.vals.2.1, add_zero]; norm_num
  simp only [← Field.of_add, Field.of_self, ρ, eV]
  refine (can_summed (m := none) A one (.inr ⟨rfl, rfl⟩) (by exact trivial) (duo _ _) (by simp [level, ne]) U hh (o₂ D dw msg F _ _)).then ?_
  rintro _ c₃ ⟨rfl, l, hh, U, A⟩
  have eM (v) (hv : v = vConst ρ p.c D.1 + ∑ k, vCoef ρ p.c D.1 k * y.test ρ X.M.1 k) :
      (tr g x old 0).openCheck ρ D.1 p.c (dw a₀) W v + (me.attempt false x.A a₀).openCheck ρ D.1 p.c (dw a₀) W v = -y.Δ.2.1 := by
    have z : y.errors ρ X.M.1 D.1 p.c (W - dw a₀) v = 0 := (Try.errors_eq_zero ..).2
      ⟨by rw [hw, sub_sub_cancel], hv, by rw [hv, v41, Y.vals.2.1]; exact F.gate⟩
    simp only [Attempt.openCheck, Fetched.attempt]
    rw [← Cover.masked_add, rs, Batch.masked_total, z]; simp [y]
  simp only [← Field.of_add, Field.of_self, ρ, eM _ rfl]
  refine (can_summed (m := none) A one (.inr ⟨rfl, rfl⟩) (by exact trivial) (duo _ _) (by simp [level, ne]) U hh
    (o₃ D dw msg F ne _ _ _ (congrArg Prod.snd (K.wide 0 (by omega)).2) Y.rest.2)).then ?_
  rintro _ c₄ ⟨rfl, l, hh, U, A⟩
  have eZ : Moulin.reduce ((tr g x old 0).respond p.c ((bat x old).weight Fq 0 • modq x.s.1) (-y.Δ.2.1) +
      (me.attempt false x.A a₀).respond p.c ((bat x old).weight Fq 2 • modq x.s.1 + me.pads.2) (-y.Δ.2.1)) +
      liftVec kit.size.lift₁ (me.pub a₀).1 0 = scale p.c (modq x.s.1) := by
    have two (a b : Vec 5 Fq) : Moulin.reduce (embed a + embed b) = a + b := by
      simpa [add_comm] using response_adds Bool (fun x => if x then b else a) (by simp)
    simp only [Attempt.respond, Fetched.attempt, first_0, l₀, l₂, Prod.fst_zero, zero_add, Y.own.2, add_zero, Y.pub]
    rw [add_add_add_comm, ← Cover.shares_cover_add, rs, Batch.cover_total, add_neg_cancel, Cover.cover_zero, add_zero, two, add_assoc (-_),
      ← scale_add, ← add_smul, weights Fq (by decide), one_smul, neg_add_cancel_comm]
  simp only [← Field.of_add, Field.of_self]
  refine (lone_go (n := 4) (o := none) (nt := []) (acts := []) A one (.inl ⟨rfl, rfl, rfl⟩) trivial (.ret _ _) (.pure _) (.ret _ _)).then fun _ c₅ ⟨_, A⟩ => ?_
  refine (lone_go (o := none) (nt := [.signature (sig x.A x.s p)]) (acts := [])
    (M' := (((sm s g x 0 old D dw).set 3 none).set 4 (Run.gathering (keyOn x) msg)).set 4 none) A one (.inr ⟨rfl, rfl⟩)
    (by exact trivial) (.ret _ _) (by simp only [Machine.step, set_runs]; exact g₁ msg F _ _ _ _ (by rw [Y.pub]; exact hW) eZ) (.ret _ _)).then ?_
  rintro _ c₆ ⟨-, k, _, _, hk, -, -, A'⟩
  exact .pure ⟨k, hk, A'.told⟩
end Block.Active.Bought
