import Block.Controls.Proof.Delivers
/-! # When the reader learns a rejected response -/
noncomputable section
namespace Block.Controls
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Middle
open MoulinTracked.Signer (Kit Slot row noise lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit] [NeZero kit.m]
open IdealSigner (Oracle)
open scoped ENNReal

omit [NeZero kit.m] in
theorem cell_check (x : Batch) (a d c mw v) : (attemptClaims row d c mw v .cell).check (((x.total row).2.2 a).1.1 .cell) =
    (x.tries a).Δ.1 .cell * (x.tries a).errors row x.M.1 d c mw v .cell := by
  simp only [Claim.check, Batch.total, Moulin.total, Try.errors, Claim.error, mul_sub, mul_sum, Algebra.smul_def]
  exact congrArg₂ (· - ·) (sum_congr rfl fun _ _ => by ring) (mul_comm ..)
omit [NeZero kit.m] in
theorem meaning : Meaning := fun s x a c => by
  have v := Try.sum_test (x.tries a) row_scales c (m := x.M.1) (d := keyVec s - x.M.1) (s := s) (add_sub_cancel ..)
  have : ∀ d v, (x.tries a).errors row x.M.1 d c 0 v .cell = 0 ↔ Accepts row v (x.tries a).r := fun _ v => Cover.acceptBit row v (x.tries a).r
  intro y; rw [Rejects, cell_check, mul_ne_zero_iff, Ne, Ne, this, ← v]; rfl
/-- What the goal asks, at the table `g`. -/
def Learned (g : Table) {e} (o : ℕ × Slot × Bytes × Vec 5 Fq) (c : Cfg e) : Prop :=
  let (sid, a, msg, z) := o; let ((b, s), _) := c.shared
  match b.named sid, b.drawn sid with
  | some (t, N), some f =>
    let i₀ := t.lead c.log.Corrupt; let x := (f i₀).batch + ∑ i ∈ t.S.erase i₀, N.batch i + N.batch none
    match (c.state i₀).loaded sid with
    | some l => ∃ q ∈ pickAt g l.hold.key msg (unpack ((x.2.2 a).2.2 + l.dw a) + pubDigits (g (.expandA l.hold.key.1)) ((f i₀).pub a)),
        (∃ n h S, c.log.Started i₀ n (.sign ⟨h, S, msg, .attempt sid a⟩) ∧ c.log.Noted i₀ n (.release [])) ∧
        Rejects row s x a q.c ∧ z = ((f i₀).lifted (t.first i₀) a).1 + scale q.c (modq s.1)
    | none => False
  | _, _ => False
attribute [local irreducible] pick in
theorem noDraw_pickOn (k msg w) : NoDraw (Core.pickOn call k msg w : Prog Oracle Oracle.Answer _) :=
  fun _ _ _ => noDraw_pickOf (V := Oracle.Answer) (hash := (call <| Oracle.hash ·)) (fun _ _ => trivial) _ _ _
attribute [local irreducible] Core.pickOn in
theorem wins_learns {g : Table} {e} (o) (c : Cfg e) : wins g learns o c = ind (Learned g o c) := by
  obtain ⟨sid, a, msg, z⟩ := o
  obtain ⟨l, st, ⟨b, s⟩, B⟩ := c
  rw [wins, ← mean_ind_true]
  simp only [learns, Learned]
  rcases b.named sid with _ | ⟨t, N⟩ <;> rcases b.drawn sid with _ | f <;> try exact mean_pure ..
  dsimp only
  rcases (st (t.lead l.Corrupt)).loaded sid with _ | ld <;> try exact mean_pure ..
  dsimp only
  refine Eq.trans (congrArg (mean · ind) (Hop.fixed_eval g ?nd)) ?_
  case nd => exact Hop.noDraw_bind (fun _ => trivial) fun A => Hop.noDraw_bind (noDraw_pickOn ..) fun _ => Hop.noDraw_pure _
  rw [Hop.eval_bind, Hop.eval_call, Hop.eval_bind, Hop.eval_pure]
  exact mean_pure ..
theorem Learned.started {g : Table} {e} {o} {c : Cfg e} (h : Learned g o c) :
    ∃ i n h S, c.log.Started i n (.sign ⟨h, S, o.2.2.1, .attempt o.1 o.2.1⟩) := by
  obtain ⟨sid, a, msg, z⟩ := o
  unfold Learned at h
  dsimp only at h
  split at h
  · split at h
    · obtain ⟨_, _, ⟨n, h', S, st, _⟩, _⟩ := h; exact ⟨_, n, h', S, st⟩
    · exact h.elim
  · exact h.elim
variable (cov chk : Bool) (g : Table) (msg : Bytes) (s : Pair) (γ : Fp) (x : Keying) (b : Batch)
/-- The reader wins on these draws. -/
def Win : Prop := Stores cov chk g s x ∧ loadCheck chk x.M γ b = 0 ∧ ∃ p, pickOf g (key g s x) b msg = some p ∧
  Rejects row s (b.total row) 0 p.c ∧ reduce (sumOf cov x.M γ b x 0 p.c) = (nonce (b.tries 0)).1 + scale p.c (modq s.1)
def reading : Relay (edit cov chk) (ℕ × Slot × Bytes × Vec 5 Fq) :=
  keygen >>= fun r => sign 0 0 r.1 0 r.2 msg γ >>= fun y => pure (2, 0, msg, reduce y.2.2)
variable {cov chk g msg s γ x b}
theorem At.lost {e} {c : Cfg e} {cmds notes i m w z} (A : At c cmds notes i m w z) : wins g learns ((none : Option _).getD (0, 0, [], 0)) c = 0 := by
  rw [wins_learns]
  refine ind_neg fun h => ?_
  obtain ⟨_, _, _, _, e⟩ := h.started
  cases A.one _ _ _ _ _ _ _ ((A.started ..).1 e)
attribute [local irreducible] pickOf in
theorem mix_read : Mix g ((law₀ s).bind fun x => blocks.map (x, ·)) (reading cov chk msg γ) (start s) fun ω o c =>
    wins g learns (o.getD (0, 0, [], 0)) c = ind (Win cov chk g msg s γ ω.1 ω.2.2) := by
  refine Mix.bind ((mix_keygen (at_start s)).mono fun x hx o c ⟨e, m, B, z, F, R, I, A⟩ => ⟨_, e, ?_⟩)
  by_cases ok : Stores cov chk g s x
  swap
  · rw [if_neg ok] at A
    exact Must.mix ((must_unheld A.2 R A.1 (by simp)).stop fun _ ⟨_, _, A⟩ _ _ => A.lost.trans (ind_neg fun w => ok w.1).symm)
  rw [if_pos ok] at A
  refine Mix.must ((mix_sign (K := x.M) A.2 (F.mono (by decide)) two_pos R I A.1 (add_zero _) fun n t h => by simp; omega).mono
    fun ω _ o c h => ?_)
  obtain ⟨κ, b⟩ := ω
  letI : Drew := ⟨κ⟩
  dsimp only at h ⊢
  obtain ⟨h, h'⟩ := h
  by_cases lc : loadCheck chk x.M γ b = 0
  swap; · obtain ⟨rfl, _, _, _, _, A⟩ := h' (.inl lc); exact A.lost.trans (ind_neg fun w => lc w.2.1).symm
  cases hp : pickOf g (key g s x) b msg with
  | none => obtain ⟨rfl, _, _, _, _, A⟩ := h' (.inr hp); exact A.lost.trans (ind_neg fun ⟨_, _, _, e, _⟩ => nomatch hp.symm.trans e).symm
  | some p =>
    obtain ⟨rfl, m, ⟨r, s'⟩, B, ⟨rfl, nm, f, dr, hf⟩, hm, A⟩ := h p lc hp
    simp only [Option.elim_some]
    refine Must.pure ?_
    obtain ⟨l, st, _⟩ := c
    obtain rfl := A.shared
    have ld : (bat 0 0 (key g s' x)).lead l.Corrupt = 0 := (congrArg _ A.corrupt).trans (good0.lead rfl)
    have e₁ : (f 0).batch + ∑ i ∈ (bat 0 0 (key g s' x)).S.erase 0, (0 : Option ℕ → BatchShare) (some i) + (0 : Option ℕ → BatchShare) none =
        b.total row := by
      simp [hf, raw]
    have e₂ : (f 0).lifted ((bat 0 0 (key g s' x)).first 0) 0 = nonce (b.tries 0) := by
      rw [hf, first_i]; exact lifted_eq (cov := true) (chk := true) 0
    have w : unpack (((b.total row).2.2 0).2.2 + dwOf g (key g s' x) b 0) +
        pubDigits (g (.expandA (key g s' x).1)) ((f 0).pub 0) =
        phase ((g (.expandA (key g s' x).1)).app (nonce (b.tries 0)).1 + (nonce (b.tries 0)).2) := by
      rw [show ((b.total row).2.2 0).2.2 + dwOf g (key g s' x) b 0 = wOf g (key g s' x) b 0 from add_sub_cancel .., unpack_w, hf]
      simp [raw, Witness.pub_zero]
    rw [wins_learns, Option.getD_some]
    refine ind_congr ?_
    simp only [Learned]
    rw [show r.named 2 = some (bat 0 0 (key g s' x), named0) from nm, show r.drawn 2 = some f from dr]
    simp only [ld]
    rw [show st 0 = m from A.state, hm, e₁]
    simp only [w]
    rw [← pickOf, hp]
    refine ⟨fun ⟨q, hq, _, a₃, a₄⟩ => ⟨ok, lc, p, hp, ?_⟩, fun ⟨_, _, p', hp', w⟩ => ?_⟩
    · cases hq; exact ⟨a₃, e₂ ▸ a₄⟩
    · cases hp.symm.trans hp'
      exact ⟨p, rfl, ⟨3, _, _, (A.started ..).2 List.mem_cons_self, (A.noted ..).2 List.mem_cons_self⟩, w.1, e₂ ▸ w.2⟩
/-- A block on a uniform coin. -/
def block : PMF Batch := (unif kit.Pub).bind Batch.law
theorem learned_eq (μ : PMF Fp) : fixed g ((capped (upon caps (edited caps (edit cov chk))) caps).game {1, 3} learns (reader μ msg)) True =
    mean Stock.key fun s => mean (law₀ s) fun x => mean block fun b => mean μ fun γ => ind (Win cov chk g msg s γ x b) := by
  refine (game_eq μ (reading cov chk msg) (·.getD (0, 0, [], 0)) learns).trans (mean_congr _ fun s _ => ?_)
  have this (γ) : mean (law g (reading cov chk msg γ) (start s)) (fun r => wins g learns (r.1.getD (0, 0, [], 0)) r.2) =
      mean (law₀ s) fun x => mean block fun b => ind (Win cov chk g msg s γ x b) := by
    have := mix_read (cov := cov) (chk := chk) (g := g) (msg := msg) (s := s) (γ := γ)
    refine (le_antisymm (Mixes.mean_le (this.mono fun _ _ _ _ h => h.le)) (Mixes.le_mean (this.mono fun _ _ _ _ h => h.ge))).trans ?_
    simp only [blocks, block, mean_bind, mean_map]
  simp only [this]
  exact (mean_comm ..).trans (mean_congr _ fun _ _ => mean_comm ..)
end Block.Controls
