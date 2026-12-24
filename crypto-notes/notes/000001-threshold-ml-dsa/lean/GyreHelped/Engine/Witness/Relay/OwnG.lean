import GyreHelped.Engine.Witness.Relay.Signed
import GyreHelped.Proof.Layer.Uniform
import Gyre.Online.Proof.RateCount
/-! # Control: a simulator with a function of its own for `G`

The coordinator removes the value of `G` at each signer's seed from the packed mask, and forms a signature only if the result lies in
the range of a true mask. A simulator that answers `G` from a uniform function of its own gives, at an honest signer, a value that
nothing earlier has read, so the result is uniform and lies in that range with chance below `8^-640` (`ownG_loses`). -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Luck
open Finset hiding image
open GyreHelped.Witness.LayerGame (blank blank_rejected)
open scoped BigOperators ENNReal

section Seldom
variable {Q Q' X α β σ : Type} {R : Q → Type} {R' : Q' → Type} [Fintype X] [Nonempty X] {ε : ℝ≥0∞}
/-- Over a uniform `x`, under every host, the program `F x` gives a result that meets `P` with chance at most `ε`. -/
def Seldom (ε : ℝ≥0∞) (P : α → Prop) (F : X → Prog Q R α) : Prop := ∀ (τ : Type) (g : (x : Q) → τ → PMF (R x × τ)) (u : τ),
  mean (unif X) (fun x => mean (lawWith g (F x) u) fun r => ind (P r.1)) ≤ ε
theorem leaves_support {P : α → Prop} {c : Prog Q R α} (h : Leaves P c) (g : (x : Q) → σ → PMF (R x × σ)) (u : σ) :
    ∀ r ∈ (lawWith g c u).support, P r.1 := by
  induction c generalizing u with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact h
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b) u r hb
  | ask x k ih => intro r hr; obtain ⟨y, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih y.1 (h y.1) y.2 r hb
variable {P : α → Prop}
theorem Seldom.after (c : Prog Q R β) {f : X → β → Prog Q R α} (h : ∀ b, Seldom ε P fun x => f x b) :
    Seldom ε P fun x => c >>= f x := fun τ g u => by
  simp only [mean_lawWith_seq]
  rw [mean_comm]
  exact mean_le _ fun b _ => h b.1 τ g b.2
theorem Seldom.serve {F : X → Prog Q R α} (h : Seldom ε P F) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Seldom ε (fun y => P y.1) fun x => (F x).serve k s := fun τ g u => by
  simp only [mean_lawWith_serve]
  exact h _ _ _
theorem Seldom.then {F : X → Prog Q R α} (h : Seldom ε P F) {P' : β → Prop} {f : α → Prog Q R β}
    (hf : ∀ a, ¬ P a → Leaves (fun b => ¬ P' b) (f a)) : Seldom ε P' fun x => F x >>= f := fun τ g u => by
  simp only [mean_lawWith_seq]
  refine le_trans (mean_mono _ fun x _ => mean_mono _ fun a _ => ?_) (h τ g u)
  by_cases ha : P a.1
  · rw [ind_pos ha]; exact mean_ind_le_one _ _
  · exact (mean_le _ fun r hr => (ind_neg (leaves_support (hf a.1 ha) g a.2 r hr)).le).trans zero_le
theorem Seldom.map {F : X → Prog Q R β} (f : β → α) (h : Seldom ε (fun y => P (f y)) F) : Seldom ε P fun x => f <$> F x :=
  fun τ g u => by simp only [mean_lawWith_map]; exact h τ g u
theorem mean_redraw {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι) (F : (ι → X) → ℝ≥0∞) :
    mean (unif (ι → X)) F = mean (unif (ι → X)) fun v => mean (unif X) fun x => F (update v j x) := by
  let e : X × (ι → X) ≃ X × (ι → X) := ⟨fun c => (c.2 j, update c.2 j c.1), fun c => (c.2 j, update c.2 j c.1),
    fun c => by simp, fun c => by simp⟩
  rw [mean_comm]
  refine .symm ((mean_unif_prod fun c : X × (ι → X) => F (e c).2).symm.trans ?_)
  rw [mean_unif_equiv e fun c => F c.2, mean_unif_prod]
  dsimp only
  exact mean_const _ _
theorem seldom_of_leaves {F : X → Prog Q R α} {B : X → Prop} (h : ∀ x, Leaves (fun a => P a → B x) (F x))
    (hB : mean (unif X) (fun x => ind (B x)) ≤ ε) : Seldom ε P F := fun _ g u =>
  le_trans (mean_mono _ fun x _ => mean_le _ fun r hr => ind_mono (leaves_support (h x) g u r hr)) hB
theorem serve_congr {o : Q → Bool} {c : Prog Q R α} {h h' : (x : Q) → σ → Prog Q' R' (R x × σ)} (hc : c.Calls o 0)
    (e : ∀ x s, o x = false → h x s = h' x s) (s : σ) : c.serve h s = c.serve h' s := by
  induction c generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext fun x => ih x (hc x) s)
  | ask x k ih =>
    have hx : o x = false := by have := hc.1; cases ho : o x <;> simp_all
    show (h x s).bind _ = (h' x s).bind _
    rw [e x s hx]
    exact congrArg _ (funext fun r => ih r.1 (by simpa [hx] using hc.2 r.1) r.2)
end Seldom

/-- A uniform vector lies in the range of a packed mask with chance at most `8^-640`. -/
theorem narrow_rare : mean (unif (Fin 640 → Fq)) (fun v => ind (Narrow v)) ≤ 8⁻¹ ^ 640 := by
  have one : mean (unif Fq) (fun v => ind (v.valMinAbs.natAbs ≤ 299300)) ≤ 8⁻¹ := by
    have h := mean_unif_set (α := Fq) ((fun a : ℤ => (a : Fq)) '' (Icc (-299300 : ℤ) 299300 : Finset ℤ)) 598601
      ((Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard, Int.card_Icc]; rfl))
    refine (mean_ind_mono _ fun v _ hv => ⟨v.valMinAbs, by rw [mem_coe, mem_Icc]; omega, ZMod.coe_valMinAbs v⟩).trans (h.trans ?_)
    rw [ZMod.card, ENNReal.div_le_iff (by norm_num [q]) (by simp), ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by simp))]
    norm_num [q]
  unfold Narrow
  rw [unif_pi, Gyre.Online.mean_each_all _ fun _ (v : Fq) => v.valMinAbs.natAbs ≤ 299300, prod_const, card_univ, Fintype.card_fin]
  exact pow_le_pow_left' one 640

variable {p : Setup} {L : Layer.LockField} {Q σ α β : Type} {R : Q → Type}
variable (Γ : Fin p.N → L.F → Fin 640 → Fq) (host : (mv : Move p L) → σ → Prog Q R (mv.Reply × σ)) (φ : ReplyMark p L) (j : Fin p.N)

/-- A call of `G` at signer `j`. -/
def readsAt : Move p L → Bool | .oracle y => decide (y.2.1 = j) | _ => false
/-- The watched program, from the note `b`, under the host that answers `G` from `Γ` with `x` at signer `j`. -/
def runAt (x : L.F → Fin 640 → Fq) (c : Prg p L α) (b : Bool) (z : σ) : Prog Q R ((α × Bool) × σ) :=
  (c.serve (fun mv b => (fun y => (y, b || φ mv y)) <$> move mv) b).serve (withG (update Γ j x) host) z
/-- Over a uniform `x`, the program seldom ends in another signature than the blank one. -/
def Blind (c : Prg p L Sig) : Prop := ∀ b z, Seldom (8⁻¹ ^ 640) (fun y => y.1.1 ≠ blank) fun x => runAt Γ host φ j x c b z

variable {Γ host φ j}
theorem withG_congr (x x' : L.F → Fin 640 → Fq) (mv : Move p L) (z : σ) (h : readsAt j mv = false) :
    withG (update Γ j x) host mv z = withG (update Γ j x') host mv z := by
  cases mv with
  | oracle y => simp only [withG, update_of_ne (of_decide_eq_false h)]
  | _ => rfl
theorem runAt_bind (x) (c : Prg p L α) (f : α → Prg p L β) (b : Bool) (z : σ) :
    runAt Γ host φ j x (c >>= f) b z = runAt Γ host φ j x c b z >>= fun y => runAt Γ host φ j x (f y.1.1) y.1.2 y.2 := by
  unfold runAt
  rw [Prog.bind_eq, Prog.serve_bind, Prog.serve_bind]
  rfl
theorem Blind.after {c : Prg p L α} (hc : c.Calls (readsAt j) 0) {f : α → Prg p L Sig} (h : ∀ a, Blind Γ host φ j (f a)) :
    Blind Γ host φ j (c >>= f) := fun b z => by
  have calls (c : Prg p L α) (hc : c.Calls (readsAt j) 0) (b : Bool) :
      (c.serve (fun mv b => (fun y => (y, b || φ mv y)) <$> move mv) b).Calls (readsAt j) 0 := by
    induction c generalizing b with
    | ret a => trivial
    | draw l k ih => exact fun x => ih x (hc x) b
    | ask mv k ih => exact ⟨hc.1, fun y => (ih y ((hc.2 y).mono (Nat.sub_le _ _)) _).mono (Nat.zero_le _)⟩
  have e (x) : runAt Γ host φ j x c b z = runAt Γ host φ j 0 c b z := serve_congr (calls c hc b) (withG_congr x 0) z
  simp only [runAt_bind, e]
  exact Seldom.after _ fun y => h y.1.1 y.1.2 y.2
theorem Blind.watched {c : Prg p L Sig} (h : Blind Γ host φ j c) {f : Sig × Bool → α} {P : α → Prop}
    (hf : ∀ y, y.1 = blank → ¬ P (f y)) (z : σ) : Seldom (8⁻¹ ^ 640) (fun y => P y.1) fun x : L.F → Fin 640 → Fq =>
      (watch φ c >>= fun y => pure (f y)).serve (withG (update Γ j x) host) z := by
  simp only [Prog.bind_eq, Prog.serve_bind]
  exact (h false z).then (f := fun y => pure (f y.1, y.2)) (P' := fun y => P y.1) fun y hy => leaves_pure _ (hf y.1 (not_not.1 hy))
theorem seldom_served {c : Prg p L α} (hc : c.Calls (readsAt j) 0) {f : α → Prg p L β} {P : β × σ → Prop} {ε : ℝ≥0∞}
    (h : ∀ a z, Seldom ε P fun x : L.F → Fin 640 → Fq => (f a).serve (withG (update Γ j x) host) z) (z : σ) :
    Seldom ε P fun x : L.F → Fin 640 → Fq => (c >>= f).serve (withG (update Γ j x) host) z := by
  have e (x) : c.serve (withG (update Γ j x) host) z = c.serve (withG (update Γ j 0) host) z := serve_congr hc (withG_congr x 0) z
  simp only [Prog.bind_eq, Prog.serve_bind, e]
  exact Seldom.after _ fun y => h y.1 y.2
theorem runAt_each (x) {n : ℕ} {f : Fin n → Prg p L α} {v : Fin n → α}
    (h : ∀ i b z, Leaves (fun y => y.1.1 = v i) (runAt Γ host φ j x (f i) b z)) (b : Bool) (z : σ) :
    Leaves (fun y => y.1.1 = v) (runAt Γ host φ j x (each n f) b z) := by
  induction n generalizing b z with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [each_succ, runAt_bind]
    refine leaves_bind (leaves_mono (h 0 b z) fun y hy => ?_)
    rw [runAt_bind]
    refine leaves_bind (leaves_mono (ih (v := fun i => v i.succ) (fun i => h i.succ) _ _) fun y' hy' => ?_)
    show Fin.cons y.1.1 y'.1.1 = v
    rw [hy, hy']
    exact Fin.cons_self_tail v
theorem blind_masks (d : Bare.D3 (Name p)) (g : Fin p.N → L.F) (hj : j ∈ d.1.1.req.signers) (c : Fin 640 → Fq)
    (a : Fin p.N → Fin 640 → Fq) (s : (Fin 640 → Fq) → Sig) :
    Blind Γ host φ j (askMasks d g >>= fun G => pure (if Narrow (c + ∑ i ∈ d.1.1.req.signers, (a i - G i)) then
      s (c + ∑ i ∈ d.1.1.req.signers, (a i - G i)) else blank)) := fun b z => by
  let c' := c + ∑ i ∈ d.1.1.req.signers.erase j, (a i - Γ i (g i)) + a j
  refine seldom_of_leaves (B := fun x => Narrow (c' - x (g j))) (fun x => ?_) ?_
  · rw [runAt_bind]
    refine leaves_bind (leaves_mono (runAt_each x (v := fun i => if i ∈ d.1.1.req.signers then update Γ j x i (g i) else 0)
      (fun i b z => ?_) b z) fun y hy h => ?_)
    · split_ifs <;> rfl
    · have e : c + ∑ i ∈ d.1.1.req.signers, (a i - y.1.1 i) = c' - x (g j) := by
        rw [hy, ← add_sum_erase _ _ hj]
        dsimp only
        rw [if_pos hj, update_self, sum_congr rfl fun i hi => by
          rw [if_pos (mem_of_mem_erase hi), update_of_ne (ne_of_mem_erase hi)]]
        simp only [c']
        abel
      by_contra hn
      exact h (if_neg (e ▸ hn))
  · have e := congrArg (mean · fun v => ind (Narrow (c' - v))) (Layer.unif_map_apply (ι := L.F) (Γ := Fin 640 → Fq) (g j))
    simp only [mean_map] at e
    exact e.trans_le ((mean_unif_equiv (Equiv.subLeft c') fun v => ind (Narrow v)).trans_le narrow_rare)

variable {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {w : Own p L}
theorem blind_attempt {S : Finset (Fin p.N)} (hj : j ∈ S) (hc : j ∉ p.Cs) (r : Run p) (t : TaskNo p) (level : ℕ)
    (senders : Finset (Fin p.M)) (l : Fin p.κ) (msg : Bytes) (K : KeyEnd p) :
    Blind Γ host φ j (relayAttempt H E sl w r t S level senders l msg K) := by
  have tally : Tally (readsAt (L := L) j) 0 0 1 0 :=
    ⟨fun st n _ => by cases st <;> rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ => Bool.toNat_le _, fun _ _ _ _ => le_rfl,
      fun mv h => by cases mv <;> first | rfl | exact h.elim⟩
  unfold relayAttempt
  refine Blind.after ((relayBatch_calls tally r t K.pk).mono (by simp [readsAt])) fun B => Blind.after ?_ fun hn => Blind.after ?_
    fun sent => Blind.after ?_ fun _ => ?_
  · exact c0_each fun i => (pure_zero _).ite (move_zero rfl)
  · exact c0_each fun i => ((pure_zero _).ite (move_zero rfl)).ite (pure_zero _)
  · exact c0_each fun i => (move_zero rfl).ite (pure_zero _)
  unfold relayRounds
  refine Blind.after ?_ fun r1 => Blind.after ?_ fun r2 => Blind.after ?_ fun r3 => blind_masks _ _ hj _ _ _
  · exact c0_each fun i => ((pure_zero _).ite (move_zero rfl)).ite (pure_zero _)
  · exact c0_each fun i => ((pure_zero _).ite (move_zero rfl)).ite (pure_zero _)
  · refine c0_each fun i => ?_
    by_cases hi : i ∈ p.Cs
    · simp only [if_pos hi]
      exact ((c0_bind (move_zero (decide_eq_false fun e : i = j => hc (e ▸ hi))) fun _ => pure_zero _).ite (pure_zero _)).ite (pure_zero _)
    · simp only [if_neg hi]
      exact (move_zero rfl).ite (pure_zero _)

variable (H E sl w) in
/-- **Control.** A simulator that answers `G` from a uniform function of its own seldom wins. -/
theorem ownG_loses (hp : p.Ok) (r : Run p) (t : TaskNo p) {S : Finset (Fin p.N)} (hS : #S = p.T) (level : ℕ)
    (senders : Finset (Fin p.M)) (l : Fin p.κ) (msg out : Bytes) (n : ℕ) :
    OwnGLoses H E (relayThenForge H E sl w r t S level senders l msg out) n := by
  intro σ host z
  obtain ⟨j, hj⟩ := honest_signer hp hS
  obtain ⟨hj, hc⟩ := mem_sdiff.1 hj
  have forger (Γ pk ω) : Seldom (8⁻¹ ^ 640) (fun y => y.1.2.2 ≠ blank) fun x : L.F → Fin 640 → Fq =>
      (relayThenForge H E sl w r t S level senders l msg out).serve (withG (update Γ j x) (host pk ω)) z := by
    refine seldom_served ((relayKey_calls (a := 0) (b := 0) (fun st n _ => by cases st <;> rfl) (fun _ => le_rfl) (fun _ => le_rfl) r
      (fun _ => rfl) fun _ _ => rfl).mono (by simp [readsAt])) (fun K z => (blind_attempt hj hc r t level senders l msg K).watched
        (P := fun y : Run p × Bytes × Sig => y.2.2 ≠ blank) (fun y hy => not_not.2 (if_neg fun h => ?_)) z) z
    have := h.2
    rw [hy, blank_rejected] at this
    exact (Prog.ret.inj this).symm ▸ trivial
  have kept (Γ pk ω) : Seldom (8⁻¹ ^ 640) (fun y => y.1.2.2 ≠ blank) fun x : L.F → Fin 640 → Fq => aside Oracle.law
      ((relayThenForge H E sl w r t S level senders l msg out).serve (withG (update Γ j x) (host pk ω)) z) :=
    ((forger Γ pk ω).serve _ _).map Prod.fst
  have whole (Γ) : Seldom (8⁻¹ ^ 640) id fun x : L.F → Fin 640 → Fq => Bare.game H E p.T p.Cs p.Cs' n (fun pk => do
      let ω ← sample (unif (Table p L))
      let (y, _) ← aside Oracle.law ((relayThenForge H E sl w r t S level senders l msg out).serve (withG (update Γ j x) (host pk ω)) z)
      pure y.2) := by
    refine Seldom.after _ fun a => Seldom.after _ fun s => Seldom.after _ fun K₀ => Seldom.after _ fun hs =>
      Seldom.then (Seldom.serve (P := fun y : Bytes × Sig => y.2 ≠ blank) ?_ _ _) ?_
    · exact Seldom.after _ fun ω => (kept Γ _ ω).then fun ⟨_, _⟩ h => leaves_pure _ h
    rintro ⟨⟨m, sg⟩, st⟩ h
    obtain rfl : sg = blank := not_not.1 h
    show Leaves _ (accepts (LowerBounds.Exact.fixedHash H) 55 _ m blank >>= _)
    rw [blank_rejected]
    exact fun h => h.1
  set 𝒜 := relayThenForge H E sl w r t S level senders l msg out
  have fin (Γ) : ENNReal.ofReal (bareChance H E 𝒜 n (fun pk ω => withG Γ (host pk ω)) z) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  have key : mean (unif (Fin p.N → L.F → Fin 640 → Fq)) (fun Γ => ENNReal.ofReal
      (bareChance H E 𝒜 n (fun pk ω => withG Γ (host pk ω)) z)) ≤ 8⁻¹ ^ 640 := by
    rw [mean_redraw j]
    refine mean_le _ fun Γ _ => le_trans (le_of_eq (mean_congr _ fun x _ => ?_)) (whole Γ Unit Env.closed.answer ())
    exact (Env.ofReal_pr Env.closed _).trans ((Env.law_true _ _).trans (mean_pure _ _))
  have e : 𝔼 Γ, bareChance H E 𝒜 n (fun pk ω => withG Γ (host pk ω)) z =
      (mean (unif (Fin p.N → L.F → Fin 640 → Fq)) fun Γ => ENNReal.ofReal
        (bareChance H E 𝒜 n (fun pk ω => withG Γ (host pk ω)) z)).toReal := by
    rw [mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun Γ _ => fin Γ, ENNReal.toReal_natCast, Fintype.expect_eq_sum_div_card]
    exact congrArg (· / _) (sum_congr rfl fun Γ _ => (ENNReal.toReal_ofReal ENNReal.toReal_nonneg).symm)
  rw [e]
  refine (ENNReal.toReal_mono (ENNReal.pow_ne_top (by simp)) key).trans (le_of_eq ?_)
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, show (8 : ℝ) = 2 ^ 3 by norm_num, inv_pow, ← pow_mul, one_div]
end GyreHelped.Engine.Witness
