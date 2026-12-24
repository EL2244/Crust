import AllLive.Proof.Sessions.FitRun
/-! # Cells that all session games read alike, and reads of new cells -/
noncomputable section
namespace AllLive.Proof.Couple
open Classical Function Common Common.Hop
variable {Q Q' Z σ σ' α β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {G : Setting}

/-- Two tables agree at the cells that `P` names. -/
def Sync (P : Z → Prop) (T T' : Tab V) : Prop := ∀ z, P z → T' z = T z
theorem Sync.update {P : Z → Prop} {T T' : Tab V} (s : Sync P T T') (z : Z) (v : V z) :
    Sync P (update T z (some v)) (update T' z (some v)) := fun y p => by
  by_cases c : y = z
  · subst c; rw [update_self, update_self]
  · rw [update_of_ne c, update_of_ne c, s y p]
theorem Sync.left {P : Z → Prop} {T T₁ T' : Tab V} (s : Sync P T T') (e : ∀ z, P z → T₁ z = T z) : Sync P T₁ T' :=
  fun z p => (s z p).trans (e z p).symm
/-- New cells, read once each, give draws. -/
theorem Le.fresh (ν : (z : Z) → PMF (V z)) {h' : Host R' σ'} {t' : σ'} (z : Z) {T : Tab V} (un : T z = none) :
    Le (.plain (lazyHost ν)) h' (call z) T (Common.sample (ν z)) t' fun a T₁ a' u => a' = a ∧ u = t' ∧ ∀ y, y ≠ z → T₁ y = T y :=
  Le.peek (o := none) ((law_read ν z T).trans (by rw [un])) (law_sample ..) (fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩)
    fun _ _ => ⟨rfl, rfl, fun _ c => update_of_ne c ..⟩
theorem Le.freshEach (ν : (z : Z) → PMF (V z)) {h' : Host R' σ'} {t' : σ'} {n : ℕ} (c : Fin n → Z) (inj : Injective c)
    (g : (k : Fin n) → V (c k) → α) : ∀ T : Tab V, (∀ k, T (c k) = none) → Le (.plain (lazyHost ν)) h'
      (Common.each n fun k => g k <$> call (c k)) T (Common.each n fun k => g k <$> Common.sample (ν (c k))) t'
      fun a T₁ a' u => a' = a ∧ u = t' ∧ ∀ y, (∀ k, y ≠ c k) → T₁ y = T y := by
  induction n with
  | zero => exact fun _ _ => .pure ⟨rfl, rfl, fun _ _ => rfl⟩
  | succ n ih =>
    intro T un
    refine ((Le.fresh ν (c 0) (un 0)).map (J' := fun a T₁ a' u => a' = a ∧ u = t' ∧ ∀ y, y ≠ c 0 → T₁ y = T y)
      fun _ _ _ _ j => ⟨by rw [j.1], j.2⟩).bind fun a T₁ a' u ⟨e, e', o⟩ => ?_
    subst e e'
    refine (ih (fun k => c k.succ) (fun _ _ e => Fin.succ_injective _ (inj e)) (fun k => g k.succ) T₁
      fun k => (o _ fun e => Fin.succ_ne_zero _ (inj e)).trans (un _)).bind fun v T₂ v' w ⟨e, e', o'⟩ => ?_
    exact .pure ⟨by rw [e], e', fun y hy => (o' y fun k => hy _).trans (o y (hy 0))⟩

/-- The cells that all games read alike. -/
def _root_.AllLive.Proof.Low.shared : Low G → Bool | .s _ | .f _ | .pads .. | .mk .. => true | _ => false
abbrev Plain (p : L G α) : Prop := Law.Calls (!Low.shared ·) p 0
theorem Plain.call {z : Low G} (h : z.shared) : Plain (call z) := calls_call _ (by simp [h])
theorem Plain.bind {p : L G α} {f : α → L G β} (h : Plain p) (h' : ∀ a, Plain (f a)) : Plain (p >>= f) := calls_add (m := 0) h h'
theorem Plain.each {n : ℕ} {f : Fin n → L G α} (h : ∀ i, Plain (f i)) : Plain (each n f) := calls_each (n := 0) h
theorem plain_planted (b : Fixed G) (x) : Plain (planted b x) := by
  cases x with
  | expandA rho => exact calls_ite trivial (Plain.call rfl)
  | _ => exact Plain.call rfl
theorem plain_reads (split) (b : Fixed G) (c x) : Plain (reads split b c x) := by
  cases x with
  | commit gid j sd => exact calls_elim (Plain.call rfl) fun _ => trivial
  | commitPad gid j sd k =>
    exact calls_elim (calls_ite ((Plain.call rfl).bind fun _ => calls_map _ (Plain.call rfl)) (Plain.call rfl)) fun _ => trivial
  | expandA rho => exact plain_planted b (.expandA rho)
  | _ => exact ⟨le_rfl, fun _ => trivial⟩
theorem plain_at (tk : Dig) (u : Under G.r) : Plain (u.at (G := G) tk) := by cases u <;> exact Plain.call rfl
theorem plain_masks (keyed) (b : Fixed G) (i lb k) :
    Plain (each G.r.N fun j => if j ≠ i ∧ j ∉ G.C then pairMask keyed b i j lb k else pure 0) := by
  refine Plain.each fun j => calls_ite ?_ (calls_pure _)
  unfold pairMask; exact calls_ite (calls_map _ (Plain.call rfl)) (Plain.call rfl)
theorem plain_inner (keyed) (b : Fixed G) (i s lb k v K) : Plain (inner keyed b i s lb k v K) :=
  calls_map _ (plain_masks keyed b i lb k)
/-- The end of a Commit: the digest and the pads at the seed. -/
def ends (b : Fixed G) (gid : Dig) (i : G.Party) (n : ℕ) (fresh : Seed) (y : Fin G.r.K → Pair) (sd : Seed) : L G (Option (Tok G.r)) := do
  let cm ← call (Low.s (.commit gid i sd)); let pad ← each G.r.K fun k => call (Low.s (.commitPad gid i sd k))
  pure (some ⟨n, fresh, y, sd, cm, cellsOf b.k.a.2 y + pad⟩)
variable {h : Side R σ} {h' : Host R' σ'} {low : (z : Low G) → Prog Q R z.Ans} {low' : (z : Low G) → Prog Q' R' z.Ans}
  {I : σ → σ' → Prop}
/-- Reads of shared cells fit and keep `I`. -/
def Keeps (h : Side R σ) (h' : Host R' σ') (low : (z : Low G) → Prog Q R z.Ans) (low' : (z : Low G) → Prog Q' R' z.Ans)
    (I : σ → σ' → Prop) : Prop := ∀ z u u', z.shared → I u u' → Le h h' (low z) u (low' z) u' fun a v a' v' => a' = a ∧ I v v'
theorem Keeps.plain (k : Keeps h h' low low' I) {p : L G α} (c : Plain p) {t t'} (i : I t t') :
    Le h h' (p.via low) t (p.via low') t' fun a v a' v' => a' = a ∧ I v v' := Le.along k p c t t' i
theorem Keeps.inner (k : Keeps h h' low low' I) (keyed) (b : Fixed G) (i s lb j v) {K K'} (lv : Level K K') {t t'} (e : I t t') :
    Le h h' ((inner keyed b i s lb j v K).via low) t ((inner keyed b i s lb j v K').via low') t'
      fun r u r' u' => r'.1 = r.1 ∧ Level r.2 r'.2 ∧ r.2.written = K.written ∧ I u u' := by
  unfold Proof.inner
  rw [Common.via_map, Common.via_map]
  exact (k.plain (plain_masks keyed b i lb j) e).map fun _ _ _ _ j => ⟨by rw [j.1], lv, rfl, j.2⟩
theorem Keeps.ends (k : Keeps h h' low low' I) (b : Fixed G) (gid i n fresh y sd) {t t'} (e : I t t') :
    Le h h' ((ends b gid i n fresh y sd).via low) t ((ends b gid i n fresh y sd).via low') t'
      fun o u o' u' => ∃ a, o = some a ∧ o' = some a ∧ a.n = n ∧ a.fresh = fresh ∧ I u u' := by
  simp only [Couple.ends, Common.via_bind, Common.via_pure]
  refine Le.bind (k.plain (p := call (Low.s (.commit gid i sd))) (Plain.call rfl) e) fun _ _ _ _ j => ?_
  refine Le.bind (k.plain (p := each G.r.K fun k => call (Low.s (.commitPad gid i sd k))) (Plain.each fun _ => Plain.call rfl) j.2)
    fun _ _ _ _ j' => ?_
  exact Le.pure ⟨_, rfl, by rw [j.1, j'.1], rfl, rfl, j'.2⟩
abbrev lowHost (G : Setting) := lazyHost (Low.law (G := G) false)
abbrev LowTab (G : Setting) := Tab (Low.Ans (G := G))
theorem same_end {τ τ' : Type} (a : Bool) (_ : τ) (a' : Bool) (_ : τ') (e : a' = a) : indB a ≤ indB a' := by rw [e]
/-- Two ways to answer on the same cells that fit. -/
theorem stored_le {m m' : Sim G (Low.Ans (G := G))} {I : Fixed G → Tie G (LowTab G) (LowTab G)}
    (F : ∀ b, Fits (.plain (lowHost G)) (lowHost G) m m' b (I b)) (i : ∀ b, I b (fun _ => none) 0 ∅ (fun _ => none) fun _ => none)
    (ρ sharp) (A : Adversary G) : (stored ρ false m sharp).chance A ≤ (stored ρ false m' sharp).chance A := by
  rw [chance_stored, chance_stored]
  exact ENNReal.toReal_mono (avg_ne_top _ fun _ => indB_le_one _)
    (wholeRun_le F i ρ sharp A (fun r => indB r.1) (fun r => indB r.1) (fun _ _ d => d.elim) same_end)
end AllLive.Proof.Couple
