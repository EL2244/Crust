import Fips204.Proof.Derived.StepRnd
/-! # Third step: rho' and each rho'' are hidden

The names rho' and rho'' may be drawn at the start. A host draws them, with a value for each cell under each name. In world
true a call at a cell's point gets the cell's value, which is the game before this step unless two names are equal. In world
false it does not, and each cell is read once, which is Game 1. -/
noncomputable section
namespace Fips204.Derived.Hops
open Common Function Classical
open scoped ENNReal
set_option exponentiation.threshold 512
variable {N : ℕ} {Q Tok : Type} {A : Q → Type}

abbrev Names (N : ℕ) := Fin (N + 1) → Name
abbrev Place (N : ℕ) := Fin (N + 1) × Fin 65536
def slot (i : ℕ) : Fin 65536 := Fin.ofNat 65536 i
theorem cellPoint_slot (n : Name) (i : ℕ) : cellPoint n (slot i) = cellPoint n i := by
  simp only [cellPoint, integerToBytes_two, slot, Fin.val_ofNat]
  congr 2
  · exact Fin.ext (by simp only [Fin.val_ofNat]; omega)
  · congr 1; exact Fin.ext (by simp only [Fin.val_ofNat]; omega)
def pointB (n : Names N) (p : Place N) : Bytes := cellPoint (n p.1) p.2
theorem take_cellPoint (n : Name) (i : ℕ) : (cellPoint n i).take 64 = List.ofFn n := List.take_left' List.length_ofFn
theorem pointB_injective {n : Names N} (h : Injective n) : Injective (pointB n) := by
  rintro ⟨a, i⟩ ⟨a', i'⟩ e
  obtain rfl : a = a' := h (List.ofFn_injective ((take_cellPoint _ _).symm.trans ((congrArg _ e).trans (take_cellPoint _ _))))
  have := two_bytes (List.append_cancel_left e)
  have := i.isLt; have := i'.isLt
  exact congrArg _ (Fin.ext (by dsimp only at *; omega))
theorem name_le (h : Fin (N + 1)) {E : Names N → Prop} (one : ∀ n k k', E (update n h k) → E (update n h k') → k = k') :
    mean (unif (Names N)) (fun n => ind (E n)) ≤ .ofReal (1 / 2 ^ 512) := by
  rw [unif_lens (α := Names N) (· h) (fun n k => update n h k) (by simp) (by simp)]
  exact mean_le _ fun n _ => guess_le (one n)

/-- The start that draws rho and gives the token t. -/
def startWith (t : Tok) : Prog Q A (Rho × Tok) := sample (unif Long) >>= fun o => pure (bytesAt 0 32 o, t)
variable (strong : Option Bool) (full : Bool) (G : Bytes → ℕ → Fin 256) (b : Bound) (B : RealForger) (φ : Bool → Bool)
theorem play_start {α : Type} (o : Ops Q A N Tok) (l : PMF α) (f : α → Prog Q A (Rho × Tok)) :
    playN strong full G b { o with start := sample l >>= f } B =
      sample l >>= fun a => playN strong full G b { o with start := f a } B := rfl

/-! ## Names drawn at the start -/

/-- The routines whose tokens are numbers, under the names n. -/
def opsAt (n : Names N) : Ops Bytes (fun _ => Long) N (Fin (N + 1)) :=
  ⟨call, call, startWith 0, fun j _ => pure j.succ, fun h i => call (cellPoint (n h) i)⟩
theorem new_eq (hb : b.tries ≤ 13107) : oddNew N strong full G b B φ =
    mean (unif (Names N)) fun n => odd φ (fun _ => unif Long) (playN strong full G b (opsAt n) B) := by
  let W : Bytes ⊕ Fin (N + 1) → Type := Two (fun _ => Long) fun _ => Name
  let o : Ops (Bytes ⊕ Fin (N + 1)) W N Name := ⟨fun y => call (R := W) (.inl y), fun y => call (R := W) (.inl y),
    sample (unif Long) >>= fun o => (bytesAt 0 32 o, ·) <$> call (R := W) (.inr 0), fun j _ => call (R := W) (.inr j.succ),
    fun n i => call (R := W) (.inl (cellPoint n i))⟩
  have once : Slots (fun h : Fin (N + 1) => ((h : ℕ), none)) o :=
    ⟨fun _ _ => trivial, fun _ _ => trivial, ⟨fun _ => ⟨rfl, fun _ => trivial⟩, fun _ _ _ _ _ => trivial⟩,
      fun _ _ => ⟨⟨rfl, fun _ => trivial⟩, fun _ _ _ _ => trivial⟩⟩
  have e1 : Stands (fresh (unif Name)) id o
      { opsNew N 0 with start := sample (unif Long) >>= fun o => pure (bytesAt 0 32 o, bytesAt 32 64 o) } := by
    refine ⟨fun _ => .refl _, fun _ => .refl _, fun τ g t => ext_mean fun F => ?_, fun _ _ => .refl _, fun _ _ => .refl _⟩
    refine Eq.trans ?_ ((mean_lawWith_sample_seq ..).trans (mean_putAt (a := 32) (n := 64) (by decide) _)).symm
    simp only [bytesAt_putAt (a := 32) (n := 64) (by decide), bytesAt_putAt_of (a := 32) (.inl (by decide) : 0 + 32 ≤ 32 ∨ _)]
    exact (mean_bind ..).trans (congrArg _ (funext fun o => mean_bind ..))
  let o' (n : Names N) : Ops Bytes (fun _ => Long) N Name :=
    ⟨call, call, startWith (n 0), fun j _ => pure (n j.succ), fun k i => call (cellPoint k i)⟩
  have e2 (n : Names N) : Stands (fill n) id o (o' n) :=
    ⟨fun _ => .refl _, fun _ => .refl _, .refl _, fun _ _ => .refl _, fun _ _ => .refl _⟩
  have e3 (n : Names N) : Stands call n (opsAt n) (o' n) :=
    ⟨fun _ => .refl _, fun _ => .refl _, .refl _, fun _ _ => .refl _, fun _ _ => .refl _⟩
  have := (e1.play strong full G b B).symm.trans ((once.play strong full G b hb B).early.trans (Prog.Same.right _ fun n =>
    ((e2 n).play strong full G b B).trans (((e3 n).play strong full G b B).symm.trans (.of_eq (via_self _)))))
  rw [play_start] at this
  exact (mean_bind ..).symm.trans ((congrArg (mean · _) (this.lazy_eq _ _)).trans (mean_bind ..))

/-! ## The host -/

variable (N) in
def opsB : Ops (Hide.Call (Bytes ⊕ Place N) Bytes) (Ask fun _ => Long) N (Fin (N + 1)) where
  ask y := call (Hide.Call.ask y)
  look y := if Safe y then call (R := Ask fun _ => Long) (.send (.inl y)) else call (R := Ask fun _ => Long) (.look y)
  start := startWith 0
  opn j _ := pure j.succ
  cell h i := call (R := Ask fun _ => Long) (.send (.inr (h, slot i)))
def preB (s : Names N × (Place N → Long)) (y : Bytes) : Option Long :=
  @dite _ (∃ p, pointB s.1 p = y) (propDecidable _) (fun h => some (s.2 h.choose)) fun _ => none
variable (N) in
abbrev hostB : Still (fun _ : Bytes ⊕ Place N => Long) fun _ : Bytes => Long where
  σ := Names N × (Place N → Long)
  ω := (unif (Names N)).bind fun n => (unif (Place N → Long)).map (n, ·)
  ν _ := unif Long
  send s := Sum.elim call fun p => pure (s.2 p)
  read w s y := if w then (preB s y).elim (call y) pure else call y
  hit s y := ∃ p, pointB s.1 p = y
/-- The routines in a world whose calls of H are answered by rd and whose cells hold g. -/
def opsHeld (rd : Bytes → Prog Bytes (fun _ => Long) Long) (g : Place N → Long) : Ops Bytes (fun _ => Long) N (Fin (N + 1)) :=
  ⟨rd, rd, startWith 0, fun j _ => pure j.succ, fun h i => pure (g (h, slot i))⟩
theorem readB_off (w : Bool) (s : (hostB N).σ) {y : Bytes} (h : ¬ (hostB N).hit s y) : (hostB N).read w s y = call y := by
  cases w
  · rfl
  · simp only [if_true, preB, dif_neg h, Option.elim_none]
theorem standsB (w : Bool) (s : (hostB N).σ) : Stands ((hostB N).answer w s) id (opsB N) (opsHeld ((hostB N).read w s) s.2) where
  ask y := .of_eq (via_call ..)
  look y := .of_eq (by
    show (if Safe y then _ else _ : Prog _ _ Long).via _ = _
    split
    · next h => exact (via_call ..).trans (readB_off w s (by rintro ⟨p, rfl⟩; exact h.2.1 (length_cellPoint ..))).symm
    · exact via_call ..)
  start := .refl _
  opn _ _ := .refl _
  cell _ _ := .refl _
theorem trueB : (mean (unif (Names N)) fun n => odd φ (fun _ => unif Long) (playN strong full G b (opsAt n) B)) ≤
    (mean (hostB N).ω fun s => odd φ (hostB N).ν ((playN strong full G b (opsB N) B).via ((hostB N).answer true s))) +
      ((N + 1) * N : ℕ) * .ofReal (1 / 2 ^ 512) := by
  simp only [mean_bind, mean_map]
  refine (mean_le_add_bad (B := fun n => ¬ Injective n) _ (fun _ => odd_le_one ..) fun n _ hn => le_of_eq ?_).trans
    (add_le_add le_rfl ?_)
  · have hn := pointB_injective (not_not.1 hn)
    have t := Hop.tables.2.2.2 Bytes (Place N) Long Bool (pointB n) (playN strong full G b (opsAt n) B) hn
    refine (congrArg (mean · _) t).trans ((mean_bind ..).trans ?_)
    refine congrArg₂ mean (by congr!) (funext fun g => ?_)
    have e : Stands ((hostB N).read true (n, g)) id (opsAt n) (opsHeld ((hostB N).read true (n, g)) g) := by
      refine ⟨fun _ => .of_eq (via_call ..), fun _ => .of_eq (via_call ..), .refl _, fun _ _ => .refl _,
        fun h i => .of_eq ((via_call ..).trans ?_)⟩
      have x : ∃ p, pointB n p = cellPoint (n h) i := ⟨(h, slot i), cellPoint_slot ..⟩
      simp only [if_true, preB, id, dif_pos x, Option.elim_some]
      exact congrArg (fun p => pure (g p)) (hn (a₂ := (h, slot i)) (x.choose_spec.trans (cellPoint_slot ..).symm))
    refine congrArg (mean · _) (Eq.trans ?_ ((e.play strong full G b B).trans
      ((standsB true (n, g)).play strong full G b B).symm |>.lazy_eq _ _))
    exact (lazy_route _ (preB (n, g)) injective_id _ fun z => by
      rw [Option.or_none, preB]
      by_cases h : ∃ f, pointB n f = z
      · rw [dif_pos h]; dsimp only; rw [dif_pos h]
      · rw [dif_neg h]; dsimp only; rw [dif_neg h]).symm
  · refine (mean_ind_mono _ (E' := fun n => ∃ p ∈ (Finset.univ : Finset (Fin (N + 1))).offDiag, n p.1 = n p.2)
      fun n _ hn => ?_).trans ((mean_ind_exists_le _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p hp => name_le p.1 ?_).trans ?_))
    · obtain ⟨i, j, e, ne⟩ := not_injective_iff.1 hn
      exact ⟨(i, j), by simpa using ne, e⟩
    · have ne : p.2 ≠ p.1 := fun e => (Finset.mem_offDiag.1 hp).2.2 e.symm
      intro n k k' e e'
      simp only [update_self, update_of_ne ne] at e e'
      exact e.trans e'.symm
    · rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.mul_succ, Nat.add_sub_cancel]
theorem hiddenB (P : Prog (Hide.Call (Bytes ⊕ Place N) Bytes) (Ask fun _ => Long) (Option Bytes)) : mean (hostB N).ω (fun s =>
    mean (lazy (hostB N).ν (P.via ((hostB N).answer false s)) fun _ => none) fun a => ind (∃ p ∈ a, (hostB N).hit s p)) ≤
      .ofReal ((N + 1) / 2 ^ 512) := by
  simp only [mean_bind, mean_map]
  rw [mean_comm]
  refine mean_le _ fun g _ => ?_
  have e (n) : (hostB N).answer false (n, g) = (hostB N).answer false (0, g) := by funext x; cases x <;> rfl
  simp only [e]
  rw [mean_comm]
  refine mean_le _ fun a _ => ?_
  rcases a with _ | y
  · simp
  refine (mean_ind_mono _ (E' := fun n => ∃ h ∈ (Finset.univ : Finset (Fin (N + 1))), y.take 64 = List.ofFn (n h)) ?_).trans
    ((mean_ind_exists_le _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun h _ => name_le h ?_).trans (le_of_eq ?_)))
  · rintro n - ⟨_, ⟨⟩, p, rfl⟩
    exact ⟨p.1, Finset.mem_univ _, take_cellPoint ..⟩
  · intro n k k' e e'
    simp only [update_self] at e e'
    exact List.ofFn_injective (e.symm.trans e')
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; push_cast; ring

/-! ## World false is Game 1 -/

theorem falseB (hb : b.tries ≤ 13107) :
    (mean (hostB N).ω fun s => odd φ (hostB N).ν ((playN strong full G b (opsB N) B).via ((hostB N).answer false s))) =
      odd φ (fun _ => unif Long) (plainGame N strong full G b (fun _ => sample (unif Long)) B) := by
  let W : Bytes ⊕ Place N → Type := Two (fun _ => Long) fun _ => Long
  let o : Ops (Bytes ⊕ Place N) W N (Fin (N + 1)) := ⟨fun y => call (R := W) (.inl y), fun y => call (R := W) (.inl y),
    startWith 0, fun j _ => pure j.succ, fun h i => call (R := W) (.inr (h, slot i))⟩
  have cell (h : Fin (N + 1)) (i : ℕ) (hi : i < 65536) : Once (o.cell h i)
      ((fun p : Place N => ((p.1 : ℕ), some (p.2 : ℕ))) ⁻¹' {((h : ℕ), some i)}) :=
    ⟨congrArg (fun x => ((h : ℕ), some x)) (Nat.mod_eq_of_lt hi), fun _ => trivial⟩
  have once : Slots (fun p : Place N => ((p.1 : ℕ), some (p.2 : ℕ))) o :=
    ⟨fun _ _ => trivial, fun _ _ => trivial, ⟨fun _ => trivial, fun _ => cell 0⟩, fun j _ => ⟨trivial, cell j.succ⟩⟩
  let u : Ops Bytes (fun _ => Long) N Unit := ⟨call, call, startWith (), fun _ _ => pure (), fun _ _ => sample (unif Long)⟩
  have e1 : Stands (fresh (unif Long)) (fun _ => ()) o u :=
    ⟨fun _ => .refl _, fun _ => .refl _, .refl _, fun _ _ => .refl _, fun _ _ => .refl _⟩
  have e2 (g : Place N → Long) : Stands (fill g) id o (opsHeld call g) :=
    ⟨fun _ => .refl _, fun _ => .refl _, .refl _, fun _ _ => .refl _, fun _ _ => .refl _⟩
  have e3 (x : Long) : Stands call (fun _ => ()) (opsOf N (fun _ => sample (unif Long)) x)
      { u with start := pure (bytesAt 0 32 x, ()) } :=
    ⟨fun _ => .refl _, fun _ => .refl _, .refl _, fun _ _ => (Prog.Same.right (sample (unif Seed32)) fun _ =>
      Prog.Same.sample_const (unif Long) (pure ())).trans (Prog.Same.sample_const _ _), fun _ _ => .refl _⟩
  have e4 : (plainGame N strong full G b (fun _ => sample (unif Long)) B).Same (playN strong full G b u B) :=
    (Prog.Same.sample_const _ _).trans ((Prog.Same.right _ fun x => (Prog.Same.of_eq (via_self _).symm).trans
      ((e3 x).play strong full G b B)).trans (.of_eq (play_start strong full G b B u _ _).symm))
  have := e4.trans ((e1.play strong full G b B).symm.trans ((once.play strong full G b hb B).early.trans
    (Prog.Same.right _ fun g => (e2 g).play strong full G b B)))
  simp only [mean_bind, mean_map]
  refine Eq.trans (congrArg _ (funext fun n => congrArg _ (funext fun g =>
    congrArg (mean · _) (((standsB false (n, g)).play strong full G b B).lazy_eq _ _)))) ((mean_const _ (mean (unif (Place N → Long))
      fun g => odd φ (fun _ => unif Long) (playN strong full G b (opsHeld call g) B))).trans ?_)
  exact (mean_bind ..).symm.trans (congrArg (mean · _) (this.lazy_eq _ _)).symm

variable {B}
theorem stepName {v : Gains} (hv : v.Bounds Sum.isLeft B) (hB : Sends Sum.isLeft B N) (hb : b.tries ≤ 13107) :
    ∃ x : ℝ≥0∞, x ≤ 1 ∧ oddNew N strong full G b B φ ≤ x + ((N + 1) * N : ℕ) * .ofReal (1 / 2 ^ 512) ∧
      Near x.toReal (odd φ (fun _ => unif Long) (plainGame N strong full G b (fun _ => sample (unif Long)) B)).toReal
        (v.hideX 1 (N + 2) ((N + 1) / 2 ^ 512)) (v.hideE 1 (N + 2) ((N + 1) / 2 ^ 512)) := by
  have cost (m : Hide.Call (Bytes ⊕ Place N) Bytes → Bool) (c : ℕ) (h1 : ∀ x, m (.send x) = false)
      (h2 : ∀ y, (m (.look y)).toNat ≤ c) : Costs m c 0 (opsB N) :=
    ⟨fun y => .ite (.call_zero (h1 _) _) ((Prog.Calls.call _).mono (h2 y)),
      fun y h => by rw [show (opsB N).look y = _ from if_pos h]; exact .call_zero (h1 _) _,
      fun _ => trivial, fun _ _ => trivial, fun _ _ => .call_zero (h1 _) _⟩
  refine ⟨_, mean_le_one _ fun _ => odd_le_one .., (new_eq strong full G b B φ hb).trans_le (trueB strong full G b B φ), ?_⟩
  rw [← falseB strong full G b B φ hb]
  refine (hostB N).near (resists_play strong full G b (opsB N) (fun _ => rfl) (cost _ 0 (fun _ => rfl) fun _ => le_rfl)
    (cost _ 1 (fun _ => rfl) fun _ => le_rfl) hv hB (by positivity)) (by positivity) (fun w s p => ?_)
    (fun s p h => readB_off true s h) hiddenB φ
  cases w
  · exact fun _ => trivial
  · show NoDraw ((preB s p).elim _ pure)
    cases preB s p
    exacts [fun _ => trivial, trivial]

end Fips204.Derived.Hops
