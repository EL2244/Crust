import Ogive.Proof.Three.CoreRel
import Common.Tools.Given
/-! # The completion of a content: the draws on both sides -/
noncomputable section
namespace Ogive.Three.Proof.CoreTie
open Classical Common Common.Hop Three.Front
open Function hiding eval
open Finset hiding image
variable {Γ : Setting} {α Y : Type} {g : Table Γ} {A : Mat} {x : Pair} {w : Written Γ}

abbrev Trial (Γ : Setting) := (model Γ).Kind × (model Γ).Known × Core.Stage
/-- The state σ' has the entries new at the places idx that are on, and else those of σ. -/
structure Sets {n : ℕ} (idx : Fin n → ℕ) (act : Fin n → Prop) (new : Fin n → Trial Γ) (σ σ' : CoreState Γ) : Prop where
  (key : σ'.key = σ.key) (placed : σ'.placed = σ.placed) (length : σ'.attempts.length = σ.attempts.length)
  (here : ∀ i, act i → σ'.attempts[idx i]? = some (new i)) (there : ∀ m, (∀ i, act i → idx i ≠ m) → σ'.attempts[m]? = σ.attempts[m]?)
/-- Calls that each draw a value and set one entry. -/
theorem law_sets {Q : Type} {R : Q → Type} (H : (c : Q) → CoreState Γ → PMF (R c × CoreState Γ)) {n : ℕ} (idx : Fin n → ℕ) (act : Fin n → Prop) (inj : ∀ i j, act i → act j → idx i = idx j → i = j) (f : Fin n → Prog Q R α)
    (q : Fin n → PMF Y) (out : Fin n → Y → α) (old : Fin n → Trial Γ) (new : Fin n → Y → Trial Γ)
    (h : ∀ i σ, (act i → σ.attempts[idx i]? = some (old i)) → lawWith H (f i) σ =
      (q i).map fun y => (out i y, if act i then { σ with attempts := σ.attempts.set (idx i) (new i y) } else σ))
    (σ : CoreState Γ) (pre : ∀ i, act i → σ.attempts[idx i]? = some (old i)) : ∃ fin : (Fin n → Y) → CoreState Γ,
      lawWith H (each n f) σ = (each n q).map (fun y => (fun i => out i (y i), fin y)) ∧ ∀ y, Sets idx act (fun i => new i (y i)) σ (fin y) := by
  induction n generalizing σ with
  | zero =>
    refine ⟨fun _ => σ, ?_, fun _ => ⟨rfl, rfl, rfl, fun i => i.elim0, fun _ _ => rfl⟩⟩
    show PMF.pure _ = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map]; exact congrArg PMF.pure (Prod.ext (funext fun i => i.elim0) rfl)
  | succ n ih =>
    let up (y : Y) : CoreState Γ := if act 0 then { σ with attempts := σ.attempts.set (idx 0) (new 0 y) } else σ
    have off (y m) (e : act 0 → idx 0 ≠ m) : (up y).attempts[m]? = σ.attempts[m]? := by
      simp only [up]; split_ifs with o
      exacts [List.getElem?_set_ne (e o), rfl]
    have ne (i : Fin n) (o : act i.succ) (o' : act 0) : idx 0 ≠ idx i.succ := fun e => Fin.succ_ne_zero i (inj _ _ o o' e.symm)
    choose fin law sets using fun y => ih (fun i => idx i.succ) (fun i => act i.succ) (fun i j a b e => Fin.succ_injective _ (inj _ _ a b e)) (fun i => f i.succ)
      (fun i => q i.succ) (fun i => out i.succ) (fun i => old i.succ) (fun i => new i.succ) (fun i => h i.succ) (up y)
      fun i o => (off y _ (ne i o)).trans (pre _ o)
    refine ⟨fun y => fin (y 0) (Fin.tail y), ?_, fun y => ?_⟩
    · have e0 := h 0 σ (pre 0)
      have e1 : each (n + 1) q = (q 0).bind fun a => (each n fun i => q i.succ).bind fun v => PMF.pure (Fin.cons a v) := rfl
      rw [each_succ, lawWith_seq, e0, PMF.bind_map, e1, PMF.map_bind]
      refine congrArg _ (funext fun a => ?_)
      refine (lawWith_seq H _ _ (up a)).trans ?_
      rw [law, PMF.bind_map, PMF.map_bind]
      refine congrArg _ (funext fun v => ?_)
      rw [PMF.pure_map]
      refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) rfl)
      cases i using Fin.cases <;> rfl
    · have s := sets (y 0) (Fin.tail y)
      have k : (up (y 0)).key = σ.key ∧ (up (y 0)).placed = σ.placed ∧ (up (y 0)).attempts.length = σ.attempts.length := by
        simp only [up]; split_ifs; exacts [⟨rfl, rfl, List.length_set⟩, ⟨rfl, rfl, rfl⟩]
      refine ⟨s.key.trans k.1, s.placed.trans k.2.1, s.length.trans k.2.2, fun i o => ?_, fun m e => (s.there m fun i => e i.succ).trans (off _ _ (e 0))⟩
      cases i using Fin.cases with
      | zero =>
        rw [s.there _ fun i o' => (ne i o' o).symm]
        simp only [up, if_pos o]
        exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 (pre 0 o)).1
      | succ i => exact s.here i o
theorem given_map' {β γ : Type} (p : PMF β) (f : β → γ) (t : γ → Prop) : given (p.map f) t = (given p fun b => t (f b)).map f := by
  by_cases h : ∃ b ∈ {b | t (f b)}, b ∈ p.support
  · have h' : ∃ c ∈ {c | t c}, c ∈ (p.map f).support := h.elim fun b hb => ⟨f b, hb.1, (PMF.mem_support_map_iff ..).2 ⟨b, hb.2, rfl⟩⟩
    rw [given, given, dif_pos h, dif_pos h']
    have tot : ∑' c, {c | t c}.indicator (p.map f) c = ∑' b, {b | t (f b)}.indicator p b := by
      rw [← PMF.toOuterMeasure_apply, ← PMF.toOuterMeasure_apply, PMF.toOuterMeasure_map_apply]; rfl
    ext c
    rw [PMF.filter_apply, PMF.map_apply (p := p.filter _ h), tot]
    simp only [PMF.filter_apply, Set.indicator_apply, Set.mem_ofPred_eq, PMF.map_apply]
    split_ifs with tc
    · rw [← ENNReal.tsum_mul_right]; refine tsum_congr fun b => ?_
      split_ifs with e e'
      exacts [rfl, (e' (e ▸ tc)).elim, zero_mul _]
    · rw [zero_mul]; refine (ENNReal.tsum_eq_zero.2 fun b => ?_).symm
      split_ifs with e e'
      exacts [(tc (e ▸ e')).elim, zero_mul _, rfl]
  · have h' : ¬ ∃ c ∈ {c | t c}, c ∈ (p.map f).support := fun ⟨c, a, k⟩ => by
      obtain ⟨b, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 k; exact h ⟨b, a, m⟩
    rw [given, given, dif_neg h, dif_neg h']
theorem nonceLaw_eq (A : Mat) : Γ.D.nonceLaw A = (given Γ.D.coins fun c => (Γ.D.nonce A c).isSome).map fun c => (Γ.D.nonce A c).getD 0 := by
  show PMF.map _ (given (Γ.D.coins.map _) _) = _
  rw [given_map', PMF.map_comp]; rfl
theorem mem_hiddenSet {S : Seats Γ} {c : Fin 3} : c ∈ hiddenSet S ↔ Hidden S c := by simp [hiddenSet]
theorem group_inj {S : Seats Γ} (s : Seated .three S) {c c' : Fin 3} (h : S.group c = S.group c') : c = c' := by
  have inj : Injective S := StrictMono.injective s
  have a := (mem_group S c' (S c)).1 (h ▸ (mem_group S c _).2 (.inl rfl))
  have b := (mem_group S c' (S (c + 1))).1 (h ▸ (mem_group S c _).2 (.inr rfl))
  exact (by decide : ∀ c c' : Fin 3, (c' = c ∨ c' + 1 = c) → (c' = c + 1 ∨ c' + 1 = c + 1) → c = c') c c' (a.imp (@inj _ _) (@inj _ _)) (b.imp (@inj _ _) (@inj _ _))

section
variable (g A w) (S : Seats Γ) (pid toss : Hash)
/-- The values of all groups, from the hidden nonces y. -/
def valuesOf (j : ℕ) (y : Fin 3 → Pair) (c : Fin 3) : Γ.ρ.Value :=
  if Hidden S c then Γ.ρ.value (image A (y c)) else (eval (view g w) (drawn A pid S toss j c).run).getD 0
def valueL (j : ℕ) (c : Fin 3) : L Γ Γ.ρ.Value := if Hidden S c then (fun k => Γ.ρ.value (image A ((Γ.D.nonce A k).getD 0))) <$> cell (.coins A (pid, S.group c, toss, j))
  else (·.getD 0) <$> low .split A w (drawn A pid S toss j c).run
def lawOf (c : Fin 3) : PMF Pair := if c ∈ hiddenSet S then Γ.D.nonceLaw A else pure 0
/-- The cells of the coins of an attempt. -/
def CoinsAt (j : ℕ) (z : Cell Γ) : Prop := ∃ c, z = .coins A (pid, S.group c, toss, j)
def Filled (j : ℕ) (y : Fin 3 → Pair) (T : Lazy Γ) : Prop := (∀ c, Hidden S c → (T (.coins A (pid, S.group c, toss, j))).isSome) ∧ y = nonces A T S pid toss j
end
variable {S : Seats Γ} {pid toss : Hash} {j : ℕ}
theorem quiet_drawn {c : Fin 3} (h : ¬ Hidden S c) : Only Quiet (drawn A pid S toss j c).run :=
  only_drawn ⟨trivial, fun _ => not_not.1 h⟩ ⟨trivial, fun _ => not_not.1 h⟩
theorem serve_valueOf (c : Fin 3) : (valueOf (direct 3) A S pid toss j c).serve (serveSec .split A) w = (·, w) <$> valueL A w S pid toss j c := by
  by_cases h : Hidden S c
  · rw [valueOf, nonceOf, valueL, if_pos ⟨rfl, h⟩, if_pos ⟨rfl, h⟩, if_pos h]
    simp only [Common.serve_map, sec, Common.serve_call, serveSec, Functor.map_map]
  · rw [valueOf, valueL, if_neg fun k => h k.2, if_neg h, Common.serve_map, run, serve_via A w _ (look .split A w) _ fun z => Common.serve_call ..]
    simp only [low, Functor.map_map]
theorem Filled.keep {y T T'} (h : Filled A S pid toss j y T) (e : ∀ z, CoinsAt A S pid toss j z → T' z = T z) : Filled A S pid toss j y T' :=
  ⟨fun c k => by rw [e _ ⟨c, rfl⟩]; exact h.1 c k, h.2.trans (funext fun c => by rw [nonces, nonces, e _ ⟨c, rfl⟩])⟩
/-- One attempt. -/
theorem le_values (s : Seated .three S) (T : Lazy Γ) (new : ∀ z, CoinsAt A S pid toss j z → T z = none) :
    Le (lz g (each 3 (valueL A w S pid toss j)) T) (each 3 (lawOf A S))
      fun y b => Off (CoinsAt A S pid toss j) T y.2 ∧ y.1 = valuesOf g A w S pid toss j b ∧ Filled A S pid toss j b y.2 := by
  rw [lz_each]
  refine (le_each _ _ _ (fun c z => z = .coins A (pid, S.group c, toss, j)) (fun _ => True)
    (fun c a b T => a = valuesOf g A w S pid toss j (fun _ => b) c ∧ (Hidden S c → (T (.coins A (pid, S.group c, toss, j))).isSome) ∧ b = nonces A T S pid toss j c)
    (fun c c' z a b => group_inj s (by rw [a] at b; injection b with _ b; exact congrArg (·.2.1) b)) (fun _ _ _ _ => trivial)
    (fun c a b T T' r e => ⟨r.1, by rw [e _ rfl]; exact r.2.1, by rw [nonces, e _ rfl]; exact r.2.2⟩) (fun c T _ n => ?_) T trivial fun c z e => new z ⟨c, e⟩).mono
    fun y b ⟨o, r⟩ => ⟨fun z n => o z fun ⟨c, e⟩ => n ⟨c, e⟩, funext fun c => (r c).1, fun c => (r c).2.1, funext fun c => (r c).2.2⟩
  show Le (lz g _ T) _ _
  by_cases h : Hidden S c
  · rw [valueL, if_pos h, lz_map, lz_cell g T (by trivial), lawOf, if_pos (mem_hiddenSet.2 h), nonceLaw_eq]
    refine Le.map ((le_cell _ (n _ rfl)).mono fun y b ⟨e, _⟩ => ?_)
    subst e
    exact ⟨Off.update (S := (· = Cell.coins A (pid, S.group c, toss, j))) T rfl _, (if_pos h).symm, fun _ => by simp, by simp [nonces, h]⟩
  · rw [valueL, if_neg h, lz_map, lz_low g A w T (quiet_drawn h), PMF.pure_map, lawOf, if_neg fun k => h (mem_hiddenSet.1 k)]
    exact Le.pure ⟨Off.refl _ _, (if_neg h).symm, fun k => (h k).elim, (if_neg h).symm⟩
end Ogive.Three.Proof.CoreTie
