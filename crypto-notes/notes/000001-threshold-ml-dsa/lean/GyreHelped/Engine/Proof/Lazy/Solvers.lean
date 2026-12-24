import GyreHelped.Engine.Proof.Lazy.Attempts
import GyreHelped.Engine.Proof.Lazy.Draws
/-! # The bits that the layers above the simulator draw -/
noncomputable section
namespace GyreHelped.Engine.Lazy
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
variable {Q Q₁ Q₂ α β σ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {w : Q → ℕ} {w₂ : Q₂ → ℕ}

/-- A program run up to a place and then on from it costs what it costs in one run. -/
theorem cost_upTo (stop : Q → Bool) {h : (x : Q) → σ → Prog Q₁ R₁ (R x × σ)} {up : (y : Q₁) → Prog Q₂ R₂ (R₁ y)}
    (hh : ∀ x s, Cost w₂ ((h x s).via up) (w x)) {k : ℕ} {c : Prog Q R α} {n : ℕ} (hc : Cost w c n) (s : σ)
    {f : Bare.Path c × σ → Prog Q₂ R₂ β} (hf : ∀ y m, Cost w (Bare.Path.rest c y.1) m → Cost w₂ (f y) (m + k)) :
    Cost w₂ ((Bare.upTo stop h c s).via up >>= f) (n + k) := by
  induction c generalizing n s with
  | ret a => exact hf ((), s) n trivial
  | draw μ g ih =>
    obtain ⟨b, hb, hs, hc⟩ := hc
    refine ⟨b, by omega, hs, fun x => ?_⟩
    show Cost w₂ (((Bare.upTo stop h (g x) s >>= fun y => pure (⟨x, y.1⟩, y.2)).via up) >>= f) _
    rw [via_bind, bind_assoc]
    exact (ih x (hc x) s fun y m e => hf (⟨x, y.1⟩, y.2) m e).mono (by omega)
  | ask x g ih =>
    unfold Bare.upTo
    split_ifs
    · exact hf (.inl (), s) n hc
    · show Cost w₂ (((h x s >>= fun r => Bare.upTo stop h (g r.1) r.2 >>= fun y => pure (.inr ⟨r.1, y.1⟩, y.2)).via up) >>= f) _
      rw [via_bind, bind_assoc]
      refine ((hh x s).bind (m := n - w x + k) fun r => ?_).mono (by have := hc.1; omega)
      rw [via_bind, bind_assoc]
      exact ih r.1 (hc.2 r.1) r.2 fun y m e => hf (.inr ⟨r.1, y.1⟩, y.2) m e
theorem Cost.closed {c : Prog Empty (fun _ => Unit) α} {w : Empty → ℕ} {n : ℕ} (h : Cost w c n) (g : Empty → Prog Q₂ R₂ Unit) :
    Cost w₂ (c.via g) n := by
  induction c generalizing n with
  | ret a => trivial
  | draw μ k ih => obtain ⟨b, hb, hs, h⟩ := h; exact ⟨b, hb, hs, fun x => ih x (h x)⟩
  | ask x => exact x.elim
theorem cost_accepts (H : Bytes → Out) (pk m σ) (f : Prop → β) :
    Cost w (accepts (fun x => (pure (H x) : Prog Q R Out)) 55 pk m σ >>= fun a => pure (f a)) 0 := trivial
theorem Bits.cost {μ : PMF α} {n : ℕ} (h : Bits μ n) : Cost w (Common.sample μ : Prog Q R α) n := .sample h
theorem Cost.tail {c : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (h : Cost w c n) (hf : ∀ a, Cost w (f a) 0) :
    Cost w (c >>= f) n := h.bind hf
theorem Cost.last {μ : PMF α} {f : α → Prog Q R β} {n : ℕ} (h : Bits μ n) (hf : ∀ a, Cost w (f a) 0) :
    Cost w (Common.sample μ >>= f) n := Cost.draw h hf

variable {p : Setup} {L : Layer.LockField} (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat) (A : ℕ)
attribute [local irreducible] Cost Bits
theorem cost_oracleAt {K : Type} (tab : K → Option (Fin 640 → Fq)) (k : K) : Cost w (Layer.oracleAt (R := R) tab k) 14720 := by
  unfold Layer.oracleAt
  split
  · exact .pure _ _
  · exact Cost.last (bits_unif (k := 640) _ (by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin])) fun _ => .pure _ _
/-- The weights of the asks in the wrapped, the online and the signing layer, for `A` bits an attempt and `X` a round. -/
def wrappedCost : (Layer.W H expandA).Q ⊕ prep.Ask → ℕ | .inr (.attempt ..) => A | _ => 0
def onlineCost : (Layer.W H expandA).Q ⊕ Online.Ask → ℕ | .inr (.attempt ..) => A | .inr (.reveal ..) => 23 * 2816 | _ => 0
def layerCost (X : ℕ) : (Layer.W H expandA).Q ⊕ Layer.Ask L p.N → ℕ
  | .inr (.oracle ..) => 14720 | .inr (.round1 ..) | .inr (.round2 ..) | .inr (.round3 ..) => X | _ => 0

theorem cost_late (X : ℕ) (pk C held) (x) (st : Bare.Late (Name p) L p.N) :
    Cost (layerCost H expandA X) (Bare.late H expandA L pk C held x st) (bareCost H expandA 14720 X x) := by
  rcases x with x | x
  · exact Empty.elim x
  cases x <;> simp only [Bare.late] <;> repeat' (first
    | exact Cost.pure _ _
    | refine (cost_digest H _ _).free fun _ => ?_
    | refine Cost.tail (.call _ le_rfl) fun _ => ?_
    | refine Cost.tail (cost_oracleAt _ _) fun _ => ?_
    | split)
theorem cost_early (X : ℕ) (x) (tab : Bare.Table (Name p) L p.N) :
    Cost (onlineCost H expandA A) ((Bare.early H expandA L x tab).via fun y =>
      call (R := Two (Layer.W H expandA).R Online.Ask.Reply) (Sum.inl y)) (bareCost H expandA 14720 X x) := by
  rcases x with x | x
  · exact Empty.elim x
  cases x
  case oracle d j g =>
    exact (cost_oracleAt (w := fun _ => 0) tab (d, j, g)).closed _
  all_goals exact .pure _ _
theorem cost_simulator (T pk C K held x) (st : Layer.Sim L p.N) : Cost (onlineCost H expandA A) (Layer.simulator H expandA L T pk C K held x st)
    (layerCost H expandA (A + 23 * ((p.N + 1) * (3764 + p.N * sl.d))) x) := by
  have e := card_field sl
  have b1 : Bits (unif (Fin 308 → Fq)) (23 * 308) := bits_unif _ (by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin])
  have b2 : Bits (unif (Fin p.N → L.F)) (23 * (sl.d * p.N)) := bits_unif _ (by rw [Nat.card_fun, e, Nat.card_fin, pow_mul])
  have b3 : Bits (unif (Fin p.N → Fin 640 → Fq)) (23 * (640 * p.N)) :=
    bits_unif _ (by rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.card_fin, pow_mul])
  have b4 : Bits (unif (Layer.Third L p.N)) (23 * (640 + sl.d * p.N)) := bits_unif _ (by
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, e, ← pow_add, ← pow_mul, le_refl])
  have l : 3764 + sl.d * p.N + 640 * p.N ≤ (p.N + 1) * (3764 + p.N * sl.d) := by nlinarith [Nat.zero_le (p.N * (p.N * sl.d))]
  generalize (p.N + 1) * (3764 + p.N * sl.d) = E at l
  rcases x with x | x
  · exact Empty.elim x
  cases x <;> simp only [Layer.simulator, layerCost] <;> repeat' (first
    | with_reducible exact Cost.pure _ _
    | with_reducible refine Cost.free (Cost.pure _ _) fun _ => ?_
    | with_reducible refine (cost_digest H _ _).free fun _ => ?_
    | with_reducible refine Cost.tail (cost_oracleAt _ _) fun _ => ?_
    | with_reducible refine Cost.mono (Cost.tail (.call _ le_rfl) fun _ => ?_) (by simp only [onlineCost]; omega)
    | with_reducible refine Cost.mono (Cost.last b1 fun _ => ?_) (by omega)
    | with_reducible refine Cost.mono (Cost.last bits_late fun _ => ?_) (by omega)
    | with_reducible refine Cost.mono (Cost.last b4 fun _ => ?_) (by omega)
    | with_reducible refine Cost.mono (Cost.draw b2 fun _ => Cost.last b3 fun _ => ?_) (by omega)
    | split)
theorem cost_toOnline {B : Bare.Forger H expandA (Name p) L p.N} {n : ℕ} (T C pk)
    (h : Cost (bareCost H expandA 14720 (A + 23 * ((p.N + 1) * (3764 + p.N * sl.d)))) (B pk) n) :
    Cost (onlineCost H expandA A) (Layer.toOnline H expandA T (Bare.toLayer H expandA L C B) pk)
      (n + 23 * (p.N * (1280 + p.N * 256 * sl.d))) := by
  have b : Bits (unif (Fin p.N → Layer.KeyShare L p.N)) (23 * (p.N * (1280 + p.N * 256 * sl.d))) := bits_unif _ (by
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, card_field sl, ← pow_add, ← pow_mul]
    exact pow_le (le_of_eq (by ring)))
  unfold Layer.toOnline Bare.toLayer
  simp only [via_bind, bind_assoc]
  refine cost_upTo _ (cost_early H expandA A _) h _ fun y m e => ?_
  simp only [via_pure, pure_bind]
  split_ifs
  · exact .pure _ _
  · exact (Cost.draw b fun _ => (((e.serve (cost_late H expandA _ _ _ _) _).map _).serve (cost_simulator sl H expandA A _ _ _ _ _) _).map _).mono
      (by omega)
theorem cost_toWrapped {B : Online.Forger H expandA} {n : ℕ} {pk} (h : Cost (onlineCost H expandA A) (B pk) n) :
    Cost (wrappedCost H expandA A) (Online.toWrapped H expandA B pk) n := by
  refine (h.serve (fun x k => ?_) _).map _
  rcases x with x | x
  · exact Empty.elim x
  cases x <;> simp only [Online.relay, onlineCost]
  · exact Cost.mono (Cost.tail (.call _ le_rfl) fun _ => .pure _ _) (by simp only [wrappedCost]; omega)
  · split
    · refine Cost.mono (Cost.tail (.call _ le_rfl) fun _ => ?_) (by simp only [wrappedCost]; omega)
      split <;> exact .pure _ _
    · exact .pure _ _
  · split
    · split
      · exact Cost.mono (Cost.tail (.call _ le_rfl) fun _ => .pure _ _) (by simp only [wrappedCost]; omega)
      · exact Cost.last bits_late fun _ => .pure _ _
    · exact .pure _ _
theorem cost_parties {up : (y : (Layer.W H expandA).Q) → Prog Q R ((Layer.W H expandA).R y)} {hash : Bytes → Prog Q R Out}
    (hh : ∀ pk m, Cost w (digest hash pk m) 0) {pk} {answer : prep.Answer Q R} (ha : ∀ j k g a m mu, Cost w (answer j k g a m mu) A)
    (x st) : Cost w (prep.parties up hash pk answer x st) (wrappedCost H expandA A x) := by
  rcases x with x | x
  · exact Empty.elim x
  cases x <;> simp only [Wrapped.Prep.parties, wrappedCost] <;> repeat' (first
    | exact Cost.pure _ _
    | refine Cost.last (Bits.pure _) fun _ => ?_
    | refine (hh _ _).free fun _ => Cost.tail (ha ..) fun _ => ?_
    | split)
theorem cost_toStock (P : ℕ) {B : prep.Forger H expandA} {n : ℕ} {pk} (h : Cost (wrappedCost H expandA (perAttempt P)) (B pk) n) :
    Cost (fun _ => 0) (prep.toStock H expandA P B pk) n :=
  (h.serve (cost_parties H expandA _ (fun _ _ => cost_digest H _ _) fun _ _ _ _ _ _ =>
    Cost.tail (cost_simulated H (Cost.call (w := fun _ => 0) _ (Nat.zero_le _))) fun _ => .pure _ _) _).map _
theorem cost_test (P : ℕ) {B : prep.Forger H expandA} {n : ℕ} (h : ∀ pk, Cost (wrappedCost H expandA (perAttempt P)) (B pk) n) (τ a y) :
    Cost (fun _ => 0) (prep.test H expandA P B τ a y) (23 * 2816 + n) := by
  refine .draw bits_key fun s => Cost.tail ((h _).serve (cost_parties H expandA _ (fun _ _ => cost_digest H _ _)
    fun _ _ _ _ _ _ => ?_) _) fun _ => cost_accepts H ..
  split_ifs
  · exact Cost.tail (cost_simulated H (cost_sign H ..)) fun _ => .pure _ _
  · exact cost_probe H ..
  · exact (Cost.last (bits_law (w := fun _ => 0) (cost_attempt H ..)) fun _ => .pure _ _).mono (by unfold perAttempt; omega)
theorem cost_lieTest (P : ℕ) {B : Online.Forger H expandA} {n : ℕ} (h : ∀ pk, Cost (onlineCost H expandA (perAttempt P)) (B pk) n)
    (v τ a y) : Cost (fun _ => 0) (Online.lieTest H expandA v B τ a y) (23 * 2816 + n) := by
  refine .draw bits_key fun s => Cost.tail ((h _).serve (fun x st => ?_) _) fun _ => (cost_accepts H ..).free fun _ => .pure _ _
  rcases x with x | x
  · exact Empty.elim x
  cases x <;> simp only [Online.parties, onlineCost]
  · exact .pure _ _
  · split
    · refine (cost_digest H _ _).free fun _ => Cost.tail ?_ fun _ => .pure _ _
      split
      · exact ((cost_view H ..).map _).mono (by unfold perAttempt; omega)
      · exact (cost_attempt H ..).mono (by unfold perAttempt; omega)
    · exact .pure _ _
  · split
    · split
      · exact .pure _ _
      · split
        · exact .pure _ _
        · refine Cost.tail ?_ fun _ => .pure _ _
          split
          exacts [bits_late.cost, .pure _ _]
    · exact .pure _ _

theorem solvers_of (small : Small) : Solvers := by
  intro p L sl H expandA 𝒜 g n d Qc QG a b r P hsl hd hc hG ha hb hr B₁ B₂ bits
  have h₁ (pk) : Cost (onlineCost H expandA (perAttempt P)) (B₁ pk) _ := cost_toOnline sl H expandA _ p.T p.Cs pk
    (cost_toBare sl H expandA small g n hsl hd hc (.inr hG) ha hb hr pk)
  have h₂ (pk) : Cost (wrappedCost H expandA (perAttempt P)) (B₂ pk) _ := cost_toWrapped H expandA _ (h₁ pk)
  have e : d + 23 * (b * batchSize p.M + r * runSize p.M p.N) + 368 * Qc + a * perMove p.M p.N sl.d + 14720 * QG +
      (perAttempt P + 23 * ((p.N + 1) * (3764 + p.N * sl.d))) * a + 23 * (p.N * (1280 + p.N * 256 * sl.d)) + 2 * (23 * 2816) = bits := by
    simp only [bits, perRound, perAttempt, atStart]
    ring
  have both {D : (World.plain H expandA).Distinguisher (Vec 6 Fq)} (hD : ∀ A y, Cost (fun _ => 0) (D A y) (bits - 23 * 2816)) (A y) :
      Draws (D A y) bits ∧ Draws (Ladder.widenM widening D A y) bits := by
    refine ⟨((hD A y).mono (Nat.sub_le ..)).draws, ?_⟩
    unfold Ladder.widenM
    exact ((Cost.draw bits_widening fun _ => hD _ _).mono (by omega)).draws
  exact ⟨fun pk => ((cost_toStock H expandA P (h₂ pk)).mono (by omega)).draws, fun τ A y =>
    ⟨fun v => both (fun A y => (cost_lieTest H expandA P h₁ v τ A y).mono (by omega)) A y,
      both (fun A y => (cost_test H expandA P h₂ τ A y).mono (by omega)) A y⟩⟩
theorem short : Short := fun H _ _ _ _ _ _ _ =>
  ⟨(cost_view (w := fun _ => 0) H ..).draws, (cost_attempt (w := fun _ => 0) H ..).draws, (cost_fit (w := fun _ => 0) H ..).draws⟩
theorem solverFigures : SolverFigures := by
  refine ⟨fun N hN => ?_, ?_, ?_⟩
  · have h1 : atStart N 11 ≤ atStart 1024 11 := by unfold atStart; gcongr
    have h2 : perRound 814 N 11 ≤ perRound 814 1024 11 := by unfold perRound; gcongr
    have h3 : atStart 1024 11 < 2 ^ 37 := by norm_num [atStart]
    have h4 : perRound 814 1024 11 < 2 ^ 44 := by norm_num [perRound]
    omega
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, perRound, atStart]
    norm_num
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, batchSize, runSize, perMove, perRound, atStart]
    norm_num
end GyreHelped.Engine.Lazy
