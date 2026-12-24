import Common.Ladder.Proof.RulesSem
/-! # The first box: new values at the points of all attempts -/
noncomputable section
namespace Common.Ladder.Rules
open Classical Function Sim Hop
open scoped ENNReal
variable {Z : Type} {V : Z → Type}

abbrev RQ := Redraw.Call Bytes (Vec 5 Fq)
abbrev RR : RQ → Type := Redraw.Call.Reply Out
abbrev RP (V : Z → Type) := Prog (RQ ⊕ Z) (Two RR V)
def askR (x : Bytes) : RP V Out := .ask (.inl (.ask x)) .ret
def redAttempts (k : Key) (mu : Bytes) : ℕ → RP V (Option Sig)
  | 0 => .ret none
  | L + 1 => .ask (.inl (.set (pts k.1.2 mu))) fun
    | none => .ret none
    | some z => askR (pt k.1.2 mu z.2) >>= fun o => askR (take 48 o) >>= fun o' =>
        (result k o o' z.2).elim (redAttempts k mu L) fun s => pure (some s)
variable (ν : (z : Z) → PMF (V z)) (μ : PMF (Rho × Mat)) (χ : PMF Pair) (L : ℕ) {γ : Type} (test : Test γ)
def redHost : (x : Ask Z) → Key × Log → RP V (Reply V x × Key × Log)
  | .inl (.inl y), s => (·, s) <$> askR y
  | .inl (.inr z), s => (·, s) <$> .ask (.inr z) .ret
  | .inr m, s => digest askR (pkOf (pub s.1)) m >>= fun mu => (fun r => (r, s.1, (m, r) :: s.2)) <$> redAttempts s.1 mu L
/-- The signer and the verdict, with each attempt's nonce drawn by the box. -/
abbrev redLayer : Layer Pub (Reply V) (Bytes × γ) Unit RR Bool :=
  ⟨Key × Log, Z, V, ν, fun _ => (fun k => (pub k, k, [])) <$> sample (keys μ χ), redHost L,
    fun f s => verdict askR test (pub s.1) f s.2⟩

/-! ## Counts -/
section Counts
variable {Q : Type} {R : Q → Type} {c : Q → Bool} {hash : Bytes → Prog Q R Out} (hc : ∀ x, Law.Calls c (hash x) 1)
include hc
theorem law_digest (k m) : Law.Calls c (digest hash k m) 2 := by
  rw [digest_eq]; exact calls_add (hc _) fun _ => calls_add (m := 0) (hc _) fun _ => Hop.calls_pure _
theorem law_verdict (p f l) : Law.Calls c (verdict hash test p f l) 4 := by
  rw [verdict, Law.calls_map, Test.run]
  exact calls_add (law_digest hc _ _) fun _ => calls_add (hc _) fun _ => calls_add (m := 0) (hc _) fun _ => Hop.calls_pure _
end Counts
abbrev isAskR : RQ → Bool := (· matches .ask _)
theorem law_askR (x : Bytes) : Law.Calls (onBelow isAskR) (askR (V := V) x) 1 := ⟨le_rfl, fun _ => trivial⟩
theorem law_redAttempts (k mu) (L : ℕ) : Law.Calls (onBelow isAskR) (redAttempts (V := V) k mu L) (2 * L) := by
  induction L with
  | zero => trivial
  | succ L ih =>
    refine ⟨Nat.zero_le _, fun r => ?_⟩
    cases r with
    | none => trivial
    | some z =>
      refine calls_le (law_askR _) (fun o => calls_add (m := 2 * L) (law_askR _) fun o' => ?_) (by simp [onBelow]; omega)
      cases result k o o' z.2 with
      | none => exact ih
      | some s => trivial
theorem red_profile : (redLayer ν μ χ L test).Profile Sum.isLeft isAskR fun k => max k 1 := by
  rintro ((y | z) | m) s h
  · exact ⟨_, rfl, fun k => ⟨rfl, le_max_left _ _, fun _ => trivial⟩⟩
  · exact ⟨_, rfl, fun k => ⟨le_max_right _ _, fun _ => trivial⟩⟩
  · cases h
theorem red_own {B : Asker V γ} {qs : ℕ} (hB : Sends Sum.isLeft B qs) :
    (redLayer ν μ χ L test).Own Sum.isLeft (onBelow isAskR) B ((2 * L + 3) * qs + 7) := by
  obtain ⟨-, b, u⟩ := Pass.owns _ _ _ _ _ _ _ _ (redLayer ν μ χ L test) Sum.isLeft (onBelow isAskR) B qs hB
  refine b (fun _ j => (2 * L + 3) * j + 7) _ ⟨fun _ => Law.spends_map.2 fun _ _ => le_rfl, ?_, fun a s j => ?_⟩
  · rintro ((y | z) | m) s j h
    · exact absurd rfl h
    · exact absurd rfl h
    · refine Law.spends_of_calls (k := 2 + 2 * L) (calls_add (law_digest law_askR _ _) fun mu =>
        Law.calls_map.2 (law_redAttempts _ _ _)) (by rw [Nat.mul_succ]; omega) fun _ _ l => ?_
      rw [Nat.mul_succ] at l; omega
  · exact Law.calls_mono (law_verdict test law_askR _ _ _) (by omega)

/-! ## The value of the box -/
variable (new : Bool) (m : ℕ)
/-- The names of the box's oracles among the world's. -/
def swapTo : (z : Z ⊕ Bytes) → WR V (Sum.swap z) → Two V (fun _ : Bytes => Out) z | .inl _, v => v | .inr _, v => v
abbrev boxHost := Hop.under V (Rule.redrawHost (X := Bytes) (S := Vec 5 Fq) (Y := Out) m (1 / 2 ^ 6142) new)
variable {g : (z : Z ⊕ Bytes) → Two V (fun _ : Bytes => Out) z}
theorem box_ask (s : Over) (x F) :
    fx g ((askR x).serve (boxHost new m) s) F = F (rdF (fun x => g (.inr x)) s.2 x, s) := by
  show fx g ((second ((·, s) <$> (s.2 x).elim (call x) pure)).bind _) F = _
  rw [rdF]
  cases s.2 x <;> exact fx_ret (g := g) _ F
theorem mean_one (G : Out → ℝ≥0∞) : mean (unif (Fin 1 → Out)) (fun v => G (v 0)) = mean (unif Out) G :=
  mean_unif_congr (Equiv.funUnique (Fin 1) Out) G
theorem box_attempts (k : Key) (mu : Bytes) (F) (j : ℕ) (s : Over) :
    fx g ((redAttempts k mu j).serve (boxHost new m) s) F =
      redLoop (fun x => g (.inr x)) k m new mu (fun r s => F (r, s)) j s := by
  induction j generalizing s with
  | zero => exact fx_ret _ _
  | succ j ih =>
    rw [redAttempts, redLoop, Prog.serve, fx_bind']
    show fx g (second (if Room m s.1 k.1.2 mu then _ else _)) _ = _
    by_cases c : Room m s.1 k.1.2 mu
    · rw [if_pos c, if_pos c]
      show fx g (.draw _ fun z => .draw _ fun y => .ret _) _ = _
      simp only [fx_draw, fx_ret]
      rw [pts, mean_map']
      refine mean_congr _ fun y _ => Eq.trans ?_ (mean_one _)
      refine mean_congr _ fun o _ => ?_
      have e : (s.1 + 1, if new then Redraw.write s.2 [pt k.1.2 mu y] o else s.2) = put new s (pt k.1.2 mu y) (o 0) := by
        unfold put; cases new
        · rfl
        · simp only [if_true, Redraw.write]; congr!
      refine Eq.trans (congrArg (fun t => fx g (Prog.serve (boxHost new m) _ t) F) e) ?_
      simp only [serve_seq, fx_bind, box_ask]
      cases result k _ _ y with
      | none => exact ih _
      | some r => exact fx_ret _ _
    · rw [if_neg c, if_neg c]; exact (fx_ret _ _).trans (fx_ret _ F)
/-- The value of the run for one key. -/
def redValue (g : (x : Bytes ⊕ Z) → WR V x) (B : Asker V γ) (k : Key) : ℝ≥0∞ :=
  value (semRed (fun x => g (.inl x)) k m new L) (fun z => g (.inr z)) (pkOf (pub k))
    (fun f s l => ind (wins test (rdF (fun x => g (.inl x)) s.2) (pub k) f l)) (B (pub k)) (0, fun _ => none) []
theorem red_chance (B : Asker V γ) : ∃ p, (Redraw.game Out new m (1 / 2 ^ 6142)).chance ((redLayer ν μ χ L test).run B) =
    (ch ν p).toReal ∧ ∀ g, fx g p indB = mean (keys μ χ) (redValue L test new m g B) := by
  have e := comp_on (redLayer ν μ χ L test) (fun _ : Bytes => unif Out) (pure ((), ((0, fun _ => none) : Over)))
    (Rule.redrawHost (S := Vec 5 Fq) m (1 / 2 ^ 6142) new) (fun b _ => pure (b && decide True)) B
  have same : Redraw.game Out new m (1 / 2 ^ 6142) = Game.on (fun _ : Bytes => unif Out) (pure ((), ((0, fun _ => none) : Over)))
      (Rule.redrawHost (S := Vec 5 Fq) m (1 / 2 ^ 6142) new) (fun b _ => pure (b && decide True)) := by
    unfold Redraw.game Hop.box; congr 1
    · funext x s; rcases x with x | p
      · rfl
      · exact if_congr Iff.rfl rfl rfl
    · funext b s; congr!
  refine ⟨_, same ▸ e.trans ((chance_on ..).trans (congrArg ENNReal.toReal (ch_pull ν (e := Sum.swap) (m := swapTo)
    Sum.swap_leftInverse.injective (by rintro (z | x) <;> exact PMF.map_id _) _))), fun g => ?_⟩
  rw [fx_pull, play, fx_bind, fx_bind]
  refine (fx_ret _ _).trans ?_
  rw [fx_map]
  refine (fx_draw _ _ _).trans (mean_congr _ fun k _ => (fx_ret _ _).trans ?_)
  rw [fx_bind]
  refine (bridge (semRed (fun x => g (.inl x)) k m new L) (fun z => g (.inr z)) (pkOf (pub k)) _
    (fun s l => ((k, l), s)) (fun y s l F => ?_) (fun z s l F => ?_) (fun msg s l F => ?_) _ _ _ _).trans ?_
  · simp only [Law.nest, redHost, map_eq_bind, serve_seq, fx_bind, box_ask]; exact (fx_ret _ _).trans (fx_ret _ _)
  · exact fx_ret (g := fun z => swapTo z (g z.swap)) _ F
  · simp only [Law.nest, redHost, map_eq_bind, serve_seq, fx_bind, served_digest (box_ask new m s), box_attempts]
    exact congrArg (fun φ => redLoop _ k m new _ φ L s) (funext fun r => funext fun s' => (fx_ret _ _).trans (fx_ret _ F))
  · unfold redValue
    congr 1; funext f s l
    rw [fx_bind, served_verdict (box_ask new m s)]
    exact (fx_ret _ _).trans (by rw [decide_true, Bool.and_true]; exact indB_decide _)
theorem red_near {B : Asker V γ} {qs : ℕ} {v : Gains} (hv : v.Bounds Sum.isLeft B) (hB : Sends Sum.isLeft B qs) :
    let n := (2 * L + 3) * qs + 7
    Near ((Redraw.game Out false m (1 / 2 ^ 6142)).chance ((redLayer ν μ χ L test).run B))
      ((Redraw.game Out true m (1 / 2 ^ 6142)).chance ((redLayer ν μ χ L test).run B))
      (v.freshX 1 n m (1 / 2 ^ 6142)) (v.freshE 1 n m (1 / 2 ^ 6142)) := by
  have b := Pass.bounds_layer (((fun _ => 0, 0), 0), []) (red_profile ν μ χ L test) (red_own ν μ χ L test hB) hv
  have := Rule.redraws fixes _ _ Out _ _ m (1 / 2 ^ 6142) false (by positivity) (by
    convert b using 1; funext x; cases x <;> rfl)
  simpa only [Gains.under, max_self, zero_add, one_mul, Bool.not_false] using this
end Common.Ladder.Rules
