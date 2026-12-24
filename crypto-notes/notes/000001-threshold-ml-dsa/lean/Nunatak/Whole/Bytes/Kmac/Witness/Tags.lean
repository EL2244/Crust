import Nunatak.Whole.Bytes.Kmac.Witness.Solvers
/-! # A control at the solver against the links' MAC

An adversary of key generation's byte game starts one run and makes five deliveries. It tests the tag on the bytes that the honest
dealer sends to the honest first signer. For a constant MAC, the sum of the 28 terms under one key is close to 1. The control holds
for every code, naming of pads and function in place of the PRF, and for party 2 as the corrupt party. -/
noncomputable section
namespace Nunatak.Whole.Bytes.Kmac.Witness
open Classical Function Common Common.Channels Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open Nunatak.Engine.Labels (under_keeps_none under_keeps_some)
open Nunatak.Whole.Kmac (Under Broadcasts stepped begun hello₂ cts₂ runStep_first four dealer_step)
open Nunatak.Whole.Kmac.Witness (point_mass)
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-! ## A solver that tells -/
section Tells
variable {Z Y : Type}
/-- The answers in which each value of the challenge has `Φ`. -/
def allOf (Φ : Y → Prop) : (x : Empty ⊕ Z) → Two (fun _ => Unit) (fun _ => Y) x → Prop
  | .inl _, _ => True
  | .inr _, v => Φ v
variable [Fintype Y] [Nonempty Y]
theorem rare_all {W : Y → Prop} {ε : ℝ≥0∞} (hW : mean (unif Y) (fun v => ind (W v)) ≤ ε)
    {D : Prog (Empty ⊕ Z) (Two (fun _ => Unit) fun _ => Y) Prop} (no : Under (allOf fun v => ¬ W v) Not D) {n : ℕ}
    (hn : D.Calls Sum.isRight n) {ω : Type} (g : (x : Empty) → ω → PMF (Unit × ω)) (T : Z → Option Y) (w : ω)
    (hT : ∀ y v, T y = some v → ¬ W v) :
    mean (lawWith (under g (keeps (V' := fun _ : Z => Y) fun _ => unif Y)) D (T, w)) (fun r => ind r.1) ≤ n * ε := by
  induction D generalizing n T w with
  | ret a => exact (mean_lawWith_pure ..).le.trans ((ind_neg no).le.trans zero_le)
  | draw l k ih => exact (mean_lawWith_sample_seq ..).le.trans (mean_le _ fun b _ => ih b (no b) (hn b) T w hT)
  | ask x k ih =>
    rcases x with e | y
    · exact e.elim
    refine (mean_bind _ _ _).le.trans ?_
    rcases h : T y with _ | v
    swap
    · rw [under_keeps_some _ _ h, mean_pure]
      exact (ih v (no v (hT y v h)) (hn.2 v) T w hT).trans (by gcongr; exact Nat.sub_le _ _)
    rw [under_keeps_none _ _ h, mean_map]
    have next (v : Y) (hv : ¬ W v) := ih v (no v hv) (hn.2 v)
        (@update _ _ (fun _ _ => propDecidable _) T y (some v)) w fun y' v' e => by
      by_cases c : y' = y
      · subst c; rw [@update_self _ _ (_)] at e; exact Option.some.inj e ▸ hv
      · rw [@update_of_ne _ _ (_) _ _ c] at e; exact hT _ _ e
    have one : 1 ≤ n := hn.1
    refine (mean_mono (g' := fun v => ind (W v) + (n - 1 : ℕ) * ε) _ fun v _ => ?_).trans ?_
    · by_cases c : W v
      · exact (mean_ind_le_one _ _).trans (by rw [ind_pos c]; exact le_self_add)
      · exact (next v c).trans le_add_self
    · rw [mean_add_const]
      calc _ ≤ 1 * ε + (n - 1 : ℕ) * ε := by rw [one_mul]; gcongr
        _ = n * ε := by rw [← add_mul, ← Nat.cast_one (R := ℝ≥0∞), ← Nat.cast_add, Nat.add_sub_cancel' one]
theorem tells_all {H K X : Type} [Fintype K] [Nonempty K] (f : K → X → Y) {y₀ : Y} (hf : ∀ k x, f k x = y₀) {ε : ℝ} (hε : 0 ≤ ε)
    (hW : mean (unif Y) (fun v => ind (v = y₀)) ≤ .ofReal ε) {D : Prog (Empty ⊕ H × X) (Two (fun _ => Unit) fun _ => Y) Prop}
    (yes : Under (allOf (· = y₀)) id D) (no : Under (allOf (¬ · = y₀)) Not D) {n : ℕ} (hn : D.Calls Sum.isRight n) :
    1 - n * ε ≤ prfMany Env.closed f D := by
  have one : Env.closed.Pr (Prod.fst <$> D.serve (underKeys f) fun _ => none) = 1 := by
    have l : Leaves id (Prod.fst <$> D.serve (underKeys f) fun _ => none) := by
      refine leaves_map _ ((yes.serve (good' := fun _ _ => True) (fun x T => ?_) _).leaves fun _ _ => trivial)
      rcases x with e | y
      · exact e.elim
      · simp only [underKeys]
        exact .map _ (.all (fun r => hf ..) _)
    rw [Env.pr_eq_mean, mean_congr _ (g' := fun _ => 1) fun s _ =>
      (mean_congr _ fun r hr => ind_pos (show r.1 from lawWith_leaves l s r hr)).trans (mean_const _ _), mean_const]
    rfl
  have few : Env.closed.Pr (aside (fun _ => unif Y) D) ≤ n * ε := by
    rw [Env.pr_eq_mean]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_le _ fun w _ => ?_)
    simp only [aside, mean_lawWith_map, mean_lawWith_serve]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    exact rare_all hW no hn _ _ w nofun
  rw [prfMany, one]
  linarith
end Tells

variable {G : FieldQ} {κ : Keygen.Kem} {L' : ℕ} {Yb : Type}
/-- The answer `y` shows bytes for party 1 that end in the tag `t`. -/
def Tagged (t : Keygen.Wire.Tag) (y : Option (Party → Option (Msg G κ ⊕ Bytes))) : Prop :=
  ∃ v x, y = some v ∧ v 1 = some (.inr x) ∧ x.drop (x.length - 32) = List.ofFn t
/-- **The adversary**, for party 2 corrupt. It starts a run in which party 0 deals and party 1 is the first signer, takes both honest
parties through rounds 0 and 1 and the dealer through round 2, and tests the last 32 bytes that the dealer sends to party 1. -/
def tagProbe (t : Keygen.Wire.Tag) :
    Prog (Keygen.Call G κ ⊕ Keygen.Wire.Ask G κ Yb) (Two Keygen.Call.Reply Keygen.Wire.Ask.Reply) Prop := do
  let give (i : Party) (bad : Msg G κ) := askWire (Yb := Yb) (.deliver 0 i (some bad) true fun _ => none)
  askWire (.start (.refl _))
  let _ ← give 0 hello₂
  let _ ← give 1 hello₂
  let _ ← give 0 hello₂
  let _ ← give 1 hello₂
  let y ← give 0 cts₂
  pure (Tagged t y)
/-- It starts one run. -/
theorem tagProbe_starts (t) : (tagProbe (G := G) (κ := κ) (Yb := Yb) t).Calls (fun x => x matches .inr (.start _)) 1 :=
  ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩
variable [Fintype Yb] [Nonempty Yb] (D : Keygen.Wire.Code G L') (nm : Str64 → Bytes → Str64)
  (Mac : Str32 → Bytes → Keygen.Wire.Tag) (F : Str32 → Name → (Yb × Keygen.Wire.Link L') × KRec G) (expandA : Rho → Mat)
section Game
variable {X : Type} {RX : X → Type} {mode : ℕ → Mode G κ (Yb × Keygen.Wire.Link L') X RX}
  {src : ℕ → Keygen.Wire.LinkSource G κ X RX L'}
theorem host_early {r : Keygen.Run G κ (Yb × Keygen.Wire.Link L')} {i n bad} (xs) (h : Broadcasts 2 (mode 0) r i n bad) (hn : n ≤ 1)
    (hi : i ≠ 2) : ∃ y, Keygen.Wire.host D nm Mac F 2 expandA mode src (.inr (.deliver 0 i (some bad) true xs)) [r] =
      pure (y, [stepped 2 (mode 0) r i bad]) := by
  obtain ⟨e₁, e₂, out, st, e₃, e₄⟩ := h
  have live : ¬ (i = 2 ∨ (r.party i).done) := by
    rintro (a | a | a)
    exacts [hi a, by simp [e₂] at a, by omega]
  have hb (j) : Keygen.Wire.bodyOf (out j) = none := by
    rcases e : out j with _ | _ | _ | _
    exacts [rfl, rfl, rfl, absurd e (e₄ _ _ _)]
  have e : runStep F 2 expandA (mode 0) r i (fun _ => none) (inboxOf 2 r i (some bad) true) = pure (some (out, st), r) := by
    rw [runStep_first _ _ _ _ _ _ _ _ (by omega), e₃]
  exact ⟨_, by
    simp only [Keygen.Wire.host, List.getElem?_cons_zero, if_neg live, Keygen.Wire.deliver, Keygen.Wire.receive,
      if_pos (show (r.party i).stage ≤ 2 by omega), pure_bind, Option.elim, e, Keygen.Wire.send, travel_plain D nm (hb _), serve_pure,
      map_pure, stepped, e₃]
    rfl⟩
end Game
/-- The answers in which each tag has `Φ`. -/
def tagsOf (Φ : Keygen.Wire.Tag → Prop) : (x : Keygen.Call G κ ⊕ Keygen.Wire.MacCall) →
    Two Keygen.Call.Reply (Keygen.Wire.MacCall.Reply G Yb L') x → Prop
  | .inr (.inr (.inr _)), t => Φ t
  | _, _ => True
/-- The adversary answers by a tag that the challenge gave. -/
theorem tagProbe_under (t₀) (Φ : Keygen.Wire.Tag → Prop) : Under (tagsOf Φ) (fun b => ∃ t, Φ t ∧ (b ↔ t = t₀))
    (Keygen.Wire.macPlay (κ := κ) D nm Mac F 2 expandA (tagProbe t₀)) := by
  unfold Keygen.Wire.macPlay
  generalize hm : (fun k : ℕ => (⟨.uniform, .random, .outer fun s x => Keygen.Wire.askMac (.inl ((k, s), x))⟩ :
    Mode G κ (Yb × Keygen.Wire.Link L') _ (Keygen.Wire.MacCall.Reply G Yb L'))) = mode
  have hk : (mode 0).kem = .uniform := by rw [← hm]
  refine .map _ ?_
  simp only [tagProbe, askWire, serve_seq, serve_call, serve_pure]
  intro fresh coins key
  obtain ⟨b₀, b₁, b₂, b₃, e₁, e₂, e₃, e₄, ok⟩ := four (mode 0) fresh coins key
  generalize hs : (fun k : ℕ => (Keygen.Wire.LinkSource.outer (fun s pl y => Keygen.Wire.askMac (.inr (.inr ((k, s, pl), y))))
    fun s pl x => Keygen.Wire.askMac (.inr (.inl ((k, s, pl), x))) :
      Keygen.Wire.LinkSource G κ _ (Keygen.Wire.MacCall.Reply G Yb L') L')) = src
  obtain ⟨_, h₀⟩ := host_early D nm Mac F expandA (src := src) (fun _ => none) b₀ (by omega) (by decide)
  obtain ⟨_, h₁⟩ := host_early D nm Mac F expandA (src := src) (fun _ => none) b₁ (by omega) (by decide)
  obtain ⟨_, h₂⟩ := host_early D nm Mac F expandA (src := src) (fun _ => none) b₂ le_rfl (by decide)
  obtain ⟨_, h₃⟩ := host_early D nm Mac F expandA (src := src) (fun _ => none) b₃ le_rfl (by decide)
  show Under _ _ (Keygen.Wire.host D nm Mac F 2 expandA mode src _ [begun fresh coins key] >>= _)
  simp only [h₀, h₁, h₂, h₃, pure_bind]
  clear b₀ b₁ b₂ b₃ h₀ h₁ h₂ h₃
  generalize stepped 2 (mode 0) (stepped 2 (mode 0) (stepped 2 (mode 0) _ 1 hello₂) 0 hello₂) 1 hello₂ = r at *
  have live : ¬ ((0 : Party) = 2 ∨ (r.party 0).done) := by
    rintro (a | a | a)
    exacts [by simp at a, by simp [e₂] at a, by omega]
  simp only [Keygen.Wire.host, List.getElem?_cons_zero, if_neg live, Keygen.Wire.deliver, Keygen.Wire.receive, if_pos e₁.le,
    pure_bind, Option.elim]
  rw [bind_map_left, LawfulMonad.bind_assoc]
  refine (dealer_step F 2 expandA (mode 0) r 0 _ _ hk (by decide) e₁ e₃ (by rw [PState.role, e₃, e₄]; rfl) (by rw [e₄]; rfl) ok
    (Ψ := fun _ => True) (Φ := fun _ => True) (fun _ _ _ => .all (fun _ => trivial) _) fun _ _ _ _ => .all (fun _ => trivial) _).bind ?_
  rintro ⟨_, r'⟩ ⟨-, out, sid, k, so, -, ⟨xA, xB, v, lv, g, -, -, e, -⟩, rfl⟩
  rw [e₄] at e
  replace e : out 1 = some (.body (none, none) (.digests g)) := e
  simp only [Keygen.Wire.send, show third (0 : Party) 2 = 1 by decide, e, bind_map_left, LawfulMonad.bind_assoc, pure_bind, map_bind, map_pure]
  refine (Under.all (P := fun _ => True) (fun _ => trivial) _).bind fun a _ => ?_
  simp only [Keygen.Wire.travel, Keygen.Wire.wrap, serve_map, serve_seq, serve_call, serve_pure, Keygen.Wire.linkHost,
    show third (0 : Party) 1 = 2 by decide, if_true, ← hs, bind_map_left, LawfulMonad.bind_assoc, pure_bind, map_bind, map_pure]
  intro t ht p _
  refine ⟨t, ht, ?_⟩
  have cut (x : Bytes) : (x ++ List.ofFn t).drop ((x ++ List.ofFn t).length - 32) = List.ofFn t :=
    List.drop_left' (by simp)
  constructor
  · rintro ⟨_, x, ⟨⟩, a, b⟩
    obtain rfl := Sum.inr.inj (Option.some.inj a)
    exact List.ofFn_injective ((cut _).symm.trans b)
  · rintro rfl
    exact ⟨_, _, rfl, rfl, cut _⟩
/-- **The term for the links' MAC sees a constant MAC.** For a MAC that gives one tag under each key and on all bytes, the sum of the 28
terms under one key that `oneKeyLoss` names is at least `1 - 28 / 2^256` for the adversary `tagProbe`, which starts one run. -/
theorem mac_caught (t₀ : Keygen.Wire.Tag) (h : ∀ k y, Mac k y = t₀) :
    1 - 28 / 2 ^ 256 ≤ |∑ m ∈ Finset.range 28, Common.prf .closed (fun k x => pure (Mac k x))
      (toOneKey Mac m (Keygen.Wire.toPrfMac (κ := κ) D nm Mac F 2 expandA (tagProbe t₀)))| := by
  have few := toPrfMac_few D nm Mac F 2 expandA (κ := κ) (n := 1)
    ((tagProbe_starts t₀).of_le (by rintro (_ | _ | _ | _ | _ | _) g <;> exact g))
  have game (Φ : Keygen.Wire.Tag → Prop) : Under (allOf Φ) (fun b => ∃ t, Φ t ∧ (b ↔ t = t₀))
      (Keygen.Wire.toPrfMac (κ := κ) D nm Mac F 2 expandA (tagProbe t₀)) := by
    let mid : (x : (Empty ⊕ Keygen.Wire.Handle × Bytes) ⊕ Keygen.Wire.OwnCall G κ) →
        Two (Two (fun _ => Unit) fun _ => Keygen.Wire.Tag) (Keygen.Wire.OwnCall.Reply Yb L') x → Prop
      | .inl y, r => allOf Φ y r
      | .inr _, _ => True
    refine .map _ (Under.serve (good := mid) (fun x T => ?_) ((tagProbe_under D nm Mac F expandA t₀ Φ).via fun x => ?_) _)
    · rcases x with y | z
      exacts [.map _ (.call y), .all (fun _ => trivial) _]
    · rcases x with x | y | y | y
      exacts [.all (fun _ => trivial) _, .all (fun _ => trivial) _, .all (fun _ => trivial) _, Under.call (good := mid) _]
  have rare : mean (unif Keygen.Wire.Tag) (fun v => ind (v = t₀)) ≤ .ofReal (1 / 2 ^ 256) := by
    rw [point_mass (fun v : Keygen.Wire.Tag => v) (fun a v => v + a) (fun _ _ => rfl) (fun a v => by simp),
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, one_div,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_num
  have t := tells_all Mac h (by positivity) rare ((game _).mono fun b ⟨t, ht, e⟩ => e.2 ht)
    ((game _).mono fun b ⟨t, ht, e⟩ hb => ht (e.1 hb)) few
  rw [← manyKeys _ _ _ _ _ _ Env.closed Mac _ 28 (handles_of_calls (T := ∅) few (by simp))]
  refine le_trans ?_ (le_abs_self _)
  push_cast at t
  linarith
end Nunatak.Whole.Bytes.Kmac.Witness
