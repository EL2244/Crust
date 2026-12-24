import HelpersCores.Witness.Play
import HelpersCores.Witness.Locks
import HelpersCores.Proof.Join
import HelpersCores.Proof.Single
import NunatakCores.Plain.Witness.Run
import StagedHelpers.Statement.Values
/-! # The runs reach a signature and `V`, the game can be won, the rows meet the bounds, and controls -/
noncomputable section
namespace HelpersCores.Witness
open Classical Finset Function Common Common.KeyOnly
open NunatakCores (Profile Parties Short Draw Chal G)
open NunatakCores.Plain (Widths Scene Ok rest accepted chalOf muOf arcOf shift onItems newKey)
open NunatakCores.Plain.Witness (crew line nine middle draw draw_mem valid mid_passes row_ok forge forged_valid)
open NunatakCores.Witness (pick pick_range)
open LowerBounds.Exact (law)
variable {L : Locks} {Q : ℕ} {g : Bytes → Out} {key : Key} {K : Fin 25 → L.Key}

/-- The draw in the middle of all windows. -/
abbrev mid : Draw line := draw 448 (fun _ => 4190208) false
theorem mid_mem (A : Mat) : mid ∈ (middle.start.behind nine A (middle.own nine A)).support := draw_mem A (funext fun i => by
  rw [show (modq fun _ => (431 : ℤ) - 431 : Vec 5 Fq) = 0 from funext fun _ => by simp [modq], app_zero]
  simp only [modq, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; norm_num)
theorem mid_ready (hQ : 0 < Q) (c) : Can Q g key K (fun _ B c' s V => c' = c ∧ Ready key middle mid B s V) (batch 0 middle.known) {} c {} {} := by
  have ok : middle.Valid nine := valid (by norm_num) (by norm_num) (by simp)
  have fresh : (middle.own nine key.1.2, mid) ∈ ((middle.start.fresh >>= onItems nine).map fun x => (x.term key.1.2 0, x)).support := by
    rw [NunatakCores.Plain.behind]
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_map_iff _ _ _).2 ⟨mid, mid_mem _, rfl⟩⟩
  obtain ⟨x', hx', e⟩ := (PMF.mem_support_map_iff _ _ _).1 fresh
  obtain ⟨term, e⟩ := Prod.mk.inj e
  rw [show x' = mid from e] at term hx'
  simp only [onItems, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx'
  obtain ⟨X, -, m, hm, u', -, hx'⟩ := hx'
  have arc : arcOf mid.items.1 () 0 = 0 := funext fun i => by
    simp only [arcOf, NunatakCores.Nonce.arc, draw, pick, Pi.zero_apply]; decide
  have := batch_reaches (g := g) (key := key) (K := K) (c := c) hQ (U := 0) (fun _ => by simp) ok.2 mid (by rw [hx']; exact hm)
  simp only [arc, term] at this
  rwa [show middle.own nine key.1.2 + shift nine key.1.2 ⟨(), 0, 0⟩ middle.known = 0 from sub_add_cancel ..] at this

/-- **The run reaches a signature.** Nine of 25 holders sign, two of them honest, at the widths for eight corrupt helpers. Under each hash, short key, message and lock keys, some run of a batch
and of steps 1 to 4 with one staged block bares both covers, shows the release, signs the message, and gives a triple that the stock verifier accepts. This is one point of the support, on new items. -/
theorem plays (hQ : 0 < Q) (hs : Short key.2) (msg : Bytes) :
    Can Q g key K (fun r B _ _ _ => B.signed = [msg] ∧ ∃ rel, r.2 = some (some rel) ∧ accepted g key.pub.pk (msg, middle.signature nine key.1.2 key.pub.2
      (take 48 (g (muOf g key.pub.pk msg ++ w1Encode r.1.1))) (chalOf g key.pub.pk msg r.1.1) r.1 rel) = 1)
      (do batch 0 middle.known; let v ← opening msg; let rel ← closing (v.2.2, v.2.1); pure (v, rel)) {} (fun _ => {}) {} {} := by
  have ok : middle.Valid nine := valid (by norm_num) (by norm_num) (by simp)
  have t := mid_passes (k := 448) (m := fun _ => 431) (m' := fun _ => 44) (by norm_num) hs
    (g (take 48 (g (muOf g key.pub.pk msg ++ w1Encode (middle.top mid))))) key.pub.2
  have pass := (NunatakCores.Plain.stockPass line nine middle key.1.2 g key.2 (muOf g key.pub.pk msg) _ (row_ok _) hs mid (mid_mem _) (by
    unfold Scene.settled; dsimp only; rw [if_pos ⟨ok, t⟩])).1
  have e (mu y) : fixed (V := fun _ => Out) g (Nunatak.stockOn call key.1.2 key.2 mu y) = pure (Gyre.Online.passOut g key.1.2 key.2 mu y) := by
    simp only [Nunatak.stockOn, challengeOf, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]; rfl
  have good := Gyre.Online.passOut_valid (a := key.1) (m := msg) hs
    ((PMF.mem_support_pure_iff _ _).1 ((congrArg (_ ∈ PMF.support ·) ((e _ _).symm.trans pass)).mp ((PMF.mem_support_pure_iff _ _).2 rfl)))
  refine Can.seq ((mid_ready hQ _).mono ?_)
  rintro _ B _ s V ⟨rfl, ready⟩
  refine Can.seq ((opening_ends ready).mono ?_)
  rintro _ B _ s V ⟨rfl, rfl, shown, dr, ph⟩
  have t' : middle.Test nine key.pub.2 (chalOf g key.pub.pk msg (middle.top mid)) (middle.view mid key.2 (chalOf g key.pub.pk msg (middle.top mid))) := t
  dsimp only at shown ph ⊢
  refine Can.seq ((closing_view (κ := middle) (x := mid) shown t' ph fun _ => rfl).mono ?_)
  rintro _ B _ _ _ ⟨rfl, sg⟩
  refine Can.pure ⟨sg, _, rfl, ?_⟩
  rw [dr, accepted]
  exact (congrArg (law · True) good).trans (by rw [Gyre.Online.law_pure]; exact PMF.pure_apply_self _)
/-- **`V` can show with no common digest.** The two honest signers take different messages and step 3. Then `V` shows, and no message is signed. -/
theorem splits (hQ : 0 < Q) {msg msg' : Bytes} (ne : msg ≠ msg') (w : High) :
    Can Q g key K (fun o B _ _ _ => o = some (stored middle key.1.2 mid.items) ∧ B.signed = []) (do batch 0 middle.known; apart msg msg' w) {} (fun _ => {}) {} {} :=
  Can.seq ((mid_ready hQ _).mono fun _ _ _ _ _ h => h.1 ▸ apart_ends ne w h.2)
/-- **The game is won for sure** by an adversary with no bound on its work and no call. -/
theorem winnable (p : Profile) (Γ : Parties) (L : Locks) (ω : Widths) (H : Bytes → Out) (expandA : Rho → Mat) (Q : ℕ) :
    wins (p := p) (Γ := Γ) (L := L) (K := 1) ω H expandA Q (fun k => pure (0, forge H (k 0))) = 1 := by
  simp only [wins, Env.pr_eq_mean, realLocks, play, mean_map', mean_lawWith_seq, mean_lawWith_sample, serve_pure, accepts_eq, mean_lawWith_pure]
  refine (congrArg ENNReal.toReal ((mean_congr _ fun _ _ => (mean_each_update (fun _ => newKey expandA) 0 _).trans
    ((mean_congr _ fun k hk => (mean_congr (g' := fun _ => 1) _ fun _ _ => ?_).trans (mean_const ..)).trans (mean_const _ 1))).trans (mean_const ..))).trans rfl
  simp only [newKey, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk
  obtain ⟨rho, -, s, hs, rfl⟩ := hk
  have := forged_valid (g := H) (rho, expandA rho) hs
  rw [accepted_eq] at this
  simp only [update_self, ind_and]
  rw [ind_pos List.not_mem_nil, mul_one]; exact this

/-! ## The priced rows -/
/-- `ϱ` at `b₂`. -/
def rhoAt (b₂ D : ℕ) : ℚ := 16 * D - round (2 ^ b₂ * (16 * D : ℚ) / q) * (q / 2 ^ b₂ : ℚ)
/-- A profile with `b₂` middle digits and three blocks, whose rules take the far lift on a hidden coin. -/
abbrev rulesAt (b₂ κ κ' : ℕ) : Profile :=
  { NunatakCores.Plain.Witness.rules κ κ' with
    r₂ := b₂, lift' _ _ D ξ ω i := ⌈rhoAt b₂ (D i)⌉ + pick κ' ω (ξ i + 16 * (D i : Fq) - (⌈rhoAt b₂ (D i)⌉ : ℤ)) }
/-- `(h, b₂, W, I, W', I')` in twelve priced choices, with one block and with three. -/
def rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(2, 14, 288, 1, 18, 1), (3, 14, 180, 1, 27, 1), (4, 13, 180, 1, 27, 1), (4, 14, 144, 2, 18, 1), (4, 14, 144, 2, 9, 2),
  (6, 14, 126, 1, 9, 4), (6, 13, 126, 1, 18, 2), (8, 14, 72, 4, 9, 2), (8, 15, 72, 4, 3, 6), (8, 15, 72, 4, 6, 3), (8, 16, 72, 4, 9, 2), (12, 17, 36, 8, 3, 6)]
/-- **The priced widths meet the bounds** at `T = h + 1`, for all ranges and centres. Their products are `(288, 18)`, `(180, 27)` or `(126, 36)`. -/
theorem rows_ok (κ κ' : ℕ) (c₀ c₀' admits) : ∀ r ∈ rows, Ok (rulesAt r.2.1 κ κ') ⟨r.1 + 1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2, c₀, c₀', admits⟩ ∧
    (r.2.2.1 * r.2.2.2.1, r.2.2.2.2.1 * r.2.2.2.2.2) ∈ [(288, 18), (180, 27), (126, 36)] ∧ 13 ≤ r.2.1 := by
  have range' (b₂) (D ξ : Vec 6 Fq) (ω : Bool) (i) : let n := (rulesAt b₂ κ κ').lift' () () (fun i => (D i).val) ξ ω i
      (n : Fq) = ξ i + 16 * D i ∧ rest (rulesAt b₂ κ κ') (D i) - κ' ≤ n ∧ n < rest (rulesAt b₂ κ κ') (D i) + q + κ' := by
    obtain ⟨a, b, c⟩ := pick_range κ' ω (ξ i + 16 * ((D i).val : Fq) - (⌈rhoAt b₂ (D i).val⌉ : ℤ))
    have l := Int.le_ceil (rhoAt b₂ (D i).val); have u := Int.ceil_lt_add_one (rhoAt b₂ (D i).val)
    have e : rest (rulesAt b₂ κ κ') (D i) = rhoAt b₂ (D i).val := rfl
    dsimp only
    generalize pick κ' ω (ξ i + 16 * ((D i).val : Fq) - (⌈rhoAt b₂ (D i).val⌉ : ℤ)) = n at *
    have b' : -(κ' : ℚ) ≤ n := by exact_mod_cast b
    have c' : (n : ℚ) + 1 ≤ q + κ' := by exact_mod_cast c
    rw [e]; push_cast at c' ⊢
    exact ⟨by rw [a, ZMod.natCast_zmod_val]; ring, by linarith, by linarith⟩
  intro r hr
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨⟨by norm_num, fun _ ξ ω i => pick_range κ ω (ξ i), fun _ _ D ξ ω i => range' _ D ξ ω i, by norm_num [Widths.R']⟩, by decide, by decide⟩
/-- **The premises on sums hold** for the locks of the design, 25 helpers at `h = 8` and 17 signers, at nonzero points, for all sharings of `ξ` and `x`. -/
theorem sums_premises (A : Mat) (s : Pair) (W : High) (ξ x) : ∃ D : HandOff design 8 (Fin 25) (Fin 17), Injective D.pt ∧ Injective D.pt' ∧ #D.R = 8 + 1 ∧
    #D.panel = 2 * 8 + 1 ∧ D.top 0 = design.top W ∧ ∑ j, D.s j = modq s.1 ∧ ∑ j, D.σ j = D.K 0 * design.pack (8 • modq s.1, 16 • A.app (modq s.1)) ∧
    ∑ j, D.pad j = 0 ∧ ∑ j, D.pad' j = 0 ∧ ∑ j, D.pad'' j = 0 ∧ D.K 0 = 1 ∧ D.K' 0 = 1 ∧
    D.xi = ξ ∧ D.x = x ∧ (∀ a, D.pt a ≠ 0) ∧ ∀ a, D.pt' a ≠ 0 := by
  obtain ⟨e⟩ : Nonempty (Fin 25 ↪ K260ˣ) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_units, card_K260, Fintype.card_fin]
    exact Nat.le_sub_one_of_lt (lt_of_lt_of_le (show 25 < 2 ^ 5 by norm_num) (Nat.pow_le_pow_right Nat.two_pos (by omega))))
  exact ⟨⟨fun i => (i.val + 1 : Fq), fun i => (e i : K260), univ.filter (·.val < 9), univ.filter (·.val < 17), ξ, x, fun _ => design.top W, 1, 1, 0, 0, 0,
    Pi.single 0 (modq s.1), Pi.single 0 (1 * design.pack (8 • modq s.1, 16 • A.app (modq s.1))), 0, 0, 0, 0, 0, 0⟩, by dsimp only; decide +kernel,
    Units.val_injective.comp e.injective, by dsimp only; decide, by dsimp only; decide, rfl, by simp, by simp, by simp, by simp, by simp, rfl, rfl, rfl, rfl,
    by dsimp only; decide +kernel, fun a => (e a).ne_zero⟩

/-! ## Controls -/
/-- Control, on the guard alone: with no honest signer in a list the release needs nothing. -/
theorem no_honest {p : Profile} {Γ : Parties} (ω : Widths) (k : Public) (n i : ℕ) (r : NunatakCores.Request p Γ) (h : Γ.honest r.crew = ∅) (B : Book p Γ) :
    B.move (L := L) ω g Q k n r (.release i) = (·, B) <$> need (.old (.release (n, i))) := if_pos (by simp [h])
/-- Control, for the mark at step 3. `V` and `ψ'` on five rows under `c`, beside an opening of the same nonce under `c'`, fix `8 (c - c') s₁`. -/
theorem unmarked {p : Profile} (κ : Scene p) {A : Mat} {r : Fin 6} (five : StagedHelpers.FiveRows A r) (x x' : Draw p) (s s' : Pair) (c c' : Chal)
    (t : Common.image A s = Common.image A s') (V : stored κ A x.items = stored κ A x'.items) (low : ∀ i, i.divNat ≠ r → κ.low x s c i = κ.low x' s' c i)
    (resp : x.resp s c' = x'.resp s' c') : (8 : Fq) • scale (c - c') (modq s.1) = (8 : Fq) • scale (c - c') (modq s'.1) := by
  have e : x.resp s c - x'.resp s' c = 0 := five _ fun i hi => by
    have := low i hi
    rw [low_eq κ A, low_eq κ A, t, V] at this
    simp only [Pi.add_apply, Pi.sub_apply, add_left_inj, sub_left_inj, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply] at this
    rw [app_sub, Pi.sub_apply, sub_eq_zero]
    exact mul_left_cancel₀ (show ((2 : ℕ) : Fq) ≠ 0 by decide +kernel) this
  simp only [Draw.resp, sub_scale, smul_sub] at e resp ⊢
  linear_combination e - resp
/-- Control: the weighted products of `2h` helpers do not add to the product. -/
theorem small_panel : ∑ a : Fin 2, weightAt (fun a : Fin 2 => (a + 1 : ℚ)) univ a • (pointAt (h := 1) ![(0 : ℚ), 1] (a + 1 : ℚ) * pointAt (h := 1) ![(0 : ℚ), 1] (a + 1 : ℚ)) ≠ 0 := by
  have w (a b : Fin 2) (h : a ≠ b) : weightAt (fun a : Fin 2 => (a + 1 : ℚ)) univ a = (b + 1) / (b + 1 - (a + 1)) := by
    exact prod_eq_single b (fun c hc n => absurd (by simpa using hc) (show ¬ c ≠ a by omega)) fun n => absurd (by simpa using h.symm) n
  rw [Fin.sum_univ_two, w 0 1 (by decide), w 1 0 (by decide)]
  simp only [pointAt, Fin.sum_univ_succ]
  norm_num
/-- Control: once all have taken step 3 on one digest, rows and messages do show `ψ`. -/
theorem shows_sum (A : Mat) : let π : Pattern (Fin 1) := ⟨id, Set.univ, fun _ => Set.univ, fun _ _ _ => trivial⟩
    (unif (Hidden Unit (Fin 1))).map (messages A π ⟨0, 0, 0⟩) ≠ (unif (Hidden Unit (Fin 1))).map (messages A π ⟨1, 0, 0⟩) := by
  intro π h
  have e (y : Unit → Vec 5 Fq) : ((unif (Hidden Unit (Fin 1))).map (messages A π ⟨y, 0, 0⟩)).map (fun m => m.1.1 () + (m.2.1 0).1) = .pure (y ()) := by
    rw [PMF.map_comp, ← PMF.map_const (unif (Hidden Unit (Fin 1)))]
    exact congrArg (PMF.map · _) (funext fun ω => by simp [messages, padOf, π])
  have := (e 0).symm.trans ((congrArg _ h).trans (e 1))
  have z : (0 : Vec 5 Fq) ∈ (PMF.pure (1 : Vec 5 Fq)).support := this ▸ (PMF.mem_support_pure_iff _ _).2 rfl
  exact zero_ne_one (congrFun ((PMF.mem_support_pure_iff _ _).1 z) 0)
end HelpersCores.Witness
