import Rime.Estimates.Repair.Proof.Bound.Base
import Rime.Estimates.Repair.Proof.Bound.Cd
import Rime.Estimates.Repair.Proof.Game.Near
import Rime.Estimates.Repair.Statement.Claims
import Rime.Proof.Game.MassMarkBase
import Rime.Proof.Game.RareOf
open Common.Hop Rime.Estimates.Recorded Rime.Estimates.Repair.Bound Rime.Estimates.Repair.Recorded
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Estimates.Repair.Plain
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Model (Until pad_mass seed_mass image_mass head_mass)
open Rime.Model.Rarely (until_le seldom)
open Rime.Estimates.Num (sqrt_le root_le)
variable {I Q α σ Z : Type} {R : Q → Type} {V : Z → Type}
theorem chance_not (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool)
    (A : I → Prog Q R α) : (Game.on ν f h fun a s => not <$> l a s).chance A = 1 - (Game.on ν f h l).chance A := by
  have e : play f h (fun a s => not <$> l a s) A = not <$> play f h l A := by simp only [play, _root_.map_bind]
  rw [chance_on, chance_on, e, lazy_map]
  generalize lazy ν _ _ = p
  have s := congrArg ENNReal.toReal p.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool, ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _), ENNReal.toReal_one] at s
  rw [show p.map not true = p false by simp [PMF.map_apply, tsum_fintype]]
  linarith
theorem until_mono {bad bad' : (z : Z) → V z → Prop} (i : ∀ z r, bad z r → bad' z r) {p q : Prog Z V α} (h : Until bad p q) :
    Until bad' p q := by
  induction h with
  | ret a => exact .ret a
  | draw q k k' _ ih => exact .draw q _ _ ih
  | ask z k k' _ ih => exact .ask z _ _ fun r n => ih r fun b => n (i z r b)
theorem calls_any {c : Z → Bool} {p : Prog Z V α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨(Bool.toNat_le _).trans h.1, fun r => Law.calls_mono (ih r (h.2 r)) (Nat.sub_le_sub_left (Bool.toNat_le _) _)⟩
theorem swap_le [∀ z, Countable (V z)] {watch : Z → Bool} {rare : (z : Z) → Set (V z)} {ν : (z : Z) → PMF (V z)} {f : Prog Z V (I × σ)}
    {h h' : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool} {o : Q → Bool} {w N : ℕ} {v : Gains} {A : I → Prog Q R α}
    (mass : ∀ z, watch z → (ν z).toOuterMeasure (rare z) ≤ .ofReal (1 / 2 ^ 256)) (same : ∀ x s, o x → h x s = h' x s)
    (near : ∀ x s, ¬ o x → Until (fun z r => watch z ∧ r ∈ rare z) (h x s) (h' x s))
    (one : ∀ x, o x → ∃ (z : Z) (u : V z → R x), ∀ s, lower (h x s) = .ask (.inr z) fun r => .ret (u r, s))
    (first : Law.Calls watch f w) (step : ∀ x s, ¬ o x → Law.Calls watch (h x s) w) (last : ∀ a s, Law.Calls watch (l a s) w)
    (b : v.Bounds o A) (n : Sends o A N) :
    (Game.on ν f h' l).chance A ≤ (Game.on ν f h l).chance A + max 0 (v.search 1 (w * (N + 2)) (1 / 2 ^ 256)) := by
  have u := (until_le watch rare (fun a s => not <$> l a s) same near ν f A).trans (add_le_add le_rfl
    (seldom (by positivity) mass one first step (fun a s => Law.calls_map.2 (last a s)) b n))
  rw [chance_not, chance_not] at u; linarith
variable {G : Setting} {T : Signer G}
def watch : Ora T → Bool | .h _ => true | _ => false
theorem mass (h : (pieceSets G).length ≤ 256) (z : Ora T) : z.law.toOuterMeasure {r | Zero z r} ≤ .ofReal (1 / 2 ^ 256) := by
  rcases z with x | _ | _ | _
  · cases x
    case pad => exact pad_mass
    case dealDraw a x => cases x <;> first | exact seed_mass | simp [Zero]
    case image V i si => exact image_mass ((List.length_filter_le ..).trans h)
    case box =>
      by_cases e : 0 < G.width
      · exact le_trans (MeasureTheory.measure_mono fun o ho => ho.2) (head_mass (L := 32 * G.width) (by omega))
      · simp [Zero, e]
    all_goals simp [Zero]
  all_goals simp [Zero]
theorem calls_heads (l : List Bytes) : Law.Calls watch (heads (fun y => (call (Ora.f y) : X T Out)) l) 0 := by
  induction l with
  | nil => trivial
  | cons x l ih => exact ⟨le_rfl, fun o => calls_add (n := 0) (m := 0) (f := fun r => pure ((x, take 48 o) :: r)) ih fun _ => trivial⟩
variable [M : Caps]
def opening (T : Signer G) : X T ((Party G → Option G.W.identity.VK) × State T) := do
  let seed ← sample (unif (Party G → Key)); let more ← sample (unif (Fin M.devices → Key))
  let xi ← each G.n fun i => if Honest i then (H (T := T) (.identity (seed i))).run else pure none
  let vk := fun i => (xi i).map fun x => (G.W.identity.gen x).1
  pure (vk, ⟨seed, vk, none, [], [], [], fun _ => T.empty, [], fun k => if h : k < M.devices then more ⟨k, h⟩ else 0, [], [], [], [], 0⟩)
theorem calls_opening (w : ℕ) : Law.Calls (fun _ => true) (opening T) (100 * (G.width + 1) ^ 2 + w) := by
  have nw := Still.Keygen.n_le (G := G)
  refine calls_le (n := 0) (calls_sample _) (fun _ => calls_le (n := 0) (calls_sample _) (fun _ => calls_le (n := G.n * 1) (m := 0)
    (calls_each fun i => calls_ite ?_ (calls_pure _)) (fun _ => calls_pure _) le_rfl) le_rfl) (by nlinarith)
  exact Still.Keygen.cost_H _
theorem rare_on {C' ld w} (fit : Keygen.Fit T C' ld w) (few : (pieceSets G).length ≤ 256) {l : Forgery G → State T → X T Bool}
    (last : ∀ a s, Law.Calls watch (l a s) (G.width + 18)) (A : Attacker T) (v : Gains) (N) (b : v.Bounds Call.isOra A)
    (n : Sends Call.isOra A N) : (Game.on Ora.law (opening T) answer l).chance A ≤ (Game.on Ora.law (opening T) Repair.answer l).chance A +
      max 0 (v.search 1 ((100 * (G.width + 1) ^ 2 + w) * (N + 2)) (1 / 2 ^ 256)) := by
  have := countable_ora fit.count
  exact swap_le (watch := watch) (rare := fun z => {r | Zero z r}) (fun z _ => mass few z)
    (fun x s e => by cases x <;> first | exact absurd e Bool.false_ne_true | rfl)
    (fun x s _ => until_mono (fun z r e => ⟨by cases z <;> first | rfl | exact e.elim, e⟩) (alike fit.sound fit.pos fit.wide x s))
    (fun x e => by cases x <;> first | exact absurd e Bool.false_ne_true | exact ⟨_, id, fun _ => rfl⟩) (calls_any (calls_opening w))
    (fun x s _ => calls_any (Moves.Seed.cost_answer fit x s)) (fun a s => Law.calls_mono (last a s) (by nlinarith)) b n
open Rime.Estimates.Bound Rime.Estimates.Repair.Bound
theorem rare : Rare := fun ρ hl W C' ld _ f _ A v N b n => by
  have fit := fitFlags hl f
  have few : (pieceSets (Masked.setting ρ W)).length ≤ 256 := (parts_length _).trans ((row_caps ρ hl).2.2.1.trans (by norm_num))
  refine ⟨fun c => rare_on fit few (fun a s => calls_any (Moves.Seed.cost_ending c a s)) A v N b n, rare_on fit few (fun a s => ?_) A v N b n⟩
  cases s.description with
  | none => trivial
  | some p =>
    refine calls_le (n := _ + 4) (m := 7) (calls_any (Still.Keygen.cost_check ..)) (fun | none => trivial | some g => ?_) (by omega)
    exact calls_add (m := 0) (calls_pointOf (fun _ => calls_one _) ..) fun _ => calls_add (n := 0) (m := 0) (calls_heads _) fun _ => trivial
theorem under_of {p} {ρ : Row} {W : World ρ.n} {C' ld x} {A : Attacker (Masked.signer ρ W)} {v N} (r : (∀ c, (game _ c).chance A ≤ (Repair.game _ c).chance A + zero W v N) ∧
    (recorded _ Released).chance A ≤ (Recorded.game _ Released).chance A + zero W v N) (u : UnderFlags p C' ld x A v N) :
    Under p C' ld x A v N := ⟨fun c => (r.1 c).trans (add_le_add (u.1 c) le_rfl), r.2.trans (add_le_add u.2 le_rfl)⟩
omit M in
theorem search_small {q d h N n : ℕ} (w : Within q d h N) (hn : n ≤ 2 ^ 140) : (Gains.quantum q d h).search 1 n (1 / 2 ^ 256) ≤ 1 / 2 ^ 100 := by
  obtain ⟨-, -, w3, w4, -⟩ := w
  have dq : (d : ℝ) * q ≤ 2 ^ 150 := by exact_mod_cast w3
  have h' : (h : ℝ) ≤ 2 ^ 90 := by exact_mod_cast w4
  have n' : (n : ℝ) ≤ 2 ^ 140 := by exact_mod_cast hn
  have b : √(((1 : ℕ) : ℝ) * d * q * (1 / 2 ^ 256)) ≤ 1 / 2 ^ 53 := sqrt_le (by norm_num) (by
    rw [Nat.cast_one, one_mul]; exact (mul_le_mul_of_nonneg_right dq (by norm_num)).trans (by norm_num))
  refine (root_le (A := 1 / 2 ^ 53) (X := 2 * (1 / 2 ^ 53)) (by norm_num) ?_ (by positivity) (by linarith)).trans (by norm_num)
  rw [Nat.cast_one, one_mul]
  exact (mul_le_mul_of_nonneg_right (add_le_add n' h') (by norm_num)).trans (by norm_num)
omit M in
theorem zero_small {ρ : Row} (hl : ρ ∈ rows) (W : World ρ.n) {q d h N : ℕ} (w : Within q d h N) :
    max 0 ((Gains.quantum q d h).search 1 ((100 * ((Masked.setting ρ W).width + 1) ^ 2 + Rest.Share.work ρ) * (N + 2)) (1 / 2 ^ 256)) ≤
      1 / 2 ^ 100 := by
  obtain ⟨n10, -, few, -⟩ := row_caps ρ hl
  have wd : (Masked.setting ρ W).width + 1 ≤ 263 := by
    have := (parts_length (Masked.setting ρ W)).trans few
    change ρ.n + _ + 1 ≤ _; omega
  exact max_le (by norm_num) (search_small w ((Nat.mul_le_mul
    (add_le_add (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left wd 2)) (work_small hl))
    (show N + 2 ≤ 2 ^ 94 by have := w.2.2.2.2; omega)).trans (by norm_num)))
theorem through {p} (t : Bound.Through p) (s : Bound.Sized p) : Through p := by
  refine ⟨fun ρ hl W C' ld x f ok A v N a b n => under_of (rare ρ hl W C' ld x f ok A v N b n) (t.1 ρ hl W C' ld x f ok A v N a b n),
    fun ρ hl W C' ld x f ok A q N h n => under_of (rare ρ hl W C' ld x f ok A _ N ((tools.meets _ _ _ _ _).1 A q h) n)
      (t.2.1 ρ hl W C' ld x f ok A q N h n),
    fun ρ hl W C' ld x f ok A q d h N c n => under_of (rare ρ hl W C' ld x f ok _ _ N ((tools.meets _ _ _ _ _).2 A q d h c) n)
      (t.2.2.1 ρ hl W C' ld x f ok A q d h N c n), fun δ hδ ρ hl W C' ld A q d h N f cap mv k c H => ?_⟩
  have r := rare ρ hl W C' ld chosen f chosen_ok _ _ N ((tools.meets _ _ _ _ _).2 A q d h k.2.1) k.2.2
  have u := s δ hδ ρ hl W C' ld A q d h N f cap mv k c H
  have z := zero_small hl W k.1
  exact ⟨(r.1 c).trans (add_le_add u.1 z), fun e => r.2.trans (add_le_add (u.2 e) z)⟩
/-- The bounds on typed oracles for the game with the specification's checks. -/
theorem claims : Claims :=
  ⟨rare, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩, through Bound.claims Bound.all.2.2.2.1, through digest_claims.1 digest_claims.2.1,
    Bound.claims.2.2.2.2, digest_claims.1.2.2.2.2⟩
end Rime.Estimates.Repair.Plain
