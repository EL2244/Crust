import MoulinCores.Proof.Flat.Seen
import MoulinCores.Proof.Redraw

/-! # The vault that draws the summed noise at the last entry -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable {p : Profile} {N : Counts} {key : Key}

/-! ## The noise apart from the rest of the vault -/
def Vault.put (V : Vault p) (m : Name → Pair) : Vault p := { V with tries := fun a => { V.tries a with noise := m a } }
def Vault.noises (V : Vault p) : Name → Pair := fun a => (V.tries a).noise
@[simp] theorem Vault.put_put (V : Vault p) (m m' : Name → Pair) : (V.put m).put m' = V.put m' := rfl
@[simp] theorem Vault.noises_put (V : Vault p) (m : Name → Pair) : (V.put m).noises = m := rfl
@[simp] theorem Vault.put_noises (V : Vault p) : V.put V.noises = V := rfl
theorem Vault.put_update (V : Vault p) (m : Name → Pair) (a : Name) (t : Try p) :
    ({ V with tries := update V.tries a t } : Vault p).put m = { V.put m with tries := update (V.put m).tries a { t with noise := m a } } := by
  simp only [Vault.put]
  congr 1
  funext b
  by_cases c : b = a
  · subst c; simp
  · simp [c]
theorem Vault.noises_update (V : Vault p) (a : Name) (t : Try p) :
    ({ V with tries := update V.tries a t } : Vault p).noises = update V.noises a t.noise := by
  funext b
  by_cases c : b = a
  · subst c; simp [Vault.noises]
  · simp [Vault.noises, c]
/-- The calls that neither read nor write noise. -/
def Ask.Idle : Ask p → Prop | .enter .. | .start .. | .verdict .. => False | _ => True
theorem answer_put {x : Ask p} (h : x.Idle) (V : Vault p) (m : Name → Pair) :
    Vault.answer key x (V.put m) = (Vault.answer key x V).map fun r => (r.1, r.2.put m) := by
  cases x with
  | enter | start | verdict => exact h.elim
  | round a J υ v =>
    refine Eq.trans ?_ (PMF.pure_map _ _).symm
    rw [Vault.put_update]; rfl
  | nonce | kit | block => exact ext_mean fun g => by simp only [Vault.answer, mean_map, mean_bind', mean_pure']; rfl
  | _ => refine Eq.trans ?_ (PMF.pure_map _ _).symm; rfl
theorem answer_noises {x : Ask p} (h : x.Idle) {V : Vault p} {r} (hr : r ∈ (Vault.answer key x V).support) : r.2.noises = V.noises := by
  rw [← V.put_noises, answer_put h, PMF.mem_support_map_iff] at hr
  obtain ⟨r', -, rfl⟩ := hr
  rfl

/-! ## The hosts -/
/-- The multiples of `q` by which the summed centres pass `Δ x + o`. -/
def Plan.wrap (π : Plan p) (x : Vec 5 ℤ) : Vec 5 ℤ := fun i =>
  q * ((∑ j ∈ π.honest, ((π.split.share x j i).val : ℤ) - p.k * x i - (∑ j ∈ π.honest, π.split.base j i).val) / 2 ^ 17)
variable (p) in
/-- A record and a vault, with a distribution for the part of each attempt's noise that the vault does not hold. -/
abbrev Mid := (Seen p × Vault p) × (Name → PMF Pair)
def lawAfter (V : Vault p) (law : Name → PMF Pair) : Ask p → Name → PMF Pair
  | .start a _ => update law a (pure 0)
  | .enter a j _ u => let t := V.tries a; let x := (V.nonces t.plan.nonce).x
    update law a (if insert j t.entered = t.plan.honest then pure (t.plan.wrap x, 0) else conv (law a) (p.noise (t.plan.split.share x j) u))
  | _ => law
def midAnswer (key : Key) (s : Seen p) (law : Name → PMF Pair) : (x : Ask p) → Vault p → PMF (x.Reply × Vault p)
  | .enter a j R u, V =>
    let t := V.tries a; let x := (V.nonces t.plan.nonce).x
    if insert j t.entered = t.plan.honest then (conv (law a) (p.noise (t.plan.split.share x j) u)).map fun y =>
      let d := image key.1.2 (t.noise + y) + (fun i => (t.dither.modq i - (V.cores (t.plan.block i)).residue i) * 16⁻¹) + R - t.terms
      (d, { V with tries := update V.tries a { t with
        entered := insert j t.entered, noise := t.noise + y - (t.plan.wrap x, 0), terms := t.terms + d } })
    else flatAnswer key s (.enter a j R u) V
  | x, V => flatAnswer key s x V
def carry (N : Counts) (ans : Seen p → (Name → PMF Pair) → (x : Ask p) → Vault p → PMF (x.Reply × Vault p)) (x : Ask p) (u : Mid p) :
    PMF (x.Reply × Mid p) :=
  if u.1.1.Allows N x then (ans u.1.1 u.2 x u.1.2).map fun r => (r.1, (u.1.1.note x r.1, r.2), lawAfter u.1.2 u.2 x)
  else pure (x.refuse, u)
abbrev mid (N : Counts) (key : Key) := carry (p := p) N (midAnswer key)
abbrev flatMid (N : Counts) (key : Key) := carry (p := p) N fun s _ => flatAnswer key s

/-! ## The invariant -/
/-- The sum of `n` signers' noise, around `c`. -/
def Spread (σ : ℝ × ℝ) (d : PMF Pair) (n : ℕ) (c : Vec 5 ℝ) : Prop :=
  (n = 0 ∧ d = pure 0 ∧ c = 0) ∨ (0 < n ∧ RatioLe (ripple ^ (2816 * n)) d (wide σ n c))
theorem Spread.step {σ : ℝ × ℝ} (h1 : 75 ≤ σ.1) (h2 : 75 ≤ σ.2) {d : PMF Pair} {n : ℕ} {c : Vec 5 ℝ} (h : Spread σ d n c) (c' : Vec 5 ℝ) :
    RatioLe (ripple ^ (2816 * (n + 1))) (conv d (wide σ 1 c')) (wide σ (n + 1) (c + c')) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨hn, h⟩
  · refine .of_eq ?_ (one_le_pow₀ one_le_ripple)
    rw [zero_add c']
    exact ext_mean fun g => by simp only [conv, mean_bind', mean_pure', zero_add]
  · have := (h.conv (.refl _)).trans (conv_wide h1 h2 hn one_pos c c')
    rwa [mul_one, ← pow_add, ← mul_add_one] at this
/-- The summed centres of the signers that have entered. -/
def centre (s : Seen p) (V : Vault p) (a : Name) : Vec 5 ℝ := fun i =>
  ∑ j ∈ s.entered a, (q * ((s.plan a).split.share (V.nonces (s.plan a).nonce).x j i).val / 2 ^ 17 : ℝ) + s.moves a i
structure Mid.Inv (u : Mid p) : Prop where
  orderly : u.1.1.Orderly
  plan : ∀ a, (u.1.2.tries a).plan = u.1.1.plan a
  entered : ∀ a, (u.1.2.tries a).entered = u.1.1.entered a
  pending : ∀ a, u.1.1.plans a ≠ none → u.1.1.entered a ≠ (u.1.1.plan a).honest →
    (u.1.2.tries a).noise = 0 ∧ Spread p.dev (u.2 a) #(u.1.1.entered a) (centre u.1.1 u.1.2 a)
  complete : ∀ a, u.1.1.plans a ≠ none → u.1.1.entered a = (u.1.1.plan a).honest → ∃ w, u.2 a = pure (w, 0) ∧ modq w = 0
theorem Mid.inv_start : Mid.Inv (p := p) (({}, {}), fun _ => pure 0) :=
  ⟨Seen.orderly_start, fun _ => rfl, fun _ => rfl, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩

theorem modq_wrap (π : Plan p) (x : Vec 5 ℤ) : modq (π.wrap x) = 0 := funext fun i => by
  rw [modq, Plan.wrap, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]; rfl

/-- A call other than a start or an entry keeps plans, entries and the nonces that stand. -/
theorem quiet {x : Ask p} (h : x.Idle ∨ ∃ a v, x = .verdict a v) {s : Seen p} (al : s.Allows N x) {V : Vault p} {r}
    (hr : r ∈ (Vault.answer key x V).support) :
    (∀ a, (r.2.tries a).plan = (V.tries a).plan ∧ (r.2.tries a).entered = (V.tries a).entered ∧ (r.2.tries a).noise = (V.tries a).noise) ∧
    (∀ n, s.covers n ≠ none → r.2.nonces n = V.nonces n) ∧ (s.note x r.1).plans = s.plans ∧ (s.note x r.1).entered = s.entered ∧
    (s.note x r.1).moves = s.moves := by
  cases x with
  | enter | start => rcases h with h | ⟨_, _, h⟩; exacts [h.elim, nomatch h]
  | nonce n known =>
    simp only [Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
    obtain ⟨_, -, _, -, rfl⟩ := hr
    exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun m hm => update_of_ne (fun c : m = n => hm (c ▸ al)) _ _, rfl, rfl, rfl⟩
  | kit | block =>
    simp only [Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
    obtain ⟨_, -, _, -, rfl⟩ := hr
    exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, rfl, rfl, rfl⟩
  | round a J υ v =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    refine ⟨fun b => ?_, fun _ _ => rfl, rfl, rfl, rfl⟩
    by_cases c : b = a
    · subst c; simp
    · simp [c]
  | truth a v =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    refine ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, ?_⟩
    simp only [Seen.note]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  | _ =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, rfl, rfl, rfl⟩

theorem Ask.kinds (x : Ask p) : (x.Idle ∨ ∃ a v, x = .verdict a v) ∨ (∃ a π, x = .start a π) ∨ ∃ a j R u, x = .enter a j R u := by
  cases x <;> simp [Ask.Idle]
theorem quiet_eqs {x : Ask p} (h : x.Idle ∨ ∃ a v, x = .verdict a v) (s : Seen p) (law : Name → PMF Pair) (V : Vault p) :
    midAnswer key s law x V = Vault.answer key x V ∧ flatAnswer key s x V = Vault.answer key x V ∧ lawAfter V law x = law := by
  cases x with
  | enter | start => rcases h with h | ⟨_, _, h⟩; exacts [h.elim, nomatch h]
  | _ => exact ⟨rfl, rfl, rfl⟩

end MoulinCores
