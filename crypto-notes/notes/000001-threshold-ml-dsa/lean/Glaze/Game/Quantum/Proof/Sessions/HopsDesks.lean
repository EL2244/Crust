import Glaze.Game.Quantum.Proof.Sessions.HopsTools
/-! # The desks between the first and the last, and simulations for orderly callers -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Desks
open Common hiding Vec box
open Common.Hop Function Classical
open Common.Hop.Moment (rest)
open scoped ENNReal
variable {Γ : Setting} {Q Z Z' σ τ ρ β : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

/-! ## Cells -/
/-- Pairs of hidden parties, and sites below 2¹⁶ blocks. -/
abbrev Hid (U : Finset (Party Γ.ρ)) := {p : Party Γ.ρ × Party Γ.ρ // p.1 < p.2 ∧ p.1 ∉ U ∧ p.2 ∉ U}
abbrev Spot (Γ : Setting) := B32 × Fin (2 ^ 16) × Party Γ.ρ
def site (h : Spot Γ) : Site Γ := (h.1, h.2.1, h.2.2)
def spot (a : Site Γ) : Spot Γ := (a.1, Fin.ofNat _ a.2.1, a.2.2)
@[simp] theorem spot_site (h : Spot Γ) : spot (site h) = h := by simp [spot, site]
theorem site_spot {a : Site Γ} (l : a.2.1 < 2 ^ 16) : site (spot a) = a := by simp only [spot, site, Fin.val_ofNat, Nat.mod_eq_of_lt l]
theorem site_inj : Injective (site (Γ := Γ)) := LeftInverse.injective spot_site
/-- A commitment with its pads, and the input of a content. -/
abbrev Crop (Γ : Setting) := Dig × Block Γ (Pad 10)
abbrev Text (Γ : Setting) := B32 × Dig × ℕ × Bytes × (Party Γ.ρ → Option Dig) × Block Γ (Pad 10)
/-- Commitment and pads of a seed, contents and masks, and the private cells of hidden pairs and of sealed sites. -/
inductive Cel (U : Finset (Party Γ.ρ))
  | sown (a : Site Γ) (sd : B32) | content (c : Text Γ) | mask (key : B32) (x : Dig × ℕ)
  | veil (h : Hid U) (x : Dig × ℕ) | seed (h : Spot Γ) | own (h : Spot Γ)
variable {U : Finset (Party Γ.ρ)}
abbrev Cel.Ans : Cel U → Type | sown .. | own _ => Crop Γ | content _ => Dig | mask .. | veil .. => Response | seed _ => B32
def Cel.law : (z : Cel U) → PMF z.Ans
  | sown .. | own _ => Common.unif (Crop Γ) | content _ => Common.unif Dig | mask .. | veil .. => Common.unif Response | seed _ => Common.unif B32
instance (z : Cel U) : Countable z.Ans := by cases z <;> infer_instance
instance [∀ z, Countable (V z)] [∀ z, Countable (V' z)] (z : Z ⊕ Z') : Countable (Two V V' z) := by cases z <;> infer_instance
abbrev On (U : Finset (Party Γ.ρ)) := Prog (Cel U) Cel.Ans
def ask (z : Cel U) : On U z.Ans := call z
def cellOf : Ora Γ → Cel U
  | .padCommit id i b sd | .cellPad id i b sd _ => .sown (id, b, i) sd
  | .content id tag b mu cms sums => .content (id, tag, b, mu, cms, sums)
  | .mask key ct n => .mask key (ct, n)
def partOf : (z : Ora Γ) → (cellOf (U := U) z).Ans → z.Ans
  | .padCommit .., y => y.1 | .cellPad _ _ _ _ k, y => y.2 k | .content .., y => y | .mask .., y => y
/-- A typed call reads one cell. -/
def typed : (z : Ora Γ) → On U z.Ans := sent cellOf partOf
/-- The cells that typed calls read. -/
def Cel.open : Cel U → Bool | sown .. | content _ | mask .. => true | _ => false
theorem open_cellOf (z : Ora Γ) : (cellOf (U := U) z).open := by cases z <;> rfl

/-! ## Desks -/
def hid {i l : Party Γ.ρ} (h : i ∉ U ∧ l ∉ U ∧ i ≠ l) : Hid U :=
  ⟨(min i l, max i l), min_lt_max.2 h.2.2, by rcases min_choice i l with e | e <;> simp [e, h], by rcases max_choice i l with e | e <;> simp [e, h]⟩
/-- Each message reads at most one cell. -/
def base : (x : Desk Γ) → On U x.Ans
  | .ask z | .look z => typed z
  | .seal a => ask (.own (spot a))
  | .open a => ask (.seed (spot a))
  | .pair i l ct n => if h : i ∉ U ∧ l ∉ U ∧ i ≠ l then ask (.veil (hid h) (ct, n)) else pure 0
  | .list .. => pure ()
def still (r : (x : Q) → Prog Z V (R x)) (x : Q) (s : Unit) : Prog Z V (R x × Unit) := (·, s) <$> r x
theorem rest_still (r : (x : Q) → Prog Z V (R x)) (p : Prog Q R Bool) : rest (still r) (fun _ => True) p () = p.via r := by
  have : p.serve (still r) () = _ := serve_still r p ()
  simp only [rest, this, decide_true, Bool.and_true, bind_map_left, bind_pure]
/-- The cell of a sealed site is the cell of its seed. -/
def sowing : (z : Cel U) → On U z.Ans
  | .own h => ask (.seed h) >>= fun sd => ask (.sown (site h) sd)
  | z => ask z
/-- The cell of a hidden pair is the mask under its key. -/
def keying : (z : Cel U) → Prog (Cel U ⊕ Hid U) (Two Cel.Ans fun _ => B32) z.Ans
  | .veil h x => .ask (.inr h) fun k => call (R := Two Cel.Ans fun _ => B32) (.inl (.mask k x))
  | z => call (R := Two Cel.Ans fun _ => B32) (.inl z)
/-- Calls at a seed that was shown read the cell of its site. -/
def showing : (z : Cel U) → Set (Site Γ × B32) → On U (z.Ans × Set (Site Γ × B32))
  | .sown a sd, t => (·, t) <$> if (a, sd) ∈ t then ask (.own (spot a)) else ask (.sown a sd)
  | .seed h, t => (fun sd => (sd, insert (site h, sd) t)) <$> ask (.seed h)
  | z, t => (·, t) <$> ask z
/-- The answer to a typed call, from what was shown or by typ. -/
def readBy (typ : (z : Ora Γ) → Prog Z V z.Ans) (s : Late Γ) : (z : Ora Γ) → Prog Z V z.Ans
  | .padCommit id i b sd => (s.under (id, b, i) sd).elim (typ (.padCommit id i b sd)) fun x => pure x.2.1
  | .cellPad id i b sd k => (s.under (id, b, i) sd).elim (typ (.cellPad id i b sd k)) fun x => pure (x.2.2 k)
  | z => typ z
variable (U)
/-- The host of the last desk, over any answers to typed calls. -/
def lateHost (typ : (z : Ora Γ) → Prog Z V z.Ans) : (x : Desk Γ) → Late Γ → Prog Z V (x.Ans × Late Γ)
  | .ask z, s => (·, s) <$> readBy typ s z
  | .look z, s => (fun v => (v, s.looked z v)) <$> readBy typ s z
  | .seal a, s => (fun x => (x.2, { s with
      sealed := update s.sealed a (some x), bad := s.bad ∨ s.sealed a ≠ none ∨ 2 ^ 16 ≤ a.2.1 ∨ (a, x.2.1) ∈ s.listed })) <$>
      sample (Common.unif (Sown Γ))
  | .open a, s => pure ((s.sealed a).elim 0 (·.1), { s with shown := insert a s.shown, bad := s.bad ∨ s.sealed a = none })
  | .pair i l ct n, s => if i ∉ U ∧ l ∉ U ∧ i ≠ l then
      (fun r => (r.1, { s with masks := r.2 })) <$> cell s.masks (min i l, max i l, ct, n) (sample (Common.unif Response)) else pure (0, s)
  | .list a cm, s => pure ((), if s.sealed a = none then { s with listed := insert (a, cm) s.listed } else s)
def host₂ (x : Desk Γ) (s : Unit) : On U (x.Ans × Unit) := (still base x s).via sowing
def host₁ (x : Desk Γ) (s : Unit) := (host₂ U x s).via keying
def host₃ (x : Desk Γ) (t : Set (Site Γ × B32)) : On U (x.Ans × Set (Site Γ × B32)) := (base x).serve showing t
/-- The last host with cells in place of draws, and no flag at a seal. -/
def host₄ : (x : Desk Γ) → Late Γ → On U (x.Ans × Late Γ)
  | .seal a, s => do
    let sd ← ask (.seed (spot a)); let y ← ask (.own (spot a)); pure (y, { s with sealed := update s.sealed a (some (sd, y)) })
  | .pair i l ct n, s => (·, s) <$> base (.pair i l ct n)
  | x, s => lateHost U typed x s
variable (D : Caller (Desk.Ans (Γ := Γ)))
/-- True oracles, with keys and seeds in cells. -/
def desk₁ : ℝ := (won (laws Cel.law fun _ => Common.unif B32) (host₁ U) (fun _ => True) (D ()) ()).toReal
/-- Masks of hidden pairs are private. -/
def desk₂ : ℝ := (won Cel.law (host₂ U) (fun _ => True) (D ()) ()).toReal
/-- Commitments and pads of sealed sites are private until the seed is shown. -/
def desk₃ : ℝ := (won Cel.law (host₃ U) (fun _ => True) (D ()) ∅).toReal
/-- Equal commitments and contents among honest calls lose. -/
def desk₄ : ℝ := (won Cel.law (host₄ U) (¬ ·.bad) (D ()) {}).toReal
/-- The last desk, with pads that depend on the seed. -/
def desk₅ : ℝ := (won Cel.law (lateHost U (typed (U := U))) (¬ ·.bad) (D ()) {}).toReal

/-! ## Simulations -/
/-- Two steps give equal replies and related states. -/
def Lock (P : σ → τ → Prop) (u : PMF (ρ × σ)) (u' : PMF (ρ × τ)) : Prop :=
  ∀ F F', (∀ r s t, P s t → F (r, s) ≤ F' (r, t)) → mean u F ≤ mean u' F'
theorem Lock.pure {P : σ → τ → Prop} {r : ρ} {s t} (h : P s t) : Lock P (.pure (r, s)) (.pure (r, t)) :=
  fun F F' l => by simpa using l r s t h
theorem Lock.bind {P : σ → τ → Prop} (q : PMF β) {f : β → PMF (ρ × σ)} {f' : β → PMF (ρ × τ)} (h : ∀ b, Lock P (f b) (f' b)) :
    Lock P (q.bind f) (q.bind f') := fun F F' l => by simpa using mean_mono q fun b _ => h b F F' l
theorem Lock.map {P : σ → τ → Prop} (q : PMF β) {f : β → ρ} {s : β → σ} {t : β → τ} (h : ∀ b, P (s b) (t b)) :
    Lock P (q.map fun b => (f b, s b)) (q.map fun b => (f b, t b)) := Lock.bind q fun b => .pure (h b)
/-- What an orderly caller may send when the sites in S are sealed, and the sealed sites after it. -/
def Allowed (S : Set (Site Γ)) : Desk Γ → Prop | .seal a => a ∉ S ∧ a.2.1 < 2 ^ 16 | .open a => a ∈ S | _ => True
def next (S : Set (Site Γ)) : Desk Γ → Set (Site Γ) | .seal a => insert a S | _ => S
theorem orderly_ask {x : Desk Γ} {k : x.Ans → Prog (Desk Γ) Desk.Ans β} {S} (h : Orderly (.ask x k) S) :
    Allowed S x ∧ ∀ r, Orderly (k r) (next S x) := by
  cases x
  case «seal» => exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  case «open» => exact h
  all_goals exact ⟨trivial, h⟩
variable {h : (x : Desk Γ) → σ → PMF (x.Ans × σ)} {h' : (x : Desk Γ) → τ → PMF (x.Ans × τ)} {ok : σ → Prop} {ok' : τ → Prop}
theorem ordered (Rel : Set (Site Γ) → σ → τ → Prop) (last : ∀ S s t, Rel S s t → ok s → ok' t)
    (step : ∀ S x s t, Allowed S x → Rel S s t → Lock (Rel (next S x)) (h x s) (h' x t)) (p : Prog (Desk Γ) Desk.Ans Bool) :
    ∀ S s t, Orderly p S → Rel S s t → val h (good ok) p s ≤ val h' (good ok') p t := by
  induction p with
  | ret b => exact fun S s t _ r => by rw [val_ret, val_ret]; exact ind_mono fun u => ⟨u.1, last S s t r u.2⟩
  | draw q k ih => exact fun S s t u r => by rw [val_draw, val_draw]; exact avg_le_avg fun b hb => ih b S s t (u b hb) r
  | ask x k ih =>
    intro S s t u r; rw [val_ask, val_ask]
    exact step S x s t (orderly_ask u).1 r _ _ fun y s' t' r' => ih y _ s' t' ((orderly_ask u).2 y) r'
/-- A simulation that fails at a step with chance e, which a potential pays at the rate δ for each unit of price. -/
theorem paid (Rel : Set (Site Γ) → σ → τ → Prop) (Ψ : τ → ℝ≥0∞) (δ : ℝ≥0∞) (last : ∀ S s t, Rel S s t → ok s → ok' t)
    (step : ∀ S x s t, Allowed S x → Rel S s t → ∃ e, mean (h' x t) (fun r => Ψ r.2) + e ≤ Ψ t + x.cost * δ ∧
      ∀ F F', (∀ y, F y ≤ 1) → (∀ r s' t', Rel (next S x) s' t' → F (r, s') ≤ F' (r, t')) → mean (h x s) F ≤ mean (h' x t) F' + e)
    (p : Prog (Desk Γ) Desk.Ans Bool) : ∀ S s t n, Orderly p S → Sess.Costs Desk.cost p n → Rel S s t →
      val h (good ok) p s ≤ val h' (good ok') p t + Ψ t + n * δ := by
  induction p with
  | ret b =>
    intro S s t n _ _ r; rw [val_ret, val_ret]
    exact ((ind_mono fun u => ⟨u.1, last S s t r u.2⟩).trans le_self_add).trans le_self_add
  | draw q k ih =>
    intro S s t n u c r; rw [val_draw, val_draw]
    exact (avg_le_avg fun b hb => ih b S s t n (u b hb) (c b hb) r).trans_eq ((mean_add_const ..).trans (congrArg (· + _) (mean_add_const ..)))
  | ask x k ih =>
    intro S s t n u c r; rw [val_ask, val_ask]
    obtain ⟨e, pay, sim⟩ := step S x s t (orderly_ask u).1 r
    refine (sim _ (fun y => val h' (good ok') (k y.1) y.2 + Ψ y.2 + (n - x.cost : ℕ) * δ) (fun _ => val_le_one)
      fun y s' t' r' => ih y _ s' t' _ ((orderly_ask u).2 y) (c.2 y) r').trans ?_
    rw [mean_add_const, mean_add, add_right_comm, add_assoc _ _ e]
    refine (add_le_add (add_le_add le_rfl pay) le_rfl).trans_eq ?_
    rw [← add_assoc, add_assoc _ (_ * δ), ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' c.1]; rfl
end Glaze.Game.Quantum.Sessions.Desks
