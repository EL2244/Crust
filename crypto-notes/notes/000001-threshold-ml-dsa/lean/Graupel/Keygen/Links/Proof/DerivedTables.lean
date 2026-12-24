import Graupel.Keygen.Links.Proof.KeysTables
import Common.Hops.Proof.Basic
/-! # A table that is read at a fresh string

A private random oracle is read at points that hold a string, drawn once for each name. It is a table on the points with no string,
unless two names draw one string. -/
noncomputable section
namespace Graupel.Keygen.Links.Tables
open Classical Function Common Common.Channels
open scoped ENNReal
variable {O Q Q' Z Z' α β σ τ : Type} {RO : O → Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type} (E : Env O RO)

/-! ## Counts -/
theorem law_via {o : Q → Bool} {o' : Q' → Bool} {p : Prog Q R α} {r : (x : Q) → Prog Q' R' (R x)} {n : ℕ} (h : Law.Calls o p n)
    (hr : ∀ x, Law.Calls o' (r x) (o x).toNat) : Law.Calls o' (p.via r) n :=
  one_mul n ▸ Hop.calls_via (k := 1) h fun x => Law.calls_mono (hr x) (one_mul _).ge
theorem law_keeps {o : Q → Bool} (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} {n : ℕ}
    (h : Law.Calls (Sum.elim o fun _ => false) p n) (T : Tab V) : Law.Calls o (p.serve (keeps ν) T) n := by
  induction p generalizing n T with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (h b hb) T
  | ask x f ih =>
    rcases x with x | z
    · exact ⟨h.1, fun r => ih r (h.2 r) T⟩
    · show Law.Calls o ((keeps ν (.inr z) T).bind fun r => (f r.1).serve _ r.2) n
      cases e : T z with
      | some v => simp only [keeps, e]; exact ih v (h.2 v) T
      | none => simp only [keeps, e]; exact fun v _ => ih v (h.2 v) _
theorem law_aside {o : Q → Bool} (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} {n : ℕ}
    (h : Law.Calls (Sum.elim o fun _ => false) p n) : Law.Calls o (aside ν p) n := Law.calls_map.2 (law_keeps ν h _)

/-! ## Two more rules for games -/
/-- An injective map of points changes nothing, read the other way. -/
theorem hop_back {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} (f : Z → Z') (φ : (z : Z) → V' (f z) → V z)
    (hφ : ∀ z, (ν' (f z)).map (φ z) = ν z) (hf : Injective f) (Y : Prog Q R Prop)
    {g : (x : Q) → Prog (O ⊕ Z) (Two RO V) (R x)} {g' : (x : Q) → Prog (O ⊕ Z') (Two RO V') (R x)}
    (e : ∀ x, g' x = (g x).via (pass f φ)) : E.Pr (aside ν (Y.via g)) ≤ E.Pr (aside ν' (Y.via g')) := by
  have not {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog (O ⊕ Z) (Two RO V) Prop) :
      aside ν (Not <$> p) = Not <$> aside ν p := by simp only [aside, serve_map, Functor.map_map]
  have := hop E f φ hφ hf (Not <$> Y) e
  rw [via_map, via_map, not, not, E.pr_not, E.pr_not] at this
  linarith
theorem run_calls {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : ℕ → σ → τ → Prop} {o : Q → Bool}
    {δ : ℝ≥0∞} (step : ∀ x s t m, (o x).toNat ≤ m → Inv m s t →
      Coupled (fun r r' => r.1 = r'.1 ∧ Inv (m - (o x).toNat) r.2 r'.2) 1 ((o x).toNat * δ) (h x s) (h' x t))
    {p : Prog Q R Prop} {m : ℕ} (hp : Law.Calls o p m) {s : σ} {t : τ} (hs : Inv m s t) :
    mean (lawWith h p s) (fun r => ind r.1) ≤ mean (lawWith h' p t) (fun r => ind r.1) + m * δ := by
  induction p generalizing s t m with
  | ret a => rw [mean_lawWith_ret, mean_lawWith_ret]; exact le_self_add
  | draw p k ih =>
    rw [mean_lawWith_draw, mean_lawWith_draw, ← mean_add_const]; exact mean_mono p fun b hb => ih b (hp b hb) hs
  | ask x k ih =>
    rw [mean_lawWith_ask, mean_lawWith_ask]
    refine (step x s t m hp.1 hs _ (fun r => mean (lawWith h' (k r.1) r.2) (fun r => ind r.1) + (m - (o x).toNat : ℕ) * δ)
      (fun _ => mean_ind_le_one _ _) ?_).trans_eq ?_
    · rintro r r' ⟨e, i⟩; rw [← e]; exact ih r.1 (hp.2 _) i
    · rw [one_mul, mean_add_const, add_assoc, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hp.1]
theorem coupled_off {γ : Type} {Rel : α → β → Prop} {p : PMF γ} {F : γ → PMF α} {q : PMF β} {Bad : γ → Prop} {δ : ℝ≥0∞}
    (h : ∀ c, ¬ Bad c → Coupled Rel 1 0 (F c) q) (hb : mean p (fun c => ind (Bad c)) ≤ δ) : Coupled Rel 1 δ (p.bind F) q := by
  intro G G' h1 hG
  rw [mean_bind]
  refine (mean_le_add_bad p (g' := fun _ => 1 * mean q G') (fun _ => mean_le_one _ h1)
    fun c _ nb => (h c nb G G' h1 hG).trans_eq (add_zero _)).trans ?_
  rw [mean_const]; exact add_le_add le_rfl hb

/-! ## Points with a string -/
variable {A B N S W P : Type} (nm : A → N) (f : A → S → P) (g : B → P)
/-- A point of A is read at f with the string of its name, and a point of B is read at g. -/
def salt : (c : O ⊕ (A ⊕ B)) → Prog ((O ⊕ P) ⊕ N) (Two (Two RO fun _ => W) fun _ => S) (Two RO (fun _ => W) c)
  | .inl y => .ask (.inl (.inl y)) .ret
  | .inr (.inl a) => .ask (.inr (nm a)) fun s => .ask (.inl (.inr (f a s))) .ret
  | .inr (.inr b) => .ask (.inl (.inr (g b))) .ret
def spot (St : N → Option S) : A ⊕ B → Option P | .inl a => (St (nm a)).map (f a) | .inr b => some (g b)
def OneName (St : N → Option S) : Prop := ∀ n n' s, St n = some s → St n' = some s → n = n'
structure Kept (St : N → Option S) (T' : P → Option W) (T : A ⊕ B → Option W) : Prop where
  same : ∀ z, T z = (spot nm f g St z).bind T'
  met : ∀ y, T' y ≠ none → ∃ z, spot nm f g St z = some y
  one : OneName St
/-- A point shows its string, and with the name it shows the point that it stands for. -/
structure Shows : Prop where
  salted : ∀ a a' s s', f a s = f a' s' → s = s' ∧ (nm a = nm a' → a = a')
  plain : Injective g
  apart : ∀ a s b, f a s ≠ g b
variable {nm f g} (hs : Shows nm f g) {St : N → Option S} {T' : P → Option W} {T : A ⊕ B → Option W}
include hs
theorem spot_inj (one : OneName St) {z z' : A ⊕ B} {y : P} (h : spot nm f g St z = some y) (h' : spot nm f g St z' = some y) :
    z = z' := by
  rcases z with a | b <;> rcases z' with a' | b' <;> simp only [spot, Option.map_eq_some_iff, Option.some.injEq] at h h'
  · obtain ⟨s, e, rfl⟩ := h
    obtain ⟨s', e', c⟩ := h'
    obtain ⟨rfl, d⟩ := hs.salted _ _ _ _ c
    rw [d (one _ _ _ e' e)]
  · obtain ⟨s, -, rfl⟩ := h; exact absurd h'.symm (hs.apart _ _ _)
  · obtain ⟨s, -, rfl⟩ := h'; exact absurd h.symm (hs.apart _ _ _)
  · rw [hs.plain (h.trans h'.symm)]
theorem Kept.drawn (K : Kept nm f g St T' T) {n : N} {s : S} (hn : St n = none) (new : ¬ ∃ n', St n' = some s) :
    Kept nm f g (update St n (some s)) T' T := by
  have keep {z y} (h : spot nm f g St z = some y) : spot nm f g (update St n (some s)) z = some y := by
    rcases z with a | b
    · simp only [spot] at h ⊢
      rwa [update_of_ne fun c => by simp [c, hn] at h]
    · exact h
  have one : OneName (update St n (some s)) := fun a b t ha hb => by
    by_cases c : a = n <;> by_cases d : b = n
    · rw [c, d]
    · rw [c, update_self] at ha; rw [update_of_ne d] at hb; exact absurd ⟨b, hb.trans ha.symm⟩ new
    · rw [d, update_self] at hb; rw [update_of_ne c] at ha; exact absurd ⟨a, ha.trans hb.symm⟩ new
    · rw [update_of_ne c] at ha; rw [update_of_ne d] at hb; exact K.one _ _ _ ha hb
  refine ⟨fun z => ?_, fun y hy => (K.met y hy).imp fun _ => keep, one⟩
  rw [K.same]
  cases h : spot nm f g St z with
  | some y => rw [keep h]
  | none =>
    cases h' : spot nm f g (update St n (some s)) z with
    | none => rfl
    | some y =>
      refine by_contra fun c => ?_
      obtain ⟨z', hz⟩ := K.met y fun d => c d.symm
      rw [spot_inj hs one (keep hz) h', h] at hz
      cases hz
theorem Kept.read (K : Kept nm f g St T' T) (μ : PMF W) {z : A ⊕ B} {y : P} (hz : spot nm f g St z = some y) (e : E.σ) :
    Coupled (fun (r : W × (P → Option W) × E.σ) (r' : W × (A ⊕ B → Option W) × E.σ) =>
      r.1 = r'.1 ∧ r.2.2 = r'.2.2 ∧ Kept nm f g St r.2.1 r'.2.1) 1 0
      (under E.answer (keeps fun _ => μ) (.inr y) (T', e)) (under E.answer (keeps fun _ => μ) (.inr z) (T, e)) := by
  have eq : T z = T' y := by rw [K.same, hz]; rfl
  cases hy : T' y with
  | some v => rw [under_some E hy, under_some E (eq.trans hy)]; exact .pure ⟨rfl, rfl, K⟩
  | none =>
    rw [under_none E hy, under_none E (eq.trans hy)]
    refine .map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
    rintro v _ rfl
    refine ⟨rfl, rfl, fun z' => ?_, fun y' hy' => ?_, K.one⟩ <;> dsimp only at *
    · by_cases c : z' = z
      · rw [c, @update_self _ _ (_), hz]; exact (update_self y (some v) T').symm
      · rw [@update_of_ne _ _ (_) _ _ c, K.same]
        cases h : spot nm f g St z' with
        | none => rfl
        | some y' => exact (update_of_ne (fun d : y' = y => c (spot_inj hs K.one (d ▸ h) hz)) (some v) T').symm
    · by_cases c : y' = y
      · exact ⟨z, c ▸ hz⟩
      · exact K.met y' (by rwa [update_of_ne c] at hy')
/-- **The strings cost a birthday term.** -/
theorem salt_le [Fintype S] [Nonempty S] (μ : PMF W) (D : Prog (O ⊕ (A ⊕ B)) (Two RO fun _ => W) Prop) {n : ℕ}
    (hD : Law.Calls Sum.isRight D n) : E.Pr (aside (fun _ => μ) (aside (fun _ => unif S) (D.via (salt nm f g)))) ≤
      E.Pr (aside (fun _ => μ) D) + n ^ 2 / Fintype.card S := by
  rw [Env.pr_eq_mean, Env.pr_eq_mean]
  rw [show (n ^ 2 / Fintype.card S : ℝ) = (n * (n / Fintype.card S) : ℝ≥0∞).toReal by simp [sq, mul_div_assoc]]
  refine toReal_le_add (mean_ne_top _ fun _ => mean_ind_le_one _ _)
    (ENNReal.mul_ne_top (by simp) (ENNReal.div_ne_top (by simp) (by simp))) ?_
  rw [← mean_add_const]
  refine mean_mono _ fun e _ => ?_
  simp only [aside, mean_lawWith_map, mean_lawWith_serve, lawWith_via]
  let E' := E.served (keeps (V' := fun _ : P => W) fun _ => μ) fun _ => none
  let H := under E.answer (keeps (V' := fun _ : P => W) fun _ => μ)
  have low (y : O ⊕ P) (St : N → Option S) (u) : lawWith (under H (keeps fun _ => unif S)) (.ask (.inl y) .ret) (St, u) =
      (H y u).map fun r => (r.1, St, r.2) := (lawWith_call ..).trans (under_inl E' y St u)
  refine run_calls (Inv := fun m (u : (N → Option S) × (P → Option W) × E.σ) (u' : (A ⊕ B → Option W) × E.σ) =>
    u.2.2 = u'.2 ∧ Kept nm f g u.1 u.2.1 u'.1 ∧ {s | ∃ a, u.1 a = some s}.encard + m ≤ n) ?_ hD
    ⟨rfl, ⟨by rintro (_ | _) <;> rfl, fun _ h => absurd rfl h, fun _ _ _ h => nomatch h⟩, by simp⟩
  rintro x ⟨St, T', e⟩ ⟨T, _⟩ m hm ⟨rfl, K, few⟩
  dsimp only at K few
  have read {St : N → Option S} (K : Kept nm f g St T' T) {z y} (hz : spot nm f g St z = some y)
      (few : {s | ∃ a, St a = some s}.encard + (m - 1 : ℕ) ≤ n) :
      Coupled (fun (r : W × (N → Option S) × (P → Option W) × E.σ) (r' : W × (A ⊕ B → Option W) × E.σ) => r.1 = r'.1 ∧
        r.2.2.2 = r'.2.2 ∧ Kept nm f g r.2.1 r.2.2.1 r'.2.1 ∧ {s | ∃ a, r.2.1 a = some s}.encard + (m - 1 : ℕ) ≤ n) 1 0
        (lawWith (under H (keeps fun _ => unif S)) (.ask (.inl (.inr y)) .ret) (St, T', e))
        (under E.answer (keeps fun _ => μ) (.inr z) (T, e)) := by
    erw [low]
    intro F F' h1 hF
    rw [mean_map]
    exact K.read E hs μ hz e _ F' (fun _ => h1 _) fun _ _ c => hF _ _ ⟨c.1, c.2.1, c.2.2, few⟩
  have less : {s | ∃ a, St a = some s}.encard + (m - 1 : ℕ) ≤ n := le_trans (by gcongr; exact Nat.sub_le ..) few
  rcases x with y | a | b
  · refine Coupled.mono (k := 1) (ε := 0) ?_ (fun _ _ => id) le_rfl zero_le
    erw [low (.inl y), under_inl E y T e, show H (.inl y) (T', e) = _ from under_inl E y T' e, PMF.map_comp]
    exact .map ((Coupled.refl _).mono (fun a b c => c ▸ ⟨rfl, rfl, K, few⟩) le_rfl le_rfl)
  · show Coupled _ 1 _ ((under E'.answer (keeps fun _ => unif S) (.inr (nm a)) (St, T', e)).bind _) _
    cases ha : St (nm a) with
    | some s =>
      erw [under_some E' ha, PMF.pure_bind]
      exact (read K (z := .inl a) (by simp only [spot, ha]; rfl) less).mono (fun _ _ => id) le_rfl zero_le
    | none =>
      erw [under_none E' ha, PMF.bind_map]
      refine coupled_off (Bad := fun s => s ∈ {s | ∃ a, St a = some s}) (fun s new => read (K.drawn hs ha new) (z := .inl a)
        (by simp only [spot, update_self]; rfl) (le_trans ?_ few)) ((mean_unif_set _ n (le_self_add.trans few)).trans (by simp))
      have sub : {t | ∃ b, update St (nm a) (some s) b = some t} ⊆ insert s {t | ∃ b, St b = some t} := fun t ⟨b, hb⟩ => by
        by_cases c : b = nm a
        · rw [c, update_self] at hb; exact .inl (Option.some.inj hb).symm
        · exact .inr ⟨b, by rwa [update_of_ne c] at hb⟩
      refine (add_le_add ((Set.encard_le_encard sub).trans (Set.encard_insert_le ..)) le_rfl).trans_eq ?_
      rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' (show 1 ≤ m from hm)]
  · exact (read K (z := .inr b) rfl less).mono (fun _ _ => id) le_rfl zero_le
end Graupel.Keygen.Links.Tables
