import NunatakCores.Statement.Online
import NunatakCores.Proof.Tools
import Common.Tools.Prog
/-! # Answers under the rules, with a fixed function in place of the hash -/
noncomputable section
namespace NunatakCores
open Classical Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {α τ τ' : Type}

variable (p) in
/-- Answers to allowed calls, from the record and a state. -/
abbrev Answers (τ : Type) := (x : Ask p) → Seen p → τ → PMF (x.Shows × τ)
def ruled (Q : ℕ) (ans : Answers p τ) (x : Ask p) (s : Seen p × τ) : PMF (x.Reply × Seen p × τ) :=
  if s.1.Allows Q x then (ans x s.1 s.2).map fun r => (some r.1, s.1.note x r.1, r.2) else .pure (none, s)
variable (p) in
/-- A caller of the ideal steps alone. -/
abbrev Caller (α : Type) := Prog (Ask p) Ask.Reply α
/-- The mean of a test of the result and the last record. -/
def value (Q : ℕ) (ans : Answers p τ) (t : τ) (D : Caller p α) (F : α × Seen p → ℝ≥0∞) : ℝ≥0∞ :=
  mean (lawWith (ruled Q ans) D ({}, t)) fun r => F (r.1, r.2.1)

/-! ## What holds of each record -/
structure Seen.Wf (Q : ℕ) (s : Seen p) : Prop where
  count : s.count ≤ Q
  below : ∀ a n, (s.tries a).number = some n → n < s.count
  unique : ∀ a a' n, (s.tries a).number = some n → (s.tries a').number = some n → a = a'
  blank : ∀ a, (s.tries a).number = none → s.tries a = {}
  held : ∀ y a, s.hold y = .held a → (s.tries a).number ≠ none ∧ (s.tries a).plan.Names y
  read : ∀ y a c, s.hold y = .read a c → (s.tries a).chal ≠ none ∧ (s.tries a).plan.Names y
  spoiled : ∀ y a, s.hold y = .spoiled a → (s.tries a).number ≠ none ∧ (s.tries a).chal = none ∧ s.All a (.spoiled a)
  settled : ∀ a, (s.tries a).chal ≠ none → (s.tries a).own ≠ none ∧ p.OnGrid (s.tries a).round.J
  born : ∀ a y, (s.tries a).number ≠ none → (s.tries a).plan.Names y → s.hold y ≠ .unborn ∧ s.hold y ≠ .free
  setting : ∀ a, (s.tries a).number ≠ none → (s.tries a).setting = s.setting (s.tries a).plan (s.tries a).setting.R

theorem Seen.Wf.start (Q : ℕ) : ({} : Seen p).Wf Q := by
  constructor <;> simp
theorem Seen.Wf.note {Q : ℕ} {s : Seen p} (w : s.Wf Q) {x : Ask p} (h : s.Allows Q x) (r : x.Shows) : (s.note x r).Wf Q := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩ := w
  have takes {y} (t : s.Takes y) : s.hold y ≠ .unborn ∧ (∀ a c, s.hold y ≠ .read a c) ∧ ∀ a, s.hold y ≠ .spoiled a := by
    rcases t with t | ⟨a, t, -⟩ <;> simp [t]
  have one {y₀ : Item p} {k : Hold} (hk : ∀ a, k ≠ .held a ∧ k ≠ .spoiled a) (h0 : ∀ a, s.hold y₀ ≠ .spoiled a)
      (h1 : ∀ a c, k = .read a c → (s.tries a).chal ≠ none ∧ (s.tries a).plan.Names y₀)
      (h2 : ∀ a, (s.tries a).number ≠ none → (s.tries a).plan.Names y₀ → k ≠ .unborn ∧ k ≠ .free) :
      let s' := s.mark (· = y₀) k
      (∀ y a, s'.hold y = .held a → (s.tries a).number ≠ none ∧ (s.tries a).plan.Names y) ∧
      (∀ y a c, s'.hold y = .read a c → (s.tries a).chal ≠ none ∧ (s.tries a).plan.Names y) ∧
      (∀ y a, s'.hold y = .spoiled a → (s.tries a).number ≠ none ∧ (s.tries a).chal = none ∧ s'.All a (.spoiled a)) ∧
      ∀ a y, (s.tries a).number ≠ none → (s.tries a).plan.Names y → s'.hold y ≠ .unborn ∧ s'.hold y ≠ .free := by
    refine ⟨fun y a => ?_, fun y a c => ?_, fun y a => ?_, fun a y => ?_⟩ <;> simp only [Seen.mark, Seen.All]
    · split_ifs with e
      exacts [fun e' => absurd e' (hk a).1, w5 y a]
    · split_ifs with e
      exacts [fun e' => e ▸ h1 a c e', w6 y a c]
    · split_ifs with e
      · exact fun e' => absurd e' (hk a).2
      · refine fun e' => ⟨(w7 y a e').1, (w7 y a e').2.1, fun z hz => ?_⟩
        have := (w7 y a e').2.2 z hz
        rw [if_neg (by rintro rfl; exact h0 a this), this]
    · split_ifs with e
      exacts [fun n hy => h2 a n (e ▸ hy), w9 a y]
  cases x with
  | key => exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩
  | release => exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩
  | nonce n v rest =>
    have h : s.hold (.nonce n) = .unborn := h
    obtain ⟨a, b, c, d⟩ := one (y₀ := .nonce n) (k := .free) (by simp) (by simp [h]) (by simp) fun a e y => absurd h (w9 a _ e y).1
    refine ⟨w1, w2, w3, w4, a, b, c, w8, d, fun a e => (w10 a e).trans ?_⟩
    have : (s.tries a).plan.nonce ≠ n := fun e' => (w9 a _ e (.inl rfl)).1 (e' ▸ h)
    simp only [Seen.note, Seen.setting, Seen.mark, update_of_ne this]
  | block n v =>
    have h : s.hold (.block n) = .unborn := h
    obtain ⟨a, b, c, d⟩ := one (y₀ := .block n) (k := .free) (by simp) (by simp [h]) (by simp) fun a e y => absurd h (w9 a _ e y).1
    refine ⟨w1, w2, w3, w4, a, b, c, w8, d, fun a e => (w10 a e).trans ?_⟩
    have : ∀ z, (s.tries a).plan.block z ≠ n := fun z e' => (w9 a _ e (.inr ⟨z, rfl⟩)).1 (e' ▸ h)
    simp only [Seen.note, Seen.setting, Seen.mark, update_of_ne (this _)]
  | showNonce n =>
    obtain ⟨a, b, c, d⟩ := one (y₀ := .nonce n) (k := .shown) (by simp) (takes h).2.2 (by simp) (by simp)
    exact ⟨w1, w2, w3, w4, a, b, c, w8, d, w10⟩
  | showBlock n =>
    obtain ⟨a, b, c, d⟩ := one (y₀ := .block n) (k := .shown) (by simp) (takes h).2.2 (by simp) (by simp)
    exact ⟨w1, w2, w3, w4, a, b, c, w8, d, w10⟩
  | low a₀ b₀ c₀ =>
    obtain ⟨a, b, c, d⟩ := one (y₀ := .block ((s.tries a₀).plan.block b₀)) (k := .read a₀ c₀) (by simp) (by simp [h.2])
      (by rintro a c ⟨⟩; exact ⟨h.1, .inr ⟨b₀, rfl⟩⟩) (by simp)
    exact ⟨w1, w2, w3, w4, a, b, c, w8, d, w10⟩
  | resp a₀ c₀ =>
    obtain ⟨a, b, c, d⟩ := one (y₀ := .nonce (s.tries a₀).plan.nonce) (k := .read a₀ c₀) (by simp) (by simp [h.2])
      (by rintro a c ⟨⟩; exact ⟨h.1, .inl rfl⟩) (by simp)
    exact ⟨w1, w2, w3, w4, a, b, c, w8, d, w10⟩
  | spoil a₀ =>
    have n0 := (w5 _ _ (h.2 _ (.inl rfl))).1
    refine ⟨w1, w2, w3, w4, fun y a => ?_, fun y a c => ?_, fun y a => ?_, w8, fun a y => ?_, w10⟩ <;>
      simp only [Seen.note, Seen.mark, Seen.All]
    · split_ifs
      exacts [nofun, w5 y a]
    · split_ifs
      exacts [nofun, w6 y a c]
    · split_ifs with e
      · rintro ⟨⟩; exact ⟨n0, h.1, fun z hz => if_pos hz⟩
      · refine fun e' => ⟨(w7 y a e').1, (w7 y a e').2.1, fun z hz => ?_⟩
        have := (w7 y a e').2.2 z hz
        rw [if_neg fun e'' => by simp [h.2 z e''] at this, this]
    · split_ifs
      exacts [by simp, w9 a y]
  | settle a₀ msg ρ =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have n0 := (w5 _ _ (h3 _ (.inl rfl))).1
    have num (a) : ((s.note (.settle a₀ msg ρ) r).tries a).number = (s.tries a).number ∧
        ((s.note (.settle a₀ msg ρ) r).tries a).plan = (s.tries a).plan ∧
        ((s.note (.settle a₀ msg ρ) r).tries a).setting = (s.tries a).setting := by
      by_cases e : a = a₀ <;> simp [Seen.note, e]
    have other {a} (e : a ≠ a₀) : (s.note (.settle a₀ msg ρ) r).tries a = s.tries a := update_of_ne e ..
    have same : ((s.note (.settle a₀ msg ρ) r).tries a₀) = { s.tries a₀ with round := ρ, chal := r.2 } := update_self ..
    refine ⟨w1, fun a => by rw [(num a).1]; exact w2 a, fun a a' => by rw [(num a).1, (num a').1]; exact w3 a a', fun a e => ?_,
      fun y a => by rw [(num a).1, (num a).2.1]; exact w5 y a, fun y a c e => ?_, fun y a e => ?_, fun a => ?_,
      fun a => by rw [(num a).1, (num a).2.1]; exact w9 a, fun a => by rw [(num a).1, (num a).2.1, (num a).2.2]; exact w10 a⟩
    · rw [(num a).1] at e
      rw [other (by rintro rfl; exact n0 e)]; exact w4 a e
    · rw [other (by rintro rfl; exact (w6 y _ c e).1 h2)]; exact w6 y a c e
    · have : a ≠ a₀ := by rintro rfl; simpa [h3 _ (.inl rfl)] using (w7 y _ e).2.2 _ (.inl rfl)
      rw [Seen.All, other this]; exact w7 y a e
    · by_cases e : a = a₀
      · rw [e, same]; exact fun _ => ⟨h1, h4⟩
      · rw [other e]; exact w8 a
  | enter a₀ π R =>
    obtain ⟨h1, h2, h3⟩ := h
    have other {a} (e : a ≠ a₀) : (s.note (.enter a₀ π R) r).tries a = s.tries a := update_of_ne e ..
    have same : (s.note (.enter a₀ π R) r).tries a₀ = { number := s.count, plan := π, setting := s.setting π R, own := r } :=
      update_self ..
    have hold (y) : (s.note (.enter a₀ π R) r).hold y = if π.Names y then .held a₀ else s.hold y := rfl
    have old {a} (e : (s.tries a).number ≠ none) : a ≠ a₀ := by rintro rfl; exact e h1
    have chal {a} (e : (s.tries a).chal ≠ none) : a ≠ a₀ := by rintro rfl; exact e (by rw [w4 _ h1])
    refine ⟨h2, fun a n => ?_, fun a a' n => ?_, fun a => ?_, fun y a => ?_, fun y a c => ?_, fun y a => ?_, fun a => ?_,
      fun a y => ?_, fun a => ?_⟩
    · by_cases e : a = a₀
      · rw [e, same]; rintro ⟨⟩; exact Nat.lt_succ_self _
      · rw [other e]; exact fun e' => (w2 a n e').trans (Nat.lt_succ_self _)
    · by_cases e : a = a₀ <;> by_cases e' : a' = a₀
      · exact fun _ _ => e.trans e'.symm
      · rw [e, same, other e']; rintro ⟨⟩ e''; exact absurd (w2 _ _ e'') (lt_irrefl _)
      · rw [e', same, other e]; rintro e'' ⟨⟩; exact absurd (w2 _ _ e'') (lt_irrefl _)
      · rw [other e, other e']; exact w3 a a' n
    · by_cases e : a = a₀
      · rw [e, same]; nofun
      · rw [other e]; exact w4 a
    · rw [hold]; split_ifs with e
      · rintro ⟨⟩; rw [same]; exact ⟨nofun, e⟩
      · intro e'; rw [other (old (w5 y a e').1)]; exact w5 y a e'
    · rw [hold]; split_ifs with e
      · nofun
      · intro e'; rw [other (chal (w6 y a c e').1)]; exact w6 y a c e'
    · rw [hold]; split_ifs with e
      · nofun
      · intro e'
        rw [Seen.All, other (old (w7 y a e').1)]
        refine ⟨(w7 y a e').1, (w7 y a e').2.1, fun z hz => ?_⟩
        have := (w7 y a e').2.2 z hz
        rw [hold, if_neg fun e'' => (takes (h3 z e'')).2.2 a this, this]
    · by_cases e : a = a₀
      · rw [e, same]; exact fun e' => absurd rfl e'
      · rw [other e]; exact w8 a
    · rw [hold]; split_ifs with e
      · simp
      · by_cases e' : a = a₀
        · rw [e', same]; exact fun _ e'' => absurd e'' e
        · rw [other e']; exact w9 a y
    · by_cases e : a = a₀
      · rw [e, same]; exact fun _ => rfl
      · rw [other e]; exact w10 a

/-- **Two sets of answers along a run, until the record is doomed.** -/
theorem value_le {Q : ℕ} {ans : Answers p τ} {ans' : Answers p τ'} {Rel : Seen p → τ → τ' → Prop} {Doom : Seen p → Prop}
    (stays : ∀ x s r, s.Wf Q → s.Allows Q x → Doom s → Doom (s.note x r))
    (step : ∀ x s t t', s.Wf Q → s.Allows Q x → Rel s t t' → ¬ Doom s →
      Coupled (fun r r' => Doom (s.note x r.1) ∨ r.1 = r'.1 ∧ Rel (s.note x r.1) r.2 r'.2) 1 0 (ans x s t) (ans' x s t'))
    {t : τ} {t' : τ'} (start : Rel {} t t') (D : Caller p α) {F : α × Seen p → ℝ≥0∞} (one : ∀ r, F r ≤ 1)
    (zero : ∀ a s, s.Wf Q → Doom s → F (a, s) = 0) : value Q ans t D F ≤ value Q ans' t' D F := by
  refine mean_le_until (Rel := fun u u' => u.1.Wf Q ∧ u.1 = u'.1 ∧ Rel u.1 u.2 u'.2) (Doom := fun u => u.1.Wf Q ∧ Doom u.1)
    ?_ ?_ (fun _ => one _) (fun a s d => zero a _ d.1 d.2) (fun a s t h => by rw [h.2.1]) D ⟨.start Q, rfl, start⟩
  · rintro x ⟨s, t⟩ ⟨w, d⟩ r hr
    unfold ruled at hr
    split_ifs at hr with h
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact ⟨w.note h _, stays x s _ w h d⟩
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨w, d⟩
  · rintro x ⟨s, t⟩ ⟨s', t'⟩ ⟨w, rfl, rel⟩ d
    unfold ruled
    split_ifs with h
    · refine Coupled.map ((step x s t t' w h rel fun e => d ⟨w, e⟩).mono ?_ le_rfl le_rfl)
      rintro r r' (e | ⟨e, e'⟩)
      · exact .inl ⟨w.note h _, e⟩
      · exact .inr ⟨congrArg some e, w.note h _, by rw [e], e'⟩
    · exact .pure (.inr ⟨rfl, w, rfl, rel⟩)
/-- The same with no doomed record. -/
theorem value_le' {Q : ℕ} {ans : Answers p τ} {ans' : Answers p τ'} {Rel : Seen p → τ → τ' → Prop}
    (step : ∀ x s t t', s.Wf Q → s.Allows Q x → Rel s t t' →
      Coupled (fun r r' => r.1 = r'.1 ∧ Rel (s.note x r.1) r.2 r'.2) 1 0 (ans x s t) (ans' x s t'))
    {t : τ} {t' : τ'} (start : Rel {} t t') (D : Caller p α) {F : α × Seen p → ℝ≥0∞} (one : ∀ r, F r ≤ 1) :
    value Q ans t D F ≤ value Q ans' t' D F :=
  value_le (Doom := fun _ => False) (fun _ _ _ _ _ d => d)
    (fun x s t t' w h r _ => (step x s t t' w h r).mono (fun _ _ e => .inr e) le_rfl le_rfl) start D one fun _ _ _ d => d.elim

/-! ## Answers whose secrets lie in a store -/
variable {ι β μ : Type}
/-- Answers by code that keeps a state and calls a store. -/
def onStore (late : ι → Prop) (code : (x : Ask p) → Seen p → μ → Prog (Op ι β) Op.Ans (x.Shows × μ)) : Answers p (μ × (ι → PMF β)) :=
  fun x s u => (lawWith (store late) (code x s u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
theorem value_late (Q : ℕ) (late late' : ι → Prop) (code : (x : Ask p) → Seen p → μ → Prog (Op ι β) Op.Ans (x.Shows × μ))
    (u : μ × (ι → PMF β)) (D : Caller p α) (F : α × Seen p → ℝ≥0∞) :
    value Q (onStore late code) u D F = value Q (onStore late' code) u D F := by
  let k (x : Ask p) (s : Seen p × μ) : Prog (Op ι β) Op.Ans (x.Reply × Seen p × μ) :=
    if s.1.Allows Q x then (fun r => (some r.1, s.1.note x r.1, r.2)) <$> code x s.1 s.2 else pure (none, s)
  have e (l : ι → Prop) : value Q (onStore l code) u D F =
      mean (lawWith (store l) (D.serve k ({}, u.1)) u.2) fun r => F (r.1.1, r.1.2.1) := by
    rw [mean_lawWith_serve, value]
    have := lawWith_abs (h := ruled Q (onStore l code)) (h' := under (store l) k)
      (fun s : Seen p × μ × (ι → PMF β) => ((s.1, s.2.1), s.2.2)) (fun x s => by
        simp only [ruled, under, k]
        split_ifs
        · simp only [onStore, lawWith_map, PMF.map_comp, comp_def]
        · simp only [lawWith_pure, PMF.pure_map]) D ({}, u)
    rw [← this, mean_map]
  rw [e, e]
  exact store_late late late' _ (fun r : α × Seen p × μ => F (r.1, r.2.1)) _

/-! ## A fixed function in place of the hash -/
variable (g : Bytes → Out)
theorem fixed_seq {γ : Type} (c : P α) (f : α → P γ) : fixed (V := fun _ => Out) g (c >>= f) =
    (fixed (V := fun _ => Out) g c).bind fun a => fixed (V := fun _ => Out) g (f a) := by
  induction c with
  | ret a => exact (PMF.pure_bind a fun a => fixed (V := fun _ => Out) g (f a)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind _ _ _).symm
  | ask x k ih => exact ih _
theorem fixed_fmap {γ : Type} (f : α → γ) (c : P α) :
    fixed (V := fun _ => Out) g (f <$> c) = (fixed (V := fun _ => Out) g c).map f := fixed_seq g c _
theorem fixed_ret (a : α) : fixed (V := fun _ => Out) g (pure a : P α) = .pure a := rfl
theorem fixed_ask (x : Bytes) : fixed (V := fun _ => Out) g (call x : P Out) = .pure (g x) := rfl
theorem fixed_draw (l : PMF α) : fixed (V := fun _ => Out) g (sample l : P α) = l := PMF.bind_pure _
/-- The adversary with `g` in place of the hash. -/
def shut (A : Adversary p α) : Caller p α := A.via fun | .inl x => pure (g x) | .inr x => call x
def muOf (pk : PK) (msg : Bytes) : Bytes := take 64 (g (take 64 (g pk.encode) ++ msg))
def chalOf (pk : PK) (msg : Bytes) (w : High) : Chal := sampleInBall (g (take 48 (g (muOf g pk msg ++ w1Encode w))))
/-- The answers of the functionality. -/
def direct (key : Key) (entry : ℕ → Entry p) : Answers p (Vault p) :=
  fun x s V => fixed (V := fun _ => Out) g (answer key entry x s V)
/-- 1 if the verifier accepts, and else 0. -/
def accepted (pk : PK) (r : Bytes × Sig) : ℝ≥0∞ := fixed (V := fun _ => Out) g (accepts call 55 pk r.1 r.2) True
theorem accepted_le_one (pk : PK) (r : Bytes × Sig) : accepted g pk r ≤ 1 := PMF.coe_le_one _ _
/-- The win, up to the event of the record. -/
def wins (pk : PK) (r : (Bytes × Sig) × Seen p) : ℝ≥0∞ := accepted g pk r.1 * ind (r.1.1 ∉ r.2.signed)
theorem wins_le_one (pk : PK) (r : (Bytes × Sig) × Seen p) : wins g pk r ≤ 1 := mul_le_one' (accepted_le_one ..) (ind_le_one _)

section
variable (key : Key) (entry : ℕ → Entry p) (s : Seen p) (V : Vault p)
theorem direct_key : direct g key entry .key s V = .pure (key.pub, V) := rfl
theorem direct_nonce (n v rest) : direct g key entry (.nonce n v rest) s V =
    (newNonce v).map fun x => (x.arc v rest, { V with nonces := update V.nonces n x }) := rfl
theorem direct_block (b v) : direct g key entry (.block b v) s V =
    (newCore v).map fun x => ((), { V with cores := update V.cores b x }) := rfl
theorem direct_enter (a π R) : direct g key entry (.enter a π R) s V = entry s.count (s.setting π R) a π V := PMF.bind_pure _
theorem direct_showNonce (n) : direct g key entry (.showNonce n) s V = .pure (V.nonces n, V) := rfl
theorem direct_showBlock (b) : direct g key entry (.showBlock b) s V = .pure (V.cores b, V) := rfl
theorem direct_spoil (a) : direct g key entry (.spoil a) s V = .pure (((V.draw s a).items, V.dithers a), V) := rfl
theorem direct_settle (a msg ρ) : direct g key entry (.settle a msg ρ) s V =
    .pure (((V.draw s a).top (s.tries a).setting ρ, chalOf g key.pub.pk msg ((V.draw s a).top (s.tries a).setting ρ)), V) := by
  simp only [direct, answer, digest, challengeOf, fixed_seq, fixed_ask, fixed_ret, PMF.pure_bind, chalOf, muOf]
theorem direct_low (a b c) : direct g key entry (.low a b c) s V =
    (V.opened s a c ((V.draw s a).low key.2 (s.tries a).round.J c)).map fun v => (onSlot b v, V) := rfl
theorem direct_resp (a c) : direct g key entry (.resp a c) s V = (V.opened s a c ((V.draw s a).resp key.2 c)).map (·, V) := rfl
theorem direct_release (a) : direct g key entry (.release a) s V =
    .pure (((V.draw s a).outcome key.2 (s.tries a).setting (s.tries a).round ((s.tries a).chal.getD 0)).2, V) := rfl
end

theorem fixed_serve {Q' σ : Type} {R' : Q' → Type} (H : (x : Q') → σ → P (R' x × σ)) (c : Prog Q' R' α) (s : σ) :
    fixed (V := fun _ => Out) g (c.serve H s) = lawWith (fun x s => fixed (V := fun _ => Out) g (H x s)) c s := by
  induction c generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x k ih => exact (fixed_seq g _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))
/-- A host that answers the hash by `g` and other calls by `h` serves the adversary as `h` serves `shut g A`. -/
theorem lawWith_shut (h : (x : Ask p) → τ → PMF (x.Reply × τ)) (A : Adversary p α) (t : τ) :
    lawWith h (shut g A) t =
      lawWith (R := Two (fun _ => Out) Ask.Reply) (fun | .inl x, t => .pure (g x, t) | .inr x, t => h x t) A t := by
  rw [shut, lawWith_via]
  refine congrArg (lawWith · A t) (funext₂ ?_)
  rintro (x | x) s
  · rfl
  · exact lawWith_call (h := h) x s
theorem play_eq (Q : ℕ) (A : Adversary p (Bytes × Sig)) (key : Key) (entry : ℕ → Entry p) (E : Seen p → Prop) :
    fixed (V := fun _ => Out) g (play Q A key entry E) True =
      value Q (direct g key entry) {} (shut g A) fun r => wins g key.pub.pk r * ind (E r.2) := by
  rw [play, fixed_seq, fixed_serve, value, lawWith_shut, ← mean_ind_true, mean_bind]
  congr 1
  · refine congrArg (lawWith · A _) (funext₂ ?_)
    rintro (x | x) s
    · rfl
    · simp only [host, ruled, direct]
      split_ifs
      · exact fixed_fmap g _ _
      · rfl
  · funext ⟨⟨msg, σ⟩, s, V⟩
    simp only [fixed_seq, fixed_ret, mean_bind, mean_pure, wins, accepted, ← mean_ind_true, ind_and, mean_mul_const, mul_assoc]
end NunatakCores
