import NunatakCores.Plain.Statement.Online
import NunatakCores.Proof.Tools
import Common.Tools.Prog
import Wrapped.Main
/-! # Answers under the rules, for the form with the hash left alone -/
noncomputable section
namespace NunatakCores.Plain
open Classical Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {ω : Widths} {α τ τ' : Type}

variable (p) in
/-- Answers to allowed calls, from the record and a state. -/
abbrev Answers (τ : Type) := (x : Ask p) → Seen p → τ → PMF (x.Shows × τ)
def ruled (ω : Widths) (Q : ℕ) (ans : Answers p τ) (x : Ask p) (s : Seen p × τ) : PMF (x.Reply × Seen p × τ) :=
  if s.1.Allows ω Q x then (ans x s.1 s.2).map fun r => (some r.1, s.1.note x r.1, r.2) else .pure (none, s)
variable (p) in
/-- A caller of the ideal steps alone. -/
abbrev Asker (α : Type) := Prog (Ask p) Ask.Reply α
/-- The mean of a test of the result and the last record. -/
def value (ω : Widths) (Q : ℕ) (ans : Answers p τ) (t : τ) (D : Asker p α) (F : α × Seen p → ℝ≥0∞) : ℝ≥0∞ :=
  mean (lawWith (ruled ω Q ans) D ({}, t)) fun r => F (r.1, r.2.1)

/-! ## What holds of each record -/
structure Seen.Wf (ω : Widths) (Q : ℕ) (s : Seen p) : Prop where
  count : s.count ≤ Q
  below : ∀ a n, (s.tries a).number = some n → n < s.count
  unique : ∀ a a' n, (s.tries a).number = some n → (s.tries a').number = some n → a = a'
  blank : ∀ a, (s.tries a).number = none → s.tries a = {}
  held : ∀ y a, s.hold y = .held a → (s.tries a).number ≠ none ∧ (s.tries a).plan.Names y
  read : ∀ y a c, s.hold y = .read a c → (s.tries a).chal ≠ none ∧ (s.tries a).plan.Names y
  spoiled : ∀ y a, s.hold y = .spoiled a → (s.tries a).number ≠ none ∧ (s.tries a).chal = none ∧ s.All a (.spoiled a)
  settled : ∀ a, (s.tries a).chal ≠ none → (s.births (s.tries a).plan.nonce).arc ≠ none ∧ (s.tries a).known.Valid ω
  born : ∀ a y, (s.tries a).number ≠ none → (s.tries a).plan.Names y → s.hold y ≠ .unborn ∧ s.hold y ≠ .free
  arcs : ∀ n a, (s.births n).arc = some a → ω.Others 7 a.U

theorem Seen.Wf.start (Q : ℕ) : ({} : Seen p).Wf ω Q := by
  constructor <;> simp
theorem Seen.Wf.note {Q : ℕ} {s : Seen p} (w : s.Wf ω Q) {x : Ask p} (h : s.Allows ω Q x) (r : x.Shows) : (s.note x r).Wf ω Q := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩ := w
  have takes {y} (t : s.Takes y) : s.hold y ≠ .unborn ∧ (∀ a c, s.hold y ≠ .read a c) ∧ ∀ a, s.hold y ≠ .spoiled a := by
    rcases t with t | ⟨a, t⟩ <;> simp [t]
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
  have born (n : Name) (B : Born p) {m : Name} (hB : m = n → B.arc ≠ none) (e : (s.births m).arc ≠ none) :
      (update s.births n B m).arc ≠ none := by
    rw [update_apply]; split_ifs with f
    exacts [hB f, e]
  have arcs (n : Name) (B : Born p) (hB : ∀ a, B.arc = some a → ω.Others 7 a.U) (m a) :
      (update s.births n B m).arc = some a → ω.Others 7 a.U := by
    rw [update_apply]; split_ifs
    exacts [hB a, w10 m a]
  cases x with
  | release => exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩
  | nonce n first late U =>
    obtain ⟨a, b, c, d⟩ := one (y₀ := .nonce n) (k := .free) (by simp) (by simp [h.1]) (by simp) fun a e y => absurd h.1 (w9 a _ e y).1
    exact ⟨w1, w2, w3, w4, a, b, c, fun a e => ⟨born n _ (fun _ => nofun) (w8 a e).1, (w8 a e).2⟩, d,
      arcs n _ (by rintro _ ⟨⟩; exact h.2)⟩
  | early n first =>
    have h : s.hold (.nonce n) = .unborn := h
    obtain ⟨a, b, c, d⟩ := one (y₀ := .nonce n) (k := .free) (by simp) (by simp [h]) (by simp) fun a e y => absurd h (w9 a _ e y).1
    refine ⟨w1, w2, w3, w4, a, b, c, fun a e => ⟨born n _ (fun e' => ?_) (w8 a e).1, (w8 a e).2⟩, d, arcs n _ nofun⟩
    exact absurd (e' ▸ h) (w9 a _ (fun z => e (by rw [show (s.note (.early n first) r).tries a = _ from w4 a z])) (.inl rfl)).1
  | arc n late U =>
    exact ⟨w1, w2, w3, w4, w5, w6, w7, fun a e => ⟨born n _ (fun _ => nofun) (w8 a e).1, (w8 a e).2⟩, w9,
      arcs n _ (by rintro _ ⟨⟩; exact h.2.2)⟩
  | block n v =>
    have h : s.hold (.block n) = .unborn := h
    obtain ⟨a, b, c, d⟩ := one (y₀ := .block n) (k := .free) (by simp) (by simp [h]) (by simp) fun a e y => absurd h (w9 a _ e y).1
    exact ⟨w1, w2, w3, w4, a, b, c, w8, d, w10⟩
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
    obtain ⟨h2, h3, h1, h4⟩ := h
    have n0 := (w5 _ _ (h3 _ (.inl rfl))).1
    have num (a) : ((s.note (.settle a₀ msg ρ) r).tries a).number = (s.tries a).number ∧
        ((s.note (.settle a₀ msg ρ) r).tries a).plan = (s.tries a).plan := by
      by_cases e : a = a₀ <;> simp [Seen.note, e]
    have other {a} (e : a ≠ a₀) : (s.note (.settle a₀ msg ρ) r).tries a = s.tries a := update_of_ne e ..
    have same : ((s.note (.settle a₀ msg ρ) r).tries a₀) = { s.tries a₀ with known := ρ, chal := r.2 } := update_self ..
    refine ⟨w1, fun a => by rw [(num a).1]; exact w2 a, fun a a' => by rw [(num a).1, (num a').1]; exact w3 a a', fun a e => ?_,
      fun y a => by rw [(num a).1, (num a).2]; exact w5 y a, fun y a c e => ?_, fun y a e => ?_, fun a => ?_,
      fun a => by rw [(num a).1, (num a).2]; exact w9 a, w10⟩
    · rw [(num a).1] at e
      rw [other (by rintro rfl; exact n0 e)]; exact w4 a e
    · rw [other (by rintro rfl; exact (w6 y _ c e).1 h2)]; exact w6 y a c e
    · have : a ≠ a₀ := by rintro rfl; simpa [h3 _ (.inl rfl)] using (w7 y _ e).2.2 _ (.inl rfl)
      rw [Seen.All, other this]; exact w7 y a e
    · by_cases e : a = a₀
      · rw [e, same]; exact fun _ => ⟨h1, h4⟩
      · rw [other e]; exact w8 a
  | enter a₀ π =>
    obtain ⟨h1, h2, h3⟩ := h
    have other {a} (e : a ≠ a₀) : (s.note (.enter a₀ π) r).tries a = s.tries a := update_of_ne e ..
    have same : (s.note (.enter a₀ π) r).tries a₀ = { number := s.count, plan := π, own := r } :=
      update_self ..
    have hold (y) : (s.note (.enter a₀ π) r).hold y = if π.Names y then .held a₀ else s.hold y := rfl
    have old {a} (e : (s.tries a).number ≠ none) : a ≠ a₀ := by rintro rfl; exact e h1
    have chal {a} (e : (s.tries a).chal ≠ none) : a ≠ a₀ := by rintro rfl; exact e (by rw [w4 _ h1])
    refine ⟨h2, fun a n => ?_, fun a a' n => ?_, fun a => ?_, fun y a => ?_, fun y a c => ?_, fun y a => ?_, fun a => ?_,
      fun a y => ?_, w10⟩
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

/-- **Two sets of answers along a run, until the record is doomed.** -/
theorem value_le {Q : ℕ} {ans : Answers p τ} {ans' : Answers p τ'} {Rel : Seen p → τ → τ' → Prop} {Doom : Seen p → Prop}
    (stays : ∀ x s r, s.Wf ω Q → s.Allows ω Q x → Doom s → Doom (s.note x r))
    (step : ∀ x s t t', s.Wf ω Q → s.Allows ω Q x → Rel s t t' → ¬ Doom s →
      Coupled (fun r r' => Doom (s.note x r.1) ∨ r.1 = r'.1 ∧ Rel (s.note x r.1) r.2 r'.2) 1 0 (ans x s t) (ans' x s t'))
    {t : τ} {t' : τ'} (start : Rel {} t t') (D : Asker p α) {F : α × Seen p → ℝ≥0∞} (one : ∀ r, F r ≤ 1)
    (zero : ∀ a s, s.Wf ω Q → Doom s → F (a, s) = 0) : value ω Q ans t D F ≤ value ω Q ans' t' D F := by
  refine mean_le_until (Rel := fun u u' => u.1.Wf ω Q ∧ u.1 = u'.1 ∧ Rel u.1 u.2 u'.2) (Doom := fun u => u.1.Wf ω Q ∧ Doom u.1)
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
    (step : ∀ x s t t', s.Wf ω Q → s.Allows ω Q x → Rel s t t' →
      Coupled (fun r r' => r.1 = r'.1 ∧ Rel (s.note x r.1) r.2 r'.2) 1 0 (ans x s t) (ans' x s t'))
    {t : τ} {t' : τ'} (start : Rel {} t t') (D : Asker p α) {F : α × Seen p → ℝ≥0∞} (one : ∀ r, F r ≤ 1) :
    value ω Q ans t D F ≤ value ω Q ans' t' D F :=
  value_le (Doom := fun _ => False) (fun _ _ _ _ _ d => d)
    (fun x s t t' w h r _ => (step x s t t' w h r).mono (fun _ _ e => .inr e) le_rfl le_rfl) start D one fun _ _ _ d => d.elim

/-! ## Answers whose secrets lie in a store -/
variable {ι β μ : Type}
/-- Answers by code that keeps a state and calls a store. -/
def onStore (late : ι → Prop) (code : (x : Ask p) → Seen p → μ → Prog (Op ι β) Op.Ans (x.Shows × μ)) : Answers p (μ × (ι → PMF β)) :=
  fun x s u => (lawWith (store late) (code x s u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
theorem value_late (Q : ℕ) (late late' : ι → Prop) (code : (x : Ask p) → Seen p → μ → Prog (Op ι β) Op.Ans (x.Shows × μ))
    (u : μ × (ι → PMF β)) (D : Asker p α) (F : α × Seen p → ℝ≥0∞) :
    value ω Q (onStore late code) u D F = value ω Q (onStore late' code) u D F := by
  let k (x : Ask p) (s : Seen p × μ) : Prog (Op ι β) Op.Ans (x.Reply × Seen p × μ) :=
    if s.1.Allows ω Q x then (fun r => (some r.1, s.1.note x r.1, r.2)) <$> code x s.1 s.2 else pure (none, s)
  have e (l : ι → Prop) : value ω Q (onStore l code) u D F =
      mean (lawWith (store l) (D.serve k ({}, u.1)) u.2) fun r => F (r.1.1, r.1.2.1) := by
    rw [mean_lawWith_serve, value]
    have := lawWith_abs (h := ruled ω Q (onStore l code)) (h' := under (store l) k)
      (fun s : Seen p × μ × (ι → PMF β) => ((s.1, s.2.1), s.2.2)) (fun x s => by
        simp only [ruled, under, k]
        split_ifs
        · simp only [onStore, lawWith_map, PMF.map_comp, comp_def]
        · simp only [lawWith_pure, PMF.pure_map]) D ({}, u)
    rw [← this, mean_map]
  rw [e, e]
  exact store_late late late' _ (fun r : α × Seen p × μ => F (r.1, r.2.1)) _

/-! ## The answers, call by call -/
variable (g : Bytes → Out)
def chalOf (pk : PK) (msg : Bytes) (w : High) : Chal := Wrapped.chal g (muOf g pk msg) w
section
variable (key : Key) (entry : ℕ → Entry p) (s : Seen p) (V : Vault p)
theorem direct_nonce (n v v' U) : answer ω g key entry (.nonce n v v' U) s V =
    (newNonce v).map fun x => (arcOf x v' U, { V with nonces := update V.nonces n x }) := rfl
theorem direct_early (n v) : answer ω g key entry (.early n v) s V =
    (newNonce v).map fun x => ((), { V with nonces := update V.nonces n x }) := rfl
theorem direct_arc (n v U) : answer ω g key entry (.arc n v U) s V =
    if V.copies (s.holder n) = none then .pure (arcOf (s.draw V (s.holder n)).items.1 v U, V)
    else (Born.again ⟨(s.births n).first, some ⟨v, U, arcOf (s.draw V (s.holder n)).items.1 v U⟩⟩).map fun x =>
      (arcOf (s.draw V (s.holder n)).items.1 v U, { V with nonces := update V.nonces n x }) := rfl
theorem direct_block (b v) : answer ω g key entry (.block b v) s V =
    (newCore v).map fun x => ((), { V with cores := update V.cores b x }) := rfl
theorem direct_enter (a π) : answer ω g key entry (.enter a π) s V = entry s.count (s.start π) a π V := rfl
theorem direct_showNonce (n) : answer ω g key entry (.showNonce n) s V = .pure (V.nonces n, V) := rfl
theorem direct_showBlock (b) : answer ω g key entry (.showBlock b) s V = .pure (V.cores b, V) := rfl
theorem direct_spoil (a) : answer ω g key entry (.spoil a) s V = .pure (s.draw V a, V) := rfl
theorem direct_settle (a msg ν) : answer ω g key entry (.settle a msg ν) s V = .pure (((s.scene ω key.1.2 a ν).top (s.draw V a),
    chalOf g key.pub.pk msg ((s.scene ω key.1.2 a ν).top (s.draw V a))), V) := rfl
theorem direct_low (a b c) : answer ω g key entry (.low a b c) s V =
    (s.opened V a c ((s.scene ω key.1.2 a (s.tries a).known).low (s.draw V a) key.2 c)).map fun v => (onSlot b v, V) := rfl
theorem direct_resp (a c) : answer ω g key entry (.resp a c) s V = (s.opened V a c ((s.draw V a).resp key.2 c)).map (·, V) := rfl
/-- What a release shows of a draw. -/
def released (ω : Widths) (key : Key) (s : Seen p) (a : Name) (x : Draw p) : Option (Vec 5 ℤ) :=
  let κ := s.scene ω key.1.2 a (s.tries a).known; let c := (s.tries a).chal.getD 0
  if κ.Test ω key.pub.2 c (κ.view x key.2 c) then some x.release else none
theorem direct_release (a) : answer ω g key entry (.release a) s V = .pure (released ω key s a (s.draw V a), V) := rfl
end
theorem Seen.holder_eq {s : Seen p} {n a : Name} (h : s.hold (.nonce n) = .held a) : s.holder n = a := by simp [Seen.holder, h]
/-- The nonce of the attempt that holds it. -/
theorem Seen.Wf.holder {Q : ℕ} {s : Seen p} (w : s.Wf ω Q) {n a : Name} (h : s.hold (.nonce n) = .held a) :
    (s.tries a).number ≠ none ∧ (s.tries a).plan.nonce = n := by
  obtain ⟨e, e' | ⟨_, e'⟩⟩ := w.held _ _ h
  exacts [⟨e, (Item.nonce.inj e').symm⟩, nomatch e']

/-! ## The game as a value -/
/-- 1 if the verifier accepts, and else 0. -/
def accepted (pk : PK) (r : Bytes × Sig) : ℝ≥0∞ := LowerBounds.Exact.law (accepts (LowerBounds.Exact.fixedHash g) 55 pk r.1 r.2) True
/-- The win, up to the event of the record. -/
def wins (pk : PK) (r : (Bytes × Sig) × Seen p) : ℝ≥0∞ := accepted g pk r.1 * ind (r.1.1 ∉ r.2.signed)
theorem wins_le_one (pk : PK) (r : (Bytes × Sig) × Seen p) : wins g pk r ≤ 1 := mul_le_one' (PMF.coe_le_one _ _) (ind_le_one _)
theorem law_serve {Q' σ : Type} {R' : Q' → Type} (H : (x : Q') → σ → PMF (R' x × σ)) (c : Prog Q' R' α) (s : σ) :
    LowerBounds.Exact.law (c.serve (fun x s => sample (H x s)) s) = lawWith H c s := by
  induction c generalizing s with
  | ret a => exact Gyre.Online.law_pure _
  | draw l k ih => exact (Gyre.Online.law_bind (sample l) _).trans (by rw [Gyre.Online.law_sample]; exact congrArg _ (funext fun b => ih b s))
  | ask x k ih =>
    exact (Gyre.Online.law_bind (sample (H x s)) _).trans (by rw [Gyre.Online.law_sample]; exact congrArg _ (funext fun r => ih r.1 r.2))
theorem play_eq (expandA : Rho → Mat) (Q : ℕ) (A : Adversary p) (key : Key) (entry : ℕ → Entry p) (E : Seen p → Prop) :
    LowerBounds.Exact.law (play ω g expandA Q A key entry E) True =
      value ω Q (answer ω g key entry) {} (A key.pub) fun r => wins g key.pub.pk r * ind (E r.2) := by
  have e : play ω g expandA Q A key entry E = ((A key.pub).serve (fun x s => sample (ruled ω Q (answer ω g key entry) x s)) ({}, {}) >>=
      fun r => accepts (LowerBounds.Exact.fixedHash g) 55 key.pub.pk r.1.1 r.1.2 >>= fun b => pure (b ∧ r.1.1 ∉ r.2.1.signed ∧ E r.2.1) :
      Prog Empty (fun _ => Unit) Prop) := rfl
  rw [e, Gyre.Online.law_bind, law_serve, value, ← mean_ind_true, mean_bind]
  congr 1
  funext ⟨⟨msg, σ⟩, s, V⟩
  simp only [Gyre.Online.law_bind, Gyre.Online.law_pure, mean_bind, mean_pure, wins, accepted, ← mean_ind_true, ind_and, mean_mul_const,
    mul_assoc]
end NunatakCores.Plain
