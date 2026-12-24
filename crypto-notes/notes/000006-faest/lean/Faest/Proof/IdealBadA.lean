import Faest.Proof.IdealCore
/-! Potentials, facts about one call, and resampling of the hidden keys. -/
namespace Faest.Ideal.BadP
open Prog hiding pure bind
variable {κ : Nat} {S : Sig} {α σ : Type} {H : Handler S (ChalSig κ) σ} {I : σ → Prop} {wrong isCall : S.Q → Bool}
  {ν b n p qs : Nat} {s : σ} {D : Draw} {ρ : Rat}

theorem pot3 {S : Sig} {τ : Type} {h : Handler S Sig.empty τ} {w c1 c2 : S.Q → Bool} {J : τ → Nat → Nat → Prop}
    {Φ : τ → Nat → Nat → Rat} {f : τ → Rat}
    (hJ : ∀ q s a b, J s a b → w q = false → (c1 q → 1 ≤ a) → (c2 q → 1 ≤ b) →
      All (fun r => J r.2 (if c1 q then a - 1 else a) (if c2 q then b - 1 else b)) (h q s))
    (hΦ : ∀ q s a b, J s a b → w q = false → (c1 q → 1 ≤ a) → (c2 q → 1 ≤ b) →
      (h q s).expect (fun r => Φ r.2 (if c1 q then a - 1 else a) (if c2 q then b - 1 else b)) ≤ Φ s a b)
    (hf : ∀ s a b, J s a b → f s ≤ Φ s a b) {B : Prog S α} {a b s} (h0 : B.AtMost w 0) (h1 : B.AtMost c1 a)
    (h2 : B.AtMost c2 b) (hs : J s a b) : (B.simulate h s).expect (fun r => f r.2) ≤ Φ s a b := by
  induction B generalizing s a b with
  | pure x => exact hf s a b hs
  | unif j k ih => simp only [simulate_unif, expect_unif]; exact avg_le fun i => ih i (h0 i) (h1 i) (h2 i) hs
  | query q k ih =>
    have h0 := atMost_query.1 h0
    have h1 := atMost_query.1 h1
    have h2 := atMost_query.1 h2
    have hw : w q = false := by
      cases e : w q
      · rfl
      · exact absurd (h0.1 e) (by omega)
    simp only [simulate_query, expect_bind]
    refine Rat.le_trans (expect_mono_on (hJ q s a b hs hw h1.1 h2.1) fun r hr =>
      ih r.1 (by simpa [hw] using h0.2 r.1) (h1.2 r.1) (h2.2 r.1) hr) (hΦ q s a b hs hw h1.1 h2.1)

def len (cs : List (Chal κ)) : Nat := (cs.flatMap (·.ins)).length
def Even (cs : List (Chal κ)) : Prop := ∀ c ∈ cs, c.outs.length = c.ins.length

theorem len_cons (c : Chal κ) (cs) : len (c :: cs) = c.ins.length + len cs := by simp [len]
theorem len_append (a cs : List (Chal κ)) : len (a ++ cs) = len a + len cs := by simp [len]

abbrev big (n : Nat) : (ChalSig κ).Q → Bool := fun c => !(decide c.2.Nodup && decide (c.2.length ≤ n))

theorem log_even (hD : DrawOK D) {β : Type} {P : Prog (ChalSig κ) β} (h : P.AtMost (big n) 0) {cs} (hc : Even cs) :
    All (fun r => Even r.2) (P.simulate (logged D) cs) := by
  induction P generalizing cs with
  | pure x => exact hc
  | unif j k ih => exact fun i => ih i (h i) hc
  | query q k ih =>
    have h := atMost_query.1 h
    have hw : big n q = false := by
      cases e : big n q
      · rfl
      · exact absurd (h.1 e) (by omega)
    have hn : q.2.Nodup := by simp [big] at hw; exact hw.1
    simp only [simulate_query, logged, bind_assoc', pure_bind']
    refine (hD q.2 hn).1.bind fun ys hy => ih ys (by simpa [hw] using h.2 ys) ?_
    intro c hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hy
    · exact hc c hm

theorem log_pot (hD : DrawOK D) {ψ : List (Chal κ) → Rat}
    (hψ : ∀ cs k xs, Even cs → xs.Nodup → (D xs).expect (fun ys => ψ (⟨k, xs, ys⟩ :: cs)) ≤ ψ cs)
    {β : Type} {P : Prog (ChalSig κ) β} (h : P.AtMost (big n) 0) :
    (P.simulate (logged D) []).expect (fun r => ψ r.2) ≤ ψ [] := by
  refine pot3 (h := logged D) (w := big n) (c1 := fun _ => false) (c2 := fun _ => false) (J := fun cs _ _ => Even cs)
    (Φ := fun cs _ _ => ψ cs) (a := 0) (b := 0) ?_ ?_ (fun _ _ _ _ => Rat.le_refl) h (atMost_false _ _)
    (atMost_false _ _) (fun _ h => nomatch h)
  · intro q cs _ _ hc hw _ _
    have := log_even (n := n) hD (P := ask q) (by have := atMost_ask (p := big n) q; simpa [hw] using this) hc
    rwa [show (ask (S := ChalSig κ) q).simulate (logged D) cs = logged D q cs from simulate_ask _ _ _] at this
  · intro q cs _ _ hc hw _ _
    have hn : q.2.Nodup := by simp [big] at hw; exact hw.1
    simp only [logged, expect_bind, expect_pure]
    exact hψ cs q.1 q.2 hc hn

theorem mOut_cons (c : Chal κ) (cs y) : (mOut (c :: cs) y : Rat) = ind (y ∈ c.outs) + mOut cs y := by
  simp only [mOut, List.countP_cons]
  by_cases h : y ∈ c.outs
  · simp [h, ind_true, Rat.add_comm]
  · simp [h, ind_false]
theorem mIn_cons (c : Chal κ) (cs y) : (mIn (c :: cs) y : Rat) = ind (y ∈ c.ins) + mIn cs y := by
  simp only [mIn, List.countP_cons]
  by_cases h : y ∈ c.ins
  · simp [h, ind_true, Rat.add_comm]
  · simp [h, ind_false]
theorem mOut_eq (cs : List (Chal κ)) (y) : (mOut cs y : Rat) = lsum cs fun c => ind (y ∈ c.outs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [mOut_cons, ih]; rfl
theorem mIn_eq (cs : List (Chal κ)) (y) : (mIn cs y : Rat) = lsum cs fun c => ind (y ∈ c.ins) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [mIn_cons, ih]; rfl

theorem mIn_le {cs : List (Chal κ)} (h : (cs.flatMap (·.ins)).Nodup) (x) :
    (mIn cs x : Rat) ≤ ind (x ∈ cs.flatMap (·.ins)) := by
  induction cs with
  | nil => exact ind_nonneg _
  | cons c cs ih =>
    rw [List.flatMap_cons] at h ⊢
    have h := List.nodup_append.1 h
    have ih := ih h.2.1
    rw [mIn_cons]
    by_cases hx : x ∈ c.ins
    · rw [ind_false (fun hm => h.2.2 x hx x hm rfl)] at ih
      rw [ind_true hx, ind_true (List.mem_append_left _ hx)]; grind
    · rw [ind_false hx, Rat.zero_add]
      exact Rat.le_trans ih (ind_mono (List.mem_append_right _))

variable (hD : DrawOK D) (h : Sized H I wrong isCall ν b n) {q : S.Q} (hw : wrong q = false) (hs : I s)
include hD h hw hs

theorem call_all : All (fun r => (I r.1.2 ∧ (r.2.flatMap (·.ins)).Nodup ∧
    r.2.length ≤ (if isCall q then ν else 0) ∧ len r.2 ≤ b) ∧ Even r.2) (call H D q s) :=
  (h.all D q s hw hs).and (log_even hD (h.small q s hw hs) (fun _ h => nomatch h))

theorem call_out (y : Block) : (call H D q s).expect (fun r => (mOut r.2 y : Rat)) ≤ b / 2 ^ 128 := by
  have h1 := log_pot (κ := κ) hD (ψ := fun cs => mOut cs y - len cs / 2 ^ 128) (fun cs k xs _ hn => by
    have := (hD xs hn).2 y
    have e : ∀ ys, (mOut (⟨k, xs, ys⟩ :: cs) y : Rat) - len (⟨k, xs, ys⟩ :: cs) / 2 ^ 128 =
        ind (y ∈ ys) + (mOut cs y - len cs / 2 ^ 128 - xs.length / 2 ^ 128) := fun ys => by
      rw [mOut_cons, len_cons]; push_cast; grind
    simp only [e, expect_add, expect_const]; grind) (h.small q s hw hs)
  have h2 : (call H D q s).expect (fun r => (mOut r.2 y : Rat)) ≤
      (call H D q s).expect (fun r => (mOut r.2 y - len r.2 / 2 ^ 128) + b / 2 ^ 128) :=
    expect_mono_on (call_all hD h hw hs) fun r hr => by
      have : (len r.2 : Rat) ≤ b := Rat.natCast_le_natCast.2 hr.1.2.2.2
      grind
  rw [expect_add, expect_const] at h2
  have : (mOut ([] : List (Chal κ)) y : Rat) - len ([] : List (Chal κ)) / 2 ^ 128 = 0 := by
    simp [mOut, len]; grind
  unfold call at *; grind

theorem call_in (hρ : Spread H D I wrong ρ) (x : Block) : (call H D q s).expect (fun r => (mIn r.2 x : Rat)) ≤ ρ :=
  Rat.le_trans (expect_mono_on (call_all hD h hw hs) fun _ hr => mIn_le hr.1.2.1 x) (hρ q s hw hs x)

omit hD h hw hs

theorem frame (B : Prog (S.cipher κ 128) α) (s t a cs) (f) :
    (B.simulate (world H D) (s, t, a ++ cs)).expect f =
      (B.simulate (world H D) (s, t, a)).expect fun r => f (r.1, r.2.1, r.2.2.1, r.2.2.2 ++ cs) := by
  induction B generalizing s t a with
  | pure x => rfl
  | unif j k ih => simp only [simulate_unif, expect_unif]; exact avg_congr fun i => ih i s t a
  | query q k ih =>
    cases q with
    | inl q =>
      simp only [simulate_query, world, expect_bind, expect_pure, ← List.append_assoc]
      congr 1; funext r; exact ih _ _ _ _
    | inr c =>
      simp only [simulate_query, world, expect_bind, expect_pure]
      congr 1; funext r; exact ih _ _ _ _

theorem resample (h : Sized H I wrong isCall ν b n) (hk : Hidden H D I wrong b)
    {g : Tab κ 128 → List Block → List Block → BitVec κ → Rat} (hg : ∀ t a o k, 0 ≤ g t a o k)
    {B : Prog (S.cipher κ 128) α} (hB : B.Asks wrong 0) {s} (hs : I s) (t) :
    (B.simulate (world H D) (s, t, [])).expect (fun r => lsum r.2.2.2 fun c => g r.2.2.1 c.ins c.outs c.k) ≤
      (B.simulate (world H D) (s, t, [])).expect fun r => lsum r.2.2.2 fun c => avg (g r.2.2.1 c.ins c.outs) := by
  induction B generalizing s t with
  | pure x => exact Rat.le_refl
  | unif j k ih => simp only [simulate_unif, expect_unif]; exact avg_mono fun i => ih i (hB i) hs t
  | query q k ih =>
    have hB := atMost_query.1 hB
    cases q with
    | inr c =>
      simp only [simulate_query, world, expect_bind, expect_pure]
      exact expect_mono _ fun r => ih r.1 (hB.2 r.1) hs _
    | inl q =>
      have hw : wrong q = false := by
        cases e : wrong q
        · rfl
        · exact absurd (hB.1 e) (by omega)
      simp only [simulate_query, world, expect_bind, expect_pure, List.append_nil]
      have fr (r : (S.R q × σ) × List (Chal κ)) (G : Tab κ 128 → Chal κ → Rat) :
          ((k r.1.1).simulate (world H D) (r.1.2, t, r.2)).expect (fun r => lsum r.2.2.2 (G r.2.2.1)) =
          ((k r.1.1).simulate (world H D) (r.1.2, t, [])).expect (fun r => lsum r.2.2.2 (G r.2.2.1)) +
            lsum r.2 fun c => ((k r.1.1).simulate (world H D) (r.1.2, t, [])).expect fun r => G r.2.2.1 c := by
        have := frame (H := H) (D := D) (k r.1.1) r.1.2 t [] r.2 fun r => lsum r.2.2.2 (G r.2.2.1)
        rw [List.nil_append] at this
        rw [this]; simp only [lsum_append, expect_add]; rw [expect_lsum]
      have e1 := fun r => fr r fun t c => g t c.ins c.outs c.k
      have e2 := fun r => fr r fun t c => avg (g t c.ins c.outs)
      simp only [e1, e2, expect_add]
      have h1 := expect_mono_on (h.all D q s hw hs) fun r hr =>
        ih r.1.1 (by have := hB.2 r.1.1; simp only [Sum.elim_inl, hw] at this; exact this) hr.1 t
      have h2 := hk.key q s hw hs (fun r a o k' => ((k r.1).simulate (world H D) (r.2, t, [])).expect
        fun x => g x.2.2.1 a o k') fun _ _ _ _ => expect_nonneg _ fun _ => hg _ _ _ _
      simp only [← expect_avg_comm] at h2
      grind

end Faest.Ideal.BadP
