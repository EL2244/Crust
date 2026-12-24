import MoulinMajority.Counted.KeyOnly
import MoulinMajority.Counted.Proof.Forgery.EndUp
import MoulinMajority.Counted.Proof.KeyOnly.Up
open Cost MoulinMajority.Counted.Forgery MoulinMajority.Counted.Forgery.Close MoulinMajority.Counted.Programs
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.KeyOnly
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Common (Nothing)
open MoulinMajority.Counted (Prices price Given)
open MoulinMajority.Counted.Forgery.Close (costed More upView upHeld up_holds up_later)
variable {G : Setup}

def Part (c : ℕ → ℕ → ℕ) : Prop := Given fun G k x E => ∀ κ < G.maxKeys, ∃ M, ∀ y (A : Forgery.Adversary G Win), let E := { E y with toll := toll y }
  Forgery.Brief x A → Fast x y E (c 2) A M Instance (fun _ : Bytes => Out) (Bytes × Sig) true ∧
    KeyOnly.nma (KeyOnly.forger G.caps (caller k κ A)) ≤ KeyOnly.nma (runs E A M _ _ _) + 4 * x.ε * spent x y (c 2) G
def Covered (c : ℕ → ℕ) (size : ℕ) (P : UpPrices) (p : Prices4) : Prop := let low := (p.on hashed).up
  Programs.Covers true c size ((((P.seat low).plus (P.start low)).plus (P.last low)).add (2 ^ 28) 2)
    ((P.seat low).add (2 ^ 16) 0) ((P.move low).add 134 0) P.square ∧ 2 ≤ c 3 ∧ 11 * 2 ^ 40 + 4 ≤ c 4 ∧ 11 * 2 ^ 40 ≤ c 5 ∧ 4 ≤ c 6
instance {c size P p} : Decidable (Covered c size P p) := by unfold Covered; infer_instance
theorem ko_total {n s a l u f q M B π T β : ℕ} (hu : u ≤ 2 ^ 26) (hb : β ≤ π)
    (h : s + a + l + 2 ^ 28 + 2 * π + B + n * (s + 2 ^ 16 + 0 * π) + M * (f + 134 + 0 * π + q + B) ≤ T) :
    (n + 1) * s + a + (u + 300) + 12 + 1 + 100 + 8 + (2 ^ 20 + 2 ^ 16 * n) + M * (f + q + 21 + 100 + 13 + B) +
      (l + (u + 6) + 12 + 6 + B + (2 * β + 2 ^ 16)) ≤ T := by
  rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.mul_add n, Nat.add_right_comm f] at h
  rw [Nat.add_mul, Nat.one_mul, show f + q + 21 + 100 + 13 = f + q + 134 from rfl]
  generalize n * s = r at *
  generalize M * (f + q + 134 + B) = w at *
  omega
theorem size_instance (i : Instance) : (code i).size ≤ 2 ^ 20 := by
  have a := Small.out i.1.1; have b := size_matVec' (i.1.2, i.2)
  have c := Key.size_both i.1 i.2; have d := Key.size_both i.1.1 i.1.2; have e := Key.size_both i.1.2 i.2
  change (code (i.1, i.2)).size ≤ _
  change (code (i.1.1, i.1.2)).size = _ at d
  change (code i.1).size = _ at d
  omega
theorem nma_near {D D' : Instance → P (Bytes × Sig)} {ε : NNReal} {T : ℕ}
    (h : ∀ i, (code i).size ≤ 2 ^ 20 → Cost.Close (2 ^ 14) (ε * T) (D i) (D' i)) : KeyOnly.nma D ≤ KeyOnly.nma D' + 4 * ε * T := by
  have p : (0 : ℝ) ≤ ε * T := by positivity
  have e : KeyOnly.nma D ≤ KeyOnly.nma D' + ε * T :=
    Close.Pr' (ρ := 2 ^ 14) (Part.close_draw _ fun a => Part.close_draw _ fun s => (h _ (size_instance _)).bind' _) (by norm_num)
      (slack_le' ε (le_refl T)) p
  linarith
instance : Inj Sig := ⟨fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by simpa using Inj.out (α := Bytes × Vec 5 Fq × Vec 6 Bool) e⟩
section
variable {c : ℕ → ℕ → ℕ} (P : UpPrices) {s₁ s₂ s₃ s₄ s₅ s₆ s₇ : ℕ} {p : Prices4}
  (W : ∀ G (k : Kit G), WireTwo k s₁ P.square P.wireSeat P.wire P.wire') (V : ∀ G (k : Kit G), VaultCert k true s₂ P.vault)
  (A : ∀ G (k : Kit G), RelayCert k s₃ P.relay P.relayStart P.relaySeat) (S : ∀ G (k : Kit G), SimCert k s₄ P.sim P.simEnd)
  (B : ∀ G (k : Kit G), OneCert k s₅ P.one P.oneEnd) (C : ∀ G (k : Kit G), CoreCert k s₆ P.inner P.innerEnd)
  (O : ∀ G (k : Kit G), OraRoutes k P.ora) (F : ∀ G (k : Kit G), EvenRoutes k P.whole P.head)
include W V A S B C O F
theorem forger_of (K : ∀ G (k : Kit G), HandCert k s₇ p (2 ^ 26))
    (cov : Covered (c 2) (s₁ + 3 * (s₂ + s₃ + s₄ + s₅ + s₆ + s₇) + 2 ^ 25) P p) (ans : More sisNums (c 2)) : Part c := by
  intro G k D x ok e' s cap home t len κ hκ
  have h := meets ok e' s cap home t len
  obtain ⟨Y, size, U⟩ := up_chain k P (W G k) (V G k) (A G k) (S G k) (B G k) (C G k) (O G k) (F G k) (M := x.M) (by omega) hκ
  obtain ⟨M₇, z₇, K⟩ := K G k
  obtain ⟨a, sa, plain, R⟩ := sis_ans
  have n₇ : 2 ^ 22 * (x.M + 2) < 2 ^ 290 := by omega
  obtain ⟨b, eb⟩ : ∃ b, (2 ^ 19 * (x.M + 2) + 1).size = b := ⟨_, rfl⟩
  have hb := Forgery.wide (M := x.M) (by omega)
  have hr := room_ge (x := x) cov.2.2.1 cov.2.2.2.1
  rw [eb] at hb hr
  obtain ⟨Z, eZ⟩ : ∃ Z, Z = Programs.below Y (M₇.limited' (2 ^ 22 * (x.M + 2)) no_ask.code) := ⟨_, rfl⟩
  refine ⟨wrapped Z .id seenC a, fun y 𝒜 => ?_⟩
  intro E h𝒜
  have both : Fast x y E (c 2) 𝒜 (wrapped Z .id seenC a) ((Shared.Gauss.Key × Mat) × Vec 6 Fq) (fun _ : Bytes => Out) (Bytes × Sig) true ∧
      ∀ i, (code i).size ≤ 2 ^ 20 + 2 ^ 16 * G.n → Cost.Close (2 ^ 14) (x.ε * (spent x y (c 2) G : ℕ))
        ((koFlat k x.M κ).run 𝒜 i) (runs E 𝒜 (wrapped Z .id seenC a) _ _ _ i) := by
    have L : Lends E G k (bits x) (price x y) := lends y h _
    have own := cov.1.own G x y
    obtain ⟨φ, eφ⟩ : ∃ φ, hashed.at (price x y) (far (bits x) y.g) (near y.g) = φ := ⟨_, rfl⟩
    have fφ : far (bits x) y.g ≤ φ.ora := by simp [← eφ, hashed, Lins.at, Lin.at]
    obtain ⟨u, eu⟩ : ∃ n, n = 2 ^ 26 := ⟨_, rfl⟩
    have bp : bits x ≤ price x y := by simp only [price]; omega
    obtain ⟨R₆, U, d₆, U₂⟩ := U E (bits x) (price x y) x.ε (gauss_of y h _) y.g (far (bits x) y.g) (near y.g) le_rfl le_rfl
      (p.on hashed).up (u + 6)
    obtain ⟨R₇, K, d₇, K₂⟩ := K E (bits x) (price x y) x.ε (fun _ => gauss_of y h _) φ _ 0 n₇
    simp only [Lin.add_at, Lin.plus_at, Price.on_at, show other true y = near y.g from rfl, eφ] at own
    simp only [Lins.up_at, Prices4.on_at, eφ, eb] at U U₂ d₆
    rw [← eu] at K
    simp only [← eu] at K₂
    have e₁ : joint upOf nil = sisOf := by funext z; rcases z with _ | z; exacts [rfl, z.elim]
    have low {R₆ R₇ i i' f st o} (U : Upper E x.ε (bits x) Y (upChain k x.M κ)
        (ontoPort _ (askPort (bits x) (p.at (price x y) φ).up) 64 upAt upOf) R₆ (sized (bits x)) i (claimed (bits x))
          f st o (u + 6))
        (K : CertTo' E x.ε M₇ Reduction.Ask.isOra (2 ^ 22 * (x.M + 2)) (handing G.caps) (askPort (bits x) (p.at (price x y) φ))
          (atop _ (hashTo (big (bits x)) φ.ora)) R₇ i (claimed (bits x)) i' (sized (2 * bits x + 2 ^ 16)) u
          (fun _ => u + 0) fun _ => 0) :
        Upper E x.ε (bits x) Z (koChain k x.M κ) (ontoPort _ (hashTo (big (bits x)) φ.ora) 64 sisAt sisOf) (twice' R₆ (counting' (2 ^ 22 * (x.M + 2)) R₇))
          (sized (bits x)) i' (sized (2 * bits x + 2 ^ 16)) (f + 21) (st + (u + 300) + 12) (o + 12) 0 :=
      eZ ▸ (U.below (Programs.counted (U := askPort (bits x) (p.at (price x y) φ).up) (d := noAsk)
        (fee := (askPort (bits x) (p.at (price x y) φ)).fee) K n₇ (no_ask.spec _ _ _) fun z => le_trans (by omega) (ask_up _ _ z))
        port_tagged (by omega)).at (by rw [← e₁]; rfl)
    have a₇ := size_cap (M := M₇) n₇ ((Sized.out (c := no_ask.code)).trans (by norm_num))
    have a₈ := size_below Y (M₇.limited' (2 ^ 22 * (x.M + 2)) no_ask.code)
    have a₉ := text_form hb.2
    have a₁₀ := size_seen
    refine costed (low U K) (L := koChain k x.M κ) (e := sisAt) (n := sisOf) (pre := id) (c := c 2) (c' := sisNums)
      (x := x) (y := y) (below := true) (p := .id) (m := 1) (b := b) (view := Forgery.seen) (v := seenC) (m' := 100) (φ := upForm b)
      (Φ := stock b) (d := 3) (T := spent x y (c 2) G)
      (ans := fun s => upAns (fun y => call (R := Two (fun _ : Bytes => Out) (Two UpV Nothing)) (.inl y)) s.1.1.1.1.2.2 (rhoOf s.1.2.2.2.1) s.1.2.2.1 s.2.2.set)
      (lands_hash fun w hw => (hash_far w hw).trans fφ) sisAt_inj (koAt_law _ (bits x) (price x y)) (fun a ha => ⟨rfl, ha.trans (bits_ge x)⟩) (bits_ge x)
      (fun i hi => ⟨_, 1, rfl, rfl, le_rfl⟩) (fun _ _ t _ => run_seen _ t) ?_ ?_ plain (fun _ _ => rfl) hr ans
      (le_trans (by rw [eZ]; simp only [Code.size]; omega) cov.1.1) cov.1.2.1 cov.1.2.2.1 cov.2.1 cov.2.2.2.2 (ko_total eu.le bp own) h𝒜
    · rintro j s t ⟨_, _, -, h₆, h₇⟩
      obtain ⟨⟨i, hi, h₁, h₂⟩, h₃⟩ := d₆ _ _ _ h₆
      exact R G _ y b _ _ _ _ _ hb.1 hb.2 ⟨_, _, _, _, _, _, h₁, h₂, d₇ _ _ _ _ h₇.2.2, by rw [← h₃]; rfl⟩
    rintro j s t ⟨j₆, j₇, ej, h₆, h₇⟩
    obtain ⟨⟨i, hi, h₁, h₂⟩, -⟩ := d₆ _ _ _ h₆
    have h₃ := d₇ _ _ _ _ h₇.2.2
    have H := up_holds (u := t.fst.snd.snd.fst) h₁.1 h₂.1 h₃.1 (by omega)
    obtain ⟨R', U', r'⟩ := U₂ (names (shelfOf t.fst)) (streams (shelfOf t.fst))
    refine ⟨H.1, H.2, stock_lt hb.2 cov.2.2.1 cov.2.2.2.1 hi h₇.1 h₁.1 h₂.1 h₃.1, _, j, _, _, _, _, _, _, _,
      low U' ((K₂ (cells t.snd.snd)).void never), ⟨j₆, j₇, ej, (r' _ _ _).2 ⟨h₆, .refl .., .refl ..⟩, h₇.1, h₇.2.1, h₇.2.2, .refl ..⟩, ?_⟩
    rintro j' s' t' ⟨_, _, -, g₆, g₇⟩
    obtain ⟨g₆, s₁, s₂⟩ := (r' _ _ _).1 g₆
    obtain ⟨⟨i', -, g₁, g₂⟩, -⟩ := d₆ _ _ _ g₆
    exact up_later h₁.1 h₂.1 h₃.1 g₁.1 g₂.1 (d₇ _ _ _ _ g₇.2.2.1).1 s₁ s₂ g₇.2.2.2 (by omega)
  refine ⟨both.1, ?_⟩
  exact nma_near fun i hi =>
    ((Close.of_same' (ε := 0) (ko_same ok κ h𝒜.1 i)).trans' (both.2 i (hi.trans (Nat.le_add_right ..)))).mono' (by simp)
end
end MoulinMajority.Counted.KeyOnly
