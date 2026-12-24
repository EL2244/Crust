import MoulinHelped.Counted.Kept.Proof.Claims
import MoulinHelped.Counted.Kept.Proof.Stub
import MoulinHelped.Counted.Proof.Forgery.EndUp
open Cost MoulinHelped.Counted.Forgery MoulinHelped.Counted.Forgery.Close MoulinHelped.Counted.Programs
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Kept
open Classical Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs
open Cost.Data (code)
open Common (Nothing)
open Moulin.Proof.Box (X)
open MoulinHelped.Counted (Prices price)
open MoulinHelped.Counted.Forgery.Close (More upView upHeld up_holds up_later)
open MoulinHelped.Counted.Forgery (UpCovered up_total seen seenC stock run_seen size_seen wide text_form stock_lt room_ge own_far hash_far upForm cells far near Fast spent shelfOf hashTo)
variable {G : Setup}

section
variable {c : ℕ → ℕ → ℕ} (P : UpPrices) {s₁ s₂ s₃ s₄ s₅ s₆ s₇ : ℕ} {p : Prices4} {e : Price}
  (W : ∀ G (k : Kit G), WireTwo k s₁ P.square P.wireSeat P.wire P.wire') (V : ∀ G (k : Kit G), VaultCert k true s₂ P.vault)
  (A : ∀ G (k : Kit G), RelayCert k s₃ P.relay P.relayStart P.relaySeat) (S : ∀ G (k : Kit G), SimCert k s₄ P.sim P.simEnd)
  (B : ∀ G (k : Kit G), OneCert k s₅ P.one P.oneEnd) (C : ∀ G (k : Kit G), CoreOfCert k s₆ P.inner P.innerEnd)
  (O : ∀ G (k : Kit G), OraRoutes k P.ora) (F : ∀ G (k : Kit G), EvenRoutes k P.whole P.head)
include W V A S B C O F
theorem key_of (K : ∀ G (k : Kit G), KeyCert k s₇ p e)
    (cov : UpCovered (c 1) (s₁ + 3 * (s₂ + s₃ + s₄ + s₅ + s₆ + s₇) + 2 ^ 25) P p e) (ans : More keyNums (c 1))
    (rows : Wider keyRows (c 1)) : Key c := by
  intro G k D x ok e' s cap home t len κ hκ
  have h := meets ok e' s cap home t len
  obtain ⟨Y, size, U⟩ := up_chain k P (W G k) (V G k) (A G k) (S G k) (B G k) (C G k) (O G k) (F G k) (M := x.M) (by omega) hκ
  obtain ⟨M₇, z₇, K⟩ := K G k
  obtain ⟨N, sN, sa, plain, R⟩ := key_links
  have n₇ : 2 ^ 22 * (x.M + 2) < 2 ^ 290 := by omega
  obtain ⟨b, eb⟩ : ∃ b, (2 ^ 19 * (x.M + 2) + 1).size = b := ⟨_, rfl⟩
  have hb := Forgery.wide (M := x.M) (by omega)
  have hr := room_ge (x := x) cov.2.2.1 cov.2.2.2.1
  rw [eb] at hb hr
  obtain ⟨Z, eZ⟩ : ∃ Z, Z = Programs.below Y (M₇.limited' (2 ^ 22 * (x.M + 2)) no_ask.code) := ⟨_, rfl⟩
  refine ⟨wrapped Z .id seenC keyCode, fun y 𝒜 => ?_⟩
  intro E h𝒜
  have both : (Fast x y E (c 1) 𝒜 (wrapped Z .id seenC keyCode) (Mat × Vec 6 Fq) Nothing Bool false ∧
      Linked x y E (c 1) 𝒜 (wrapped Z .id seenC keyCode) (Mat × Vec 6 Fq) Nothing Bool false) ∧
      ∀ i, (code i).size ≤ 2 ^ 20 + 2 ^ 16 * G.n → _root_.Cost.Close (2 ^ 14) (x.ε * (spent x y (c 1) G : ℕ))
        ((keyFlat k x.M κ).run 𝒜 i) (runs E 𝒜 (wrapped Z .id seenC keyCode) _ _ _ i) := by
    have L : Lends E G k (bits x) (price x y) := lends y h _
    have own := cov.1.own G x y
    obtain ⟨φ, eφ⟩ : ∃ φ, hashed.at (price x y) (far (bits x) y.g) (near y.g) = φ := ⟨_, rfl⟩
    have fφ : far (bits x) y.g ≤ φ.ora := by simp [← eφ, hashed, Lins.at, Lin.at]
    obtain ⟨u, eu⟩ : ∃ n, e.at (price x y) φ = n := ⟨_, rfl⟩
    obtain ⟨R₆, U, d₆, U₂⟩ := U E (bits x) (price x y) x.ε (gauss_of y h _) y.g (far (bits x) y.g) (near y.g) le_rfl le_rfl
      (p.on hashed).up (u + 6)
    obtain ⟨R₇, K, d₇, K₂⟩ := K E (bits x) (price x y) x.ε (fun _ => gauss_of y h _) φ _ 0 n₇
      fun w hw => (own_far w hw).trans fφ
    simp only [Lin.add_at, Lin.plus_at, Price.on_at, show other true y = near y.g from rfl, eφ, eu] at own
    simp only [Lins.up_at, Prices4.on_at, eφ, eb] at U U₂ d₆
    simp only [eu] at K K₂
    have e₁ : joint upOf (fun _ : Bytes => outOf) = keyRead := by funext z; cases z <;> rfl
    have low {R₆ R₇ i i' f st o} (U : Upper E x.ε (bits x) Y (Forgery.upChain k x.M κ)
        (ontoPort _ (askPort (bits x) (p.at (price x y) φ).up) 64 upAt upOf) R₆ (sized (bits x)) i (claimed (bits x))
          f st o (u + 6))
        (K : CertTo' E x.ε M₇ MoulinMajority.Reduction.Ask.isOra (2 ^ 22 * (x.M + 2)) (MoulinMajority.Reduction.toMLWE G.caps) (askPort (bits x) (p.at (price x y) φ))
          (ontoPort _ nothing 0 hAt fun _ => outOf) R₇ i (claimed (bits x)) i' (sized 2) u (fun _ => u + 0) fun _ => 0) :
        Upper E x.ε (bits x) Z (keyChain k x.M κ) (ontoPort _ nothing 0 Forgery.keyAt keyRead) (twice' R₆ (counting' (2 ^ 22 * (x.M + 2)) R₇))
          (sized (bits x)) i' (sized 2) (f + 21) (st + (u + 300) + 12) (o + 12) 0 :=
      eZ ▸ (U.below (Programs.counted (U := askPort (bits x) (p.at (price x y) φ).up) (d := noAsk)
        (fee := (askPort (bits x) (p.at (price x y) φ)).fee) K n₇ (no_ask.spec _ _ _) fun z => le_trans (by omega) (ask_up _ _ z))
        port_tagged (by omega)).at (by rw [← e₁]; rfl)
    have a₇ := size_cap (M := M₇) n₇ ((Sized.out (c := no_ask.code)).trans (by norm_num))
    have a₈ := size_below Y (M₇.limited' (2 ^ 22 * (x.M + 2)) no_ask.code)
    have a₉ := text_form hb.2
    have a₁₀ := size_seen
    refine linked (low U K) (L := keyChain k x.M κ) (e := Forgery.keyAt) (n := keyRead) (pre := id) (c := c 1) (c' := keyNums)
      (x := x) (y := y) (below := false) (p := .id) (m := 1) (b := b) (view := Forgery.seen) (v := seenC) (m' := 100) (φ := upForm b)
      (Φ := stock b) (d := 3) (K := N)
      (ans := fun s => upAns (fun y => call (R := Two Nothing (Two UpV fun _ : Bytes => Out)) (.inr (.inr y))) s.1.1.1.1.2.2 (rhoOf s.1.2.2.2.1) s.1.2.2.1 s.2.2.set)
      (fun | .inl z, _, _ => z.elim | .inr _, _, hc => ⟨hc, fun _ _ => id, le_rfl⟩) keyAt_inj (keyAt_law k _ (bits x) (price x y) x.M κ) (fun a ha => ⟨rfl, ha.trans (bits_ge x)⟩) (bits_ge x)
      (fun i hi => ⟨_, 1, rfl, rfl, le_rfl⟩) (fun _ _ t _ => run_seen _ t) ?_ ?_ plain (fun _ e => e) hr ans rows
      (le_trans (by rw [eZ]; simp only [Code.size]; omega) cov.1.1) cov.1.2.1 cov.1.2.2.1 cov.2.1 cov.2.2.2.2 (up_total (by norm_num) own) h𝒜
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
  exact mlwe_near fun i hi =>
    ((Close.of_same' (ε := 0) (key_same ok κ h𝒜.1 i)).trans' (both.2 i (hi.trans (Nat.le_add_right ..)))).mono' (by simp)
theorem sis_of (K : ∀ G (k : Kit G), SisCert k s₇ p e)
    (cov : UpCovered (c 2) (s₁ + 3 * (s₂ + s₃ + s₄ + s₅ + s₆ + s₇) + 2 ^ 25) P p e) (ans : More sisNums (c 2))
    (rows : Wider sisRows (c 2)) : Sis c := by
  intro G k D x ok e' s cap home t len κ hκ
  have h := meets ok e' s cap home t len
  obtain ⟨Y, size, U⟩ := up_chain k P (W G k) (V G k) (A G k) (S G k) (B G k) (C G k) (O G k) (F G k) (M := x.M) (by omega) hκ
  obtain ⟨M₇, z₇, K⟩ := K G k
  obtain ⟨N, sN, sa, plain, R⟩ := sis_links
  have n₇ : 2 ^ 22 * (x.M + 2) < 2 ^ 290 := by omega
  obtain ⟨b, eb⟩ : ∃ b, (2 ^ 19 * (x.M + 2) + 1).size = b := ⟨_, rfl⟩
  have hb := Forgery.wide (M := x.M) (by omega)
  have hr := room_ge (x := x) cov.2.2.1 cov.2.2.2.1
  rw [eb] at hb hr
  obtain ⟨Z, eZ⟩ : ∃ Z, Z = Programs.below Y (M₇.limited' (2 ^ 22 * (x.M + 2)) no_ask.code) := ⟨_, rfl⟩
  refine ⟨wrapped Z .id seenC sisCode, fun y 𝒜 => ?_⟩
  intro E h𝒜
  have both : (Fast x y E (c 2) 𝒜 (wrapped Z .id seenC sisCode) (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Counted.Solution true ∧
      Linked x y E (c 2) 𝒜 (wrapped Z .id seenC sisCode) (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Counted.Solution true) ∧
      ∀ i, (code i).size ≤ 2 ^ 20 + 2 ^ 16 * G.n → _root_.Cost.Close (2 ^ 14) (x.ε * (spent x y (c 2) G : ℕ))
        ((sisFlat k x.M κ).run 𝒜 i) (runs E 𝒜 (wrapped Z .id seenC sisCode) _ _ _ i) := by
    have L : Lends E G k (bits x) (price x y) := lends y h _
    have own := cov.1.own G x y
    obtain ⟨φ, eφ⟩ : ∃ φ, hashed.at (price x y) (far (bits x) y.g) (near y.g) = φ := ⟨_, rfl⟩
    have fφ : far (bits x) y.g ≤ φ.ora := by simp [← eφ, hashed, Lins.at, Lin.at]
    obtain ⟨u, eu⟩ : ∃ n, e.at (price x y) φ = n := ⟨_, rfl⟩
    obtain ⟨R₆, U, d₆, U₂⟩ := U E (bits x) (price x y) x.ε (gauss_of y h _) y.g (far (bits x) y.g) (near y.g) le_rfl le_rfl
      (p.on hashed).up (u + 6)
    obtain ⟨R₇, K, d₇, K₂⟩ := K E (bits x) (price x y) x.ε (fun _ => gauss_of y h _) φ _ 0 n₇
    simp only [Lin.add_at, Lin.plus_at, Price.on_at, show other true y = near y.g from rfl, eφ, eu] at own
    simp only [Lins.up_at, Prices4.on_at, eφ, eb] at U U₂ d₆
    simp only [eu] at K K₂
    have e₁ : joint upOf nil = sisOf := by funext z; rcases z with _ | z; exacts [rfl, z.elim]
    have low {R₆ R₇ i i' f st o} (U : Upper E x.ε (bits x) Y (Forgery.upChain k x.M κ)
        (ontoPort _ (askPort (bits x) (p.at (price x y) φ).up) 64 upAt upOf) R₆ (sized (bits x)) i (claimed (bits x))
          f st o (u + 6))
        (K : CertTo' E x.ε M₇ MoulinMajority.Reduction.Ask.isOra (2 ^ 22 * (x.M + 2)) (MoulinMajority.Reduction.toSelfTarget G.caps) (askPort (bits x) (p.at (price x y) φ))
          (atop _ (hashTo (big (bits x)) φ.ora)) R₇ i (claimed (bits x)) i' (sized (2 ^ 16)) u
          (fun _ => u + 0) fun _ => 0) :
        Upper E x.ε (bits x) Z (sisChain k x.M κ) (ontoPort _ (hashTo (big (bits x)) φ.ora) 64 sisAt sisOf) (twice' R₆ (counting' (2 ^ 22 * (x.M + 2)) R₇))
          (sized (bits x)) i' (sized (2 ^ 16)) (f + 21) (st + (u + 300) + 12) (o + 12) 0 :=
      eZ ▸ (U.below (Programs.counted (U := askPort (bits x) (p.at (price x y) φ).up) (d := noAsk)
        (fee := (askPort (bits x) (p.at (price x y) φ)).fee) K n₇ (no_ask.spec _ _ _) fun z => le_trans (by omega) (ask_up _ _ z))
        port_tagged (by omega)).at (by rw [← e₁]; rfl)
    have a₇ := size_cap (M := M₇) n₇ ((Sized.out (c := no_ask.code)).trans (by norm_num))
    have a₈ := size_below Y (M₇.limited' (2 ^ 22 * (x.M + 2)) no_ask.code)
    have a₉ := text_form hb.2
    have a₁₀ := size_seen
    refine linked (low U K) (L := sisChain k x.M κ) (e := sisAt) (n := sisOf) (pre := id) (c := c 2) (c' := sisNums)
      (x := x) (y := y) (below := true) (p := .id) (m := 1) (b := b) (view := Forgery.seen) (v := seenC) (m' := 100) (φ := upForm b)
      (Φ := stock b) (d := 3) (K := N)
      (ans := fun s => upAns (fun y => call (R := Two (fun _ : Bytes => Out) (Two UpV Nothing)) (.inl y)) s.1.1.1.1.2.2 (rhoOf s.1.2.2.2.1) s.1.2.2.1 s.2.2.set)
      (lands_hash fun w hw => (hash_far w hw).trans fφ) sisAt_inj (sisAt_law k _ (bits x) (price x y) x.M κ) (fun a ha => ⟨rfl, ha.trans (bits_ge x)⟩) (bits_ge x)
      (fun i hi => ⟨_, 1, rfl, rfl, le_rfl⟩) (fun _ _ t _ => run_seen _ t) ?_ ?_ plain (fun _ _ => rfl) hr ans rows
      (le_trans (by rw [eZ]; simp only [Code.size]; omega) cov.1.1) cov.1.2.1 cov.1.2.2.1 cov.2.1 cov.2.2.2.2 (up_total le_rfl own) h𝒜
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
  exact target_near fun i hi =>
    ((Close.of_same' (ε := 0) (sis_same ok κ h𝒜.1 i)).trans' (both.2 i (hi.trans (Nat.le_add_right ..)))).mono' (by simp)
end
end MoulinHelped.Counted.Kept
