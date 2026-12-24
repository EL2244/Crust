import MoulinMajority.Counted.Kept.Proof.CombinedEnd
import MoulinMajority.Counted.Proof.Forgery.EndUp
open Cost MoulinMajority.Counted.Cheaters MoulinMajority.Counted.Combined MoulinMajority.Counted.Forgery MoulinMajority.Counted.Forgery.Close MoulinMajority.Counted.Programs
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Kept.Combined
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs MoulinMajority.Counted.Combined
open Cost.Data (code)
open Common (Nothing)
open MoulinMajority.OnBytes (End)
open MoulinMajority.Counted.Cheaters (Above HubCert GateCert ProbeCert LastCert CoreWith Prices searching spare scale scale_at lastLins endOf moves told lost' lends searches search wide_le paid second)
variable {c : ℕ → ℕ → ℕ} (Q : Cheaters.Above) {sH sG : ℕ} {K : ∀ G (k : Kit G), ℕ → ℕ → _root_.Cost.Rep (Approvals.Hosts G)}
  (H : ∀ G (k : Kit G), HubCert k sH Q.hub Q.seat Q.search) (T : ∀ G (k : Kit G), GateCert k (K G k) sG Q.gate Q.gateEnd)
  (P : UpPrices) {s₁ s₂ s₃ s₄ s₅ s₆ s₇ : ℕ} {p : Prices4} {e : Price}
  (W : ∀ G (k : Kit G), WireTwo k s₁ P.square P.wireSeat P.wire P.wire') (V : ∀ G (k : Kit G), VaultCert k true s₂ P.vault)
  (A : ∀ G (k : Kit G), RelayCert k s₃ P.relay P.relayStart P.relaySeat) (S : ∀ G (k : Kit G), SimCert k s₄ P.sim P.simEnd)
  (B : ∀ G (k : Kit G), OneCert k s₅ P.one P.oneEnd) (C : ∀ G (k : Kit G), CoreOfCert k s₆ P.inner P.innerEnd)
  (O : ∀ G (k : Kit G), OraRoutes k P.ora) (F : ∀ G (k : Kit G), EvenRoutes k P.whole P.head)
include H T W V A S B C O F
theorem sis_of (L : ∀ G (k : Kit G), SisCert k s₇ p e)
    (cov : UpCovers (c 2) (sH + 3 * sG + 3 * s₁ + 9 * (s₂ + s₃ + s₄ + s₅ + s₆ + s₇) + 2 ^ 27) Q P p e) (fit : Combined.Fitting Q sisNums (c 2))
    (ans : SisAns (c 2)) : Sis c := by
  intro G k D x ok ε s cap home t len caps n hn κ hκ
  have h := meets ok ε s cap home t len
  have hM : x.M ≤ 2 ^ 73 := by unfold OnBytes.Caps at caps; tauto
  obtain ⟨N, eN⟩ : ∃ N, Cheaters.moves x.M = N := ⟨_, rfl⟩
  have hN : N < 2 ^ 256 := by rw [← eN]; simp only [Cheaters.moves]; omega
  obtain ⟨Y, size, U⟩ := up_chain k P (W G k) (V G k) (A G k) (S G k) (B G k) (C G k) (O G k) (F G k) (M := N) hN hκ
  obtain ⟨M₇, z₇, L⟩ := L G k
  obtain ⟨r, sa, plain, R⟩ := ans
  have n₇ : 2 ^ 22 * (N + 2) < 2 ^ 290 := by omega
  obtain ⟨b, eb⟩ : ∃ b, (2 ^ 19 * (N + 2) + 1).size = b := ⟨_, rfl⟩
  have hb := Forgery.wide hN
  have rm := room_le (x := x) cov.2.1 cov.2.2
  rw [eN] at rm
  have hr := (room_ge (x := { x with M := N }) (c := Combined.least) le_rfl le_rfl).trans (Nat.size_le_size rm)
  rw [eb] at hb hr
  obtain ⟨Ch, sC, R⟩ := R b hb.1 hb.2
  have a₇ := size_cap (M := M₇) n₇ ((Sized.out (c := no_ask.code)).trans (by norm_num))
  have a₈ := size_below Y (M₇.limited' (2 ^ 22 * (N + 2)) no_ask.code)
  have a₉ := text_form hb.2
  have a₁₀ := size_seen
  obtain ⟨X, eX⟩ : ∃ X, X = Programs.below Y (M₇.limited' (2 ^ 22 * (N + 2)) no_ask.code) := ⟨_, rfl⟩
  rw [← eX] at a₈
  obtain ⟨Z, sZ, top⟩ := top_costed (K := 0) (I' := Mat × Vec 6 Fq) (R' := (fun _ : Bytes => Out)) (α' := Counted.Solution) (α := Win) Q (H G k) (T G k)
    hn hM X .id seenC r winCode (by decide)
  refine ⟨Z, fun z y 𝒜 => ?_⟩
  intro E h𝒜
  have both : (Combined.Fast x y (Cheaters.paid z k D y) (c 2) 𝒜 Z (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Counted.Solution true ∧
      Linked x y (Cheaters.paid z k D y) (c 2) 𝒜 Z (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Counted.Solution true) ∧ ∀ i, (code i).size ≤ 2 ^ 20 + 2 ^ 16 * G.n →
      _root_.Cost.Close (2 ^ 14) (x.ε * (Combined.spent x y (c 2) G : ℕ)) ((sisTop z k n x.M κ).run 𝒜 i) (Combined.runs (Cheaters.paid z k D y) 𝒜 Z _ _ _ i) := by
    have l := Cheaters.lends z y h
    have sr : Searches (Cheaters.paid z k D y) z x.B (search x y) := searches z (x := x) y _
    have own := Covers.top cov.1 G x y
    have big := l.large
    obtain ⟨E, eE⟩ : ∃ E, Cheaters.paid z k D y = E := ⟨_, rfl⟩
    have th : Throws E := eE ▸ inferInstance
    have tl : Tolls E y.g := eE ▸ inferInstance
    obtain ⟨g, eg⟩ : ∃ g, Forgery.far (Cheaters.bits x) y.g = g := ⟨_, rfl⟩
    obtain ⟨ζ, eζ⟩ : ∃ ζ, near y.g = ζ := ⟨_, rfl⟩
    have ns : near y.g ≤ Lin.at ⟨0, 0, 0, 1⟩ (Cheaters.price x y) g ζ := by simp only [Lin.at, eζ]; omega
    simp only [eg, second, if_true, eζ] at own
    have ga : Gauss E x.ε (Cheaters.price x y) := eE ▸ Cheaters.gauss z y h
    rw [eE] at l sr ⊢
    obtain ⟨φ, eφ⟩ : ∃ φ, hashed.at (Cheaters.price x y) g ζ = φ := ⟨_, rfl⟩
    have fφ : g ≤ φ.ora := by simp [← eφ, hashed, Lins.at, Lin.at]
    obtain ⟨u, eu⟩ : ∃ n, e.at (Cheaters.price x y) φ = n := ⟨_, rfl⟩
    obtain ⟨R₆, U, d₆, U₂⟩ := U E (Cheaters.bits x) (Cheaters.price x y) x.ε ga y.g g ζ eg.le eζ.le (p.on hashed).up (u + 6)
    obtain ⟨R₇, L, d₇, L₂⟩ := L E (Cheaters.bits x) (Cheaters.price x y) x.ε (fun _ => ga) φ _ 0 n₇
    have m₁ := move_le Q ⟨0, 0, 0, 1⟩ ((P.move (p.on hashed).up).add 134 0) (g := g) (ζ := ζ) (Q := P.square * Cheaters.bits x * Cheaters.bits x) big.2.1
    have m₂ := last_le Q ⟨0, 0, 0, 1⟩ ((P.move (p.on hashed).up).add 134 0) (g := g) (ζ := ζ) (Q := P.square * Cheaters.bits x * Cheaters.bits x) big.2.1
      fit.2.2.1
    have e₀ : ((P.move (p.on hashed).up).add 134 0).at (Cheaters.price x y) g ζ + P.square * Cheaters.bits x * Cheaters.bits x =
        (P.move (p.on hashed).up).at (Cheaters.price x y) g ζ + P.square * Cheaters.bits x * Cheaters.bits x + 21 + 100 + 13 := by
      rw [Lin.add_at]; omega
    rw [e₀] at m₁ m₂
    simp only [Lin.add_at, Lin.plus_at, Price.on_at, eφ, eu, Nat.mul_assoc Q.times] at own
    simp only [Lins.up_at, Prices4.on_at, eφ, eb] at U U₂ d₆
    simp only [eu] at L L₂
    have e₁ : joint upOf nil = sisOf := by funext z; rcases z with _ | z; exacts [rfl, z.elim]
    have low {R₆ R₇ i i' f st o} (U : Upper E x.ε (Cheaters.bits x) Y (Forgery.upChain k N κ)
        (ontoPort _ (askPort (Cheaters.bits x) (p.at (Cheaters.price x y) φ).up) 64 upAt upOf) R₆ (sized (Cheaters.bits x)) i (claimed (Cheaters.bits x))
          f st o (u + 6))
        (L : CertTo' E x.ε M₇ Reduction.Ask.isOra (2 ^ 22 * (N + 2)) (Reduction.toSelfTarget G.caps)
          (askPort (Cheaters.bits x) (p.at (Cheaters.price x y) φ)) (atop _ (hashTo (Programs.big (Cheaters.bits x)) φ.ora)) R₇ i (claimed (Cheaters.bits x)) i' (sized (2 ^ 16)) u (fun _ => u + 0) fun _ => 0) :
        Upper E x.ε (Cheaters.bits x) X (sisChain k N κ) (ontoPort _ (hashTo (Programs.big (Cheaters.bits x)) φ.ora) 64 sisAt sisOf) (twice' R₆ (counting' (2 ^ 22 * (N + 2)) R₇))
          (sized (Cheaters.bits x)) i' (sized (2 ^ 16)) (f + 21) (st + (u + 300) + 12) (o + 12) 0 :=
      eX ▸ (U.below (Programs.counted (U := askPort (Cheaters.bits x) (p.at (Cheaters.price x y) φ).up) (d := noAsk)
        (fee := (askPort (Cheaters.bits x) (p.at (Cheaters.price x y) φ)).fee) L n₇ (no_ask.spec _ _ _) fun z => le_trans (by omega) (ask_up _ _ z))
        port_tagged (by omega)).at (by rw [← e₁]; rfl)
    have c6 := cov.1.2.2.2.1
    subst eN
    refine top z y E (Cheaters.bits x) (Cheaters.price x y) (search x y) x.ε (wide_le x) _ g ns eg.le (sisChain k (Cheaters.moves x.M) κ) id
      (fun s => upAns (fun y => call (R := Two (fun _ : Bytes => Out) (Two UpV Nothing)) (.inl y)) s.1.1.1.1.2.2 (rhoOf s.1.2.2.2.1) s.1.2.2.1 s.2.2.set) sisAt sisOf _ _ _ _ b (2 ^ 16) _ _ _ 1 100 3
      (c 2) sisNums (·.2.1.2) Forgery.seen (upForm b) (stock b) true Ch (low U L) (lands_hash fun w hw => (hash_far w hw).trans (eg.le.trans fφ))
      (fun o v ho => ⟨_, 5, rfl, ho.2.1.2, by omega⟩) (fun i hi => ⟨_, 1, rfl, rfl, le_rfl⟩) (fun _ _ t _ => run_seen _ t) ?_ ?_ ?_
      fit.1 fit.2.1 hr (sisTop_inj _) (sisTop_law z k _ _ (Cheaters.bits x) (Cheaters.price x y) n x.M κ) _ 2 plain (fun _ _ => rfl)
      (le_trans (by simp only [Code.size] at sZ; omega) cov.1.1) cov.1.2.1 cov.1.2.2.1 fit.2.2.2.1 (by omega) fit.2.2.2.2.2
      (up_sum le_rfl m₁ m₂ own) 𝒜 h𝒜
    · rintro j s t ⟨_, _, -, h₆, h₇⟩
      obtain ⟨⟨i, hi, h₁, h₂⟩, h₃⟩ := d₆ _ _ _ h₆
      exact (R G x _ y.toPrices _ _ _ _ _ hr ⟨_, _, _, _, _, _, h₁, h₂, d₇ _ _ _ _ h₇.2.2, by rw [← h₃]; rfl⟩).1
    · rintro j s t ⟨_, _, -, h₆, h₇⟩
      obtain ⟨⟨i, hi, h₁, h₂⟩, h₃⟩ := d₆ _ _ _ h₆
      exact (R G x _ y.toPrices s.1.1.1.1.2.2 (rhoOf s.1.2.2.2.1) s.1.2.2.1 s.2.2.set _ hr
        ⟨_, _, _, _, _, _, h₁, h₂, d₇ _ _ _ _ h₇.2.2, by rw [← h₃]; rfl⟩).2
    rintro j s t ⟨j₆, j₇, ej, h₆, h₇⟩
    obtain ⟨⟨i, hi, h₁, h₂⟩, -⟩ := d₆ _ _ _ h₆
    have h₃ := d₇ _ _ _ _ h₇.2.2
    have H := up_holds (u := t.fst.snd.snd.fst) h₁.1 h₂.1 h₃.1 (by omega)
    obtain ⟨R', U', r'⟩ := U₂ (names (shelfOf t.fst)) (Forgery.streams (shelfOf t.fst))
    refine ⟨H.1, H.2, (stock_lt (x := { x with M := Cheaters.moves x.M }) (c := Combined.least) hb.2 le_rfl le_rfl hi h₇.1 h₁.1 h₂.1 h₃.1).trans_le rm, _, j,
      low U' ((L₂ (Forgery.cells t.snd.snd)).void never), ⟨j₆, j₇, ej, (r' _ _ _).2 ⟨h₆, .refl .., .refl ..⟩, h₇.1, h₇.2.1, h₇.2.2, .refl ..⟩, ?_⟩
    rintro j' s' t' ⟨i₆, i₇, ei, g₆, g₇⟩
    obtain ⟨g₆, s₁, s₂⟩ := (r' _ _ _).1 g₆
    obtain ⟨⟨i', -, g₁, g₂⟩, -⟩ := d₆ _ _ _ g₆
    exact ⟨⟨j', i₆, i₇, ei, g₆, g₇.1, g₇.2.1, g₇.2.2.1⟩,
      up_later h₁.1 h₂.1 h₃.1 g₁.1 g₂.1 (d₇ _ _ _ _ g₇.2.2.1).1 s₁ s₂ g₇.2.2.2 (by omega)⟩
  refine ⟨both.1, ?_⟩
  exact target_near fun i hi =>
    ((Close.of_same' (ε := 0) (sisTop_same z ok h𝒜.1 κ i)).trans' (both.2 i (hi.trans (Nat.le_add_right ..)))).mono' (by simp)
end MoulinMajority.Counted.Kept.Combined
