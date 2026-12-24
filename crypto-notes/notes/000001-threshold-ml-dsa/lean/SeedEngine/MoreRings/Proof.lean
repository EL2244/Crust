import SeedEngine.MoreRings.Statement
import SeedEngine.Proof.HonestFigures
import SeedEngine.Specified.Proof.JoinPrice
/-! The figures with several further rings. -/
noncomputable section
namespace SeedEngine.MoreRings.Proof
open Common Finset Function Classical Setting SeedEngine.Proof
set_option exponentiation.threshold 600

theorem sum_all {M R : Type} [Fintype M] [Fintype R] (φ : Ring3 M R → ℝ) :
    ∑ c, φ c = φ .two + ∑ m, φ (.odd m) + ∑ r, φ (.more r) := by
  have all : (univ : Finset (Ring3 M R)) = insert .two (univ.image .odd ∪ univ.image .more) := by
    ext c; cases c <;> simp
  rw [all, sum_insert (by simp), sum_union (by simp [disjoint_left]), sum_image fun _ _ _ _ e => Ring3.odd.inj e,
    sum_image fun _ _ _ _ e => Ring3.more.inj e, add_assoc]

theorem mono {G : Setting} {l : ℕ} {S S' : Finset G.Rg} (h : S ⊆ S') (r : G.FewRings l S') : G.FewRings l S :=
  ⟨r.1, fun c hc => r.2.1 c (h hc), (card_le_card fun c hc => mem_filter.2 ⟨mem_univ _, h (mem_filter.1 hc).2⟩).trans r.2.2⟩

theorem empty {G : Setting} {l : ℕ} {S : Finset G.Rg} (r : G.FewRings l S) : G.Rings l ∅ := ⟨r.1, fun _ h => absurd h (notMem_empty _)⟩

theorem perCall_le {G : Setting} (X : G.Profile) {l : ℕ} (two : residues G.K.Λ = 2 ^ l) (r : G.FewRings l X.rowed) :
    X.perCall ≤ 14 * (1 / 2 ^ 256 + ∑ m, 1 / (residues (G.F m).Λ : ℝ) + 8 * (1 / 2 ^ 256)) := by
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← univ_inter X.rowed, ← sum_ite_mem, sum_all]
  refine add_le_add (add_le_add ?_ (sum_le_sum fun m _ => ?_)) ?_
  · refine le_trans (b := 1 / (residues G.K.Λ : ℝ)) (by split_ifs; exacts [le_rfl, by positivity]) ?_
    rw [two]; rcases r.1 with rfl | rfl <;> norm_num
  · split_ifs; exacts [le_rfl, by positivity]
  · rw [← sum_filter]
    refine (sum_le_card_nsmul _ _ (1 / 2 ^ 256 : ℝ) fun c hc => ?_).trans ?_
    · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast r.2.1 c (mem_filter.1 hc).2)
    · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast r.2.2) (by positivity)

theorem perCall_lt {G : Setting} (X : G.Profile) {l : ℕ} (s : G.Measured l) (r : G.FewRings l X.rowed) :
    X.perCall < 241 / 2 ^ 256 := by
  rcases s with s | s | s
  · obtain ⟨m, ⟨-, k⟩, one⟩ := s.odd
    refine (perCall_le X s.two r).trans_lt ?_
    rw [univ_one one, sum_singleton, k]; norm_num
  · obtain ⟨m, m', ⟨h, k⟩, ⟨h', k'⟩, two⟩ := s.odd
    refine (perCall_le X s.two r).trans_lt ?_
    rw [univ_two two, sum_pair (large_ne h h'), k, k']; norm_num
  · have := s.none
    refine (perCall_le X s.two r).trans_lt ?_
    rw [univ_eq_empty, sum_empty]; norm_num

theorem perLink_le {G : Setting} (X : G.Profile) {l : ℕ} {S : Finset G.Rg} (s : G.Measured l) (r : G.FewRings l S) :
    G.perLink ≤ 1 / 2 ^ 190 + 1 / 2 ^ 199 := s.elim
  (fun s => (SeedEngine.Proof.perLink_le s (empty r)).trans (le_add_of_nonneg_right (by positivity)))
  fun s => s.elim (fun s => (pairedTerms G { X with rowed := ∅ } l s (empty r)).2.le.trans (by split_ifs <;> norm_num))
    fun s => by have := s.none; rw [Setting.perLink, univ_eq_empty, sum_empty, sup_empty]; norm_num

theorem digest {G : Setting} {l : ℕ} (s : G.Measured l) : Fintype.card G.Dg = 2 ^ 512 := s.elim (·.digest) (·.elim (·.digest) (·.digest))

theorem wholeBound : WholeBound := fun G X l s r => ⟨perCall_lt X s r, fun N link one cap => by
  obtain ⟨a', t', c', s'⟩ := capped cap
  have a := (perCall_lt X s r).le
  have b := perLink_le X s r
  have p : 0 ≤ G.perLink := by unfold Setting.perLink; positivity
  have p' : 0 ≤ X.perCall := by unfold Profile.perCall; positivity
  have k : (link : ℝ) ≤ 1 := by exact_mod_cast one
  have t : (1 : ℝ) / ((2 ^ 256 : ℕ) : ℝ) + 1 / ((q ^ 11 : ℕ) : ℝ) ≤ 1 / 2 ^ 252 := by norm_num
  unfold bound
  rw [digest s, show Fintype.card G.Mac = 2 ^ 256 from s.elim (·.mac) (·.elim (·.mac) (·.mac)),
    Nat.cast_pow 2 512, Nat.cast_ofNat]
  refine lt_of_le_of_lt (b := 3 * (2 ^ 161 : ℝ) ^ 2 / 2 ^ 512 + 2 ^ 80 * (1 / 2 ^ 252) +
    2 ^ 128 * (241 / 2 ^ 256) + 1 * 2 ^ 64 * (1 / 2 ^ 190 + 1 / 2 ^ 199)) (by gcongr) ?_
  norm_num⟩

theorem least {G : Setting} {l : ℕ} {S : Finset G.Rg} (s : G.Measured l) (r : G.FewRings l S) :
    ∀ c ∈ S, q ^ 11 ≤ residues (G.ring c).Λ := fun c hc => by
  cases c with
  | two =>
    rw [show residues (G.ring .two).Λ = 2 ^ l from s.elim (·.two) (·.elim (·.two) (·.two))]
    rcases r.1 with rfl | rfl <;> norm_num
  | odd m =>
    have one : G.Rings l {.odd m} := ⟨r.1, fun x e => nomatch mem_singleton.1 e⟩
    exact s.elim (fun s => SeedEngine.Proof.least s one _ (mem_singleton_self _))
      (·.elim (fun s => least_paired s one _ (mem_singleton_self _)) (·.none.elim m))
  | more x => exact le_trans (by norm_num) (r.2.1 x hc)

theorem atSize_of (h : Realizes) : AtSize := fun G _ ok X M hX l s r α A N hN cap =>
  (h G ok X M hX (q ^ 11) 1 (by norm_num) (least s r) (.inl rfl) α A N hN).trans_lt
    ((wholeBound G X l s (mono hX.rowed r)).2 N 1 le_rfl cap)

theorem coveredAtSize_of (h : RealizesCovered) : CoveredAtSize := fun G _ ok 𝒰 z Φ hU X M hX hA l s r α A N hN cap =>
  (h G ok 𝒰 z Φ hU X M hX hA (q ^ 11) 1 (by norm_num) (least s r) (.inl rfl) α A N hN).trans_lt
    ((wholeBound G X l s (mono hX.rowed r)).2 N 1 le_rfl cap)

theorem priceAtSize : PriceAtSize := fun E _ Y X l s r z N p m hk hl ha most hη hδ cap hm fresh first sets =>
  Specified.Proof.price_lt E Y X z N p m (digest s) (hk ▸ (wholeBound E X l s r).2 _ _ hl cap)
    ha most hη hδ cap hm fresh first sets

theorem widens : Widens := fun G l S r => ⟨r.1, fun c hc => by rw [(r.2 c hc).1]; rcases r.1 with rfl | rfl <;> norm_num,
  (card_le_one.2 fun a ha b hb => (r.2 b (mem_filter.1 hb).2).2 a (mem_filter.1 ha).2).trans (by norm_num)⟩

open Setup.Setting in
theorem freshAtSize_of (whole : Setup.WholeFresh) (size : Setup.AtSize) : FreshAtSize := by
  intro E _ K P okP T X F C M l δ s r pre hK hD hn hN W D hf hF A N m hc cap hδ hq
  have a := whole E K P okP T X F C M _ 1 1 δ pre W D A N m (2 ^ 128) (2 ^ 128) hc
    (hq.of_le (by rintro ((((_ | _ | _ | _ | _ | _ | _) | _) | _) | _) h <;> first | rfl | cases h))
    (hq.of_le (by rintro (((_ | _) | _) | _) h <;> first | rfl | cases h))
  have b := size P W (unhedged D ((above T X F A).via (reorder D))) (2 ^ 128) hK hD hn hN hf le_rfl
  have c := (wholeBound E X l s (mono pre.profile.rowed r)).2 N 1 le_rfl cap
  have c' : (N.calls E : ℝ) ≤ 2 ^ 128 := by exact_mod_cast cap.1
  have d : (N.calls E : ℝ) ^ 2 / 2 ^ 512 ≤ (2 ^ 128) ^ 2 / 2 ^ 512 := by gcongr
  have n : (Fintype.card P.Id : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  have e : ((2 : ℝ) ^ 128 + Fintype.card P.Id) * Fintype.card P.Id / 2 ^ 512 ≤ (2 ^ 128 + 2 ^ 64) * 2 ^ 64 / 2 ^ 512 := by gcongr
  have f : (1 : ℝ) / 2 ^ 125 + (2 ^ 128 + 2 ^ 64) * 2 ^ 64 / 2 ^ 512 + 1 / 2 ^ 120 + 1 / 2 ^ 129 + (2 ^ 128) ^ 2 / 2 ^ 512 ≤
      1 / 2 ^ 119 := by norm_num
  dsimp only at a ⊢
  rw [Setup.Setting.price, SeedEngine.Setting.readCost, digest s, hF, Nat.cast_one, one_mul, Nat.cast_pow 2 512, Nat.cast_pow 2 128,
    Nat.cast_ofNat] at a
  linarith

end SeedEngine.MoreRings.Proof
