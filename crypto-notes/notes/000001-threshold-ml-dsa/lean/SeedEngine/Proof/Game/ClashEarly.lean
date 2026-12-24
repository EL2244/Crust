import SeedEngine.Proof.Game.ClashEarlyHost
/-! The chance that a coin is hashed on its value before it is revealed. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

/-- The number of values on which a coin was hashed. -/
def probed (T : Tb G) (u : G.Dg × Bool) : ℕ := #{o | T (.coin u.1 u.2 o) ≠ none}

/-- The same number, summed over the coins that are not in the log. -/
def waiting (log : G.Dg → (y : G.Spot) → Option (G.Seen × (ℕ → G.K.Λ) × Spot.V G y)) (T : Tb G) : ℕ :=
  ∑ u : G.Dg × Bool with log u.1 (.coin u.2) = none, probed T u

/-- The potential. -/
def risk (s : Vault G × Tape G) : ℝ≥0∞ :=
  if s.1.foul then 0 else ind s.1.early + waiting s.1.log s.2.tab * (1 / Fintype.card G.K.Λ)

theorem probed_update (T : Tb G) (z : G.Hash) (a : Hash.Ans G z) (u : G.Dg × Bool) :
    probed (update T z (some a)) u ≤ probed T u + if ∃ o, z = .coin u.1 u.2 o then 1 else 0 := by
  split_ifs with h
  · obtain ⟨o, rfl⟩ := h
    refine le_trans (card_le_card fun o' ho => ?_) (card_insert_le o _)
    by_cases e : o' = o
    · simp [e]
    · rw [mem_filter, update_of_ne (by simpa using e)] at ho
      exact mem_insert_of_mem (mem_filter.2 ho)
  · refine card_le_card fun o' ho => ?_
    rw [mem_filter, update_of_ne fun e => h ⟨o', e.symm⟩] at ho
    exact mem_filter.2 ho

theorem waiting_hash (log) (T : Tape G) (z : G.Hash) (a : Hash.Ans G z) :
    waiting log (update T.tab z (some a)) + T.coins ≤ waiting log T.tab + (T.tick z).coins ∧ T.coins ≤ (T.tick z).coins := by
  have h : waiting log (update T.tab z (some a)) ≤ waiting log T.tab +
      ∑ u : G.Dg × Bool, if ∃ o, z = .coin u.1 u.2 o then 1 else 0 := by
    refine (sum_le_sum fun u _ => probed_update T.tab z a u).trans ?_
    rw [sum_add_distrib]
    exact Nat.add_le_add_left (sum_le_sum_of_subset (filter_subset _ _)) _
  cases z with
  | coin rid b o =>
    rw [sum_eq_single (rid, b) (fun u _ hu => if_neg fun ⟨_, e⟩ => hu (by cases e; rfl)) (by simp), if_pos ⟨o, rfl⟩] at h
    simp only [Tape.tick]; omega
  | _ => simpa [Tape.tick] using h

theorem waiting_run (log) {α : Type} (q : Prog (Low G) Low.Ans α) (T : Tape G) : ∀ r ∈ (lawWith (blind X) q T).support,
    waiting log r.2.tab + T.coins ≤ waiting log T.tab + r.2.coins ∧ T.coins ≤ r.2.coins := by
  refine lawWith_inv (Inv := fun u : Tape G => waiting log u.tab + T.coins ≤ waiting log T.tab + u.coins ∧ T.coins ≤ u.coins)
    (fun c u hu r hr => ?_) q ⟨le_rfl, le_rfl⟩
  cases c with
  | hash z =>
    have := waiting_hash log u z r.1
    rw [(mem_tape_hash hr).1]
    show waiting log (update u.tab z (some r.1)) + T.coins ≤ waiting log T.tab + (u.tick z).coins ∧ T.coins ≤ (u.tick z).coins
    omega
  | salt => rw [mem_tape_salt hr]; exact hu
  | mark t =>
    rw [mem_tape_mark (X := X) hr]
    split_ifs <;> exact hu
  | seen z => rw [mem_tape_seen (X := X) hr]; exact hu

theorem blind_tape (x : Ext G) (s : Vault G × Tape G) (log) : ∀ r ∈ (blindInner X M x s).support,
    waiting log r.2.2.tab + s.2.coins ≤ waiting log s.2.tab + r.2.2.coins ∧ s.2.coins ≤ r.2.2.coins := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact waiting_run log _ _ w hw

theorem blind_other {x : Ext G} (h : ∀ rid S v z ask, x ≠ .inr (.reveal rid S v z ask)) (s : Vault G × Tape G) :
    ∀ r ∈ (blindInner X M x s).support, r.2.1.log = s.1.log ∧ r.2.1.early = s.1.early ∧ (s.1.foul → r.2.1.foul) := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hw
  refine and_assoc.1 ⟨?_, .inl⟩
  show u.1.2.log = s.1.log ∧ u.1.2.early = s.1.early
  rcases x with (x | x) | x
  · cases x with
    | draw i =>
      simp only [vault₀] at hu
      split_ifs at hu
      · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hu; exact ⟨rfl, rfl⟩
      · rw [mem_lawWith_pure.1 hu]; exact ⟨rfl, rfl⟩
    | _ => obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hu; exact ⟨rfl, rfl⟩
  · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hu; exact ⟨rfl, rfl⟩
  · cases x with
    | reveal => exact absurd rfl (h _ _ _ _ _)
    | _ => obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hu; exact ⟨rfl, rfl⟩

/-- A coin that is not in the log is its hidden piece plus a known value. -/
theorem told_coin {V : Vault G} {rid S B b k} (v z) (hB : V.F.records rid = some B) (hp : ∃ j x, B.priv j = some x)
    (hk : V.kside = some k) (hS : Spot.coin b ∈ S) (hl : V.log rid (.coin b) = none) (c : Pieces G) :
    told (V.renew c) rid S v z (.coin b) = c rid b + ∑ U ∈ univ.erase G.plus, (k B.req.prog rid U).coin b := by
  have e : (V.renew c).F.records rid = some B := hB
  simp only [told, e]
  rw [dif_pos ⟨hS, hp⟩, actual_coin, ← add_sum_erase _ _ (mem_univ G.plus)]
  simp only [Vault.world, Vault.streams, pick, Vault.renew, hk, if_true, repiece, hl, Option.getD_some]
  exact congrArg _ (sum_congr rfl fun U hU => by rw [if_neg (ne_of_mem_erase hU)])

theorem mean_probed (T : Tb G) (rid : G.Dg) (b : Bool) (κ : G.K.Λ) :
    mean (unif (Pieces G)) (fun c => ind (T (.coin rid b (c rid b + κ)) ≠ none)) ≤ probed T (rid, b) * (1 / Fintype.card G.K.Λ) := by
  rw [← mean_exchange (fun u : Pieces G × G.K.Λ => (update u.1 rid (update (u.1 rid) b u.2), u.1 rid b)) (fun u => by simp)]
  refine mean_le _ fun c _ => ?_
  refine le_trans (mean_congr (g' := fun a => ind (T (.coin rid b (a + κ)) ≠ none)) _ fun a _ => ?_).le ?_
  · dsimp only
    rw [update_self, update_self]
  refine (mean_unif_equiv (Equiv.addRight κ) fun a => ind (T (.coin rid b a) ≠ none)).le.trans ?_
  rw [mul_one_div]
  exact mean_unif_set {o | T (.coin rid b o) ≠ none} _ (by rw [probed, ← Set.encard_coe_eq_coe_finsetCard]; simp)

theorem waiting_shown (V : Vault G) (rid S v z ask m hit) (T : Tb G) :
    waiting (V.shown rid S v z ask m hit).log T + ∑ b with Spot.coin b ∈ S ∧ V.log rid (.coin b) = none, probed T (rid, b) ≤
      waiting V.log T := by
  have inj : Injective fun b : Bool => (rid, b) := fun _ _ e => congrArg Prod.snd e
  rw [← sum_image (f := probed T) inj.injOn, waiting, ← sum_union]
  · refine sum_le_sum_of_subset fun u hu => mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases mem_union.1 hu with h | h
    · exact (shown_log_none.1 (mem_filter.1 h).2).1
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 h
      exact (mem_filter.1 hb).2.2
  · refine disjoint_left.2 fun u h h' => ?_
    obtain ⟨b, hb, rfl⟩ := mem_image.1 h'
    exact (shown_log_none.1 (mem_filter.1 h).2).2 ⟨rfl, (mem_filter.1 hb).2.1⟩

theorem risk_reveal (V : Vault G) (T : Tape G) (rid S v z ask) :
    mean (unif (Pieces G)) (fun c => mean (blindInner X M (.inr (.reveal rid S v z ask)) (V.renew c, T)) fun r => risk r.2) ≤
      risk (V, T) := by
  simp only [blind_reveal, mean_pure, fair_renew]
  by_cases hf : V.foul ∨ ¬ Fair M V (.inr (.reveal rid S v z ask))
  · exact mean_le _ fun c _ => (if_pos hf).le.trans zero_le
  have key : ∀ b, Spot.coin b ∈ S → V.log rid (.coin b) = none → mean (unif (Pieces G)) (fun c =>
      ind (T.tab (.coin rid b (told (V.renew c) rid S v z (.coin b))) ≠ none)) ≤ probed T.tab (rid, b) * (1 / Fintype.card G.K.Λ) := by
    intro b hS hl
    rcases not_not.1 (not_or.1 hf).2 with e | ⟨B, hB, -, hp, hk, -⟩
    · simp [e] at hS
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
      refine le_trans (mean_congr _ fun c _ => ?_).le (mean_probed _ _ _ (∑ U ∈ univ.erase G.plus, (k B.req.prog rid U).coin b))
      rw [told_coin v z hB hp hk hS hl]
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, (∀ c m hit, waiting ((V.renew c).shown rid S v z ask m hit).log T.tab ≤ n) ∧
      n + ∑ b with Spot.coin b ∈ S ∧ V.log rid (.coin b) = none, probed T.tab (rid, b) ≤ waiting V.log T.tab :=
    ⟨_, fun c m hit => Nat.le_sub_of_add_le (waiting_shown (V.renew c) rid S v z ask m hit T.tab),
      (Nat.sub_add_cancel (le_of_add_le_right (waiting_shown V rid S v z ask 0 (fun _ => True) T.tab))).le⟩
  calc _ ≤ mean (unif (Pieces G)) fun c => (ind V.early + n * (1 / Fintype.card G.K.Λ)) +
        ∑ b with Spot.coin b ∈ S ∧ V.log rid (.coin b) = none,
          ind (T.tab (.coin rid b (told (V.renew c) rid S v z (.coin b))) ≠ none) := by
        refine mean_mono _ fun c _ => (if_neg hf).le.trans ?_
        rw [add_right_comm]
        refine add_le_add ((ind_or_le _ _).trans (add_le_add le_rfl (le_trans (ind_mono ?_) (ind_exists_mem_le _ _)))) ?_
        · exact fun ⟨b, h₁, h₂, h₃⟩ => ⟨b, mem_filter.2 ⟨mem_univ _, h₁, h₂⟩, h₃⟩
        · exact mul_le_mul_left (Nat.cast_le.2 (hn c _ fun _ => True)) _
    _ ≤ (ind V.early + n * (1 / Fintype.card G.K.Λ)) +
        ∑ b with Spot.coin b ∈ S ∧ V.log rid (.coin b) = none, probed T.tab (rid, b) * (1 / Fintype.card G.K.Λ : ℝ≥0∞) := by
        rw [mean_add, mean_const, mean_sum]
        exact add_le_add le_rfl (sum_le_sum fun b hb => key b (mem_filter.1 hb).2.1 (mem_filter.1 hb).2.2)
    _ ≤ _ := by
        rw [risk, if_neg (not_or.1 hf).1, add_assoc, ← sum_mul, ← add_mul, ← Nat.cast_sum, ← Nat.cast_add]
        exact add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 hn') _)

theorem risk_step (x : Ext G) (s : Vault G × Tape G) :
    mean (unif (Pieces G)) (fun c => mean (blindInner X M x (s.1.renew c, s.2)) fun r => risk r.2) ≤ risk s +
      mean (unif (Pieces G)) fun c => mean (blindInner X M x (s.1.renew c, s.2)) fun r =>
        (r.2.2.coins - s.2.coins : ℕ) * (1 / Fintype.card G.K.Λ) := by
  by_cases h : ∃ rid S v z ask, x = .inr (.reveal rid S v z ask)
  · obtain ⟨rid, S, v, z, ask, rfl⟩ := h
    exact (risk_reveal s.1 s.2 rid S v z ask).trans le_self_add
  rw [← mean_const (unif (Pieces G)) (risk s), ← mean_add]
  refine mean_mono _ fun c _ => ?_
  rw [add_comm, ← mean_add_const]
  refine mean_mono _ fun r hr => ?_
  obtain ⟨e₁, e₂, e₃⟩ := blind_other (fun _ _ _ _ _ e => h ⟨_, _, _, _, _, e⟩) _ r hr
  have e₄ := blind_tape x _ s.1.log r hr
  by_cases hf : r.2.1.foul
  · exact (if_pos hf).le.trans zero_le
  rw [risk, risk, if_neg hf, if_neg fun i : s.1.foul => hf (e₃ i), e₁, e₂, add_left_comm, ← add_mul, ← Nat.cast_add]
  refine add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 ?_) _)
  show waiting s.1.log r.2.2.tab ≤ _
  simp only at e₄
  omega

theorem mean_first (f : Vault G → ℝ≥0∞) : mean (unif (Omega G)) (fun ω => f (Vault.first ω)) =
    mean (unif (Omega G)) fun ω => mean (unif (Pieces G)) fun c => f ((Vault.first ω).renew c) := by
  rw [← mean_exchange (fun u : Omega G × Pieces G =>
    ((u.1.1, fun rid => { u.1.2 rid with coin := u.2 rid }), fun rid => (u.1.2 rid).coin)) (fun u => rfl)]
  simp only [Vault.renew, Vault.first]
  unfold repiece
  simp only [if_true]

theorem earlyCoin' {α : Type} (p : Plays G α) :
    mean (runInner X M true p) (fun r => ind (r.2.1.early ∧ ¬ r.2.1.foul)) ≤
      mean (runInner X M true p) fun r => r.2.2.coins * (1 / Fintype.card G.K.Λ) := by
  simp only [runInner, mean_bind]
  simp only [fun V => mean_blur (X := X) (M := M) p V (fun s => ind (s.1.early ∧ ¬ s.1.foul)) fun _ _ => rfl,
    fun V => mean_blur (X := X) (M := M) p V (fun s => s.2.coins * (1 / Fintype.card G.K.Λ)) fun _ _ => rfl]
  rw [mean_first fun V => mean (lawWith (blindInner X M) p (V, Tape.first)) fun r => ind (r.2.1.early ∧ ¬ r.2.1.foul),
    mean_first fun V => mean (lawWith (blindInner X M) p (V, Tape.first)) fun r => r.2.2.coins * (1 / Fintype.card G.K.Λ)]
  refine mean_mono _ fun ω _ => ?_
  have := refresh (blindInner X M) (fun c s => (s.1.renew c, s.2)) risk (fun s => s.2.coins) (1 / Fintype.card G.K.Λ)
    blind_fresh risk_step (fun x s r hr => (blind_tape x s s.1.log r hr).2) (fun _ _ => rfl) (fun _ _ => rfl) p
    (Vault.first ω, Tape.first)
  have z : risk ((Vault.first ω, Tape.first) : Vault G × Tape G) = 0 := by
    simp [risk, Vault.first, Tape.first, waiting, probed]
  rw [z, zero_add] at this
  refine le_trans (mean_mono _ fun c _ => mean_mono _ fun r _ => ?_) this
  by_cases hf : r.2.1.foul
  · rw [ind_neg fun i => i.2 hf]; exact zero_le
  · rw [risk, if_neg hf]; exact (ind_mono And.left).trans le_self_add

end SeedEngine.Proof.Game
