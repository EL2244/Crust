import RobustTools.Statement.BatchFigures
import SeedEngine.Proof.HonestFigures
/-! The side of the simulator of batches, and the bound at size. -/
noncomputable section
namespace RobustTools.Proof
open Finset Function Classical Common
open SeedEngine (Setting)
open SeedEngine.Setting
open scoped ENNReal

theorem batchSide : BatchSide := fun G _ E X M => by
  intro core Gives
  have side {o : G.Both → Bool} (ho : ∀ c, o (.inr c) = false) {α : Type} (p : G.Acts α) :
      (p.via fun c => (call (Sum.inr c) : Prog G.Both (Both.Ans G) _)).Calls o 0 :=
    Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun c => .call_zero (ho c) _) (.none p 0)
  have hash {o : G.Both → Bool} (ho : ∀ c, o (.inr c) = false) {α : Type} (p : Prog G.Hash (Setting.Hash.Ans G) α) :
      (p.via fun z => (call (Sum.inr (Adv.hash z)) : Prog G.Both (Both.Ans G) _)).Calls o 0 :=
    Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun c => .call_zero (ho _) _) (.none p 0)
  have both (i n) {o : G.Both → Bool} {k : ℕ} (ho : ∀ c, o (.inr c) = false) (hk : (o (.inl (.give i n fun _ => E.entry))).toNat ≤ k) (s) :
      (core.go i n s).Calls o k ∧ ∀ e, (core.reply i n e s).Calls o k := by
    have give : (call (Sum.inl (User.give i n fun _ => E.entry)) : Prog G.Both (Both.Ans G) _).Calls o k := (Prog.Calls.call _).mono hk
    refine ⟨?_, fun e => ?_⟩ <;> simp only [core, Extra.simulator] <;> split
    · exact .map ((hash ho _).mono k.zero_le)
    · split_ifs
      exacts [trivial, Prog.Calls.bind (b := 0) give fun _ => .map (side ho _)]
    · trivial
    · exact .map ((hash ho _).mono k.zero_le)
    · split_ifs
      exacts [trivial, Prog.Calls.bind (b := 0) give fun _ => side ho _]
    · trivial
  refine ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun i x s => ⟨_, fun a => ?_, fun _ => rfl⟩, fun s i n =>
    ⟨fun _ _ => .map (side (fun _ => rfl) _), ⟨(both i n (fun _ => rfl) le_rfl s).1, (both i n (fun _ => rfl) (by simp) s).1⟩,
      fun e => ⟨(both i n (fun _ => rfl) le_rfl s).2 e, (both i n (fun _ => rfl) (by simp) s).2 e⟩, ?_, fun m u => ⟨fun b => ?_, ?_⟩⟩⟩
  · split
    exacts [.map (side (fun _ => rfl) _), trivial]
  · simp only [core, Extra.simulator]
    split
    · split_ifs
      exacts [.map (side (fun _ => rfl) _), trivial]
    · trivial
  · simp only [core, Extra.simulator]
    split_ifs
    exacts [Prog.Calls.bind (a := 0) (b := 0) (side (fun _ => rfl) _) fun _ _ => trivial, fun _ => trivial]
  · simp only [core, Extra.simulator]
    refine Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ _ => trivial
    cases s.track u.req.prog u.view.rid
    exacts [trivial, side (fun _ => rfl) _]

theorem toReal_terms {a b c d k s g : ℕ} (hk : k ≠ 0) (hs : s ≠ 0) (hg : g ≠ 0) :
    ((a : ℝ≥0∞) / k + b / s + (c : ℝ≥0∞) ^ 2 / g + d * (1 / (s : ℝ≥0∞) + 1 / g)).toReal =
      (a : ℝ) / k + b / s + (c : ℝ) ^ 2 / g + d * (1 / (s : ℝ) + 1 / g) := by
  have z₁ : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hk
  have z₂ : (s : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hs
  have z₃ : (g : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hg
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_one]

set_option exponentiation.threshold 600 in
theorem bound_lt {G : SeedEngine.Setting} [G.Chosen] (E : Extra G) (X : G.Profile) (digest : Fintype.card G.Dg = 2 ^ 512)
    (call : X.perCall ≤ 241 / 2 ^ 256) (tie : G.perLink ≤ 1 / 2 ^ 190 + 1 / 2 ^ 199) (salt : Fintype.card E.Salt = 2 ^ 256)
    (seed : Fintype.card E.Seed = 2 ^ 256) (least : E.least = q ^ 11) (N : Extra.Counts) (link : ℕ) (one : link ≤ 1) (cap : (N.engine G).Capped X)
    (roots : N.roots ≤ 2 ^ 80) (tries : E.commits.tries ⟨N.leaves, N.tops, N.starts + N.replies, N.roots, N.lists⟩ ≤ 2 ^ 128)
    (all : E.commits.all ⟨N.leaves, N.tops, N.starts + N.replies, N.roots, N.lists⟩ ≤ 2 ^ 161)
    (latches : N.latches + Fintype.card G.H * N.readies ≤ 2 ^ 128) : E.bound X N link < 1 / 2 ^ 120 := by
  obtain ⟨a', -, c', s'⟩ := SeedEngine.Proof.capped cap
  have p : 0 ≤ G.perLink := by unfold Setting.perLink; positivity
  have p' : 0 ≤ X.perCall := by unfold Profile.perCall; positivity
  have k : (link : ℝ) ≤ 1 := by exact_mod_cast one
  have base : Setting.bound X (N.engine G) (q ^ 11) link ≤
      3 * (2 ^ 161 : ℝ) ^ 2 / 2 ^ 512 + 2 ^ 128 * (241 / 2 ^ 256) + 1 * 2 ^ 64 * (1 / 2 ^ 190 + 1 / 2 ^ 199) := by
    unfold Setting.bound
    rw [show ((N.engine G).tests : ℝ) = 0 from Nat.cast_zero, zero_mul, add_zero, digest, Nat.cast_pow 2 512, Nat.cast_ofNat]
    gcongr
  have rest : (E.commits.bound ⟨N.leaves, N.tops, N.starts + N.replies, N.roots, N.lists⟩ + E.locks.bound N.latches N.readies).toReal ≤
      (2 ^ 80 : ℝ) / (q : ℝ) ^ 11 + 2 ^ 128 / 2 ^ 256 + (2 ^ 161 : ℝ) ^ 2 / 2 ^ 512 + 2 ^ 128 * (1 / (2 ^ 256 : ℝ) + 1 / 2 ^ 512) := by
    unfold Committing.bound Locking.bound
    rw [show Fintype.card E.locks.Seed = Fintype.card E.Salt from seed.trans salt.symm]
    refine (toReal_terms (k := E.least) (s := Fintype.card E.Salt) (g := Fintype.card G.Dg) (by rw [least]; norm_num)
      Fintype.card_ne_zero Fintype.card_ne_zero).le.trans ?_
    rw [least, salt, digest]
    have h₁ : (N.roots : ℝ) ≤ 2 ^ 80 := by exact_mod_cast roots
    have h₂ := (Nat.cast_le (α := ℝ)).2 tries
    have h₃ := (Nat.cast_le (α := ℝ)).2 all
    have h₄ := (Nat.cast_le (α := ℝ)).2 latches
    simp only [Nat.cast_pow, Nat.cast_ofNat] at h₂ h₃ h₄ ⊢
    gcongr
  unfold Extra.bound
  rw [least]
  refine (add_le_add base rest).trans_lt ?_
  norm_num

set_option exponentiation.threshold 600 in
theorem batchBound : BatchBound := fun G _ E X l s r salt seed least N link one cap roots tries all latches => by
  have f := SeedEngine.Proof.callFigure_le G l X.rowed
  have digest : Fintype.card G.Dg = 2 ^ 512 := s.elim (·.digest) (·.digest)
  have call : X.perCall ≤ 142 / 2 ^ 256 + 1 / 2 ^ 256 := s.elim
    (fun s => (SeedEngine.Proof.perCall G X l s r).le.trans (f.trans (le_add_of_nonneg_right (by positivity))))
    fun s => (SeedEngine.Proof.pairedTerms G X l s r).1.le.trans (add_le_add f le_rfl)
  have tie : G.perLink ≤ 1 / 2 ^ 190 + 1 / 2 ^ 199 := s.elim
    (fun s => (SeedEngine.Proof.perLink_le s r).trans (le_add_of_nonneg_right (by positivity)))
    fun s => (SeedEngine.Proof.pairedTerms G X l s r).2.le.trans (by split_ifs <;> norm_num)
  exact bound_lt E X digest (call.trans (by norm_num)) tie salt seed least N link one cap roots tries all latches

theorem batchesAtSize_of (h : Batches) : BatchesAtSize := fun G _ _ _ E ok X M hX robust l s r salt seed least α A N hN cap a b c d =>
  (h G E ok X M hX robust (by rw [least]; norm_num) (fun c => least ▸ s.elim (fun s => SeedEngine.Proof.least s r c (mem_univ _))
    fun s => SeedEngine.Proof.least_paired s r c (mem_univ _)) 1 (.inl rfl) α A N hN).trans_lt
    (batchBound G E X l s (SeedEngine.Proof.rings_mono (subset_univ _) r) salt seed least N 1 le_rfl cap a b c d)

end RobustTools.Proof
