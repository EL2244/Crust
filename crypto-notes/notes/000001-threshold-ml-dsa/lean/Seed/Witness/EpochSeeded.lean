import Seed.Proof.EpochSeeded
import Seed.Witness.EpochReal
import Seed.Witness.SessionSeeded
/-! # The epoch with hashed phase seeds can be played, and needs hidden seeds -/
noncomputable section
namespace Seed.Witness.EpochSeeded
open Classical Finset Common Seed.Keys Seed.EpochReal Seed.EpochReal.World Seed.EpochReal.World.Grow
variable {w : Seed.EpochReal.World} {Φ : Type} [Fintype Φ] [Nonempty Φ] (seeds : Bool)

def askS (x : w.Seeded Φ) : Prog (w.Seeded Φ) Seeded.Reply x.Reply := call x
theorem sure (𝒜 : w.SAdversary Φ) (E : Bool → w.KeysDraws → KeysOpen.State w.Lb w.keys w.Dg → Prop)
    (h : ∀ y, Tree.val (realRep seeds y)
      (fun a xs => if E a y.1.2 (stAt (realHosts seeds y) xs).2.2 then 1 else 0) 𝒜 [] = 1) : sPlay seeds 𝒜 E = 1 := by
  rw [sPlay_eq, Tree.prob_toReal]
  exact (Tree.mean_congr fun y => (congrArg _ (h y)).trans ENNReal.toReal_one).trans (Tree.mean_const 1)

/-- A phase seed is hidden at the start. -/
theorem seed_hidden (π : w.Pr) :
    sPlay (Φ := Φ) seeds (.ask (.seedOf π) fun v => .ret v.isNone) (fun b _ _ => b = true) = 1 :=
  sure seeds _ _ fun y => if_pos (congrArg Option.isNone (show shown (∅ : Finset w.Pr) (phaseSeeds y.1.1.2 y.2) π = none
    from if_neg (notMem_empty _)))
abbrev seize (π : w.Pr) : w.Seeded Φ :=
  .play (.seed (onGame (.corrupt (w.p.party (w.seed.attempt π) (w.seed.point π)))))
/-- Corrupts π's party, asks for π's phase seed, and hashes it to the seed of the phase key. -/
def reader (π : w.Pr) : Prog (w.Seeded Φ) Seeded.Reply Bool := .ask (seize π) fun _ => .ask (.seedOf π) fun v =>
  .ask (.key (w.seed.attempt π) (w.seed.point π) (v.getD (choice inferInstance))) fun s =>
    .ask (.play (.phaseSeed π)) fun s' => .ret (decide (v.isSome ∧ s' = some s))
omit [Fintype Φ] [Nonempty Φ] in
theorem seized (y : (w.Seeds × w.KeysDraws) × w.Oracles Φ) (π : w.Pr) {xs : List (w.Seeded Φ)}
    (e : [seize π] <:+ xs) :
    π ∈ (bk (phaseKeys fun π => (fruit y.1.1.2 y.2 π).1) y.1.1.2 (stAt (realHosts seeds y) xs).2.1).exposedTail := by
  refine (bk_grows (stAt_suffix (h := realHosts seeds y) (fun _ => host_suffix) e)).1 ?_
  have : (stAt (realHosts seeds y) [seize (Φ := Φ) π]).2.1 =
      [onGame (.corrupt (w.p.party (w.seed.attempt π) (w.seed.point π)))] := by
    simp only [stAt, List.foldr, next, outer, front]
    rw [if_neg (by exact id)]
    rfl
  rw [this]
  change π ∈ (if Session.Real.KCall.Bare (w := w.seed) (Dg := w.Dg) (.game (.corrupt _)) then _ else _ :
    Session.Real.State _ w.Dg).book.exposedTail
  erw [if_neg id]
  change π ∈ (Session.Frame.Book.step Session.Frame.Safe _ _).exposedTail
  rw [Session.Frame.Book.step, if_pos ⟨fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩]
  exact mem_union_right _ (Uq.mem_filter'.2 ⟨mem_compl.2 (notMem_empty _), rfl⟩)
/-- It is shown once its party is corrupt, and it then gives the seed of the phase key. -/
theorem seed_opens (π : w.Pr) : sPlay seeds (reader (Φ := Φ) π) (fun b _ _ => b = true) = 1 := by
  refine sure seeds _ _ fun y => ?_
  have v : realRep seeds y [seize π] (.seedOf π) = some (phaseSeeds y.1.1.2 y.2 π) :=
    if_pos (seized seeds y π List.suffix_rfl)
  have k : ∀ xs, [seize π] <:+ xs → realRep seeds y xs (.play (.phaseSeed π)) = some (fruit y.1.1.2 y.2 π).1 :=
    fun xs e => (out_phase _ _ π).1.trans (if_pos (seized seeds y π e))
  simp only [reader, Tree.val, v]
  rw [k _ ((List.suffix_cons _ _).trans (List.suffix_cons _ _))]
  exact if_pos (decide_eq_true ⟨rfl, congrArg (fun o : Option Φ => some (y.2.2 (_, _, o.getD _)).1) v.symm⟩)
/-- Corrupts π's party, reads π's phase seed, and asks for a batch seed under it. -/
def hasher (π : w.Pr) (n : w.Name) : Prog (w.Seeded Φ) Seeded.Reply Bool :=
  .ask (seize π) fun _ => .ask (.seedOf π) fun v =>
    .ask (.batch (w.seed.attempt π) (w.seed.point π) (v.getD (choice inferInstance)) n) fun b =>
      .ret (decide (v.isSome ∧ b.isNone))
/-- A limit of the game: before the start the adversary holds the phase seed, and the oracle refuses it. -/
theorem batch_refused (π : w.Pr) (n : w.Name) : sPlay seeds (hasher (Φ := Φ) π n) (fun b _ _ => b = true) = 1 := by
  refine sure seeds _ _ fun y => ?_
  have v : realRep seeds y [seize π] (.seedOf π) = some (phaseSeeds y.1.1.2 y.2 π) :=
    if_pos (seized seeds y π List.suffix_rfl)
  have k : ∀ u, realRep seeds y [.seedOf π, seize π] (.batch (w.seed.attempt π) (w.seed.point π) u n) = none := by
    intro u
    simp only [realRep, shell, stAt, List.foldr, next, outer, front]
    refine if_pos ?_
    rw [if_neg (by exact id)]
    rfl
  simp only [hasher, Tree.val, v, k]
  simp
/-- Hashes the one phase seed at π's address, and compares the key that it gives with the key that π's join lists. -/
def guesser (π : w.Pr) : Prog (w.Seeded Unit) Seeded.Reply Bool := do
  let s : w.Ss ← askS (.key (w.seed.attempt π) (w.seed.point π) ())
  let v : Option (w.VK × w.VK) ← askS (.play (.seed (.signed (.verifyKey (.inl π)))))
  pure (decide (v.map (·.2) = some (w.key.keygen s).1))
/-- If phase seeds have one value, one call gives a seed of an honest process's phase key, and nobody is corrupt. -/
theorem needs_hidden_seed (π : w.Pr) : sPlay seeds (guesser π) (fun b _ _ => b = true) = 1 := by
  refine sure seeds _ _ fun y => if_pos (decide_eq_true ?_)
  simp only [realRep, shell, outer, front]
  rw [if_neg (by exact id)]
  rfl
/-- The term is small for seeds of 32 bytes, secrets of 64, 2^39 processes, 2^20 parties, 2^10 restarts and 2^64
calls. -/
theorem guesses_small (h0 : Fintype.card Φ = 2 ^ 256) (h1 : Fintype.card w.Gs = 2 ^ 256)
    (h2 : Fintype.card w.Lg = 2 ^ 512) (h3 : Fintype.card w.Pr ≤ 2 ^ 39) (h4 : Fintype.card w.P ≤ 2 ^ 20) :
    guesses w Φ (2 ^ 10) (2 ^ 64) ≤ 1 / 2 ^ 180 := by
  have a : (Fintype.card w.Pr : ℝ) ≤ 2 ^ 39 := by exact_mod_cast h3
  rw [guesses, h0]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  calc _ ≤ 1 / 2 ^ 181 + (2 ^ 64 + 2 ^ 39 : ℝ) * 2 ^ 10 / 2 ^ 256 := add_le_add (Seeded.guess_small h1 h2 h3 h4)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add le_rfl a) (by positivity)) (by positivity))
    _ ≤ _ := by norm_num

/-- An event that is sure with drawn seeds is sure with hashed ones. -/
theorem lift_sure (hl : w.keys.keys.limit = w.f) (𝒜 : w.Adversary) (E : Bool → KeysOpen.State w.Lb w.keys w.Dg → Prop)
    (h : play seeds 𝒜 (fun b _ σ => E b σ.2) = 1) :
    sPlay (Φ := Φ) seeds (𝒜.via fun x => askS (.play x)) (fun b _ σ => E b σ) = 1 := by
  have same : ∀ T φ X (p : w.Adversary) s, (Prod.fst <$> (p.via fun x => askS (Φ := Φ) (.play x)).serve
      (drawnHost T φ X) s).Same p := fun T φ X p => by
    induction p with
    | ret a => exact fun _ => .refl _
    | draw q k ih => exact fun s => .sample_right q fun a _ => ih a s
    | ask x k ih => intro s; cases x <;> exact .call_right _ fun a => ih a _
  have e : (toDrawn (Φ := Φ) (𝒜.via fun x => askS (.play x))).Same 𝒜 :=
    (Prog.Same.sample_right _ fun t _ => same _ _ _ 𝒜 none).trans (.sample_const _ _)
  have h1 : play seeds (toDrawn (Φ := Φ) (𝒜.via fun x => askS (.play x))) (fun b _ σ => E b σ.2) = 1 := by
    rw [← h]
    simp only [play, chance, World.inner, ((e.serve front (none, false)).map _) _]
  rw [play_eq _ fun b _ σ => E b σ, sim_eq hl _ (fun b _ σ => E b σ) fun _ _ _ _ => Iff.rfl, Tree.prob_toReal,
    Tree.mean, div_eq_one_iff_eq (by exact_mod_cast Fintype.card_ne_zero), ← card_univ, ← mul_one (#univ : ℝ),
    ← nsmul_eq_mul, ← sum_const, sum_eq_sum_iff_of_le fun y _ =>
      (ENNReal.toReal_mono ENNReal.one_ne_top (Tree.val_le_one ..)).trans_eq ENNReal.toReal_one] at h1
  rw [sPlay_eq, Tree.prob_toReal]
  refine (Tree.mean_congr fun y => Eq.trans (congrArg _ ?_) (h1 (((fun π => (fruit y.1.1.2 y.2 π).1, y.1.1.2), y.1.2),
    phaseSeeds y.1.1.2 y.2, fun π => (fruit y.1.1.2 y.2 π).2, y.2) (mem_univ _))).trans (Tree.mean_const 1)
  clear h h1 e
  generalize ([] : List (w.Seeded Φ)) = xs
  induction 𝒜 generalizing xs with
  | ret a => rfl
  | draw q k ih => exact tsum_congr fun b => congrArg _ (ih b xs)
  | ask x k ih => exact ih _ _
variable {C : Type} [Fintype C] (m : Timelock.Kem C) (Lb : Type) [Fintype Lb] (H H')
open Seed.Witness.EpochReal Seed.Witness.Session in
/-- The small world meets the premises. With hashed seeds a log that relays posts runs session and phase, a root of
keys becomes final with the flag true, and the challenge is answered exactly if the values give a key. Anyone can sign
in this world, so the event alone does not show that the parties acted. -/
theorem small_whole (l : Lb) : (Session.Real.Restarts (small m Lb H H' True).seed 1 ∧
    (small m Lb H H' True).keys.keys.limit = (small m Lb H H' True).f) ∧
      sPlay (w := small m Lb H H' True) (Φ := Φ) seeds ((opening (w := small m Lb H H' True) procOf () none () fun r =>
        .ask (.start r ()) fun _ => batch 1 none () (pts 4) l).via fun x => askS (.play x))
        (fun b _ σ => (∃ t, (t, true) ∈ σ.keys.fixed) ∧
        ∃ a, σ.keys.secret = some (some a) ∧ (b = true ↔ (secret (Phase.valsOf a ()).1).isSome)) = 1 :=
  ⟨⟨(small_fits m Lb H H' True).1.restarts, rfl⟩, lift_sure seeds rfl _ _ (EpochReal.small_whole m Lb H H' seeds l)⟩
end Seed.Witness.EpochSeeded
