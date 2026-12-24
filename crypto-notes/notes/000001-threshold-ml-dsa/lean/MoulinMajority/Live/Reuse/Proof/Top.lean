import MoulinMajority.Live.Reuse.Statement
import MoulinMajority.Live.Packed.Proof.Top
import MoulinMajority.Live.Thief.Proof.Game
/-! # Two answers on one nonce show the share of the key -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Live.Reuse
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Thief (OneMore Single forgesWith newMessage place)
variable {G : Setup} {α β : Type} {R : Finset (Party G)} {A : Mat} {key : KeyInfo} {s : State G} {k : Pair}

theorem serve_plain (p : Prog (Move G) Move.Reply β) (z : GameState G) :
    (p.via fun x => call (R := Act.Reply) (Act.move x)).serve Act.answer z = p.serve Threshold.core z := by
  induction p generalizing z with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b z)
  | ask x k ih => exact congrArg (Prog.bind (Threshold.core x z)) (funext fun r => ih r.1 r.2)
theorem serve_calls (p : X β) (z : GameState G) :
    (p.via fun y => call (R := Act.Reply) (Act.move (.online (.ora y)))).serve Act.answer z = (·, z) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem same : Same := fun G A => by
  rw [broken, MoulinMajority.forgery, game, chance_on, chance_on, Hop.play, Hop.play, pure_bind, pure_bind]
  dsimp only
  rw [plain, serve_plain]
/-- The key from the two answers, and from the stored shares modulo q. -/
def fromAnswers (R : Finset (Party G)) (A : Mat) (key : KeyInfo) (s : State G) : Pair :=
  keyOf R A key.t ((2⁻¹ : Fq) • (response key 0 (signs 1) s - response key 0 (signs (-1)) s))
def fromStore (R : Finset (Party G)) (A : Mat) (key : KeyInfo) (s : State G) : Pair := keyOf R A key.t fun j k => (Thief.read R key s j k).2
theorem balls : Ball (signs 1) ∧ Ball (signs (-1)) := by unfold Ball; decide +kernel
theorem half (v : Vec 5 Fq) (k) : 2⁻¹ * (scale (signs 1) v k - scale (signs (-1)) v k) = v k := by
  have e : signs 1 = signs (-1) + Pi.single 0 1 + Pi.single 0 1 := funext fun k => by by_cases h : k = 0 <;> simp [signs, h]
  rw [e, add_scale, add_scale, one_scale, Pi.add_apply, Pi.add_apply, add_assoc, add_sub_cancel_left, ← two_mul, inv_mul_cancel_left₀ (by decide)]
attribute [local irreducible] Thief.sign KeyOnly.stock keyOf response in
theorem in_game (D : Driver G) (R N) : (game (forgesWith (fromAnswers R) N)).chance (network D 1) ≤ (broken G).chance (forger D R N) := by
  rw [broken, game, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Threshold.lazy_mono fun g => ?_)
  rw [Hop.play, Hop.play, pure_bind, pure_bind]
  dsimp only
  rw [forger, Common.serve_seq, plain, serve_plain, LawfulMonad.bind_assoc, fixed_bind, fixed_bind, bind_true, bind_true]
  refine avg_le_avg fun r _ => ?_
  have e : (r.2.2.stored.map fun x => (x.1, x.2.1)).findIdx (·.2 = r.1.1.1) = place r.1.1.1 r.2.2 := by rw [List.findIdx_map]; rfl
  have an (b) (h : Ball (signs b)) : Act.answer (.challenge r.1.1.1 0 (signs b)) r.2 = pure (response r.1.1.1 0 (signs b) r.2.2, r.2) := by
    rw [Act.answer, if_pos h]
  rw [Common.serve_seq, show Prog.serve Act.answer (call (Act.challenge r.1.1.1 0 (signs 1))) r.2 = Act.answer (.challenge r.1.1.1 0 (signs 1)) r.2 from rfl, an _ balls.1, pure_bind,
    Common.serve_seq, show Prog.serve Act.answer (call (Act.challenge r.1.1.1 0 (signs (-1)))) r.2 = Act.answer (.challenge r.1.1.1 0 (signs (-1))) r.2 from rfl, an _ balls.2, pure_bind]
  change _ ≤ fixed g (Prog.serve Act.answer (((call (Ora.a r.1.1.1.rho) >>= fun A => Thief.sign (G := G) (.keygen r.1.1.1.committee) r.1.1.1.rho A
    (fromAnswers R A r.1.1.1 r.2.2) (newMessage r.2.2) N).via fun z => call (R := Act.Reply) (Act.move (.online (.ora z)))) >>= fun σ =>
      pure (σ.elim (Win.key 0 0) (.forged ((r.2.2.stored.map fun x => (x.1, x.2.1)).findIdx (·.2 = r.1.1.1)) (newMessage r.2.2)))) r.2 >>= _) true
  rw [Common.serve_seq, serve_calls, e, forgesWith, ← LawfulMonad.bind_assoc (call _), bind_map_left, LawfulMonad.bind_assoc _ _ (fun r : Win × GameState G => _)]
  generalize (call (Ora.a r.1.1.1.rho) >>= fun A => Thief.sign (G := G) (.keygen r.1.1.1.committee) r.1.1.1.rho A (fromAnswers R A r.1.1.1 r.2.2) (newMessage r.2.2) N) = p
  rw [fixed_bind, fixed_bind, bind_true, bind_true]
  refine avg_le_avg fun σ _ => ?_
  cases σ with
  | none => exact (show (PMF.pure false : PMF Bool) true = 0 by simp).trans_le zero_le
  | some σ => exact le_rfl

theorem store_key (hG : G.Ok) (one : Single s) (more : OneMore G key.committee R) (h : s.Consistent A key k) : fromStore R A key s = k := by
  have e := Thief.through_read hG one more h
  have s₁ : (fun n : Fin (5 * 256) => ∑ j ∈ R, (MoulinMajority.weight G.point R j 0).2 * (Thief.read R key s j n).2) = modq k.1 := funext fun n => by
    rw [← plain_q (G.params key.committee).row k n, ← e]; simp [through, Finset.sum_apply, Prod.snd_sum]
  have big : 4 ≤ q / 2 := by decide
  rw [fromStore, keyOf, s₁, ← h.2.2.1, Common.image, add_sub_cancel_left, Common.centred_modq _ (h.1.1.trans big), Common.centred_modq _ (h.1.2.trans big)]
theorem answers_eq {w : World G} {g ds} (W : Well w g s ds) (out : Disjoint R G.corrupt)
    (ready : ∀ j ∈ R, ∃ a ∈ s.runs, a.party = j ∧ ∃ p, a.result = some (some p) ∧ p.key = key) : fromAnswers R A key s = fromStore R A key s := by
  have e : ∀ j ∈ R, ((2⁻¹ : Fq) • (response key 0 (signs 1) s - response key 0 (signs (-1)) s)) j = fun k : Fin (5 * 256) => (Thief.read R key s j k).2 := fun j hj => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 (let ⟨a, h, h'⟩ := ready j hj; ⟨a, h, decide_eq_true h'⟩) :
      (s.runs.find? fun a => a.party = j ∧ ∃ p, a.result = some (some p) ∧ p.key = key).isSome)
    obtain ⟨rfl, p, hp, rfl⟩ : a.party = j ∧ ∃ p, a.result = some (some p) ∧ p.key = key := by simpa using List.find?_some ha
    obtain ⟨C, hC, F⟩ := W.tidy.runs a (List.mem_of_find?_eq_some ha)
    obtain ⟨-, -, -, S, key, K, ht, rfl, -⟩ := F.kept p hp
    rw [Option.mem_def, Up.crowds_get] at hC
    obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.1 hC
    have ht : D.base.afterCommit.task = .batch S p.key K := ht
    have ht' : D.base.task.afterCommit = .batch S p.key K := (Transcript.after_t _).symm.trans ht
    have seat : a.party ∈ S := by
      have := (mem_sdiff.1 F.under.2.1).1
      simpa [Crowd.t, Up.crowdOf, ht', Task.parties, Task.receivers] using this
    have held := (W.keys _ D hD).1 a.party (by rw [ht]; exact mem_sdiff.2 ⟨seat, disjoint_left.1 out hj⟩)
    obtain ⟨u, hu⟩ := F.own
    have own : a.own.2 .key = Thief.read R p.key s a.party := by
      rw [ht, State.share, if_pos (show a.party ∈ (Task.batch S p.key K).parties from seat)] at held
      obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 held
      rw [hu, Thief.read, if_pos hj, hy, Option.elim, e]
      simp [Up.crowdOf, fill, ht']
    funext k
    simp only [response, ha, Option.elim, Pi.smul_apply, Pi.sub_apply, own, smul_eq_mul, add_sub_add_left_eq_sub, half]
  rw [fromAnswers, fromStore, keyOf, keyOf]
  rw [show (fun k => ∑ j ∈ R, (MoulinMajority.weight G.point R j 0).2 * ((2⁻¹ : Fq) • (response key 0 (signs 1) s - response key 0 (signs (-1)) s)) j k) =
    fun k : Fin (5 * 256) => ∑ j ∈ R, (MoulinMajority.weight G.point R j 0).2 * (Thief.read R key s j k).2 from funext fun k => sum_congr rfl fun j hj => by rw [e j hj]]
theorem split (A : Adversary G α) {l l' l'' : α → GameState G → X Bool} (h : ∀ g a z, fixed g (l a z) true ≤ fixed g (l' a z) true + fixed g (l'' a z) true) :
    (Correct.watched l).chance A ≤ (Correct.watched l').chance A + (Correct.watched l'').chance A := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  exact Shared.Gauss.Four.last_le Ora.law (f := pure ((), GameState.init)) (h := Threshold.core) (fun _ _ => True) (fun _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun g a z _ => h g a z) A
theorem answers_serve (hG : G.Ok) (D : Driver G) (N) (out : Disjoint R G.corrupt)
    (sub : ∀ key : KeyInfo, key.committee = D.committee → R ⊆ (Packed.first key D.size : Task G).signers) :
    (game (forgesWith (fromStore R) N)).chance (network D 1) ≤
      (game (forgesWith (fromAnswers R) N)).chance (network D 1) + (Packed.fails G D + checkError G) := by
  let Good (o : Output G) (z : GameState G) := o.1.1.committee = D.committee ∧ Packed.Ready (Packed.first o.1.1 D.size) o.1.1 z
  let Off (o : Output G) (z : GameState G) := ∃ A, fromAnswers R A o.1.1 z.2 ≠ fromStore R A o.1.1 z.2
  have a := split (network D 1) (l := fun o z => forgesWith (fromStore R) N o z.2) (l' := fun o z => forgesWith (fromAnswers R) N o z.2)
    (l'' := fun o z => pure (decide (Off o z))) fun g o z => by
      by_cases h : Off o z
      · exact le_add_left ((PMF.coe_le_one ..).trans_eq (by simp [h]))
      · refine le_add_right (le_of_eq ?_)
        simp only [forgesWith, fun A => not_not.1 (not_exists.1 h A)]
  have b := split (network D 1) (l := fun o z => pure (decide (Off o z))) (l' := fun o z => pure (decide ¬ Good o z))
    (l'' := fun o z => pure (decide (Good o z ∧ Off o z))) fun g o z => by by_cases h : Off o z <;> by_cases h' : Good o z <;> simp [h, h']
  have c := Correct.chance_le hG (fun o z => pure (decide (Good o z ∧ Off o z))) (network D 1) false fun g o z hz kept _ => by
    suffices h : ¬ (Good o (Correct.drop z) ∧ Off o (Correct.drop z)) by simp [h]
    rintro ⟨good, A, ne⟩
    obtain ⟨ds, W, -⟩ := Correct.inv hG Correct.logged_carried hz kept
    exact ne (answers_eq W out fun j hj => let ⟨a, ha, e, _, h⟩ := good.2.2.2 j (mem_sdiff.2 ⟨sub _ good.1 hj, disjoint_left.1 out hj⟩); ⟨a, ha, e, h⟩)
  simp only [Bool.false_eq_true, if_false, add_zero] at c
  exact a.trans (add_le_add le_rfl (b.trans (add_le_add le_rfl c)))
set_option exponentiation.threshold 600 in
theorem atCaps : AtCaps := by
  obtain ⟨G, ok, room, -, sz, hn, -, all, t, eight, f8⟩ := roomAtCaps
  let W := (((G.members 0).sort (· ≤ ·)).take 17).toFinset
  have sub : W ⊆ G.members 0 := fun j hj => (mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hj))
  have card : #W = 17 := by rw [List.toFinset_card_of_nodup ((sort_nodup ..).sublist (List.take_sublist ..)), List.length_take, length_sort, all]; rfl
  obtain ⟨R, hR, nine⟩ := exists_subset_card_eq (s := W \ G.corrupt) (n := 9) (by
    have := card_sdiff_add_card_inter W G.corrupt; have := card_le_card (inter_subset_inter_right (u := G.corrupt) sub); omega)
  have more : OneMore G 0 R := ⟨hR.trans (sdiff_subset_sdiff sub (Subset.refl _)), by rw [nine, f8]⟩
  refine ⟨G, ok, sz, hn, all, t, eight, Packed.first_at all t, R, more, fun z => le_trans ?_ (in_game _ R _)⟩
  let D : Driver G := Packed.driver 0 256 32 z
  have rm : Room G D.committee D.runs 1 := ⟨le_trans (Nat.mul_le_mul_right _ (by show 256 + 1 ≤ _; omega)) room.runCap, le_trans (by show 256 ≤ _; omega) room.keyCap,
    le_trans (by omega) room.batchCap, le_trans (by omega) room.attemptCap⟩
  have a := Thief.forgery_with D 1 (2 ^ 22) ok rm rfl more (ex := fromStore R) (fun _ _ _ _ => rfl) fun _ _ _ _ => store_key ok
  have b := answers_serve ok D (2 ^ 22) (disjoint_left.2 fun j hj => (mem_sdiff.1 (hR hj)).2) fun key home => by
    rw [show D.size = 32 from rfl, Packed.first_at all t key home]; exact hR.trans sdiff_subset
  have c := Packed.loads_of ok rm (fun _ => rfl) rfl (Hints.key_ends D 1 ok rm (Thief.members_of more) rfl)
  have d := Thief.figure sz hn (n := 1) (by norm_num)
  have e := Packed.end_le
  have r := ratio_le sz.1 sz.2.1
  have mk : (G.maxKeys : ℝ) / 2 ^ 146 ≤ 2 ^ 23 / 2 ^ 146 := div_le_div_of_nonneg_right (by exact_mod_cast sz.1) (by positivity)
  have ce : checkError G ≤ 2 ^ 90 / 2 ^ 329 := div_le_div_of_nonneg_right (by exact_mod_cast sz.2.2.2) (by positivity)
  have a' := (sub_le_sub_left d 1).trans a
  clear a d
  generalize (2 : ℝ) / 2 ^ (22.88 : ℝ) = x at c e
  norm_num at a' b c e r mk ce ⊢
  linarith
end MoulinMajority.Live.Reuse
