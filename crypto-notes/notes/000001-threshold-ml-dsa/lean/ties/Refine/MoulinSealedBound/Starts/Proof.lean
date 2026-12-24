import Refine.MoulinSealedBound.Starts.Statement
import Refine.MoulinSealedBound.Fresh.Proof
import Refine.MoulinSealedBound.Witness.AtSize
import MoulinMajority.Sealed.OnBytes.Ids.Proof.Top
import MoulinMajority.Sealed.OnBytes.Ids.Proof.Starts
/-! # Few starts give few identifiers -/
noncomputable section
namespace Refine.MoulinSealedBound.Starts
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sessions (types)
open MoulinMajority.Sealed.OnBytes.Ids (Least Suffices)
open Refine.MoulinSealedBound.Fresh (Sound free)
open MoulinMajority.Sealed.OnBytes.Ids (Counts few ids led idsBy)
open Common.Threshold.Refused
set_option exponentiation.threshold 2100
variable {G : Setup} {V α : Type} {N : Setting G V}

theorem counts_serve {P} {o : Call G V → Bool} (ho : ∀ i run p task period seed pub t, (decodeParts task).bind (N.task pub) = some t → P i t →
    o (.step i run (.inr (.open p task period seed)))) (g) (p : Prog (Call G V) Call.Reply α) : ∀ L n k (c : Config (onBytes N)), Sound p L → Law.Calls o p n → Counts P c k →
    ∀ r ∈ (fixed g ((p.via (passed N)).serve (Model.static fun c => c.T - 1 : Model (onBytes N)).answer c)).support, #(idsBy P (asRead r.2).log) ≤ k + n := by
  induction p with
  | ret a => exact fun _ _ _ c _ _ h r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact h.card.trans (Nat.le_add_right ..)
  | draw q k ih => exact fun L n _ c s f h r m => let ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b L n _ c (s b mb) (f b mb) h r m
  | ask x f ih =>
    intro L n k c s u h r m
    have less := Nat.add_le_add_left (Nat.sub_le n (o x).toNat) k
    cases x with
    | ora z => exact (ih _ _ _ _ c (s.2.2 _) (u.2 _) h r m).trans less
    | fn z => exact (ih _ _ _ _ c (s.2.2 _) (u.2 _) h r m).trans less
    | step i run x =>
      by_cases short : Short x
      swap
      · simp only [Prog.via, passed, if_neg short] at m; exact (ih _ _ _ _ c (s.2.2 none) (u.2 _) h r m).trans less
      simp only [Prog.via, passed, if_pos short] at m
      obtain ⟨y, my, m⟩ := (PMF.mem_support_bind_iff ..).1 (Hop.fixed_bind .. ▸ m :)
      have := ih _ _ _ _ y.2 (s.2.2 _) (u.2 _) (leaves_at (h.step (w := (o (.step i run x)).toNat) (fun p p' e => s.1 i run p p' (e ▸ rfl))
        fun p task period seed pub t e a b => by rw [e, ho i run p task period seed pub t a b]; rfl) y my) r m
      have := u.1
      omega
theorem free_few (K r) (hN : Suits N) (hK : Refine.Moulin.Sized K) {win : Goal (layered N.form) α} (hw : Reads win) {A : Adversary G V α} {M S T} (s : Paced N A M S T) :
    free N K r win A ≤ reach N (few S T win) (lifted N A) + forkOnce N (lifted N A) := by
  refine le_trans (upper_le K r _ _ fun d e => (play_le onlinePart batch_holds hN hK hw (fun _ => True) A e).trans ?_) (once_within G V α N (few S T win) _ hN.laid.ok)
  simp only [Model.game, Model.play, Hop.fixed_bind, PMF.bind_bind]
  rw [← avg_true, ← avg_true, avg_bind, avg_bind]
  refine Hop.avg_le_avg fun y my => ?_
  rw [avg_bind, avg_bind]
  refine Hop.avg_le_avg fun z m => le_of_eq ?_
  rw [lifted_eq] at m
  have d₀ (i) : draws (N := N) ⟨y.1, G.corrupt.toList.map .corrupt⟩ i = [] := List.filterMap_eq_nil_iff.2 fun e u => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 u; rfl
  have once := Fresh.once_serve _ _ _ _ (s.2 _).2.2 ⟨fun _ _ _ _ _ _ v => by simp at v, fun i => d₀ i ▸ List.nodup_nil⟩ (fun i z v => nomatch d₀ i ▸ v) z m
  have blank (i) : (y.2.1 i).2 = {} := leaves_at (leaves_via (Sealed.OnBytes.Ids.setup_blank N.form) _) y my i
  have first (P) : Counts (N := N) P ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, y.2.1, y.2.2⟩ 0 := by
    refine ⟨fun i => blank i ▸ nofun, [], fun j p t o v => by simp [Sealed.OnBytes.Ids.views, blank] at v, ?_⟩
    simp [idsBy, asRead]
  have a := counts_serve (P := fun _ _ => True) (o := opens) (fun _ _ _ _ _ _ _ _ _ _ => rfl) _ _ _ _ _ _ (s.2 _).2.2 (s.2 _).1 (first _) z m
  have b := counts_serve (P := Least) (o := leads N) (fun _ _ _ _ _ _ pub t u v => decide_eq_true ⟨pub, t, u, v⟩) _ _ _ _ _ _ (s.2 _).2.2 (s.2 _).2.1 (first _) z m
  rw [zero_add, ← Sealed.OnBytes.Ids.ids_eq] at a
  rw [zero_add, ← Sealed.OnBytes.Ids.led_eq] at b
  simp only [few, eq_true once, eq_true a, eq_true b, and_true, bind_pure]
theorem few_voided (S T) (win : Goal (layered N.form) α) : few S T win.voided = (few S T win).voided := by
  have a (P) (w : Log (layered N.form)) : idsBy P w.voided = idsBy P w := by
    simp only [idsBy, Log.voided, List.filterMap_map]
    refine congrArg List.toFinset (List.filterMap_congr fun e _ => ?_)
    rcases e with ⟨_, _, _, ⟨_, _ | _⟩, _⟩ | _ <;> rfl
  funext x g
  simp only [few, Goal.voided, Sealed.OnBytes.Ids.ids_eq, Sealed.OnBytes.Ids.led_eq, a]
theorem two : (2 : ℝ) / 2 ^ 2000 = 1 / 2 ^ 2000 + 1 / 2 ^ 2000 := by ring
theorem unforgeable : Unforgeable := fun G V N K r n₀ M₀ S₀ S T n M level A hN hK f a p => by
  intro c
  have h₁ := free_few K r hN hK (Refused.Proof.reads_voided (reads_forged level)) p
  rw [few_voided, Refused.Proof.reach_voided] at h₁
  have h₂ := Sealed.OnBytes.Ids.forgery_few level f hN.apart (swap_oracles (lifted_calls a)) (swap_sends (lifted_sends p.1))
  have h₃ := (fork_rare G V _ N M f.1 hN.apart).1 n _ (lifted_calls a) (lifted_sends p.1)
  linarith [two]
theorem secret : Secret := fun G V N K r n₀ M₀ S₀ S T n M pre A hN hK f a p => by
  intro c
  have h₁ := free_few K r hN hK reads_found p
  have h₂ := Sealed.OnBytes.Ids.secret_few pre f hN.apart (lifted_calls a) (lifted_sends p.1)
  have h₃ := (fork_rare G V _ N M f.1 hN.apart).1 n _ (lifted_calls a) (lifted_sends p.1)
  linarith [two]
theorem quantum : UnforgeableQuantum := fun G V N K r n₀ M₀ S₀ S T n d h M level A hN hK f a p => by
  intro L v c
  have gains := lifted_gains (N := N) p.1 ((Hop.meets _ _ _ _ Call.isOra).2 A n d h a)
  have h₁ := free_few K r hN hK (Refused.Proof.reads_voided (reads_forged level)) p
  rw [few_voided, Refused.Proof.reach_voided] at h₁
  have h₂ := (Real.sqrt_le_iff.1 (Sealed.OnBytes.Ids.forgery_few_by level f hN.apart (swap_gains (lifted_sends p.1) gains) (swap_sends (lifted_sends p.1)))).2
  have h₃ := (fork_rare G V _ N M f.1 hN.apart).2 n d h _ gains (lifted_sends p.1)
  linarith
theorem secretQuantum : SecretQuantum := fun G V N K r n₀ M₀ S₀ S T n d h M pre A hN hK f a p => by
  intro L v c
  have gains := lifted_gains (N := N) p.1 ((Hop.meets _ _ _ _ Call.isOra).2 A n d h a)
  have h₁ := free_few K r hN hK reads_found p
  have h₂ := (Real.sqrt_le_iff.1 (Sealed.OnBytes.Ids.secret_few_by pre f hN.apart gains (lifted_sends p.1))).2
  have h₃ := (fork_rare G V _ N M f.1 hN.apart).2 n d h _ gains (lifted_sends p.1)
  linarith
theorem sized_fits {r} (hr : r ≤ 2048) (z) : Suffices (sizedSetting r z).form (2 ^ 39) (2 ^ 39) (2 ^ 39) (2 ^ 64 - 1) (2 ^ 59 - 1) (2 ^ 128 + 4 * 2 ^ 72) (2 ^ 72) := by
  let N := sizedSetting r z
  have lift {c : Move (sized r) → Bool} {n} (u : Law.Calls c (Live.FaithfulState.keygenRuns (G := sized r) (Live.oneSession 0 r 32 z [] ∅) (⟨0, by decide⟩ : Fin 25) r { left := 1 }) n) :
      Law.Calls c N.form.driver n :=
    Law.calls_map (p := N.driver) (f := fun r => (r.1, fun k => r.2 k && decide (k.committee = N.home))) |>.2 (Law.calls_map.2 u)
  have all := (Live.cost_keyed (Live.oneSession (G := sized r) 0 r 32 z [] ∅) (⟨0, by decide⟩ : Fin 25) r { left := 1 } ⟨trivial, fun _ => trivial⟩).calls
  have calls (c : Move (sized r) → Bool) : Law.Calls c N.form.driver (2 ^ 39) :=
    lift (Law.calls_mono (calls_all c all) (by show r * ((150 * 25 + 4150) * (1024 * (25 + 1))) ≤ _; omega))
  exact ⟨sized_ok, ⟨lift (Live.batchless_keyed ..), calls _, calls _, calls _, by norm_num [sized], by norm_num [sized], by norm_num [sized]⟩,
    ⟨by show r ≤ _; omega, by norm_num [sized], by norm_num [sized], by norm_num [Sealed.OnBytes.moves]⟩, by norm_num [own, sized]⟩
theorem sized_bound {r} (hr : r ≤ 2048) (z) (suits : Suits (sizedSetting r z)) : let N := sizedSetting r z
    ∀ K rest (level : Fin 5) A (Y : ℝ), Refine.Moulin.Sized K → (∀ i, Law.Calls Call.isOra (A i) (2 ^ 128)) → Paced N A (2 ^ 72) (2 ^ 64 - 1) (2 ^ 59 - 1) →
    (∀ κ < r, World.rom.nma65 true (forger _ κ ((unlayer N.form).run ((relay N _).run ((onBytes N).swap.run (lifted N A))))) ≤ Y) →
    free N K rest ((model N.form).unapproved level).voided A ≤ r * (1.07 * (Y + 1 / 2 ^ 383) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133) + 1 / 2 ^ 177 := by
  intro N K rest level A Y hK a m hY
  refine (unforgeable _ _ N K rest _ _ _ _ _ _ _ level A suits hK (sized_fits hr z) a m).trans ?_
  have s : ∑ κ ∈ range r, (1.07 * (World.rom.nma65 true (forger _ κ ((unlayer N.form).run ((relay N _).run ((onBytes N).swap.run (lifted N A))))) +
      fixedPoint (2 ^ 128 + 4 * 2 ^ 72 + 2 ^ 39 + own (sized r) (2 ^ 72)) (Sealed.OnBytes.moves (2 ^ 39) (2 ^ 72))) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133) ≤
      r * (1.07 * (Y + 1 / 2 ^ 383) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133) := by
    refine (sum_le_card_nsmul _ _ _ fun κ mκ => ?_).trans_eq (by rw [card_range, nsmul_eq_mul])
    have : fixedPoint (2 ^ 128 + 4 * 2 ^ 72 + 2 ^ 39 + own (sized r) (2 ^ 72)) (Sealed.OnBytes.moves (2 ^ 39) (2 ^ 72)) ≤ 1 / 2 ^ 383 := by
      norm_num [fixedPoint, own, sized, Sealed.OnBytes.moves]
    have y := hY κ (mem_range.1 mκ)
    gcongr
    exact add_nonneg (nma_nonneg _) (div_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) zero_le_two))) (pow_nonneg zero_le_two _))
  have t : ((sized r).maxRuns : ℝ) / 2 ^ 329 + MoulinMajority.collision (2 ^ 128 + 4 * 2 ^ 72 + 2 ^ 39 + own (sized r) (2 ^ 72)) (Sealed.OnBytes.moves (2 ^ 39) (2 ^ 72)) +
      addedTerm (.counted (2 ^ 128 + 4 * 2 ^ 72)) (sized r) (2 ^ 39 + own (sized r) (2 ^ 72)) (2 ^ 72) + forkTerm (.counted (2 ^ 128 + 4 * 2 ^ 72)) (sized r) (2 ^ 72) +
      2 / 2 ^ 2000 ≤ 1 / 2 ^ 177 := by
    unfold MoulinMajority.collision addedTerm forkTerm own secrets Sealed.OnBytes.moves
    dsimp only [Gains.counted, sized]
    norm_num
  unfold loss
  show _ + ∑ κ ∈ range r, _ + _ + _ + _ + _ ≤ _
  linarith
theorem sized_suits {r} (wide : System.Platform.numBits = 64) (z) : Suits (sizedSetting r z) :=
  ⟨sized_laid, by rw [show (sizedSetting r z).home = 0 from rfl, sized_all, sized_card]; exact sized_formed, fun _ => List.length_ofFn, wide⟩
theorem atSize_of {r} (hr : r ≤ 2048) {ε ε' : ℝ} (h : ∀ z, Live.KeyEnds (Live.oneSession (G := sized r) 0 r 32 z [] ∅) 0 ε') (e : ε' + checkError (sized r) ≤ ε) :
    AtSizeOf r ε := fun wide z =>
  ⟨sizedSetting r z, _, _, _, rfl, sized_suits wide z, sized_fits hr z, (fails_le (h z)).trans e, sized_bound hr z (sized_suits wide z)⟩
theorem atSize : AtSize := by
  refine atSize_of le_rfl (fun z => Live.keygen_figure _ _ 0 sized_ok (sized_room le_rfl z) sized_ne rfl) ?_
  have := ratio_le (G := sized 2048) (by norm_num [sized]) (by norm_num [sized])
  have c : checkError (sized 2048) = 1 / 2 ^ 259 := by norm_num [checkError, sized]
  rw [c, add_div]
  have : samplerFactor (sized 2048) / 2 ^ 90 ≤ 1.001 / 2 ^ 90 := by gcongr
  norm_num at this ⊢; linarith
end Refine.MoulinSealedBound.Starts
