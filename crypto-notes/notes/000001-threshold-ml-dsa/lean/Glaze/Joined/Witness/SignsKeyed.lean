import Glaze.Joined.Statement.SignsKeyed
import Glaze.Joined.Proof.Runs.OnEngine
import Glaze.Joined.Proof.Wire.HonestMain
import Glaze.Joined.Witness.KeyTests
/-! # The joined form: the top game signs under each dealt key -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Function Classical JointTest _root_.Glaze.Game.Joined.Run Game.Run Seeded
open Finset hiding image pi

theorem direct {Γ : Setting} {S : Session Γ} {D : S.Driver} {Qa Qs kept} {J : Job Γ} {last R} (lines : Γ.OnLines) (spec : Γ.R = .spec) (sound : Γ.Sound R)
    (long : J.B.file.length = 619072) (fits : J.Fits Qa Qs) (B : 0 < J.B.blocks) (hl : last ∈ J.S) (plays : ∀ name, D.Plays J.id J.S { J.B with name }.bare) :
    SignsDirect D J Qa Qs kept last := by
  intro a even d hd
  obtain ⟨J', e⟩ : ∃ J' : Job Γ, J' = { J with B := { J.B with name := 0 } } := ⟨_, rfl⟩
  have fits' : J'.Fits Qa Qs := e ▸ fits
  obtain ⟨g₃, sup₃, rig, calm, free⟩ := exists_rigged J'
  obtain ⟨g₂, sup₂, x, hx, y, hy, σ, signs⟩ := exists_path lines sound (spec ▸ specFigured _ (lines.2 _)) (by norm_num) fits' (e ▸ B) (k := (a, image a.2 d.secret)) even hd keeps_flat
  obtain ⟨z₀, start, z₁, z₂, u, made, took, sum, rest⟩ := (show D.Plays J'.id J'.S J'.B.bare from e ▸ plays 0) (· ∈ (∅ : Finset _)) Finset.notMem_empty (inOrder J'.S)
    ((List.nodup_finRange _).filter _) (by simp [inOrder]) x hx
  let G : Table₄ Γ := fun | .inl x => g₂ (.inl x) | .inr (.inl z) => g₂ (.inr z) | .inr (.inr z) => g₃ z
  have two : G.two = g₂ := funext fun | .inl _ | .inr _ => rfl
  obtain ⟨s, m⟩ := lead_mem (T := teller _ D J') (K := 0) (last := last) rig (calm _) free lines fits' (e ▸ B)
    (fun s i b => (spec ▸ nearHaarTamed _ Pingo.Scores.specNearHaar : Tamed Γ.R) _ (sup₂ (.inr (.inr (.turn s i b))))) (shorts sound fits' hd) made sum took rest y hy _ signs
  rw [← two] at m
  obtain ⟨_, ok⟩ := (valid_lead₂ (h := hosting G _ D J') (fun _ _ => rfl) last _).support m
  have win := pos_of_fixed_random (ν := laws₇ (argued Γ S)) (g := withNames G) (by
    rintro ((x | (x | x) | x) | _ | _ | _ | _)
    exacts [sup₂ (.inl x), sup₂ (.inr (.inl x)), sup₂ (.inr (.inr x)), sup₃ x, PMF.mem_support_uniformOfFintype (α := Dig) _,
      Set.Nonempty.some_mem _, PMF.mem_support_uniformOfFintype (α := Dig) _, PMF.mem_support_uniformOfFintype (α := Dig) _]) _ _
    ((mem_returns (F := fun ok k => ok ∧ k = (a, image a.2 d.secret)) _ _ fun _ _ => (fixed_below _).trans (verify₃ G ..)).2 ⟨_, σ, play_mem (kept := kept) long fits hl e hd start m, e ▸ ok σ rfl, rfl⟩)
  exact ENNReal.toReal_pos win (PMF.apply_ne_top _ _)
theorem underEach {Γ : Setting} {S : Session Γ} {D : S.Driver} {oneKey n Qa Qs kept} {J : Job Γ} {last R} (pos : 0 < n) (sound : Γ.Sound R) (h : SignsDirect D J Qa Qs kept last) :
    SignsDirect D J Qa Qs kept last ∧ SignsUnderEach D J oneKey n Qa Qs kept last := by
  refine ⟨h, fun a even d hd => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  have win := (ENNReal.toReal_pos_iff.1 (h a even d hd)).1.ne'
  refine ENNReal.toReal_pos (fun z => ?_) (PMF.apply_ne_top _ _)
  have := first_le (B := begins Γ S) (oneKey := oneKey) (D := n) (model₇ _ Qa Qs) (.random (laws₇ _)) ∅ (returns J.M fun ok k => ok ∧ k = (a, image a.2 d.secret)) (driving D J kept last)
    (win' := returns J.M fun ok k => ok ∧ k = (a, image a.2 d.secret)) (fun a g => by cases a; exacts [rfl, (via_map ..).symm]) rfl
  exact mul_ne_zero (fun z => by simpa [z] using sound.rate) win (le_zero_iff.1 (this.trans_eq z))
theorem signsKeyed : SignsKeyed := by
  intro Γ r oneKey d Qa Qs kept J last R pos lines spec sound long fits B hl Both
  have few := (lines_signers _ (lines.2 J.B.row)).2.1.trans fits.1.ge
  have small := (Nat.le_mul_of_pos_right J.B.blocks (lines_signers _ (lines.2 J.B.row)).2.2).trans_lt fits.2.1
  exact ⟨underEach pos sound (direct lines spec sound long fits B hl fun _ => earlyPlays Γ _ _ _ ⟨last, hl⟩ fits.1 fits.2.1), fun runs row ok =>
    ⟨underEach pos sound (direct lines spec sound long fits B hl fun _ => OnEngine.plays Γ r _ _ _ lines runs few fits.1 row small rfl ok),
      fun Φ => underEach pos sound (direct lines spec sound long fits B hl fun _ => OnEngine.Wire.Honest.playable Γ Φ r _ _ _ lines runs few fits.1 row small rfl ok)⟩⟩

/-- The deal of `Check.witness` with one piece that is not zero. -/
def keyed {ρ : Row} (U : PieceSet ρ) : Deal ρ := ⟨Pi.single U (Check.spike 1 0), (Check.witness ρ).estimate⟩
theorem keyed_numbers : ∀ L ∈ lines, (∀ k ∈ List.range 26, let a := Check.left L (Check.sizes L.T).1 + (L.D / k : ℕ); let b := Check.left L (Check.sizes L.T).2; let g := Check.level L a b
      0 ≤ 2 * L.follow.half - 2 ^ 72 / 10 ^ 6 - 2 ^ 12 - 49 * g ∧ (0 ≤ Check.aim L g ∧ Check.aim L g ≤ 2 ^ 46) ∧ 49 * (Check.aim L g / 2 ^ 32 + 2) ^ 2 ≤ L.follow.b ^ 2) ∧
    0 ≤ Check.left L (Check.sizes L.T).1 ∧ L.N ≤ 25 ∧ L.D ≤ 2520 ∧ L.groups ≠ [] ∧ ∀ x ∈ [L.width.1, L.width.2], 0 < L.piece x ∧ (∀ a ∈ L.groups, 0 < L.variance x a) ∧
      ∀ a ∈ L.α₀, 0 < L.m * L.variance x (a / L.m) := by decide +kernel
theorem keyed_mem {ρ : Row} (U : PieceSet ρ) (ne : ρ.groups ≠ []) (v : ∀ x ∈ [ρ.width.1, ρ.width.2], 0 < ρ.piece x ∧ (∀ a ∈ ρ.groups, 0 < ρ.variance x a) ∧ ∀ a ∈ ρ.α₀, 0 < ρ.m * ρ.variance x (a / ρ.m)) :
    keyed U ∈ (deal ρ).support := by
  refine (PMF.mem_support_bind_iff ..).2 ⟨(keyed U).piece, ?_, (PMF.mem_support_bind_iff ..).2 ⟨(keyed U).estimate, ?_, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
  all_goals rw [PMF.mem_support_iff, indep_apply]
  · exact prod_ne_zero_iff.2 fun _ _ => Check.wide_full _ (v _ (by simp)).1 (v _ (by simp)).1 _
  refine prod_ne_zero_iff.2 fun G _ => ?_
  cases n : ρ.noise G with
  | none =>
    refine (PMF.mem_support_pure_iff ..).2 (if_neg fun e => ?_)
    rw [Row.noise, if_neg fun z => by simp [z] at e, e] at n
    exact ne (List.length_eq_zero_iff.1 (Nat.le_zero.1 (List.getElem?_eq_none_iff.1 n)))
  | some a =>
    have pos (x) (m : x ∈ [ρ.width.1, ρ.width.2]) : 0 < ρ.var G x := by
      simp only [Row.var, n, Option.getD_some]
      rw [Row.noise] at n
      split_ifs at n ⊢
      exacts [(v x m).2.2 a n, (v x m).2.1 a (List.mem_of_getElem? n)]
    exact (PMF.mem_support_map_iff ..).2 ⟨(keyed U).estimate G - _, Check.wide_full _ (pos _ (by simp)) (pos _ (by simp)) _, add_sub_cancel ..⟩
theorem keyed_share {ρ : Row} (U : PieceSet ρ) (S i) (N : ρ.N ≤ 25) : ∃ k ∈ List.range 26, (keyed U).share S i = Check.spike (ρ.D / k : ℕ) 0 ∧ ((keyed U).heldBy i).share S i = (keyed U).share S i := by
  have held : ((keyed U).heldBy i).share S i = (keyed U).share S i := sum_congr rfl fun V m => by simp only [Deal.heldBy, if_neg (mem_filter.1 m).2]
  have off {V} (e : V ≠ U) : (keyed U).piece V = 0 := Pi.single_eq_of_ne e _
  by_cases c : i ∈ U.1
  · refine ⟨0, by simp, ?_, held⟩
    rw [Deal.share, sum_eq_zero fun V m => by rw [off fun e => (mem_filter.1 m).2 (by rwa [e]), smul_zero]]
    simp [Check.spike]; rfl
  · refine ⟨#(S \ U.1), List.mem_range.2 (Nat.lt_succ_of_le ((card_le_univ _).trans (by simpa using N))), ?_, held⟩
    rw [Deal.share, sum_eq_single_of_mem U (by simpa using c) fun V _ e => by rw [off e, smul_zero]]
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> by_cases e : k = 0 <;> simp [keyed, Check.spike, e]
theorem keyed_passes {ρ : Row} (row : ρ ∈ rows) {l : Listing ρ} (ok : l.Checks) (U : PieceSet ρ) : keyed U ∈ (deal ρ).support ∧ (l.dealer ρ.cut (l.tests ρ.cut)).pass (keyed U) ∧ (keyed U).secret ≠ 0 := by
  have n (r) := Check.numbers _ (Check.lineAt_mem row ok r)
  have n' (r) := keyed_numbers _ (Check.lineAt_mem row ok r)
  have key : (keyed U).secret = Check.spike 1 0 := by simp [Deal.secret, keyed, Check.witness]
  have rest (S r) (s : #S = (lineAt ρ r).T') (i) (m : i ∈ S) : ∃ k ∈ List.range 26, ((keyed U).heldBy i).share S i - ρ.cut S i ((keyed U).heldBy i).estimate =
      Check.spike (Check.left (lineAt ρ r) (Check.sizes ρ.T).1 + (ρ.D / k : ℕ)) (Check.left (lineAt ρ r) (Check.sizes ρ.T).2) := by
    obtain ⟨k, hk, e, held⟩ := keyed_share U S i (n' 0).2.2.1
    have w := Check.rest_witness (ρ := ρ) (n 0).2.2.2.2.1 S r s m
    rw [show ((Check.witness ρ).heldBy i).share S i = 0 by simp [Deal.share, Deal.heldBy, Check.witness], zero_sub] at w
    refine ⟨k, hk, ?_⟩
    rw [held, e, sub_eq_add_neg, show ((keyed U).heldBy i).estimate = ((Check.witness ρ).heldBy i).estimate from rfl, w]
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> by_cases e : k = 0 <;> simp [Check.spike, e, add_comm]
  refine ⟨keyed_mem U (n' 0).2.2.2.2.1 (n' 0).2.2.2.2.2, ⟨fun S r s _ i m => ?_, fun S r s _ i m => ?_, fun S r _ _ i _ => ?_, ?_, ?_⟩, fun z => ?_⟩
  · obtain ⟨k, hk, e⟩ := rest S r s i m
    rw [e]; exact Check.spike_passes ((n' r).1 k hk).1 ((n' r).1 k hk).2.1 ((n' r).1 k hk).2.2
  · obtain ⟨k, -, e⟩ := rest S r s i m
    have a := (n r).2.2.2.1
    have b := pow_le_pow_left₀ (n' r).2.1 (le_add_of_nonneg_right (Int.natCast_nonneg (ρ.D / k))) 2
    rw [e]
    simpa [Line.Long, Check.spike, Pi.single_apply, show (lineAt ρ r).T = ρ.T from rfl] using And.intro (a.1.trans b) a.2
  · obtain ⟨k, -, e, -⟩ := keyed_share U S i (n' 0).2.2.1
    have : ρ.D / k ≤ 2520 := (Nat.div_le_self ..).trans (n' 0).2.2.2.1
    rw [e]
    generalize ρ.D / k = w at this
    refine ⟨fun j => ?_, fun j => ?_⟩ <;> simp only [Check.spike, Pi.single_apply, Set.mem_Ico] <;> split_ifs <;> omega
  · rw [key]
    refine ⟨fun j => ?_, fun j => ?_⟩ <;> simp only [Check.spike, Pi.single_apply, Set.mem_Ico] <;> split_ifs <;> omega
  · simp [keyed, Check.witness]
  · simpa [key, Check.spike] using congrFun (congrArg Prod.fst (key.symm.trans z)) 0
theorem given_mem {β : Type} {p : PMF β} {test : β → Prop} {x} (a : x ∈ p.support) (b : test x) : x ∈ (given p test).support := by
  rw [given, dif_pos ⟨x, b, a⟩]
  exact (PMF.mem_support_filter_iff _).2 ⟨b, a⟩
theorem keyMet : KeyMet := by
  refine ⟨Game.Path.exists_even, fun ρ row l ok => ?_⟩
  by_cases c : ρ.α₀ = none
  · have t : ∀ ρ ∈ rows, ρ.T - 1 ≤ ρ.N := by decide +kernel
    obtain ⟨U, -, hU⟩ := exists_subset_card_eq (s := (univ : Finset (Party ρ))) (n := ρ.T - 1) (by simpa using t ρ row)
    obtain ⟨a, b, k⟩ := keyed_passes row ok ⟨U, hU⟩
    exact ⟨_, given_mem a ⟨b.1, b.2, fun h => absurd c h⟩, ⟨b.1, b.2, fun h => absurd c h⟩, k⟩
  obtain ⟨R, sound⟩ := Check.keyTestsMet.1 ρ row l ok fun t => Heavy.sampler (lineAt ρ t) 0
  obtain ⟨x, hx⟩ := (given (deal ρ) (l.dealer ρ.cut l.allTests).pass).support_nonempty
  have p := given_passes (fun e => zero_ne_one ((zero_mul R).symm.trans ((congrArg (·.toReal * R) e).symm.trans sound.rate))) hx
  refine ⟨x, hx, p, fun z => ?_⟩
  have := (p.2.2 c).1
  rw [(Check.widths ρ row).2.1, z] at this
  simp at this

end Glaze.Game.Joined
