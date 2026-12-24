import Refine.MoulinSealedBound.Chosen.Witness
import Refine.MoulinSealedBound.Chosen.Proof.Transfer
import Refine.MoulinSealedBound.Chosen.Proof.Making
import Refine.MoulinSealedBound.Chosen.Proof.Wishes
import Refine.MoulinMajority.Witness.Party
import MoulinMajority.Proof.ByteEncode
/-! # The premises can be met -/
noncomputable section
namespace Refine.MoulinSealedBound.Chosen
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Chosen MoulinMajority.Sealed.OnBytes.Chosen.Making
open MoulinMajority.Sealed.OnBytes.Chosen.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open MeasureTheory
open scoped ENNReal
variable {G : Setup} {α : Type}
set_option exponentiation.threshold 2100

/-- One committee of four machines, of which the first is corrupt. -/
def four : Setup := ⟨4, 2 ^ 64, 2 ^ 23, 2 ^ 64, 1, 2 ^ 64, {⟨0, by norm_num⟩}, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32⟩
theorem four_on : four.members 0 = univ := by ext j; simp [Setup.members, four]
theorem four_off {ρ : ℕ} (h : ρ ≠ 0) : four.members ρ = ∅ := eq_empty_of_forall_notMem fun _ m => h (mem_filter.1 m).2.symm
theorem four_laid : Laid four := by
  refine ⟨⟨fun j => ⟨Nat.le_add_left .., by have : j.val < 4 := j.2; show j.val + 1 ≤ 128; omega⟩, fun ρ => ⟨fun a _ b _ h => Nat.succ_lt_succ h, ?_⟩⟩, fun ρ => ?_⟩
  all_goals by_cases h : ρ = 0
  · rw [h, four_on]; exact ⟨by decide, .inr ⟨le_rfl, by decide, rfl⟩⟩
  · rw [four_off h]; exact ⟨by simp, .inl rfl⟩
  · rw [h, four_on]; decide
  · rw [four_off h]; simp
def site : Site := ⟨0⟩
/-- The seed of the corrupt machine is that of the next one, and the committee lists another key for it. -/
def apart (j : Party four) : Dig := fun _ => .ofNat 256 (max j.val 1)
abbrev chosen : Bytes := Refine.Moulin.Witness.committeeBytes 4 0
theorem sorted : (four.members 0).sort (· ≤ ·) = List.finRange 4 := by rw [four_on]; exact Fin.sort_univ 4
theorem chosen_key (j : Party four) : keyAt chosen j = List.replicate 1568 (.ofNat 256 j.val) := Refine.Moulin.Witness.committee_key (n := 4) (p := j.val) 0 j.2
theorem takes (j : Party four) : site.Takes (fun j => (Refine.Moulin.Witness.scheme.gen (apart j)).1) Refine.Moulin.Witness.scheme j chosen := by
  refine ⟨by rw [show site.home = 0 from rfl, four_on]; decide +kernel, by rw [Site.header, show site.home = 0 from rfl, four_on]; decide +kernel, fun k _ => by rw [chosen_key]; exact List.length_replicate,
    fun a _ c _ u => ?_, fun k m => ?_,
    fun k _ => by rw [chosen_key]; exact List.length_replicate⟩
  · rw [chosen_key, chosen_key] at u
    have := congrArg Fin.val ((List.replicate_right_inj (by omega)).1 u)
    have a' : a.val < 4 := a.2; have b : c.val < 4 := c.2
    simp only [Fin.val_ofNat] at this
    exact Fin.ext (by omega)
  · have := (mem_sdiff.1 m).2
    rw [chosen_key]
    fin_cases k
    exacts [absurd (by decide) this, rfl, rfl, rfl]
theorem short_task (cx : Dig) : (encode (making site four (List.ofFn cx))).length < 2 ^ 60 := by
  simp only [making, show site.home = 0 from rfl, sorted, encode_form, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_ofFn]
  decide +kernel
theorem short_chosen : chosen.length < 2 ^ 60 := by decide +kernel
theorem starts (mk : MakingPart) (r d) (h : Suits site four Refine.Moulin.Witness.scheme) (hedge j) (hj : j ∉ four.corrupt) :
    let X := tablesOf Refine.Moulin.Witness.scheme r d; let pk j := (X.K.gen (apart j)).1
    ∃ y w u s b, step site X pk j (apart j) hedge {} (.inr (.open 0 (encode (making site four (List.ofFn (X.hashOf "cohort" [chosen])))) 0 0 chosen)) = some (y, w) ∧
      y.word = .nonce u ∧ y.cts.length + 1 = #(four.members 0) ∧ w.procs 0 = some (.making s b none 0) := by
  intro X pk
  let M : Machine four := ⟨site, X, fun x => x.law.support_nonempty.some, fun x => x.law.support_nonempty.some, apart, j, 0, hedge⟩
  have mem : j ∈ four.members 0 := by rw [four_on]; exact mem_univ _
  have dec := Byte.decode_encode _ ((short_task (X.hashOf "cohort" [chosen])).trans (Nat.pow_lt_pow_right (by decide) (by decide)))
  obtain ⟨At, -, hO, -⟩ := mk four M h
  have kp : M.Keeps ⟨apart j, M.pk, []⟩ := ⟨rfl, rfl, hj⟩
  obtain ⟨w, e₁, e₂, e₃, -⟩ := hO ⟨apart j, M.pk, []⟩ {} {} 0 _ 0 0 chosen (short_task _) short_chosen (by rw [Refine.Moulin.part, dec]; rfl) kp ⟨rfl, .nil, rfl, fun _ => .none⟩
  have ok : (MoulinMajority.Task.keygen 0 : MoulinMajority.Task four).Ok := ⟨subset_rfl, ⟨j, mem⟩, by show 3 ≤ #(four.members 0); rw [four_on]; decide, trivial⟩
  rw [Machine.order_make (M := M) (cx := M.cx chosen) (short_task _) ⟨rfl, ((Machine.takes_iff (M := M) h (mem_sdiff.2 ⟨mem, hj⟩)).1 (takes j)).1.labels h, takes j, List.length_ofFn⟩,
    Machine.runs_make kp _ _ short_chosen, if_pos ⟨⟨rfl, ok, mem_union_left _ mem⟩, rfl⟩] at e₂ e₃
  have at0 := e₃.procs 0
  generalize hs : w.2.procs 0 = q at at0
  simp only [update_self] at at0
  cases at0 with
  | some u =>
    rename_i s
    rcases s with ⟨s, b, rid, age⟩ | s
    · obtain ⟨-, rfl, rfl, -⟩ := u
      refine ⟨w.1, w.2, _, s, b, e₁, congrArg (·.word) e₂, ?_, hs⟩
      rw [e₂]; dsimp only
      rw [List.length_map, List.length_zip, List.length_map, min_self, Finset.length_sort, mates]; exact card_erase_add_one mem
    · rcases u with ⟨a, -, -, -, c⟩ | ⟨_, _, _, _, _, c, -⟩
      · revert a c; cases s.stands <;> simp
      · cases c
abbrev at4 (n : ℕ) (h : n < 4 := by decide) : Party four := ⟨n, h⟩
/-- The attacker hashes the committee of its choice, and starts key generation at the three honest members. -/
def opener : Adversary four Unit := fun _ => .ask (.fn (Sealed.OnBytes.hashIn "cohort" [chosen])) fun cx =>
  let x := .inr (.open 0 (encode (making site four (List.ofFn cx))) 0 0 chosen)
  .ask (.step (at4 1) 0 x) fun _ => .ask (.step (at4 2) 0 x) fun _ => .ask (.step (at4 3) 0 x) fun _ => .ret ()
theorem calls_any {Q β : Type} {R : Q → Type} (o : Q → Bool) (p : Prog Q R β) : ∀ n, Law.Calls (fun _ => true) p n → Law.Calls o p n := by
  induction p with
  | ret => exact fun _ _ => trivial
  | draw q k ih => exact fun n h b m => ih b n (h b m)
  | ask x k ih => exact fun n h => ⟨(Bool.toNat_le _).trans h.1, fun r => Law.calls_mono (ih r _ (h.2 r)) (Nat.sub_le_sub_left (Bool.toNat_le _) _)⟩
theorem opener_all (i) : Law.Calls (fun _ => true) (opener i) 8 := by simp [opener, Law.Calls]
theorem opened (mk : MakingPart) (r d hedge) (h : Suits site four Refine.Moulin.Witness.scheme) : let X := tablesOf Refine.Moulin.Witness.scheme r d
    ((lawWith (fun x w => .pure (World.move X x w)) (opener fun i => if i ∈ four.corrupt then some (apart i, hedge i) else none)
      (⟨⟨([], ()), four.corrupt.toList.map .corrupt⟩, apart, hedge, fun _ => {}, false⟩ : World site X.K four)).bind fun e =>
    (fixed (table X) (begun site X.K e.1 e.2.read)).map fun b => e.2.broke = false ∧ b) = .pure True := by
  intro X
  let x : Command (types four Unit) ⊕ Bid := .inr (.open 0 (encode (making site four (List.ofFn (X.hashOf "cohort" [chosen])))) 0 0 chosen)
  have one (w : World site X.K four) (i) (hc : i ∉ four.corrupt) (hi : ¬ w.log.Corrupt i) (hs : w.seed = apart) (hb : w.bench i = {}) : ∃ y u z, (y.word = .nonce u ∧ ∀ j ≠ i, z j = w.bench j) ∧
      World.move X (.step i 0 x) w = (some y, { w with log := w.log.add (.step i 0 (.inr (.copy 0 0)) y []), bench := z }) := by
    obtain ⟨y, z, u, -, -, e, wd, -⟩ := starts mk r d h (w.hedge i) i hc
    refine ⟨y, u, update w.bench i z, ⟨wd, fun j c => update_of_ne c ..⟩, ?_⟩
    simp only [World.move, hs, hb]
    rw [if_pos ⟨⟨short_task _, short_chosen⟩, hi, nofun⟩]
    erw [e]; rfl
  have bad (i : Party four) (c : i ∉ four.corrupt) : (Event.corrupt i : Event (layered (site.wire (G := four) X.K))) ∉ four.corrupt.toList.map (fun j : Party four => Event.corrupt j) := by simpa using c
  let w₀ : World site X.K four := ⟨⟨([], ()), four.corrupt.toList.map .corrupt⟩, apart, hedge, fun _ => {}, false⟩
  obtain ⟨y₁, u₁, z₁, ⟨a₁, b₁⟩, e₁⟩ := one w₀ (at4 1) (by decide) (bad _ (by decide)) rfl rfl
  obtain ⟨y₂, u₂, z₂, ⟨a₂, b₂⟩, e₂⟩ := one (World.move X (.step (at4 1) 0 x) w₀).2 (at4 2) (by decide)
    (by rw [e₁]; exact fun m => (List.mem_cons.1 m).elim nofun (bad _ (by decide))) (by rw [e₁]) (by rw [e₁]; exact b₁ _ (by decide))
  obtain ⟨y₃, u₃, z₃, ⟨a₃, -⟩, e₃⟩ := one (World.move X (.step (at4 2) 0 x) (World.move X (.step (at4 1) 0 x) w₀).2).2 (at4 3) (by decide)
    (by rw [e₂, e₁]; exact fun m => (List.mem_cons.1 m).elim nofun fun m => (List.mem_cons.1 m).elim nofun (bad _ (by decide))) (by rw [e₂, e₁])
    (by rw [e₂]; exact (b₂ _ (by decide)).trans (by rw [e₁]; exact b₁ _ (by decide)))
  have run : lawWith (fun x w => .pure (World.move X x w)) (opener fun i => if i ∈ four.corrupt then some (apart i, hedge i) else none) w₀ =
      .pure ((), (World.move X (.step (at4 3) 0 x) (World.move X (.step (at4 2) 0 x) (World.move X (.step (at4 1) 0 x) w₀).2).2).2) := by
    simp only [opener, lawWith, PMF.pure_bind]; rfl
  refine (congrArg (PMF.bind · _) run).trans ((PMF.pure_bind ..).trans ((PMF.pure_map ..).trans (congrArg PMF.pure (eq_true ⟨by rw [e₃, e₂, e₁], fun j hj => ?_⟩))))
  rw [e₃, e₂, e₁]
  have := (mem_sdiff.1 hj).2
  fin_cases j
  · exact absurd (by decide) this
  · exact ⟨_, _, _, _, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), a₁⟩
  · exact ⟨_, _, _, _, _, List.mem_cons_of_mem _ List.mem_cons_self, a₂⟩
  · exact ⟨_, _, _, _, _, List.mem_cons_self, a₃⟩
theorem upper_pos (f : Refine.Moulin.Drawn → ℝ≥0∞) (c : ℝ≥0∞) (hc : c ≠ 0) (h : ∀ d, c ≤ f d) (h' : ∀ d, f d ≤ 1) : 0 < upper f := by
  have : IsProbabilityMeasure Refine.Moulin.Drawn.dist := by unfold Refine.Moulin.Drawn.dist; infer_instance
  refine ENNReal.toReal_pos (fun e => hc (le_zero_iff.1 (le_of_le_of_eq (le_iInf fun u => le_iInf fun _ => le_iInf fun hu => ?_) e))) (ne_top_of_le_ne_top
    ENNReal.one_ne_top (iInf_le_of_le (fun _ => 1) (iInf_le_of_le measurable_const (iInf_le_of_le h' (by simp)))))
  exact le_trans (by simp) (lintegral_mono (f := fun _ => c) fun d => (h d).trans (hu d))
theorem met_of (mk : MakingPart) : Met := fun wide => by
  have suits : Suits site four Refine.Moulin.Witness.scheme := ⟨four_laid, Refine.Moulin.Witness.sized, fun _ => List.length_replicate, wide⟩
  refine ⟨four, site, Refine.Moulin.Witness.scheme, suits, ⟨⟨four_laid.ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves, four]⟩,
    by norm_num [own, four]⟩, rfl, by decide, by rw [show site.home = 0 from rfl, four_on, univ_inter]; rfl, ⟨apart, chosen, fun j m => by
      rw [List.mem_singleton.1 (show j ∈ [at4 0] from m), chosen_key]; exact fun u => absurd ((List.replicate_right_inj (by omega)).1 u) (by decide),
      fun r d hedge => ⟨_, fun j m => starts mk r d suits hedge j (mem_sdiff.1 m).2⟩⟩,
    opener, fun i => by simp [opener, Law.Calls, Call.isOra], ⟨fun i => Law.calls_mono (calls_any _ _ _ (opener_all i)) (by norm_num),
      fun i => Law.calls_mono (calls_any _ _ _ (opener_all i)) (by norm_num)⟩, fun r => ?_⟩
  have low {β γ : Type} (p : PMF β) (f : β → PMF γ) (b a) : p b * f b a ≤ p.bind f a := by rw [PMF.bind_apply]; exact ENNReal.le_tsum (f := fun b => p b * f b a) b
  refine upper_pos _ (unif (Party four → Dig) 0 * (unif (Party four → Dig) apart * 1)) ?_ (fun d => ?_) fun d => PMF.coe_le_one _ _
  · exact mul_ne_zero ((PMF.mem_support_iff _ _).1 (PMF.mem_support_uniformOfFintype _)) (mul_ne_zero ((PMF.mem_support_iff _ _).1 (PMF.mem_support_uniformOfFintype _)) one_ne_zero)
  · refine le_trans (mul_le_mul' le_rfl ?_) (low _ _ 0 True)
    refine le_trans (mul_le_mul' le_rfl ?_) (low _ _ apart True)
    exact ((congrArg (· True) (opened mk r d 0 suits)).trans (PMF.pure_apply_self _)).ge
end Refine.MoulinSealedBound.Chosen
