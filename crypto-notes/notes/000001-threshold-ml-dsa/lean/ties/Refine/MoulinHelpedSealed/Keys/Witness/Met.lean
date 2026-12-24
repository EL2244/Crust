import Refine.MoulinHelpedSealed.Keys.Witness
import Refine.MoulinHelpedSealed.Keys.Proof.Transfer
import Refine.MoulinHelpedSealed.Keys.Proof.KeyDefs
import Refine.MoulinHelpedSealed.Keys.Proof.Wishes
import Refine.MoulinHelped.Witness.Party
import MoulinHelped.Proof.ByteEncode
/-! # The premises can be met -/
noncomputable section
namespace Refine.MoulinHelpedSealed.Keys
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Bid Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.Keys MoulinHelped.Sealed.OnBytes.Keys.Making
open MoulinHelped.Sealed.OnBytes.Keys.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open MeasureTheory
open scoped ENNReal
variable {G : Setup} {α : Type}
set_option exponentiation.threshold 2100

/-- One committee of four machines, of which the first is corrupt. -/
def four : Setup := ⟨4, 2 ^ 64, 2 ^ 23, 2 ^ 64, 1, 2 ^ 64, {⟨0, by norm_num⟩}, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32, fun _ => 1⟩
theorem four_on : four.members 0 = univ := by ext j; simp [Setup.members, four]
theorem four_off {ρ : ℕ} (h : ρ ≠ 0) : four.members ρ = ∅ := eq_empty_of_forall_notMem fun _ m => h (mem_filter.1 m).2.symm
theorem four_laid : Laid four := by
  refine ⟨⟨fun j => ⟨Nat.le_add_left .., by have : j.val < 4 := j.2; show j.val + 1 ≤ 128; omega⟩, fun ρ => ⟨fun a _ b _ h => Nat.succ_lt_succ h, ?_⟩⟩, fun ρ => ?_⟩
  all_goals by_cases h : ρ = 0
  · rw [h, four_on]; exact ⟨by decide, .inr ⟨by decide, by decide, rfl⟩⟩
  · rw [four_off h]; exact ⟨by simp, .inl rfl⟩
  · rw [h, four_on]; decide
  · rw [four_off h]; simp
def site : Site := ⟨0, List.replicate 96 0⟩
def apart (j : Party four) : Dig := fun _ => .ofNat 256 j.val
theorem sorted : (four.members 0).sort (· ≤ ·) = List.finRange 4 := by rw [four_on]; exact Fin.sort_univ 4
theorem keys_apart : (site.setting (G := four) fun j => (Refine.Helped.Witness.scheme.gen (apart j)).1).Apart := by
  have e : site.bytes (G := four) (fun j => (Refine.Helped.Witness.scheme.gen (apart j)).1) = Refine.Helped.Witness.committeeBytes 4 0 := by
    rw [Site.bytes, show site.home = 0 from rfl, sorted, four_on, Refine.Helped.Witness.committeeBytes, List.append_assoc (_ ++ _)]
    refine congrArg₂ _ (congrArg₂ _ rfl ?_) (by decide)
    rw [← List.map_coe_finRange_eq_range, List.flatMap_map]; rfl
  intro i _ j _ u
  simp only [Setting.key, Site.setting, e] at u
  have k (j : Party four) := Refine.Helped.Witness.committee_key (n := 4) (p := j.val) 0 j.2
  erw [k i, k j] at u
  have := congrArg Fin.val ((List.replicate_right_inj (by omega)).1 u)
  have a : i.val < 4 := i.2; have b : j.val < 4 := j.2
  simp only [Fin.val_ofNat] at this
  exact Fin.ext (by omega)
theorem starts (mk : MakingPart) (X : Tables) (h : Suits site four X.K) (seeds : Party four → Dig) (ap : (site.setting (G := four) fun j => (X.K.gen (seeds j)).1).Apart) (hedge j) :
    let pk j := (X.K.gen (seeds j)).1
    ∃ y w u s b, step site X pk j (seeds j) hedge {} (.inr (.open 0 (encode (site.making (G := four) (List.ofFn (X.hashOf "cohort" [site.bytes pk])))) 0 0)) = some (y, w) ∧
      y.word = .nonce u ∧ y.cts.length + 1 = #(four.members 0) ∧ w.procs 0 = some (.making s b none 0) := by
  intro pk
  let M : Machine four := ⟨site, X, fun x => x.law.support_nonempty.some, fun x => x.law.support_nonempty.some, seeds, j, 0, hedge⟩
  let parts := site.making (G := four) M.cx
  have short : (encode parts).length < 2 ^ 10 := by
    simp only [parts, Site.making, show site.home = 0 from rfl, sorted, encode_form, List.flatMap_cons, List.flatMap_nil, List.length_append, Machine.cx, List.length_ofFn]
    decide +kernel
  have dec : decodeParts (encode parts) = some parts := Byte.decode_encode _ (lt_of_lt_of_le short (by norm_num))
  have shape : site.shape (G := four) parts = some (.keygen 0, []) := by
    have S : ((four.members 0).filter fun i => (counted (((four.members 0).sort (· ≤ ·)).map four.point)).tail.contains (.ofNat 256 (four.point i))) = four.members 0 := by
      rw [sorted, four_on]; decide +kernel
    simp only [parts, Site.making, Site.shape, show site.home = 0 from rfl, S, and_self, if_true]
    rfl
  have ord : M.order {} (.open 0 (encode parts) 0 0) = .start 0 (.keygen 0) (2 ^ 64, 0) parts := by
    simp only [Machine.order, Site.order, show M.T = site from rfl, dec, shape, Option.bind_some, Option.map_some]
    rw [if_pos ⟨ap, rfl⟩]; rfl
  obtain ⟨At, -, hO, -⟩ := mk four M h
  obtain ⟨w, e₁, e₂, e₃⟩ := hO ⟨seeds j, M.pk, []⟩ {} {} 0 (encode parts) 0 0 (short.trans (by norm_num)) (by rw [Refine.Helped.part, dec]; rfl) ⟨rfl, rfl⟩
    ⟨rfl, .nil, rfl, fun _ => .none⟩
  have hold : ({} : Desk four).holds M.W (.keygen 0) parts = some (0, fun _ => none) := by
    simp only [Desk.holds, show M.W.shape parts = _ from shape, if_true]
  have ok : (MoulinHelped.Task.keygen 0 : MoulinHelped.Task four).Ok := by
    refine ⟨subset_rfl, ?_, ?_, trivial⟩
    · show (four.members 0).Nonempty; rw [four_on]; exact ⟨j, mem_univ _⟩
    · show four.minBatch 0 ≤ #(four.members 0); rw [four_on]; decide
  have mem : j ∈ everyone (.keygen 0 : MoulinHelped.Task four) := mem_union_left _ (by show j ∈ four.members 0; rw [four_on]; exact mem_univ _)
  rw [ord, Desk.step] at e₂ e₃
  simp only [hold] at e₂ e₃
  rw [if_pos ⟨trivial, ok, mem⟩] at e₂ e₃
  have len (l : List (Party four)) (f : Party four → Acts four Ct) (b) : (M.runs b (l.mapM f)).1.length = l.length := by
    induction l generalizing b with
    | nil => rfl
    | cons a l ih => simp only [List.mapM_cons, Machine.runs_bind, List.length_cons]; exact congrArg (· + 1) (ih _)
  simp only [Machine.runs_bind] at e₂ e₃
  have at0 := e₃.procs 0
  generalize hs : w.2.procs 0 = q at at0
  have e₄ (b) (x : Said four × Desk four) : M.runs b (pure x) = (x, b) := rfl
  simp only [e₄, update_self] at at0 e₂
  cases at0 with
  | some u =>
    rename_i s
    rcases s with ⟨s, b, rid, age⟩ | s
    · obtain ⟨-, rfl, rfl, -⟩ := u
      refine ⟨w.1, w.2, _, s, b, e₁, congrArg (·.word) e₂, ?_, hs⟩
      rw [e₂]; dsimp only
      rw [len, Finset.length_sort, mates, card_erase_add_one (by show j ∈ four.members 0; rw [four_on]; exact mem_univ _)]; rfl
    · rcases u with ⟨a, -, -, -, c⟩ | ⟨_, _, _, _, c, -⟩
      · revert a c; cases s.stands <;> simp
      · cases c
abbrev at4 (n : ℕ) (h : n < 4 := by decide) : Party four := ⟨n, h⟩
/-- The attacker reads the keys and the hash of the committee, and starts key generation at the three honest members. -/
def opener : Adversary four Unit := fun _ =>
  .ask (.key (at4 0)) fun a => .ask (.key (at4 1)) fun b => .ask (.key (at4 2)) fun c => .ask (.key (at4 3)) fun d =>
  .ask (.fn (Sealed.OnBytes.hashIn "cohort" [site.bytes (G := four) fun j => [a, b, c, d].getD j.val []])) fun cx =>
    let x := .inr (.open 0 (encode (site.making (G := four) (List.ofFn cx))) 0 0)
    .ask (.step (at4 1) 0 x) fun _ => .ask (.step (at4 2) 0 x) fun _ => .ask (.step (at4 3) 0 x) fun _ => .ret ()
theorem calls_any {Q β : Type} {R : Q → Type} (o : Q → Bool) (p : Prog Q R β) : ∀ n, Law.Calls (fun _ => true) p n → Law.Calls o p n := by
  induction p with
  | ret => exact fun _ _ => trivial
  | draw q k ih => exact fun n h b m => ih b n (h b m)
  | ask x k ih => exact fun n h => ⟨(Bool.toNat_le _).trans h.1, fun r => Law.calls_mono (ih r _ (h.2 r)) (Nat.sub_le_sub_left (Bool.toNat_le _) _)⟩
theorem opener_all (i) : Law.Calls (fun _ => true) (opener i) 8 := by simp [opener, Law.Calls]
theorem short_task (cx : Dig) : (encode (site.making (G := four) (List.ofFn cx))).length < 2 ^ 60 := by
  simp only [Site.making, show site.home = 0 from rfl, sorted, encode_form, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_ofFn]
  decide +kernel
theorem opened (mk : MakingPart) (r d hedge) (h : Suits site four Refine.Helped.Witness.scheme) : let X := tablesOf Refine.Helped.Witness.scheme r d
    ((lawWith (fun x w => .pure (World.move X x w)) (opener fun i => if i ∈ four.corrupt then some (apart i, hedge i) else none)
      (⟨⟨([], ()), four.corrupt.toList.map .corrupt⟩, apart, hedge, fun _ => {}, false⟩ : World site four)).bind fun e =>
    (fixed (table X) (begun site e.1 e.2.read)).map fun b => e.2.broke = false ∧ b) = .pure True := by
  intro X
  let pk (j : Party four) := (X.K.gen (apart j)).1
  let x : Command (types four Unit) ⊕ Bid := .inr (.open 0 (encode (site.making (G := four) (List.ofFn (X.hashOf "cohort" [site.bytes pk])))) 0 0)
  have one (w : World site four) (i) (hi : ¬ w.log.Corrupt i) (hs : w.seed = apart) (hb : w.bench i = {}) : ∃ y u z, (y.word = .nonce u ∧ ∀ j ≠ i, z j = w.bench j) ∧
      World.move X (.step i 0 x) w = (some y, { w with log := w.log.add (.step i 0 (.inr (.copy 0 0)) y []), bench := z }) := by
    obtain ⟨y, z, u, -, -, e, wd, -⟩ := starts mk X h apart keys_apart (w.hedge i) i
    refine ⟨y, u, update w.bench i z, ⟨wd, fun j c => update_of_ne c ..⟩, ?_⟩
    simp only [World.move, hs, hb]
    rw [if_pos ⟨short_task _, hi, nofun⟩]
    erw [e]; rfl
  have keys : (fun j : Party four => [pk (at4 0), pk (at4 1), pk (at4 2), pk (at4 3)].getD j.val []) = pk := funext fun j => by fin_cases j <;> rfl
  have bad (i : Party four) (c : i ∉ four.corrupt) : (Event.corrupt i : Event (layered (site.wire (G := four)))) ∉ four.corrupt.toList.map (fun j : Party four => Event.corrupt j) := by simpa using c
  let w₀ : World site four := ⟨⟨([], ()), four.corrupt.toList.map .corrupt⟩, apart, hedge, fun _ => {}, false⟩
  obtain ⟨y₁, u₁, z₁, ⟨a₁, b₁⟩, e₁⟩ := one w₀ (at4 1) (bad _ (by decide)) rfl rfl
  obtain ⟨y₂, u₂, z₂, ⟨a₂, b₂⟩, e₂⟩ := one (World.move X (.step (at4 1) 0 x) w₀).2 (at4 2)
    (by rw [e₁]; exact fun m => (List.mem_cons.1 m).elim nofun (bad _ (by decide))) (by rw [e₁]) (by rw [e₁]; exact b₁ _ (by decide))
  obtain ⟨y₃, u₃, z₃, ⟨a₃, -⟩, e₃⟩ := one (World.move X (.step (at4 2) 0 x) (World.move X (.step (at4 1) 0 x) w₀).2).2 (at4 3)
    (by rw [e₂, e₁]; exact fun m => (List.mem_cons.1 m).elim nofun fun m => (List.mem_cons.1 m).elim nofun (bad _ (by decide))) (by rw [e₂, e₁])
    (by rw [e₂]; exact (b₂ _ (by decide)).trans (by rw [e₁]; exact b₁ _ (by decide)))
  have run : lawWith (fun x w => .pure (World.move X x w)) (opener fun i => if i ∈ four.corrupt then some (apart i, hedge i) else none) w₀ =
      .pure ((), (World.move X (.step (at4 3) 0 x) (World.move X (.step (at4 2) 0 x) (World.move X (.step (at4 1) 0 x) w₀).2).2).2) := by
    simp only [opener, lawWith, PMF.pure_bind]
    erw [keys]; rfl
  refine (congrArg (PMF.bind · _) run).trans ((PMF.pure_bind ..).trans ((PMF.pure_map ..).trans (congrArg PMF.pure (eq_true ⟨by rw [e₃, e₂, e₁], fun j hj => ?_⟩))))
  rw [e₃, e₂, e₁]
  have := (mem_sdiff.1 hj).2
  fin_cases j
  · exact absurd (by decide) this
  · exact ⟨_, _, _, _, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), a₁⟩
  · exact ⟨_, _, _, _, _, List.mem_cons_of_mem _ List.mem_cons_self, a₂⟩
  · exact ⟨_, _, _, _, _, List.mem_cons_self, a₃⟩
theorem upper_pos (f : Refine.Helped.Drawn → ℝ≥0∞) (c : ℝ≥0∞) (hc : c ≠ 0) (h : ∀ d, c ≤ f d) (h' : ∀ d, f d ≤ 1) : 0 < upper f := by
  have : IsProbabilityMeasure Refine.Helped.Drawn.dist := by unfold Refine.Helped.Drawn.dist; infer_instance
  refine ENNReal.toReal_pos (fun e => hc (le_zero_iff.1 (le_of_le_of_eq (le_iInf fun u => le_iInf fun _ => le_iInf fun hu => ?_) e))) (ne_top_of_le_ne_top
    ENNReal.one_ne_top (iInf_le_of_le (fun _ => 1) (iInf_le_of_le measurable_const (iInf_le_of_le h' (by simp)))))
  exact le_trans (by simp) (lintegral_mono (f := fun _ => c) fun d => (h d).trans (hu d))
theorem met_of (mk : MakingPart) : Met := fun wide => by
  have suits : Suits site four Refine.Helped.Witness.scheme := ⟨four_laid, rfl, Refine.Helped.Witness.sized, fun _ => List.length_replicate, wide⟩
  refine ⟨four, site, Refine.Helped.Witness.scheme, suits, ⟨⟨four_laid.ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves, four]⟩,
    by norm_num [own, four]⟩, rfl, by decide, by rw [show site.home = 0 from rfl, four_on, univ_inter]; rfl, ⟨apart, fun r d hedge j _ => starts mk (tablesOf _ r d) suits apart keys_apart hedge j⟩,
    opener, fun i => by simp [opener, Law.Calls, Call.isOra], ⟨fun i => Law.calls_mono (calls_any _ _ _ (opener_all i)) (by norm_num),
      fun i => Law.calls_mono (calls_any _ _ _ (opener_all i)) (by norm_num)⟩, fun r => ?_⟩
  have low {β γ : Type} (p : PMF β) (f : β → PMF γ) (b a) : p b * f b a ≤ p.bind f a := by rw [PMF.bind_apply]; exact ENNReal.le_tsum (f := fun b => p b * f b a) b
  refine upper_pos _ (unif (Party four → Dig) 0 * (unif (Party four → Dig) apart * 1)) ?_ (fun d => ?_) fun d => PMF.coe_le_one _ _
  · exact mul_ne_zero ((PMF.mem_support_iff _ _).1 (PMF.mem_support_uniformOfFintype _)) (mul_ne_zero ((PMF.mem_support_iff _ _).1 (PMF.mem_support_uniformOfFintype _)) one_ne_zero)
  · refine le_trans (mul_le_mul' le_rfl ?_) (low _ _ 0 True)
    refine le_trans (mul_le_mul' le_rfl ?_) (low _ _ apart True)
    exact ((congrArg (· True) (opened mk r d 0 suits)).trans (PMF.pure_apply_self _)).ge
end Refine.MoulinHelpedSealed.Keys
