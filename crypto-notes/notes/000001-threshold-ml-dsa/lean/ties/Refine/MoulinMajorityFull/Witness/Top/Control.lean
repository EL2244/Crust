import Refine.MoulinMajorityFull.Proof.ClaimCombined
import Refine.MoulinMajorityFull.Proof.KeyShareBytes
import Refine.MoulinMajorityFull.Witness.Top.Prem
import MoulinMajority.Proof.ByteApart
/-! # A control: the game on code can be lost

The kit is that of Witness.Top.Spec. The statement names no program, so a program whose call does not return would
meet it too. The proof takes a small program written by hand, which is not the translated code with a test removed: at
its first call it stores a share in the form of a key generation's, with no approval. The attacker registers a
committee of three parties, starts the process of party 1's host, makes one call there and names an empty certificate.
Then Granted holds, and so does Lost. That call is no step of a run, so Unwritten holds as well, and the control does
not single out the test of approvals. -/
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.TopWitness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Aeneas.Std (Result)

def rec0 (R : Bytes) : Saved := ⟨List.replicate 64 0, R, 2, 0, 0, [], 0, List.replicate (64 * committeeSize R) 0⟩

def bad : Program big where
  σ _ := Bytes × Bool
  start _ _ _ committee _ _ := .ok (some (committee, false))
  call _ _ _ s := .ok (.word true, (s.1, true))
  disk g s := fun _ => if s.2 then some ((rec0 s.1).bytes g) else none

def j1 : Party big := ⟨1, by decide⟩
def j2 : Party big := ⟨2, by decide⟩
def hdr : Bytes := [big.threshold 0, (big.members 0).card, Up.most (big.params 0) + 65].map (.ofNat 256)
def corrupt : Bytes := List.replicate 1568 1
def committeeOf (pk : Party big → Bytes) : Bytes := hdr ++ (corrupt ++ (pk j1 ++ (pk j2 ++ List.replicate 96 0)))
def calm : Fault := ⟨false, false, false, false⟩
def biter : Attacker big (Named big) := fun pk =>
  .ask (.committee 0 (committeeOf pk)) fun _ =>
  .ask (.spawn j1 (committeeOf pk) (List.replicate 64 0) 0 calm) fun _ =>
  .ask (.ask j1 .withdrawVouches calm 0) fun _ => .ret (.inr (.inl ([], noSig)))

theorem move_fresh (g : Tables) (u : Fin 3 → Sixty) (x : Move big) (w : World bad g) :
    World.move kitB 1 bad g u x w = World.move kitB 1 bad g 0 x w := by
  cases x <;> rfl
theorem ans_pure (g : Tables) (x : Move big) (w : World bad g) :
    (PMF.uniformOfFintype (Fin 3 → Sixty)).map (fun u => World.move kitB 1 bad g u x w) =
      PMF.pure (World.move kitB 1 bad g 0 x w) := by
  have : (fun u => World.move kitB 1 bad g u x w) = Function.const _ (World.move kitB 1 bad g 0 x w) :=
    funext fun u => move_fresh g u x w
  rw [this, PMF.map_const]
theorem returned_ok {β : Type} (x : β) : returned (Result.ok x) = some x := by
  unfold returned
  split
  · next h =>
    have e : x = h.choose := cast (by rw [Result.ok.injEq]) h.choose_spec
    exact congrArg some e.symm
  · next h => exact absurd ⟨x, rfl⟩ h

theorem committeeN_of (pk : Party big → Bytes) : committeeSize (committeeOf pk) = 3 := by
  simp [committeeSize, committeeOf, hdr, big_on]; rfl
theorem rec0_fits (R : Bytes) (hR : CommitteeFits R) : (rec0 R).Fits :=
  ⟨List.length_replicate .., hR, ⟨by show 1 ≤ 2; omega, by show 2 ≤ committeeSize R; have := hR.three; have := hR.le; omega⟩,
    .inl rfl, List.length_replicate ..⟩
theorem rec0_bytes_short (g : Tables) (R : Bytes) (hR : R.length ≤ 2 ^ 40) : ((rec0 R).bytes g).length < 2 ^ 64 := by
  have hn : committeeSize R < 256 := (R.getD 1 0).isLt
  have hp : ∀ p ∈ (rec0 R).parts g ++ [g.hashed "record" [(rec0 R).called, encode ((rec0 R).parts g)]], p.length ≤ 2 ^ 40 := by
    simp only [Saved.parts, rec0, List.cons_append, List.nil_append, List.forall_mem_cons]
    refine ⟨by simp [version, text], by simp, hR, by simp, by simp, ?_, ?_, by simp, ?_, ?_, ?_, ?_⟩
    · simp only [packT]; rw [Byte.pack_length]; simp [Form.size, width]
    · simp [Tables.imageOf, Tables.hashed]
    · rw [Byte.pack_length]; simp [Form.size, width]
    · rw [Byte.pack_length]; simp [Form.size, width]
    · simp only [Saved.others, List.length_append, List.length_take, List.length_drop, List.length_replicate]; omega
    · simp [Tables.hashed]
  unfold Saved.bytes
  set l := (rec0 R).parts g ++ [g.hashed "record" [(rec0 R).called, encode ((rec0 R).parts g)]] with hl
  have h2 : (2 : ℕ) ^ 40 < 2 ^ 2037 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have hs : (l.map fun p => 256 + p.length).sum ≤ (l.map fun p => 256 + p.length).length • (256 + 2 ^ 40) :=
    List.sum_le_card_nsmul _ _ fun x hx => by obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hx; have := hp p hp'; omega
  rw [List.length_map, smul_eq_mul] at hs
  have h12 : l.length = 12 := by simp [hl, Saved.parts]
  rw [h12] at hs
  exact lt_of_le_of_lt ((Byte.encode_length_le l fun p h => lt_of_le_of_lt (hp p h) h2).trans hs) (by norm_num)
theorem rec0_read (g : Tables) (R : Bytes) (hR : CommitteeFits R) :
    savedIn g (rec0 R).called ((rec0 R).bytes g) = some (rec0 R).clear :=
  savedIn_bytes g (rec0_fits R hR)
theorem clear_called (R : Bytes) : (rec0 R).clear.called = (rec0 R).called := by simp only [Saved.clear]
theorem clear_committee (R : Bytes) : (rec0 R).clear.committee = R := by simp only [Saved.clear, rec0]
theorem clear_origin (R : Bytes) : (rec0 R).clear.origin = [] := by simp only [Saved.clear, rec0]

theorem hdr_length : hdr.length = 3 := by simp [hdr]
theorem corrupt_length : corrupt.length = 1568 := List.length_replicate ..
theorem pk_length (d : Dig) : (kitB.K.gen d).1.length = 1568 := by
  show (List.ofFn d ++ List.replicate 1504 (0 : Fin 256)).length = 1568
  rw [List.length_append, List.length_ofFn, List.length_replicate]
theorem corrupt_ne (d : Dig) : corrupt ≠ (kitB.K.gen d).1 := fun h => by
  have := congrArg (·[64]?) h
  simp only [corrupt] at this
  change (List.replicate 1568 (1 : Fin 256))[64]? = (List.ofFn d ++ List.replicate 1504 (0 : Fin 256))[64]? at this
  rw [List.getElem?_replicate, List.getElem?_append_right (by rw [List.length_ofFn]), List.getElem?_replicate,
    List.length_ofFn] at this
  simp at this
theorem pk_inj {d e : Dig} (h : (kitB.K.gen d).1 = (kitB.K.gen e).1) : d = e := by
  change List.ofFn d ++ List.replicate 1504 (0 : Fin 256) = List.ofFn e ++ List.replicate 1504 0 at h
  exact List.ofFn_injective (List.append_inj h (by rw [List.length_ofFn, List.length_ofFn])).1

theorem fits_committee (g : Tables) (s : Party big → Dig) (hs : s j1 ≠ s j2) :
    World.Fits kitB ({ pk := fun j => (kitB.K.gen (s j)).1, seeds := s } : World bad g) 0 (committeeOf fun j => (kitB.K.gen (s j)).1) := by
  set pk : Party big → Bytes := fun j => (kitB.K.gen (s j)).1 with hpk
  have hc : (big.members 0).card = 3 := by rw [big_on, if_pos rfl, card_univ, Fintype.card_fin]; rfl
  have hp : ∀ j, (pk j).length = 1568 := fun j => pk_length (s j)
  have k0 : ((committeeOf pk).drop (3 + 1568 * 0)).take 1568 = corrupt := by
    rw [Nat.mul_zero, Nat.add_zero, committeeOf, List.drop_left' hdr_length, List.take_left' corrupt_length]
  have k1 : ((committeeOf pk).drop (3 + 1568 * 1)).take 1568 = pk j1 := by
    rw [committeeOf, ← List.append_assoc, List.drop_left' (by rw [List.length_append, hdr_length, corrupt_length]),
      List.take_left' (hp j1)]
  have k2 : ((committeeOf pk).drop (3 + 1568 * 2)).take 1568 = pk j2 := by
    rw [committeeOf, ← List.append_assoc, ← List.append_assoc,
      List.drop_left' (by rw [List.length_append, List.length_append, hdr_length, corrupt_length, hp]),
      List.take_left' (hp j2)]
  refine ⟨?_, ?_, ?_, fun x hx => absurd hx List.not_mem_nil, ?_⟩
  · rw [committeeOf, List.take_left' hdr_length]; rfl
  · simp only [committeeOf, List.length_append, hdr_length, corrupt_length, hp, List.length_replicate, hc]
  · rw [hc, show List.range 3 = [0, 1, 2] from rfl]
    simp only [List.map_cons, List.map_nil]
    rw [k0, k1, k2]
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_singleton _⟩⟩
    · simp only [List.mem_cons, not_or]
      exact ⟨corrupt_ne _, corrupt_ne _, List.not_mem_nil⟩
    · rw [List.mem_singleton]
      exact fun h => hs (pk_inj h)
  · rintro ⟨v, hv⟩ -
    have hv3 : v < 3 := hv
    interval_cases v
    · rw [if_pos (show (⟨0, hv⟩ : Party big) ∈ big.corrupt from mem_singleton.2 rfl)]
      intro i
      show ((committeeOf pk).drop (3 + 1568 * 0)).take 1568 ≠ pk i
      rw [k0]
      exact corrupt_ne _
    · rw [if_neg (show (⟨1, hv⟩ : Party big) ∉ big.corrupt from fun h => absurd (congrArg Fin.val (mem_singleton.1 h)) (by simp))]
      exact k1
    · rw [if_neg (show (⟨2, hv⟩ : Party big) ∉ big.corrupt from fun h => absurd (congrArg Fin.val (mem_singleton.1 h)) (by simp))]
      exact k2

theorem committee_form (g : Tables) (s : Party big → Dig) (hs : s j1 ≠ s j2) : CommitteeFits (committeeOf fun j => (kitB.K.gen (s j)).1) := by
  have hf := fits_committee g s hs
  have hc : (big.members 0).card = 3 := by rw [big_on, if_pos rfl, card_univ, Fintype.card_fin]; rfl
  have hn : committeeSize (committeeOf fun j => (kitB.K.gen (s j)).1) = 3 := committeeN_of _
  have ht : committeeThreshold (committeeOf fun j => (kitB.K.gen (s j)).1) = 3 := by simp [committeeThreshold, committeeOf, hdr, big]
  have hk : committeeClass (committeeOf fun j => (kitB.K.gen (s j)).1) = 32 := by simp [committeeClass, committeeOf, hdr, big, Up.most]
  refine ⟨by omega, by omega, by omega, hk, ?_, ?_⟩
  · rw [hn]; have := hf.2.1; rw [hc] at this; exact this
  · rw [hn]; have := hf.2.2.1; rw [hc] at this; exact this

open Classical Finset Function Shared.Games Moulin.Proof Common MeasureTheory
open Common (Sends)
open Aeneas.Std (Result)
open scoped ENNReal

theorem step_committee (g : Tables) (w : World bad g) (R : Bytes) (h : w.Fits kitB 0 R) :
    World.move kitB 1 bad g 0 (.committee 0 R) w = (true, { w with committees := (0, R) :: w.committees }) := by
  simp only [World.move, if_pos h]
theorem step_spawn (g : Tables) (w : World bad g) (R hedge : Bytes) (hR : ∃ x ∈ w.committees, x.2 = R)
    (hh : hedge.length = 64) :
    World.move kitB 1 bad g 0 (.spawn j1 R hedge 0 calm) w = (true, { w with
      proc := update w.proc j1 (some (R, false)), calls := update w.calls j1 0, made := w.made + 1,
      started := update w.started j1 (w.made, R) }) := by
  have hc : kitB.host j1 = j1 ∧ (∃ x ∈ w.committees, x.2 = R) ∧ hedge.length = 64 ∧ 0 < 2 ^ 64 := ⟨rfl, hR, hh, by norm_num⟩
  have hr : returned (bad.start g (List.ofFn (w.seeds j1)) hedge R 0 ⟨0, calm, w.disk j1, 0⟩) =
      some (some (R, false) : Option (bad.σ g)) := returned_ok _
  simp only [World.move, if_pos hc, World.spawn, hr]
theorem step_ask (g : Tables) (w : World bad g) (R : Bytes) (hp : w.proc j1 = some (R, false)) (hc : w.calls j1 = 0)
    (hd : ∀ a, w.disk j1 a = none) (hR : R.length ≤ 2 ^ 40) :
    World.move kitB 1 bad g 0 (.ask j1 .withdrawVouches calm 0) w = (.word true, { w with
      proc := update w.proc j1 (some (R, true)), calls := update w.calls j1 (w.calls j1 + 1),
      disk := update w.disk j1 (bad.disk g (R, true)),
      log := ⟨j1, (w.started j1).1, (w.started j1).2, .withdrawVouches, .word true, bad.disk g (R, true)⟩ :: w.log }) := by
  have hpass : w.Passes kitB 1 j1 .withdrawVouches ∧ 0 < 2 ^ 64 ∧ (calm.fails = true → ∀ d, Public.withdrawVouches ≠ .start d ∧
      Public.withdrawVouches ≠ .join d) :=
    ⟨⟨rfl, by simp [Public.strings], by simp [Public.nums], by rw [hc]; exact Nat.zero_lt_one, by rw [hc]; norm_num, trivial, (fun d h => by cases h),
      (fun d h => by rcases h with h | h <;> cases h)⟩,
      by norm_num, fun h => absurd h (by simp [calm])⟩
  have hr : returned (bad.call g .withdrawVouches ⟨0, calm, w.disk j1, 0⟩ (R, false)) =
      some ((.word true, (R, true)) : Shown × bad.σ g) := returned_ok _
  have hk : Keeps' (w.disk j1) (bad.disk g (R, true)) ∧ Fit (bad.disk g (R, true)) :=
    ⟨fun a h => absurd (hd a) h, fun a b h => by simp only [bad, if_true, Option.some.injEq] at h; rw [← h]; exact rec0_bytes_short g R hR⟩
  simp only [World.move, hp, if_pos hpass, World.take, hr, if_neg (not_not.2 hk)]

abbrev keysOf (s : Party big → Dig) : Party big → Bytes := fun j => (kitB.K.gen (s j)).1
theorem committee_length (s : Party big → Dig) : (committeeOf (keysOf s)).length = 4803 := by
  simp only [committeeOf, List.length_append, hdr_length, corrupt_length, pk_length, List.length_replicate]
theorem j1_honest : j1 ∉ big.corrupt := fun h => absurd (congrArg Fin.val (mem_singleton.1 h)) (by simp [j1])

theorem run_granted (g : Tables) (s : Party big → Dig) (hs : s j1 ≠ s j2) :
    ∃ w, distOn (fun x w => (PMF.uniformOfFintype (Fin 3 → Sixty)).map fun u => World.move kitB 1 bad g u x w)
      (biter (keysOf s)) ({ pk := keysOf s, seeds := s } : World bad g) = PMF.pure (.inr (.inl ([], noSig)), w) ∧
      Granted kitB g () w := by
  set R := committeeOf (keysOf s) with hR
  set w0 : World bad g := { pk := keysOf s, seeds := s }
  have h1 := step_committee g w0 R (fits_committee g s hs)
  set w1 : World bad g := { w0 with committees := (0, R) :: w0.committees }
  have h2 := step_spawn g w1 R (List.replicate 64 0) ⟨(0, R), List.mem_cons_self .., rfl⟩ (List.length_replicate ..)
  set w2 : World bad g := { w1 with
    proc := update w1.proc j1 (some (R, false)), calls := update w1.calls j1 0, made := w1.made + 1,
    started := update w1.started j1 (w1.made, R) }
  have h3 := step_ask g w2 R (by simp only [w2, Function.update_self]; try rfl) (by simp only [w2, Function.update_self])
    (fun _ => rfl) (by rw [hR, committee_length]; norm_num)
  refine ⟨(World.move kitB 1 bad g 0 (.ask j1 .withdrawVouches calm 0) w2).2, ?_, ?_⟩
  · simp only [biter, distOn, ans_pure, PMF.pure_bind]
    rw [h1]; dsimp only; rw [h2]
  · have hr := rec0_read g R (committee_form g s hs)
    rw [h3]
    refine ⟨j1, g.hashOf "cohort" [R], (rec0 R).clear, (0, R),
      ⟨rfl, by rw [clear_committee]; rfl, (rec0 R).bytes g, ?_, by rw [clear_called]; exact hr⟩, List.mem_cons_self ..,
      (clear_committee R).symm, ?_⟩
    · simp only [Function.update_self]; rfl
    · rw [if_pos (clear_origin R)]
      refine ⟨j1, mem_sdiff.2 ⟨by rw [big_on]; exact mem_univ _, j1_honest⟩, fun gr hgr => ?_⟩
      simp [w2, w1, w0, World.ledger, Ledger.step, Ledger.files, Ledger.drop] at hgr

theorem outer_le_one {γ : Type} (p : PMF γ) (s : Set γ) : p.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  exact (ENNReal.tsum_le_tsum fun x => Set.indicator_le_self _ _ x).trans (PMF.tsum_coe p).le
def seed0 : Party big → Dig := fun j _ => ⟨j.val, j.isLt.trans (by decide)⟩
theorem seed0_ne : seed0 j1 ≠ seed0 j2 := fun h => by
  have := congrFun h 0
  simp [seed0, j1, j2] at this

theorem play_ge (g : Tables) : (PMF.uniformOfFintype (Party big → Dig)) seed0 ≤
    (play kitB 1 bad g biter).toOuterMeasure {e | e.2.broke ∨ Lost kitB g e.1 e.2} := by
  obtain ⟨w, hw, hg⟩ := run_granted g seed0 seed0_ne
  rw [play, PMF.toOuterMeasure_bind_apply]
  refine le_trans ?_ (ENNReal.le_tsum seed0)
  show _ ≤ _ * (distOn _ (biter (keysOf seed0)) ({ pk := keysOf seed0, seeds := seed0 } : World bad g)).toOuterMeasure _
  rw [hw, PMF.toOuterMeasure_pure_apply, if_pos (show ((.inr (.inl ([], noSig)) : Named big), w) ∈
    {e : Named big × World bad g | e.2.broke = true ∨ Lost kitB g e.1 e.2} from Or.inr (Or.inr (Or.inr (Or.inl hg)))), mul_one]

theorem calls_biter (pk : Party big → Bytes) : Law.Calls Move.isOra (biter pk) 0 :=
  ⟨by simp [Move.isOra], fun _ => ⟨by simp [Move.isOra], fun _ => ⟨by simp [Move.isOra], fun _ => trivial⟩⟩⟩
theorem sends_biter : Sends Move.isOra biter 3 := fun _ =>
  ⟨by simp [Move.isOra], fun _ => ⟨by simp [Move.isOra], fun _ => ⟨by simp [Move.isOra], fun _ => trivial⟩⟩⟩

/-- Some program loses, by Lost or by a call that does not return, with a chance above 0 at each rest of the tables. The
attacker makes at most three moves and no oracle call, and a process takes at most one call. -/
def Control : Prop := ∃ (P : Program big) (A : Attacker big (Named big)), (∀ i, Law.Calls Move.isOra (A i) 0) ∧
  Sends Move.isOra A 3 ∧ ∀ r, 0 < chance kitB 1 P r (fun g o w => Lost kitB g o w) A
theorem control : Control := by
  refine ⟨bad, biter, calls_biter, sends_biter, fun r => ?_⟩
  have : IsProbabilityMeasure Drawn.dist := by unfold Drawn.dist; infer_instance
  set c := (PMF.uniformOfFintype (Party big → Dig)) seed0
  have hc0 : 0 < c := by
    simp only [c, PMF.uniformOfFintype_apply]
    exact ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
  unfold chance upper
  apply ENNReal.toReal_pos
  · refine (lt_of_lt_of_le hc0 (le_iInf fun u => le_iInf fun _ => le_iInf fun hu => ?_)).ne'
    calc c = ∫⁻ _, c ∂Drawn.dist := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ d, u d ∂Drawn.dist := lintegral_mono fun d => (play_ge _).trans (hu d)
  · refine ne_top_of_le_ne_top ENNReal.one_ne_top (iInf_le_of_le (fun _ => 1) (iInf_le_of_le measurable_const
      (iInf_le_of_le (fun d => outer_le_one _ _) ?_)))
    rw [lintegral_const, measure_univ, mul_one]
end Refine.MoulinMajorityFull.TopWitness
