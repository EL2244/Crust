import Refine.MoulinMajorityFull.Proof.OpenHalf
import Refine.MoulinMajorityFull.Proof.ReshareSumRound
open MoulinMajority MoulinMajority.Check
open moulin_majority_full.field.Fp.Insts
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup}

theorem trade_one {ρ n : ℕ} {H : Here G} (hK : KeygenAt H ρ n)
    {f : MoulinMajority.Field G} (hfl : H.l.task.rounds.getD n [] = [f]) (hsend : f.senders H.l.task = H.l.task.partyList)
    (hsrc : ∀ j ∈ f.sources H.l.task H.l.party, j ∈ H.l.task.partyList ∧ j ≠ H.l.party)
    (hcm : Loops.piecesCount (f.common H.l.task) ≤ Usize.max ∧ 8 * sizeOf' (f.common H.l.task) + 64 ≤ Usize.max)
    (hpv : Loops.piecesCount (privateForms H.l.task H.l.party f) ≤ Usize.max ∧
      8 * sizeOf' (privateForms H.l.task H.l.party f) + 64 ≤ Usize.max)
    {fs : alloc.vec.Vec wire.Field} {c : wire.Field} (hfs : fs.val = [c]) (hc : FieldIs H.l.task n false c f) (hn0 : n ≠ 0) :
    TradeFits fs H .committed .other := by
  have hf0 : (H.staged .other).l.fields = H.l.fields := rfl
  have hF : H.l.fields = [f] := by rw [MoulinMajorityFull.Coordinator.Again.fields_of hK.attempts, hK.count, hfl]
  have hS : H.l.party ∈ H.l.task.partyList := (Finset.mem_sort _).2 hK.party
  have hnew : H.l.task.receivers = ∅ := by rw [hK.task]; rfl
  have h0 : H.l.task.attempts = 0 := by rw [hK.task]; rfl
  obtain ⟨hside, hnn, -⟩ := hc
  have hfrom : c.from ≠ .Coordinator := by
    intro h
    rw [h, hsend] at hside
    simp [sideParties] at hside
    rw [hside] at hS
    simp at hS
  have hrep : ∀ bare : Bool, replyFieldsOf bare [f] = [f] ∨ replyFieldsOf bare [f] = [] := by
    intro bare
    cases bare
    · simp [replyFieldsOf]
    · by_cases e : (f matches .echo ..) <;> simp [replyFieldsOf, List.filter_cons]
  refine ⟨⟨c, by simp [hfs], hfrom⟩, (fun ⟨c'', hc'', h''⟩ c' hc' => ?_), (fun bare => ?_), (fun bare => ?_), hK.shows, (fun h => nomatch h),
    (fun i f' hf' _ i' hi' => ?_), (fun h => absurd h0 h), (fun _ f' hf' _ j hj => ?_), (fun _ _ _ => by rw [hK.count]; exact hn0)⟩
  · rw [hfs, List.mem_singleton] at hc''
    subst hc''
    exact absurd h'' (hnn hnew).1
  · rw [hf0, hF]
    refine ⟨by simpa using hcm.1, ?_⟩
    rcases hrep bare with e | e <;> rw [e]
    · simpa [formsOf] using hpv.1
    · simp [formsOf, Loops.piecesCount]
  · rw [hf0, hF]
    refine ⟨by simpa [formsOf] using hcm.2, ?_⟩
    rcases hrep bare with e | e <;> rw [e]
    · simpa [formsOf] using hpv.2
    · simp [formsOf, sizeOf']
      scalar_tac
  · rw [hf0, hF] at hf'
    rcases i with _ | i
    · omega
    · simp at hf'
  · rw [hf0, hF, List.mem_singleton] at hf'
    subst hf'
    obtain ⟨hj1, hj2⟩ := hsrc j hj
    exact hK.keys j hj1 hj2

theorem trade_sums {ρ : ℕ} {H : Here G} (hK : KeygenAt H ρ 23)
    {fs : alloc.vec.Vec wire.Field} (hfs : moved.summed (Array.make 2#usize [1301#usize, 1301#usize]) = ok fs) :
    TradeFits fs H .committed .other := by
  obtain ⟨y, hy, c, hc1, -, hc2⟩ := spec_imp_exists (summed_spec (G := G) 1301#usize 1301#usize)
  rw [hfs] at hy
  obtain rfl : fs = y := by simpa using hy
  refine trade_one (hn0 := by norm_num) hK (f := .sum H.l.task.partyList [(false, 1301), (true, 1301)]) ?_ (by simp [Field.senders]) ?_ ?_ ?_ hc1
    (by simpa using hc2 H.l.task 23 false)
  · rw [hK.task]; simp [Task.rounds, checkRounds]
  · intro j hj; simp [Field.sources, Field.targets] at hj
  · simp [Field.common, Loops.piecesCount, sizeOf', Form.size, width]; scalar_tac
  · simp [privateForms, Field.sources, Field.targets, Loops.piecesCount, sizeOf']; scalar_tac

theorem trade_omega (hok : G.Ok) {ρ : ℕ} {H : Here G} (hK : KeygenAt H ρ 24)
    {fs : alloc.vec.Vec wire.Field} (hfs : key.omega_fields = ok fs) :
    TradeFits fs H .committed .other := by
  obtain ⟨y, hy, c, hc1, hc2⟩ := spec_imp_exists (omega_fields_spec (G := G))
  rw [hfs] at hy
  obtain rfl : fs = y := by simpa using hy
  have hnd : H.l.task.partyList.Nodup := Finset.sort_nodup _ _
  have hall := allParties_length_le hok hK.ok
  have hnews : H.l.task.receiverList = [] := by rw [hK.task]; simp [Task.receiverList, Task.receivers]
  have hl : H.l.task.partyList.length ≤ 256 := le_trans (by simp [allParties]) hall
  refine trade_one (hn0 := by norm_num) hK (f := .echo "omega" H.l.task.partyList H.l.task.partyList [(false, 12)] []) ?_ (by simp [Field.senders]) ?_ ?_ ?_ hc1
    (hc2 H.l.task 24 false hK.zero)
  · rw [hK.task]; simp [Task.rounds, checkRounds]
  · intro j hj
    simp only [Field.sources, Field.senders, Field.targets, Bool.false_eq_true, if_false, List.mem_filter] at hj
    exact ⟨hj.1, fun e => by subst e; exact (hnd.not_mem_erase) (of_decide_eq_true hj.2)⟩
  · simp [Field.common, Field.senders, Field.entry, Loops.piecesCount, sizeOf', Form.size, width]; scalar_tac
  · have hs : (Field.sources H.l.task H.l.party (.echo "omega" H.l.task.partyList H.l.task.partyList [(false, 12)] [] : MoulinMajority.Field G)).length ≤ 256 :=
      le_trans (List.length_filter_le _ _) (by simpa [Field.senders] using hl)
    simp [privateForms, Field.piece, Loops.piecesCount, sizeOf', Form.size]
    scalar_tac

theorem trade_tz (hok : G.Ok) {ρ : ℕ} {H : Here G} (hK : KeygenAt H ρ 25)
    {points : secret.Secret (alloc.vec.Vec field.Fp)} {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)}
    (hf : Formed Moulin_majority_fullOpenOpens (.Spread .Tz) 1536#usize points fs dt) :
    TradeFits fs H .committed .other := by
  obtain ⟨v, fl, e, hv, hfl, he, hfs, hdt⟩ := hf
  have hvis : VecIs v (false, 1536) := by
    have hs : wire.Vector.of Moulin_majority_fullFieldScalar 1536#usize ⦃ u => VecIs u (false, 1536) ⦄ := by
      unfold wire.Vector.of
      exact spec_bind (spec_ok _ |>.2 rfl) fun bb hbb => spec_bind fpLaws.modulus fun m hm =>
        (spec_ok _).2 ⟨rfl, by subst hbb; rw [Bits.bits_p]; rfl, hm⟩
    obtain ⟨u, hu, hu'⟩ := spec_imp_exists hs
    have : u = v := by rw [← Option.some_inj]; simpa [hu] using hv
    exact this ▸ hu'
  have hfield : FieldIs H.l.task 25 false fl (.batched "Tz" (false, 1536)) := by
    obtain ⟨u, hu, h1, h2, -, h4, h5, h6, h7⟩ := spec_imp_exists (field_of_spec (wire.Route.Spread wire.Name.Tz)
      (alloc.vec.Vec.from [v] (by scalar_tac)))
    have : u = fl := by rw [← Option.some_inj]; simpa [hu] using hfl
    subst this
    have z := hK.zero
    have hvv : u.entry.val = [v] := by rw [h4]; rfl
    simp_all [FieldIs, VecsAre, sideParties, Field.senders, routeKind, routeFrom, routeTo, routeName, nameOf]
  have hnd : H.l.task.partyList.Nodup := Finset.sort_nodup _ _
  have hall := allParties_length_le hok hK.ok
  have hl : H.l.task.partyList.length ≤ 256 := le_trans (by simp [allParties]) hall
  have hg : H.l.task.groups 1536 ≤ 1536 := by unfold Task.groups ceilDiv; exact Nat.div_le_of_le_mul (by omega)
  refine trade_one (hn0 := by norm_num) hK (f := .batched "Tz" (false, 1536)) ?_ (by simp [Field.senders]) ?_ ?_ ?_ hfs hfield
  · rw [hK.task]; simp [Task.rounds, checkRounds]
  · intro j hj
    simp only [Field.sources, Field.senders, Field.targets, Bool.false_eq_true, if_false, List.mem_filter] at hj
    exact ⟨hj.1, fun e => by subst e; exact (hnd.not_mem_erase) (of_decide_eq_true hj.2)⟩
  · simp [Field.common, Loops.piecesCount, sizeOf']; scalar_tac
  · have hs : (Field.sources H.l.task H.l.party (.batched "Tz" (false, 1536) : MoulinMajority.Field G)).length ≤ 256 :=
      le_trans (List.length_filter_le _ _) (by simpa [Field.senders] using hl)
    simp [privateForms, Field.piece, Loops.piecesCount, sizeOf', Form.size, width]
    have e2 : (Field.sources H.l.task H.l.party (.batched "Tz" (false, 1536) : MoulinMajority.Field G)).length *
        ((H.l.task.groups 1536 * 44 + 7) / 8 + 32) ≤ 256 * ((1536 * 44 + 7) / 8 + 32) := Nat.mul_le_mul hs (by omega)
    constructor <;> scalar_tac

theorem trade_t (hok : G.Ok) {ρ : ℕ} {H : Here G} (hK : KeygenAt H ρ 26)
    {cr : quorum.Quorum} (hcr : QuorumIs cr H.l.task) {fs : alloc.vec.Vec wire.Field} (hfs : key.t_fields cr = ok fs) :
    TradeFits fs H .committed .other := by
  have hf1 : H.l.task.f + 1 ≤ Usize.max := by have := hK.small; simp only [Small, List.length_append] at this; omega
  obtain ⟨y, hy, c, hc1, hc2⟩ := spec_imp_exists (t_fields_spec hcr hf1 hK.zero)
  rw [hfs] at hy
  obtain rfl : fs = y := by simpa using hy
  have hnd : H.l.task.partyList.Nodup := Finset.sort_nodup _ _
  have hall := allParties_length_le hok hK.ok
  have hl : H.l.task.partyList.length ≤ 256 := le_trans (by simp [allParties]) hall
  have hg : H.l.task.groups 1536 ≤ 1536 := by unfold Task.groups ceilDiv; exact Nat.div_le_of_le_mul (by omega)
  refine trade_one (hn0 := by norm_num) hK (f := .echo "T" H.l.task.partyList H.l.task.partyList
    [(false, H.l.task.groups 1536), (false, 2), (false, 21), (true, 21)] []) ?_ (by simp [Field.senders]) ?_ ?_ ?_ hc1
    (hc2 26 false)
  · rw [hK.task]; simp [Task.rounds, checkRounds]
  · intro j hj
    simp only [Field.sources, Field.senders, Field.targets, Bool.false_eq_true, if_false, List.mem_filter] at hj
    exact ⟨hj.1, fun e => by subst e; exact (hnd.not_mem_erase) (of_decide_eq_true hj.2)⟩
  · simp [Field.common, Field.senders, Field.entry, Loops.piecesCount, sizeOf', Form.size, width]
    have e2 : H.l.task.partyList.length * ((H.l.task.groups 1536 * 44 + 7) / 8 + 188) ≤ 256 * ((1536 * 44 + 7) / 8 + 188) :=
      Nat.mul_le_mul hl (by omega)
    constructor <;> scalar_tac
  · have hs : (Field.sources H.l.task H.l.party (.echo "T" H.l.task.partyList H.l.task.partyList
        [(false, H.l.task.groups 1536), (false, 2), (false, 21), (true, 21)] [] : MoulinMajority.Field G)).length ≤ 256 :=
      le_trans (List.length_filter_le _ _) (by simpa [Field.senders] using hl)
    simp [privateForms, Field.piece, Loops.piecesCount, sizeOf', Form.size]
    scalar_tac

end Refine.MoulinMajorityFull
