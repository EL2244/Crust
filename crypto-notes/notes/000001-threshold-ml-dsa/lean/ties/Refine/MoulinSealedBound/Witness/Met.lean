import Refine.MoulinSealedBound.Witness
import Refine.MoulinSealedBound.Proof.Transfer
import Refine.MoulinMajority.Witness.Party
import MoulinMajority.Sealed.Witness.Short
import MoulinMajority.Proof.ByteEncode
/-! # The premises can be met -/
noncomputable section
namespace Refine.MoulinSealedBound
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sessions (types holding Shares Room Memory)
open Refine.Moulin (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open Common.Hop MoulinMajority.Witness MoulinMajority.Linking.Mch
open MoulinMajority.Sessions (mine drive drive_calls isStart startsBatch share)
set_option exponentiation.threshold 2100

theorem quad_laid : Laid quad := ⟨quad_ok, fun ρ => by
  by_cases h : ρ = 0
  · rw [h, quad_on0]; decide
  · rw [quad_onne h]; simp⟩
theorem after_some {β γ : Type} {r : Result β} {f : β → Option γ} {w} (h : after r f = some w) : ∃ x, f x = some w := by
  unfold after at h; split at h
  exacts [⟨_, h⟩, nomatch h]
/-- A process that a first call puts on an empty machine holds a batch. -/
theorem opens_batch {N : Setting G V} {X i store p task period seed w s} (h : opens N X i store {} p task period seed = some w) (hs : w.2.procs p = some s) :
    ∃ x, s.stands = .batch x := by
  unfold opens at h
  dsimp only at h
  split at h
  swap; · cases h; cases hs
  obtain ⟨_ | x, h⟩ := after_some h
  · cases h
  obtain ⟨y, h⟩ := after_some h
  obtain ⟨⟨z, m⟩ | a, h⟩ := after_some h
  · dsimp only at h; split at h
    · cases h
    obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [update_self, Option.some.injEq] at hs
    exact ⟨z, hs ▸ rfl⟩
  · cases h; cases hs
theorem met_of (online : OnlinePart) (batch : BatchPart) : Met := fun wide => by
  obtain ⟨g, key, xs, z, home, len, no, st, m, all⟩ := Short.keys
  let N : Setting quad Unit := ⟨((fun _ => ((), fun k => decide (k = key))) <$> drive xs : Sessions.Moves _ _), fun _ _ => 3, 0,
    Refine.Moulin.Witness.committeeBytes 4 0, fun _ => List.ofFn (0 : Dig)⟩
  let X : Refine.Moulin.Tables := ⟨fun f => ofBytes f 0, g, Refine.Moulin.Witness.scheme, 0, fun _ => Classical.arbitrary _, 0, 0⟩
  let o := table (G := quad) X
  have suits : Suits N := ⟨quad_laid, by
    rw [show N.home = 0 from rfl, quad_on0, card_univ, Fintype.card_fin]; exact Refine.Moulin.Witness.committee_formed (n := 4) 0 (by norm_num),
    fun _ => List.length_ofFn, wide⟩
  let kept := z.2.stored.filter fun y => decide (y.2.1 = key) && decide (y.2.1.committee = 0)
  have mk : key ∈ kept.map (·.2.1) := let ⟨v, u⟩ := all ⟨1, by decide⟩ (by rw [quad_on0]; decide)
    List.mem_map.2 ⟨_, List.mem_filter.2 ⟨u, by simp [home]⟩, rfl⟩
  have sole (k) (u : k ∈ kept.map (·.2.1)) : k = key := by
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 u
    exact of_decide_eq_true (Bool.and_eq_true_iff.1 (List.mem_filter.1 my).2).1
  have lift {c : Move quad → Bool} {n} (h : Law.Calls c (drive xs) n) : Law.Calls c N.form.driver n :=
    Law.calls_map (p := N.driver) (f := fun r => (r.1, fun k => r.2 k && decide (k.committee = N.home))) |>.2 (Law.calls_map.2 h)
  have calls (c : Move quad → Bool) : Law.Calls c N.form.driver 108 := lift (Law.calls_mono (drive_calls c xs) (List.countP_le_length.trans len))
  have drawn : ((kept.map (·.2.1), ()), fun i => ((mine kept i, fun _ => 0, 0), {}), ()) ∈ (fixed o (onBytes N).setup).support := by
    show _ ∈ (fixed o (Prog.via _ (_ >>= _))).support
    rw [Hop.via_bind, fixed_bind, Common.via_via, fixed_via _ g o fun _ => rfl]
    rw [show N.form.driver = (fun _ => ((), fun k => decide (k = key) && decide (k.committee = 0))) <$> drive xs from Functor.map_map (f := Prog _ _) .., Threshold.serve_map', fixed_map]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, ?_⟩
    refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  have admits (j) (hj : j ∈ quad.members 0 \ quad.corrupt) : Admits j (mine kept j) (.batch (quad.members 0) key 4) := by
    obtain ⟨v, u⟩ := all j hj
    refine ⟨⟨(by rw [home] : quad.members 0 ⊆ quad.members key.committee), ⟨j, (mem_sdiff.1 hj).1⟩, ?_, le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩, rfl, (mem_sdiff.1 hj).1, ?_⟩
    · show 3 ≤ #(quad.members 0); rw [quad_on0]; decide
    · simp only [share, State.share, Task.parties, (mem_sdiff.1 hj).1, if_true, Option.isSome_map]
      exact List.find?_isSome.2 ⟨(j, key, v), List.mem_map.2 ⟨_, List.mem_filter.2 ⟨u, by simp [home]⟩, if_pos rfl⟩, by simp⟩
  refine ⟨quad, N, X, 108, 108, 3, suits, Refine.Moulin.Witness.sized, ⟨quad_ok, ⟨lift (no ▸ drive_calls startsBatch xs), calls _, calls _,
      lift (Law.calls_mono (n := xs.countP isStart) (by convert drive_calls isStart xs using 2; rename_i x; cases x <;> rfl) st),
      by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [Sealed.OnBytes.moves]⟩, by norm_num [own, quad]⟩,
    _, drawn, key, mk, ⟨.inl ⟨key, mk, rfl, fun k u _ => ?_⟩, fun h u => ?_⟩,
    (by decide : 0 < quad.f 0), by rw [show N.home = 0 from rfl, quad_on0, univ_inter]; rfl, ?_⟩
  · rw [sole k u]; exact ⟨rfl, Nat.le_add_right ..⟩
  · have T3 : (holding quad Unit N.level (kept.map (·.2.1)) key).com.T = 3 := rfl
    have bad (c) (u : ¬ (model N.form).Honest ⟨(kept.map (·.2.1), ()), quad.corrupt.toList.map .corrupt⟩ (holding quad Unit N.level (kept.map (·.2.1)) key) c) :
        c ∈ quad.corrupt := by
      by_contra n
      exact u ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, v, _⟩ => n (by cases e; simpa [Threshold.Log.Corrupt] using v)⟩
    obtain rfl : h = holding _ Unit N.level (kept.map (·.2.1)) key := by
      induction u with
      | first => rfl
      | next _ a ih =>
        subst ih
        obtain ⟨aux, a⟩ := a
        refine absurd (T3.symm.trans_le (le_trans a (card_le_card (t := quad.corrupt) fun c m => (mem_filter.1 m).2.elim ?_ (bad c)))) (by decide)
        rintro ⟨i, -, run, _, _, m⟩; simp at m
    exact ⟨(card_le_card (t := quad.corrupt) fun c m => bad c (mem_filter.1 m).2).trans_lt (by rw [T3]; decide),
      (card_le_card (t := quad.corrupt) fun c m => bad c (mem_filter.1 m).2).trans (by show _ ≤ _ - 1; rw [T3]; decide)⟩
  · let zero : Bytes := List.ofFn (0 : Dig)
    let parts : List Bytes := [text "moulin-m-1", [2], [4], zero, [4, 1, 2, 3, 4], zero, zero, text "sealed"]
    have named : N.task (kept.map (·.2.1)) parts = some (.batch (quad.members 0) key 4) := by
      obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨key, mk, decide_eq_true rfl⟩ : ((kept.map (·.2.1)).find? (N.name · = zero)).isSome)
      cases sole k (List.mem_of_find?_eq_some e)
      have S : ((quad.members 0).filter fun i => ([4, 1, 2, 3, 4] : Bytes).tail.contains (.ofNat 256 (quad.point i))) = quad.members 0 := by
        rw [quad_on0]; decide
      simp only [Setting.task, parts, e, show N.home = 0 from rfl, S, Option.bind_some]
      rw [if_pos ⟨trivial, by rw [quad_on0, show (univ : Finset (Party quad)).sort (· ≤ ·) = List.finRange 4 from Fin.sort_univ 4]; decide +kernel⟩]
      rfl
    have short : (encode parts).length < 2 ^ 10 := by decide +kernel
    have dec : decodeParts (encode parts) = some parts := Byte.decode_encode _ (lt_of_lt_of_le short (by norm_num))
    refine ⟨encode parts, fun j hj => ?_⟩
    let F : Fixed quad Unit := ⟨N, X, fun x => x.law.support_nonempty.some, j, (mine kept j, fun _ => 0, 0)⟩
    have good := setup_good (N := N) _ _ (fixed_setup (N := N) o ▸ drawn) j
    have hF : F.Good := ⟨suits, Refine.Moulin.Witness.sized, good.2.1, good.2.2⟩
    obtain ⟨R, hR, -⟩ := online _ _ F hF
    obtain ⟨B, hO, -⟩ := batch _ _ F hF R hR
    have pub : F.store.1.map (·.2.1) = kept.map (·.2.1) := by
      simp only [F, mine, List.map_map]; exact List.map_congr_left fun y _ => by dsimp only [Function.comp]; split_ifs <;> rfl
    have ord : Hop.eval F.octet (F.N.order (F.store.1.map (·.2.1)) (.open 0 (encode parts) 0 0)) =
        .start 0 (.batch (quad.members 0) key 4) (2 ^ 65, 0) parts := by
      rw [pub]
      simp only [F, Setting.order, dec, Option.bind_some, named, Option.map_some]
      simp only [Hop.eval_bind, Hop.eval_pure]
      rw [if_pos ⟨rfl, rfl⟩, if_pos (show Task.slots _ = 0 from rfl), show ((0 : Fin (2 ^ 64)) : ℕ) + 2 ^ 64 * 2 = 2 ^ 65 by simp]
    obtain ⟨w, e₁, e₂, -, e₃⟩ := hO {} {} 0 (encode parts) 0 0 (short.trans (by norm_num)) ⟨rfl, fun _ => .none⟩
    rw [ord, Desk.step, if_pos ⟨rfl, admits j hj, pub ▸ named⟩] at e₂ e₃
    refine ⟨_, w.2, e₁.trans (congrArg some (Prod.ext e₂ rfl)), ?_⟩
    have at0 := e₃ 0
    simp only [Fixed.runs, Hop.eval_map, update_self] at at0
    generalize hs : w.2.procs 0 = q at at0
    cases at0 with
    | some u =>
      rename_i s
      obtain ⟨x, hx⟩ := opens_batch e₁ hs
      exact ⟨s, x, rfl, u.1, hx⟩
end Refine.MoulinSealedBound
