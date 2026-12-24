import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Met
import MoulinMajority.Adaptive.OnBytes.Counted.Witness.WonPath
import MoulinMajority.Adaptive.OnBytes.Counted.Witness.WonQuiet
import MoulinMajority.Adaptive.OnBytes.Witness.Won
/-! # The game can be won through the calls -/
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Adaptive.OnBytes.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop Cost
open Cost.Data (code)
open MoulinMajority.Adaptive.Witness (three three_fit three_f without_runs)
open MoulinMajority.Adaptive.OnBytes.Witness MoulinMajority.Adaptive.OnBytes.Witness.Run
open MoulinMajority.ByteMove.Run (Tri)
open MoulinMajority.ByteMove.Run.OnBytes (fallen)
open MoulinMajority.Counted.Witness (Mv sampler samples)
variable {G : Setup}

/-- The signature with the response 0 and no hint. -/
def guess : Sig := ⟨take 48 Chain.full, 0, fun _ => false⟩
attribute [local irreducible] verify digest in
/-- Where H is constant and no session is listed, this signature wins under each stored key. -/
theorem guess_wins {g : (z : Box.Ora) → z.Ans} (hg : ∀ y, g (.h y) = Chain.full) {z : Stand G} (hz : z.Capped) {all no y} (hf : y.1 ∉ z.fallen)
    (hy : z.s.stored[no]? = some y) (hs : z.s.sessions = []) : fixed g (stock all false (.forged no [] guess) z) = .pure true := by
  have hc : z.Counts (.forged no [] guess) := ⟨hz, fun e he => Option.some.inj (hy.symm.trans he) ▸ hf⟩
  have hh : Adaptive.hash = MoulinMajority.hash := rfl
  have ok (k : PK) : Hop.eval g (verify MoulinMajority.hash k [] guess) := by
    unfold verify
    simp only [guess, recompute, digest, MoulinMajority.hash, eval_bind, eval_pure, eval_call, hg]
    exact ⟨lt_of_le_of_lt (Finset.sup_le fun i _ => by simp [centred] : _ ≤ 1) (by norm_num), trivial⟩
  simp only [stock, Stand.wins, if_pos hc, adversaryWins, hy, Option.elim_some, fixed_map, fixed_bind, call, fixed, PMF.pure_bind, hh,
    fixed_eval _ (MoulinMajority.Witness.More.noDraw_verify _ _ _), fixed_eval _ (MoulinMajority.Witness.noDraw_digest _ _), fixed_pure, PMF.pure_map]
  simp [ok, hs, Win.Stock, KeyOnly.weight, show guess.h = fun _ => false from rfl]
/-- A move of a key generation as a call. -/
def asCall : Mv Tri → Call three | .roster ρ d => .committee ρ d | .start j d => .start j d | .reply c u v => .reply c u v
theorem read_moves (o : Win) (h) : ∀ ms : List (Mv Tri),
    (script o (ms.map asCall ++ [.fall h])).via Call.read = OnBytes.Witness.script o (ms.map fallen ++ [.fall h])
  | [] => rfl
  | m :: ms => by cases m <;> exact congrArg (Prog.ask _) (funext fun _ => read_moves o h ms)
theorem wins : Wins := by
  obtain ⟨g, pk, s₀, s, l, ms, fair, hg, a, p, same, len, short, none', nf, no, held, runs⟩ := made_short
  obtain ⟨y, _, hy⟩ := List.exists_cons_of_ne_nil held
  obtain ⟨h, ne⟩ := exists_ne y.1
  have quiet := Always.along (B := fun t => Quiet t.1.2.2) (host_quiet kit) p
    (by rw [show s₀.1.2.2 = _ from (first_state a).2.1]; exact fun _ => ⟨rfl, nofun⟩) no
  have fall := host_fall kit s h ⟨by rw [show St.wire s = s.1.1 from rfl, none', Stand.fallen, nf]; rfl, by simp [none']⟩ (drawn_reached ⟨s₀, l, a, p⟩) rfl
    (by simp [none']) fun ρ => by
      rw [show St.wire s = s.1.1 from rfl, none', places_eq, empty_union, three_f]; exact (card_le_card inter_subset_right).trans (card_singleton _).le
  have st : (fellAll s h).steps = s.1.2.2.without h := by rw [fellAll, places_eq, sort_singleton]; rfl
  have w (all) : fixed (oraTab kit g) (stock all false (.forged 0 [] guess) (fellAll s h).steps) = .pure true := by
    rw [st]
    refine guess_wins (z := s.1.2.2.without h) (y := y) hg (capped (z := s.1.2.2.without h) no (without_runs ..) fun c y e => ?_)
      (by simp [Stand.fallen, Stand.without, nf, ne.symm]) (congrArg (·[0]?) hy) quiet.1
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans e); exact runs c a ha
  have pos (last : Win → Stand three → Box.X Bool) (e : fixed (oraTab kit g) (last (.forged 0 [] guess) (fellAll s h).steps) = .pure true) :
      0 < (onBytes kit last).chance (onWire fun _ => script (.forged 0 [] guess) (ms.map asCall ++ [.fall h])) :=
    (chance_pos fair last _ a (p.snoc (x := .fall h) (by unfold Answers; rw [fall]; exact (PMF.mem_support_pure_iff _ _).2 rfl)) e).trans_eq
      (congrArg _ (funext fun _ => by rw [List.map_append, same]; exact (read_moves ..).symm))
  refine ⟨three, kit, sampler, ms.map asCall, h, 0, [], guess, fun M hM B hB => ?_, fun _ => script_calls _ _ _ _ (List.countP_eq_zero.2 fun z m => ?_).le,
    fun all => ⟨pos _ (w all), pos _ (by rw [fixed_map, w, PMF.pure_map, st]; simp [Stand.fallen, Stand.without])⟩⟩
  · rw [mem_Icc] at hM hB
    refine ⟨given_plain ⟨three_fit, le_rfl, samples, by dsimp only; omega, fun j => (Nat.div_le_self ..).trans_lt (j.2.trans (by decide)),
      fun _ => by show 3 < _; decide, Nat.zero_le _⟩ kit_ok rfl (by decide) (by decide +kernel), sized M hM.2,
      brief_script (by simp [len]; omega) (fun z m => le_trans ?_ hB.1) (le_trans ?_ hB.1)⟩
    · obtain m | m := List.mem_append.1 m
      · obtain ⟨x, m', rfl⟩ := List.mem_map.1 m
        have := short x m'
        cases x <;> exact this
      · exact List.mem_singleton.1 m ▸ (by decide : ∀ h : Party three, (code (Call.fall h)).size ≤ _) h
    · exact ((Adaptive.Counted.Witness.sizes.2.2.2 0 (by norm_num)).1 [] guess (length_take48 _)).trans (by decide)
  · obtain m | m := List.mem_append.1 m
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 m
      cases x <;> exact Bool.false_ne_true
    · rw [List.mem_singleton.1 m]; exact Bool.false_ne_true
end MoulinMajority.Adaptive.OnBytes.Counted.Witness
