-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.FlowCausal`.
import MoulinHelped.Adaptive.Static.Proof.Packed.FlowHands
import MoulinHelped.Adaptive.Static.Proof.Packed.SizeAll
import MoulinHelped.Adaptive.Static.Proof.Packed.SizePlaces
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Frame
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {t : Task G} {i : Party G} {o o' : PartyState G} {n : ℕ}

theorem covers_keys (hk : o.streams = o'.streams) : covers t i o = covers t i o' := by
  cases o; cases o'; cases hk; rfl
variable (ok : Ok t) (pts : ∀ b x, x < place t b n → points t i o b x = points t i o' b x)
include pts
theorem plain_sight {x : Affine} (h : Plain t (place t false n) x) : eval t i o x = eval t i o' x :=
  h _ _ fun e he _ => congrArg Prod.fst (pts false e he)
theorem kept_sight {x : Affine} (h : KeptOnly t (place t true n) x) : eval t i o x = eval t i o' x :=
  h _ _ fun e he _ => congrArg Prod.fst (pts true e he)
omit pts in
theorem onPoints_sight {v v' : Affine → Moulin.Fp} {c : List (Affine × Affine) × Affine} (h : v c.2 = v' c.2)
    (hp : ∀ p ∈ c.1, v p.1 = v' p.1 ∧ v p.2 = v' p.2) : onPoints v c = onPoints v' c := by
  rw [onPoints, onPoints, h, List.map_congr_left fun p m => by rw [(hp p m).1, (hp p m).2]]
theorem showing_sight (hk : o.streams = o'.streams) (r : Broadcast G) {l : List SlotRelation} (h : ∀ x ∈ l, Plain t (place t false n) x.l ∧
    ∀ p ∈ x.pairs, Plain t (place t false n) p.1 ∧ Plain t (place t false n) p.2) : covered t i r n l o = covered t i r n l o' := by
  unfold covered
  rw [covers_keys hk]
  refine congrArg ofP (funext fun j => ?_)
  rcases e : l[j]? with _ | x
  · simp only [Option.elim]
  obtain ⟨h1, h2⟩ := h x (List.mem_of_getElem? e)
  simp only [Option.elim]
  rw [onPoints_sight (plain_sight pts h1) fun p m => ⟨plain_sight pts (h2 p m).1, plain_sight pts (h2 p m).2⟩]
include ok
theorem cx_sight (hn : 3 ≤ n) {x : ℕ} (hx : x < 2816 * t.candidates) : nonceMask t i o x = nonceMask t i o' x := by
  obtain ⟨-, ⟨u1, -⟩, ⟨-, -, c1, -⟩, -⟩ := sizes G t ok
  have c0 : 0 < polysPerUnit t := Nat.pos_of_ne_zero fun e => by rw [e] at u1; omega
  have low : (count t true).1 ≤ place t true n := place_three.ge.trans (place_le_of hn)
  have lt : tieAt t (polysPerUnit t * (x / 256) + x % 256 % polysPerUnit t) (x % 256 / polysPerUnit t) < rest t true :=
    ok.facts.tieAt_lt ((split_lt (M := 11 * t.candidates) (Nat.mod_lt _ c0) (by omega)).trans_le (by rw [← mul_assoc, mul_comm (polysPerUnit t)]; omega))
      (Nat.div_lt_of_lt_mul (by omega))
  have e1 : rest t true ≤ (count t true).1 := by rw [count_true, top, if_pos rfl]; omega
  have e2 : (count t true).2 = 2816 * t.candidates + t.macCount.2 + 32 := rfl
  rw [nonceMask, nonceMask, pts true _ (by omega), pts true x (by omega)]
theorem share_sight (hk : o.streams = o'.streams) (hn : 3 ≤ n) {x : ℕ} (hx : x < 2816 * t.candidates) (P : Plan) :
    P.weightedMask t i o x = P.weightedMask t i o' x ∧ P.additiveShare t i o x = P.additiveShare t i o' x := by
  have : P.weightedMask t i o x = P.weightedMask t i o' x := by
    simp only [Plan.weightedMask, Plan.cx_packed ok.packed, Pi.smul_apply, cx_sight ok pts hn hx]
  exact ⟨this, by rw [Plan.additiveShare, Plan.additiveShare, this, hk]⟩
theorem field_sight (hk : o.streams = o'.streams) (hd : o.dither = o'.dither) (hn : 3 ≤ n) (P : Plan) : P.roundingMessage t i o = P.roundingMessage t i o' := by
  unfold Plan.roundingMessage
  split
  swap
  · rfl
  funext x
  by_cases hx : x < 2816 * t.candidates
  swap
  · simp only [cut, if_neg hx, Nat.not_lt_zero, if_false]
  have y : P.roundedShare t i o (x / 2816) = P.roundedShare t i o' (x / 2816) := by
    have b : both (after (2816 * (x / 2816)) (P.additiveShare t i o)) = both (after (2816 * (x / 2816)) (P.additiveShare t i o')) :=
      Prod.ext (funext fun k => (share_sight ok pts hk hn (by have := k.2; omega) P).2)
        (funext fun k => (share_sight ok pts hk hn (by have := k.2; omega) P).2)
    rw [Plan.roundedShare, Plan.roundedShare, rounded, rounded, b, hd]
  simp only [cut, Pi.add_apply, Pi.sub_apply, ofQ, y, hk, (share_sight ok pts hk hn hx P).1]
theorem audit_sight (hd : o.dither = o'.dither) (hn : 3 ≤ n) {r : Broadcast G} (hr : r.audited ⊆ range t.candidates) (P : Plan) :
    P.audit t i o r = P.audit t i o' r := by
  have pos : 0 < t.candidates := by have := ok.facts.K4; unfold Task.candidates; omega
  have lt (e : ℕ) : (r.audited.sort (· ≤ ·)).getD e 0 < t.candidates := by
    rcases h : (r.audited.sort (· ≤ ·))[e]? with _ | c <;> rw [List.getD_eq_getElem?_getD, h]
    exacts [pos, mem_range.1 (hr ((mem_sort _).1 (List.mem_of_getElem? h)))]
  simp only [Plan.audit, hd, Plan.cx_packed ok.packed]
  congr 2
  funext g
  exact sum_congr rfl fun x _ => by rw [cx_sight ok pts hn (by have := lt (x / 2816); omega)]
theorem points_sight (hn : 11 ≤ n) : points t i o = points t i o' := by
  funext b x
  by_cases h : x < place t b 11
  · exact pts b x (by rwa [place_high hn])
  have : (count t b).2 ≤ place t b 11 := by
    cases b
    · exact Nat.zero_le _
    · exact (sizes G t ok).counts.2.2.1.trans (place_three.ge.trans (place_le 3))
  simp only [points]
  split
  · simp only [cut, if_neg h, if_neg (show ¬ x < (count t b).2 by omega)]
  · rfl
omit ok pts

theorem causal_of (shapes : Shapes) : Causal := by
  intro G t ok γ i n o o' go hk hd hh
  have pts (b x) (hx : x < place t b n) : points t i o b x = points t i o' b x := points_congr hk (hh b x hx)
  have late (h : 11 ≤ n) : vals t i o = vals t i o' := by unfold vals; rw [points_sight ok pts h]
  obtain l | rfl | rfl | ⟨l, l'⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | l := flight_cases n
  · rw [sentAt_one l]
  · rw [sentAt_two]; cases o; cases o'; cases hk; rfl
  · rw [sentAt_three]
    dsimp only
    rw [field_sight ok pts hk (hd le_rfl) le_rfl, showing_sight pts hk]
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    have lt : rest t false + e < top t false := by
      rw [top_false, start_11]; have := List.mem_range.1 he; unfold roots at this; omega
    have p : Plain t (place t false 3) (plainValue t e) := fun v v' h => h _ (by rw [place_three]; unfold top at lt; simp at lt; omega) (.inl lt)
    exact ⟨fun _ _ _ => rfl, fun q hq => by rw [List.mem_singleton.1 hq]; exact ⟨p, p⟩⟩
  · have sh := shapes G t ok γ (go 3 (by omega))
    rw [sentAt_show l l']
    dsimp only
    rw [showing_sight pts hk _ (sh.shows n (mem_Icc.2 ⟨by omega, by omega⟩)),
      audit_sight ok pts (hd (by omega)) (by omega) (test_three.1 (go 3 (by omega))).2]
    by_cases h7 : n = 7
    swap
    · rw [if_neg h7, if_neg h7]
    subst h7
    have : (fun j : ℕ => (crossRelations t (γ 3))[j]?.elim 0 (onPoints (eval t i o))) = fun j : ℕ => (crossRelations t (γ 3))[j]?.elim 0 (onPoints (eval t i o')) := by
      funext j
      rcases e : (crossRelations t (γ 3))[j]? with _ | x
      · simp only [Option.elim]
      obtain ⟨h1, h2⟩ := sh.spent x (List.mem_of_getElem? e)
      simp only [Option.elim]
      exact onPoints_sight (kept_sight pts h1) fun p m => ⟨kept_sight pts (h2 p m).1, kept_sight pts (h2 p m).2⟩
    rw [this, PartyState.padded, PartyState.padded, hk]
  · rw [sentAt_eleven]
    dsimp only
    rw [showing_sight pts hk _ ((shapes G t ok γ (go 3 (by omega))).shows 11 (by simp))]
  · simp only [sentAt_twelve, listSent, late (by omega), points_sight ok pts (by omega)]
  · simp only [sentAt_thirteen, sumSent, late (by omega), hk]
  · simp only [sentAt_fourteen, listSent, late (by omega)]
  · simp only [sentAt_fifteen, sumSent, late (by omega), hk]
  · simp only [sentAt_sixteen, listSent, late (by omega)]
  · simp only [sentAt_seventeen, listSent, gate, fitOf, late (by omega), points_sight ok pts (by omega)]
  · rw [sentAt_lock l]
end MoulinHelped.Adaptive.Packed.Frame
