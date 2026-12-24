import Pingo.Engine.Proof.Check
import Pingo.Engine.Proof.Sums
import Pingo.Engine.Statement.Coin
/-! # Rules of the check and of Verdict that must not be dropped

Each theorem drops one rule. Those on open places and on Verdict show a false view that passes the step which the rule guards.
Those on the coins are algebra on free values: a reply exists that cancels the error, and `noGamma` makes it from hidden values.
With the rules in place, `RoundByRound` and `Blinds` bound the same events by `14 / |F|` and `1 / |F|`.

Only seven of the rules in Table 4 of proofs/pingo-coin.md have a control here. For example, four rules on secrecy (pads, the last mask, the
digest in the pads, one reply for each round) have none, nor have the target in the pads alone and the digest in the labels of
Verdict. `Witness.Game` holds one control in the game itself, for a constant coin outside the range of the coin. -/
noncomputable section
namespace Pingo.Engine.Witness
open Common Finset Function Classical Setting Proof
variable {G : Setting}

/-! ## Open places stand in the batch -/

/-- The coins with the weights of open places set to zero, which leaves these places out of the batch. -/
def dropOpen (L : G.Lay) (c : G.Coins) : G.Coins :=
  fun k => if ∃ p a, G.circ.Open p ∧ a ∈ L.atts ∧ G.spot L p a = k then 0 else c k

theorem exists_true (hR : G.circ.Reads) (L : G.Lay) (I : G.Inputs) (n : ℕ) : ∃ v : G.Seen, v.length = n ∧ IsTrue L v I := by
  induction n with
  | zero => exact ⟨[], rfl, fun r a b => by simp at b; omega⟩
  | succ n ih =>
    obtain ⟨v, rfl, h⟩ := ih
    exact ⟨v ++ [(_, 0)], by simp, (isTrue_snoc hR _ _).2 ⟨h, rfl⟩⟩

/-- The message with a one at the place `p` of the attempt `a` alone. -/
def flip (p : G.circ.P) (a : G.Att) : G.Msg := (fun q b => if q = p ∧ b = a then 1 else 0, 0)

/-- The error after a true view of the circuit whose last reply has one bit flipped is the weight of that bit. -/
theorem error_flip (ok : G.Ok) (hR : G.circ.Reads) {L : G.Lay} {t : G.Table} {pid : G.Dg} {v : G.Seen} {p : G.circ.P} {a : G.Att}
    (e : v.length + 1 = G.circ.depth) (hp : G.circ.round p = G.circ.depth) (ha : a ∈ L.atts) (hv : IsTrue L v (values L t pid))
    (c : G.Coins) : error L (v ++ [(truth L G.circ.depth v (values L t pid) + flip p a, c)]) (values L t pid) = c (G.spot L p a) := by
  set I := values L t pid
  set m := truth L G.circ.depth v I
  have tr : IsTrue L (v ++ [(m, c)]) I := (isTrue_snoc hR _ _).2 ⟨hv, by rw [e]⟩
  have op : ∀ q b, G.circ.opened (I.x b) (I.μ b) (replies (v ++ [(m + flip p a, c)]) b) q =
      G.circ.opened (I.x b) (I.μ b) (replies (v ++ [(m, c)]) b) q := fun q b => opened_congr fun q' h => by
    have := hR.2.2.2.2 q q' h
    have := (hR.2.2.2.1 q).2
    rw [replies_append hR v _ b (by omega), replies_append hR v _ b (by omega)]
  have rp : ∀ q b, replies (v ++ [(m + flip p a, c)]) b q = replies (v ++ [(m, c)]) b q + (flip p a).1 q b := fun q b => by
    by_cases k : G.circ.round q = v.length + 1
    · simp only [replies, k, reply_last]; rfl
    · have := (hR.2.2.2.1 q).2
      rw [replies_append hR v _ b (by omega), replies_append hR v _ b (by omega), flip]
      simp only
      rw [if_neg, add_zero]
      rintro ⟨rfl, -⟩; omega
  have each : ∀ q, ∀ b ∈ L.atts.toFinset, G.circ.opened (I.x b) (I.μ b) (replies (v ++ [(m + flip p a, c)]) b) q +
      up G.F (replies (v ++ [(m + flip p a, c)]) b q) = if q = p ∧ b = a then 1 else 0 := fun q b hb => by
    obtain ⟨y, hy⟩ := opened_mem (values_mem L t pid b).1 (values_mem L t pid b).2 (replies (v ++ [(m, c)]) b) q
    have : replies (v ++ [(m, c)]) b q = y := by
      rw [replies, tr _ (hR.2.2.2.1 q).1 (by have := (hR.2.2.2.1 q).2; simp; omega), truth_bit (List.mem_toFinset.1 hb), ← hy,
        bit_up ok]
    rw [op, rp, this, ← hy, map_add, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, flip]
    simp only
    split_ifs <;> simp
  rw [error_batch hR (by simpa using e), sum_congr rfl fun q _ => sum_congr rfl fun b hb => by rw [each q b hb],
    sum_eq_single p (fun q _ ne => by simp [ne]) (by simp), sum_eq_single a (fun b _ ne => by simp [ne]) (by simp [ha])]
  simp only [and_self, if_true, mul_one, Setting.weight, ← e, coins_last]

theorem flip_false (hR : G.circ.Reads) {L : G.Lay} {I : G.Inputs} {v : G.Seen} (e : v.length + 1 = G.circ.depth) (p : G.circ.P)
    (a : G.Att) (c : G.Coins) : ¬ IsTrue L (v ++ [(truth L G.circ.depth v I + flip p a, c)]) I := fun h => by
  have := congrFun (congrFun (congrArg Prod.fst ((isTrue_snoc hR _ _).1 h).2) p) a
  simp [e, flip] at this

/-- **Open places left out of the batch.** If an open place lies in the last round of the circuit, a view with that bit flipped
is false, and its error is zero for all coins. -/
theorem openLeftOut (ok : G.Ok) (hR : G.circ.Reads) (L : G.Lay) (t : G.Table) (pid : G.Dg) {l : Fin 13} {a : G.Att}
    (hl : G.circ.round (G.circ.out l) = G.circ.depth) (ha : a ∈ L.atts) :
    ∃ (v : G.Seen) (m : G.Msg), v.length + 1 = G.circ.depth ∧ IsTrue L v (values L t pid) ∧ ∀ c,
      ¬ IsTrue L (v ++ [(m, dropOpen L c)]) (values L t pid) ∧ error L (v ++ [(m, dropOpen L c)]) (values L t pid) = 0 := by
  have := (hR.2.2.2.1 (G.circ.out l)).1
  obtain ⟨v, e, hv⟩ := exists_true hR L (values L t pid) (G.circ.depth - 1)
  have e' : v.length + 1 = G.circ.depth := by omega
  refine ⟨v, _, e', hv, fun c => ⟨flip_false hR e' (G.circ.out l) a _, ?_⟩⟩
  rw [error_flip ok hR e' hl ha hv, dropOpen, if_pos ⟨_, a, ⟨l, rfl⟩, ha, rfl⟩]

/-- In the circuit for the coin, the top bit of `d` lies in the last round. -/
theorem top_bit_last (T' nE far : ℕ) :
    (coinCircuit T' nE far).round ((coinCircuit T' nE far).out 12) = (coinCircuit T' nE far).depth := rfl

/-! ## The coins read the replies -/
section Coins
variable {F : Type} [Field F] [CharP F 2] {ν : ℕ → F}

/-- **Weights known before the replies.** Among more than `log₂ |F|` weights, some flips have weights that sum to zero. -/
theorem weightsFirst [Fintype F] {ι : Type} [Fintype ι] (h : Fintype.card F < 2 ^ Fintype.card ι) (ω : ι → F) :
    ∃ ε : ι → Bit, ε ≠ 0 ∧ ∑ i, ω i * up F (ε i) = 0 := by
  obtain ⟨x, y, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun ε : ι → Bit => ∑ i, ω i * up F (ε i)) (by simpa using h)
  refine ⟨x - y, sub_ne_zero.2 ne, ?_⟩
  simp only [Pi.sub_apply, map_sub, mul_sub, sum_sub_distrib]
  exact sub_eq_zero.2 e

omit [CharP F 2] in
theorem lag_off_nodes (hν : Set.InjOn ν (Set.Iio 15)) {b m : ℕ} (hb : b ≤ 15) (hm : m < b) {z : F} (hz : ¬ IsNode ν z) :
    lag ν b m z ≠ 0 := prod_ne_zero_iff.2 fun k hk => by
  obtain ⟨ne, lt⟩ := mem_erase.1 hk
  have lt := mem_range.1 lt
  exact div_ne_zero (sub_ne_zero.2 fun e => hz ⟨k, by omega, e.symm⟩)
    (sub_ne_zero.2 fun e => ne (hν (show k < 15 by omega) (show m < 15 by omega) e.symm))

/-- **The coin of a level known before its replies.** For each claim, true or false, one shown value makes the error after the
level zero. -/
theorem coinFirst (hν : Set.InjOn ν (Set.Iio 15)) {b : ℕ} (h2 : 2 ≤ b) (h8 : b ≤ 8) (B : ℕ) (c : Triple F) {z : F}
    (hz : ¬ IsNode ν z) : ∃ s, inner B (c.next ν b B s z).X (c.next ν b B s z).Y + (c.next ν b B s z).Z = 0 := by
  have nz := lag_off_nodes hν (b := 2 * b - 1) (m := 2 * b - 2) (by omega) (by omega) hz
  have key : ∀ y, (c.next ν b B (Pi.single (2 * b - 2) y) z).Z = lag ν (2 * b - 1) 0 z * c.Z + lag ν (2 * b - 1) (2 * b - 2) z * y :=
    fun y => by
      have : ∀ m, c.told b (Pi.single (2 * b - 2) y) m = (if m = 0 then c.Z else 0) + if m = 2 * b - 2 then y else 0 := fun m => by
        unfold Triple.told
        by_cases m0 : m = 0
        · rw [if_pos m0, if_pos m0, if_neg (by omega), sum_eq_zero fun k hk => Pi.single_eq_of_ne (by have := mem_Ico.1 hk; omega) _]
        · rw [if_neg m0, if_neg m0, zero_add, Pi.single_apply]
      simp only [Triple.next, this, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_range]
      rw [if_pos (by omega), if_pos (by omega)]
  refine ⟨Pi.single (2 * b - 2) ((c.psi ν b B z + lag ν (2 * b - 1) 0 z * c.Z) / lag ν (2 * b - 1) (2 * b - 2) z), ?_⟩
  rw [key, mul_div_cancel₀ _ nz, ← add_assoc]
  exact CharTwo.add_self_eq_zero _

/-- **No term `γ (X + x)`.** With `γ = 0`, a reply made from `Y` and `Z` gives `Δ = 0` for each claim with `Y ≠ 0`, true or false. -/
theorem noGamma (c : Triple F) (h : c.Y 0 ≠ 0) : c.delta (c.Z / c.Y 0) 0 = 0 := by
  rw [Triple.delta, zero_mul, zero_add, div_mul_cancel₀ _ h, CharTwo.add_self_eq_zero]

/-- With true shown values, a level multiplies the error by a public weight. -/
theorem carried (hν : Set.InjOn ν (Set.Iio 15)) {b : ℕ} (h1 : 1 ≤ b) (h8 : b ≤ 8) (B : ℕ) (c : Triple F) {s : ℕ → F}
    (hs : ∀ m, 1 ≤ m → m ≤ 2 * b - 2 → s m = c.psi ν b B (ν m)) (z : F) :
    (gap ν b B c s).eval z = lag ν (2 * b - 1) 0 z * (inner (b * B) c.X c.Y + c.Z) := by
  let c' : Triple F := ⟨c.X, c.Y, inner (b * B) c.X c.Y⟩
  have z' := congrArg (Polynomial.eval z) ((gap_eq_zero hν h1 h8 B c' s).2 ⟨CharTwo.add_self_eq_zero _, hs⟩)
  have : ∀ m, c.told b s m = c'.told b s m + if m = 0 then inner (b * B) c.X c.Y + c.Z else 0 := fun m => by
    unfold Triple.told
    split_ifs
    · have : inner (b * B) c.X c.Y + inner (b * B) c.X c.Y = 0 := CharTwo.add_self_eq_zero _
      simp only [c']
      linear_combination -this
    · rw [add_zero]
  simp only [Proof.gap, Polynomial.eval_add, eval_through, Polynomial.eval_zero] at z' ⊢
  simp only [this, mul_add (lag ν _ _ z) (c'.told b s _), sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_range]
  rw [if_pos (by omega), ← add_assoc]
  exact (congrArg (· + _) z').trans (zero_add _)
end Coins

/-! ## Verdict -/

/-- True replies after the circuit multiply the error by a factor that reads the coins alone. So a flip of one bit in the last
round of the circuit, followed by true replies, has a public `Δ`. -/
theorem error_public (ok : G.Ok) (hR : G.circ.Reads) (L : G.Lay) :
    ∀ (cs : List G.Coins), G.circ.depth + cs.length ≤ last L → ∃ k : G.F, ∀ (I : G.Inputs) (v : G.Seen),
      v.length = G.circ.depth → ∀ w : G.Seen, w.map Prod.snd = cs → (∀ r, G.circ.depth < r → r ≤ (v ++ w).length → reply (v ++ w) r = truth L r (v ++ w) I) →
        error L (v ++ w) I = k * error L v I := fun cs => by
  induction cs using List.reverseRecOn with
  | nil => exact fun _ => ⟨1, fun I v _ w hw _ => by rw [List.map_eq_nil_iff.1 hw, List.append_nil, one_mul]⟩
  | append_singleton cs c ih =>
    intro le
    simp only [List.length_append, List.length_singleton] at le
    obtain ⟨k, hk⟩ := ih (by omega)
    refine ⟨(if G.circ.depth + cs.length + 1 = last L then 1
      else lag G.node (2 * blocks (count L) (cs.length + 1) - 1) 0 (c G.first)) * k, fun I v e w hw ht => ?_⟩
    obtain ⟨w, y, rfl, rfl, hy⟩ := List.map_eq_append_iff.1 hw
    obtain ⟨⟨m, c⟩, rfl, rfl⟩ := List.map_eq_singleton_iff.1 hy
    rw [List.length_map] at le ⊢
    have len : (v ++ w).length = G.circ.depth + w.length := by rw [List.length_append, e]
    rw [← List.append_assoc] at ht ⊢
    have tm : m = truth L ((v ++ w).length + 1) (v ++ w) I := by
      have := ht ((v ++ w).length + 1) (by omega) (by simp)
      rwa [reply_last, truth, term_append hR 1 L _ _ I le_rfl] at this
    have km : keep L ((v ++ w).length + 1) m = m := by rw [tm]; exact keep_term ..
    have prev := hk I v e w rfl fun r a b => by
      have := ht r a (by rw [List.length_append]; omega)
      rwa [reply_append _ _ (by omega) b, truth, term_append hR 1 L _ _ I (by omega)] at this
    split_ifs with z
    · rw [error_open hR (by omega), (true_open hR (by omega) km).1 tm, mul_zero, zero_add, one_mul, prev]
    · have lt : w.length < levels (count L) := by unfold last at le z; omega
      rw [error_level hR len lt, carried ok.node (levels_pos lt) (blocks_le ..) _ _ ((true_level hR len lt km).1 tm),
        ← inner_size L _ I lt, ← error_before len lt.le, prev, mul_assoc]

/-- The value of Verdict with no blind. -/
def bare (L : G.Lay) (v : G.View) (t : G.Table) (w j : Fin G.T) : G.F :=
  G.place.weight j * delta L v.seen (points L j t v.pid) + ∑ l ∈ univ.erase j, t.verdict v.now (pair L j l) w

/-- **No blind.** The values toward a target sum to `Δ` itself. So a coordinator that knows `Δ`, as after a flip
(`error_flip`, `error_public`), adds it to the sum of the messages and returns the value that the target keeps. -/
theorem noBlind (ok : G.Ok) (L : G.Lay) (v : G.View) (t : G.Table) (w : Fin G.T) :
    bare L v t w w = ∑ j ∈ univ.erase w, bare L v t w j + delta L v.seen (values L t v.pid) := by
  have a : ∑ j, bare L v t w j = delta L v.seen (values L t v.pid) := by
    simp only [bare, sum_add_distrib]
    rw [Seeds.Proof.shares_weight (shares_delta (spread_points L t v.pid) L v.seen) (by have := ok.majority; omega)]
    have : ∑ j, ∑ l ∈ univ.erase j, t.verdict v.now (pair L j l) w = 0 := by
      rw [sum_sigma']
      refine sum_involution (fun x _ => ⟨x.2, x.1⟩) (fun x _ => ?_) (fun x hx _ k => ?_) (fun x hx => ?_) fun _ _ => rfl
      · rw [pair_comm]; exact CharTwo.add_self_eq_zero _
      · exact (mem_erase.1 (mem_sigma.1 hx).2).1 (congrArg Sigma.fst k)
      · simpa [eq_comm] using hx
    rw [this, add_zero]
  rw [← a, ← add_sum_erase _ _ (mem_univ w), add_comm (bare L v t w w), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- **One blind for all targets.** A cheater `w` reads `λ Δ` from the messages toward it, and with it forms the value that an
honest signer `j` keeps, from messages and known streams alone. -/
theorem oneBlind (ok : G.Ok) (L : G.Lay) (v : G.View) (t : G.Table) {w j : Fin G.T} (hj : Honest L j)
    (h : ∀ A, t.blind v.now A w = t.blind v.now A j) :
    toward L v t j j = (∑ l with Honest L l, toward L v t w l + kappaTo L v t w) + kappaTo L v t j +
      ∑ l ∈ (univ.filter (Honest L)).erase j, toward L v t j l := by
  have a := (sums G ok L v t).2.2.2.1
  have b : blindValue L v t w = blindValue L v t j := by simp only [blindValue, h]
  rw [a w, b, add_assoc _ (kappaTo L v t w) (kappaTo L v t w), CharTwo.add_self_eq_zero, add_zero, ← a j,
    ← add_sum_erase _ _ (show j ∈ univ.filter (Honest L) by simpa using hj), add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- **No target in pads and blinds.** If these streams give one value for all targets, a signer passes on its own message toward
any other place, whatever its view. -/
theorem noTarget (s : G.Real) {i : G.Party} {ν : G.Nonce} {L : G.Lay} {j w : Fin G.T} {v : G.View}
    (hl : s.runs i ν = .live L j v) (e : v.len = last L) (ne : w ≠ j)
    (hb : ∀ A, s.table.blind v.now A w = s.table.blind v.now A j)
    (hp : ∀ A, s.table.verdict v.now A w = s.table.verdict v.now A j) :
    ∃ m, send L j v s.table = .verdict m ∧ engine (.verdict i ν (m w)) s =
      pure ((), { s with runs := s.runs.set i ν (.passed v.pid (shownCoins v.seen, v.now)) }) := by
  refine ⟨_, if_neg e.not_lt, ?_⟩
  have : toward L v s.table w j = toward L v s.table j j := by simp only [toward, blinded, hb, hp]
  simp only [engine, hl, if_neg e.not_lt, if_neg ne, this, if_true]

end Pingo.Engine.Witness
