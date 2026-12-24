import Stateless.Steps.Proof.Realizes.Lock.Sem
import Stateless.Steps.Proof.Realizes.Reads
import Stateless.Steps.Proof.Completes.Run
/-! # An evaluator's halves, shares and sums

A share of a round reads the halves of earlier rounds, its own mask and the values opened before. So it stays when later streams,
halves and openings come, and the sums of what an evaluator took and sent grow by the messages of each round. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open Nunatak.Adder (Bit)
open Stateless.Steps.Honest (at_lt at_add openerRel₂_congr across_ne)
open Stateless.Sessions (Index Item Pieces)

variable {P : Setup} {Memo Memo' : Type} {F F' : Pieces} {A : Mat} {s : Sess} {l : Dig} {y x : Place} {n m : ℕ}
  {h h' h'' : Fin 64 → Fin 1536 → List Bit} {r r' : Fin 64 → Fin 1536 → ℕ} {e e' e'' : Planes}
namespace Eval

theorem at_zero (k : Fin 64) (i : Fin 1536) (j : ℕ) : (0 : Planes).at k i j = 0 := by unfold Planes.at; split_ifs <;> rfl
theorem at_sum (S : Finset ℕ) (f : ℕ → Planes) (k : Fin 64) (i : Fin 1536) (j : ℕ) :
    (∑ m ∈ S, f m).at k i j = ∑ m ∈ S, (f m).at k i j := by
  unfold Planes.at; split_ifs <;> simp [Finset.sum_apply]
theorem open_lt {j : ℕ} {o : Opening} (k : s.C.opens[j]? = some o) : j < 256 :=
  (List.getElem?_eq_some_iff.1 k).1.trans_le s.order.opens_le
theorem dealt_lt {w : ℕ} (k : s.C.dealtIn m w) : w < 256 ∧ s.C.round w = m ∧ m ≤ s.C.E := by
  obtain ⟨_, _, _, g⟩ := Circuit.dealtIn_iff.1 k
  exact ⟨(Circuit.lt_of_gate g).trans_le s.order.gates_le, Circuit.round_of g, (s.order.deal g).1⟩

/-! ## What a share reads -/
/-- Two lists of halves agree on the wires of rounds below `n` and on the masks of round `n`. -/
def Near (s : Sess) (n : ℕ) (h h' : Fin 64 → Fin 1536 → List Bit) : Prop := ∀ k i, s.Uses k i → ∀ w,
  s.C.round w < n ∨ s.C.gates[w]? = some (n, .mask) → (h k i).getD w 0 = (h' k i).getD w 0
/-- Two values agree on the openings of rounds below `n`. -/
def Seen (s : Sess) (n : ℕ) (e e' : Planes) : Prop := ∀ k i, s.Uses k i → ∀ (j : ℕ) (o : Opening), s.C.opens[j]? = some o →
  o.round < n → e.at k i j = e'.at k i j
/-- A value that is 0 on the openings of all rounds but `m`. -/
def OpensAt (s : Sess) (m : ℕ) (e : Planes) : Prop := ∀ k i (j : ℕ) (o : Opening), s.C.opens[j]? = some o → o.round ≠ m → e.at k i j = 0
/-- A value that is 0 on the dealt wires of all rounds but `m`. -/
def DealsAt (s : Sess) (m : ℕ) (e : Planes) : Prop := ∀ k i j w, s.C.dealtIn j w → j ≠ m → e.at k i w = 0
theorem Near.symm (a : Near s n h h') : Near s n h' h := fun k i u w c => (a k i u w c).symm
theorem Near.trans (a : Near s n h h') (b : Near s n h' h'') : Near s n h h'' := fun k i u w c => (a k i u w c).trans (b k i u w c)
theorem Near.mono (a : Near s n h h') (hm : m ≤ n) : Near s m h h' := fun k i u w c => a k i u w <| by
  rcases c with c | c
  · exact .inl (c.trans_le hm)
  · exact hm.lt_or_eq.imp (fun k => (Circuit.round_of c).trans_lt k) fun k : m = n => k ▸ c
theorem Seen.rfl : Seen s n e e := fun _ _ _ _ _ _ _ => Eq.refl _
theorem Seen.symm (a : Seen s n e e') : Seen s n e' e := fun k i u j o c d => (a k i u j o c d).symm
theorem Seen.trans (a : Seen s n e e') (b : Seen s n e' e'') : Seen s n e e'' :=
  fun k i u j o c d => (a k i u j o c d).trans (b k i u j o c d)
theorem Seen.mono (a : Seen s n e e') (hm : m ≤ n) : Seen s m e e' := fun k i u j o c d => a k i u j o c (d.trans_le hm)
theorem OpensAt.seen (a : OpensAt s m e') (hm : n ≤ m) : Seen s n e (e + e') := fun k i _ j o c d => by
  rw [at_add, a k i j o c (by omega), add_zero]
theorem opensAt_zero : OpensAt s m 0 := fun k i j _ _ _ => at_zero k i j

theorem sharesAt_at {k : Fin 64} {i : Fin 1536} (u : s.Uses k i) {j : ℕ} {o : Opening} (c : s.C.opens[j]? = some o) :
    (sharesAt s y o.round h r e).at k i j = s.C.share (one y) (h k i) (r k i) (e.at k i) o := by
  rw [at_lt _ _ _ (open_lt c), sharesAt, if_pos ⟨u, Circuit.opensIn_iff.2 ⟨o, c, rfl⟩⟩, c, Option.elim_some]
theorem opensAt_shares : OpensAt s n (sharesAt s y n h r e) := fun k i j o c d => by
  rw [at_lt _ _ _ (open_lt c), sharesAt, if_neg]
  rintro ⟨-, a⟩
  obtain ⟨o', c', d'⟩ := Circuit.opensIn_iff.1 a
  exact d (Option.some.inj (c.symm.trans c') ▸ d')
theorem sharesAt_congr (a : Near s n h h') (b : ∀ k i, s.Uses k i → r k i = r' k i) (c : Seen s n e e') :
    sharesAt s y n h r e = sharesAt s y n h' r' e' := by
  funext k i j
  unfold sharesAt
  split_ifs with u
  · obtain ⟨o, d, rfl⟩ := Circuit.opensIn_iff.1 u.2
    obtain ⟨-, -, h3, h4, -⟩ := s.order.opens d
    rw [d, Option.elim_some, Option.elim_some, b k i u.1]
    exact Circuit.share_congr (Circuit.before_congr (c k i u.1)) (fun t ht => a k i u.1 _ (.inl (h3 t ht))) (a k i u.1 _ (.inr h4))
  · rfl
theorem openerSide₂_congr (v : s.Valid) (b : ∀ k i, s.Uses k i → r k i = r' k i) (c : Seen s (s.C.E + 1) e e') (sent : Planes) :
    openerSide₂ s y r e sent = openerSide₂ s y r' e' sent := v.tables_congr fun k i u => by
  rw [b k i u]; exact openerRel₂_congr s.order _ _ _ fun j o d g => c k i u j o d (Nat.lt_succ_of_le g)

/-! ## Halves -/
theorem second_congr {C : Circuit} (hO : C.Order) (iB : ℕ) {stB stB' : ℕ → ℕ → Bit} {got got' : ℕ → Bit}
    (hs : ∀ m < n, stB m = stB' m) (hg : ∀ m < n, ∀ w, C.dealtIn m w → got w = got' w) :
    ∀ w, C.round w < n → (C.second iB stB got).getD w 0 = (C.second iB stB' got').getD w 0 := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    rcases e : C.gates[w]? with _ | ⟨m, g⟩
    · rw [Circuit.getD_past (Circuit.length_second ..) e, Circuit.getD_past (Circuit.length_second ..) e]
    rw [Circuit.round_of e] at hw
    rw [hO.second _ _ _ e, hO.second _ _ _ e]
    cases g with
    | deal y z l => exact hg m hw w (Circuit.dealtIn_iff.2 ⟨_, _, _, e⟩)
    | sum ws => exact sumAt_congr fun x hx => ih x (hO.sum e x hx).1 ((hO.sum e x hx).2.trans_lt hw)
    | mask => exact congrFun (hs m hw) w
    | _ => rfl
theorem half₁_congr {stA stA' : ℕ → Planes} (a : ∀ j ≤ n, stA j = stA' j) (k : Fin 64) (i : Fin 1536) :
    ∀ w, s.C.round w ≤ n → (half₁ F A s l stA k i).getD w 0 = (half₁ F A s l stA' k i).getD w 0 :=
  s.order.first_congr _ fun j hj => by rw [a j hj]
theorem dealt₂_congr {stA stA' stB stB' : ℕ → Planes} (a : ∀ j ≤ n, stA j = stA' j) (b : ∀ j ≤ n, stB j = stB' j) (k : Fin 64)
    (i : Fin 1536) : ∀ w, s.C.round w ≤ n → (dealt₂ F A s l stA stB k i).getD w 0 = (dealt₂ F A s l stA' stB' k i).getD w 0 :=
  s.order.dealt_congr _ (half₁_congr a k i) fun j hj => by rw [b j hj]
/-- Later streams and dealt halves keep the halves that a share reads. -/
theorem halfE_near (hy : y ≠ 0) {z z' : Run P Memo} (a : y = 1 → ∀ j ≤ n, z.stA j = z'.stA j) (b : y = 2 → ∀ j ≤ n, z.stB j = z'.stB j)
    (g : y = 2 → ∀ k i, ∀ j < n, ∀ w, s.C.dealtIn j w → z.got.at k i w = z'.got.at k i w) :
    Near s n (halfE F A s l y z) (halfE F A s l y z') := by
  intro k i _ w c
  rcases place_cases hy with rfl | rfl
  · exact half₁_congr (a rfl) k i w (c.elim le_of_lt fun c => (Circuit.round_of c).le)
  · show (half₂ F A s l z.stB z.got k i).getD w 0 = (half₂ F A s l z'.stB z'.got k i).getD w 0
    unfold half₂
    rcases c with c | c
    · exact second_congr s.order _ (fun j hj => by rw [b rfl j hj.le]) (g rfl k i) w c
    · rw [s.order.second _ _ _ c, s.order.second _ _ _ c, b rfl n le_rfl]
/-- On the dealer's halves of the rounds below `n`, `E₂` forms the halves that the dealer forms. -/
theorem half₂_near {stA stB : ℕ → Planes} {got : Planes} (g : ∀ k i, s.Uses k i → ∀ j < n, ∀ w, s.C.dealtIn j w →
    got.at k i w = (dealt₂ F A s l stA stB k i).getD w 0) : Near s n (half₂ F A s l stB got) (dealt₂ F A s l stA stB) := by
  intro k i u w c
  unfold half₂ dealt₂
  rcases c with c | c
  · exact s.order.second_eq _ (fun _ _ => rfl) (fun j hj => g k i u j (hj.trans_lt c)) w le_rfl
  · rw [s.order.second _ _ _ c, s.order.dealt _ _ _ c]
theorem half₂_eq {stA stB : ℕ → Planes} {got : Planes} {k : Fin 64} {i : Fin 1536} (g : ∀ j w, s.C.dealtIn j w →
    got.at k i w = (dealt₂ F A s l stA stB k i).getD w 0) : half₂ F A s l stB got k i = dealt₂ F A s l stA stB k i :=
  s.order.second_eq_dealt _ _ g
theorem dealtAt_congr (a : ∀ k i w, s.C.round w ≤ m → (h k i).getD w 0 = (h' k i).getD w 0) : dealtAt s m h = dealtAt s m h' := by
  funext k i w
  unfold dealtAt
  split_ifs with u
  · exact a k i w (dealt_lt u.2).2.1.le
  · rfl
/-- The sum of the dealt halves of the rounds below `n`. -/
theorem sum_dealtAt {k : Fin 64} {i : Fin 1536} (u : s.Uses k i) {j w : ℕ} (hj : j < n) (c : s.C.dealtIn j w) :
    (∑ m ∈ range n, dealtAt s m h).at k i w = (h k i).getD w 0 := by
  rw [at_sum, sum_eq_single_of_mem j (mem_range.2 hj) fun m _ ne => ?_]
  · rw [at_lt _ _ _ (dealt_lt c).1, dealtAt, if_pos ⟨u, c⟩]
  · rw [at_lt _ _ _ (dealt_lt c).1, dealtAt, if_neg fun d => ne ((dealt_lt d.2).2.1.symm.trans (dealt_lt c).2.1)]

/-! ## Shapes -/
theorem dealsAt_shape (b : Body P) : DealsAt s m (shape s m 0 y b).1 := fun k i j w c ne => by
  rw [at_lt _ _ _ (dealt_lt c).1]
  simp only [shape, if_true]
  exact if_neg fun d => ne ((dealt_lt c).2.1.symm.trans (dealt_lt d.2).2.1)
theorem opensAt_shape (hx : x ≠ 0) (hm : m ≠ s.C.E + 3) (b : Body P) : OpensAt s m (shape s m x y b).1 := fun k i j o c ne => by
  rw [at_lt _ _ _ (open_lt c)]
  simp only [shape, if_neg hx, hm, false_and, or_false, decide_eq_true_eq]
  refine if_neg fun d => ?_
  obtain ⟨o', c', d'⟩ := Circuit.opensIn_iff.1 d.2.2
  exact ne (Option.some.inj (c.symm.trans c') ▸ d')
theorem shape_shares (hy : y ≠ 0) (b : Body P) (hb : b.1 = sharesAt s y n h r e) : (shape s n y (across y) b).1 = b.1 := by
  funext k i j
  simp only [shape, if_neg hy, hb, sharesAt, decide_eq_true_eq]
  have := (across_ne hy).1
  split_ifs <;> first | rfl | tauto

/-! ## Sums -/
/-- What an evaluator took and sent up to reply `n`. -/
structure Sums (F : Pieces) (A : Mat) (s : Sess) (l : Dig) (r : Fin 64 → Fin 1536 → ℕ) (y : Place) (n : ℕ) (z : Run P Memo)
    (msg : Msgs P) : Prop where
  got : y = 2 → z.got = ∑ m ∈ range (min n (s.C.E + 1)), (msg m 0 2).1
  theirs : z.theirs = ∑ m ∈ Ico 1 (min n (s.C.E + 2)), (msg m (across y) y).1
  mine : z.mine = ∑ m ∈ Icc 1 (min n (s.C.E + 1)), (msg m y (across y)).1
  shares : ∀ m ∈ Icc 1 (min n (s.C.E + 1)), (msg m y (across y)).1 = sharesAt s y m (halfE F A s l y z) r (z.mine + z.theirs)
variable {z z' : Run P Memo} {old msg : Msgs P}
/-- The sums read the streams up to their round, and the messages so far. -/
theorem Sums.congr (S : Sums F A s l r y n z old) (hy : y ≠ 0) (a : y = 1 → ∀ j ≤ min n (s.C.E + 1), z.stA j = z'.stA j)
    (b : y = 2 → ∀ j ≤ min n (s.C.E + 1), z.stB j = z'.stB j) (e₁ : z'.got = z.got) (e₂ : z'.mine = z.mine) (e₃ : z'.theirs = z.theirs)
    (took : ∀ j < n, ∀ x, msg j x y = old j x y) (gave : ∀ j ≤ n, msg j y (across y) = old j y (across y)) :
    Sums F A s l r y n z' msg where
  got c := by
    subst c; rw [e₁, S.got rfl]; exact sum_congr rfl fun j hj => by rw [took j (by have := mem_range.1 hj; omega)]
  theirs := by rw [e₃, S.theirs]; exact sum_congr rfl fun j hj => by rw [took j (by have := mem_Ico.1 hj; omega)]
  mine := by rw [e₂, S.mine]; exact sum_congr rfl fun j hj => by rw [gave j (by have := mem_Icc.1 hj; omega)]
  shares j hj := by
    have c := (mem_Icc.1 hj).2
    rw [gave j (by omega), S.shares j hj, e₂, e₃]
    exact sharesAt_congr ((halfE_near hy a b fun _ _ _ _ _ _ _ => by rw [e₁]).mono c) (fun _ _ _ => rfl) .rfl
/-- An opening round. -/
theorem Sums.open (S : Sums F A s l r y m z msg) (hy : y ≠ 0) (hm : m ≤ s.C.E) {dealt heard sh : Planes}
    (d : y = 2 → dealt = (msg m 0 2).1 ∧ DealsAt s m dealt) (t : heard = if 1 ≤ m then (msg m (across y) y).1 else 0)
    (t' : OpensAt s m heard) (a : z'.stA = z.stA) (b : z'.stB = z.stB) (e₁ : z'.got = z.got + dealt) (e₂ : z'.mine = z.mine + sh)
    (e₃ : z'.theirs = z.theirs + heard) (c : sh = sharesAt s y (m + 1) (halfE F A s l y z') r (z.mine + z'.theirs))
    (g : (msg (m + 1) y (across y)).1 = sh) : Sums F A s l r y (m + 1) z' msg := by
  obtain ⟨s₁, s₂, s₃, s₄⟩ := S
  rw [min_eq_left (by omega)] at s₁ s₂ s₃ s₄
  have o : OpensAt s (m + 1) sh := c ▸ opensAt_shares
  have k : z'.mine + z'.theirs = z.mine + z'.theirs + sh := by rw [e₂]; abel
  refine ⟨fun c => ?_, ?_, ?_, fun j hj => ?_⟩ <;> rw [min_eq_left (by omega)] at *
  · rw [e₁, s₁ c, sum_range_succ, (d c).1]
  · rw [e₃, s₂, t]
    split_ifs with c
    · rw [sum_Ico_succ_top c]
    · obtain rfl : m = 0 := by omega
      simp
  · rw [e₂, s₃, sum_Icc_succ_top (by omega), g]
  · rcases (mem_Icc.1 hj).2.lt_or_eq with lt | rfl
    · rw [s₄ j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by omega⟩), k, e₃, ← add_assoc]
      refine sharesAt_congr (halfE_near hy (fun _ _ _ => by rw [a]) (fun _ _ _ => by rw [b]) fun c k i j' hj' w u => ?_)
        (fun _ _ _ => rfl) ((t'.seen (by omega)).trans (o.seen (by omega)))
      rw [e₁, at_add, (d c).2 k i j' w u (by omega), add_zero]
    · rw [g, k]
      exact c.trans (sharesAt_congr (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (o.seen le_rfl))
/-- The round of the checks. -/
theorem Sums.check (S : Sums F A s l r y (s.C.E + 1) z msg) (t : OpensAt s (s.C.E + 1) (msg (s.C.E + 1) (across y) y).1)
    (a : z'.stA = z.stA) (b : z'.stB = z.stB) (e₁ : z'.got = z.got) (e₂ : z'.mine = z.mine)
    (e₃ : z'.theirs = z.theirs + (msg (s.C.E + 1) (across y) y).1) : Sums F A s l r y (s.C.E + 2) z' msg := by
  obtain ⟨s₁, s₂, s₃, s₄⟩ := S
  rw [min_self] at s₁ s₃ s₄
  rw [min_eq_left (by omega)] at s₂
  have k : min (s.C.E + 2) (s.C.E + 1) = s.C.E + 1 := by omega
  refine ⟨fun c => by rw [k, e₁, s₁ c], ?_, by rw [k, e₂, s₃], fun j hj => ?_⟩
  · rw [min_self, e₃, s₂, sum_Ico_succ_top (b := s.C.E + 1) (by omega)]
  · rw [k] at hj
    have : halfE F A s l y z' = halfE F A s l y z := by unfold halfE; rw [a, b, e₁]
    rw [s₄ j hj, this, e₂, e₃, ← add_assoc]
    exact sharesAt_congr (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (t.seen (mem_Icc.1 hj).2)
/-- After the last opening, the relations of the evaluator's proof hold. -/
theorem Sums.holds (S : Sums F A s l r y (s.C.E + 1) z msg) (v : s.Valid) :
    Holds (openerSide₁ s (halfE F A s l y z)) (openerSide₂ s y r (z.mine + z.theirs) z.mine) := by
  refine (v.tables_holds (fun _ _ => s.shape_opener₁ (x := 1) (by decide) _)
    fun _ _ => s.shape_opener₂ (x := 1) (by decide) _ _ _ _).2 fun k i u => (Circuit.hold_opener ..).2 fun j o c => ?_
  obtain ⟨h1, h2, -⟩ := s.order.opens c
  have s₄ := S.shares
  rw [← sharesAt_at u c, ← s₄ _ (mem_Icc.2 ⟨h1, by omega⟩)]
  conv_lhs => rw [S.mine]
  rw [at_sum, sum_eq_single_of_mem o.round (mem_Icc.2 ⟨h1, by omega⟩) fun m hm ne => ?_]
  rw [s₄ m hm]; exact opensAt_shares k i j o c ne.symm

/-! ## The replies, after the messages are taken -/
section Code
variable (F A s l r y n)
/-- Replies 1 to `E + 1`, once the messages are added to `z`. -/
def opening (z : Run P Memo) : OptionT (Code P Memo) (Said P × Run P Memo) :=
  let shares := sharesAt s y n (halfE F A s l y z) r (z.mine + z.theirs)
  let z' := { z with mine := z.mine + shares }
  if n ≤ s.C.E then pure (.only (toOne (across y) (.sealed (shares, 0))), z') else OptionT.lift do
    let (VP, ms, c) ← core (.proveE y (z.views n) (z.views 0) (.seed (s.party (across y))) (pairKey s) shares
      (openerSide₁ s (halfE F A s l y z)) (openerSide₂ s y r (z.mine + z.theirs) (z.mine + shares)))
    pure (.only fun x => if x = across y then some (.sealed (shares, ms, 0)) else if x = 0 then
      some (.sealed (0, 0, c, VP, 0)) else none, z')
theorem opener_eq (inbox : Place → Option (Payload P)) (z : Run P Memo) : opener F A s l r y n inbox z =
    (if y = 2 then (·.1) <$> bodyFrom inbox 0 else pure 0) >>= fun dealt =>
    (if 2 ≤ n then (·.1) <$> bodyFrom inbox (across y) else pure 0) >>= fun heard =>
    opening F A s l y n r { z with got := z.got + dealt, theirs := z.theirs + heard } := by
  unfold opener
  by_cases a : y = 2 <;> by_cases b : 2 ≤ n
  · simp only [if_pos a, if_pos b]; rfl
  · simp only [if_pos a, if_neg b]; rfl
  · simp only [if_neg a, if_pos b]; rfl
  · simp only [if_neg a, if_neg b]; rfl
/-- The check of the dealer's proof, on its message `d`. -/
def checkDealer (VD : Nunatak.Engine.B64) (d : Body P) (z : Run P Memo) :
    OptionT (Code P Memo) (Nunatak.Engine.FinalPair P.F × Coins P) :=
  if y = 1 then (·, d.2.2.1) <$> firstOf (.seed s.S.E₂) VD d.2.2.1 (dealerSide s true (halfE F A s l y z)) else
    OptionT.lift (core (.secondD (.seed s.S.E₁) (z.views 0) VD d.2.1 (dealerSide s false (halfE F A s l y z))))
/-- Reply `E + 2`, on the other evaluator's message `b` and the dealer's `d`. -/
def checking (b d : Body P) (z : Run P Memo) : OptionT (Code P Memo) (Said P × Run P Memo) :=
  OptionT.lift (core (.secondE (across y) (z.views (s.C.E + 1)) (z.views 0) (pairKey s) b.1 b.2.1
    (openerSide₂ s (across y) r (z.mine + (z.theirs + b.1)) (z.theirs + b.1)))) >>= fun v =>
  OptionT.lift (core (.ro (.verdict v.1 v.2.2))) >>= fun hashO =>
  OptionT.lift (core (.ro (.prover 0 (z.views (s.C.E + 1)) none))) >>= fun VD =>
  checkDealer F A s l y VD d z >>= fun u =>
  OptionT.lift (core (.ro (.used u.2))) >>= fun hashD =>
  need (∀ k p, (Nunatak.Engine.decodeTag (d.2.2.2.2.2.2 k p)).isSome) >>= fun _ =>
  pure (.only (toOne (across y) (.sealed (0, 0, 0, hashD, u.1, 0, 0))),
    { z with
      theirs := z.theirs + b.1, pairD := u.1, pairO := v.2.1, hashD, hashO, macD := d.2.2.2.2.2.1,
      tags := fun i p => (Nunatak.Engine.decodeTag (d.2.2.2.2.2.2 (Fin.ofNat 64 (s.list.idxOf i)) p)).getD 0 })
theorem verifier_eq (inbox : Place → Option (Payload P)) (z : Run P Memo) : verifier F A s l r y inbox z =
    bodyFrom inbox (across y) >>= fun b => bodyFrom inbox 0 >>= fun d => checking F A s l y r b d z := by
  unfold verifier checking checkDealer
  rcases Honest.place_cases y with rfl | rfl | rfl <;> rfl
end Code
end Eval

/-- **The replies up to `E + 2` read `r` on the session's coordinates alone.** -/
theorem early_congr (v : s.Valid) (b : ∀ k i, s.Uses k i → r k i = r' k i) (inbox : Place → Option (Payload P)) (z : Run P Memo) :
    early F A s l r y n inbox z = early F A s l r' y n inbox z := by
  have e₁ (y n h e) : sharesAt s y n h r e = sharesAt s y n h r' e := Eval.sharesAt_congr (fun _ _ _ _ _ => rfl) b .rfl
  have e₂ (y e sent) : openerSide₂ s y r e sent = openerSide₂ s y r' e sent := Eval.openerSide₂_congr v b .rfl sent
  have e₃ (z : Run P Memo) : Eval.opening F A s l y n r z = Eval.opening F A s l y n r' z := by
    unfold Eval.opening; dsimp only; rw [e₁, e₂]
  have e₄ (b d) : Eval.checking F A s l y r b d z = Eval.checking F A s l y r' b d z := by unfold Eval.checking; rw [e₂]
  simp only [early, Eval.opener_eq, Eval.verifier_eq, e₃, e₄]
end Stateless.Steps.Ops
