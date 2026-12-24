import Seed.Witness.SessionForms

/-! # An honest run of the machine, in closed form

All parties of the committee join and deal, and each post reaches each member. This holds for any plan whose orders
and decoders are as Fits says. -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.Witness.Honest

open Classical Finset _root_.Seed _root_.Seed.Uq _root_.Seed.Session _root_.Seed.Witness.Session

variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {τ : Types} (q : Plan p τ) (e : F → Env p τ)

/-- The process at j. All read one session and the same tables of streams and weights. -/
def E (j : F) : Env p τ := { e j with s := (e 0).s, me := j, stream := (e 0).stream, weigh := (e 0).weigh }
abbrev party := p.committee (e 0).s
def all {α : Type} (y : F → α) (j : F) : Option α := if j ∈ party e then some (y j) else none
def joins : Joins (F := F) τ := all e fun j => ((q.kem.keygen (e j).seed).1, (e j).vk)
def dealt : Member p τ := { last := some .deal, joins := joins q e }
def run : τ.Run := q.run (e 0).s (joins q e)
def deal (i : F) : Dealing (F := F) τ := dealing q (E e i) (dealt q e)
def point (i j : F) : p.Row := (sharing q (E e i) (dealt q e) j).1
def stated (j : F) : Member p τ :=
  { dealt q e with last := some .state, held := all e fun i => (deal q e i, some (point q e i j)) }
def echoed (j : F) : Member p τ := { stated q e j with
  last := some .echo, tally := fun i => if i ∈ party e then (#(party e), ∅) else (0, ∅), counted := all e (deal q e) }
def counted : τ.Counted := q.counted (run q e) fun i => (all e (deal q e) i).map (q.id (run q e) i)
def context : τ.Echoed := q.echoed (counted q e) fun _ => none
def coinAt (j : F) : p.Coin := ∑ i ∈ party e, (point q e i j).2
def tossed (j : F) : Member p τ := { echoed q e j with last := some .coin, passed := true }
def entriesAt (j : F) : Entries p := fun v i => if i ∈ party e then
  ((through (q.low (p.T (e 0).s) (party e)) (fun k => (point q e k j).1) i v - (point q e i j).1 v).1,
    tag (coinAt q e 0) ((point q e i j).1 v)) else 0
def sliceAt (j i : F) : Slice (F := F) τ :=
  ∑ l, (Dealing.basis (p.f (e 0).s) l).eval i • q.flat (e 0).s (party e) (entriesAt q e j) l
def spread (j : F) : Member p τ := { tossed q e j with last := some .spread, coin := some (coinAt q e 0) }
def gathered (j : F) : Member p τ := { spread q e j with last := some .gather, shown := 0 }
def final : Table p τ.Run τ.Ct := tableOf q (E e 0) { joins := joins q e, counted := all e (deal q e) } (coinAt q e 0)
  (q.unflat (e 0).s (party e) fun l => sliceAt q e 0 (-((l.val : F) + 1)))
def shown (j : F) : Member p τ := { gathered q e j with last := some .show, table := some (final q e) }

/-- The state of the member at j after k rounds. -/
def stateAt : ℕ → F → Member p τ
  | 0, _ => {} | 1, _ => { last := some .join } | 2, _ => dealt q e | 3, j => stated q e j | 4, j => echoed q e j
  | 5, j => tossed q e j | 6, j => spread q e j | 7, j => gathered q e j | _, j => shown q e j
/-- The post of the member at j in round k + 1. -/
def postAt : ℕ → F → Post p τ
  | 0, j => (.sid (e 0).s, .join (q.kem.keygen (e j).seed).1 (e j).vk, fun _ => none, fun _ => none)
  | 1, j => (.run (run q e), .deal (deal q e j), parts q (E e j) (dealt q e), fun _ => none)
  | 2, _ => (.run (run q e), .state (all e fun i => (true, q.id (run q e) i (deal q e i))), fun _ => none, fun _ => none)
  | 3, _ => (.echoed (context q e), .echo, fun _ => none, fun _ => none)
  | 4, j => (.echoed (context q e), .coin (some (coinAt q e j)), fun _ => none, fun _ => none)
  | 5, j => (.echoed (context q e), .spread (some (fun i => q.slice (all e (sliceAt q e j) i), 0)), fun _ => none,
      all e (sliceAt q e j))
  | 6, j => (.echoed (context q e), .gather (some (sliceAt q e 0 j)), fun _ => none, fun _ => none)
  | _, _ => (.sid (e 0).s, .show (q.root (final q e)), fun _ => none, fun _ => none)

/-- The inbox x of the member at j holds the post y i of each party i, with the slice for j, and the part for j if i
is another party and deals. -/
def Gets (y : F → Post p τ) (j : F) (x : Inbox p τ) : Prop := (∀ i ∉ party e, x i = none) ∧
  ∀ i ∈ party e, ∃ a, x i = some ((y i).2.1, a, (y i).2.2.2 j) ∧ (i ≠ j → ((y i).2.2.1 j).isSome → a = (y i).2.2.1 j)
/-- Each ciphertext of the dealings, from a dealer to another member, decapsulates to its key. -/
def Exact : Prop := ∀ i ∈ party e, ∀ j ∈ party e, i ≠ j →
  let c := q.kem.encaps (q.kem.keygen (e j).seed).1 ((e i).dealCoins (run q e) j)
  q.kem.decaps (q.kem.keygen (e j).seed).2 c.1 = c.2
/-- The sizes, orders and decoders serve a run of the whole committee. Z holds the slices. -/
structure Fits (Z : Set (Slice (F := F) τ)) : Prop where
  many : p.T (e 0).s ≤ #(party e)
  zero : (0 : F) ∉ party e
  streamed : ∀ i ∈ party e, q.streamed (e 0).s (party e) i ⊆ party e ∧ #(q.streamed (e 0).s (party e) i) = p.f (e 0).s
  low : q.low (p.T (e 0).s) (party e) ⊆ party e
  coin : ∀ y, Poly (p.f (e 0).s + 1) y → q.decCoin (e 0).s (all e y) = some y
  col : ∀ y, Poly (p.f (e 0).s + 1) y → (∀ j, y j ∈ Z) → q.decCol (e 0).s (party e) (all e y) = some y
  slice : ∀ j i, sliceAt q e j i ∈ Z

variable {q e} {Z : Set (Slice (F := F) τ)} {j : F} {x : Inbox p τ}
theorem poly_at {I M : Type} [AddCommGroup M] [Module F M] {n : ℕ} {g : F → I → M} (h : Poly n g) (i : I) :
    Poly n (g · i) := h.map (LinearMap.proj i)
theorem poly_tag {n : ℕ} (g : p.Coin) {v : V} {y : F → p.Pair v} (h : Poly n y) : Poly n fun j => tag g (y j) :=
  (h.map (LinearMap.snd F _ _)).add ((h.map (LinearMap.fst F _ _)).map (p.mac v g))
theorem poly_zero {M : Type} [AddCommGroup M] [Module F M] {n : ℕ} : Poly n fun _ : F => (0 : M) := ⟨0, fun _ => by simp⟩
theorem all_pos {α : Type} (y : F → α) (h : j ∈ party e) : all e y j = some (y j) := if_pos h
theorem all_neg {α : Type} (y : F → α) (h : j ∉ party e) : all e y j = none := if_neg h
theorem dom_all {α : Type} (y : F → α) : dom (p := p) (e 0).s (all e y) = party e := by
  ext j
  rw [mem_dom]
  exact ⟨fun h => h.1, fun h => ⟨h, by rw [all_pos y h]; rfl⟩⟩
theorem Gets.body {y} (h : Gets e y j x) (i : F) : (x i).map (·.1) = all e (fun i => (y i).2.1) i := by
  by_cases hi : i ∈ party e
  · obtain ⟨a, ea, -⟩ := h.2 i hi
    rw [ea, all_pos _ hi]; rfl
  · rw [h.1 i hi, all_neg _ hi]; rfl
theorem members_of (j : F) (m : Member p τ) (h : m.joins = joins q e) : members (E e j) m = party e := by
  rw [members, h]; exact dom_all _
theorem dealers_of (j : F) (m : Member p τ) (h : m.counted = all e (deal q e)) : dealers (E e j) m = party e := by
  rw [dealers, h]; exact dom_all _
theorem missing_of (j : F) (m : Member p τ) (h : m.counted = all e (deal q e)) : missing (E e j) m = ∅ := by
  rw [missing, dealers_of j m h]; exact sdiff_self
theorem share_of (m : Member p τ) (h : m.held = (stated q e j).held) {i : F} (hi : i ∈ party e) :
    Session.share m i = some (point q e i j) := by
  rw [Session.share, h, show (stated q e j).held i = _ from all_pos (fun i => (deal q e i, some (point q e i j))) hi]; rfl
theorem whole_of (m : Member p τ) (h : m.held = (stated q e j).held) (g : m.counted = all e (deal q e)) :
    Whole (E e j) m := fun i hi => by rw [share_of m h (dealers_of j m g ▸ hi)]; rfl

variable (hf : Fits q e Z)
include hf
theorem card_nodes {i : F} (hi : i ∈ party e) : #(nodes q (E e i) (dealt q e) i) = p.f (e 0).s + 1 := by
  obtain ⟨a, b⟩ := hf.streamed i hi
  rw [nodes, members_of i (dealt q e) rfl]
  exact (card_insert_of_notMem fun c => hf.zero (a c)).trans (congrArg (· + 1) b)
theorem poly_sharing {i : F} (hi : i ∈ party e) : Poly (p.f (e 0).s + 1) (sharing q (E e i) (dealt q e)) :=
  card_nodes hf hi ▸ poly_through _ _

/-- An honest dealer's part passes the check of each other member, with the dealer's point. -/
theorem part_passes (hx : Exact q e) {i : F} (hi : i ∈ party e) (hj : j ∈ party e) (hne : i ≠ j) :
    ∃ y, parts q (E e i) (dealt q e) j = some y ∧ checked q (E e j) (dealt q e) i j (deal q e i)
      (q.kem.decaps (q.kem.keygen (e j).seed).2 y.1) y.2 = some (point q e i j) := by
  have h0 : j ≠ 0 := fun c => hf.zero (c ▸ hj)
  set c := q.kem.encaps (q.kem.keygen (e j).seed).1 ((e i).dealCoins (run q e) j)
  have ec : capsule q (E e i) (dealt q e) j = some c := by
    rw [capsule, show (dealt q e).joins j = _ from all_pos (fun j => ((q.kem.keygen (e j).seed).1, (e j).vk)) hj]; rfl
  set N := nodes q (E e i) (dealt q e) i
  set s := sharing q (E e i) (dealt q e) with hS
  have es : streamTo q (E e i) (dealt q e) j = (e 0).stream (run q e) i j c.2 := by rw [streamTo, ec]; rfl
  have hy : (e 0).stream (run q e) i j c.2 + (if j ∈ N then none else
      some (s j - streamTo q (E e i) (dealt q e) j)).getD 0 = s j := by
    split_ifs with h
    · rw [Option.getD_none, add_zero, ← es]
      show _ = through N _ j
      rw [through_node h, if_neg h0]
    · rw [Option.getD_some, es, add_sub_cancel]
  have hp := poly_sharing hf hi
  have hz : through N (deal q e i).2 j = (s j).2 + q.check ((e 0).weigh (run q e) i (deal q e i).1) (s j).1 :=
    (through_congr (fun x hx => if_pos hx) j).trans (through_poly ((hp.map (LinearMap.snd F _ _)).add
      ((hp.map (LinearMap.fst F _ _)).map (q.check _))) (card_nodes hf hi).ge j)
  refine ⟨(c.1, if j ∈ N then none else some (s j - streamTo q (E e i) (dealt q e) j)), ?_, ?_⟩
  · rw [parts, members_of i (dealt q e) rfl, ec]
    exact if_pos (mem_erase.2 ⟨hne.symm, hj⟩)
  · rw [show q.kem.decaps _ c.1 = c.2 from hx i hi j hj hne]
    exact (if_pos ⟨by show _ ↔ j ∈ N; split_ifs with h <;> simp [h], hz.trans (congrArg (fun y => y.2 +
      q.check ((e 0).weigh (run q e) i (deal q e i).1) y.1) hy.symm)⟩).trans
      (congrArg (fun y => some (Prod.fst y)) hy)

theorem entries_eq : entries q (E e j) (tossed q e j) (coinAt q e 0) = entriesAt q e j := by
  funext v i
  simp only [entries, entriesAt, column, dealers_of j (tossed q e j) rfl]
  split_ifs with hi
  · rw [share_of (tossed q e j) rfl hi, through_congr (J := q.low _ _) (y' := fun k => (point q e k j).1)
      fun k hk => by rw [share_of (tossed q e j) rfl (hf.low hk)]; rfl]
    rfl
  · rfl
theorem poly_point {i : F} (hi : i ∈ party e) : Poly (p.f (e 0).s + 1) (point q e i) :=
  (poly_sharing hf hi).map (LinearMap.fst F _ _)
theorem poly_coin : Poly (p.f (e 0).s + 1) (coinAt q e) :=
  Poly.sum _ fun _ hi => (poly_point hf hi).map (LinearMap.snd F _ _)
theorem poly_entries : Poly (p.f (e 0).s + 1) (entriesAt q e) := by
  have key : ∀ v i, Poly (p.f (e 0).s + 1) fun j => entriesAt q e j v i := fun v i => by
    simp only [entriesAt]
    split_ifs with hi
    · have h1 : Poly (p.f (e 0).s + 1) fun j => (point q e i j).1 v :=
        ((poly_point hf hi).map (LinearMap.fst F _ _)).map (LinearMap.proj v)
      have h2 : Poly (p.f (e 0).s + 1) fun j =>
          through (q.low (p.T (e 0).s) (party e)) (fun k => (point q e k j).1) i v :=
        (Poly.sum _ fun k hk => ((poly_point hf (hf.low hk)).map (LinearMap.fst F _ _)).smul _).map (LinearMap.proj v)
      simpa using (((h2.sub h1).map (LinearMap.fst F _ _)).map (LinearMap.inl F _ p.Tag)).add
        ((poly_tag _ h1).map (LinearMap.inr F (p.Pad v) _))
    · exact poly_zero
  choose c hc using key
  exact ⟨fun k v i => c v i k, fun x => funext fun v => funext fun i => by simp [hc]⟩
theorem poly_slice (i : F) : Poly (p.f (e 0).s + 1) (sliceAt q e · i) :=
  Poly.sum _ fun l _ => (poly_at ((poly_entries hf).map (q.flat _ (party e))) l).smul _
omit hf in
theorem poly_slice' (j : F) : Poly (p.f (e 0).s + 1) (sliceAt q e j) :=
  Poly.sum _ fun l _ => by
    have hd : (Dealing.basis (F := F) (p.f (e 0).s) l).natDegree < p.f (e 0).s + 1 := by
      refine Nat.lt_succ_of_le ((Polynomial.natDegree_prod_le _ _).trans ?_)
      refine (sum_le_sum (g := fun _ => 1) fun m _ => ?_).trans (by simp)
      exact (Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_X_add_C _).le
    exact ⟨fun k => (Dealing.basis (p.f (e 0).s) l).coeff k • q.flat _ (party e) (entriesAt q e j) l, fun x => by
      dsimp only
      rw [Polynomial.eval_eq_sum_range' hd, sum_smul]
      exact sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]⟩

theorem round_deal (hj : j ∈ party e) (g : Gets e (postAt q e 0) j x) :
    Session.deal q (E e j) { last := some .join } x = some (dealt q e, postAt q e 1 j) := by
  refine (deal_form (q := q) (e := E e j) (J := joins q e) (fun i => (g.body i).trans ?_) (fun i hi => ?_)
    (all_pos (fun j => ((q.kem.keygen (e j).seed).1, (e j).vk)) hj) (hf.many.trans (card_le_card (dom_all _).ge))).trans rfl
  · unfold joins all; split_ifs <;> rfl
  · by_contra c; simp [joins, all_neg _ c] at hi

theorem round_state (hx : Exact q e) (hj : j ∈ party e) (g : Gets e (postAt q e 1) j x) :
    state q (E e j) (dealt q e) x = some (stated q e j, postAt q e 2 j) := by
  have r : ∀ i, receive q (E e j) (dealt q e) x i = all e (fun i => ((deal q e i, some (point q e i j)), some true)) i :=
    fun i => by
    by_cases hi : i ∈ party e
    · obtain ⟨a, ea, ha⟩ := g.2 i hi
      rw [all_pos _ hi]
      by_cases c : i = j
      · subst c
        exact receive_own (e := E e i) ea ((members_of i (dealt q e) rfl).ge hi)
      · obtain ⟨y, e1, e2⟩ := part_passes hf hx hi hj c
        exact receive_other (e := E e j) (by rw [ea, ha c (Option.isSome_iff_exists.2 ⟨y, e1⟩)]; exact congrArg (fun z => some (_, z, _)) e1)
          ((members_of j (dealt q e) rfl).ge hi) c (by rw [← e1]; rfl) e2
    · rw [all_neg _ hi]; exact receive_none (g.1 i hi)
  simp only [state, plain, r]
  congr 3
  · funext i; unfold all; split_ifs <;> rfl
  · congr 2; funext i; unfold all; split_ifs <;> rfl

theorem round_echo (g : Gets e (postAt q e 2) j x) :
    answer q (E e j) (stated q e j) x = some (echoed q e j, postAt q e 3 j) := by
  have hsaid : ∀ i ∈ party e, ∀ c, said q (E e j) (stated q e j) x i (deal q e i) c = if c then party e else ∅ :=
    fun i hi c => by
    ext b
    rw [said, mem_filter, members_of j (stated q e j) rfl]
    constructor
    · rintro ⟨hb, y, a, d, e1, e2⟩
      obtain ⟨a', e3, -⟩ := g.2 b hb
      obtain rfl := Body.state.inj (Prod.mk.inj (Option.some.inj (e1.symm.trans e3))).1
      rw [all_pos _ hi] at e2
      rw [← (Prod.mk.inj (Option.some.inj e2)).1]
      exact hb
    · intro hb
      cases c
      · simp at hb
      · obtain ⟨a', e3, -⟩ := g.2 b hb
        exact ⟨hb, _, _, _, e3, all_pos (fun i => (true, q.id (run q e) i (deal q e i))) hi⟩
  rw [answer_form (t := (echoed q e j).tally) (fun i => ?_) (fun i => by simp only [echoed]; split_ifs <;> rfl),
    settle_form (e := E e j) (c := all e (deal q e)) (fun i => ?_) (hf.many.trans (card_le_card (dom_all _).ge))]
  · exact (if_pos (missing_of j _ rfl)).trans rfl
  · have := hf.many
    by_cases hi : i ∈ party e <;> simp [echoed, stated, all, hi, E, this]
  · by_cases hi : i ∈ party e
    · simp only [echoed, if_pos hi, show (stated q e j).held i = _ from all_pos
        (fun i => (deal q e i, some (point q e i j))) hi, Option.map_some, Option.getD_some, hsaid i hi]
      simp
    · simp [echoed, stated, all, hi]

theorem round_coin (g : Gets e (postAt q e 3) j x) :
    coin q (E e j) (echoed q e j) x = some (tossed q e j, postAt q e 4 j) := by
  rw [coin_form (B := party e) (members_of j (echoed q e j) rfl).ge hf.many
    (fun b hb => (g.body b).trans (all_pos _ hb)), if_pos (whole_of (echoed q e j) rfl rfl),
    dealers_of j (echoed q e j) rfl, sum_congr rfl fun i hi => by rw [share_of (echoed q e j) rfl hi]]
  rfl

theorem round_spread (g : Gets e (postAt q e 4) j x) :
    Session.spread q (E e j) (tossed q e j) x = some (spread q e j, postAt q e 5 j) := by
  have sl : slices q (E e j) (tossed q e j) (coinAt q e 0) = all e (sliceAt q e j) := by
    funext i
    rw [slices, entries_eq hf, dealers_of j (tossed q e j) rfl, members_of j (tossed q e j) rfl]
    rfl
  have sh : shownOf q (E e j) (tossed q e j) (coinAt q e 0) = 0 := funext fun y =>
    if_neg (by rw [missing_of j (tossed q e j) rfl]; simp)
  rw [spread_form (e := E e j) (B := party e) (y := coinAt q e) g.body (hf.coin _ (poly_coin hf)) (whole_of (tossed q e j) rfl rfl), sl, sh]
  rfl

theorem round_gather (hj : j ∈ party e) (g : Gets e (postAt q e 5) j x) :
    gather q (E e j) (spread q e j) x = some (gathered q e j, postAt q e 6 j) := by
  unfold gather
  rw [if_pos (missing_of j (spread q e j) rfl), Option.bind_some, dealers_of j (spread q e j) rfl,
    show q.decCol (E e j).s (party e) _ = some (sliceAt q e · j) from
      (congrArg (q.decCol _ (party e)) (funext fun b => ?_)).trans (hf.col _ (poly_slice hf j) fun b => hf.slice b j)]
  · rfl
  · by_cases hb : b ∈ party e
    · obtain ⟨a, ea, -⟩ := g.2 b hb
      rw [ea, all_pos _ hb]
      simp [postAt, E, all_pos _ hj, Option.filter]
    · rw [g.1 b hb, all_neg _ hb]

theorem round_show (g : Gets e (postAt q e 6) j x) :
    «show» q (E e j) (gathered q e j) x = some (shown q e j, postAt q e 7 j) := by
  rw [show_form (B := party e) (y := sliceAt q e 0) g.body (W := sliceAt q e 0) (g := coinAt q e 0)
    (by rw [dealers_of j (gathered q e j) rfl]; exact hf.col _ (poly_slice' 0) (hf.slice 0)) rfl,
    dealers_of j (gathered q e j) rfl]
  rfl

/-- Each round of the run: on the posts of the round before, each member takes its next state and post. -/
theorem rounds (hx : Exact q e) (hj : j ∈ party e) : ∀ k < 8, (k ≠ 0 → Gets e (postAt q e (k - 1)) j x) →
    round q (E e j) (stateAt q e k j) x = some (stateAt q e (k + 1) j, postAt q e k j)
  | 0, _, _ => rfl
  | 1, _, g => round_deal hf hj (g (by simp))
  | 2, _, g => round_state hf hx hj (g (by simp))
  | 3, _, g => round_echo hf (g (by simp))
  | 4, _, g => round_coin hf (g (by simp))
  | 5, _, g => round_spread hf (g (by simp))
  | 6, _, g => round_gather hf hj (g (by simp))
  | 7, _, g => round_show hf (g (by simp))

omit hf
def lastAt : ℕ → Option Step
  | 0 => none | 1 => some .join | 2 => some .deal | 3 => some .state | 4 => some .echo | 5 => some .coin
  | 6 => some .spread | 7 => some .gather | _ => some .show
theorem last_at (k : ℕ) (i : F) : (stateAt q e k i).last = lastAt k := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> rfl
theorem joins_at (k : ℕ) (i : F) : (stateAt q e k i).joins = if k < 2 then fun _ => none else joins q e := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | rfl | exact (if_neg (by omega)).symm
theorem counted_at (k : ℕ) (i : F) : (stateAt q e k i).counted = if k < 4 then fun _ => none else all e (deal q e) := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | rfl | exact (if_neg (by omega)).symm
theorem parts_fst (i j : F) : ∀ w ∈ parts q (E e j) (dealt q e) i,
    w.1 = (q.kem.encaps (q.kem.keygen (e i).seed).1 ((e j).dealCoins (run q e) i)).1 := fun w hw => by
  unfold parts capsule at hw
  by_cases hi : i ∈ (members (E e j) (dealt q e)).erase (E e j).me
  · rw [if_pos hi, show (dealt q e).joins i = _ from all_pos (fun j => ((q.kem.keygen (e j).seed).1, (e j).vk))
      (members_of j (dealt q e) rfl ▸ mem_of_mem_erase hi)] at hw
    cases hw; rfl
  · rw [if_neg hi] at hw; cases hw
theorem context_at : ∀ k < 8, ∀ i j : F, Session.context q (E e j) (stateAt q e (k + 1) j) = (postAt q e k i).1
  | 0, _, _, _ | 1, _, _, _ | 2, _, _, _ | 3, _, _, _ | 4, _, _, _ | 5, _, _, _ | 6, _, _, _ | 7, _, _, _ => rfl

end Refine.Seed.Witness.Honest
