import Refine.Seed.Witness.Honest
import Seed.Proof.SessionTrueAlg

/-! # A run of the machine with missing parties, in closed form

The parties of M join and deal, the others post nothing, and each post reaches each member. The members make files for
the missing parties, and the table lists those of the 2f + 1 lowest members. -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.Witness.Absent

open Classical Finset _root_.Seed _root_.Seed.Uq _root_.Seed.Session _root_.Seed.Witness.Session
open Honest (E party poly_at)

variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {τ : Types} (q : Plan p τ) (e : F → Env p τ) (M : Finset F)

/-- The missing parties. -/
def gone : Finset F := party e \ M
def on {α : Type} (y : F → α) (j : F) : Option α := if j ∈ M then some (y j) else none
def joins : Joins (F := F) τ := on M fun j => ((q.kem.keygen (e j).seed).1, (e j).vk)
def dealt : Member p τ := { last := some .deal, joins := joins q e M }
def run : τ.Run := q.run (e 0).s (joins q e M)
def deal (i : F) : Dealing (F := F) τ := dealing q (E e i) (dealt q e M)
def point (i j : F) : p.Row := (sharing q (E e i) (dealt q e M) j).1
def stated (j : F) : Member p τ :=
  { dealt q e M with last := some .state, held := on M fun i => (deal q e M i, some (point q e M i j)) }
def filed (j : F) : Member p τ := { stated q e M j with
  last := some .file, tally := fun i => if i ∈ M then (#M, ∅) else (0, ∅), counted := on M (deal q e M) }
def counted : τ.Counted := q.counted (run q e M) fun i => (on M (deal q e M) i).map (q.id (run q e M) i)
/-- The point at j of the sharings of P(i) and its mask. -/
def columnAt (j i : F) : Pairs p := through (q.low (p.T (e 0).s) M) (fun k => (point q e M k j).1) i
/-- The ciphertext and the key that helper h makes for party i. -/
def sealed (i h : F) : τ.Ct × τ.Key := q.kem.encaps (q.longKey (p.party (e 0).s i)) ((e h).fileCoins (run q e M) i)
def fileAt (h : F) : File p τ := fun i => if i ∈ gone e M then
  some ((sealed q e M i h).1, columnAt q e M h i - pairs q (E e h) (dealt q e M) i h (sealed q e M i h).2) else none
def listed : Finset F := q.low (2 * p.f (e 0).s + 1) M
def files (h : F) : Option (File p τ) := if h ∈ listed q e M then on M (fileAt q e M) h else none
def echoed (j : F) : Member p τ := { filed q e M j with last := some .echo, files := files q e M }
def context : τ.Echoed := q.echoed (counted q e M) fun h => (files q e M h).map (q.fileId (counted q e M) h)
def coinAt (j : F) : p.Coin := ∑ i ∈ M, (point q e M i j).2
def tossed (j : F) : Member p τ := { echoed q e M j with last := some .coin, passed := true }
def entriesAt (j : F) : Entries p := fun v i => if i ∈ M then
  ((columnAt q e M j i v - (point q e M i j).1 v).1, tag (coinAt q e M 0) ((point q e M i j).1 v)) else 0
def sliceAt (j i : F) : Slice (F := F) τ :=
  ∑ l, (Dealing.basis (p.f (e 0).s) l).eval i • q.flat (e 0).s M (entriesAt q e M j) l
def shownAt (j : F) : Shown p := fun y =>
  if y.2.1 ∈ gone e M then tag (coinAt q e M 0) (columnAt q e M j y.2.1 y.1) y.2.2 else 0
def spread (j : F) : Member p τ := { tossed q e M j with last := some .spread, coin := some (coinAt q e M 0) }
def gathered (j : F) : Member p τ := { spread q e M j with last := some .gather, shown := shownAt q e M }
def final : Table p τ.Run τ.Ct := tableOf q (E e 0)
  { joins := joins q e M, counted := on M (deal q e M), files := files q e M, shown := shownAt q e M } (coinAt q e M 0)
  (q.unflat (e 0).s M fun l => sliceAt q e M 0 (-((l.val : F) + 1)))
def shown (j : F) : Member p τ := { gathered q e M j with last := some .show, table := some (final q e M) }

/-- The state of the member at j after k rounds. -/
def stateAt : ℕ → F → Member p τ
  | 0, _ => {} | 1, _ => { last := some .join } | 2, _ => dealt q e M | 3, j => stated q e M j | 4, j => filed q e M j
  | 5, j => echoed q e M j | 6, j => tossed q e M j | 7, j => spread q e M j | 8, j => gathered q e M j
  | _, j => shown q e M j
/-- The post of the member at j in round k + 1. -/
def postAt : ℕ → F → Post p τ
  | 0, j => (.sid (e 0).s, .join (q.kem.keygen (e j).seed).1 (e j).vk, fun _ => none, fun _ => none)
  | 1, j => (.run (run q e M), .deal (deal q e M j), parts q (E e j) (dealt q e M), fun _ => none)
  | 2, _ => (.run (run q e M), .state (on M fun i => (true, q.id (run q e M) i (deal q e M i))), fun _ => none, fun _ => none)
  | 3, j => (.counted (counted q e M), .file (fileAt q e M j), fun _ => none, fun _ => none)
  | 4, _ => (.echoed (context q e M), .echo, fun _ => none, fun _ => none)
  | 5, j => (.echoed (context q e M), .coin (some (coinAt q e M j)), fun _ => none, fun _ => none)
  | 6, j => (.echoed (context q e M), .spread (some (fun i => q.slice (on M (sliceAt q e M j) i), shownAt q e M j)),
      fun _ => none, on M (sliceAt q e M j))
  | 7, j => (.echoed (context q e M), .gather (some (sliceAt q e M 0 j)), fun _ => none, fun _ => none)
  | _, _ => (.sid (e 0).s, .show (q.root (final q e M)), fun _ => none, fun _ => none)

/-- The inbox x of the member at j holds the post y i of each member i and no other. -/
def Gets (y : F → Post p τ) (j : F) (x : Inbox p τ) : Prop := (∀ i ∉ M, x i = none) ∧
  ∀ i ∈ M, ∃ a, x i = some ((y i).2.1, a, (y i).2.2.2 j) ∧ (i ≠ j → ((y i).2.2.1 j).isSome → a = (y i).2.2.1 j)
/-- Each ciphertext of the dealings, from a dealer to another member, decapsulates to its key. -/
def Exact : Prop := ∀ i ∈ M, ∀ j ∈ M, i ≠ j →
  let c := q.kem.encaps (q.kem.keygen (e j).seed).1 ((e i).dealCoins (run q e M) j)
  q.kem.decaps (q.kem.keygen (e j).seed).2 c.1 = c.2
/-- The sizes, orders and decoders serve a run of the members M. Z holds the slices. -/
structure Fits (Z : Set (Slice (F := F) τ)) : Prop where
  sub : M ⊆ party e
  short : gone e M ≠ ∅
  many : p.T (e 0).s ≤ #M
  more : 2 * p.f (e 0).s + 1 ≤ #M
  zero : (0 : F) ∉ party e
  streamed : ∀ i ∈ M, q.streamed (e 0).s M i ⊆ M ∧ #(q.streamed (e 0).s M i) = p.f (e 0).s
  low : q.low (p.T (e 0).s) M ⊆ M
  listed : listed q e M ⊆ M ∧ #(listed q e M) = 2 * p.f (e 0).s + 1
  coin : ∀ y, Poly (p.f (e 0).s + 1) y → q.decCoin (e 0).s (on M y) = some y
  col : ∀ y, Poly (p.f (e 0).s + 1) y → (∀ j, y j ∈ Z) → q.decCol (e 0).s M (on M y) = some y
  shown : ∀ y : F → Shown p, Poly (p.f (e 0).s + 1) y → (∀ j, ∀ i : V × F × Fin p.w, i.2.1 ∉ gone e M → y j i = 0) →
    q.decShown (e 0).s (gone e M) (on M y) = some y
  slice : ∀ j i, sliceAt q e M j i ∈ Z

variable {q e M} {Z : Set (Slice (F := F) τ)} {j : F} {x : Inbox p τ}
theorem mem_gone : j ∈ gone e M ↔ j ∈ party e ∧ j ∉ M := mem_sdiff
theorem on_pos {α : Type} (y : F → α) (h : j ∈ M) : on M y j = some (y j) := if_pos h
theorem on_neg {α : Type} (y : F → α) (h : j ∉ M) : on M y j = none := if_neg h
theorem dom_on (hM : M ⊆ party e) {α : Type} (y : F → α) : dom (p := p) (e 0).s (on M y) = M := by
  ext j
  rw [mem_dom]
  exact ⟨fun h => by by_contra c; simp [on_neg _ c] at h, fun h => ⟨hM h, by rw [on_pos y h]; rfl⟩⟩
theorem Gets.body {y} (h : Gets M y j x) (i : F) : (x i).map (·.1) = on M (fun i => (y i).2.1) i := by
  by_cases hi : i ∈ M
  · obtain ⟨a, ea, -⟩ := h.2 i hi
    rw [ea, on_pos _ hi]; rfl
  · rw [h.1 i hi, on_neg _ hi]; rfl
theorem members_of (hM : M ⊆ party e) (j : F) (m : Member p τ) (h : m.joins = joins q e M) : members (E e j) m = M := by
  rw [members, h]; exact dom_on hM _
theorem dealers_of (hM : M ⊆ party e) (j : F) (m : Member p τ) (h : m.counted = on M (deal q e M)) :
    dealers (E e j) m = M := by
  rw [dealers, h]; exact dom_on hM _
theorem missing_of (hM : M ⊆ party e) (j : F) (m : Member p τ) (h : m.counted = on M (deal q e M)) :
    missing (E e j) m = gone e M := by
  rw [missing, dealers_of hM j m h]; rfl
theorem share_of (m : Member p τ) (h : m.held = (stated q e M j).held) {i : F} (hi : i ∈ M) :
    Session.share m i = some (point q e M i j) := by
  rw [Session.share, h, show (stated q e M j).held i = _ from on_pos (fun i => (deal q e M i, some (point q e M i j))) hi]; rfl

variable (hf : Fits q e M Z)
include hf
theorem whole_of (m : Member p τ) (h : m.held = (stated q e M j).held) (g : m.counted = on M (deal q e M)) :
    Whole (E e j) m := fun i hi => by rw [share_of m h (dealers_of hf.sub j m g ▸ hi)]; rfl
theorem column_of (m : Member p τ) (h : m.held = (stated q e M j).held) (g : m.counted = on M (deal q e M)) (i : F) :
    column q (E e j) m i = columnAt q e M j i := by
  rw [column, dealers_of hf.sub j m g]
  exact through_congr (fun k hk => by rw [share_of m h (hf.low hk)]; rfl) i
theorem card_nodes {i : F} (hi : i ∈ M) : #(nodes q (E e i) (dealt q e M) i) = p.f (e 0).s + 1 := by
  obtain ⟨a, b⟩ := hf.streamed i hi
  rw [nodes, members_of hf.sub i (dealt q e M) rfl]
  exact (card_insert_of_notMem fun c => hf.zero (hf.sub (a c))).trans (congrArg (· + 1) b)
theorem poly_sharing {i : F} (hi : i ∈ M) : Poly (p.f (e 0).s + 1) (sharing q (E e i) (dealt q e M)) :=
  card_nodes hf hi ▸ poly_through _ _

theorem part_passes (hx : Exact q e M) {i : F} (hi : i ∈ M) (hj : j ∈ M) (hne : i ≠ j) :
    ∃ y, parts q (E e i) (dealt q e M) j = some y ∧ checked q (E e j) (dealt q e M) i j (deal q e M i)
      (q.kem.decaps (q.kem.keygen (e j).seed).2 y.1) y.2 = some (point q e M i j) := by
  have h0 : j ≠ 0 := fun c => hf.zero (hf.sub (c ▸ hj))
  set c := q.kem.encaps (q.kem.keygen (e j).seed).1 ((e i).dealCoins (run q e M) j)
  have ec : capsule q (E e i) (dealt q e M) j = some c := by
    rw [capsule, show (dealt q e M).joins j = _ from on_pos (fun j => ((q.kem.keygen (e j).seed).1, (e j).vk)) hj]; rfl
  set N := nodes q (E e i) (dealt q e M) i
  set s := sharing q (E e i) (dealt q e M) with hS
  have es : streamTo q (E e i) (dealt q e M) j = (e 0).stream (run q e M) i j c.2 := by rw [streamTo, ec]; rfl
  have hy : (e 0).stream (run q e M) i j c.2 + (if j ∈ N then none else
      some (s j - streamTo q (E e i) (dealt q e M) j)).getD 0 = s j := by
    split_ifs with h
    · rw [Option.getD_none, add_zero, ← es]
      show _ = through N _ j
      rw [through_node h, if_neg h0]
    · rw [Option.getD_some, es, add_sub_cancel]
  have hp := poly_sharing hf hi
  have hz : through N (deal q e M i).2 j = (s j).2 + q.check ((e 0).weigh (run q e M) i (deal q e M i).1) (s j).1 :=
    (through_congr (fun x hx => if_pos hx) j).trans (through_poly ((hp.map (LinearMap.snd F _ _)).add
      ((hp.map (LinearMap.fst F _ _)).map (q.check _))) (card_nodes hf hi).ge j)
  refine ⟨(c.1, if j ∈ N then none else some (s j - streamTo q (E e i) (dealt q e M) j)), ?_, ?_⟩
  · rw [parts, members_of hf.sub i (dealt q e M) rfl, ec]
    exact if_pos (mem_erase.2 ⟨hne.symm, hj⟩)
  · rw [show q.kem.decaps _ c.1 = c.2 from hx i hi j hj hne]
    exact (if_pos ⟨by show _ ↔ j ∈ N; split_ifs with h <;> simp [h], hz.trans (congrArg (fun y => y.2 +
      q.check ((e 0).weigh (run q e M) i (deal q e M i).1) y.1) hy.symm)⟩).trans
      (congrArg (fun y => some (Prod.fst y)) hy)

theorem entries_eq : entries q (E e j) (tossed q e M j) (coinAt q e M 0) = entriesAt q e M j := by
  funext v i
  simp only [entries, entriesAt, dealers_of hf.sub j (tossed q e M j) rfl, column_of hf (tossed q e M j) rfl rfl]
  split_ifs with hi
  · rw [share_of (tossed q e M j) rfl hi]; rfl
  · rfl
theorem poly_point {i : F} (hi : i ∈ M) : Poly (p.f (e 0).s + 1) (point q e M i) :=
  (poly_sharing hf hi).map (LinearMap.fst F _ _)
theorem poly_coin : Poly (p.f (e 0).s + 1) (coinAt q e M) :=
  Poly.sum _ fun _ hi => (poly_point hf hi).map (LinearMap.snd F _ _)
theorem poly_column (i : F) (v : V) : Poly (p.f (e 0).s + 1) fun j => columnAt q e M j i v :=
  (Poly.sum _ fun k hk => ((poly_point hf (hf.low hk)).map (LinearMap.fst F _ _)).smul _).map (LinearMap.proj v)
theorem poly_entries : Poly (p.f (e 0).s + 1) (entriesAt q e M) := by
  have key : ∀ v i, Poly (p.f (e 0).s + 1) fun j => entriesAt q e M j v i := fun v i => by
    simp only [entriesAt]
    split_ifs with hi
    · have h1 : Poly (p.f (e 0).s + 1) fun j => (point q e M i j).1 v :=
        ((poly_point hf hi).map (LinearMap.fst F _ _)).map (LinearMap.proj v)
      simpa using ((((poly_column hf i v).sub h1).map (LinearMap.fst F _ _)).map (LinearMap.inl F _ p.Tag)).add
        ((poly_tag _ h1).map (LinearMap.inr F (p.Pad v) _))
    · exact poly_zero
  choose c hc using key
  exact ⟨fun k v i => c v i k, fun x => funext fun v => funext fun i => by simp [hc]⟩
theorem poly_shown : Poly (p.f (e 0).s + 1) (shownAt q e M) := by
  have key : ∀ y, Poly (p.f (e 0).s + 1) fun j => shownAt q e M j y := fun y => by
    simp only [shownAt]
    split_ifs
    · exact poly_at (poly_tag _ (poly_column hf y.2.1 y.1)) y.2.2
    · exact poly_zero
  choose c hc using key
  exact ⟨fun k y => c y k, fun x => funext fun y => by simp [hc]⟩
theorem poly_slice (i : F) : Poly (p.f (e 0).s + 1) (sliceAt q e M · i) :=
  Poly.sum _ fun l _ => (poly_at ((poly_entries hf).map (q.flat _ M)) l).smul _
omit hf in
theorem poly_slice' (j : F) : Poly (p.f (e 0).s + 1) (sliceAt q e M j) :=
  Poly.sum _ fun l _ => by
    have hd : (Dealing.basis (F := F) (p.f (e 0).s) l).natDegree < p.f (e 0).s + 1 := by
      refine Nat.lt_succ_of_le ((Polynomial.natDegree_prod_le _ _).trans ?_)
      refine (sum_le_sum (g := fun _ => 1) fun m _ => ?_).trans (by simp)
      exact (Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_X_add_C _).le
    exact ⟨fun k => (Dealing.basis (p.f (e 0).s) l).coeff k • q.flat _ M (entriesAt q e M j) l, fun x => by
      dsimp only
      rw [Polynomial.eval_eq_sum_range' hd, sum_smul]
      exact sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]⟩

theorem round_deal (hj : j ∈ M) (g : Gets M (postAt q e M 0) j x) :
    Session.deal q (E e j) { last := some .join } x = some (dealt q e M, postAt q e M 1 j) := by
  refine (deal_form (q := q) (e := E e j) (J := joins q e M) (fun i => (g.body i).trans ?_) (fun i hi => ?_)
    (on_pos (fun j => ((q.kem.keygen (e j).seed).1, (e j).vk)) hj)
    (hf.many.trans (card_le_card (dom_on hf.sub _).ge))).trans rfl
  · unfold joins on; split_ifs <;> rfl
  · refine hf.sub ?_
    by_contra c; simp [joins, on_neg _ c] at hi

theorem round_state (hx : Exact q e M) (hj : j ∈ M) (g : Gets M (postAt q e M 1) j x) :
    state q (E e j) (dealt q e M) x = some (stated q e M j, postAt q e M 2 j) := by
  have r : ∀ i, receive q (E e j) (dealt q e M) x i = on M (fun i => ((deal q e M i, some (point q e M i j)), some true)) i :=
    fun i => by
    by_cases hi : i ∈ M
    · obtain ⟨a, ea, ha⟩ := g.2 i hi
      rw [on_pos _ hi]
      by_cases c : i = j
      · subst c
        exact receive_own (e := E e i) ea ((members_of hf.sub i (dealt q e M) rfl).ge hi)
      · obtain ⟨y, e1, e2⟩ := part_passes hf hx hi hj c
        exact receive_other (e := E e j) (by rw [ea, ha c (Option.isSome_iff_exists.2 ⟨y, e1⟩)]; exact congrArg (fun z => some (_, z, _)) e1)
          ((members_of hf.sub j (dealt q e M) rfl).ge hi) c (by rw [← e1]; rfl) e2
    · rw [on_neg _ hi]; exact receive_none (g.1 i hi)
  simp only [state, plain, r]
  congr 3
  · funext i; unfold on; split_ifs <;> rfl
  · congr 2; funext i; unfold on; split_ifs <;> rfl

theorem file_eq (m : Member p τ) (h0 : m.joins = joins q e M) (h : m.held = (stated q e M j).held)
    (g : m.counted = on M (deal q e M)) : fileOf q (E e j) m = fileAt q e M j := by
  funext i
  have r : runOf q (E e j) m = run q e M := by rw [runOf, h0]; rfl
  have pr : ∀ κ, pairs q (E e j) m i j κ = pairs q (E e j) (dealt q e M) i j κ := fun κ => by
    funext v; simp only [pairs, r]; rfl
  simp only [fileOf, fileAt, missing_of hf.sub j m g, whole_of hf m h g, and_true, column_of hf m h g, r]
  split_ifs
  · exact congrArg (fun z => some (_, _ - z)) (pr _)
  · rfl

theorem round_file (g : Gets M (postAt q e M 2) j x) :
    answer q (E e j) (stated q e M j) x = some (filed q e M j, postAt q e M 3 j) := by
  have hsaid : ∀ i ∈ M, ∀ c, said q (E e j) (stated q e M j) x i (deal q e M i) c = if c then M else ∅ :=
    fun i hi c => by
    ext b
    rw [said, mem_filter, members_of hf.sub j (stated q e M j) rfl]
    constructor
    · rintro ⟨hb, y, a, d, e1, e2⟩
      obtain ⟨a', e3, -⟩ := g.2 b hb
      obtain rfl := Body.state.inj (Prod.mk.inj (Option.some.inj (e1.symm.trans e3))).1
      rw [on_pos _ hi] at e2
      rw [← (Prod.mk.inj (Option.some.inj e2)).1]
      exact hb
    · intro hb
      cases c
      · simp at hb
      · obtain ⟨a', e3, -⟩ := g.2 b hb
        exact ⟨hb, _, _, _, e3, on_pos (fun i => (true, q.id (run q e M) i (deal q e M i))) hi⟩
  rw [answer_form (t := (filed q e M j).tally) (fun i => ?_) (fun i => by simp only [filed]; split_ifs <;> rfl),
    settle_form (e := E e j) (c := on M (deal q e M)) (fun i => ?_) (hf.many.trans (card_le_card (dom_on hf.sub _).ge))]
  · refine (if_neg (by rw [missing_of hf.sub j _ rfl]; exact hf.short)).trans ?_
    exact congrArg (fun y => plain (filed q e M j) (.counted (counted q e M)) (.file y)) (file_eq hf _ rfl rfl rfl)
  · have := hf.many
    by_cases hi : i ∈ M <;> simp [filed, stated, on, hi, E, this]
  · by_cases hi : i ∈ M
    · simp only [filed, if_pos hi, show (stated q e M j).held i = _ from on_pos
        (fun i => (deal q e M i, some (point q e M i j))) hi, Option.map_some, Option.getD_some, hsaid i hi]
      simp
    · simp [filed, stated, on, hi]

theorem round_echo (g : Gets M (postAt q e M 3) j x) :
    echo q (E e j) (filed q e M j) x = some (echoed q e M j, postAt q e M 4 j) := by
  refine (echo_form (y := fileAt q e M) (B := M) (members_of hf.sub j (filed q e M j) rfl).ge hf.more (fun h => ?_)
    g.body).trans rfl
  rw [missing_of hf.sub j _ rfl]
  ext i
  rw [mem_dom]
  unfold fileAt
  exact ⟨fun a => by_contra fun c => absurd ((congrArg Option.isSome (if_neg c)).symm.trans a.2) (by simp),
    fun a => ⟨(mem_gone.1 a).1, by rw [if_pos a]; rfl⟩⟩

theorem round_coin (g : Gets M (postAt q e M 4) j x) :
    coin q (E e j) (echoed q e M j) x = some (tossed q e M j, postAt q e M 5 j) := by
  rw [coin_form (B := M) (members_of hf.sub j (echoed q e M j) rfl).ge hf.many
    (fun b hb => (g.body b).trans (on_pos _ hb)), if_pos (whole_of hf (echoed q e M j) rfl rfl),
    dealers_of hf.sub j (echoed q e M j) rfl, sum_congr rfl fun i hi => by rw [share_of (echoed q e M j) rfl hi]]
  rfl

theorem round_spread (g : Gets M (postAt q e M 5) j x) :
    Session.spread q (E e j) (tossed q e M j) x = some (spread q e M j, postAt q e M 6 j) := by
  have sl : slices q (E e j) (tossed q e M j) (coinAt q e M 0) = on M (sliceAt q e M j) := by
    funext i
    rw [slices, entries_eq hf, dealers_of hf.sub j (tossed q e M j) rfl, members_of hf.sub j (tossed q e M j) rfl]
    rfl
  have sh : shownOf q (E e j) (tossed q e M j) (coinAt q e M 0) = shownAt q e M j := funext fun y => by
    rw [shownOf, missing_of hf.sub j (tossed q e M j) rfl, column_of hf (tossed q e M j) rfl rfl]; rfl
  rw [spread_form (e := E e j) (B := M) (y := coinAt q e M) g.body (hf.coin _ (poly_coin hf))
    (whole_of hf (tossed q e M j) rfl rfl), sl, sh]
  rfl

theorem round_gather (hj : j ∈ M) (g : Gets M (postAt q e M 6) j x) :
    gather q (E e j) (spread q e M j) x = some (gathered q e M j, postAt q e M 7 j) := by
  unfold gather
  rw [missing_of hf.sub j (spread q e M j) rfl, if_neg hf.short, dealers_of hf.sub j (spread q e M j) rfl,
    show q.decShown (E e j).s (gone e M) _ = some (shownAt q e M) from
      (congrArg (q.decShown _ _) (funext fun b => ?_)).trans (hf.shown _ (poly_shown hf) fun _ _ c => if_neg c),
    Option.bind_some, show q.decCol (E e j).s M _ = some (sliceAt q e M · j) from
      (congrArg (q.decCol _ M) (funext fun b => ?_)).trans (hf.col _ (poly_slice hf j) fun b => hf.slice b j)]
  · rfl
  all_goals
    by_cases hb : b ∈ M
    · obtain ⟨a, ea, -⟩ := g.2 b hb
      rw [ea, on_pos _ hb]
      simp [postAt, E, on_pos _ hj, Option.filter]
    · rw [g.1 b hb, on_neg _ hb]

theorem round_show (g : Gets M (postAt q e M 7) j x) :
    «show» q (E e j) (gathered q e M j) x = some (shown q e M j, postAt q e M 8 j) := by
  rw [show_form (B := M) (y := sliceAt q e M 0) g.body (W := sliceAt q e M 0) (g := coinAt q e M 0)
    (by rw [dealers_of hf.sub j (gathered q e M j) rfl]; exact hf.col _ (poly_slice' 0) (hf.slice 0)) rfl,
    dealers_of hf.sub j (gathered q e M j) rfl]
  rfl

/-- Each round of the run: on the posts of the round before, each member takes its next state and post. -/
theorem rounds (hx : Exact q e M) (hj : j ∈ M) : ∀ k < 9, (k ≠ 0 → Gets M (postAt q e M (k - 1)) j x) →
    round q (E e j) (stateAt q e M k j) x = some (stateAt q e M (k + 1) j, postAt q e M k j)
  | 0, _, _ => rfl
  | 1, _, g => round_deal hf hj (g (by simp))
  | 2, _, g => round_state hf hx hj (g (by simp))
  | 3, _, g => round_file hf (g (by simp))
  | 4, _, g => round_echo hf (g (by simp))
  | 5, _, g => round_coin hf (g (by simp))
  | 6, _, g => round_spread hf (g (by simp))
  | 7, _, g => round_gather hf hj (g (by simp))
  | 8, _, g => round_show hf (g (by simp))

/-! ## The table of the run -/

/-- The point P_v(x) of the run. -/
def value (q : Plan p τ) (e : F → Env p τ) (M : Finset F) (v : V) (x : F) : p.Pad v := (columnAt q e M 0 x v).1
omit hf in
theorem poly_value (v : V) : Poly #(q.low (p.T (e 0).s) M) (value q e M v) :=
  have h : Poly #(q.low (p.T (e 0).s) M) fun x => columnAt q e M 0 x v :=
    (poly_through _ fun k => (point q e M k 0).1).map (LinearMap.proj (R := F) (φ := fun v => p.Pair v) v)
  h.map (LinearMap.fst F _ _)
omit hf in
theorem point_zero (i : F) : (point q e M i 0).1 = pairs q (E e i) (dealt q e M) i 0 (e i).own := by
  rw [point, sharing, nodes, through_node (mem_insert_self ..), if_pos rfl]
  rfl
theorem final_dealers : (final q e M).dealers = M := dealers_of hf.sub 0 _ rfl
theorem final_listed : (final q e M).listed = listed q e M := by
  ext h
  refine mem_dom.trans ⟨fun a => ?_, fun a => ⟨hf.sub (hf.listed.1 a), ?_⟩⟩
  · by_contra c
    have := a.2
    simp [files, if_neg c] at this
  · show (files q e M h).isSome
    rw [files, if_pos a, on_pos _ (hf.listed.1 a)]; rfl
theorem file_at {i h : F} (hi : i ∈ gone e M) (hh : h ∈ listed q e M) : (files q e M h).bind (· i) =
    some ((sealed q e M i h).1, columnAt q e M h i - pairs q (E e h) (dealt q e M) i h (sealed q e M i h).2) := by
  rw [files, if_pos hh, on_pos _ (hf.listed.1 hh), Option.bind_some, fileAt, if_pos hi]

/-- A member's own key passes on the final table, and shows its point. -/
theorem member_reads (slots : ∀ l l' : Fin (p.f (e 0).s + 1), (l.val : F) = l'.val → l = l')
    (back : q.unflat (e 0).s M (q.flat (e 0).s M (entriesAt q e M 0)) = entriesAt q e M 0)
    (hj : j ∈ M) {pad} (v : V) {ks : F → τ.K} (hk : pad (run q e M) v j 0 (ks 0) = (point q e M j 0).1 v) :
    (final q e M).Passes pad v j {0} ks ∧ (final q e M).read pad v j {0} ks = value q e M v j := by
  have d : j ∈ (final q e M).dealers := (final_dealers hf).ge hj
  have en : (final q e M).entry v j 0 = ((columnAt q e M 0 j v - (point q e M j 0).1 v).1,
      tag (coinAt q e M 0) ((point q e M j 0).1 v)) := by
    have : (fun l : Fin (p.f (e 0).s + 1) => sliceAt q e M 0 (-((l.val : F) + 1))) =
        q.flat (e 0).s M (entriesAt q e M 0) := funext fun l => sum_basis slots _ l
    refine (if_pos rfl).trans ?_
    rw [this, back]
    exact if_pos hj
  refine ⟨⟨by rw [Table.places, if_pos d], by rw [if_pos d, card_singleton], fun h hh => ?_⟩, ?_⟩
  · rw [mem_singleton.1 hh, en]
    exact congrArg (tag _) hk
  · rw [Table.read, through_singleton, en]
    exact (congrArg (fun y => y.1 + _) hk).trans (add_sub_cancel _ _)

/-- The key of a missing party at each listed helper fits, and any f + 1 of them show its point. -/
theorem missing_reads (hj : j ∈ gone e M) {pad} (v : V) {ks : F → τ.K}
    (hk : ∀ h ∈ listed q e M, pad (run q e M) v j h (ks h) = pairs q (E e h) (dealt q e M) j h (sealed q e M j h).2 v) :
    (∀ h ∈ listed q e M, tag (final q e M).coin (pad (final q e M).run v j h (ks h)) = ((final q e M).entry v j h).2) ∧
    ∀ J ⊆ listed q e M, #J = p.f (e 0).s + 1 → (final q e M).read pad v j J ks = value q e M v j := by
  have en : ∀ h ∈ listed q e M, (final q e M).entry v j h = ((columnAt q e M h j v - pad (run q e M) v j h (ks h)).1,
      tag (coinAt q e M 0) (pad (run q e M) v j h (ks h))) := fun h hh => by
    refine (if_neg fun c : h = 0 => hf.zero (hf.sub (hf.listed.1 (c ▸ hh)))).trans ?_
    simp only [file_at hf hj hh, Option.map_some, Option.getD_some, Pi.sub_apply, ← hk h hh, shownAt, if_pos hj]
    refine Prod.ext rfl ?_
    show tag _ _ - tag _ _ = tag _ _
    simp only [tag, Prod.fst_sub, Prod.snd_sub, map_sub]
    abel
  refine ⟨fun h hh => by rw [en h hh]; rfl, fun J hJ hc => ?_⟩
  rw [Table.read, through_congr (y' := fun h => (columnAt q e M h j v).1) fun h hh => by
    rw [en h (hJ hh)]; exact add_sub_cancel _ _]
  exact through_poly ((poly_column hf j v).map (LinearMap.fst F _ _)) hc.ge 0

omit hf
def lastAt : ℕ → Option Step
  | 0 => none | 1 => some .join | 2 => some .deal | 3 => some .state | 4 => some .file | 5 => some .echo | 6 => some .coin
  | 7 => some .spread | 8 => some .gather | _ => some .show
theorem last_at (k : ℕ) (i : F) : (stateAt q e M k i).last = lastAt k := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> rfl
theorem joins_at (k : ℕ) (i : F) : (stateAt q e M k i).joins = if k < 2 then fun _ => none else joins q e M := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | rfl | exact (if_neg (by omega)).symm
theorem counted_at (k : ℕ) (i : F) : (stateAt q e M k i).counted = if k < 4 then fun _ => none else on M (deal q e M) := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | rfl | exact (if_neg (by omega)).symm
theorem parts_fst (hM : M ⊆ party e) (i j : F) : ∀ w ∈ parts q (E e j) (dealt q e M) i,
    w.1 = (q.kem.encaps (q.kem.keygen (e i).seed).1 ((e j).dealCoins (run q e M) i)).1 := fun w hw => by
  unfold parts capsule at hw
  by_cases hi : i ∈ (members (E e j) (dealt q e M)).erase (E e j).me
  · rw [if_pos hi, show (dealt q e M).joins i = _ from on_pos (fun j => ((q.kem.keygen (e j).seed).1, (e j).vk))
      (members_of hM j (dealt q e M) rfl ▸ mem_of_mem_erase hi)] at hw
    cases hw; rfl
  · rw [if_neg hi] at hw; cases hw
theorem context_at : ∀ k < 9, ∀ i j : F, Session.context q (E e j) (stateAt q e M (k + 1) j) = (postAt q e M k i).1
  | 0, _, _, _ | 1, _, _, _ | 2, _, _, _ | 3, _, _, _ | 4, _, _, _ | 5, _, _, _ | 6, _, _, _ | 7, _, _, _ | 8, _, _, _ => rfl

end Refine.Seed.Witness.Absent
