import Aggregate.Alone.Proof.CoverInner
import Aggregate.Alone.Statement
import Aggregate.Circuit.Proof.Fidelity.ModBuiltReg
import Aggregate.Circuit.Proof.Fidelity.ModPinnedKind
import Aggregate.Circuit.Proof.Fidelity.ModShownInner
import Aggregate.Flat.Witness.Accepts
import Aggregate.Inner.Proof.Game.Wit
import Aggregate.Inner.Proof.GameBase.Main
import Aggregate.Inner.Witness.Pinned
open Aggregate.Alone.Cover Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.InnerGame Aggregate.Iop.Mod.Fidelity Aggregate.Iop.Mod.InnerGame Aggregate.Iop.Mod.Scheme Aggregate.Iop.Mod.TablesWitness Common Compressed

/-! # Control: the check of the inner proof can accept -/

noncomputable section
namespace Aggregate.Alone
open Classical Common Finset Aggregate.Iop Aggregate.Iop.Oracle Aggregate.Iop.Mod Aggregate.Iop.Mod.Fidelity Aggregate.Iop.Mod.Fidelity.End Aggregate.Iop.WalkGame Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Fidelity (limbs embAlg)
open Aggregate.Iop.Fidelity.Walk (Trees sites)
open Aggregate.Iop.Fidelity.Shown (System sorts cut kindOf texts foldReader base input label digest digests fill)
open Aggregate.Iop.Fidelity.PinsTie (Row ids₁)
open Aggregate.Iop.Fidelity.Ran (num e4)
open Aggregate.Iop.InnerGame (column wordOfCell)
open Aggregate.Outer (Ends)
open Aggregate.Iop.Fields (K)

/-- **The check can accept.** At each class some statement with a signer passes the tests on sizes, and some values of
the hash and some proof make the verifier accept it. All digests of trees are zero here, so this shows that the rounds,
their calls and the evaluation claims can be met, on rows that are not those of the registered keys. False statements
pass on this hash too. -/
def Accepts {β : Type} (ys : List (Shown.System β)) : Prop := Reads ys → ∀ c ∈ classes, ∃ x : Claim,
  x.Sized ∧ x.tree.x = c ∧ x.signers.Nonempty ∧ ∃ R π, Ends R (verify ys x π) True

namespace Cover
variable {β : Type} {ys : List (Shown.System β)} {c : Row}

/-! ## A table that passes -/

theorem row_of (n : ℕ) (h : n < 2 ^ 24) (f : ℕ → K) : ∃ r, ∀ i < n, wordOfCell (foldReader ys) r i = f i :=
  ⟨input ((List.range n).map f), fun i hi => by
    rw [Shown.wordOfCell_eq, Shown.input_val (by simpa using h), getD_range _ _ hi]⟩
theorem gap : ∀ j < 128, Decode.Spare.z (128 * 55 + j) = 0 := by decide +kernel

/-- The head of the run: one signer, and zero clear words. -/
abbrev one (c : Row) : Mod.InnerGame.Head := ⟨c.pins, c.tabs, {1}, 65, ids₁, 0⟩

theorem live (hc : c ∈ classes) : (one c).Ok ∧ ∃ ws, ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 24 : ℚ))
    (fun out => ∀ a ∈ out, a.Holds ((one c).on [Decode.Spare.m] 0).old.data)
    ((Mod.InnerGame.innerQ (wordOfCell (foldReader ys)) e4 ((one c).on [Decode.Spare.m] 0)).tree ws) := by
  have hp := mem_pinned hc
  obtain ⟨n1, n2, n3, -⟩ := TablesWitness.numbers hp
  obtain ⟨t1, t2, t3, t4⟩ := tables hp TablesWitness.index rfl msg
  have s : Is (Mod.pinnedInner (c.pins, c.tabs) (range 64) TablesWitness.index 65 msg) :=
    ⟨(Mod.pinned_tables _ hp _ _ _ _ t1 t2 t3).1, n1, n2, n3, rfl, rfl, rfl, rfl⟩
  have ok : (one c).Ok := ⟨hp, t1, t2, (erase_subset _ _).trans t3⟩
  have e : Scheme.word [Decode.Spare.m] = msg := by
    funext j i
    unfold Scheme.word msg
    by_cases hj : j < 65
    · rw [if_pos hj, if_pos (show j < 64 + [Decode.Spare.m].length from hj), show j - 64 = 0 by omega, sw_eq]
      rfl
    · rw [if_neg hj, if_neg (show ¬ j < 64 + [Decode.Spare.m].length from hj)]
  obtain ⟨c₀, h₀⟩ := exists_c0 (row_of (ys := ys) 358 (by norm_num)) (ok.pinned [Decode.Spare.m] 0)
  choose c₁ h₁ using fun x => row_of (ys := ys) 63 (by norm_num) fun i =>
    enc c.pins.g₀.logMsg (tab c.pins.n (if i < 55 then i else i + 1)) (cm x)
  have hcir : ((one c).on [Decode.Spare.m] 0).parts.Circuit (tab c.pins.n) := by
    have := circuit s
    rw [← e] at this
    exact this
  refine ⟨ok, fun j => if j = 0 then c₀ else c₁, inner_live _ e4 ok _ 0 _ _ h₀ (row_of 128 (by norm_num))
    (let ⟨g, hg⟩ := limbs_of Pinned.tied_limbs; fun a => ⟨_, hg a⟩) t4 (fun a k hk => ?_) (tab_ne s)
    (fun x _ a ha => ?_) hcir (by have := ring s; exact this) (by have := TablesWitness.tie s; exact this) (TablesWitness.filled s)⟩
  · by_cases h : a = 55
    · unfold tab
      split_ifs with h'
      · rw [h, gap _ (by rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm]; simpa [pow_add] using h'.2.1)]
        exact Shown.word_zero
      · rfl
    · exact on_tab s a k (hk.imp_left fun h' h'' => h' (mem_erase.2 ⟨h, h''⟩))
  · obtain ⟨i1, i2⟩ := (by decide +kernel : ∀ a ∈ ids₁, #{b ∈ ids₁ | b < a} < 63 ∧
      (if #{b ∈ ids₁ | b < a} < 55 then #{b ∈ ids₁ | b < a} else #{b ∈ ids₁ | b < a} + 1) = a) a ha
    exact (h₁ x _ i1).trans (by rw [i2]; rfl)

/-! ## Chains -/

variable (st : ℕ → Fin 224 → K) (salt : sorts.Salt) (tag : K)
/-- The values of the hash: zero on trees, and the number of the next round with a chosen stream on rounds. -/
def value : Cell sorts → sorts.Val
  | .hash _ _ _ => 0
  | .start _ => (fun _ => Fields.word 1, st 0)
  | .step k _ => (fun _ => Fields.word (num (k 0) + 1), st (num (k 0)))
/-- The chain has these rounds, the newest first. -/
inductive Made : Chain sorts → List (List (List K) × (Fin 224 → K)) → Prop
  | first (m r) : m.1.reverse = r.map Shown.fill → Made (.first ⟨salt, tag, m⟩) [(r, st 0)]
  | next {ch older} (m r) : Made ch older → m.1.reverse = r.map Shown.fill →
      Made (.next ch (fun _ => Fields.word older.length) m) ((r, st older.length) :: older)
variable {st salt tag}

theorem made : ∀ {rs}, rs ≠ [] → (∀ a older, a :: older <:+ rs → a.2 = st older.length ∧ a.1.length < 2 ^ 16 ∧
    ∀ b ∈ a.1, b.length ≤ 16) → ∃ ch, Made st salt tag ch rs
  | (r, y) :: older, _, h => by
    obtain ⟨rfl, h1, h2⟩ : y = _ ∧ _ := h _ _ List.suffix_rfl
    let m : sorts.Msg := ⟨(r.map Shown.fill).reverse, by simpa using h1, fun b hb => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hb)
      have := h2 a ha
      simp [Shown.fill]; omega⟩
    rcases eq_or_ne older [] with rfl | ne
    · exact ⟨_, .first m r (List.reverse_reverse _)⟩
    · obtain ⟨ch, hc⟩ := made ne fun a o s => h a o (s.trans (List.suffix_cons _ _))
      exact ⟨_, .next m r hc (List.reverse_reverse _)⟩

variable {ch : Chain sorts} {rs} {D : DB (Cell sorts) sorts.Val}
theorem Made.basic (h : Made st salt tag ch rs) (hl : rs.length < 2 ^ 64) : ch.start.salt = salt ∧ ch.start.tag = tag ∧
    ch.round + 1 = rs.length ∧ ch.prefixes.length = rs.length ∧
    value st ch.last = (fun _ => Fields.word rs.length, (rs.headD ([], 0)).2) := by
  induction h with
  | first => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | next m r _ _ ih =>
    rw [List.length_cons] at hl
    obtain ⟨a, b, c, d, -⟩ := ih (by omega)
    exact ⟨a, b, congrArg (· + 1) c, congrArg (· + 1) d, by
      simp only [Chain.last, value, Shown.num_word (Nat.lt_of_succ_lt hl)]; rfl⟩
theorem Made.msgs (h : Made st salt tag ch rs) : List.Forall₂ (fun (p : Chain sorts) a =>
    p.start = ch.start ∧ (lastMsg p).1.reverse = a.1.map Shown.fill) ch.prefixes rs := by
  induction h with
  | first m r e => exact .cons ⟨rfl, e⟩ .nil
  | next m r _ e ih => exact .cons ⟨rfl, e⟩ ih
theorem round_at : ∀ (ch : Chain sorts) {r}, r ≤ ch.round → ∃ p ∈ ch.prefixes.reverse[r]?, p.round = r
  | .first s, r, h => by obtain rfl := Nat.le_zero.1 h; exact ⟨_, rfl, rfl⟩
  | .next ch k m, r, h => by
    have len : ∀ ch : Chain sorts, ch.prefixes.length = ch.round + 1 := fun ch => by
      induction ch with
      | first => rfl
      | next _ _ _ ih => exact congrArg (· + 1) ih
    rw [Chain.prefixes, List.reverse_cons]
    rcases h.eq_or_lt with rfl | h
    · exact ⟨_, by rw [Option.mem_def, List.getElem?_append_right (by simp [len, Chain.round])]; simp [len, Chain.round], rfl⟩
    · obtain ⟨p, hp, e⟩ := round_at ch (Nat.le_of_lt_succ h)
      exact ⟨p, by rw [Option.mem_def, List.getElem?_append_left (by simpa [len, Chain.round] using h)]; exact hp, e⟩
theorem Made.walk (h : Made st salt tag ch rs) (hl : rs.length < 2 ^ 64)
    (hD : ∀ p ∈ ch.prefixes, D p.last = some (value st p.last)) : (Fidelity.game ys doms).Linked D ch ∧
    (Mod.InnerGame.reading (Fidelity.innerReader ys doms) (foldReader ys)).past ch (ch.vals D) ++
      [(fun _ => (lastMsg ch).1.reverse, (value st ch.last).2)] = rs.reverse.map fun a => (fun _ => a.1.map Shown.fill, a.2) := by
  induction h with
  | first m r e => exact ⟨trivial, by simp only [lastMsg, e]; rfl⟩
  | @next ch older m r h e ih =>
    have hl' : older.length < 2 ^ 64 := Nat.lt_of_succ_lt hl
    obtain ⟨a, b⟩ := ih hl' fun p hp => hD p (List.mem_cons_of_mem _ hp)
    have v := hD ch (List.mem_cons_of_mem _ Shown.Lists.mem_prefixes)
    refine ⟨⟨a, _, v, by rw [(h.basic hl').2.2.2.2]; rfl⟩, ?_⟩
    rw [((Made.next m r h e).basic hl).2.2.2.2, List.reverse_cons, List.map_append, ← b, Chain.vals, v]
    simp only [lastMsg, e]; rfl

/-- Words cut into calls of given lengths. -/
theorem split : ∀ (l : List ℕ) (w : List K), l.sum = w.length → ∃ r : List (List K), r.map List.length = l ∧ r.flatten = w
  | [], w, h => ⟨[], rfl, (List.length_eq_zero_iff.1 h.symm).symm⟩
  | a :: l, w, h => by
    rw [List.sum_cons] at h
    obtain ⟨r, e1, e2⟩ := split l (w.drop a) (by simp; omega)
    exact ⟨w.take a :: r, by simp [e1]; omega, by simp [e2]⟩
theorem splits {Y : Type} : ∀ (cuts : List (List ℕ)) (tr : List (List K × Y)), cuts.map List.sum = tr.map (·.1.length) →
    ∃ cs : List (List (List K) × Y), cs.map (fun a => (a.1.flatten, a.2)) = tr ∧ cs.map (fun a => a.1.map List.length) = cuts
  | [], [], _ => ⟨[], rfl, rfl⟩
  | l :: cuts, a :: tr, h => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    obtain ⟨r, e1, e2⟩ := split l a.1 h1
    obtain ⟨cs, f1, f2⟩ := splits cuts tr h2
    exact ⟨(r, a.2) :: cs, by simp [e2, f1], by simp [e1, f2]⟩

/-! ## Trees of zero digests -/

theorem digest_zero {w : List K} (h : ∀ a ∈ w, a = 0) (e : ℕ) : Shown.digest w e = 0 := funext fun i => by
  show w.getD (7 * e + i) 0 = 0
  rw [List.getD_eq_getElem?_getD]
  cases e : w[7 * e + i]? with
  | none => rfl
  | some a => exact h a (List.mem_of_getElem? e)
theorem entries_zero (j n : ℕ) : ∀ d ∈ (Ran.entries j (List.replicate n 0)).map (Shown.digest · 0), d = 0 := by
  have sent : ∀ l ∈ (List.range ((List.replicate n (0 : K)).length / 7)).map fun e => ((List.replicate n (0 : K)).drop (7 * e)).take 7,
      ∀ a ∈ l, a = 0 := fun l hl a ha => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hl
    exact List.eq_of_mem_replicate (List.mem_of_mem_drop (List.mem_of_mem_take ha))
  intro d hd
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hd
  refine digest_zero (fun a ha => ?_) 0
  unfold Ran.entries Paths.capOrder at hl
  dsimp only at hl
  split_ifs at hl
  · exact sent l hl a ha
  · exact sent l hl a ha
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl
    rw [List.getD_eq_getElem?_getD] at ha
    generalize hx : (_ : List (List K))[(_ : ℕ)]? = x at ha
    cases x with
    | none => cases ha
    | some l => exact sent l (List.mem_of_getElem? hx) a ha
theorem all_zero {l : List sorts.Dig} (h : ∀ d ∈ l, d = 0) {e : ℕ} (he : e < l.length) : l[e]? = some 0 := by
  rw [List.getElem?_eq_getElem he, h _ (List.getElem_mem _)]
/-- A position with those above it. -/
def above : Pos → List Pos
  | .cap r e => [.cap r e]
  | .kid p k => .kid p k :: above p
theorem above_self : ∀ p, p ∈ above p
  | .cap _ _ => List.mem_cons_self
  | .kid _ _ => List.mem_cons_self
theorem above_length : ∀ p, (above p).length = depth p + 1
  | .cap _ _ => rfl
  | .kid p _ => congrArg (· + 1) (above_length p)
theorem above_up {ts : List (WalkGame.Shape sorts)} : ∀ {p q}, q ∈ above p → locate ts p ≠ none →
    locate ts q ≠ none ∧ ∀ q' k, q = .kid q' k → q' ∈ above p
  | .cap _ _, _, h, hp => by obtain rfl := List.mem_singleton.1 h; exact ⟨hp, fun _ _ e => nomatch e⟩
  | .kid p k, q, h, hp => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨hp, fun _ _ e => by cases e; exact List.mem_cons_of_mem _ (above_self _)⟩
    · obtain ⟨⟨j, rest, i⟩, hx⟩ := Option.ne_none_iff_exists'.1 hp
      obtain ⟨a, i₀, h', -⟩ := locate_kid hx
      have := above_up h (by rw [h']; simp)
      exact ⟨this.1, fun q' k e => List.mem_cons_of_mem _ (this.2 q' k e)⟩
theorem lookup_map {A B : Type} (f : A → B) (a : A) : ∀ l : List A,
    (l.map fun b => (b, f b)).lookup a = if a ∈ l then some (f a) else none
  | [] => rfl
  | b :: l => by
    rw [List.map_cons, List.lookup_cons, lookup_map f a l]
    by_cases h : a = b
    · simp [h]
    · simp [h, beq_false_of_ne h]

/-! ## Runs of the verifier -/

variable {C V α γ : Type} {R : DB C V}
theorem ends_bind' {p : _root_.Common.Prog C (fun _ => V) α} {f : α → _root_.Common.Prog C (fun _ => V) γ} {a b} (h : Ends R p a) (h' : Ends R (f a) b) :
    Ends R (p.bind f) b := by
  induction p with
  | ret _ => obtain rfl := h; exact h'
  | draw μ k ih => exact let ⟨x, hx⟩ := h; ⟨x, ih x hx⟩
  | ask c k ih => exact let ⟨v, hv, hx⟩ := h; ⟨v, hv, ih v hx⟩
theorem ends_each' {a : α} : ∀ {n : ℕ} {f : Fin n → _root_.Common.Prog C (fun _ => V) α}, (∀ i, Ends R (f i) a) → Ends R (_root_.Common.each n f) fun _ => a
  | 0, _, _ => funext fun i => i.elim0
  | _ + 1, _, h => ends_bind' (h 0) (ends_bind' (ends_each' fun i => h i.succ) (funext fun i => by cases i using Fin.cases <;> rfl))
theorem ends_commit' (T : Built.Tree) : ∀ rest i, Ends (fun a => some (value st a)) (commit T rest i) (List.replicate 7 0)
  | [], _ => ⟨0, rfl, rfl⟩
  | _ :: rest, _ => ends_bind' (ends_each' fun _ => ends_commit' T rest _) ⟨0, rfl, rfl⟩
theorem ends_record (g : Cell sorts → sorts.Val) : ∀ cs, ∃ D, Ends (fun a => some (g a)) (record cs) D ∧ ∀ a ∈ cs, D a = some (g a)
  | [] => ⟨_, rfl, fun _ h => nomatch h⟩
  | a :: cs => by
    obtain ⟨D, h1, h2⟩ := ends_record g cs
    refine ⟨D.put a (g a), ⟨_, rfl, ends_bind' (f := fun D => .ret (DB.put D a (g a))) h1 rfl⟩, fun b hb => ?_⟩
    rcases eq_or_ne b a with rfl | ne
    · exact Function.update_self ..
    · exact (Function.update_of_ne ne ..).trans (h2 b ((List.mem_cons.1 hb).resolve_left ne))

theorem numbers : ∀ c ∈ classes, let k := kind c; let o := outline c.pins (firstBoundary (bare c).old)
    let D := c.c.sched
    k.len = k.atCap + 896 ∧ (∀ a ∈ widths k.len k.steps, a + 1 < 2 ^ 16) ∧ (widths k.len k.steps).head? = some k.len ∧
    (widths k.len k.steps).length = innerRounds (bare c).old ∧ (widths k.len k.steps).length ≤ 911 ∧
    (sites 0 k.len k.steps).map (fun x => (x.2.1, x.2.2.2)) = (o.drop 2).map (fun t => (t.1, 7 * 2 ^ t.2.1)) ∧
    o.length = 6 ∧ (∀ t ∈ o, t.2.2.length ≤ 32) ∧ (o.getD 1 default).2.1 = 7 ∧ 8 ≤ c.pins.n ∧ np c.pins.n % 2 = 0 ∧
    c.pins.t + (2 * D.g0.queries + (2 * D.a.queries + (2 * D.g1.queries + (2 * D.b.queries + 0)))) ≤ 2000 ∧
    (Fidelity.sizes (bare c)).map (·.2.2) = [218 + np c.pins.n, #ids₁, #(bare c).M.ids₂, #(bare c).M.ids₃, 4 * 2 ^ D.a.fold,
      4 * 2 ^ D.b.fold] ∧ ∀ t ∈ Fidelity.sizes (bare c), t.2.2 < 2 ^ 24 := by
  decide +kernel

/-! ## The transcript -/

/-- Message 0 beside the commitment: 65 slots in use, and zero words. -/
def run : Ran.Run := ⟨65, List.replicate 10272 0, List.replicate 4 0, fun _ => List.replicate 896 0,
  ⟨[], [], [], [], [], 0, 0, false, false, []⟩, [], ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
/-- The bitmap with index 1 alone. -/
def bits (n : ℕ) : List K := Fields.word 2 :: List.replicate (2 ^ n / 64 - 1) 0
theorem num_zero : num 0 = 0 := Shown.word_zero ▸ Shown.num_word (n := 0) (by norm_num)
theorem getD_zero (n i : ℕ) : (List.replicate n (0 : K)).getD i 0 = 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
theorem head_one (h : 8 ≤ c.pins.n) : head (cls c) (bits c.pins.n) 65 run.clear = one c := by
  have p : 2 ^ 8 ≤ 2 ^ c.pins.n := Nat.pow_le_pow_right two_pos h
  have e : (cls c).indices (bits c.pins.n) = {1} := by
    ext i
    rw [Ran.Class.indices, mem_filter, mem_range, mem_singleton]
    refine ⟨fun ⟨_, h⟩ => ?_, fun h => by
      subst h; exact ⟨by show 1 < 2 ^ c.pins.n; omega, by simp [bits, Shown.num_word (n := 2) (by norm_num)]; decide⟩⟩
    cases e : i / 64 with
    | zero =>
      rw [e, bits, List.getD_cons_zero, Shown.num_word (by norm_num), show 2 = 2 ^ 1 from rfl, Nat.testBit_two_pow] at h
      have := of_decide_eq_true h
      omega
    | succ k => rw [e, bits, List.getD_cons_succ, getD_zero, num_zero] at h; simp at h
  rw [head, e, show (fun a => BitVec.ofNat 64 (num (run.clear.getD a 0))) = 0 from funext fun a => by
    rw [run, getD_zero, num_zero]; rfl]
  rfl

/-- A row cut or filled to `n` words. -/
def norm (n : ℕ) (r : sorts.Ws) : sorts.Ws := input ((List.range n).map (r.1.getD · 0))

set_option maxHeartbeats 400000 in
theorem passes (h : Reads ys) (hc : c ∈ classes) {x : Claim} (h1 : x.tree.x = c) (h2 : x.signers = {1})
    (h3 : x.messages = [Decode.Spare.m]) (h4 : x.words = 0) : ∃ st π, (inputs ys x π).length ≤ 2 ^ 20 ∧
    ∀ D, (∀ a ∈ inputs ys x π, D a = some (value st a)) → Passes ys x π (List.replicate (7 * 2 ^ c.pins.capLog) 0) D := by
  obtain ⟨ok, ws, hd⟩ := live (ys := ys) hc
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := numbers c hc
  have hh := head_one n10
  have p8 : 2 ^ 8 ≤ 2 ^ c.pins.n := Nat.pow_le_pow_right two_pos n10
  set k := kind c with hk
  set Z := (one c).on [Decode.Spare.m] 0 with hZ
  set b := (Fidelity.innerReader ys doms).labels
  set ts := Mod.InnerGame.trees b Z with hts
  have szs : Fidelity.sizes (bare c) = ts.map fun t => (t.capLog, t.steps, t.rowLen) := Fidelity.sizes_eq b (bare c)
  have out : ts.map (fun t => (t.round, t.capLog, t.steps)) = _ := (Mod.InnerGame.outline_eq b Z).trans (by
    rw [hZ, ← hh, first_bare])
  change _ = outline c.pins _ at out
  rw [← out] at n6 n7 n8 n9
  let len (j : ℕ) : ℕ := ((Fidelity.sizes (bare c)).map (·.2.2)).getD j 0
  have lenT : ∀ j t, ts[j]? = some t → len j = t.rowLen ∧ t.rowLen < 2 ^ 24 := fun j t ht =>
    ⟨by simp [len, szs, List.getD_eq_getElem?_getD, ht], n14 _ (szs ▸ List.mem_map_of_mem (List.mem_of_getElem? ht))⟩
  have l24 : ∀ j, len j < 2 ^ 24 := fun j => by
    cases e : ts[j]? with
    | none => simp [len, szs, List.getD_eq_getElem?_getD, e]
    | some t => exact (lenT j t e).1 ▸ (lenT j t e).2
  have has : Has c Z := hZ ▸ hh ▸ has_head (x := c) _ _ _ _ 0
  obtain ⟨ag, -, -, ⟨-, hn, -⟩, -⟩ := agree_all hc ⟨0, 0, 4⟩ Z rfl has
  have hnm : ∀ j r i, i < len j → wordOfCell (foldReader ys) (norm (len j) r) i = wordOfCell (foldReader ys) r i :=
    fun j r i hi => by
      rw [Shown.wordOfCell_eq, Shown.wordOfCell_eq, norm, Shown.input_val (by simpa using l24 j), getD_range _ _ hi]
  have ln : ∀ j, len j = [218 + np c.pins.n, #ids₁, #(bare c).M.ids₂, #(bare c).M.ids₃, 4 * 2 ^ c.c.sched.a.fold,
      4 * 2 ^ c.c.sched.b.fold].getD j 0 := fun j => congrArg (List.getD · j 0) n13
  have cov := leaf Pinned.tied_limbs hnm (ok.tables [Decode.Spare.m] 0).1 ag ⟨ln 0, n11⟩ fun a cs o =>
    opening Pinned.tied_limbs hnm ((schedule_all hc Z has rfl).2 _ limbs fun _ _ => rfl) ⟨ln 1, ln 2, ln 3, ln 4, ln 5⟩ o a cs
  rw [← hn] at cov
  let com : List K := Fields.word x.keys.length :: List.replicate (7 * 2 ^ c.pins.capLog) 0
  let w := k.cls.first com (bits c.pins.n) (List.replicate 7 0) run ++ run.cap 1
  have hbm : (bits c.pins.n).length = 2 ^ c.pins.n / 64 := by simp only [bits, List.length_cons, List.length_replicate]; omega
  have hcom : com.length = 1 + 7 * 2 ^ c.pins.capLog := by simp only [com, List.length_cons, List.length_replicate]; omega
  have hw : w.length = k.len := by
    simp only [w, Ran.Class.first, List.length_append, List.length_map, hcom, hbm, n1, List.length_replicate,
      List.length_singleton, run, Shown.Kind.atCap, Shown.Kind.atClear, Shown.Kind.atS, Shown.Kind.coms,
      Shown.Kind.bms]
    rfl
  obtain ⟨tr, z, ws', o, L, P⟩ := play (ss := k.steps) cov 2 ws w (by rw [hw]; exact steps_sound c hc)
    (Mod.InnerGame.inner_shape sorts _ _ e4 b _ _ 0 ok).1 (inner_within _ e4 b (ok.pinned _ 0)) hd
  obtain ⟨-, good, sz, first, caps, few, takes⟩ := P
  rw [hw] at sz caps few takes
  obtain ⟨r₀, e₀, s₀⟩ := Shown.started_ok limbs 0 0 (List.replicate k.atCap 0) (List.replicate (k.len - k.atCap) 0)
    (by rw [List.length_replicate]; omega)
  have l₀ := congrArg List.length s₀
  rw [List.length_append, List.length_replicate, List.length_replicate, show k.atCap + (k.len - k.atCap) = k.len by omega] at l₀
  obtain ⟨dr, d1, d2, d3⟩ := dry_rounds k.steps r₀ (fun e => by
    rw [e] at l₀; exact (Nat.succ_ne_zero _ (l₀.trans n1).symm).elim) (by rw [l₀]; exact steps_sound c hc)
  rw [e₀, List.append_nil] at d1
  rw [l₀] at d2
  have cuts : k.cuts = dr.reverse.map fun r => r.reverse.map List.length := by rw [← d1]; rfl
  obtain ⟨cs, c1, c2⟩ := splits k.cuts tr (by
    rw [sz, ← d2, cuts, List.map_map]
    exact List.map_congr_left fun r _ => by simp [List.length_flatten, List.sum_reverse])
  have lcs : cs.length = (widths k.len k.steps).length := by rw [← sz, ← c1]; simp
  let st (i : ℕ) := (cs.getD i ([], 0)).2
  obtain ⟨ch, M⟩ := made (st := st) (salt := x.tree.salt) (tag := Fields.word k.cls.tag) (rs := cs.reverse)
    (fun e => by rw [List.reverse_eq_nil_iff.1 e] at lcs; rw [List.length_eq_zero_iff.1 lcs.symm] at n3; cases n3)
    fun a older hs => by
      obtain ⟨t, e⟩ := List.reverse_prefix.2 hs
      rw [List.reverse_reverse, List.reverse_cons] at e
      have m : a.1.map List.length ∈ k.cuts := c2 ▸ List.mem_map_of_mem (e ▸ by simp)
      obtain ⟨r, hr, er⟩ := List.mem_map.1 (cuts ▸ m)
      obtain ⟨f1, f2⟩ := d3 r (List.mem_reverse.1 hr)
      have := n2 _ (d2 ▸ List.mem_map_of_mem hr)
      have l := congrArg List.length er
      refine ⟨by simp [st, ← e, List.getD_eq_getElem?_getD], by simp at l; omega, fun b hb => ?_⟩
      obtain ⟨b', hb', e'⟩ := List.mem_map.1 (er ▸ List.mem_map_of_mem (f := List.length) hb)
      exact e' ▸ f1 b' (List.mem_reverse.1 hb')
  have l64 : cs.reverse.length < 2 ^ 64 := by rw [List.length_reverse]; omega
  obtain ⟨b1, b2, b3, b4, -⟩ := M.basic l64
  rw [List.length_reverse] at b3 b4
  have msgs := List.forall₂_reverse_iff.2 M.msgs
  rw [List.reverse_reverse] at msgs
  have at' : ∀ r < cs.length, ∃ p ∈ ch.prefixes, p.round = r ∧ p.start = ch.start ∧
      k.words r (lastMsg p) = (tr.map Prod.fst ++ [z]).getD r [] := fun r hr => by
    obtain ⟨p, hp, e⟩ := round_at ch (r := r) (by omega)
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hp
    obtain ⟨f1, f2⟩ := (List.forall₂_iff_get.1 msgs).2 r lt hr
    refine ⟨_, List.mem_reverse.1 (List.getElem_mem _), e, f1, ?_⟩
    rw [Shown.Kind.words, show (lastMsg ch.prefixes.reverse[r]).1.reverse = cs[r].1.map Shown.fill from f2, ← c2,
      ← List.map_drop, List.drop_eq_getElem_cons hr, List.map_cons, Shown.unfill_filled, ← c1, List.map_map,
      List.getD_append _ _ _ _ (by simpa using hr), List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_map]
    rfl
  have pos : 0 < cs.length := by omega
  have msg0 : k.words 0 ch.start.msg = w := by
    obtain ⟨p, -, e1, e2, e3⟩ := at' 0 pos
    obtain ⟨s, rfl⟩ : ∃ s, p = .first s := by cases p; exacts [⟨_, rfl⟩, nomatch e1]
    obtain rfl : s = ch.start := e2
    rw [show k.words 0 ch.start.msg = _ from e3]
    obtain _ | ⟨a, tr⟩ := tr
    · rw [← sz] at n3; cases n3
    · rw [← sz] at n3
      exact (first.eq_of_length (hw.trans (Option.some.inj n3).symm)).symm
  have t1 : ∃ t, ts[1]? = some t ∧ t.capLog = 7 := ⟨_, rfl, n9⟩
  have Pa := Fidelity.parsed (k := k) b2 msg0 (show 65 < 2 ^ (c.pins.n + 1) by rw [pow_succ]; omega) (show 65 < _ by norm_num) hbm
    List.length_replicate hcom List.length_replicate List.length_replicate
    ⟨_, rfl, List.length_replicate.trans (congrArg (7 * 2 ^ ·) n9.symm)⟩
  have hkind : kindOf ys ch.start = some k := by
    obtain ⟨y, hy, ey⟩ := h.2 c hc
    cases e : kindOf ys ch.start with
    | none => exact absurd (decide_eq_true Pa.admits) (List.find?_eq_none.1 e _ (List.mem_map.2 ⟨y, hy, ey⟩))
    | some k' =>
      obtain ⟨a, y', hy', rfl⟩ := Shown.kindOf_mem e
      obtain ⟨c', hc', e'⟩ := h.1 y' hy'
      rw [e'] at a ⊢
      rw [apart_all hc' hc (before_call hc' a) (before_call hc Pa.admits)]
  have hhead : headAt k ch.start = one c := Pa.head.trans hh
  have hH : (Fidelity.innerReader ys doms).head ch.start = some (one c) := by rw [Fidelity.head_eq hkind, hhead]
  set rd := Mod.InnerGame.reading (Fidelity.innerReader ys doms) (foldReader ys) with hrd
  have htrees : rd.trees ch.start = ts := by simp only [hrd, Mod.InnerGame.reading, hH, Option.elim_some]; rfl
  have hadm : rd.admits ch.start := by simp [hrd, Mod.InnerGame.reading, hH]
  have spr : Shown.Spread ts (innerRounds Z.old) := KeyTable.spread _ _
  have rds : innerRounds Z.old = cs.length := by rw [lcs, n4, hZ, ← hh]; exact rounds_bare c _ _ _ _
  have shp : ∀ p, (Fidelity.game ys doms).shape ch.start p = shapeAt 7 ts p := fun p => (if_pos hadm).trans (htrees ▸ rfl)
  have sl : (sites 0 k.len k.steps).length = 4 := by
    have := congrArg List.length n6
    simp only [List.length_map, List.length_drop] at this n7; omega
  have loc : ∀ a ∈ L, ∃ p, locate ts p = some (a.1, [], a.2) := fun a ha => by
    obtain ⟨f1, f2⟩ := few.2 a ha
    have lt : a.1 < ts.length := by rw [List.length_map] at n7; omega
    rw [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map] at f1
    exact (inner_located b (ok.pinned _ 0) (List.getElem?_eq_getElem lt) _ f1).exists
  have : Nonempty Pos := ⟨.cap 0 0⟩
  choose! place hplace using loc
  let val (p : Pos) : sorts.Ws := match locate ts p with
    | some (j, [], i) => norm (len j) (ws' j i)
    | some (_, a :: _, _) => input (List.replicate (7 * 2 ^ a) 0)
    | none => default
  let Ps := L.flatMap fun a => above (place a)
  have up : ∀ p ∈ Ps, locate ts p ≠ none ∧ ∀ q j, p = .kid q j → q ∈ Ps := fun p hp => by
    obtain ⟨a, ha, hp⟩ := List.mem_flatMap.1 hp
    have := above_up (ts := ts) hp (by rw [hplace a ha]; simp)
    exact ⟨this.1, fun q j e => List.mem_flatMap.2 ⟨a, ha, this.2 q j e⟩⟩
  have look : ∀ p, (Ps.map fun q => (q, val q)).lookup p = if p ∈ Ps then some (val p) else none := fun p => by
    convert lookup_map val p Ps
  let opened (p : Pos) := (Ps.map fun q => (q, val q)).lookup p
  have tx : texts x.messages = [⟨Decode.Spare.m, by decide +kernel⟩] := by
    rw [h3, texts, List.filterMap_cons, dif_pos (by decide +kernel)]; rfl
  refine ⟨st, ⟨ch, Ps.map fun q => (q, val q)⟩, ?_, fun D hD => ?_⟩
  · have : Ps.length ≤ 33 * L.length := by
      rw [List.length_flatMap, mul_comm]
      refine (List.sum_le_card_nsmul _ 33 fun n hn => ?_).trans (by simp)
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
      obtain ⟨t, ht, -, pre, e1, e2, -⟩ := locate_tree (hplace a ha)
      have := n8 _ (List.mem_map_of_mem (List.mem_of_getElem? ht))
      rw [show (t.round, t.capLog, t.steps).2.2 = pre from e1.trans (List.append_nil _)] at this
      rw [above_length]; omega
    have f : L.length ≤ 2000 := few.1.trans n12
    refine le_trans (le_of_eq (List.length_append ..)) ((Nat.add_le_add_left (Nat.succ_le_succ (List.length_filterMap_le ..)) _).trans ?_)
    simp only [List.length_map]; omega
  have hD' : ∀ p ∈ ch.prefixes, D p.last = some (value st p.last) := fun p hp =>
    hD _ (List.mem_append_left _ (List.mem_map_of_mem hp))
  obtain ⟨lnk, past⟩ := M.walk (ys := ys) l64 hD'
  rw [List.reverse_reverse] at past
  have ptr : (Fidelity.game ys doms).msgPtrs ch.start = [0] := by
    show [(Fidelity.innerReader ys doms).dg ch.start] = _
    simp only [Fidelity.innerReader, Shown.innerReader, hkind, Option.elim_some, Pa.dgAt]
    exact congrArg (fun a => [a]) (digest_zero (fun _ => List.eq_of_mem_replicate) 0)
  unfold Passes
  dsimp only
  rw [h1]
  refine ⟨b1, hkind, Pa.comAt, by rw [hhead, h2], fun i => by rw [hhead, h4]; rfl, ?_, lnk, ⟨hadm, ?_⟩, ⟨by rw [ptr]; rfl,
    fun i ρ e => ?_⟩, fun p r e => ?_, _, hD' _ Shown.Lists.mem_prefixes, fun _ => [z], o, ?_⟩
  · rw [Cut, ← c2, List.forall₂_map_right_iff]
    refine msgs.imp fun p a e => ?_
    rw [e.2]
    refine ⟨by simp, congrArg _ ?_⟩
    induction a.1 with
    | nil => rfl
    | cons b r ih => simp only [List.map_cons, List.zipWith_cons_cons, ih, Shown.fill, List.take_left']
  · simp only [hrd, Mod.InnerGame.reading, hH, Option.elim_some]
    exact (show ch.round < cs.length by omega).trans_eq rds.symm
  · obtain _ | i := i
    · obtain rfl := Option.some.inj e
      refine ⟨⟨by rw [tx]; rfl, ?_, fun _ => ?_⟩, 0, hD _ (List.mem_append_right _ List.mem_cons_self), by rw [ptr]; rfl⟩
      · refine le_of_le_of_eq ?_ (if_pos hadm).symm
        simp only [hrd, Mod.InnerGame.reading, hH, Option.elim_some, tx, List.length_singleton]; omega
      · show _ = rd.weight ch.start
        simp only [hrd, Mod.InnerGame.reading, hH, Option.elim_some, tx]; rfl
    · cases e
  · replace e := (look p).symm.trans e
    split_ifs at e with hp
    obtain rfl := Option.some.inj e
    obtain ⟨⟨j, rest, i⟩, hl⟩ := Option.ne_none_iff_exists'.1 (up p hp).1
    obtain ⟨t, ht, -, pre, e1, -⟩ := locate_tree hl
    have a2 : ∀ a ∈ t.steps, a ≤ 2 := spr.2 t (List.mem_of_getElem? ht)
    obtain ⟨lab, hs⟩ : ∃ lab, shapeAt 7 ts p = some (lab, (val p).1.length) := by
      simp only [shapeAt, val, hl, Option.bind_some, ht, Option.map_some]
      cases rest with
      | nil => exact ⟨_, by dsimp only; rw [Cover.norm, Shown.input_val (by simpa using l24 j), List.length_map, List.length_range,
          (lenT j t ht).1]⟩
      | cons a _ =>
        have := Nat.pow_le_pow_right two_pos (a2 a (by simp [e1]))
        exact ⟨_, by dsimp only; rw [Shown.input_val (by rw [List.length_replicate]; omega), List.length_replicate]⟩
    refine ⟨0, ⟨lab, 0, (shp p).trans hs, hD _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_filterMap.2
      ⟨_, List.mem_map_of_mem hp, by rw [shp, hs]; rfl⟩))), rfl⟩, ?_⟩
    cases p with
    | kid q j' =>
      obtain ⟨a, i₀, hq, hj, -⟩ := locate_kid hl
      obtain ⟨t', ht', -, pre', e1', -⟩ := locate_tree hq
      have := Nat.pow_le_pow_right two_pos (spr.2 t' (List.mem_of_getElem? ht') a (by simp [e1']))
      refine ⟨val q, (look q).trans (if_pos ((up _ hp).2 q j' rfl)), ?_⟩
      show ((digests (val q).1).take 4)[j']? = _
      simp only [val, hq]
      rw [Shown.input_val (by rw [List.length_replicate]; omega), List.getElem?_take_of_lt (by omega)]
      refine all_zero (fun d hd => ?_) (by simpa [digests] using hj)
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hd
      exact digest_zero (fun _ => List.eq_of_mem_replicate) _
    | cap r e' =>
      obtain ⟨t', ht', rfl, g1, g2, -⟩ := locate_cap hl
      have lt : t'.round < cs.length ∧ (2 ≤ j → 0 < t'.round) ∧ (j < 2 → t'.round = 0) := by
        rcases j with _ | _ | j
        · obtain rfl := Option.some.inj ht'; exact ⟨pos, by omega, fun _ => rfl⟩
        · obtain rfl := Option.some.inj ht'; exact ⟨pos, by omega, fun _ => rfl⟩
        · have := spr.later ht' (by omega); exact ⟨by omega, fun _ => this.2.1, by omega⟩
      obtain ⟨q, hq, q1, q2, q3⟩ := at' _ lt.1
      refine ⟨q, hq, q1, ?_⟩
      show (if rd.admits q.start then List.take (WalkGame.entries (rd.trees q.start) q.round)
        ((Fidelity.innerReader ys doms).caps q.start q.round (lastMsg q)) else [])[_]? = _
      have := spr.entries_le ht'
      rw [q2, if_pos hadm, htrees, q1, List.getElem?_take_of_lt (by omega)]
      simp only [Fidelity.innerReader, Shown.innerReader, hkind, Option.elim_some]
      rcases lt_or_ge j 2 with hj | hj
      · rw [if_pos (lt.2.2 hj), q3, lt.2.2 hj, ← (show k.words 0 ch.start.msg = (tr.map Prod.fst ++ [z]).getD 0 [] by
          obtain ⟨p, -, e1, e2, e3⟩ := at' 0 pos
          obtain ⟨s, rfl⟩ : ∃ s, p = .first s := by cases p; exacts [⟨_, rfl⟩, nomatch e1]
          obtain rfl : s = ch.start := e2
          exact e3), Pa.cap0, Pa.cap1]
        refine all_zero (fun d hd => (List.mem_append.1 hd).elim (fun hd => ?_) (entries_zero 1 896 d)) ?_
        · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hd
          exact digest_zero (fun _ => List.eq_of_mem_replicate) _
        · rw [List.length_append, List.length_map, Shown.length_entries]
          simp only [digests, com, run, List.length_map, List.length_range, List.drop_one, List.tail_cons, List.length_replicate]
          rcases j with _ | _ | j
          · obtain rfl := Option.some.inj ht'; change e' < 0 + 2 ^ c.pins.capLog at g2; omega
          · obtain ⟨t, a1, a2⟩ := t1
            obtain rfl : t = t' := Option.some.inj (a1.symm.trans ht')
            rw [a2, show t.first = 2 ^ c.pins.capLog from (Option.some.inj ht') ▸ rfl] at g2; omega
          · omega
      · obtain ⟨f0, f1, -⟩ := spr.later ht' hj
        have mem : ∀ y ∈ (sites 0 k.len k.steps).map (fun x => (x.2.1, x.2.2.2)), y.1 = t'.round → y.2 = 7 * 2 ^ t'.capLog := by
          rw [n6, ← List.map_drop, List.map_map]
          intro y hy ey
          obtain ⟨t₂, m₂, rfl⟩ := List.mem_map.1 hy
          obtain ⟨⟨t₀, t₁, rest, ets, -, -, -, -, -, nd⟩, -⟩ := spr
          rw [ets] at m₂ ht'
          obtain ⟨j, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
          rw [List.inj_on_of_nodup_map nd m₂ (List.mem_of_getElem? ht') ey]; rfl
        rw [if_neg f1.ne', q3]
        cases hf : (sites 0 k.len k.steps).find? fun y => y.2.1 = t'.round with
        | none =>
          have ss := steps_sites hc (bits c.pins.n) 65 run.clear [Decode.Spare.m] b
          rw [hh] at ss
          obtain ⟨y, hy, ey⟩ := List.mem_map.1 (ss.symm.subst (motive := ((j, t'.round) ∈ ·))
            (Shown.mem_later.2 ⟨hj, t', ht', rfl⟩))
          exact absurd (by simpa using congrArg Prod.snd ey) (List.find?_eq_none.1 hf y hy)
        | some y =>
          have hy := List.mem_of_find?_eq_some hf
          have ey : y.2.1 = t'.round := by simpa using List.find?_some hf
          rw [Option.map_some, Option.getD_some, ← ey, Shown.cut, caps y hy]
          refine all_zero (entries_zero _ _) ?_
          rw [List.length_map, Shown.length_entries, List.length_replicate, mem _ (List.mem_map_of_mem hy) ey]; omega
  · have tk := Shown.reread_takes (c1 ▸ takes ⟨Shown.rowsOf ts opened, fun j i => ∃ p,
      locate ts p = some (j, [], i) ∧ opened p ≠ none, fun _ => []⟩ fun a ha => by
        have m : place a ∈ Ps := List.mem_flatMap.2 ⟨a, ha, above_self _⟩
        exact ⟨⟨_, hplace a ha, by simp [opened, look, m]⟩, Shown.rowsOf_eq (hplace a ha) ((look _).trans (by
          rw [if_pos m]; simp only [val, hplace a ha]))⟩)
    rw [c2, Shown.TakesC, List.map_map] at tk
    have eq : rd.q ch.start (texts x.messages) = Shown.reread (Walk.readQ
        (Mod.InnerGame.innerQ (wordOfCell (foldReader ys)) e4 Z) k.steps k.len) k.cuts := by
      simp only [hrd, Mod.InnerGame.reading, Fidelity.innerReader, hkind, Option.elim_some, hhead, tx]; rfl
    have er : rd.rows ch.start (fun p => {a | opened p = some a}) = Shown.rowsOf ts opened := by rw [← htrees]; rfl
    refine ⟨?_, fun h' hh' a ha => ?_, ?_⟩
    · show FlatQ.ends _ (FlatQ.walk _ (rd.past ch _ ++ [(fun _ => _, _)]) (rd.q ch.start _)) _ = _
      erw [eq, er, past]; exact tk.1
    · obtain rfl : one c = h' := Option.some.inj (hH.symm.trans hh')
      exact good a ha
    · show ∀ a ∈ FlatQ.places _ (rd.past ch _ ++ [(fun _ => _, _)]) _ (rd.q ch.start _), ∃ p, locate (rd.trees ch.start) p = _ ∧ _
      erw [eq, er, past, htrees]; exact tk.2

end Cover

open Aggregate.Alone.Cover in
theorem accepts {β : Type} (ys : List (Shown.System β)) : Accepts ys := fun h c hc => by
  obtain ⟨y, y1, ⟨i, hi⟩, y3, y4⟩ := Flat.accepts.1
  have hk := y4 _ (List.getElem_mem (mem_range.1 (y3 hi)))
  generalize y.keys[i]'_ = pk at hk
  obtain ⟨n, hn, hx⟩ : ∃ n ≤ 4096, (⟨List.replicate n pk, [], [], 0, {1}, [Decode.Spare.m], 0⟩ : Claim).tree.x = c := by
    rcases mem_classes hc with rfl | rfl | rfl
    exacts [⟨2, by omega, by rw [Claim.tree, List.length_replicate]; rfl⟩,
      ⟨257, by omega, by rw [Claim.tree, List.length_replicate]; rfl⟩,
      ⟨1025, by omega, by rw [Claim.tree, List.length_replicate]; rfl⟩]
  obtain ⟨st, π, h1, h2⟩ := Alone.Cover.passes h hc hx rfl rfl rfl
  have sz : Claim.Sized ⟨List.replicate n pk, [], [], 0, {1}, [Decode.Spare.m], 0⟩ :=
    ⟨by simpa using hn, fun m hm => List.mem_singleton.1 hm ▸ by decide +kernel, fun _ e => List.eq_of_mem_replicate e ▸ hk⟩
  obtain ⟨D, d1, d2⟩ := ends_record (Alone.Cover.value st) (inputs ys _ π)
  refine ⟨_, sz, hx, singleton_nonempty 1, fun a => some (Alone.Cover.value st a), π, ?_⟩
  rw [verify, if_pos ⟨sz, h1⟩]
  refine ends_bind' (ends_bind' (ends_each' fun _ => ends_commit' _ _ _) rfl) (ends_bind' d1 (eq_true ?_))
  beta_reduce
  rw [List.ofFn_const, List.flatten_replicate_replicate, hx, mul_comm]
  exact h2 D d2

end Aggregate.Alone
