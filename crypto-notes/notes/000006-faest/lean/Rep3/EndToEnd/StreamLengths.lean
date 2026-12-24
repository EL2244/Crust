import Rep3.Spec.StreamLengths
import Rep3.EndToEnd.Paced
import Rep3.EndToEnd.Oracle
import Rep3.EndToEnd.ListingChecks
import Rep3.Protocol.Elements
import Rep3.Circuit.Tight
import Rep3.Circuit.All
/-! The theorems of `Rep3/Spec/StreamLengths.lean`. -/
namespace Faest.Rep3.Three
open List (range)
namespace Spend

/-- At least what an instruction reads from any stream, after the unchecked products `ps`. -/
def price (ps : List Product) : Instr → Nat
  | .coin _ => 1
  | .mask _ F => F.size
  | .layer l => packedSize l + (packedSize l / 16 + 2176)
  | .check => packedSize ps / 64 + 580000
  | .opening x => x.length / 16 + 2304
  | .give x => (((x 0).getD []).length + ((x 1).getD []).length + ((x 2).getD []).length) / 16 + 2304

def pend (ps : List Product) : Instr → List Product | .check => [] | i => ps ++ i.products

def spend : List Product → List Instr → Nat
  | _, [] => 0
  | ps, i :: rest => price ps i + spend (pend ps i) rest

theorem read_append (a b j) : bitsRead (a ++ b) j = bitsRead a j + bitsRead b j := by simp [bitsRead]
theorem packed_append (a b) : packedSize (a ++ b) = packedSize a + packedSize b := by simp [packedSize]

theorem packed_filter (q : Product → Bool) (ps : List Product) : packedSize (ps.filter q) ≤ packedSize ps := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih => rw [List.filter_cons]; split <;> simp only [packedSize, List.map_cons, List.sum_cons] at ih ⊢ <;> omega

theorem toss_le (p : Plan) (s j) : (Op.toss p s).reads j ≤ 136 * p.tossed s + 2304 := by
  simp only [Op.reads, Op.need, Op.shows, Option.elim, keySize]; omega

theorem check_le (p : Plan) (ps j) : bitsRead (p.ops ps) j ≤ 136 * p.elements + 2304 * (p.folds.length + 2) := by
  have mid (n : Nat) : bitsRead ((range n).flatMap fun s => [.reshare p s, .toss p (s + 1)]) j + 136 * p.tossed 0 ≤
      136 * (((range (n + 1)).map p.tossed).sum + ((range n).map fun s => (p.slots s).length).sum) + 2304 * n := by
    induction n with
    | zero => simp [bitsRead]
    | succ n ih =>
      have := toss_le p (n + 1) j
      rw [List.range_succ (n := n + 1), List.range_succ (n := n), List.flatMap_append, read_append, ← List.range_succ]
      simp only [List.range_succ (n := n), List.map_append, List.sum_append, List.map, List.sum_cons, List.sum_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, bitsRead] at ih ⊢
      have : (Op.reshare p n).reads j = 128 * (p.slots n).length := rfl
      omega
  have := mid p.folds.length
  have := toss_le p 0 j
  have := toss_le p (p.folds.length + 1) j
  have : (Op.reshare p p.folds.length).reads j = 128 * (p.slots p.folds.length).length := rfl
  have : (Op.parts p).reads j = 128 * (2 * p.length) := rfl
  have : (Op.load ps).reads j = 0 := rfl
  have : (Op.verify p).reads j = 0 := rfl
  simp only [Plan.ops, read_append, Plan.elements, List.range_succ (n := p.folds.length + 1), List.range_succ (n := p.folds.length),
    List.map_append, List.sum_append] at *
  simp only [bitsRead, List.map, List.sum_cons, List.sum_nil] at *
  omega

theorem ops_le (before i j) : bitsRead (recordedSettings.ops before i) j ≤ price (unchecked before) i := by
  have sync : bitsRead (syncOps before) j = 0 := by unfold syncOps; split <;> rfl
  cases i with
  | coin | mask => exact Nat.le_refl _
  | layer l =>
    have : packedSize (maskedOf l) ≤ _ := packed_filter _ l
    have : (recordedSettings.manner before).extra = 0 := rfl
    simp only [Settings.ops, bitsRead, List.map, List.sum_cons, List.sum_nil, Op.reads, Op.need, Op.shows, Option.elim, keySize, price]
    split <;> omega
  | check =>
    have key (a e f u : Nat) (_ : a ≤ 136 * e + 2304 * (f + 2)) (_ : 128 * e ≤ u / 128 + 2 ^ 19) (_ : f ≤ 5) : a ≤ u / 64 + 580000 := by
      have : 2304 * (f + 2) ≤ 2304 * 7 := Nat.mul_le_mul_left _ (by omega)
      generalize 2304 * (f + 2) = c at *
      omega
    exact key _ _ _ _ (check_le _ _ j) (single_elements _) (single_folds _)
  | opening x =>
    simp only [Settings.ops, read_append, sync]
    simp only [bitsRead, List.map, List.sum_cons, List.sum_nil, Op.reads, Op.need, Op.shows, Option.elim, Option.map, keySize, price]; omega
  | give x =>
    simp only [Settings.ops, read_append, sync]
    simp only [bitsRead, List.map, List.sum_cons, List.sum_nil, Op.reads, Op.need, Op.shows, price]
    have a : ((x (j + 1)).map fun x => x.length).elim 0 (fun _ => 128) ≤ 128 := by cases x (j + 1) <;> simp
    have b : ((x (j + 2)).map fun x => x.length).elim 0 keySize ≤ ((x (j + 2)).getD []).length / 16 + 2176 := by
      cases x (j + 2) <;> simp [keySize]; omega
    have c : ((x (j + 2)).getD []).length ≤ ((x 0).getD []).length + ((x 1).getD []).length + ((x 2).getD []).length := by
      rcases (by decide : ∀ j : Party, j = 0 ∨ j = 1 ∨ j = 2) (j + 2) with e | e | e <;> rw [e] <;> omega
    omega

theorem from_le (j) : ∀ (rest before : List Instr), bitsRead (recordedSettings.opsFrom before rest) j ≤ spend (unchecked before) rest
  | [], _ => Nat.le_refl _
  | i :: rest, before => by
    have e : unchecked (before ++ [i]) = pend (unchecked before) i := by rw [unchecked, List.foldl_append]; cases i <;> rfl
    rw [Settings.opsFrom, read_append, spend, ← e]
    exact Nat.add_le_add (ops_le ..) (from_le j rest _)

theorem skip_le (h) : ∀ (l : List Instr) ps, spend ps (l.map (E2E.Helper.skip h)) ≤ spend ps l
  | [], _ => Nat.le_refl _
  | i :: l, ps => by
    have e : pend ps (E2E.Helper.skip h i) = pend ps i := by cases i <;> rfl
    rw [List.map_cons, spend, spend, e]
    refine Nat.add_le_add ?_ (skip_le h l _)
    cases i <;> try exact Nat.le_refl _
    simp only [E2E.Helper.skip, price]
    refine Nat.add_le_add_right (Nat.div_le_div_right (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_)) _ <;> split <;> simp

/-- No check has more than `2^20` blocks. -/
def Admitted : List Product → List Instr → Prop
  | _, [] => True
  | ps, i :: rest => (i = .check → (single ps).blocks ≤ 2 ^ 20) ∧ Admitted (pend ps i) rest

theorem Admitted.at : ∀ (l before after : List Instr), Admitted (unchecked before) (l ++ .check :: after) →
    (single (unchecked (before ++ l))).blocks ≤ 2 ^ 20
  | [], _, _, h => by rw [List.append_nil]; exact h.1 rfl
  | i :: l, before, after, h => by
    have e : unchecked (before ++ [i]) = pend (unchecked before) i := by rw [unchecked, List.foldl_append]; cases i <;> rfl
    have := Admitted.at l (before ++ [i]) after (e ▸ h.2)
    rwa [List.append_assoc] at this

theorem Admitted.skip (h) : ∀ (l : List Instr) ps, Admitted ps l → Admitted ps (l.map (E2E.Helper.skip h))
  | [], _, _ => trivial
  | i :: l, ps, k => by
    have e : pend ps (E2E.Helper.skip h i) = pend ps i := by cases i <;> rfl
    exact ⟨fun c => k.1 (by cases i <;> first | exact c | cases c), e ▸ Admitted.skip h l _ k.2⟩

theorem packed_le (ps : List Product) : packedSize ps ≤ 128 * ps.length := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    simp only [packedSize, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have : p.field.size ≤ 128 := by cases p.field <;> decide
    omega

theorem admits {ps qs : List Product} (a : packedSize ps ≤ 2 ^ 31) (b : qs.length ≤ 2 ^ 25) : (single (ps ++ qs)).blocks ≤ 2 ^ 20 := by
  have := packed_le qs
  have := Plans.large_le ps
  have := Plans.large_le (ps ++ qs)
  rw [single_blocks, List.length_append]
  rw [packed_append] at *
  omega

theorem few_blocks {ps : List Product} (h : ps.length ≤ 2 ^ 28) : (single ps).blocks ≤ 2 ^ 20 := by
  have : (single ps).large.length ≤ ps.length := Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)
  rw [single_blocks]
  omega

theorem checkWhen_le {full} (hf : E2E.Paces full) {r} (ok : Admitted [] r) : ∀ (l : List Instr) ps, packedSize ps ≤ 2 ^ 31 →
    (∀ i ∈ l, ¬ (i matches .check) ∧ i.products.length ≤ 2 ^ 25) → let all := E2E.checkWhen full ps l ++ .check :: r
    spend ps all ≤ (l.map (price [])).sum + (packedSize ps + packedSize (products l)) / 48 + 580000 + spend [] r ∧ Admitted ps all
  | [], ps, u, _ => ⟨by simp only [E2E.checkWhen, List.nil_append, spend, price, pend, List.map_nil, List.sum_nil]; omega,
      fun _ => by simpa using admits (qs := []) u (Nat.zero_le _), ok⟩
  | i :: l, ps, u, h => by
    obtain ⟨no, few⟩ := h i (.head _)
    have e : pend ps i = ps ++ i.products ∧ price ps i = price [] i ∧ i ≠ .check := by
      cases i <;> first | exact ⟨rfl, rfl, nofun⟩ | exact absurd rfl no
    have f := hf (ps ++ i.products)
    rw [E2E.checkWhen, Sched.products_cons, packed_append, List.map_cons, List.sum_cons]
    split
    next c =>
      have ih := checkWhen_le hf ok l [] (Nat.zero_le _) fun j k => h j (.tail _ k)
      have := f.1 c
      refine ⟨?_, fun x => absurd x e.2.2, e.1 ▸ ⟨fun _ => admits u few, ih.2⟩⟩
      have := ih.1
      simp only [List.cons_append, spend, e.1, e.2.1]
      rw [show pend (ps ++ i.products) .check = [] from rfl, show price (ps ++ i.products) .check = packedSize (ps ++ i.products) / 64 + 580000 from rfl]
      rw [packed_append, show packedSize [] = 0 from rfl] at *
      omega
    next c =>
      have ih := checkWhen_le hf ok l (ps ++ i.products) (Nat.le_of_not_lt fun x => c (f.2 x)) fun j k => h j (.tail _ k)
      refine ⟨?_, fun x => absurd x e.2.2, e.1 ▸ ih.2⟩
      have := ih.1
      simp only [List.cons_append, spend, e.1, e.2.1]
      rw [packed_append] at this
      omega

end Spend
open Spend

/-- After unchecked products of at most `u` bits, `L` reads at most `n` bits, and its checks are admitted. -/
def Reads (L : Listing) (u n : Nat) : Prop :=
  ∀ ps branch, packedSize ps ≤ u → L.Branch branch → spend ps branch ≤ n ∧ Admitted ps branch

namespace Reads
variable {L : Listing} {u n m : Nat}

theorem mono {n'} (h : Reads L u n) (l : n ≤ n') : Reads L u n' := fun a b x y => (h a b x y).imp_left (Nat.le_trans · l)
theorem done : Reads .done u n := fun _ _ _ k => by cases k; exact ⟨Nat.zero_le _, trivial⟩

theorem step {i next} (no : ¬ i matches .check) (h : ∀ v, Reads (next v) (u + packedSize i.products) n) :
    Reads (.step i next) u (price [] i + n) := by
  intro ps _ l k
  cases k with | step v _ k =>
  have e : pend ps i = ps ++ i.products ∧ price ps i = price [] i := by cases i <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl no
  have := h v (ps ++ i.products) _ (by rw [packed_append]; omega) k
  rw [spend, Admitted, e.1, e.2]
  exact ⟨Nat.add_le_add_left this.1 _, fun c => absurd (c ▸ rfl) no, this.2⟩

theorem branch_seq : ∀ {l b : List Instr}, (Listing.seq l L).Branch b → ∃ r, L.Branch r ∧ b = l ++ r
  | [], _, k => ⟨_, k, rfl⟩
  | _ :: _, _, .step _ _ k => (branch_seq k).imp fun _ x => ⟨x.1, congrArg _ x.2⟩

theorem seq : ∀ {l : List Instr} {u}, (∀ i ∈ l, ¬ i matches .check) → Reads L (u + packedSize (products l)) n →
    Reads (.seq l L) u ((l.map (price [])).sum + n)
  | [], _, _, h => h.mono (by simp)
  | i :: l, _, no, h => by
    rw [List.map_cons, List.sum_cons, Nat.add_assoc]
    exact step (no i (.head _)) fun _ => seq (fun j k => no j (.tail _ k))
      (by rwa [Sched.products_cons, packed_append, ← Nat.add_assoc] at h)

theorem draw {k js} (h : Reads L 0 n) : Reads (.drawElements k js L) 0 (k * js.length + n) := by
  have := Few.flatMap_le (l := js) (n := k) (f := fun j => tab k (k * j + ·)) fun _ _ => by simp [tab]
  refine (seq (List.forall_mem_map.2 fun _ _ => by exact nofun) (by
    rwa [show products (List.map .coin _) = [] from List.flatMap_eq_nil_iff.2 (List.forall_mem_map.2 fun _ _ => rfl)])).mono ?_
  simp only [List.map_map, Function.comp_def, price, Plans.sum_const]; omega

theorem reveal {x next} (l : ∀ s, (x s).length ≤ m) (h : ∀ v, Reads (next v) 0 n) : Reads (.reveal x next) 0 (m / 16 + 2304 + n) :=
  (step (by exact nofun) h).mono <| by
    have := l ⟨fun _ => 0, fun _ => 0⟩
    simp only [price, wiresOf, List.length_map, List.length_range]; omega

theorem revealEach {size k x next} (h : ∀ v, Reads (next v) 0 n) : Reads (.revealEach size k x next) 0 (k * size / 16 + 2304 + n) :=
  reveal (fun _ => Nat.le_trans (Few.flatMap_le (n := k) fun _ _ => by simp [tab]) (by simp)) fun _ => h _

theorem revealTo {i x} (l : ∀ s, (x s).length ≤ m) (h : Reads L 0 n) : Reads (.revealTo i x L) 0 (m / 16 + 2304 + n) :=
  (step (by exact nofun) fun _ => h).mono <| by
    have := l ⟨fun _ => 0, fun _ => 0⟩
    rcases (by decide : ∀ j : Party, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl <;> simp [price, wiresOf] <;> omega

theorem sorted_le {α : Type} (key w : α → Nat) (l : List α) (k) :
    ((range k).map fun t => ((l.filter (key · = t)).map w).sum).sum ≤ (l.map w).sum := by
  suffices ((range k).map fun t => ((l.filter (key · = t)).map w).sum).sum = ((l.filter (key · < k)).map w).sum by
    rw [this]; clear this; induction l <;> grind
  induction k with
  | zero => simp [List.filter_eq_nil_iff.2]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    clear ih
    simp only [List.map, List.sum_cons, List.sum_nil]
    induction l <;> grind

theorem packed_flatMap {α : Type} (l : List α) (f : α → List Product) : packedSize (l.flatMap f) = (l.map fun a => packedSize (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, packed_append, ih]; rfl

theorem byRound_packed (N : Netlist) : packedSize (products (byRound N)) ≤ (N.map (·.2.field.size)).sum := by
  have row (t) : ((range 16).map fun o => ((N.filter fun g => g.2.round = t ∧ g.2.order = o).map (·.2.field.size)).sum).sum ≤
      ((N.filter (·.2.round = t)).map (·.2.field.size)).sum := by
    have := sorted_le (·.2.order) (·.2.field.size) (N.filter (·.2.round = t)) 16
    simpa only [List.filter_filter, Bool.decide_and, Bool.and_comm] using this
  refine Nat.le_trans ?_ (sorted_le (·.2.round) _ N N.rounds)
  simp only [byRound, products, List.flatMap_append, List.flatMap_map, Instr.products, packed_append, packed_flatMap]
  simp only [packedSize, List.map_map, Function.comp_def, Gate.product, List.map_nil, List.sum_nil, Plans.sum_const, Nat.mul_zero, Nat.zero_add]
  exact Checks.sum_le _ row

theorem bits_eq (N : Netlist) : ((N.filter (·.2.masked)).map (·.2.field.size)).sum + (N.map (·.2.field.size)).sum = N.bits := by
  induction N with
  | nil => rfl
  | cons g N ih =>
    simp only [Netlist.bits, List.filter_cons, List.map_cons, List.sum_cons, Gate.bits] at ih ⊢
    split <;> (try simp only [List.map_cons, List.sum_cons]) <;> omega

theorem byRound_price (N : Netlist) : ((byRound N).map (price [])).sum ≤ N.bits + N.bits / 16 + 2176 * N.rounds := by
  have layers (l : List Nat) (f : Nat → List Product) : 16 * (l.map fun t => price [] (.layer (f t))).sum ≤
      17 * packedSize (l.flatMap f) + 16 * 2176 * l.length := by
    induction l with
    | nil => simp
    | cons t l ih => simp only [List.map_cons, List.sum_cons, List.flatMap_cons, packed_append, List.length_cons, price] at ih ⊢; omega
  have a := byRound_packed N
  have b := bits_eq N
  simp only [byRound, products, List.flatMap_append, List.flatMap_map, Instr.products, packed_append] at a
  simp only [byRound, List.map_append, List.sum_append, List.map_map, Function.comp_def]
  have c := layers (range N.rounds) fun t =>
    (range 16).flatMap fun o => (N.filter fun g => g.2.round = t ∧ g.2.order = o).map fun g => g.2.product g.1
  rw [List.length_range] at c
  simp only [price] at c ⊢
  omega

theorem cut_price (l : List Instr) (no : ∀ i ∈ l, ¬ i matches .check) :
    2 ^ 25 * ((l.flatMap E2E.turns).map (price [])).sum ≤ 2 ^ 25 * (l.map (price [])).sum + 2176 * packedSize (products l) := by
  have layers (l : List Nat) (f : Nat → List Product) : (l.map fun t => price [] (.layer (f t))).sum ≤
      packedSize (l.flatMap f) + packedSize (l.flatMap f) / 16 + 2176 * l.length := by
    induction l with
    | nil => simp
    | cons t l ih => simp only [List.map_cons, List.sum_cons, List.flatMap_cons, packed_append, List.length_cons, price] at ih ⊢; omega
  induction l with
  | nil => simp
  | cons i l ih =>
    have ih := ih fun j k => no j (.tail _ k)
    suffices 2 ^ 25 * ((E2E.turns i).map (price [])).sum ≤ 2 ^ 25 * price [] i + 2176 * packedSize i.products by
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, Sched.products_cons, packed_append]
      omega
    cases i <;> try (simp only [E2E.turns, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
    next ps =>
    have a := layers (range (ps.length / 2 ^ 25 + 1)) fun c => (ps.drop (2 ^ 25 * c)).take (2 ^ 25)
    have b := E2E.Paced.products_turns (.layer ps)
    have c := (Plans.large_le ps).1
    simp only [E2E.turns, tab, products, List.flatMap_map, Instr.products] at b
    rw [b, List.length_range] at a
    simp only [E2E.turns, tab, List.map_map, Function.comp_def, Instr.products]
    simp only [price] at a ⊢
    omega

theorem compute {α} {stage R full} {b : Build α} {next} (hf : E2E.Paces full) (few : Few b m) (rounds : (b.run stage 0).2.rounds ≤ R)
    (h : ∀ a, Reads (next a) 0 n) : Reads (.compute (E2E.paced full) stage b next) 0 (m + m / 16 + m / 32 + 2176 * R + 580000 + n) := by
  intro ps _ l k
  obtain ⟨r, hr, rfl⟩ := branch_seq k
  have no : ∀ i ∈ byRound (b.run stage 0).2, ¬ i matches .check :=
    List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ _ => by exact nofun, List.forall_mem_map.2 fun _ _ => by exact nofun⟩
  obtain rfl : ps = [] := List.eq_nil_of_length_eq_zero (by have := (Plans.large_le ps).1; omega)
  have next := h _ [] r (Nat.le_refl _) hr
  have main := checkWhen_le hf next.2 ((byRound (b.run stage 0).2).flatMap E2E.turns) [] (Nat.zero_le _) fun j m => by
    obtain ⟨i, hi, m⟩ := List.mem_flatMap.1 m
    rcases E2E.Paced.mem_turns m with ⟨rfl, -, e⟩ | ⟨_, _, -, rfl, e, -⟩
    · exact ⟨no _ hi, e ▸ Nat.zero_le _⟩
    · exact ⟨nofun, e⟩
  rw [List.append_assoc]
  refine ⟨Nat.le_trans main.1 ?_, main.2⟩
  have := cut_price _ no
  have := byRound_price (b.run stage 0).2
  have := byRound_packed (b.run stage 0).2
  have := bits_eq (b.run stage 0).2
  have := few stage 0
  have := next.1
  rw [E2E.Paced.products_cut, show packedSize [] = 0 from rfl]
  omega

end Reads
end Faest.Rep3.Three

namespace Faest.Rep3.E2E
open Three Three.Reads

theorem before_masked {κ : Type} [DecidableEq κ] {c : Nat → Layer κ} {t₀ R} (l₀ : t₀ + 3 ≤ R) :
    ∀ (p : List Bool) k t h, t + p.length ≤ R → Before (Sbox.maskedLayers c t₀ p k t h) R
  | [], _, _, _, _ => .pure
  | false :: p, _, t, _, l => by
    rw [List.length_cons] at l
    refine Gates.bind (Gates.each (fun _ s i g h => ?_) _) fun _ => before_masked l₀ p _ _ _ (by omega)
    have m : (g.2.round, g.2.field, g.2.masked) ∈ Sbox.shape _ := List.mem_map_of_mem h
    rw [(Sbox.oneRoundCost _ _ _ s i).1] at m
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
    omega
  | true :: p, _, t, _, l => by
    rw [List.length_cons] at l
    refine Gates.bind (fun s i g h => ?_) fun _ => before_masked l₀ p _ _ _ (by omega)
    have := (twoLayersCost _ _ _ _ _ _ s i).2 g h
    split at this <;> omega

theorem before_stretches {κ : Type} [DecidableEq κ] {c : Nat → Layer κ} {R} : ∀ (plan : List Stretch) k t x, (∀ p ∈ plan, 0 < p.depth) →
    t + (plan.map Stretch.rounds).sum ≤ R → Before (Sbox.stretches c plan k t x) R
  | [], _, _, _, _, _ => .pure
  | p :: plan, _, t, _, h, l => by
    have pos := h p (.head _)
    rw [List.map_cons, List.sum_cons] at l
    refine Gates.bind ?_ fun _ => before_stretches plan _ _ _ (fun q m => h q (.tail _ m)) (by omega)
    cases p with
    | direct => exact (Gates.each (fun _ => (Plain.direct (by simp only [Stretch.rounds] at l; omega)).before) _).map
    | masked p =>
      have := List.count_le_length (a := true) (l := p)
      simp only [Stretch.rounds, Stretch.depth] at l pos
      exact Gates.map (before_masked (by split at l <;> omega) _ _ _ _ (by omega))

theorem rounds_le : ∀ plan : List Stretch, (∀ p ∈ plan, 0 < p.depth) → (plan.map Stretch.rounds).sum ≤ 4 * (plan.map Stretch.depth).sum
  | [], _ => Nat.le_refl _
  | p :: plan, h => by
    have := rounds_le plan fun q m => h q (.tail _ m)
    have pos := h p (.head _)
    suffices p.rounds ≤ 4 * p.depth by simp only [List.map_cons, List.sum_cons]; omega
    cases p with
    | direct => exact Nat.le_refl _
    | masked p =>
      have := List.count_le_length (a := true) (l := p)
      simp only [Stretch.rounds, Stretch.depth] at pos ⊢
      split <;> omega

/-- At least the bits of `n` layers from `k` on. A pair costs `270 a + 1248 b ≤ 922 (a + b)` if `b ≤ 2 a`. -/
def cap (w : Nat → Nat) : (n k : Nat) → Nat
  | 0, _ => 0
  | n + 1, k => (if k < 70 then 922 else 38) * w k + cap w n (k + 1)

/-- The entries of a plan, as if all had masks. -/
def entries : Stretch → List Bool | .direct => [false] | .masked p => p

theorem maskedCost_append (w) : ∀ (p q : List Bool) k, maskedCost w (p ++ q) k = maskedCost w p k + maskedCost w q (k + (p.length + p.count true))
  | [], _, _ => (Nat.zero_add _).symm
  | false :: p, q, k => by simp [maskedCost, maskedCost_append w p, Nat.add_assoc, Nat.add_right_comm _ 1]
  | true :: p, q, k => by
    simp only [List.cons_append, maskedCost, maskedCost_append w p, List.length_cons, List.count_cons_self, Nat.add_assoc]
    congr 4; omega

theorem planCost_le (w) : ∀ (plan : List Stretch) k, planCost w plan k ≤ maskedCost w (plan.flatMap entries) k
  | [], _ => Nat.le_refl _
  | .direct :: plan, k => Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (planCost_le w plan _)
  | .masked p :: plan, k => by
    rw [List.flatMap_cons, entries, maskedCost_append]; exact Nat.add_le_add_left (planCost_le w plan _) _

theorem maskedCost_le {w} (hw : ∀ k, k < 69 → w (k + 1) ≤ 2 * w k) : ∀ (p : List Bool) k,
    true ∉ (paired (.masked p)).drop (70 - k) → maskedCost w p k ≤ cap w (paired (.masked p)).length k
  | [], _, _ => Nat.le_refl _
  | false :: p, k, h => by
    refine Nat.add_le_add (Nat.mul_le_mul_right _ (by split <;> decide)) (maskedCost_le hw p _ fun m => h ?_)
    show true ∈ (false :: paired (.masked p)).drop (70 - k)
    by_cases c : k < 70
    · rwa [show 70 - k = 70 - (k + 1) + 1 by omega]
    · rw [show 70 - (k + 1) = 0 by omega] at m; rw [show 70 - k = 0 by omega]; exact .tail _ m
  | true :: p, k, h => by
    replace h : true ∉ (true :: true :: paired (.masked p)).drop (70 - k) := h
    have c : k < 69 := Nat.lt_of_not_le fun c => h (by
      rcases (by omega : 70 - k = 0 ∨ 70 - k = 1) with e | e <;> rw [e] <;> exact .head _)
    have := maskedCost_le hw p (k + 2) fun m => h (by rwa [show 70 - k = 70 - (k + 2) + 1 + 1 by omega])
    have := hw k c
    show _ ≤ cap w ((paired (.masked p)).length + 1 + 1) k
    simp only [maskedCost, cap, ite_eq_left (show k < 70 by omega), ite_eq_left (show k + 1 < 70 by omega), Nat.add_assoc k,
      Nat.reduceAdd] at *
    omega

theorem paired_length (p : Stretch) : (paired p).length = p.depth := by
  cases p with
  | direct => rfl
  | masked p =>
    simp only [paired, Stretch.depth]
    induction p with
    | nil => rfl
    | cons b p ih => cases b <;> simp [ih] <;> omega

theorem Tuning.Fits.cost {t : Tuning} {depth masked w} (h : t.Fits depth masked) (hw : ∀ k, k < 69 → w (k + 1) ≤ 2 * w k) (iv) :
    planCost w (t.plan iv) 0 ≤ cap w depth 0 := by
  obtain ⟨d, -, early, -⟩ := h iv
  have e : paired (.masked ((t.plan iv).flatMap entries)) = (t.plan iv).flatMap paired := by
    rw [paired, List.flatMap_assoc]; congr; funext p; cases p <;> rfl
  have := maskedCost_le hw _ 0 (e ▸ early)
  rw [e, List.length_flatMap, show (fun p => (paired p).length) = _ from funext paired_length, d] at this
  exact Nat.le_trans (planCost_le ..) this

theorem key_cost {t : Tuning} {depth masked} (h : t.Fits depth masked) (l : depth ≤ 170) (iv) : planCost keyBoxes (t.plan iv) 0 ≤ 2 ^ 18 :=
  Nat.le_trans (h.cost (by decide +kernel) iv) ((by decide +kernel : ∀ d, d ≤ 170 → cap keyBoxes d 0 ≤ 2 ^ 18) _ l)

theorem plain_fits (depth) : (Tuning.of depth none).Fits depth false := fun _ =>
  ⟨by simp [Tuning.of, Stretch.depth], fun _ m => List.eq_of_mem_replicate m ▸ Nat.one_pos,
    fun m => by
      obtain ⟨_, a, b⟩ := List.mem_flatMap.1 (List.mem_of_mem_drop m)
      cases List.eq_of_mem_replicate a; simp [paired] at b,
    fun _ => ⟨rfl, rfl⟩⟩

theorem settingsFit : SettingsFit := by
  refine ⟨fun row m => ?_, plain_fits, fun d m n a b _ => ?_, fun h => (h fun _ => []).2.2.1 (by decide +kernel)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl <;> refine ⟨fun _ => ?_, fun _ => ?_⟩ <;>
      exact ⟨by simp only [Tuning.top]; decide +kernel, by simp only [Tuning.top]; decide +kernel,
        by simp only [Tuning.top]; decide +kernel, nofun⟩
  · have := (by decide +kernel : ∀ d ∈ [10, 130, 140, 160, 170], ∀ n, n ≤ 35 → 2 * n ≤ d →
      let plan := (Tuning.of d (some n)).plan fun _ => []
      (plan.map Stretch.depth).sum = d ∧ (∀ p ∈ plan, 0 < p.depth) ∧ true ∉ (plan.flatMap paired).drop 70) d m n a b
    exact ⟨this.1, this.2.1, this.2.2, nofun⟩

def millions : ParamSet → Nat | .em128f => 115 | .f128f => 230 | .em128s => 920 | _ => 1840
def leafCount : ParamSet → Nat | .em128f | .f128f => 2304 | _ => 22528

variable {s : ParamSet} {T : Tables s.params} {sk : Bool} (hl : s.params.lam = 128)
include hl

theorem owf_size {t : Tuning} {masked} (h : t.Fits 10 masked) (iv x k) : let b := owfCircuit s T sk (t.plan iv) 0 x k
    Few b (2 ^ 18) ∧ Before b 40 := by
  refine ⟨(Few.owfCircuit' hl).mono (key_cost h (by decide) iv), Gates.map (before_stretches _ _ _ _ (h iv).2.1 ?_)⟩
  have := rounds_le _ (h iv).2.1
  have := (h iv).1
  omega

theorem keyGen_reads {full} (hf : Paces full) {t : Tuning} {masked} (h : t.Fits 10 masked) (iv) :
    ∀ c j, Reads (keyGenFrom s T sk (paced full) (t.plan iv) j c) 0 (2 ^ 21 + 590000 * c) := by
  have lam : (faest s T sk).P.lam = 128 := hl
  have ny : (faest s T sk).P.nx = 128 ∧ (faest s T sk).P.ny = 128 := by
    show s.params.nx = 128 ∧ s.params.ny = 128
    revert hl; cases s <;> decide
  have share (σ : State) (v : Vector (faest s T sk).K 3) : (bitsK v.toList).length ≤ 384 := by
    refine Nat.le_trans (Few.flatMap_le (n := 128) fun _ _ => ?_) (by simp)
    simp [toBits, lam]
  intro c
  induction c with
  | zero => exact fun _ => done
  | succ c ih =>
    refine fun j => (draw (compute hf Few.mulBits ((Plain.mulBits Nat.one_pos).before.rounds ..) fun _ =>
      reveal (m := 1) (n := 2 ^ 21 + 590000 * c) (fun _ => Nat.le_refl _) fun _ => ?_)).mono (by rw [lam, List.length_singleton]; omega)
    split
    · exact ih _
    · refine (draw (reveal (m := 128) (fun _ => by simp [toBits, ny.1]) fun _ =>
        compute hf (owf_size hl h ..).1 ((owf_size hl h ..).2.rounds ..) fun _ => reveal (m := 128) (fun _ => by simp [toBits, ny.2]) fun _ =>
        draw (compute hf Few.mulField ((Plain.mulField Nat.one_pos).before.rounds ..) fun _ =>
          draw (revealTo (fun σ => share σ _) (revealTo (fun σ => share σ _) (revealTo (fun σ => share σ _) (done (n := 0)))))))).mono ?_
      show (faest s T sk).P.lam * _ + (_ + (_ + (_ + ((faest s T sk).P.lam * _ + (_ + ((faest s T sk).P.lam * _ + _)))))) ≤ _
      rw [lam]; simp only [List.length_cons, List.length_nil]; omega

theorem width_le (b : Batch) : b.width (faest s T sk) ≤ 2 * s.params.L + 14 := by
  have a : Static.Sketch.width s.params ≤ 2 * s.params.L - 2 := by cases s <;> decide +kernel
  have := (Few.small' s hl).2
  have : b.treeWidth (faest s T sk) ≤ 2 * s.params.L - 2 := by unfold Batch.treeWidth; split; exact a; exact Nat.le_refl _
  have : b.signers.length ≤ 3 := List.length_filter_le ..
  unfold Batch.width; omega

theorem commitment_le : (tab s.params.tau fun i => s.params.N i * s.params.ncom).sum +
    ((s.params.tau - 1) * s.params.ell + 10 * s.params.nmult) + s.params.ell ≤ 384 * s.params.L + 20000 := by
  revert hl; cases s <;> decide +kernel

/-- `M` bounds the products of one session. -/
theorem presign_reads {full} (hf : Paces full) (P : Presigner (faest s T sk)) (hs : P.sched = paced full) (shake : IsShake P.H)
    (hd : ∀ iv, ((P.plan iv).map Stretch.depth).sum = forestDepth s) (hr : ∀ iv, P.rounds iv ≤ 710) {M : Nat}
    (hM : ∀ iv, planCost (sessionBoxes s.params) (P.plan iv) 0 + (624 * (if P.maskedH5 then 54410 else 34982) + 2 ^ 20) + 2688 ≤ M)
    (hK : ∀ iv, planCost keyBoxes (P.plan iv) 0 ≤ 2 ^ 18) :
    let m := P.batch.size * M
    Reads P.listing 0 (m + m / 16 + m / 32 + (328 * s.params.L + 10000) * P.batch.size + 3100000) := by
  intro m
  have lam : (faest s T sk).P.lam = 128 := hl
  have w := Nat.mul_le_mul_right P.batch.size (width_le (T := T) (sk := sk) hl P.batch)
  have c3 : P.ivCoins.length = P.batch.size := by simp [Presigner.ivCoins, tab]
  have c2 : P.otherCoins.length ≤ 1 + (9 + P.batch.width (faest s T sk)) * P.batch.size :=
    Nat.le_trans (List.length_filter_le ..) (by rw [List.length_range]; exact Nat.le_refl _)
  have com : (Presigner.comSizes (faest s T sk)).sum + Presigner.cSize (faest s T sk) + (faest s T sk).P.ell ≤ 384 * s.params.L + 20000 :=
    commitment_le hl
  have com := Nat.mul_le_mul_right P.batch.size com
  have rcv : P.receivers.length ≤ 3 := by
    have : P.batch.signers.length ≤ 3 := List.length_filter_le ..
    unfold Presigner.receivers; split <;> simp <;> omega
  have shares : P.receivers.length * P.batch.width (faest s T sk) * (faest s T sk).P.lam * P.batch.size ≤
      384 * (P.batch.width (faest s T sk) * P.batch.size) := by
    rw [lam, Nat.mul_right_comm _ 128, Nat.mul_assoc P.receivers.length]
    have := Nat.mul_le_mul_right (P.batch.width (faest s T sk) * P.batch.size) rcv
    omega
  have circuit (iv) : Few (P.circuit iv) (m + (2 ^ 18 + 256)) := by
    refine (Few.bind (m := 128 * 7 * 3 * P.batch.size) (by split; exact Few.timesKeys; exact Few.pure) fun _ => (Few.forestCircuit' hl).bind fun _ =>
      (Few.each (fun _ => Few.session' hl P) _).bind fun _ => (Few.mulField.bind fun _ => Few.mulField).map).mono ?_
    have := Nat.mul_le_mul_left P.batch.size (hM iv)
    have := hK iv
    rw [List.length_range, Nat.mul_comm (_ + _) P.batch.size]
    simp only [Nat.mul_add P.batch.size] at *
    omega
  have keys {v} : Plain (P.timesKeys v) 1 :=
    Gates.each (fun _ => Gates.each (fun _ => (Gates.each (fun _ => Plain.mulField Nat.one_pos) _).map) _) _
  have deal {S a δ} : Reads (P.deal S a δ) 0 (24 * (P.batch.width (faest s T sk) * P.batch.size) + 2304) :=
    (revealEach fun _ => done (n := 0)).mono (by omega)
  rw [Presigner.listing, hs]
  refine (draw (revealEach fun iv => draw (compute hf (circuit iv) (Nat.le_trans (presignRounds s T sk hl P shake hd iv).1 (hr iv)) fun _ =>
    reveal (m := 128) (n := (72 * s.params.L + 5000) * P.batch.size + 600000) (fun _ => by simp [toBits, lam]) fun _ => ?_))).mono ?_
  · split
    · exact done
    refine (revealEach fun _ => revealEach (n := 24 * (P.batch.width (faest s T sk) * P.batch.size) + 2950 * P.batch.size + 590000) fun _ => ?_).mono ?_
    · unfold Presigner.tickets
      split
      · exact (revealEach fun _ => deal).mono (by rw [lam]; omega)
      · rw [hs]; exact (compute hf Few.timesKeys (keys.before.rounds ..) fun _ => deal).mono (by omega)
    · simp only [lam, Nat.add_mul, Nat.mul_assoc] at w com ⊢; omega
  · simp only [lam, Nat.add_mul, Nat.mul_assoc] at w c2 ⊢; omega

/-- The products of a session. -/
theorem session_cost {t : Tuning} {masked} (h : t.Fits (forestDepth s) masked) (iv) :
    planCost (sessionBoxes s.params) (t.plan iv) 0 + (624 * (if t.maskedH5 then 54410 else 34982) + 2 ^ 20) + 2688 ≤
      millions s * (if masked then 2 else 1) * 10 ^ 6 := by
  cases masked with
  | false =>
    rw [((h iv).2.2.2 rfl).1, ((h iv).2.2.2 rfl).2]
    clear h; revert hl; cases s <;> decide +kernel
  | true =>
    have := h.cost (w := sessionBoxes s.params) (by clear h; revert hl; cases s <;> decide +kernel) iv
    have : cap (sessionBoxes s.params) (forestDepth s) 0 + (624 * 54410 + 2 ^ 20) + 2688 ≤ millions s * 2 * 10 ^ 6 := by
      clear h this; revert hl; cases s <;> decide +kernel
    rw [ite_eq_left rfl]
    split <;> omega

theorem leaves : s.params.L = leafCount s := by revert hl; cases s <;> decide

omit hl in
theorem streamsAreShort : StreamsAreShort := by
  intro D s T sk e hl shake hr masked tuning hp full hf
  suffices all : ∀ job pk ident, let C := recordedChoice D e tuning full job pk ident
      (job.Proper → C.Valid (D.program job pk) (streamBits s (masked job) job)) ∧ ∀ b, C.listing.Branch b → Spend.Admitted [] b from
    ⟨fun job pk ident => (all job pk ident).1, fun job pk ident before after k => Spend.Admitted.at before [] after ((all job pk ident).2 _ k)⟩
  intro job pk ident
  have depth : forestDepth s ≤ 170 := by revert hl; clear hp tuning e T; cases s <;> decide +kernel
  have h := hp job pk ident
  have hd (iv) := (h iv).1
  have sound := Paced.sound (full := full)
  obtain ⟨C, H⟩ := D
  dsimp only at e
  subst e
  cases job with
  | keyGen =>
    refine ⟨fun _ => ⟨Helper.valid _ (keyGenListingValid s T sk _ _ _ hl sound (hd _)), fun _ _ _ => single_valid _, fun _ _ _ _ => keeps_plain _ _, fun b j k => ?_⟩,
      fun b k => ?_⟩ <;> obtain ⟨a, ha, rfl⟩ := Helper.branch _ k <;>
      obtain ⟨this, ok⟩ := keyGen_reads hl hf h _ _ _ [] a (Nat.le_refl _) ha
    case refine_2 => exact ok.skip ..
    refine Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Spend.from_le j _ []) (Nat.le_trans (Spend.skip_le ..) this)) _) ?_
    show 0 + _ ≤ 2 ^ 26
    dsimp only at hr ⊢; omega
  | presign x nonce =>
    replace h : (tuning (.presign x nonce) pk ident).Fits (forestDepth s) (masked (.presign x nonce)) := h
    have all {b} (k) := presign_reads hl hf ⟨H, pk, x, _, (tuning (.presign x nonce) pk ident).maskedH5, paced full⟩ rfl shake hd
      (fun iv => by
        have := rounds_le _ (h iv).2.1
        have := (h iv).1
        show 1 + (((tuning (.presign x nonce) pk ident).plan iv).map Stretch.rounds).sum + h5Rounds _ + 3 + 2 ≤ _
        simp only [h5Rounds]; split <;> omega)
      (session_cost hl h) (key_cost h depth) [] b (Nat.le_refl _) k
    refine ⟨fun proper => ⟨presignListingValid s T sk hl ⟨_, _, _, _, _, _⟩ shake hd sound, fun _ _ _ => single_valid _, fun _ _ _ _ => keeps_plain _ _, fun b j k => ?_⟩,
      fun _ k => (all k).2⟩
    have input : (Op.input (presignProgram (faest s T sk) H pk x).inputs).reads j ≤ 128 * (3 + (10 + x.width (faest s T sk)) * x.size) := by
      show (if _ then (faest s T sk).P.lam * _ else 0) + 0 + 0 ≤ _
      rw [show (faest s T sk).P.lam = 128 from hl, Batch.inputAt]
      split
      · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (by split <;> decide) _)
      · exact Nat.zero_le _
    have w := Nat.mul_le_mul_right x.size (width_le (T := T) (sk := sk) hl x)
    have pos : 1 ≤ x.size := proper
    refine Nat.le_trans (Nat.add_le_add input (Spend.from_le j b [])) ?_
    simp only [Nat.add_mul] at w ⊢
    have := (all k).1
    rw [leaves hl] at this w
    show _ + Spend.spend [] b ≤ streamBits ..
    simp only [streamBits]
    generalize masked (.presign x nonce) = m at this
    generalize x.width (faest s T sk) * x.size = y at w
    clear all input hd h hp depth sound k
    cases s <;> cases m <;> simp only [millions, leafCount, sessionBits, Bool.false_eq_true, ite_true, ite_false] at this w ⊢ <;> omega

/-! ## A lower bound -/

omit hl
namespace Needed
variable {α β : Type} {L : Listing} {m n : Nat}

def Many (b : Build α) (n : Nat) : Prop := ∀ stage i, n ≤ (b.run stage i).2.bits

theorem Many.zero {b : Build α} : Many b 0 := fun _ _ => Nat.zero_le _
theorem Many.bind {b : Build α} {f : α → Build β} (h : Many b m) (k : ∀ a, Many (f a) n) : Many (b >>= f) (m + n) := fun stage i => by
  refine Nat.le_trans (Nat.add_le_add_right (h stage i) n) ?_
  clear h
  induction b generalizing i with
  | pure a => exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (k a stage i)
  | gate g c ih => exact Nat.le_trans (Nat.le_of_eq (Nat.add_assoc ..)) (Nat.add_le_add_left (ih [stage, i] (i + 1)) g.bits)
theorem Many.mono {b : Build α} (h : Many b m) (l : n ≤ m) : Many b n := fun s i => Nat.le_trans l (h s i)
theorem Many.each {other} {f : Nat → Build α} (h : ∀ i, Many (f i) n) : ∀ l, Many (Build.each other f l) (n * l.length)
  | [] => zero
  | i :: l => ((h i).bind fun _ => (each h l).bind fun _ => zero).mono (by simp [Nat.mul_succ, Nat.add_comm])

/-- The products on some branch take at least `n` bits. -/
def Takes (L : Listing) (n : Nat) : Prop := ∃ branch, L.Branch branch ∧ n ≤ packedSize (products branch)

theorem step {i next} (h : ∀ v, Takes (next v) n) : Takes (.step i next) (packedSize i.products + n) := by
  obtain ⟨b, k, l⟩ := h (.replicate i.opens.length false)
  exact ⟨i :: b, .step _ List.length_replicate k, by rw [Sched.products_cons, Spend.packed_append]; omega⟩

theorem Takes.mono (h : Takes L m) (l : n ≤ m) : Takes L n := h.imp fun _ x => ⟨x.1, Nat.le_trans l x.2⟩

theorem zero : ∀ L : Listing, Takes L 0
  | .done => ⟨[], .done, Nat.le_refl _⟩
  | .step _ next => (step fun v => zero (next v)).mono (Nat.zero_le _)

theorem seq : ∀ {l : List Instr}, Takes L n → Takes (.seq l L) (packedSize (products l) + n)
  | [], h => h.mono (Nat.le_of_eq (Nat.zero_add _))
  | _ :: _, h => (step fun _ => seq h).mono (by rw [Sched.products_cons, Spend.packed_append]; omega)

theorem read (S : Settings) (j) : ∀ rest before, packedSize (products rest) ≤ bitsRead (S.opsFrom before rest) j
  | [], _ => Nat.le_refl _
  | i :: rest, before => by
    rw [Sched.products_cons, Spend.packed_append, Settings.opsFrom, Spend.read_append]
    refine Nat.add_le_add ?_ (read S j rest _)
    cases i <;> first | exact Nat.zero_le _ | exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)

theorem packed_eq {N : Netlist} (h : Arranges N (byRound N)) (plain : ∀ g ∈ N, g.2.masked = false) : packedSize (products (byRound N)) = N.bits := by
  obtain ⟨M, p, e, -⟩ := h.same
  rw [← bits_eq, e, List.filter_eq_nil_iff.2 (by simpa using plain), packedSize, List.map_map]
  exact (p.map _).sum_nat.trans (Nat.zero_add _).symm

/-- After any instructions, some check covers products of at least `n` bits. -/
def Covers (L : Listing) (n : Nat) : Prop :=
  ∀ pre, ∃ before after, L.Branch (before ++ .check :: after) ∧ n ≤ packedSize (unchecked (pre ++ before))

theorem Covers.step {i next} (h : ∀ v, Covers (next v) n) : Covers (.step i next) n := fun pre => by
  obtain ⟨b, a, k, l⟩ := h (.replicate i.opens.length false) (pre ++ [i])
  exact ⟨i :: b, a, .step _ List.length_replicate k, by rwa [List.append_assoc] at l⟩

theorem Covers.seq : ∀ {l : List Instr}, Covers L n → Covers (.seq l L) n
  | [], h => h
  | _ :: _, h => .step fun _ => seq h

theorem Covers.check : ∀ (l : List Instr), (∀ i ∈ l, i ≠ .check) → ∀ pre, ∃ before after,
    (Listing.seq (l ++ [.check]) L).Branch (before ++ .check :: after) ∧
      packedSize (unchecked pre) + packedSize (products l) ≤ packedSize (unchecked (pre ++ before))
  | [], _, pre => by
    obtain ⟨a, k, -⟩ := zero L
    exact ⟨[], a, .step [] rfl k, by rw [List.append_nil]; exact Nat.le_refl _⟩
  | i :: l, no, pre => by
    obtain ⟨b, a, k, le⟩ := check l (fun j m => no j (.tail _ m)) (pre ++ [i])
    have e : unchecked (pre ++ [i]) = unchecked pre ++ i.products := by
      rw [unchecked, List.foldl_append]; cases i <;> first | rfl | exact absurd rfl (no _ (.head _))
    refine ⟨i :: b, a, .step (.replicate i.opens.length false) List.length_replicate k, ?_⟩
    rwa [e, Spend.packed_append, List.append_assoc, Nat.add_assoc, ← Spend.packed_append i.products] at le

theorem never : ∀ (l : List Instr) ps, checkWhen (fun _ => false) ps l = l
  | [], _ => rfl
  | i :: l, _ => congrArg (i :: ·) (never l _)

/-- The hashes of the gate labels. -/
theorem circuit_bits {s T sk} (hl : s.params.lam = 128) {H pk b sched} (shake : IsShake H) (iv) :
    let P : Presigner (faest s T sk) := ⟨H, pk, b, fun _ => .replicate (forestDepth s) .direct, false, sched⟩
    2 ^ 24 * b.size ≤ packedSize (products (byRound ((P.circuit iv).run 0 0).2)) := by
  intro P
  have plain : Plain (P.circuit iv) (P.rounds iv + 4 * forestDepth s + 27) := by
    refine Gates.bind ?_ fun _ => (Plain.forestCircuit (by simp only [Presigner.rounds]; omega)).bind fun _ =>
      (Gates.each (fun _ => Plain.session P rfl (by simp only [Presigner.rounds]; omega)) _).bind fun _ =>
      ((Plain.mulField ?_).bind fun _ => Plain.mulField ?_).map
    · split
      · exact Gates.each (fun _ => Gates.each (fun _ => (Gates.each (fun _ => Plain.mulField (by omega)) _).map) _) _
      · exact .pure
    all_goals simp only [Presigner.rounds]; omega
  have many : Many (P.circuit iv) (2 ^ 24 * b.size) := by
    have hashes {t iv Y o} : Many (P.gateHashes t iv Y o) (34982 * 312) :=
      ((Many.each (n := 34982) (fun _ s i => Nat.le_of_eq (keccakCosts.2 _ false _ _ _ _ s i).1.symm) _).bind fun _ => .zero).mono
        (by rw [List.length_range, show (faest s T sk).P.nmult = 312 from (Few.small s hl).2.2.2.2.1]; exact Nat.le_refl _)
    have session {t iv F j} : Many (P.session t iv F j) (34982 * 312 + (34982 * 312 + 0)) :=
      hashes.bind fun _ => hashes.bind fun _ => .zero
    refine (Many.zero.bind fun _ => Many.zero.bind fun _ => (Many.each (fun _ => session) _).bind fun _ => .zero).mono ?_
    rw [List.length_range]
    show _ ≤ 0 + (0 + (_ * b.size + 0)); omega
  rw [packed_eq (presignRounds s T sk hl P shake (fun _ => by simp [P, Stretch.depth]) iv).2 fun g k => (plain 0 0 g k).1]
  exact many 0 0

end Needed
open Needed

theorem streamsAreNeeded : StreamsAreNeeded := by
  intro D s T sk e hl shake full length valid b nonce
  rcases Nat.eq_zero_or_pos b.size with z | pos
  · simp [z]
  obtain ⟨C, H⟩ := D
  dsimp only at e
  subst e
  let P : Presigner (faest s T sk) := ⟨H, ⟨0, 0⟩, b, fun _ => .replicate (forestDepth s) .direct, false, paced full⟩
  have stage (iv next) : Takes (.compute (paced full) 0 (P.circuit iv) next) (2 ^ 24 * b.size) := by
    refine (Needed.seq (zero _)).mono ?_
    rw [products, List.flatMap_append, ← products, Spend.packed_append, Paced.products_paced]
    exact Nat.le_trans (circuit_bits hl shake iv) (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))
  have needs : Takes P.listing (2 ^ 24 * b.size) :=
    (Needed.seq (Needed.step fun _ => (Needed.seq (stage _ _)).mono (Nat.le_add_left ..))).mono (by omega)
  obtain ⟨branch, k, l⟩ := needs
  exact Nat.le_trans l (Nat.le_trans (Nat.le_trans (read _ 0 branch []) (Nat.le_add_left ..)) ((valid (.presign b nonce) ⟨0, 0⟩ [] pos).reads branch 0 k))

theorem earlyChecksAreNeeded : EarlyChecksAreNeeded := by
  refine ⟨fun T => ?_, fun D s T sk e hl shake b nonce pk _ big => ?_⟩
  · have f : T.plan.folds = blockFolds [4, 8, 16, 32] T.blocks := rfl
    simp only [Plan.length, Plan.fold, f, blockFolds]
    generalize T.blocks = n
    repeat' split
    all_goals
      simp [blockFold]
      omega
  obtain ⟨C, H⟩ := D
  dsimp only at e
  subst e
  let P : Presigner (faest s T sk) := ⟨H, pk, b, fun _ => .replicate (forestDepth s) .direct, false, paced fun _ => false⟩
  have stage (iv next) : Needed.Covers (.compute (paced fun _ => false) 0 (P.circuit iv) next) (2 ^ 24 * b.size) := fun pre => by
    rw [Listing.compute, paced, never]
    refine (Needed.Covers.check _ (fun i m c => ?_) pre).imp fun _ => .imp fun _ => .imp_right (Nat.le_trans ?_)
    · rw [c, Paced.mem_cut (by exact nofun)] at m
      simp [byRound] at m
    · rw [Paced.products_cut]
      exact Nat.le_trans (circuit_bits hl shake iv) (Nat.le_add_left ..)
  have covers : Needed.Covers P.listing (2 ^ 24 * b.size) := .seq (.step fun _ => .seq (stage _ _))
  obtain ⟨before, after, k, l⟩ := covers []
  refine ⟨before, after, k, ?_⟩
  have := Spend.packed_le (unchecked before)
  rw [List.nil_append] at l
  rw [single_blocks]
  omega

end Faest.Rep3.E2E
