import Aggregate.Flat3.Proof.Game
import Aggregate.Registered.Proof.Join
import Aggregate.Registered.Proof.Keyed
import Aggregate.Registered.Proof.Slot
open Aggregate.Iop.Decoder Aggregate.Iop.Fields Aggregate.Iop.MessageClaim Aggregate.Iop.WordReading

/-! # The registered form in the game, and its bound -/

noncomputable section
namespace Aggregate.Registered
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Circuit.Rounds Aggregate.Outer Digest.Family
open Aggregate.Flat (shape single single_of testBit_sum flat_len digitsOf addr half)
open Aggregate.Flat3 (Plan FollowsQ nine five andThen Srt Val Log Tx cv dig Yields Spends Bare tabOf hist ends_bind')
open Aggregate.Iop.Fields (K)
open Aggregate.Reader (Nw cut cut_at cut_whole NoSend wordsOf)
open Common (Bytes)

variable {E : Type} [Field E] [Algebra K E] [Fintype E] [CharP E 2] {c : Coins E} [Fact (c.hw ≤ 8)]

/-- The numbers of the systems of a category. -/
def Shapes (c : Coins E) : Prop := (∀ y ∈ c.classes, let P := pubOf (y, true) 0 0 []
    let ss := frontSteps c P ++ backSteps c y P; let p := trees c y P
    single (ss.map shape) = true ∧ ((ss.map shape).all fun x => x.2 ≤ if x.1 then 8192 else 208) = true ∧
      WordReading.rounds ss ≤ 1024 ∧ (frontGrinds c y P).length + ((backGrinds c y P).length + p.cost 0) ≤ 2 ^ 14 ∧
      p.trees ≤ 241 ∧ (∀ i < p.trees, p.depth i ≤ 32 ∧ p.round i < WordReading.rounds ss ∧ (p.round i = 0 ↔ i < 2) ∧
        (∀ j < p.trees, p.round i = p.round j → i = j ∨ i < 2) ∧ p.width i ≤ 2 ^ 14) ∧
      ((List.range p.trees).map fun i => 2 ^ (p.depth i + 1) - 1).sum ≤ 2 ^ 30 ∧
      (y.n, y.r, y.top) ∈ [(6, 4, 68), (8, 5, 70), (10, 6, 70), (12, 7, 71), (14, 9, 71)]) ∧
  ∀ z ∈ c.systems, ∀ n ∈ [6, 8, 10, 12, 14], ∀ r : Bool,
    z.1 = (c.byte + n + if r then 0 else 32) % 256 → z.2.1.n = n ∧ z.2.2 = r
/-- What the proofs take of a category. -/
structure Good (c : Coins E) : Prop where
  ok : c.Ok
  lines : ∀ y ∈ c.classes, Lines c (Fintype.card E) y
  shapes : Shapes c
  listed : ∀ y ∈ c.classes, y ∈ classes3 ++ classes1

variable (hc : Good c) {b : ℕ} {y : Sys × Bool}
omit [CharP E 2] [Fact (c.hw ≤ 8)] [Field E] [Algebra K E] [Fintype E] in
theorem mem_of_lookup (h : c.systems.lookup b = some y) : (b, y) ∈ c.systems := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h
  rw [e]; simp
omit [CharP E 2] [Fact (c.hw ≤ 8)] [Field E] [Algebra K E] [Fintype E] in
theorem class_of (h : (b, y) ∈ c.systems) : y.1 ∈ c.classes := by
  obtain ⟨z, hz, h⟩ := List.mem_flatMap.1 h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact hz
theorem fit_of (ss : List Step) (h : ((ss.map shape).all fun x => x.2 ≤ if x.1 then 8192 else 208) = true) :
    AllFit 8192 208 ss := fun s hs => by
  have := List.all_eq_true.1 h _ (List.mem_map_of_mem hs)
  cases s <;> simpa [shape, Step.Fits] using this
theorem follows_andThen [Flat3.Frame] {R A : Type} {k : A → Iop R Unit} {rest} (hk : ∀ a, FollowsQ (k a) rest) :
    ∀ {q : Iop R A} {ss}, FollowsQ q ss → FollowsQ (andThen q k) (ss ++ rest)
  | .done none, ss, _ => by rw [andThen, FollowsQ]; trivial
  | .done (some a), ss, h => by obtain rfl : ss = [] := by cases ss <;> exact h
                                exact hk a
  | .send _ _, _, h => by
    obtain ⟨d, ss, rfl, h1, h2⟩ := Flat3.fq_send h
    exact ⟨rfl, h1, fun m => follows_andThen hk (h2 m)⟩
  | .commit _ _ _, _, h => by
    obtain ⟨d, ss, rfl, h1, h2, h3⟩ := Flat3.fq_commit h
    exact ⟨rfl, h1, h2, fun m => follows_andThen hk (h3 m)⟩
  | .chal _ _ _, _, h => by
    obtain ⟨d, ss, rfl, h1, h2⟩ := Flat3.fq_chal h
    exact ⟨⟨rfl, h1⟩, fun m => follows_andThen hk (h2 m)⟩
  | .read _ _ _ _, _, h => Flat3.followsQ_read fun _ => follows_andThen hk (Flat3.fq_read h _)

include hc in
theorem reader_ok (hm : (b, y) ∈ c.systems) : (reader c y).Ok (F := frame c) c.κ 1024 (2 ^ 30) := by
  letI := frame c
  have hy := class_of hm
  obtain ⟨-, q1, q2, -, q3, q4, q5, -⟩ := hc.shapes.1 _ hy
  have fit (m) (ok : (pubAt c y m).Ok) : Fits y.1 (pubAt c y m) := ⟨ok, rfl, rfl, rfl, rfl⟩
  refine ⟨fun _ => ⟨rfl, rfl, rfl⟩, ⟨show 2 ≤ 3 + _ by omega, q3⟩, ⟨le_rfl, fun i hi => (q4 i hi).2.2.1⟩,
    fun i hi => ⟨(q4 i hi).1, (q4 i hi).2.1, (q4 i hi).2.2.2.1⟩, ⟨q2, by norm_num⟩, q5, fit_of _ q1,
    fun l m => ?_, fun l m => ?_, fun l m ws f hw hn => ?_⟩ <;> simp only [reader] <;> split_ifs with ok
  · exact follows_andThen (follows_back hc.ok hy _) (follows_front (fit m ok))
  · rw [FollowsQ]; trivial
  · exact keeps_whole hc.ok hy (fit m ok) _
  · trivial
  · refine whole_doomed hc.ok hy (fit m ok) (hc.lines _ hy) fun t ht => ?_
    simp only [hw 0 two_pos, hw 1 one_lt_two] at ht ⊢
    obtain ⟨L, h⟩ := not_forall.1 (hn t ht)
    exact ⟨L, Classical.not_imp.1 h⟩
  · trivial

include hc in
theorem rules : Rules (gameOf c) (nums c) := Flat3.rules (F := frame c) (by unfold Coins.κ; positivity) fun b r hr => by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hr
  exact reader_ok hc (mem_of_lookup hy)
include hc in
theorem zero_first (b : Cls) : ∀ i ∈ ((gameOf c).V b).commits 0, i = 0 := fun i hi => by
  letI := frame c
  cases hy : c.systems.lookup b.val with
  | none => simp [gameOf, Flat3.game, hy, idle] at hi
  | some y =>
    rw [gameOf, Flat3.game_some (c := reader c y) (by rw [hy]; rfl)] at hi
    have ok := reader_ok hc (mem_of_lookup hy)
    obtain ⟨j, hj, e, e'⟩ := Flat3.commits_spec ok hi
    obtain rfl : j = 0 := (frame c).apart (hj.trans_le ok.trees.2) (by norm_num) e
    exact Fin.ext e'

/-! ## The first message gives the statement back -/

variable {x : Claim}
/-- The same claim with a message for each index. -/
def Claim.flat (x : Claim) : Flat.Claim := ⟨x.keys, x.signers, fun _ => x.message, false⟩
theorem count_le (hx : x.Sized) : #x.signers ≤ x.keys.length := (card_le_card hx.2.2.1).trans_eq (card_range _)
theorem indices (hx : x.Sized) : x.keys.length ≤ 2 ^ x.n ∧ x.n ∈ [6, 8, 10, 12, 14] ∧ (x.keys.length ≤ 1024 → x.n ≤ 10) := by
  have := hx.1
  simp only [Claim.n, List.find?_cons]
  repeat' split
  all_goals simp_all <;> omega
theorem digest_le (n r) : digestWords n r ≤ 10496 := by
  have : 2 ^ (cutOf n).lc ≤ 2 := by unfold cutOf; split_ifs <;> decide
  unfold digestWords
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ this) ((Nat.sub_le _ _).trans (Nat.sub_le _ _))).trans (by norm_num)
theorem known_length (named) : (x.known named).length = 29 + (x.keys.length + 63) / 64 + named.length + x.ct.length := by
  simp only [Claim.known, List.length_append, List.length_cons, List.length_map, List.length_range]
  omega

omit [CharP E 2] [Field E] [Algebra K E] [Fintype E] in
theorem read_known (hx : x.Sized) (hct : x.ct.length = digestWords y.1.n y.2) {named tail : List Word}
    (hn : named.length = 8 + c.hw) (ht : tail.length = 4 + c.hw) : let m := cut (x.known named ++ tail)
    pubAt c y m = pubOf y #x.signers x.index x.ct ∧ wordsAt c m = sw x.message ∧
      ∀ j < 8 + c.hw, m.at (past m + 1 + j) = named.getD j 0 := by
  have h1 := hx.1
  have h2 := count_le hx
  have h3 := hct ▸ digest_le _ _
  have h4 : c.hw ≤ 8 := Fact.out
  intro m
  have whole : m.1 = x.known named ++ tail := cut_whole (by rw [List.length_append, known_length]; unfold Nw; omega)
  clear_value m
  let nk := x.keys.length
  let ws := (List.range 27).map fun i => (sw x.message i).toFin
  have a0 : (m.at 0).val = nk := by
    rw [Words.at, whole]; exact Nat.mod_eq_of_lt (by omega)
  have a1 : ∀ i < nk, (m.at (1 + i / 64)).val.testBit (i % 64) = decide (i ∈ x.signers) := fun i hi => by
    rw [Words.at, whole, Claim.known, List.append_assoc, List.cons_append, Nat.add_comm 1, List.getD_cons_succ,
      List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_map, List.getElem_range, Fin.val_ofNat, Nat.mod_eq_of_lt (testBit_sum _ 64).1, (testBit_sum _ 64).2,
      Nat.div_add_mod]
    simp [Nat.mod_lt]
  have e : past m = 1 + (nk + 63) / 64 := by rw [past, a0]
  have after : m.1.drop (past m) = .ofNat _ #x.signers :: (named ++ (ws ++ (x.ct ++ tail))) := by
    rw [whole, Claim.known, List.append_assoc, e]
    exact (List.drop_left' (by simp [nk]; omega)).trans (by simp [ws])
  have at' : ∀ i, m.at (past m + i) = (.ofNat _ #x.signers :: (named ++ (ws ++ (x.ct ++ tail)))).getD i 0 := fun i => by
    rw [← after, Words.at, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have a2 : (m.at (past m)).val = #x.signers := by
    rw [← Nat.add_zero (past m), at']; exact Nat.mod_eq_of_lt (by omega)
  have a4 : (m.1.drop (past m + 36 + c.hw)).take (digestWords y.1.n y.2) = x.ct := by
    rw [Nat.add_assoc, ← List.drop_drop, after, show 36 + c.hw = 8 + c.hw + 27 + 1 by omega, List.drop_succ_cons,
      ← List.append_assoc, List.drop_left' (by simp [ws, hn]), ← hct, List.take_left]
  have idx : (fun i => i < nk ∧ (m.at (1 + i / 64)).val.testBit (i % 64) = true) = (· ∈ x.signers) := funext fun i =>
    propext ⟨fun h => by simpa [a1 i h.1] using h.2, fun h =>
      have := mem_range.1 (hx.2.2.1 h); ⟨this, by simpa [a1 i this] using h⟩⟩
  refine ⟨?_, funext fun i => ?_, fun j hj => ?_⟩
  · rw [pubAt, a0, a2, idx, a4, pubOf, pubOf]
    congr 1
    exact funext fun j => ite_congr rfl (fun hj => (Flat.index_nth (x := x.flat) hj).1) fun _ => rfl
  · rw [wordsAt]
    split_ifs with hi
    · rw [show past m + 9 + c.hw + i = past m + (8 + c.hw + i + 1) by omega, at', List.getD_cons_succ,
        List.getD_append_right _ _ _ _ (by omega), hn, Nat.add_sub_cancel_left, List.getD_append _ _ _ _ (by simpa [ws])]
      simp [ws, hi]
    · exact (List.getD_eq_default _ _ (by simp [selWords]; omega)).symm
  · rw [Nat.add_assoc, Nat.add_comm 1, at', List.getD_cons_succ, List.getD_append _ _ _ _ (by omega)]

include hc in
theorem fits (hx : x.Sized) (hy : c.systems.lookup (byte c x).val = some y) :
    y.1.n = x.n ∧ y.2 = x.rounded ∧ Fits y.1 (pubOf y #x.signers x.index x.ct) := by
  have m := class_of (mem_of_lookup hy)
  have e := hc.shapes.2 _ (mem_of_lookup hy)
  obtain ⟨s1, s2, -⟩ := indices hx
  obtain ⟨e1, e2⟩ := e _ s2 x.rounded rfl
  replace e1 : y.1.n = x.n := e1
  replace e2 : y.2 = x.rounded := e2
  refine ⟨e1, e2, ⟨(hc.shapes.1 _ m).2.2.2.2.2.2.2, card_pos.2 hx.2.1, ?_, fun j hj => ?_⟩, rfl, rfl, rfl, rfl⟩
  · show #x.signers + (if y.2 then (cutOf y.1.n).es else 0) ≤ 2 ^ y.1.n
    have := count_le hx
    rw [e1, e2]
    split_ifs with h
    · exact of_decide_eq_true h
    · omega
  · show (if j < #x.signers then x.index j else 0) < 2 ^ y.1.n
    rw [if_pos (show j < #x.signers from hj), e1]
    exact (mem_range.1 (hx.2.2.1 (Flat.index_nth (x := x.flat) hj).2)).trans_le s1

/-! ## The bound -/

include hc in
theorem run_costs {y : Sys × Bool} (hy : y.1 ∈ c.classes) {s posn ct} (hP : Fits y.1 (pubOf y s posn ct)) (w rg) :
    Spends (F := frame c) (run c y.1 (pubOf y s posn ct) w rg) (2 ^ 14) := by
  letI := frame c
  set P := pubOf y s posn ct
  have two : ∀ a roots r n o, (trees c y.1 P).Keeps (back c y.1 P w a) r n o → n ≤ (trees c y.1 P).trees →
      Spends (Flat3.absorb (c.absorbed P.n a.link.1) >>= fun _ => playOn (trees c y.1 P) (fun _ _ t => Flat3.need (t.rest = []) t)
        (back c y.1 P w a) (backSteps c y.1 P) (backGrinds c y.1 P) roots)
        ((backGrinds c y.1 P).length + (trees c y.1 P).cost o) := fun a roots r n o hK hn =>
    (Flat3.spends_absorb _).bind0 fun _ _ => (spends_on (k := fun u => .done (some u)) (n := 0) (r := r) (c := n) (o := o)
      (fun _ _ _ _ _ _ _ t => Flat3.spends_need _ t) (by rwa [Flat3.andThen_done]) hn).mono (by omega) fun _ h => h
  exact ((Flat3.spends_recv _).bind0 fun _ _ => spends_on two (keeps_whole hc.ok hy hP w) (show 2 ≤ 3 + _ by omega)).mono
    (hc.shapes.1 _ hy).2.2.2.1 fun _ h => h

variable (c) in
/-- The same verifier with the tests read from the list. -/
def held (x : Pairs × Claim) (π : List Word × List Word) : Common.Prog (In c) (fun _ => Val) Prop :=
  letI := frame c
  (c.systems.lookup (byte c x.2).val).elim (.ret False) fun y =>
  .ask (none, .keys x.2.hashes) fun name =>
  (keyed c 0 (cv name) (register ((x.2.listed x.1).leaf x.2.n) 23 0)).bind fun rg =>
  let header := x.2.header (List.ofFn (cv name) ++ List.ofFn rg)
  .ask (none, .keys (cut (1 :: header))) fun id => .ask (none, .keys (cut (1 :: π.1))) fun id' =>
  if x.2.Sized ∧ π.1.length = header.length ∧ cv id' = cv id then
    let known := x.2.known ((π.1.drop 1).take (8 + c.hw))
    .ask (none, .round (byte c x.2) 0 0 (cut known)) fun st =>
    keyed c (cv st) (fun j => π.1.getD (1 + j) 0) ((· ≠ none) <$> run c y.1 (pubOf y #x.2.signers x.2.index x.2.ct)
      (sw x.2.message) (fun j => π.1.getD (9 + j) 0) ⟨⟨byte c x.2, none, 0, known⟩, π.2, fun _ _ => none, fun _ => none⟩)
  else .ret False

theorem calls_ask {Q α : Type} {R : Q → Type} {x : Q} {k : R x → Common.Prog Q R α} {n : ℕ} (h : 1 ≤ n)
    (hk : ∀ r, (k r).Calls (fun _ => true) (n - 1)) : (Common.Prog.ask x k).Calls (fun _ => true) n := ⟨h, hk⟩
theorem ends_ask {C V α : Type} {R : Compressed.DB C V} {x : C} {k : V → Common.Prog C (fun _ => V) α} {a} :
    Outer.Ends R (.ask x k) a ↔ ∃ v, R x = some v ∧ Outer.Ends R (k v) a := Iff.rfl

include hc in
attribute [local irreducible] register run in
theorem held_calls (x π) : (held c x π).Calls (fun _ => true) (2 ^ 25) := by
  letI := frame c
  unfold held
  cases hy : c.systems.lookup (byte c x.2).val with
  | none => trivial
  | some y =>
    simp only [Option.elim_some]
    refine calls_ask (by norm_num) fun name => Aggregate.calls_mono (a := 2 ^ (23 + 1) - 1 + (2 ^ 14 + 3)) (Aggregate.calls_bind
      (calls_via _ (calls_of_register _ 23 0)) fun rg => ⟨by norm_num, fun _ => ⟨by norm_num, fun _ => ?_⟩⟩) (by norm_num)
    beta_reduce
    split_ifs with hx
    · exact ⟨by norm_num, fun _ => calls_via _ (Aggregate.calls_bind (b := 0) (f := fun a => .ret (a ≠ none))
        (run_costs hc (class_of (mem_of_lookup hy)) (fits hc hx.1 hy).2.2 _ _ _).calls fun _ => trivial)⟩
    · trivial

omit [CharP E 2] [Fact (c.hw ≤ 8)] [Algebra K E] in
theorem steps_eq (y : Sys × Bool) (s posn ct) : frontSteps c (pubOf y s posn ct) ++ backSteps c y.1 (pubOf y s posn ct) =
    frontSteps c (pubOf (y.1, true) 0 0 []) ++ backSteps c y.1 (pubOf (y.1, true) 0 0 []) := rfl

include hc in
attribute [local irreducible] Pub.first Pub.second Rows.trees back backSteps backGrinds playOn in
/-- An accepted run is accepted in the game. -/
theorem run_accepted (hx : x.Sized) (hy : c.systems.lookup (byte c x).val = some y) {D : Log (F := frame c)} {name : Val}
    (hid : D (.keys x.hashes) = some name) {rg : Flat3.Dig (F := frame c)} {π} {T' : Tx (F := frame c)}
    (h : letI := frame c; Yields D (run c y.1 (pubOf y #x.signers x.index x.ct) (sw x.message) rg)
      ⟨⟨byte c x, none, 0, x.known (List.ofFn (cv name) ++ List.ofFn rg)⟩, π, fun _ _ => none, fun _ => none⟩ () T') :
    letI := frame c; (π.take (4 + c.hw)).length = 4 + c.hw ∧ ∃ ch : Chain Srt, ch.cls = byte c x ∧
      ch.start = .first (byte c x) (cut (x.known (List.ofFn (cv name) ++ List.ofFn rg) ++ π.take (4 + c.hw))) ∧
      (gameOf c).Accepted D ⟨ch, cut T'.link.msg, x.hashes, T'.rows, T'.nodes⟩ := by
  letI := frame c
  have hm := mem_of_lookup hy
  have hy' := class_of hm
  obtain ⟨e1, e2, fit⟩ := fits hc hx hy
  have hct : x.ct.length = digestWords y.1.n y.2 := by rw [e1, e2]; exact hx.2.2.2.2.1
  set P := pubOf y #x.signers x.index x.ct with hP
  set named := List.ofFn (cv name) ++ List.ofFn rg
  obtain ⟨q0, q1, -, -, q3, q4, -⟩ := hc.shapes.1 _ hy'
  have sm : (trees c y.1 P).Small := ⟨q3, fun i hi => ⟨(q4 i hi).1, by
    by_cases e : i = 1
    · have : 2 ^ y.1.n ≤ 2 ^ 14 := Nat.pow_le_pow_right two_pos (hc.ok.2 _ hy').2.2.2.2.1
      have : y.1.cols P.slots ≤ 2 ^ y.1.t₁.kappa := Sys.cols_le _ (hc.ok.2 _ hy').2.2.1 fit.1.2.2.1
      have : 2 ^ y.1.t₁.kappa ≤ 2 ^ y.1.n := Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)
      subst e
      show y.1.cols P.slots ≤ _
      unfold Nw; omega
    · exact le_trans (le_of_eq (by simp [trees, Sys.width, e])) ((q4 i hi).2.2.2.2.trans (by unfold Nw; omega))⟩⟩
  rw [run] at h
  obtain ⟨w, t1, h1, h2⟩ := Flat3.yields_bind.1 h
  obtain ⟨l1, f1, r1, n1, rfl, -⟩ := Flat3.yields_recv h1
  refine ⟨l1, ?_⟩
  have st : frontSteps c P ++ backSteps c y.1 P = frontSteps c (pubOf (y.1, true) 0 0 []) ++
      backSteps c y.1 (pubOf (y.1, true) 0 0 []) := steps_eq _ _ _ _
  obtain ⟨f, f'⟩ := allFit_append.1 (st ▸ fit_of _ q1 : AllFit 8192 208 (frontSteps c P ++ backSteps c y.1 P))
  have sg : Single (frontSteps c P ++ backSteps c y.1 P) := st ▸ single_of _ q0
  have nx : ∀ a roots, Runs D (trees c y.1 P) T' (Flat3.absorb (c.absorbed P.n a.link.1) >>= fun _ => playOn (trees c y.1 P)
      (fun _ _ t => Flat3.need (t.rest = []) t) (back c y.1 P (sw x.message) a) (backSteps c y.1 P) (backGrinds c y.1 P) roots)
      (back c y.1 P (sw x.message) a) (backSteps c y.1 P) roots := fun a roots => runs_absorb _ (by unfold backSteps; trivial) (by
    have := runs_on (D := D) (T := T') sm (k := fun u => .done (some u)) (rest := []) (fun _ roots => runs_end roots)
      (follows_back hc.ok hy' (sw x.message) a) f' (by rw [List.append_nil]; exact Reader.single_right sg)
      (gs := backGrinds c y.1 P) (roots := roots)
    rwa [Flat3.andThen_done, List.append_nil] at this)
  have kp : (trees c y.1 P).Keeps (andThen (front c y.1 P) (back c y.1 P (sw x.message))) (hist D t1.link).length 2 0 := by
    rw [f1]; exact keeps_whole hc.ok hy' fit _
  have br : ∀ tr, Bare t1 tr := fun _ => ⟨fun _ => by rw [r1], fun _ _ => by rw [n1]⟩
  obtain ⟨a2, g4, s4, p4⟩ := runs_on sm nx (follows_front fit) f sg t1 2 0 (.inl trivial) kp (show 2 ≤ 3 + _ by omega)
    (fun _ _ _ => br _) h2
  obtain ⟨y0, a0⟩ := first_round sm nx (follows_front fit) f sg kp (show 2 ≤ 3 + _ by omega) (fun _ _ _ => br _) h2
  rw [f1] at a0 a2 g4
  rw [show frontSteps c P ++ backSteps c y.1 P = (reader c y).steps from st.trans (steps_eq y 0 0 []).symm] at a2 g4
  have ln : named.length = 8 + c.hw := by
    simp only [named, List.length_append, List.length_ofFn]; rfl
  obtain ⟨d1, d2, d3⟩ := read_known (c := c) hx hct ln l1
  have h1' := hx.1
  have h3' := hct ▸ digest_le _ _
  have h4' : c.hw ≤ 8 := Fact.out
  have lw : (x.known named ++ π.take (4 + c.hw)).length = (x.known named).length + (4 + c.hw) := by
    rw [List.length_append, l1]
  have pl : (reader c y).plan (cut (x.known named ++ π.take (4 + c.hw))) = trees c y.1 P := congrArg (trees c y.1) d1
  refine Flat3.accepted (c := reader c y) (v := 0) (by rw [hy]; rfl) (reader_ok hc hm) hid
    (by rw [lw, known_length]; unfold Nw; omega) (fun j => (d3 j (by omega)).trans (by
      rw [List.getD_append _ _ _ _ (by simp)]; simp [-List.ofFn_succ])) a0
    (by rw [show (reader c y).check x.hashes _ = listing c y.1 P (sw x.message) by
      simp only [reader, d1, d2]; exact if_pos fit.1]; exact a2) g4
    (by rw [pl]; exact fun tr e => (br tr).same (s4 tr fun i _ hi => e i hi)) ?_
  rw [pl]
  refine fun i hi => (p4 i (Nat.zero_le _) hi).imp_right fun ⟨rt, c1, c2, c3⟩ => ⟨rt, c1, fun e j => ?_, c3⟩
  have : j.val < c.hw := j.2
  rw [c2 e]
  beta_reduce
  obtain rfl | rfl : i = 0 ∨ i = 1 := by have : i < 2 := e; omega
  · rw [if_pos rfl, if_neg (show ¬ (frame c).tree 0 = 1 from (by decide : ¬ (0 : Compile.Tree) = 1))]
    refine Eq.trans ?_ ((congrArg _ (Nat.add_assoc (past _ + 1) 8 j)).trans (d3 _ (Nat.add_lt_add_left this 8))).symm
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  · rw [if_neg one_ne_zero, if_pos (by rfl), cut_at _ (by rw [lw, known_length]; unfold Nw; show _ - c.hw + _ < _; omega), lw,
      List.getD_append_right _ _ _ _ (by show _ ≤ _ - c.hw + _; omega)]
    exact congrArg (List.getD _ · 0) (by show _ = _ - c.hw + _ - _; omega)

theorem move_of_register [Flat3.Frame] {R R' : Log} (hl : ∀ i r v, R (.leaf 0 i r) = some v → R' (.leaf 0 i r) = some v)
    (hn : ∀ h i a b v, R (.node ⟨0, h, i⟩ a b) = some v → R' (.node ⟨0, h, i⟩ a b) = some v) {rows} :
    ∀ {h i d}, Outer.Ends R (register rows h i) d → Outer.Ends R' (register rows h i) d
  | 0, _, _, ⟨u, hu, e⟩ => ⟨u, hl _ _ _ hu, e⟩
  | _ + 1, _, _, he => by
    obtain ⟨a, ha, he⟩ := ends_bind'.1 he
    obtain ⟨b, hb, u, hu, e⟩ := ends_bind'.1 he
    exact ends_bind'.2 ⟨a, move_of_register hl hn ha, ends_bind'.2 ⟨b, move_of_register hl hn hb, u, hn _ _ _ _ _ hu, e⟩⟩

theorem header_facts (hx : x.Sized) (named : List Word) : (x.header named).length ≤ 3585 + named.length ∧
    ((x.header named).drop 1).take named.length = named := by
  have h1 := hx.1
  have h2 : x.n ≤ 14 := by have := (indices hx).2.1; simp at this; omega
  have := Nat.mul_le_mul h2 h1
  unfold Claim.header
  dsimp only
  split_ifs <;> simp <;> omega

omit [CharP E 2] [Fact (c.hw ≤ 8)] in
/-- The digits of a witness unpack to valid signatures and open the digest. -/
theorem holds_of (hx : x.Sized) (e1 : y.1.n = x.n) (e2 : y.2 = x.rounded) {T : Pairs} {z}
    (hw : Witness c (pubOf y #x.signers x.index x.ct) (x.listed T) (sw x.message) z) :
    x.Holds T fun i => Decode.blk (z (x.rank i)) := by
  have posn : ∀ j < #x.signers, (pubOf y #x.signers x.index x.ct).index j = x.index j ∧ x.index j < x.keys.length :=
    fun j hj => ⟨if_pos hj, mem_range.1 (hx.2.2.1 (Flat.index_nth (x := x.flat) hj).2)⟩
  have here := fun j hj => not_not.1 fun h => Proof.absent x T _ j _ h (hw.1.1 j hj).2
  refine ⟨fun i hi => ?_, ?_, fun i hi => ?_⟩
  pick_goal 3
  · obtain ⟨r1, r2⟩ := Flat.index_rank (x := x.flat) hi
    have := here _ r1
    rwa [(posn _ r1).1, show x.index _ = i from r2] at this
  · obtain ⟨r1, r2⟩ := Flat.index_rank (x := x.flat) hi
    have := valid hx (here _ r1) (in_slot c.Y r1 _ ▸ hw.2 _ r1) (hw.1.1 _ r1).1 (hw.1.1 _ r1).2
    rwa [(posn _ r1).1, show x.index _ = i from r2] at this
  · obtain ⟨o1, o2⟩ := opens_member (k := x.size) (M := fun j => (T (addr (x.key (x.index j)))).getD 0) (D := x.value)
      (by show cutOf y.1.n = _; rw [e1, Claim.size, cutOf]; split_ifs <;> rfl) hw.1.2
      (fun h j hj t => by
        show (x.listed T).mat h _ t = _
        rw [(posn j hj).1]
        simp [Claim.listed, (posn j hj).2])
      (fun h g v => by fin_cases h <;> simp [pubOf, Claim.value, Flat.half, e1, e2])
    refine ⟨fun i hi => o1 _ (mem_range.2 (Flat.index_rank (x := x.flat) hi).1), fun t g u a ha => ?_⟩
    obtain ⟨τ, t1, t2⟩ := o2 t g u a ha
    refine ⟨τ, t1, t2.trans (congrFun (congrFun (congrFun (Eq.symm ?_) t) g) u)⟩
    exact sum_nbij' x.rank x.index (fun i hi => mem_range.2 (Flat.index_rank (x := x.flat) hi).1)
      (fun j hj => (Flat.index_nth (x := x.flat) (mem_range.1 hj)).2) (fun i hi => (Flat.index_rank (x := x.flat) hi).2)
      (fun j hj => Flat.rank_index (x := x.flat) (mem_range.1 hj)) fun i hi => by
        simp only [show x.index (x.rank i) = i from (Flat.index_rank (x := x.flat) hi).2]; rfl

theorem serves : Decoded := by
  simp only [Decoded, Decode.Serves, Decode.Priced]
  decide +kernel
theorem decodes : ∀ y ∈ classes3 ++ classes1, let mu := y.n + 13; let l := y.level
    mu - l.k = y.first.n ∧ l.k ≤ mu ∧ l.k ≤ 2 ^ (mu - l.k) ∧ mu - l.k + l.rate ≤ 27 ∧
      rowsOf mu l * degOf mu l < (l.A - 1) ^ 2 ∧ l.A - 1 ≤ rowsOf mu l ∧ y.first.n = y.lo + 13 ∧ y.lo ≤ y.n := by
  decide +kernel
/-- A table near the word is in the decoder's list. -/
theorem near_lam {y : Sys} (hm : y ∈ classes3 ++ classes1) {s : ℕ} (hs : s ≤ 2 ^ y.n) {f a : Tab K} (ha : a ∈ y.near₁ s f) :
    (fun i => a (i / 2 ^ y.first.n) (i % 2 ^ y.first.n)) ∈
      Candidates Fields.cm (y.n + 13) y.level fun r c => if c < y.cols s then f r c else 0 := by
  obtain ⟨e0, e1, -, -, -, -, -, e3⟩ := decodes _ hm
  have := Decode.near_lam (range_subset_range.2 (y.cols_le e3 hs)) ha
  rw [show y.t₁.group.kappa + y.t₁.group.logMsg = y.n + 13 from ((Nat.sub_eq_iff_eq_add' e1).1 e0).symm] at this
  simp only [mem_range] at this
  exact this
theorem slot_flat {y : Sys} (h : y.first.n = y.lo + 13) (a : Tab K) : (y.slot fun c k => a ((c * 2 ^ y.first.n + k) / 2 ^ y.first.n)
    ((c * 2 ^ y.first.n + k) % 2 ^ y.first.n)) = y.slot a :=
  funext₂ fun j i => ite_congr rfl (fun hi => congrArg (fun x => BitVec.ofNat 64 (wordNat Fields.β x))
    (Decode.flat_at a h hi _ j)) fun _ => rfl

theorem of_range (B S : ℕ) : ∀ m, Nat.ofDigits B ((List.range m).map fun a => S / B ^ a % B) = S % B ^ m
  | 0 => by simp [Nat.mod_one]
  | m + 1 => by
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, of_range B S m, Nat.mod_pow_succ]; simp
theorem sum_lt (B : ℕ) (f : ℕ → ℕ) : ∀ N, (∀ i < N, f i < B) → ∑ i ∈ range N, f i * B ^ i < B ^ N
  | 0, _ => by simp
  | N + 1, h => by
    have := sum_lt B f N fun i hi => h i (by omega)
    have := Nat.mul_le_mul_right (B ^ N) (h N (by omega) : f N + 1 ≤ B)
    rw [sum_range_succ, pow_succ]; nlinarith
theorem digit_of (B : ℕ) (f : ℕ → ℕ) (j : ℕ) : ∀ N, (∀ i < N, f i < B) → j < N → (∑ i ∈ range N, f i * B ^ i) / B ^ j % B = f j
  | N + 1, h, hj => by
    have l := sum_lt B f N fun i hi => h i (by omega)
    have p : 0 < B := by have := h N (by omega); omega
    rw [sum_range_succ]
    obtain rfl | hj := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj)
    · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt l, zero_add, Nat.mod_eq_of_lt (h _ (by omega))]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hj
      rw [show f (j + k + 1) * B ^ (j + k + 1) = f (j + k + 1) * B ^ k * B * B ^ j by ring,
        Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]
      exact digit_of B f j _ (fun i hi => h i (by omega)) hj

theorem reads {x : Claim} (h1 : x.keys.length ≤ 2 ^ 14) (named : List Word) : countOf (x.header named) = x.keys.length ∧
    ∀ i < x.keys.length, labelOf (x.header named) named.length x.n i = sInf {j | addr (x.key j) = addr (x.key i)} := by
  have hn : x.keys.length ≤ 2 ^ x.n := by
    simp only [Claim.n, List.find?_cons]
    repeat' split
    all_goals simp_all
  unfold Claim.header
  dsimp only
  split_ifs with h
  all_goals unfold countOf labelOf
  · simp only [List.getD_cons_zero, Fin.val_ofNat]
    exact ⟨by omega, fun i hi => by rw [if_pos (by omega), h i hi]⟩
  · simp only [List.cons_append, List.getD_cons_zero, Fin.val_ofNat]
    refine ⟨by omega, fun i hi => ?_⟩
    rw [if_neg (by omega), Nat.add_comm 1, List.drop_succ_cons, List.drop_left, List.map_map]
    have lt : ∀ i < x.keys.length, sInf {j | addr (x.key j) = addr (x.key i)} < 2 ^ x.n := fun i hi =>
      (Nat.sInf_le (s := {j | addr (x.key j) = addr (x.key i)}) (m := i) rfl).trans_lt (hi.trans_le hn)
    simp only [pow_mul]
    have := of_range (2 ^ 64) (∑ i ∈ range x.keys.length, sInf {j | addr (x.key j) = addr (x.key i)} * (2 ^ x.n) ^ i)
      ((x.n * x.keys.length + 63) / 64)
    rw [Nat.mod_eq_of_lt ((sum_lt _ _ _ lt).trans_le (by
      rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)))] at this
    rw [show List.map (Fin.val ∘ _) _ = _ from List.map_congr_left fun a _ => Fin.val_ofNat _ _, this]
    exact digit_of _ _ _ _ lt hi

/-- Equal labels are equal addresses. -/
theorem label_iff (x : Claim) (i j : ℕ) :
    sInf {k | addr (x.key k) = addr (x.key i)} = sInf {k | addr (x.key k) = addr (x.key j)} ↔
      addr (x.key i) = addr (x.key j) := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have a := Nat.sInf_mem (s := {k | addr (x.key k) = addr (x.key i)}) ⟨i, rfl⟩
  have b := Nat.sInf_mem (s := {k | addr (x.key k) = addr (x.key j)}) ⟨j, rfl⟩
  rw [h] at a
  exact (show _ = _ from a).symm.trans b

omit [Field E] [Algebra K E] [Fintype E] [CharP E 2] [Fact (c.hw ≤ 8)] in
/-- Under the true header the check sees the claim's own sizes. -/
theorem seen_eq {x : Claim} (h : x.keys.length ≤ 2 ^ 14) (named) : let v := x.seen (x.header named)
    v.keys.length = x.keys.length ∧ v.n = x.n ∧ v.rounded = x.rounded ∧ byte c v = byte c x ∧ v.known = x.known := by
  intro v
  have len : v.keys.length = x.keys.length := List.length_replicate.trans (reads h named).1
  have en : v.n = x.n := by unfold Claim.n; rw [len]
  have er : v.rounded = x.rounded := by unfold Claim.rounded; rw [en]; rfl
  exact ⟨len, en, er, by unfold byte; rw [en, er], by funext l; unfold Claim.known; rw [len]; rfl⟩
omit [Field E] [Algebra K E] [Fintype E] [CharP E 2] [Fact (c.hw ≤ 8)] in
theorem tests_of {x : Claim} (hx : x.Sized) {named} (ln : named.length = 8 + c.hw) :
    Tests c (x.seen (x.header named)) (x.header named) := by
  obtain ⟨len, en, er, -, -⟩ := seen_eq (c := c) hx.1 named
  have h1 := hx.1
  unfold Tests
  rw [len, en, er]
  refine ⟨h1, ?_, ?_, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, fun a ha b hb e => hx.2.2.2.2.2.1 ha hb ?_⟩
  · unfold Claim.header; dsimp only
    split_ifs <;> simp only [List.cons_append, List.getD_cons_zero, Fin.val_ofNat] <;> omega
  · unfold Claim.header; dsimp only
    split_ifs
    · simp only [List.getD_cons_zero, Fin.val_ofNat, List.length_cons, ln]
      rw [show x.keys.length % 2 ^ 64 / 2 ^ 32 = 0 by omega]; omega
    · simp only [List.cons_append, List.getD_cons_zero, Fin.val_ofNat, List.length_cons, List.length_append,
        List.length_map, List.length_range, ln]
      rw [show (x.keys.length + 2 ^ 32) % 2 ^ 64 / 2 ^ 32 = 1 by omega]; omega
  · rw [← ln, (reads h1 named).2 a (mem_range.1 (hx.2.2.1 ha)), (reads h1 named).2 b (mem_range.1 (hx.2.2.1 hb))] at e
    exact (label_iff x a b).1 e

theorem n_le (v : Claim) : v.n ≤ 14 := by
  simp only [Claim.n, List.find?_cons]
  repeat' split
  all_goals simp
include hc in
theorem fits' {v : Claim} {cb y} (hv : Tests c v cb) (hy : c.systems.lookup (byte c v).val = some y) :
    Fits y.1 (pubOf y #v.signers v.index v.ct) := by
  have s : v.keys.length ≤ 2 ^ v.n ∧ v.n ∈ [6, 8, 10, 12, 14] := by
    have := hv.1
    simp only [Claim.n, List.find?_cons]
    repeat' split
    all_goals simp_all <;> omega
  obtain ⟨e1, e2⟩ := hc.shapes.2 _ (mem_of_lookup hy) _ s.2 v.rounded rfl
  replace e1 : y.1.n = v.n := e1
  replace e2 : y.2 = v.rounded := e2
  have sub := hv.2.2.2.2.1
  refine ⟨⟨(hc.shapes.1 _ (class_of (mem_of_lookup hy))).2.2.2.2.2.2.2, card_pos.2 hv.2.2.2.1, ?_, fun j hj => ?_⟩, rfl, rfl, rfl, rfl⟩
  · show #v.signers + (if y.2 then (cutOf y.1.n).es else 0) ≤ 2 ^ y.1.n
    have := (card_le_card sub).trans_eq (card_range _)
    rw [e1, e2]
    split_ifs with h
    · exact of_decide_eq_true h
    · omega
  · show (if j < #v.signers then v.index j else 0) < 2 ^ y.1.n
    rw [if_pos (show j < #v.signers from hj), e1]
    exact (mem_range.1 (sub (Flat.index_nth (x := v.flat) hj).2)).trans_le s.1
include hc in
attribute [local irreducible] register run in
theorem calls' (x π) : (verify c x π).Calls (fun _ => true) (2 ^ 25) := by
  letI := frame c
  unfold verify
  split_ifs
  swap
  · trivial
  refine calls_ask (by norm_num) fun name => Aggregate.calls_mono (a := 2 ^ (23 + 1) - 1 + (2 ^ 14 + 3)) (Aggregate.calls_bind
    (calls_via _ (calls_of_register _ 23 0)) fun rg => ⟨by norm_num, fun _ => ?_⟩) (by norm_num)
  unfold checked
  cases hy : c.systems.lookup (byte c (x.2.seen π.1)).val with
  | none => trivial
  | some y =>
    simp only [Option.elim_some]
    refine ⟨by norm_num, fun _ => ?_⟩
    beta_reduce
    split_ifs with hx
    · exact ⟨by norm_num, fun _ => calls_via _ (Aggregate.calls_bind (b := 0) (f := fun a => .ret (a ≠ none))
        (run_costs hc (class_of (mem_of_lookup hy)) (fits' hc hx.1 hy) _ _ _).calls fun _ => trivial)⟩
    · trivial

theorem ends_then {Q V α β : Type} {R : Q → Option V} {f : α → Common.Prog Q (fun _ => V) β} {a : α} {b : β}
    (h : Outer.Ends R (f a) b) : ∀ {p : Common.Prog Q (fun _ => V) α}, Outer.Ends R p a → Outer.Ends R (p.bind f) b
  | .ret _, e => by cases e; exact h
  | .draw _ _, ⟨x, e⟩ => ⟨x, ends_then h e⟩
  | .ask _ _, ⟨v, hv, e⟩ => ⟨v, hv, ends_then h e⟩

include hc in
attribute [local irreducible] register run in
theorem fails_held : ({ compiled c with verify := held c } : Outer.Compiled _ _ _).Fails (2 ^ 25) fun R D => ∃ k n, (gameOf c).system.sys.ST (D ∘ twoKeys k n) ∨
    ∃ r, (gameOf c).Accepted (R ∘ twoKeys k n) r ∧ ((gameOf c).V r.chain.cls).kd r.chain.start.msg = n ∧
      ¬ (gameOf c).Finds (D ∘ twoKeys k n) r.chain r.list := by
  letI := frame c
  refine ⟨fun x π => held_calls hc x π, ?_⟩
  rintro ⟨T, x⟩ ⟨cb, π⟩ R D hacc hw hno
  replace hacc : Outer.Ends R (held c (T, x) (cb, π)) True := hacc
  unfold held at hacc
  cases hy : c.systems.lookup (byte c x).val with
  | none => rw [hy] at hacc; exact (of_eq_true hacc).elim
  | some y =>
  simp only [hy, Option.elim_some] at hacc
  obtain ⟨name, hname, hacc⟩ := ends_ask.1 hacc
  obtain ⟨rg, hrg, id, hid, id', hid', hacc⟩ := Outer.ends_bind hacc
  beta_reduce at hacc
  split_ifs at hacc with hx
  swap
  · exact (of_eq_true hacc).elim
  obtain ⟨st, hst, hacc⟩ := ends_ask.1 hacc
  set named := List.ofFn (cv name) ++ List.ofFn rg with hnamed
  have ln : named.length = 8 + c.hw := by
    simp only [named, List.length_append, List.length_ofFn]; rfl
  have h8 : c.hw ≤ 8 := Fact.out
  obtain ⟨f1, f2⟩ := header_facts hx.1 named
  by_cases same : cb = x.header named
  swap
  · refine ⟨0, 0, .inl ⟨.keys (cut (1 :: cb)), .keys (cut (1 :: x.header named)), id', id, fun e => same ?_, hw _ _ hid',
      hw _ _ hid, rfl, congrArg Sum.inr hx.2.2⟩⟩
    have := congrArg Subtype.val (Cell.keys.inj e)
    have l := hx.2.1
    rw [cut_whole (by simp only [List.length_cons]; unfold Nw; omega),
      cut_whole (by simp only [List.length_cons]; unfold Nw; omega)] at this
    exact (List.cons.inj this).2
  have g0 : (cb.drop 1).take (8 + c.hw) = named := by rw [same, ← ln, f2]
  have g : ∀ j < 8 + c.hw, cb.getD (1 + j) 0 = named.getD j 0 := fun j hj => by
    rw [← g0, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_drop]
  have nm : ∀ j : Fin 8, named.getD j 0 = cv name j := fun j => by
    rw [hnamed, List.getD_append _ _ _ _ (by simp)]; simp [-List.ofFn_succ]
  have rt : ∀ j : Fin c.hw, named.getD (8 + j) 0 = rg j := fun j => by
    rw [hnamed, List.getD_append_right _ _ _ _ (by simp)]
    simp [show j.val < Flat3.Frame.hw from j.2]
  have g1 : (fun j : Fin 8 => cb.getD (1 + j) 0) = cv name := funext fun j => (g j (by omega)).trans (nm j)
  have g2 : (fun j : Fin c.hw => cb.getD (9 + j) 0) = rg := funext fun j =>
    (congrArg (cb.getD · 0) (by omega)).trans ((g (8 + j) (by omega)).trans (rt j))
  simp only [g0, g1, g2] at hst hacc
  refine ⟨cv st, cv name, (_root_.em _).imp_right fun nst => ?_⟩
  obtain ⟨a, ha, hb⟩ := ends_bind'.1 (ends_via _ hacc)
  obtain ⟨⟨_, T'⟩, rfl⟩ := Option.ne_none_iff_exists'.1 (of_eq_true hb)
  obtain ⟨l1, ch, e1, e2, hA⟩ := run_accepted hc hx.1 hy (D := R ∘ twoKeys (cv st) (cv name)) (rg := rg) hname
    (by rw [← g2]; rw [← g2] at hnamed; exact hnamed ▸ ha)
  obtain ⟨n1, n2, -⟩ := fits hc hx.1 hy
  set m := cut (x.known named ++ π.take (4 + c.hw))
  obtain ⟨d1, d2, d3⟩ := read_known (c := c) (y := y) hx.1 (by rw [n1, n2]; exact hx.1.2.2.2.2.1) ln l1
  have hV : (gameOf c).V (byte c x) = _ := Flat3.game_some (c := reader c y) (by rw [hy]; rfl)
  refine ⟨_, hA, ?_, fun hf => hno ?_⟩
  · show ((gameOf c).V ch.cls).kd ch.start.msg = _
    rw [e1, e2, hV]
    exact funext fun j => (d3 j (by omega)).trans (nm j)
  have lv : Flat3.level (3 + y.1.levels.length) 0 = some 0 :=
    Flat3.level_tree (j := 0) (reader_ok hc (mem_of_lookup hy)).trees.2 (by omega)
  have cm : ((gameOf c).V (byte c x)).commits 0 = some 0 := by
    rw [hV]; exact congrArg (Option.map _) lv
  have rows : ∀ i < 2 ^ 23, ((gameOf c).flat (D ∘ twoKeys (cv st) (cv name)) (.first (byte c x) m)).words 0 (leaf i) =
      cut ((x.listed T).leaf x.n i) := fun i hi =>
    Game.flat_words_eq_acc root_unique nst (ch := .first (byte c x) m) trivial cm (reads_register rfl (fun i => by
      show (cut _).1.length = ((gameOf c).V (byte c x)).rowLen m 0
      rw [cut_whole (by simp [Keys.leaf, Nw]), hV]
      show _ = (Flat3.level (3 + y.1.levels.length) 0).elim 0 ((reader c y).plan m).width
      rw [lv]; simp [Keys.leaf]; rfl) 23 0 (by norm_num) (by norm_num)
      (move_of_register (fun _ _ _ h => hw _ _ h) (fun _ _ _ _ _ h => hw _ _ h) (ends_via _ hrg))
      ⟨_, .own (List.mem_singleton_self _), by
        rw [Chain.last, Game.field, if_pos ⟨cm, by
          rw [hV]
          show _ = (Flat3.level (3 + y.1.levels.length) 0).elim 0 fun i => Fin.ofNat 256 (((reader c y).plan (cut [])).depth i)
          rw [lv]; rfl, rfl⟩, hV]
        exact congrArg (fun z => some (Sum.inl z)) (funext fun j => (congrArg m.at
          (show past m + 9 + j.val = past m + 1 + (8 + j) by omega)).trans ((d3 _ (by have : j.val < c.hw := j.2; omega)).trans (rt j)))⟩
      i (Nat.div_eq_of_lt hi))
  have ex : ∃ a ∈ y.1.near₁ (pubOf y #x.signers x.index x.ct).slots
      (tabOf (((gameOf c).flat (D ∘ twoKeys (cv st) (cv name)) (.first (byte c x) m)).words 1)),
      Witness c (pubOf y #x.signers x.index x.ct) (x.listed T) (sw x.message) (y.1.slot a) := by
    have : ((gameOf c).V ch.cls).Finds x.hashes ((gameOf c).flat (D ∘ twoKeys (cv st) (cv name)) ch.start) := hf
    rw [e1, e2] at this
    generalize hw : (gameOf c).flat _ _ = w at this rows ⊢
    rw [hV] at this
    obtain ⟨a, ha, h⟩ := this
    rw [show w.msg = m from hw ▸ rfl] at ha h
    refine ⟨a, d1 ▸ ha, d1 ▸ d2 ▸ h _ (n1 ▸ tree_of_leaf _ _ fun i hi j => ?_)⟩
    rw [rows i hi, Words.at, cut_whole (by simp [Keys.leaf, Nw])]
  obtain ⟨a, ha, hw⟩ := ex
  have hm := hc.listed _ (class_of (mem_of_lookup hy))
  obtain ⟨-, e1, e2, e3, e4, e5, e6, -⟩ := decodes _ hm
  have got := Decode.decode_ok (serves _ hm) ⟨e1, e2, e3, e4, e5⟩ (ok := (fun W => Witness c (pubOf y #x.signers x.index x.ct) (x.listed T)
    (sw x.message) (y.1.slot fun c k => W (c * 2 ^ y.1.first.n + k))))
    ⟨_, near_lam hm (fits hc hx.1 hy).2.2.1.2.2.1 ha, by rw [slot_flat e6]; exact hw⟩
  show x.Sized ∧ x.Holds T (extract c R D (T, x) (cb, π))
  unfold extract
  simp only [g0, g1, hst, Option.getD_some, hy, Option.elim_some]
  exact ⟨hx.1, holds_of hx.1 n1 n2 got⟩

include hc in
attribute [local irreducible] register run in
theorem fails : (compiled c).Fails (2 ^ 25) fun R D => ∃ k n, (gameOf c).system.sys.ST (D ∘ twoKeys k n) ∨
    ∃ r, (gameOf c).Accepted (R ∘ twoKeys k n) r ∧ ((gameOf c).V r.chain.cls).kd r.chain.start.msg = n ∧
      ¬ (gameOf c).Finds (D ∘ twoKeys k n) r.chain r.list := by
  letI := frame c
  refine ⟨calls' hc, ?_⟩
  rintro ⟨T, x⟩ ⟨cb, π⟩ R D hacc hw hno
  replace hacc : Outer.Ends R (verify c (T, x) (cb, π)) True := hacc
  unfold verify at hacc
  split_ifs at hacc with hl
  swap
  · exact (of_eq_true hacc).elim
  dsimp only at hl
  obtain ⟨name, hname, hacc⟩ := ends_ask.1 hacc
  obtain ⟨rg, hrg, id, hid, hacc⟩ := Outer.ends_bind hacc
  unfold checked at hacc
  cases hy : c.systems.lookup (byte c (x.seen cb)).val with
  | none => rw [hy] at hacc; exact (of_eq_true hacc).elim
  | some y =>
  simp only [hy, Option.elim_some] at hacc
  obtain ⟨id', hid', hacc⟩ := hacc
  beta_reduce at hacc
  split_ifs at hacc with hx
  swap
  · exact (of_eq_true hacc).elim
  set named := List.ofFn (cv name) ++ List.ofFn rg with hnamed
  have ln : named.length = 8 + c.hw := by
    simp only [named, List.length_append, List.length_ofFn]; rfl
  have h8 : c.hw ≤ 8 := Fact.out
  obtain ⟨⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, hi⟩ := hx
  have f1 : (x.header named).length ≤ 3585 + named.length := by
    have := Nat.mul_le_mul (n_le x) hl.1
    unfold Claim.header
    dsimp only
    split_ifs <;> simp <;> omega
  by_cases same : cb = x.header named
  swap
  · refine ⟨0, 0, .inl ⟨.keys (cut (1 :: cb)), .keys (cut (1 :: x.header named)), id', id, fun e => same ?_, hw _ _ hid',
      hw _ _ hid, rfl, congrArg Sum.inr hi⟩⟩
    have := congrArg Subtype.val (Cell.keys.inj e)
    have a := Nat.mul_le_mul (n_le (x.seen cb)) t1
    have b := Nat.mul_le_mul_right (((x.seen cb).n * (x.seen cb).keys.length + 63) / 64) t2
    rw [cut_whole (by simp only [List.length_cons]; unfold Nw; omega),
      cut_whole (by simp only [List.length_cons]; unfold Nw; omega)] at this
    exact (List.cons.inj this).2
  obtain ⟨len, en, er, eb, ek⟩ := same ▸ seen_eq (c := c) hl.1 named
  rw [len] at t5
  rw [en, er] at t7
  have hx : x.Sized := ⟨hl.1, t4, t5, t6, t7, fun a ha b hb e => t8 ha hb (by
    rw [en, same, ← ln, (reads hl.1 named).2 a (mem_range.1 (t5 ha)), (reads hl.1 named).2 b (mem_range.1 (t5 hb))]
    exact (label_iff x a b).2 e), hl.2⟩
  refine (fails_held hc).2 (T, x) (cb, π) R D ?_ hw hno
  show Outer.Ends R (held c (T, x) (cb, π)) True
  unfold held
  rw [eb] at hy hacc
  rw [ek] at hacc
  simp only [hy, Option.elim_some]
  refine ends_ask.2 ⟨name, hname, ends_then (a := rg) ?_ hrg⟩
  refine ⟨id, hid, id', hid', ?_⟩
  beta_reduce
  rw [if_pos ⟨hx, congrArg List.length same, hi⟩]
  exact hacc
include hc in
theorem bounds : (compiled c).Bounds (nums c) (2 ^ 25) :=
  compileTwo _ (gameOf c) _ _ (compiled c) _ (rules hc) ⟨by simp [nums, Flat3.numsOf, Coins.κ], by simp [nums, Flat3.numsOf],
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two
      (show 64 * c.hw ≤ 512 by have : c.hw ≤ 8 := Fact.out; omega)), le_rfl⟩
    (zero_first hc) (fails hc)

end Aggregate.Registered
