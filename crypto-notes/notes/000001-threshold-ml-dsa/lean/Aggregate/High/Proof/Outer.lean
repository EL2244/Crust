import Aggregate.High.Proof.OuterList
import Aggregate.High.Proof.OuterSplit
import Aggregate.More.Proof.Scalar
open Aggregate.Iop.Decoder Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Aggregate.Iop.WordReading

/-! # The outer proof near category 3: extraction -/

set_option exponentiation.threshold 600

noncomputable section
namespace Aggregate.High
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Outer
open Aggregate.Flat3 hiding shapes mem_of_lookup reader_ok rules_at known_length read_known run_costs verify_calls run_accepted decodes near_lam fails bounds systems gameAt reader known run verify extract core nums error quantumError Extracts Accepts Decoded level
open Aggregate.Flat (shape single single_of)
open Aggregate.Iop.Fields (K E4)
open Aggregate.Reader (Nw cut cut_at cut_whole)

theorem shapes : ∀ s ∈ systems, let y := s.2.2; let ss := frontSteps y.ly ++ upSteps y; let p := trees y
    single ((ss ++ endSteps y).map shape) = true ∧
      (((ss ++ endSteps y).map shape).all fun x => x.2 ≤ if x.1 then 8192 else 208) = true ∧
      WordReading.rounds (ss ++ endSteps y) ≤ 210 ∧ (nonces y).length + p.cost 0 + (y.plan.c₁.n + p.cost 1) ≤ 2045 ∧
      (∀ i < 2, p.depth i ≤ 32 ∧ p.width i ≤ 128) ∧ (0 < p.round 1 ∧ p.round 1 < WordReading.rounds ss) ∧
      ((List.range 2).map fun i => 2 ^ (p.depth i + 1) - 1).sum ≤ 2 ^ 27 + 2 ^ 25 ∧
      endsDrawn (ss.map shape) false = true ∧ y.plan.direct = true ∧ 0 < 2 ^ y.lty ∧
      36 + 4 * (y.MU + y.M + 6) + 2 ^ s.2.1 / 64 + 2091 ≤ 2 ^ y.ly.sl ∧ y.ly.sl ≤ 12 := by
  decide +kernel
theorem high_mem : ∀ s ∈ systems, s.2.2 ∈ More.highs := fun _ h => (List.of_mem_zip (List.of_mem_zip h).2).2
theorem mem_of_lookup {b : ℕ} {s} (h : systems.lookup b = some s) : (b, s) ∈ systems := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h
  rw [e]; simp

variable {F : Fixed} {n : ℕ} {s : ℕ × More.Pinned} (hm : (n, s) ∈ systems)
include hm
theorem plan_small : (trees s.2).Small :=
  ⟨by simp [trees], fun i hi => ((shapes _ hm).2.2.2.2.1 i hi).imp_right fun h => h.trans (by unfold Nw; omega)⟩
theorem follows_first {X : More.System K E4} (e : X.ly = s.2.ly) :
    FollowsQ (.after (front X) (upTo s.2)) (frontSteps s.2.ly ++ upSteps s.2) :=
  fq_after (follows_upTo ((shapes _ hm).2.2.2.2.1 0 two_pos).1 ((shapes _ hm).2.2.2.2.1 1 one_lt_two).1) (e ▸ follows_front X)
omit hm in
theorem keeps_first {A : Type} {X : More.System K E4} (e : X.ly = s.2.ly) {k : Last s.2 → Iop (ℕ → E4) A}
    (hk : ∀ a r, (trees s.2).Keeps (k a) r 2 1) : (trees s.2).Keeps (andThen (.after (front X) (upTo s.2)) k) 0 1 0 := by
  rw [andThen_after']
  exact keeps_then (e ▸ follows_front X) fun c => (Nat.zero_add _).symm ▸ keeps_upTo hk c

theorem reader_ok (b) : (reader F b s).Ok (1 / 2 ^ 206) 210 (2 ^ 27 + 2 ^ 25) := by
  obtain ⟨-, q1, q2, -, q4, ⟨q5, q5'⟩, q6, -, q8, q9, q10, -⟩ := shapes _ hm
  simp only at q5 q5' q10
  have two (i : ℕ) (hi : i < 2) : i = 0 ∨ i = 1 := by omega
  have r0 : (trees s.2).round 0 = 0 := rfl
  refine ⟨fun _ => ⟨rfl, rfl, rfl⟩, ⟨one_le_two, by simp [reader, trees]⟩, ⟨one_le_two, fun i hi => ?_⟩, fun i hi =>
    ⟨(q4 i hi).1, ?_, fun j hj e => .inl ?_⟩, ⟨q2, by norm_num⟩, q6, fit_of _ q1,
    fun l m => fq_andThen follows_finish (follows_first hm rfl), fun l m => keeps_first rfl keeps_finish,
    fun l m ws f hw hn => doomed_whole q8 (f := tabOf (f 1)) (fun x t => by rw [hw 0 one_pos]; rfl)
      (More.Proof.highRounds _ _ _ (high_mem _ hm) _ _ _ _ ⟨q9, ?_, hn⟩)⟩
  · show (trees s.2).round i = 0 ↔ i < 1
    obtain rfl | rfl := two i hi <;> omega
  · show (trees s.2).round i < WordReading.rounds (frontSteps s.2.ly ++ upSteps s.2 ++ endSteps s.2)
    rw [rounds_append]
    obtain rfl | rfl := two i hi <;> omega
  · replace e : (trees s.2).round i = (trees s.2).round j := e
    obtain rfl | rfl := two i hi <;> obtain rfl | rfl := two j hj <;> omega
  · simp only [List.length_map, List.length_cons, List.length_take]
    omega

omit hm in
theorem rules_at (F : Fixed) : Rules (gameAt F) nums := rules (by positivity) fun b c hc => by
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hc
  exact reader_ok (mem_of_lookup hs) b

/-! ## The first message gives the statement back -/

variable {x : Claim}
omit hm in
theorem statement_length (hx : x.Fits s.1) :
    (x.statement F s.2).length = 36 + 4 * (s.2.MU + s.2.M + 6) + 2 ^ s.1 / 64 + 2091 := by
  have a : (x.acc s.2).length = 4 * (s.2.MU + s.2.M + 6) + 4 := by
    rw [Claim.acc, List.length_append, Flat.flat_len (c := 4)]
    · simp
    · intro k _; split <;> simp
  have w : (selWords x.msg).length = 27 := by simp [selWords]; omega
  have d : x.digestWords.length = 2064 := by have := hx.2.2.2.2.2.2; rw [Claim.digestWords, List.length_take]; omega
  simp only [Claim.statement, List.length_append, a, w, d, ← hx.2.2.1, saltOf, bitWords, List.length_map,
    List.length_range, List.length_ofFn, List.length_replicate, List.length_cons, List.length_nil]
  omega
omit hm in
theorem known_length (hx : x.Fits s.1) (id) :
    (known F s.2 x id).length = 44 + 4 * (s.2.MU + s.2.M + 6) + 2 ^ s.1 / 64 + 2091 := by
  rw [known, List.length_append, List.length_cons, List.length_tail, statement_length hx, List.length_ofFn]
  generalize 2 ^ s.1 / 64 = z
  omega
theorem known_le (hx : x.Fits s.1) (id) : (known F s.2 x id).length ≤ 4104 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, q, q'⟩ := shapes _ hm
  have : 2 ^ s.2.ly.sl ≤ 2 ^ 12 := Nat.pow_le_pow_right two_pos q'
  rw [known_length hx]
  simp only at q
  omega
theorem read_known (hx : x.Fits s.1) (id) {tail : List Word} (ht : tail.length = 7) :
    systemAt F x.cls s (cut (known F s.2 x id ++ tail)) = x.system F s.2 := by
  have l := statement_length (F := F) hx
  have := known_le (F := F) hm hx id
  rw [systemAt, cut_whole (by rw [List.length_append]; unfold Nw; omega), known, List.append_assoc,
    show 9 = (List.ofFn (cv id)).length + 1 by simp, List.drop_length_add_append, Claim.system, List.cons_append, List.drop_succ_cons, List.drop_zero,
    List.take_left' (by rw [List.length_tail, l]; generalize 2 ^ s.1 / 64 = z; omega)]
  rfl

/-! ## The bound -/

theorem run_costs {X : More.System K E4} (e : X.ly = s.2.ly) : Spends (run s.2 X) 2045 := by
  obtain ⟨-, -, -, h1, -⟩ := shapes _ hm
  have k1 := keeps_first (k := fun a => .done (some a)) e fun _ _ => trivial
  rw [andThen_done] at k1
  refine ((spends_recv _).bind0 fun _ _ => (spends_play k1 one_le_two).bind fun a _ =>
    Spends.bind (k' := 0) (P := fun _ => True) (k := (List.replicate s.2.plan.c₁.n 0).length + (trees s.2).cost 1)
      (fun t => spends_play (keeps_finish a 0) le_rfl _) fun _ _ t => spends_need _ t).mono ?_ fun _ h => h
  simpa using h1

omit hm in
theorem verify_calls (id) : (verify F x id).Calls (fun _ => true) 2046 := by
  refine ⟨by simp, fun u => ?_⟩
  cases hy : systems.lookup x.cls.val with
  | none => trivial
  | some y =>
    simp only [Option.elim_some]
    split_ifs with hx
    · exact Aggregate.calls_bind (b := 0) (f := fun a => .ret (a ≠ none))
        (run_costs (mem_of_lookup hy) rfl _).calls fun _ => trivial
    · trivial

omit hm in
theorem misses_upTo {y : More.Pinned} (c) : Misses (Frame.tree 1) (upTo y c) := by
  refine misses_after (fun _ _ => ?_) _
  refine misses_after (fun _ _ => ?_) _
  refine misses_after (fun _ => ?_) _
  refine ⟨by decide, fun _ => misses_after (fun _ _ => ?_) _⟩
  refine misses_after (fun _ => ?_) _
  trivial

omit hm in
/-- An accepted run is accepted in the game. -/
theorem run_accepted (hx : x.Fits s.1) (hy : systems.lookup x.cls.val = some s) {D : Log} {id : Val}
    (hid : D (.keys x.com) = some id) {π T'} (h : Yields D (run s.2 (x.system F s.2))
      ⟨⟨x.cls, none, 0, known F s.2 x id⟩, π, fun _ _ => none, fun _ => none⟩ () T') : (π.take 7).length = 7 ∧
    ∃ ch : Chain Srt, ch.cls = x.cls ∧ ch.start = .first x.cls (cut (known F s.2 x id ++ π.take 7)) ∧
      (gameAt F).Accepted D ⟨ch, cut T'.link.msg, x.com, T'.rows, T'.nodes⟩ := by
  have hm := mem_of_lookup hy
  obtain ⟨q0, q1, -, -, -, ⟨-, q5⟩, -, q7, -⟩ := shapes _ hm
  rw [run] at h
  obtain ⟨w, t1, h1, h⟩ := yields_bind.1 h
  obtain ⟨a, t2, h2, h⟩ := yields_bind.1 h
  obtain ⟨_, t3, h3, h⟩ := yields_bind.1 h
  obtain ⟨-, rfl⟩ := yields_need.1 h
  obtain ⟨l1, e1, r1, n1, rfl, -⟩ := yields_recv h1
  refine ⟨l1, ?_⟩
  have k1 := keeps_first (X := x.system F s.2) (k := fun a => .done (some a)) rfl fun _ _ => trivial
  rw [andThen_done] at k1
  obtain ⟨⟨y0, a0⟩, a2, g4, s4, p4⟩ := split (plan_small hm) (follows_first (X := x.system F s.2) hm rfl) follows_finish k1
    keeps_finish (misses_after misses_upTo (front _)) q7 q5 (fit_of _ q1) (single_of _ q0) (by rw [e1]) (fun _ => ⟨fun _ => by rw [r1], fun _ _ => by rw [n1]⟩) h2 h3
  rw [e1] at a0 a2 g4
  have lk := known_le (F := F) hm hx id
  have lw : (known F s.2 x id ++ π.take 7).length = (known F s.2 x id).length + 7 := by rw [List.length_append, l1]
  refine accepted (c := reader F x.cls s) (v := 0) (by rw [hy]; rfl) (reader_ok hm _) hid
    (by rw [lw]; unfold Nw; omega) (fun j => ?_) a0 (by simp only [reader, read_known hm hx id l1]; exact a2) g4 s4
    fun i hi => (p4 i hi).imp_right fun ⟨rt, c1, c2, c3⟩ => ⟨rt, c1, fun e j => ?_, fun e _ => c3 e⟩
  · have := j.2
    rw [show (reader F x.cls s).kd _ + j.val = j.val from Nat.zero_add _, cut_at _ (by unfold Nw; omega), known,
      List.append_assoc, List.getD_append _ _ _ _ (by simp)]
    simp [-List.ofFn_succ]
  · obtain rfl : i = 0 := Nat.lt_one_iff.1 e
    have : j.val < 6 := j.2
    rw [c2 one_pos, if_pos (by rfl), cut_at _ (by rw [lw]; unfold Nw; show _ - 6 + _ < _; omega), lw,
      List.getD_append_right _ _ _ _ (by show _ ≤ _ - 6 + _; omega)]
    exact congrArg (List.getD _ · 0) (by show _ = _ - 6 + _ - _; omega)

omit hm in
theorem decodes : ∀ y ∈ More.highs, let l := level y; let N := rowsOf 20 l; let D := degOf 20 l; let c := counts y
    y.plan.c₀.n + y.plan.k₀ = 20 ∧ y.cols ≤ 2 ^ y.plan.k₀ ∧ l.k ≤ 20 ∧ l.k ≤ 2 ^ (20 - l.k) ∧ 20 - l.k + l.rate ≤ 27 ∧
      N * D < (l.A - 1) ^ 2 ∧ l.A - 1 ≤ N ∧ c.2.2 ≤ c.1 * (l.A - 1) ∧ conditions N c.1 < unknowns D c.2.1 c.2.2 ∧
      128 * products N D (l.A - 1) c.1 c.2.1 c.2.2 * 2 ^ 15 < 2 ^ 99 := by
  decide +kernel
omit hm in
theorem Proof.decoded : Decoded := by
  simp only [Decoded, Decode.Priced]
  decide +kernel

omit hm in
/-- A table near the word is in the decoder's list. -/
theorem near_lam {y : More.Pinned} (hy : y ∈ More.highs) {f a : Tab K} (ha : a ∈ Inner.listAt cm y.plan.group (range y.cols) f) :
    y.plan.words a ∈ Candidates cm 20 (level y) fun r c => if c < y.cols then f r c else 0 := by
  obtain ⟨on, near⟩ := ha
  obtain ⟨e2, sub, -⟩ := decodes _ hy
  have e0 : 20 - (level y).k = y.plan.c₀.n := by show 20 - y.plan.k₀ = _; omega
  have pos : 0 < 2 ^ y.plan.c₀.n := by positivity
  unfold Candidates
  dsimp only
  generalize 20 - (level y).k = n at e0
  subst e0
  refine ⟨fun i hi => if_neg (by rw [e2]; omega), 0, le_trans near
    (Set.ncard_le_ncard (α := Fin (2 ^ (y.plan.c₀.n + y.plan.c₀.rate))) ?_ (Set.toFinite _))⟩
  intro r hr t ht
  have e : enc y.plan.c₀.n (fun j => y.plan.words a (t * 2 ^ y.plan.c₀.n + j)) (cm r) =
      enc y.plan.c₀.n (a t) (cm r) := sum_congr rfl fun j hj => by
    have := mem_range.1 hj
    have ht : t < 2 ^ y.plan.k₀ := ht
    have lt : t * 2 ^ y.plan.c₀.n + j < 2 ^ (y.plan.c₀.n + y.plan.k₀) := by
      rw [pow_add]; nlinarith
    simp only [More.Plan.words, if_pos lt]
    simp only [mul_comm t, Nat.mul_add_div pos, Nat.div_eq_of_lt this, Nat.mul_add_mod, Nat.mod_eq_of_lt this, add_zero]
  rw [e, show above y.plan.c₀.n (level y).k ((0 : ℕ → ℕ → K) t) (cm r) = 0 by simp [above], add_zero]
  split_ifs with ht
  · exact hr t (mem_range.2 ht)
  · exact sum_eq_zero fun j _ => by rw [on t j (.inl (by simpa using ht)), zero_mul]

omit hm in
theorem fails (F : Fixed) : (core F).plain.Fails 2047 fun R D => (gameAt F).Err R D ∨ (gameAt F).system.sys.ST D := by
  refine ⟨fun x π => ⟨by simp, fun id => verify_calls id⟩, fun x π R D ⟨id, hid, u, hu, hacc⟩ hD hno => ?_⟩
  cases hy : systems.lookup x.cls.val with
  | none => rw [hy] at hacc; exact (of_eq_true hacc).elim
  | some s =>
    simp only [hy, Option.elim_some] at hacc
    split_ifs at hacc with hx
    swap
    · exact (of_eq_true hacc).elim
    by_cases hc : x.shown = x.com
    swap
    · exact .inr ⟨.keys x.shown, .keys x.com, u, id, fun e => hc (Cell.keys.inj e), hD _ _ hu, hD _ _ hid, rfl,
        congrArg Sum.inr hx.1⟩
    obtain ⟨a, ha, hb⟩ := ends_bind'.1 hacc
    obtain ⟨⟨_, T'⟩, rfl⟩ := Option.ne_none_iff_exists'.1 (of_eq_true hb)
    obtain ⟨l1, ch, hc', hs, hA⟩ := run_accepted hx.2.1 hy hid ha
    refine .inl ⟨_, hA, fun hf => hno ⟨hc, s, hy, hx.2.1, ?_, hx.2.2⟩⟩
    set m := cut (known F s.2 x id ++ x.proof.take 7)
    have hm := mem_of_lookup hy
    obtain ⟨a, ha, hw⟩ : ∃ a ∈ Inner.listAt cm s.2.plan.group (range s.2.cols) fun r c => Fields.word
        ((((gameAt F).flat D (.first x.cls m)).words 1 (leaf r)).at c),
        (systemAt F x.cls s m).sys.Witness (s.2.plan.words a) := by
      have : ((gameAt F).V ch.cls).Finds x.com ((gameAt F).flat D ch.start) := hf
      rw [hc', hs] at this
      generalize hw : (gameAt F).flat D _ = w at this ⊢
      rw [gameAt, Flat3.game_some (c := reader F x.cls s) (by rw [hy]; rfl)] at this
      rw [show m = w.msg from hw ▸ rfl]
      exact this
    rw [read_known hm hx.2.1 id l1] at hw
    have got := Decode.listDecode_ok (Proof.decoded _ (high_mem _ hm)) (ok := (x.system F s.2).sys.Witness)
      ⟨_, near_lam (high_mem _ hm) ha, hw⟩
    show (x.system F s.2).sys.Witness (extract F R D x)
    unfold extract
    simp only [show R (.keys x.com) = some id from hid, Option.getD_some, Option.elim_some, hy]
    exact got

omit hm in
theorem bounds (F : Fixed) : ((core F).keyed cv).Bounds nums 2048 :=
  Proof.compile Srt _ (gameAt F) _ _ (core F) cv 2047 (rules_at F)
    ⟨by simp [numsOf], by simp [numsOf], one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by decide)),
      le_rfl⟩ (fails F)

omit hm in
theorem Proof.extracts : Extracts := fun F => by
  have h := bounds F
  refine ⟨fun n P hP => (h.1 n P hP).trans (le_of_eq (by simp [error, numsOf, show Frame.hw = 6 from rfl]; ring)), ?_⟩
  intro i g a e ha he
  obtain rfl : i = inferInstanceAs (Fintype (Option (Fin 8 → Word) × Cell Srt)) := Subsingleton.elim _ _
  intro W _ K P ψ q d n hP hψ
  refine (@h.2 g a e ha he W _ K P ψ q d n hP hψ).trans (le_of_eq ?_)
  simp [quantumError, numsOf, div_eq_mul_inv]

end Aggregate.High
