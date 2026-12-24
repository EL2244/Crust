import Aggregate.Flat.Proof.Digest.Form
import Aggregate.Flat.Proof.Frame
import Aggregate.Flat3.Proof.Game
import Aggregate.Flat3.Proof.OpenShape
import Aggregate.Flat3.Statement
open Aggregate.Iop.Decoder Aggregate.Iop.Fields Aggregate.Iop.WordReading

/-! # The check at category 3 in the game, and its bound at each table -/

noncomputable section
namespace Aggregate.Flat3
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Outer Digest.Family
open Aggregate.Flat
open Aggregate.Iop.Fields (K E4)
open Aggregate.Reader (Nw cut cut_at cut_whole NoSend wordsOf)
open Common (Bytes)
open Fips204 (real)

/-! ## Numbers -/

abbrev Sys.grinds (y : Sys) : ℕ := (firstGrinds nine five (digestOf y 0 0 (fun _ => []) 0 [])).length +
  (secondGrinds (pub (y.n, y.r, []) 0 (fun _ => []) 0) ++ openGrinds y).length

theorem shapes : ∀ x ∈ systems, let ss := x.2.before ++ x.2.after; let p := x.2.trees 0
    single (ss.map shape) = true ∧ ((ss.map shape).all fun x => x.2 ≤ if x.1 then 8192 else 208) = true ∧
      WordReading.rounds ss ≤ 400 ∧ x.2.grinds + 2 * p.cost 0 ≤ 8000 ∧ x.2.grinds + p.cost 0 ≤ 4093 ∧ 1 ≤ p.trees ∧ p.trees ≤ 241 ∧
      (∀ i < p.trees, p.depth i ≤ 32 ∧ p.round i < WordReading.rounds ss ∧ (∀ j < p.trees, p.round i = p.round j → i = j) ∧
        p.width i ≤ 1024) ∧ ((List.range p.trees).map fun i => 2 ^ (p.depth i + 1) - 1).sum ≤ 2 ^ 26 ∧
      (x.2.n, x.2.r) ∈ [(6, 5), (8, 6), (10, 7)] ∧ x.2.lo ≤ x.2.n ∧ x.2.spare ∈ [0, 10] ∧
      ((x.2.after.map shape).headD (true, 0)).1 = false := by
  decide +kernel

theorem fit_of (ss : List Step) (h : ((ss.map shape).all fun x => x.2 ≤ if x.1 then 8192 else 208) = true) :
    AllFit 8192 208 ss := fun s hs => by
  have := List.all_eq_true.1 h _ (List.mem_map_of_mem hs)
  cases s <;> simpa [shape, Step.Fits] using this
theorem mem_of_lookup {b : ℕ} {y} (h : systems.lookup b = some y) : (b, y) ∈ systems := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h
  rw [e]; simp
theorem bind_assoc' {A B C : Type} (q : A → Prot B) (r : B → Prot C) :
    ∀ p : Prot A, (p.bind q).bind r = p.bind fun a => (q a).bind r
  | .done none => rfl
  | .done (some _) => rfl
  | .send M k => congrArg (Prot.send M) (funext fun m => bind_assoc' q r (k m))
  | .chal C μ k => congrArg (Prot.chal C μ) (funext fun m => bind_assoc' q r (k m))

variable {b : ℕ} {y : Sys} {T : Table}
theorem slots_eq (hm : (b, y) ∈ systems) (s key mu ct) : (digestOf y T s key mu ct).slots = s + y.spare := by
  have h := (shapes _ hm).2.2.2.2.2.2.2.2.2.2.2.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h <;> simp [Digested.slots, digestOf, pub, h]
theorem plan_small (hm : (b, y) ∈ systems) {s : ℕ} (hs : s + y.spare ≤ 2 ^ y.n) : (y.trees s).Small := by
  obtain ⟨-, -, -, -, -, -, h1, h2, -, h3, -⟩ := shapes _ hm
  refine ⟨h1, fun i hi => ⟨(h2 i hi).1, ?_⟩⟩
  rcases Nat.eq_zero_or_pos i with rfl | h
  · have : 2 ^ y.n ≤ 2 ^ 10 := Nat.pow_le_pow_right two_pos (by
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h3; omega)
    have : 2 ^ y.lo ≤ 2 ^ y.n := Nat.pow_le_pow_right two_pos (shapes _ hm).2.2.2.2.2.2.2.2.2.2.1
    exact (Nat.div_le_self _ _).trans (by unfold Nw; omega)
  · have e : (y.trees s).width i = (y.trees 0).width i := by simp [Sys.trees, plan, h.ne']
    exact e ▸ (h2 i hi).2.2.2.trans (by unfold Nw; omega)

section
variable (hS : FrontShaped) (hm : (b, y) ∈ systems) {s key mu ct} (ok : (digestOf y T s key mu ct).Ok)
include hS hm ok
theorem follows_rest (c) : FollowsQ (rest y (digestOf y T s key mu ct) c) y.after :=
  fq_after (follows_opening hm _) ((hS _ y.lo ok).2 c)
omit hm in
theorem keeps_rest (c) : (y.trees s).Keeps (rest y (digestOf y T s key mu ct) c) (WordReading.rounds y.before) 1 0 :=
  keeps_then ((hS _ y.lo ok).2 c) fun c => keeps_opening y s _ c
end

theorem keeps_first (hS : FrontShaped) {S : Digested} (ok : S.Ok) (p : Plan) (r c o : ℕ) :
    p.Keeps (Row := ℕ → E4) (.after (first nine five S) fun c => .done (some c)) r c o :=
  keeps_then (k := fun c => (.done (some c) : Iop (ℕ → E4) Carried)) (hS _ 0 ok).1 fun _ => trivial

theorem reader_ok (hS : FrontShaped) (hF : FrontSound) (hm : (b, y) ∈ systems) : (reader T y).Ok (1 / 2 ^ 203) 400 (2 ^ 26) := by
  obtain ⟨-, q1, q2, -, -, q3, q4, q5, q6, -, q7, -⟩ := shapes _ hm
  refine ⟨fun _ => ⟨rfl, rfl, rfl⟩, ⟨q3, q4⟩, ⟨one_le_two, fun i hi => ⟨fun e => Nat.lt_one_iff.2 ((q5 i hi).2.2.1 0 q3 e),
      fun e => by rw [Nat.lt_one_iff.1 e]; rfl⟩⟩,
    fun i hi => ⟨(q5 i hi).1, (q5 i hi).2.1, fun j hj e => .inl ((q5 i hi).2.2.1 j hj e)⟩, ⟨q2, by norm_num⟩, q6,
    fit_of _ q1, fun l m => ?_, fun l m => ?_, fun l m ws f hw hn => ?_⟩ <;> simp only [reader] <;> split_ifs with ok
  · exact fq_after (follows_rest hS hm ok) (hS _ y.lo ok).1
  · cases (y.before ++ y.after) <;> trivial
  · exact keeps_then (hS _ y.lo ok).1 fun c => (Nat.zero_add _).symm ▸ keeps_rest hS ok c
  · trivial
  · have sl := slots_eq (T := T) hm
    have e : (Iop.after (first nine five (digestAt y T l m)) (rest y (digestAt y T l m))).tree ws =
        ((first nine five (digestAt y T l m)).bind (second (digestAt y T l m).toPub y.lo)).bind
          fun c => (opening y (digestAt y T l m).s c).tree ws := by
      rw [tree_after, bind_assoc']
      exact congrArg _ (funext fun c => tree_after _ _ _)
    rw [e]
    refine Doomed.bind (fun c hc => opening_doomed hm (sl _ _ _ _ ▸ ok.2.2) (f := tabOf (f 1))
      (fun x t => by rw [hw 0 one_pos]; rfl) fun a ha h => hc ⟨a, ha, h⟩)
      (hF _ y _ ⟨ok, rfl, q7, sl _ _ _ _⟩ ((near_encard hm _ _).trans (by norm_num)) hn)
  · trivial

theorem rules_at (hS : FrontShaped) (hF : FrontSound) (T : Table) : Rules (gameAt T) nums := rules (by positivity) fun b c hc => by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hc
  exact reader_ok hS hF (mem_of_lookup hy)

/-! ## The first message gives the statement back -/

variable {x : Flat.Shown}
theorem known_length (id) :
    (known x id).length = 10 + (x.keys.length + 63) / 64 + 8 * #x.signers + x.ct.length := by
  simp only [known, List.length_append, List.length_cons, List.length_map, List.length_range, List.length_ofFn,
    flat_len fun j _ => mu_length (x := x.toClaim) (x.index j)]
  omega

theorem key_at (hx : x.Sized) {i} (hi : i < x.keys.length) : keyAt x.words i = x.key i := by
  have h1 := hx.1
  have hl : ∀ pk ∈ x.keys, (wordsOf pk).length = 244 := fun pk h => by rw [length_words, (hx.2.2.2 pk h).1]
  have e : (x.words.1.drop (244 * i)).take 244 = wordsOf (x.key i) := by
    rw [Flat.Claim.words, cut_whole (by rw [flat_len hl]; unfold Nw; omega), flat_slice hl hi, Flat.Claim.key,
      List.getD_eq_getElem _ _ hi]
  have len : (x.key i).length = 1952 := (hx.2.2.2 _ (by
    rw [Flat.Claim.key, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _)).1
  have ex : ∃ pk : Bytes, pk.length = 1952 ∧ wordsOf pk = (x.words.1.drop (244 * i)).take 244 := ⟨_, len, e.symm⟩
  rw [keyAt, dif_pos ex]
  exact MessageClaim.chunks8_inj 1952 _ _ ex.choose_spec.1 len
    (List.map_injective_iff.2 (fun _ _ => BitVec.eq_of_toFin_eq) (ex.choose_spec.2.trans e))

theorem digestOf_congr {s key key' mu mu' ct} (h : ∀ j < s, key j = key' j) (h' : ∀ j < s, mu j = mu' j) :
    digestOf y T s key mu ct = digestOf y T s key' mu' ct := by
  rw [digestOf, digestOf, pub_congr h h', Digested.mk.injEq]
  exact ⟨rfl, rfl, funext fun _ => funext fun j => funext fun _ => ite_congr rfl (fun hj => by rw [h j hj]) fun _ => rfl, rfl⟩

theorem read_known (hx : x.Sized) (hct : x.ct.length = y.digestWords) (id) {tail : List Word} (ht : tail.length = 10) :
    let m := cut (known x id ++ tail)
    digestAt y T x.words m =
      digestOf y T #x.signers (fun j => x.key (x.index j)) (fun j i => (x.mu (x.index j)).getD i 0) x.ct ∧
    ∀ j : Fin 8, m.at (2 + ((m.at 0).val + 63) / 64 + j) = cv id j := by
  have h1 := hx.1
  have h2 := count_le hx
  have h3 : x.ct.length ≤ 5248 := by rw [hct, Sys.digestWords]; split <;> omega
  intro m
  have whole : m.1 = known x id ++ tail := cut_whole (by rw [List.length_append, known_length]; unfold Nw; omega)
  clear_value m
  let nk := x.keys.length
  let mus := (List.range #x.signers).flatMap fun j => x.mu (x.index j)
  have lm : mus.length = 8 * #x.signers := by
    rw [flat_len fun j _ => mu_length (x := x.toClaim) (x.index j), List.length_range]
  have a0 : (m.at 0).val = nk := by
    rw [Words.at, whole]; exact Nat.mod_eq_of_lt (by omega)
  have a1 : ∀ i < nk, (m.at (1 + i / 64)).val.testBit (i % 64) = decide (i ∈ x.signers) := fun i hi => by
    rw [Words.at, whole, known, List.append_assoc, List.cons_append, Nat.add_comm 1, List.getD_cons_succ,
      List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_map, List.getElem_range, Fin.val_ofNat, Nat.mod_eq_of_lt (testBit_sum _ 64).1, (testBit_sum _ 64).2,
      Nat.div_add_mod]
    simp [Nat.mod_lt]
  have past : m.1.drop (1 + (nk + 63) / 64) = .ofNat _ #x.signers :: (List.ofFn (cv id) ++ (mus ++ x.ct)) ++ tail := by
    rw [whole, known, List.append_assoc]
    exact List.drop_left' (by simp [nk]; omega)
  have at' : ∀ i, m.at (1 + (nk + 63) / 64 + i) =
      (.ofNat _ #x.signers :: (List.ofFn (cv id) ++ (mus ++ x.ct)) ++ tail).getD i 0 := fun i => by
    rw [← past, Words.at, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have a2 : (m.at (1 + (nk + 63) / 64)).val = #x.signers := by
    rw [← Nat.add_zero (1 + _), at']; exact Nat.mod_eq_of_lt (by omega)
  have a3 : ∀ j < #x.signers, ∀ i : Fin 8, m.at (1 + (nk + 63) / 64 + 9 + 8 * j + i) = (x.mu (x.index j)).getD i 0 := by
    intro j hj i
    have := i.2
    have s := flat_slice (fun j (_ : j ∈ List.range #x.signers) => mu_length (x := x.toClaim) (x.index j)) (i := j)
      (by simpa using hj)
    rw [List.getElem_range] at s
    rw [show 1 + (nk + 63) / 64 + 9 + 8 * j + i = 1 + (nk + 63) / 64 + (8 + (8 * j + i) + 1) by omega, at',
      List.cons_append, List.getD_cons_succ, List.append_assoc, List.getD_append_right _ _ _ _ (by simp),
      List.length_ofFn, Nat.add_sub_cancel_left, List.append_assoc, List.getD_append _ _ _ _ (by omega), ← s]
    simp only [mus, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt this, List.getElem?_drop]
  have a4 : (m.1.drop (1 + (nk + 63) / 64 + 9 + 8 * #x.signers)).take y.digestWords = x.ct := by
    rw [Nat.add_assoc, ← List.drop_drop, past, show 9 + 8 * #x.signers = 8 + 8 * #x.signers + 1 by omega,
      List.cons_append, List.drop_succ_cons, ← List.append_assoc, List.append_assoc _ x.ct,
      List.drop_left' (by simp [lm]; omega), ← hct, List.take_left]
  have idx : (fun i => i < nk ∧ (m.at (1 + i / 64)).val.testBit (i % 64) = true) = (· ∈ x.signers) := funext fun i =>
    propext ⟨fun h => by simpa [a1 i h.1] using h.2, fun h =>
      have := mem_range.1 (hx.2.2.1 h); ⟨this, by simpa [a1 i this] using h⟩⟩
  refine ⟨?_, fun j => ?_⟩
  · unfold digestAt count
    simp only [a0, a2, idx, a4]
    exact digestOf_congr (fun j hj => by
      rw [(index_nth hj).1, key_at hx (mem_range.1 (hx.2.2.1 (index_nth hj).2))]) fun j hj => funext (a3 j hj)
  · have := j.2
    rw [a0, show 2 + (nk + 63) / 64 + j = 1 + (nk + 63) / 64 + (j + 1) by omega, at', List.cons_append,
      List.getD_cons_succ, List.append_assoc, List.getD_append _ _ _ _ (by simp)]
    simp [-List.ofFn_succ]

theorem byte_facts (hx : x.Sized) (hy : systems.lookup (byte x).val = some y) :
    #x.signers + y.spare ≤ 2 ^ y.n ∧ x.rounded = decide (y.spare ≠ 0) := by
  have h := (count_le hx).trans hx.1
  unfold byte at hy
  split_ifs at hy <;> obtain rfl := Option.some.inj hy <;> simp [Shown.rounded] <;> omega

/-! ## The bound -/

theorem run_costs (hS : FrontShaped) (hm : (b, y) ∈ systems) {s key mu ct} (ok : (digestOf y T s key mu ct).Ok) :
    Spends (run y (digestOf y T s key mu ct)) 4093 := by
  obtain ⟨-, -, -, -, h1, h2, -⟩ := shapes _ hm
  have a := fun roots => spends_play (ss := y.before) (gs := firstGrinds nine five (digestOf y T s key mu ct))
    (roots := roots) (keeps_first hS ok (y.trees s) 0 _ (y.trees s).trees) le_rfl
  have e : (y.trees s).cost (y.trees s).trees = 0 := by simp [Plan.cost]
  have c := fun c roots => spends_play (ss := y.after) (gs := secondGrinds (digestOf y T s key mu ct).toPub ++ openGrinds y)
    (roots := roots) (keeps_rest hS ok c) h2
  rw [e] at a
  refine ((spends_recv _).bind0 fun _ _ => (a _).bind fun x _ => (spends_absorb _).bind0 fun _ _ =>
    (c x _).bind (k' := 0) fun _ _ t => spends_need _ t).mono ?_ fun _ h => h
  have e1 : (firstGrinds nine five (digestOf y T s key mu ct)).length +
    (secondGrinds (digestOf y T s key mu ct).toPub ++ openGrinds y).length = y.grinds := rfl
  have e2 : (y.trees s).cost 0 = (y.trees 0).cost 0 := rfl
  simp only at h1
  omega

theorem digest_ok (hx : x.Sized) (hy : systems.lookup (byte x).val = some y) (key mu ct) :
    (digestOf y T #x.signers key mu ct).Ok :=
  ⟨(shapes _ (mem_of_lookup hy)).2.2.2.2.2.2.2.2.2.1, card_pos.2 hx.2.1,
    (slots_eq (mem_of_lookup hy) _ _ _ _).trans_le (byte_facts hx hy).1⟩

theorem verify_calls (hS : FrontShaped) (π id) : (verify T x π id).Calls (fun _ => true) 4093 := by
  unfold verify
  cases hy : systems.lookup (byte x).val with
  | none => trivial
  | some y =>
    simp only [Option.elim_some]
    split_ifs with hx
    · exact Aggregate.calls_bind (b := 0) (f := fun a => .ret (a ≠ none))
        (run_costs hS (mem_of_lookup hy) (digest_ok hx.1 hy _ _ _) _).calls fun _ => trivial
    · trivial

/-- The digits of a witness open the digest and unpack to valid signatures. -/
theorem holds_of (hM : Flat.Meaning) (hD : DigestMeaning) (hx : x.Sized) (hr : x.rounded = decide (y.spare ≠ 0))
    {z : ℕ → ℕ → BitVec 64} (hw : Witness (digestOf y T #x.signers (fun j => x.key (x.index j))
      (fun j i => (x.mu (x.index j)).getD i 0) x.ct) z) :
    x.Holds T fun i => digitsOf (Decode.blk (z (x.rank i))) := by
  refine ⟨?_, fun i hi => ?_⟩
  · obtain ⟨o1, o2⟩ := hD.2 _ z (fun j => T (addr (x.key (x.index j)))) x.value
      (fun h j hj t => by simp [digestOf, show j < #x.signers from hj])
      (fun h v => by fin_cases h <;> simp [digestOf, Shown.value, Flat.half, hr]) hw.2
    refine ⟨fun i hi => o1 _ (mem_range.2 (index_rank hi).1), fun t g u a ha => ?_⟩
    obtain ⟨τ, t1, t2⟩ := o2 t g u a ha
    refine ⟨τ, t1, t2.trans (congrFun (congrFun (congrFun (Eq.symm ?_) t) g) u)⟩
    exact sum_nbij' x.rank x.index (fun i hi => mem_range.2 (index_rank hi).1)
      (fun j hj => (index_nth (mem_range.1 hj)).2) (fun i hi => (index_rank hi).2)
      (fun j hj => rank_index (mem_range.1 hj)) fun i hi => by simp only [(index_rank hi).2]; rfl
  · obtain ⟨r1, r2⟩ := index_rank hi
    obtain ⟨w1, w2, w3⟩ := hw.1 _ r1
    have hk := hx.2.2.2 (x.key i) (by
      rw [Flat.Claim.key, List.getD_eq_getElem _ _ (mem_range.1 (hx.2.2.1 hi))]; exact List.getElem_mem _)
    have := hM _ _ _ _ _ (x.message i) _ r1 (by rw [r2]; exact hk.1) (by rw [r2]; exact hk.2)
      (fun k => by rw [r2]; rfl) w1 w2 w3
    rw [r2] at this
    simpa only [unpack, hD.1] using this

theorem reader_plan (l m) : (reader T y).plan m = y.trees (digestAt y T l m).s :=
  congrArg y.trees (show count m = (digestAt y T l m).s from rfl)
theorem reader_kd (m) : (reader T y).kd m = 2 + ((m.at 0).val + 63) / 64 := rfl
theorem reader_check {l m S} (e : digestAt y T l m = S) (ok : S.Ok) :
    (reader T y).check l m = .after (first nine five S) (rest y S) := by
  subst e; exact if_pos ok

/-- An accepted run is accepted in the game. -/
theorem run_accepted (hS : FrontShaped) (hF : FrontSound) (hx : x.Sized) (hct : x.ct.length = y.digestWords)
    (hy : systems.lookup (byte x).val = some y) {D : Log} {id : Val} (hid : D (.keys x.words) = some id) {π T'}
    (h : Yields D (run y (digestOf y T #x.signers (fun j => x.key (x.index j)) (fun j i => (x.mu (x.index j)).getD i 0) x.ct))
      ⟨⟨byte x, none, 0, known x id⟩, π, fun _ _ => none, fun _ => none⟩ () T') : (π.take 10).length = 10 ∧
    ∃ ch : Chain Srt, ch.cls = byte x ∧ ch.start = .first (byte x) (cut (known x id ++ π.take 10)) ∧
      (gameAt T).Accepted D ⟨ch, cut T'.link.msg, x.words, T'.rows, T'.nodes⟩ := by
  have hm := mem_of_lookup hy
  have ok := digest_ok (T := T) hx hy (fun j => x.key (x.index j)) (fun j i => (x.mu (x.index j)).getD i 0) x.ct
  set S := digestOf y T #x.signers (fun j => x.key (x.index j)) (fun j i => (x.mu (x.index j)).getD i 0) x.ct with hSeq
  obtain ⟨q0, q1, -, -, -, q3, -, -, -, -, -, -, q9⟩ := shapes _ hm
  have sm : (y.trees S.s).Small := plan_small hm (byte_facts hx hy).1
  rw [run] at h
  obtain ⟨w, t1, h1, h⟩ := yields_bind.1 h
  obtain ⟨c, t2, h2, h⟩ := yields_bind.1 h
  obtain ⟨_, t3, h3, h⟩ := yields_bind.1 h
  obtain ⟨_, t4, h4, h⟩ := yields_bind.1 h
  obtain ⟨-, rfl⟩ := yields_need.1 h
  obtain ⟨l1, e1, r1, n1, rfl, -⟩ := yields_recv h1
  obtain rfl := yields_absorb.1 h3
  refine ⟨l1, ?_⟩
  have quiet : NoSend y.after := by
    revert q9
    show ((y.after.map shape).headD (true, 0)).1 = false → _
    rcases y.after with _ | ⟨_ | _, _⟩ <;> simp [NoSend, shape]
  have hf : Follows (first nine five S) y.before := (hS _ y.lo ok).1
  obtain ⟨C, μ, k, ef⟩ : ∃ C μ k, first nine five S = .chal C μ k := ⟨_, _, _, rfl⟩
  obtain ⟨gs, eg⟩ : ∃ gs, firstGrinds nine five S = 0 :: gs := ⟨_, rfl⟩
  rw [ef] at hf
  rw [ef, eg] at h2
  obtain ⟨⟨y0, a0⟩, a2, g4, s4, p4⟩ := two_parts sm q3 hf (follows_rest hS hm ok) (keeps_rest hS ok) (fit_of _ q1)
    (single_of _ q0) quiet (by rw [e1]) (fun _ => ⟨fun _ => by rw [r1], fun _ _ => by rw [n1]⟩) h2 h4
  rw [← ef] at a2
  rw [e1] at a0 a2 g4
  obtain ⟨d1, d2⟩ := read_known (T := T) hx hct id l1
  rw [← hSeq] at d1
  have h1' := hx.1
  have h2' := count_le hx
  have h3' : x.ct.length ≤ 5248 := by rw [hct, Sys.digestWords]; split <;> omega
  have lw : (known x id ++ π.take 10).length = (known x id).length + 10 := by rw [List.length_append, l1]
  have pl : (reader T y).plan (cut (known x id ++ π.take 10)) = y.trees S.s := by rw [reader_plan x.words, d1]
  refine accepted (c := reader T y) (v := 0) (by rw [hy]; rfl) (reader_ok hS hF hm) hid
    (by rw [lw, known_length]; unfold Nw; omega) (by rw [reader_kd]; exact d2) a0
    (by rw [reader_check d1 ok]; exact a2) g4 (by rw [pl]; exact s4) ?_
  rw [pl]
  refine fun i hi => (p4 i hi).imp_right fun ⟨rt, c1, c2, c3⟩ => ⟨rt, c1, fun e j => ?_, c3⟩
  obtain rfl : i = 0 := Nat.lt_one_iff.1 e
  have : j.val < 6 := j.2
  rw [c2 one_pos, if_pos (by rfl), cut_at _ (by rw [lw, known_length]; unfold Nw; show _ - 6 + _ < _; omega), lw,
    List.getD_append_right _ _ _ _ (by show _ ≤ _ - 6 + _; omega)]
  exact congrArg (List.getD _ · 0) (by show _ = _ - 6 + _ - _; omega)

theorem Proof.decoded : Decoded := by
  simp only [Decoded, Decode.Serves, Decode.Priced]
  decide +kernel

theorem decodes : ∀ x ∈ systems, let mu := x.2.n + 13; let l := x.2.level
    mu - l.k = x.2.group.logMsg ∧ l.k ≤ mu ∧ l.k ≤ 2 ^ (mu - l.k) ∧ mu - l.k + l.rate ≤ 27 ∧
      rowsOf mu l * degOf mu l < (l.A - 1) ^ 2 ∧ l.A - 1 ≤ rowsOf mu l := by
  decide +kernel

/-- A table near the word is in the decoder's list. -/
theorem near_lam (hm : (b, y) ∈ systems) {s : ℕ} (hs : s + y.spare ≤ 2 ^ y.n) {f a : Tab K} (ha : a ∈ y.near s f) :
    (fun i => a (i / 2 ^ y.group.logMsg) (i % 2 ^ y.group.logMsg)) ∈
      Candidates cm (y.n + 13) y.level fun r c => if c < y.cols s then f r c else 0 := by
  obtain ⟨e0, e1, -⟩ := decodes _ hm
  have := Decode.near_lam (cols_sub hm hs) ha
  rw [show y.group.kappa + y.group.logMsg = y.n + 13 from ((Nat.sub_eq_iff_eq_add' e1).1 e0).symm] at this
  simp only [mem_range] at this
  exact this
theorem slot_flat (a : Tab K) : (y.slot fun c k => a ((c * 2 ^ y.group.logMsg + k) / 2 ^ y.group.logMsg)
    ((c * 2 ^ y.group.logMsg + k) % 2 ^ y.group.logMsg)) = y.slot a :=
  funext₂ fun j i => ite_congr rfl (fun hi => congrArg (fun x => BitVec.ofNat 64 (wordNat β x))
    (Decode.flat_at a rfl hi _ j)) fun _ => rfl

theorem digest_under {T T' : Table} {x : Flat.Shown} (h : Under T (T', x)) (y mu) :
    digestOf y T' #x.signers (fun j => x.key (x.index j)) mu x.ct = digestOf y T #x.signers (fun j => x.key (x.index j)) mu x.ct := by
  rw [digestOf, digestOf, Digested.mk.injEq]
  exact ⟨rfl, rfl, funext fun _ => funext fun j => funext fun _ => ite_congr rfl
    (fun hj => by rw [show T' _ = T _ from h _ (index_nth hj).2]) fun _ => rfl, rfl⟩

theorem flat_game [Frame] {ε} {R R' : Cls → Option Reader}
    (h : ∀ b, (R b).map (fun c => (c.plan, c.kd, c.other)) = (R' b).map fun c => (c.plan, c.kd, c.other)) :
    (game ε R).flat = (game ε R').flat := flat_congr rfl rfl rfl rfl fun b => by
  have := h b
  dsimp only [game]
  rcases hb : R b with _ | ⟨p, _, _, k, _, _, _, o⟩ <;> rcases hb' : R' b with _ | ⟨p', _, _, k', _, _, _, o'⟩ <;>
    rw [hb, hb'] at this <;> simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at this
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := this
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem flat_at (T T' : Table) : (gameAt T).flat = (gameAt T').flat := flat_game fun b => by
  have : ∀ (T : Table) (y : Sys), ((reader T y).plan, (reader T y).kd, (reader T y).other) =
      (fun m => y.trees (count m), fun m : Words Nw => 2 + ((m.at 0).val + 63) / 64, 0) :=
    fun _ _ => by simp only [reader]
  cases systems.lookup b.val <;> simp only [Option.map_some, Option.map_none, this]

/-- The check on the statements under the matrices T. -/
abbrev coreAt (T : Table) : Check Srt (Table × Flat.Shown) := { core with rel := fun y w => Under T y → core.rel y w }

theorem fails (hS : FrontShaped) (hF : FrontSound) (hM : Flat.Meaning) (hD : DigestMeaning) (T : Table) :
    (coreAt T).plain.Fails 4094 fun R D => (gameAt T).Err R D ∨ (gameAt T).system.sys.ST D := by
  refine ⟨fun x π => ⟨by simp, fun id => verify_calls hS π id⟩, fun x π R D ⟨id, hid, hacc⟩ _ hno => .inl ?_⟩
  obtain ⟨T₁, x⟩ := x
  obtain ⟨hT, hno⟩ := Classical.not_imp.1 hno
  have dT := fun y mu => digest_under hT y mu
  replace hacc : Ends R (verify T₁ x π id) True := hacc
  rw [show verify T₁ x π id = verify T x π id by simp only [verify, dT]] at hacc
  unfold verify at hacc
  cases hy : systems.lookup (byte x).val with
  | none => rw [hy] at hacc; exact (of_eq_true hacc).elim
  | some y =>
    simp only [hy, Option.elim_some] at hacc
    split_ifs at hacc with hx
    swap
    · exact (of_eq_true hacc).elim
    obtain ⟨a, ha, hb⟩ := ends_bind'.1 hacc
    obtain ⟨⟨_, T'⟩, rfl⟩ := Option.ne_none_iff_exists'.1 (of_eq_true hb)
    obtain ⟨l1, ch, hc, hs, hA⟩ := run_accepted hS hF hx.1 hx.2.2 hy hid ha
    refine ⟨_, hA, fun hf => hno ?_⟩
    set m := cut (known x id ++ π.take 10)
    have hm := mem_of_lookup hy
    obtain ⟨a, ha, hw⟩ : ∃ a ∈ y.near (count m) fun r c => Fields.word
        ((((gameAt T).flat D (.first (byte x) m)).words 1 (leaf r)).at c), Witness (digestAt y T x.words m) (y.slot a) := by
      have : ((gameAt T).V ch.cls).Finds x.words ((gameAt T).flat D ch.start) := hf
      rw [hc, hs] at this
      generalize hw : (gameAt T).flat D _ = w at this ⊢
      rw [gameAt, game_some (c := reader T y) (by rw [hy]; rfl)] at this
      rw [show m = w.msg from hw ▸ rfl]
      exact this
    have d1 := (read_known (T := T) hx.1 hx.2.2 id l1).1
    have hc : count m = #x.signers := (show count m = (digestAt y T x.words m).s from rfl).trans (congrArg (·.s) d1)
    obtain ⟨-, e1, e2, e3, e4, e5⟩ := decodes _ hm
    have got := Decode.decode_ok (Proof.decoded _ hm) ⟨e1, e2, e3, e4, e5⟩ (ok := (fun W => Witness (digestAt y T x.words m)
      (y.slot fun c k => W (c * 2 ^ y.group.logMsg + k))))
      ⟨_, near_lam hm (hc ▸ (byte_facts hx.1 hy).1) ha, by rw [slot_flat]; exact hw⟩
    have d2 : digestAt y T₁ x.words m = digestAt y T x.words m :=
      ((read_known (T := T₁) hx.1 hx.2.2 id l1).1.trans (dT _ _)).trans d1.symm
    show x.Holds T₁ (extract R D (T₁, x) π)
    unfold extract
    simp only [show R (.keys x.words) = some id from hid, Option.getD_some, Option.elim_some, hy, flat_at T₁ T]
    rw [d2]
    exact holds_under hT (holds_of hM hD hx.1 (byte_facts hx.1 hy).2 (d1 ▸ got))

instance : Fintype (Cell Srt) := @Fintype.ofFinite _ (finite_cells _)
instance : Fintype (Cell (Named Srt (Fin 8 → Word))) := @Fintype.ofFinite _ (finite_cells _)

theorem bounds (hS : FrontShaped) (hF : FrontSound) (hM : Flat.Meaning) (hD : DigestMeaning) (T : Table) :
    ((coreAt T).named (·.2.hashes) cv).Bounds nums 4096 :=
  Proof.compileNamed Srt _ (gameAt T) _ _ (coreAt T) _ cv 4094 (rules_at hS hF T)
    ⟨by simp [numsOf], by simp [numsOf], one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by decide)),
      le_rfl⟩ (fails hS hF hM hD T)

end Aggregate.Flat3
