import LedgerRules.WeightsAnySort
import ServiceChild.OperationMaps
/-! The factoring of sums in the verifiers of the two inner proofs recurses on fewer slots each time, so the count 20 is as good as any count from 9 on. -/
namespace StepBounds
open CompiledCircuits OmTransport WeightIdentity List
def act (T : List (List Nat)) : List Nat := (range 9).filter fun i => T.any (·[i]! ≠ 0)
def bits (l : List Nat) : Nat := (l.map (2 ^ ·)).sum
/-- the slots in use in U are in use in T and set in m -/
def Within (U T : List (List Nat)) (m : Nat) : Prop := ∀ u ∈ U, ∀ i : Nat, u[i]! ≠ 0 → m.testBit i ∧ ∃ t ∈ T, t[i]! ≠ 0
theorem bits_le (p : Nat → Bool) (x) (h : ∀ i, p i → x.testBit i) : ∀ n, bits ((range n).filter p) ≤ x % 2 ^ n
  | 0 => Nat.zero_le _
  | n + 1 => by
    have := bits_le p x h n
    rw [range_succ, filter_append, Nat.mod_pow_succ, ← Nat.toNat_testBit]; unfold bits at *; rw [map_append, sum_append]
    cases e : p n
    · simp [e]; omega
    · simp [e, h n e]; omega
theorem fewer {U T m j} (w : Within U T m) (a : j ∈ act T) (n : m.testBit j = false) : (act U).length < (act T).length := by
  have e : act U = (act T).filter fun i => U.any (·[i]! ≠ 0) := by
    unfold act; rw [filter_filter]; refine filter_congr fun i _ => ?_
    cases u : U.any (·[i]! ≠ 0); rfl
    obtain ⟨u, p, q⟩ := any_eq_true.1 u; obtain ⟨-, t, r, s⟩ := w u p i (of_decide_eq_true q); exact (any_eq_true.2 ⟨t, r, decide_eq_true s⟩).symm
  rw [e]; refine length_filter_lt_length_iff_exists.2 ⟨j, a, fun u => ?_⟩
  obtain ⟨u, p, q⟩ := any_eq_true.1 u; rw [(w u p j (of_decide_eq_true q)).1] at n; cases n
theorem fewer_lt {U T m} (w : Within U T m) (l : m < bits (act T)) : (act U).length < (act T).length := by
  by_cases h : ∀ i, T.any (·[i]! ≠ 0) → i < 9 → m.testBit i
  · have := bits_le (fun i => T.any (·[i]! ≠ 0) && decide (i < 9)) m (fun i u => h i (Bool.and_eq_true_iff.1 u).1 (of_decide_eq_true (Bool.and_eq_true_iff.1 u).2)) 9
    rw [filter_congr (q := fun i => T.any (·[i]! ≠ 0)) fun i u => by simp [mem_range.1 u]] at this
    have := Nat.mod_le m (2 ^ 9); unfold act at l; omega
  · simp only [Classical.not_forall] at h; obtain ⟨i, p, q, r⟩ := h
    exact fewer w (mem_filter.2 ⟨mem_range.2 q, p⟩) (Bool.eq_false_iff.2 r)
theorem bits_pos : ∀ {l}, l ≠ [] → 0 < bits l
  | a :: l, _ => by have := Nat.two_pow_pos a; simp only [bits, map_cons, sum_cons]; omega
theorem bits_append (a b) : bits (a ++ b) = bits a + bits b := by simp [bits]
theorem bits_filter (p : Nat → Bool) : ∀ l : List Nat, l ≠ l.filter p → bits (l.filter p) < bits l
  | [], h => (h rfl).elim
  | a :: l, h => by
    have := Nat.two_pow_pos a
    have ih : bits (l.filter p) ≤ bits l := if e : l = l.filter p then Nat.le_of_eq (by rw [← e]) else Nat.le_of_lt (bits_filter p l e)
    cases e : p a
    · simp only [filter_cons, e, bits, map_cons, sum_cons] at ih ⊢; simp; omega
    · have := bits_filter p l fun u => h (by rw [filter_cons, if_pos e, ← u])
      simp only [filter_cons, e, bits, map_cons, sum_cons, if_true] at this ⊢; omega
theorem pick_mem {β} (f : β → β → Prop) [∀ a b, Decidable (f a b)] : ∀ (g : List β) z, g.foldl (fun b x => if f x b then x else b) z ∈ z :: g
  | [], _ => .head _
  | a :: g, z => by
    have := pick_mem f g (if f a z then a else z); rw [foldl_cons]
    rcases mem_cons.1 this with e | e
    · rw [e]; split <;> simp
    · exact .tail _ (.tail _ e)
variable {α : Type} [Ops α] (s1 : List (List Nat) → List (List Nat)) (s2 : List (List (List Nat)) → List (List (List Nat)))
def var (T : List (List Nat)) : List Nat := (act T).filter fun i => 1 < (pjK s1 T (2 ^ i)).length
/-- the slots of the first factor, or 0 -/
def cutAt (T : List (List Nat)) : Nat := let v := bits (var s1 T)
  if v = 0 then bits ((act T).take ((act T).length / 2)) else if act T ≠ var s1 T then v else
    ((range' 1 (v - 1)).reverse.find? fun q => q &&& v = q && (pjK s1 T q).length * (pjK s1 T (v - q)).length = T.length).getD 0
def bySlot (T : List (List Nat)) (i : Nat) : List (List (List Nat) × List (List Nat)) :=
  let c := (pjK s1 T (2 ^ i)).map fun u => (pjK s1 (T.filter (·[i]! = u[i]!)) (511 - 2 ^ i), u); (s2 (c.map (·.1))).map fun k => ((c.filter (·.1 = k)).map (·.2), k)
def best (T : List (List Nat)) := let g := (var s1 T).map (bySlot s1 s2 T); g.foldl (fun b x => if x.length < b.length then x else b) g[0]!
theorem prtK_succ (val : Nat → Nat → α) (f T) : prtK s1 s2 val (f + 1) T = let ev := fun T => fin T (prtK s1 s2 val f T)
    if (act T).length ≤ 1 then [(sumF (T.map fun t => if t.sum = 0 then 1 else val (act T)[0]! (t.sum - 1)), 1)] else
    if cutAt s1 T ≠ 0 then [(ev (pjK s1 T (cutAt s1 T)), ev (pjK s1 T (bits (act T) - cutAt s1 T)))] else (best s1 s2 T).map fun x => (ev x.1, ev x.2) := rfl
theorem half {l : List Nat} (two : ¬ l.length ≤ 1) : 0 < bits (l.take (l.length / 2)) ∧ bits (l.take (l.length / 2)) < bits l := by
  have := bits_append (l.take (l.length / 2)) (l.drop (l.length / 2)); rw [take_append_drop] at this
  have := @bits_pos (l.drop (l.length / 2)) (by rw [← length_pos_iff, length_drop]; omega)
  exact ⟨bits_pos (by rw [← length_pos_iff, length_take]; omega), by omega⟩
theorem cutAt_lt {T} (two : ¬ (act T).length ≤ 1) : cutAt s1 T < bits (act T) := by
  unfold cutAt; dsimp only; split; exact (half two).2; split
  · next u => exact bits_filter _ _ u
  · next v u =>
    rw [← Classical.not_not.1 u] at v ⊢
    cases y : find? _ _ with
    | none => exact Nat.pos_of_ne_zero v
    | some q => have := mem_range'_1.1 (mem_reverse.1 (mem_of_find?_eq_some y)); show q < _; omega
theorem best_mem {T} (two : ¬ (act T).length ≤ 1) (z : cutAt s1 T = 0) : ∃ i ∈ act T, best s1 s2 T = bySlot s1 s2 T i := by
  have v : var s1 T ≠ [] := fun v => by have := (half two).1; unfold cutAt at z; rw [v] at z; dsimp only at z; rw [if_pos (show bits [] = 0 from rfl)] at z; omega
  have s : var s1 T ⊆ act T := filter_sublist.subset
  have o := pick_mem (fun a b : List (List (List Nat) × List (List Nat)) => a.length < b.length) ((var s1 T).map (bySlot s1 s2 T)) ((var s1 T).map (bySlot s1 s2 T))[0]!
  unfold best; dsimp only; generalize var s1 T = w at v s o
  cases w with
  | nil => exact (v rfl).elim
  | cons a w =>
    rcases mem_cons.1 o with o | o
    · exact ⟨a, s (.head _), o⟩
    · obtain ⟨i, r, e⟩ := mem_map.1 o; exact ⟨i, s r, e.symm⟩
theorem other {l : List Nat} (nd : l.Nodup) (two : ¬ l.length ≤ 1) (i) : ∃ j ∈ l, j ≠ i :=
  match l, nd, two with
  | a :: b :: _, nd, _ => if y : a = i then ⟨b, by simp, fun u => by simp [y, u] at nd⟩ else ⟨a, by simp, y⟩
  | [], _, t | [_], _, t => by simp at t
variable {s1 s2} (h1 : ∀ l, s1 l ⊆ l) (h2 : ∀ l, s2 l ⊆ l)
include h1 in
theorem pj_within (T m) : Within (pjK s1 T m) T m := fun u p i q => by
  obtain ⟨t, r, rfl⟩ := mem_map.1 (h1 _ p)
  by_cases l : i < t.length
  · rw [getElem!_pos _ _ (by simpa using l), getElem_map, getElem_zipIdx] at q
    simp only [Nat.zero_add] at q; split at q
    · next b => exact ⟨b, t, r, by rwa [getElem!_pos t i l]⟩
    · exact (q rfl).elim
  · rw [getElem!_neg _ _ (by simpa using l)] at q; exact (q rfl).elim
include h1 h2 in
theorem bySlot_fewer {T i y} (two : ¬ (act T).length ≤ 1) (a : i ∈ act T) (p : y ∈ bySlot s1 s2 T i) : (act y.1).length < (act T).length ∧ (act y.2).length < (act T).length := by
  obtain ⟨c, s, rfl⟩ := mem_map.1 p
  obtain ⟨_, r, rfl⟩ := mem_map.1 (h2 _ s); obtain ⟨u, -, rfl⟩ := mem_map.1 r
  obtain ⟨j, ja, ji⟩ := other (l := act T) (nodup_range.filter _) two i
  refine ⟨fewer (m := 2 ^ i) (fun w p => ?_) ja (by rw [Nat.testBit_two_pow]; simp [ji.symm]),
    fewer (m := 511 - 2 ^ i) (fun w p j o => ?_) a ((by decide : ∀ i < 9, (511 - 2 ^ i).testBit i = false) i (mem_range.1 (mem_filter.1 a).1))⟩
  · obtain ⟨_, q, rfl⟩ := mem_map.1 p; obtain ⟨w, r, rfl⟩ := mem_map.1 (mem_filter.1 q).1; exact pj_within h1 T _ w r
  · obtain ⟨a, t, c, d⟩ := pj_within h1 _ _ w p j o; exact ⟨a, t, (mem_filter.1 c).1, d⟩
include h1 h2 in
theorem factor_step (val : Nat → Nat → α) {n m T} (k : ∀ U, (act U).length < (act T).length → ¬ (act T).length ≤ 1 → prtK s1 s2 val n U = prtK s1 s2 val m U) :
    prtK s1 s2 val (n + 1) T = prtK s1 s2 val (m + 1) T := by
  rw [prtK_succ, prtK_succ]; dsimp only
  refine ite_congr rfl (fun _ => rfl) fun two => ite_congr rfl (fun z => ?_) fun z => ?_
  · have l := cutAt_lt s1 two
    rw [k _ (fewer_lt (pj_within h1 T _) l) two, k _ (fewer_lt (pj_within h1 T _) (by omega)) two]
  · obtain ⟨i, a, e⟩ := best_mem s1 s2 two (Classical.not_not.1 z)
    refine map_congr_left fun y p => ?_
    have := bySlot_fewer h1 h2 two a (e ▸ p); rw [k _ this.1 two, k _ this.2 two]
include h1 h2 in
theorem factor_count (val : Nat → Nat → α) : ∀ n m T, (act T).length ≤ n + 1 → (act T).length ≤ m + 1 → prtK s1 s2 val (n + 1) T = prtK s1 s2 val (m + 1) T
  | 0, _, _, f, _ | _ + 1, 0, _, _, f => factor_step h1 h2 val fun _ _ two => (two f).elim
  | n + 1, m + 1, _, f, g => factor_step h1 h2 val fun U l _ => factor_count val n m U (by omega) (by omega)
theorem reps_loop {β} (r : β → β → Bool) : ∀ (l : List β) a acc, eraseRepsBy.loop r a l acc ⊆ a :: l ++ acc
  | [], a, acc => by simp [eraseRepsBy.loop]
  | b :: l, a, acc => by
    rw [eraseRepsBy.loop]; split <;> refine (reps_loop r l _ _).trans fun x => ?_ <;> simp only [cons_append, mem_cons, mem_append] <;> grind
theorem srt_sub {β} [LT β] [DecidableLT β] [BEq β] (l : List β) : HiddenChild.srt l ⊆ l := fun x m => by
  rw [← mem_mergeSort (le := fun a b => !(b < a))]; unfold HiddenChild.srt eraseReps at m
  generalize mergeSort _ _ = y at m ⊢
  cases y with
  | nil => exact m
  | cons a y => simpa using reps_loop _ _ _ _ m
theorem act_le (T) : (act T).length ≤ 9 := length_filter_le ..
/-- the history proof -/
theorem factor_history (v : Nat → Nat → α) (T) {n} (l : 9 ≤ n) : prts v n T = prts v 20 T := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have := act_le T; rw [WeightIdentity.prts_eq, WeightIdentity.prts_eq]; exact factor_count srt_sub srt_sub v n 19 T (by omega) (by omega)
theorem service_eq {β} [o : ServiceOmTransport.Ops β] (v : Nat → Nat → β) : ∀ f, ServiceOmTransport.prts v f = @prts β ⟨o.ad, o.dot, o.mat, o.y, o.mats, o.sk, o.o, o.i, o.d⟩ v f
  | 0 => rfl
  | f + 1 => funext fun T => by rw [ServiceOmTransport.prts, service_eq v f]; rfl
/-- the service's proof -/
theorem factor_service {β} [ServiceOmTransport.Ops β] (v : Nat → Nat → β) (T) {n} (l : 9 ≤ n) : ServiceOmTransport.prts v n T = ServiceOmTransport.prts v 20 T := by
  rw [service_eq, service_eq]; exact @factor_history β (_) v T n l
/-- the two verifiers' own texts -/
theorem factor_texts {n} (l : 9 ≤ n) : (∀ v T, HiddenChild.prts v n T = HiddenChild.prts v 20 T) ∧ ∀ v T, ServiceTables.prts v n T = ServiceTables.prts v 20 T :=
  ⟨fun v T => by rw [HiddenChild.prts_eq, HiddenChild.prts_eq]; exact factor_history v T l, fun v T => by rw [ServiceTables.prts_eq, ServiceTables.prts_eq]; exact factor_service v T l⟩
#print axioms factor_history
#print axioms factor_service
#print axioms factor_texts
end StepBounds
