import Selection.Proof.Mqom.Resources
import Selection.Proof.MqomOne.Fit
import Selection.Proof.Ratio.Main
import Selection.Proof.Ratio.Count
/-! The probability of a clash in the ideal world. -/
namespace Selection.MqomOne
open Faest Faest.Enum Selection.Mqom
open Faest.Prog hiding pure bind
variable {P : Mqom.Params} {α β : Type}

abbrev Triple := Selection.Call 128 128

theorem clashes_append (A B Q : Log) : clashes (A ++ B) Q = (clashes A (B ++ Q) || clashes B Q) := by
  induction A with
  | nil => rfl
  | cons c A ih => simp only [List.cons_append, clashes, ih, List.append_assoc, Bool.or_assoc]

theorem clashes_of_nodup {A R : Log} (hn : (A.map (·.key)).Nodup) (h : clashes A R = true) :
    ∃ r ∈ R, ∃ c ∈ A, c.clash r = true := by
  induction A with
  | nil => cases h
  | cons c A ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    simp only [clashes, Bool.or_eq_true, List.any_eq_true, List.mem_append] at h
    rcases h with ⟨r, hr | hr, h⟩ | h
    · exact (hn.1 (List.mem_map.2 ⟨r, hr, by simp only [Selection.Call.clash, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.symm⟩)).elim
    · exact ⟨r, hr, c, .head _, h⟩
    · obtain ⟨r, hr, c', hc, h⟩ := ih hn.2 h; exact ⟨r, hr, c', .tail _ hc, h⟩

def near (v : Seen P) (r : Triple) : Bool := label v.2.1.val == label r.key

theorem eq_of_key {l : List (Slot P)} (hn : (l.map (·.key)).Nodup) {x y} (hx : x ∈ l) (hy : y ∈ l)
    (h : x.key = y.key) : x = y := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · rfl
    · exact (hn.1 (h ▸ List.mem_map_of_mem hy')).elim
    · exact (hn.1 (h ▸ List.mem_map_of_mem hx')).elim
    · exact ih hn.2 hx' hy'

theorem clash_one (v : Seen P) (r : Triple) :
    avg (fun β => ind (∃ c ∈ calls v β, c.clash r = true)) ≤ 2 / 2 ^ 128 := by
  by_cases h : ∃ x ∈ slots v, x.key.val = r.key
  · obtain ⟨x, hx, hk⟩ := h
    refine Rat.le_trans (avg_mono fun β => ind_mono (q := x.inp β = ⟨r.inp⟩ ∨ x.out β = ⟨r.out⟩) ?_)
      (Rat.le_trans (avg_ind_or_le _ _) (by rw [(unif_slot hx).1, (unif_slot hx).2]; decide +kernel))
    rintro ⟨_, hc, h⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
    simp only [Selection.Call.clash, Slot.call, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    cases eq_of_key (nodup_keys v) hx hy (GF.ext (hk.trans h.1.symm))
    exact h.2.imp GF.ext GF.ext
  · refine avg_le fun β => ind_le_of (by decide +kernel) fun h0 => False.elim ?_
    revert h0
    rintro ⟨_, hc, h'⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
    simp only [Selection.Call.clash, Slot.call, Bool.and_eq_true, beq_iff_eq] at h'
    exact h ⟨y, hy, h'.1⟩

theorem clash_session (v : Seen P) {R R' : Log} (h : ∀ r ∈ R, r.key.msb = false → r ∈ R') :
    avg (fun β => ind (clashes (calls v β) R = true)) ≤ (R'.countP (near v) : Nat) * (2 / 2 ^ 128) := by
  rw [List.countP_eq_length_filter]
  refine Rat.le_trans (avg_mono fun β => ind_mono fun hc => ?_)
    (avg_ind_exists_le_mul _ (fun r β => ∃ c ∈ calls v β, c.clash r = true) fun r _ => clash_one v r)
  have hn : ((calls v β).map (·.key)).Nodup := by
    have := nodup_map_of_inj (f := GF.val) (nodup_keys v) fun _ _ => GF.ext
    rw [List.map_map] at this
    rw [calls, List.map_map]; exact this
  obtain ⟨r, hr, c, hc, h'⟩ := clashes_of_nodup hn hc
  refine ⟨r, ?_, c, hc, h'⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
  simp only [Selection.Call.clash, Slot.call, Bool.and_eq_true, beq_iff_eq] at h'
  exact List.mem_filter.2 ⟨h r hr (h'.1 ▸ (key_slot hy).2), by rw [near, ← h'.1, (key_slot hy).1]; simp⟩

def sameLabel (s t : K) : Bool := label s.val == label t.val

/-- The number of pairs of salts with the same label. -/
def pairs : List K → Nat
  | [] => 0
  | s :: l => l.countP (sameLabel s) + pairs l

def hiddenOf : List (Seen P) → Prog Sig.empty Log
  | [] => .pure []
  | v :: vs => (vec block P.tau).bind fun β => (hiddenOf vs).bind fun B => .pure (calls v β ++ B)

theorem allHidden_eq (pk w) (vs : List (Seen P)) : (transcripts P).allHidden pk w vs = hiddenOf vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [hiddenOf, ← ih, Transcripts.allHidden, mapList]

theorem all_hiddenOf (v : Seen P) (vs : List (Seen P)) : All (fun B => B.countP (near v) ≤
    (vs.map (·.2.1)).countP (sameLabel v.2.1) * (P.tau * (depth P + 5))) (hiddenOf vs) := by
  induction vs with
  | nil => simp [hiddenOf]
  | cons u vs ih =>
    refine all_bind.2 (all_of_forall (fun β => ih.bind fun B hB => ?_) _)
    simp only [all_pure, List.countP_append, List.map_cons, List.countP_cons, Nat.add_mul]
    suffices (calls u β).countP (near v) ≤ (if sameLabel v.2.1 u.2.1 then 1 else 0) * (P.tau * (depth P + 5)) by omega
    split
    · have := length_slots_le u
      have := List.countP_le_length (p := near v) (l := calls u β)
      simp only [calls, List.length_map] at this ⊢; omega
    · rw [List.countP_eq_zero.2]; omega
      intro c hc
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
      simpa only [near, Slot.call, (key_slot hy).1, sameLabel] using ‹¬_›

theorem clash_all (vs : List (Seen P)) {Q Q' : Log} (h : ∀ r ∈ Q, r.key.msb = false → r ∈ Q') :
    (hiddenOf vs).expect (fun H => ind (clashes H Q = true)) ≤
      (pairs (vs.map (·.2.1)) * (P.tau * (depth P + 5)) + (vs.map fun v => Q'.countP (near v)).sum : Nat) *
        (2 / 2 ^ 128) := by
  induction vs with
  | nil => simp [hiddenOf, clashes, ind_false, pairs]
  | cons v vs ih =>
    simp only [hiddenOf, expect_bind, expect_pure]
    rw [expect_eq_ex (vec _ _), ex_vec ex_block, ← expect_avg_comm]
    refine Rat.le_trans (expect_mono_on (all_hiddenOf v vs) (g := fun B => ind (clashes B Q = true) +
      ((vs.map (·.2.1)).countP (sameLabel v.2.1) * (P.tau * (depth P + 5)) + Q'.countP (near v) : Nat) * (2 / 2 ^ 128))
      fun B hB => ?_) ?_
    · simp only [clashes_append, Bool.or_eq_true]
      refine Rat.le_trans (avg_ind_or_le _ _) ?_
      have h1 := clash_session v (R := B ++ Q) (R' := B ++ Q') fun r hr hm => by
        rw [List.mem_append] at hr ⊢; exact hr.imp id fun hr => h r hr hm
      have h2 : ((B ++ Q').countP (near v) : Rat) ≤ ((vs.map (·.2.1)).countP (sameLabel v.2.1) *
          (P.tau * (depth P + 5)) + Q'.countP (near v) : Nat) := by
        rw [List.countP_append]; exact_mod_cast Nat.add_le_add_right hB _
      have := Rat.mul_le_mul_of_nonneg_right h2 (show (0 : Rat) ≤ 2 / 2 ^ 128 by decide +kernel)
      rw [avg_const]; grind
    · rw [expect_add, expect_const]
      simp only [List.map_cons, pairs, List.sum_cons] at ih ⊢
      push_cast at ih ⊢
      grind

theorem sum_countP_le (vs : List (Seen P)) (Q : Log) {ν : Nat}
    (h : ∀ s, (vs.map (·.2.1)).countP (fun t : K => label t.val == s) ≤ ν) :
    (vs.map fun v => Q.countP (near v)).sum ≤ ν * Q.length := by
  induction Q with
  | nil => simp [List.map_const']
  | cons r Q ih =>
    have h1 : (vs.map fun v => (r :: Q).countP (near v)).sum =
        (vs.map fun v => Q.countP (near v)).sum + vs.countP (near · r) := by
      clear ih h
      induction vs with
      | nil => rfl
      | cons v vs ih => simp only [List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢; omega
    have h2 := h (label r.key)
    rw [List.countP_map] at h2
    rw [h1, List.length_cons, Nat.mul_succ]
    exact Nat.add_le_add ih h2

theorem avg_count_ge [Enum α] [Nonempty α] (p : α → Bool) {ρ : Rat} (h0 : 0 ≤ ρ) (h : avg (fun a => ind (p a)) ≤ ρ)
    (n k : Nat) : avg (fun v : Vector α n => ind (k ≤ v.toList.countP p)) ≤ choose n k * ρ ^ k := by
  induction n generalizing k with
  | zero =>
    rw [avg_vec_zero]
    cases k
    · simp [choose, ind_le_one]
    · rw [ind_false (by simp)]; simp [choose]
  | succ n ih =>
    cases k with
    | zero => simp [choose, ind_le_one]
    | succ k =>
      rw [avg_vec_succ]
      refine Rat.le_trans (avg_mono (g := fun v : Vector α n =>
        ind (k + 1 ≤ v.toList.countP p) + ind (k ≤ v.toList.countP p) * ρ) fun v => ?_) ?_
      · refine Rat.le_trans (avg_mono fun a => Rat.le_trans (ind_mono ?_)
          (ind_or_le (k + 1 ≤ v.toList.countP p) (k ≤ v.toList.countP p ∧ p a))) ?_
        · simp only [Vector.toList_push, List.countP_append, List.countP_singleton]; grind
        · simp only [ind_and, avg_add, avg_const, avg_mul_left]
          have := Rat.mul_le_mul_of_nonneg_left h (ind_nonneg (k ≤ v.toList.countP p))
          grind
      · have h1 := ih (k + 1)
        have h2 := Rat.mul_le_mul_of_nonneg_right (ih k) h0
        rw [avg_add, avg_mul_right, choose]; push_cast
        rw [Rat.pow_succ] at h1 ⊢
        grind

/-- More than `ν` sessions share a value. -/
theorem avg_multi [Enum α] [Nonempty α] {m : Nat} (pre : α → BitVec m) (h : Reg pre) (n ν : Nat) :
    avg (fun v : Vector α n => ind (∃ s, ν < v.toList.countP (pre · == s))) ≤ choose n (ν + 1) / 2 ^ (m * ν) := by
  have hp : (0 : Rat) < 2 ^ m := Rat.pow_pos (by decide)
  have := avg_ind_exists_le_mul (elems : List (BitVec m)) (fun s (v : Vector α n) => ν + 1 ≤ v.toList.countP (pre · == s))
    fun s _ => avg_count_ge (pre · == s) (ρ := 1 / 2 ^ m) (by rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.2 hp))
      (by simp only [beq_iff_eq]; rw [h.ind_eq s]; simp) n (ν + 1)
  refine Rat.le_trans (avg_mono fun v => ind_mono fun ⟨s, hs⟩ => ⟨s, complete s, hs⟩) (Rat.le_trans this ?_)
  have hc : ((elems : List (BitVec m)).length : Rat) = 2 ^ m := by
    have := card_bitVec m; rw [card] at this; rw [this]; push_cast; rfl
  have h1 : ((1 : Rat) / 2 ^ m) ^ ν = 1 / 2 ^ (m * ν) := by
    clear this
    induction ν with
    | zero => simp; grind
    | succ ν ih =>
      have : (2 : Rat) ^ (m * (ν + 1)) = 2 ^ (m * ν) * 2 ^ m := by
        exact_mod_cast congrArg (Nat.cast : Nat → Rat) (by rw [Nat.mul_succ, Nat.pow_add] : 2 ^ (m * (ν + 1)) = _)
      rw [Rat.pow_succ, ih, this]; grind
  rw [hc, Rat.pow_succ, h1, Rat.div_def, Rat.div_def, Rat.div_def]
  generalize ((2 : Rat) ^ (m * ν))⁻¹ = x
  clear this h1 hc
  generalize (2 : Rat) ^ m = y at hp
  have : y * (choose n (ν + 1) * (1 * x * (1 * y⁻¹))) = choose n (ν + 1) * x := by grind
  rw [this]; exact Rat.le_refl

theorem reg_label : Reg fun s : K => label s.val := (Reg.extract 0 104 (by decide)).comp Reg.gf_val

theorem pairs_push (l : List K) (t : K) : pairs (l ++ [t]) = pairs l + l.countP (sameLabel · t) := by
  induction l with
  | nil => rfl
  | cons s l ih => simp only [List.cons_append, pairs, ih, List.countP_append, List.countP_cons, List.countP_nil]; omega

theorem avg_pairs (n : Nat) : avg (fun v : Vector K n => (pairs v.toList : Rat)) ≤ n * n / 2 * (1 / 2 ^ 104) := by
  induction n with
  | zero => rw [avg_vec_zero]; simp [pairs]; grind
  | succ n ih =>
    have h (v : Vector K n) : avg (fun t => (pairs (v.push t).toList : Rat)) = pairs v.toList + n * (1 / 2 ^ 104) := by
      simp only [Vector.toList_push, pairs_push, Rat.natCast_add, avg_add, avg_const, ← lsum_ind_eq_countP, avg_lsum]
      rw [lsum_congr (g := fun _ => 1 / 2 ^ 104) fun s _ => ?_, lsum_const, Vector.length_toList]
      simp only [sameLabel, beq_iff_eq, eq_comm (a := label s.val)]
      rw [reg_label.ind_eq, card_bitVec]; congr 1
    rw [avg_vec_succ]
    simp only [h, avg_add, avg_const]
    have : (0 : Rat) ≤ 1 / 2 ^ 104 := by decide +kernel
    push_cast; grind

/-! The calls of the ideal world -/

theorem calls_expand (salt s u) : Calls (expand (P := P) salt s u) (s.size - 1) := by
  induction s generalizing u with
  | leaf => trivial
  | node id l r il ir =>
    exact ((calls_dm _ _).seq fun _ => (il _).seq fun _ => (ir _).last).mono (by
      have := l.size_pos; have := r.size_pos; simp only [Shape.size]; omega)
theorem calls_expandOpen (salt) {s} (m : Heap Bool s) (z) : Calls (expandOpen (P := P) salt m z) (s.size - 1) := by
  induction m generalizing z with
  | leaf => trivial
  | @node id l r ml mr il ir =>
    rw [expandOpen]; split
    · exact ((il _).seq fun _ => (ir _).last).mono (by simp only [Shape.size]; omega)
    · exact (calls_expand ..).last
theorem calls_leavesWith (salt s hd) : Calls (leavesWith (P := P) salt s hd) (P.tau * (2 ^ P.ell * 5)) :=
  calls_tabulate fun _ => calls_mapM (m := 5) (fun u => by
    cases u; trivial
    exact (calls_dm _ _).seq fun _ => (calls_dm _ _).seq fun _ => (calls_dm _ _).seq fun _ => (calls_dm _ _).seq fun _ =>
      (calls_dm _ _).last) _
theorem calls_derive (id nonce) : Calls (Mqom.deriveChallenge (P := P) id nonce) 0 := by
  have he (x : BitVec 126) (b : BitVec 2) (hb : b.msb) (p : K) : Calls (enc (P := P) ⟨b ++ x⟩ p) 0 :=
    (atMost_ask _).mono (by
      have : (b ++ x).msb = true := by rw [BitVec.msb_append]; simpa using hb
      simp [Call.counts, this])
  refine (calls_hash _ _).skip fun _ => (he _ _ rfl _).skip fun _ => (he _ _ rfl _).skip fun _ => ?_
  split
  · exact (calls_hash _ _).last
  · trivial
theorem calls_search (id n) : Calls (search (P := P) id n) 0 := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine Calls.skip (calls_derive _ _).last ?_
    rintro (_ | _)
    · exact ih
    · trivial

variable (f : Fns P) (base : Log)

/-- Besides the calls in `base`, the program makes at most `n` different calls that count. -/
def Covered (p : Prog (O P) α) (n : Nat) : Prop :=
  All (fun r => ∃ Q' : Log, Q'.length ≤ n ∧ ∀ x ∈ r.2, x.key.msb = false → x ∈ base ++ Q') (withFns f (logged p))

variable {f base}

theorem all_withFns {Q : α → Prop} {p : Prog (O P) α} (h : All Q p) : All Q (withFns f p) := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact ih _ (h _)

theorem Covered.of_calls {p : Prog (O P) α} {n} (h : Calls p n) : Covered f base p n :=
  all_withFns ((all_logged h).mono fun r hr => ⟨_, hr, fun x hx hm =>
    List.mem_append_right _ (List.mem_filter.2 ⟨hx, by simp [hm]⟩)⟩)

theorem Covered.mono {p : Prog (O P) α} {n m} (h : Covered f base p n) (hm : n ≤ m) : Covered f base p m :=
  All.mono h fun _ ⟨Q, h1, h2⟩ => ⟨Q, Nat.le_trans h1 hm, h2⟩

theorem Covered.seq {p : Prog (O P) α} {k : α → Prog (O P) β} {n m} (h : Covered f base p n)
    (hk : ∀ a, Covered f base (k a) m) : Covered f base (p >>= k) (n + m) := by
  rw [Covered, logged_bind]
  simp only [withFns, bind_eq, lift_bind]
  exact All.bind h fun r ⟨Q, h1, h2⟩ => All.bind (hk r.1) fun r' ⟨Q', h3, h4⟩ => ⟨Q ++ Q', by simp; omega, fun x hx hm => by
    simp only [List.mem_append] at hx h2 h4 ⊢; grind⟩

theorem Covered.pure (a : α) : Covered f base (pure a) 0 := ⟨[], Nat.le_refl _, nofun⟩

theorem Covered.vec {p : Prog (O P) α} {n} (h : Covered f base p n) (m) : Covered f base (vec p m) (m * n) := by
  induction m with
  | zero => exact (Covered.pure _).mono (Nat.zero_le _)
  | succ m ih => exact Nat.succ_mul m n ▸ ih.seq fun _ => h.seq (m := 0) fun _ => .pure _

theorem covered_equations (seed) : Covered f (lg f (equations seed)) (equations seed) 0 := by
  rw [Covered, withFns, lift_det (det_logged (det_equations _))]
  exact ⟨[], Nat.le_refl _, fun x hx _ => List.mem_append_left _ hx⟩

theorem calls_coins (p : Prog Sig.empty α) : Calls (coinsOnly p : Prog (O P) α) 0 := by
  induction p with
  | pure a => trivial
  | unif n k ih => exact ih
  | query q => exact q.elim

theorem covered_session (pk : PK P) (w) :
    Covered f (lg f (equations pk.seed)) ((transcripts P).idealSession pk w) (nodeCalls P) := by
  have h1 (salt t l) : Covered f (lg f (equations pk.seed)) (finish pk w salt t l) 0 :=
    (covered_equations _).seq (m := 0) fun _ => Covered.seq (n := 0) (m := 0) (.of_calls
      (calls_tabulate (m := 0) fun _ => (calls_hash _ _).skip fun _ => Calls.last (calls_hash _ _).last)) fun _ => .pure _
  have h2 (salt i z β c a b) : Covered f (lg f (equations pk.seed)) (preWith pk w salt i z β c a b) (nodeCalls P) :=
    ((Covered.of_calls (calls_expandOpen ..)).seq fun _ => (Covered.of_calls (calls_leavesWith ..)).seq (h1 _ _)).mono
      (by rw [size_shape, nodeCalls]; cases P <;> decide)
  unfold Transcripts.idealSession
  rw [← Nat.zero_add (nodeCalls P)]
  refine .seq (.of_calls (calls_vec (atMost_bits _ _) _)) fun _ => ?_
  rw [← Nat.zero_add (nodeCalls P)]
  refine .seq (.of_calls (calls_search ..)) fun _ => ?_
  rw [← Nat.zero_add (nodeCalls P)]
  refine .seq (.of_calls (calls_coins _)) fun _ => ?_
  exact .seq (m := 0) (.seq (m := 0) (h2 ..) fun _ => .pure _) fun _ => .pure _

theorem ex_logged_fst (p : Prog (O P) α) (g) : ex f (logged p) (fun r => g r.1) = ex f p g := by
  rw [logged_eq]
  generalize ([] : Log) = s
  induction p generalizing s with
  | pure a => rfl
  | unif n k ih => exact congrArg (fun h => sumFin (n + 1) h / _) (funext fun i => ih i s)
  | query q k ih => exact ih _ _

theorem ex_vec_proj [Enum β] {p : Prog (O P) α} {π : α → β} (h : ∀ g, ex f p (fun a => g (π a)) = avg g) (n G) :
    ex f (vec p n) (fun v => G (v.map π)) = avg G := by
  induction n with
  | zero => rw [avg_vec_zero]; exact congrArg G (by simp)
  | succ n ih =>
    rw [avg_vec_succ, ← ih]
    refine (ex_bind _ _ _).trans (congrArg _ (funext fun v => (ex_bind _ _ _).trans ?_))
    rw [← h]; exact congrArg _ (funext fun a => congrArg G (by simp))

theorem salt_session (pk : PK P) (w g) :
    ex f ((transcripts P).idealSession pk w) (fun a => g a.2.2.1) = avg g := by
  have h ch : ((transcripts P).seen ch).expect (fun a => g a.2.1) = avg g := by
    simp only [expect_seen ch, avg_prod (α := K), avg_const]
  simp only [Transcripts.idealSession, ex_bind, ex_pure, ex_const, ex_coins]
  exact (congrArg _ (funext fun _ => (congrArg _ (funext h)).trans (ex_const ..))).trans (ex_const ..)

/-- The part of the bound that depends on the salts. -/
noncomputable def saltTerm (P : Mqom.Params) (ν : Nat) (salts : List K) : Rat :=
  (pairs salts * (P.tau * (depth P + 5)) : Nat) * (2 / 2 ^ 128) +
    ind (∃ s, ν < salts.countP (fun t : K => label t.val == s))

theorem clash_le (vs : List (Seen P)) {Q Q' : Log} (h : ∀ r ∈ Q, r.key.msb = false → r ∈ Q') {ν n : Nat}
    (hn : Q'.length ≤ n) : (hiddenOf vs).expect (fun H => ind (clashes H Q = true)) ≤
      saltTerm P ν (vs.map (·.2.1)) + (ν * n : Nat) * (2 / 2 ^ 128) := by
  have h0 : (0 : Rat) ≤ 2 / 2 ^ 128 := by decide +kernel
  have h1 (k : Nat) : (0 : Rat) ≤ k * (2 / 2 ^ 128) := Rat.mul_nonneg Rat.natCast_nonneg h0
  rw [saltTerm]
  by_cases hm : ∃ s, ν < (vs.map (·.2.1)).countP (fun t : K => label t.val == s)
  · have := expect_le (hiddenOf vs) fun H => ind_le_one (clashes H Q = true)
    have := h1 (ν * n); have := h1 (pairs (vs.map (·.2.1)) * (P.tau * (depth P + 5)))
    rw [ind_true hm]; grind
  · have h2 := Nat.le_trans (sum_countP_le vs Q' fun s => Nat.le_of_not_lt fun h => hm ⟨s, h⟩) (Nat.mul_le_mul_left ν hn)
    have h3 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h2) h0
    have := clash_all vs h
    rw [Rat.natCast_add] at this
    rw [ind_false hm]; grind

theorem avg_saltTerm (ν n : Nat) : avg (fun v : Vector K n => saltTerm P ν v.toList) ≤
    choose n (ν + 1) / 2 ^ (104 * ν) + n ^ 2 * (P.tau * (depth P + 5)) / 2 ^ 232 := by
  have h1 := avg_multi (fun s : K => label s.val) reg_label n ν
  have h2 := Rat.mul_le_mul_of_nonneg_right (avg_pairs n)
    (show (0 : Rat) ≤ (P.tau * (depth P + 5) : Nat) * (2 / 2 ^ 128) from
      Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel))
  simp only [saltTerm, avg_add, Rat.natCast_mul (pairs _), Rat.mul_assoc, avg_mul_right]
  push_cast at h2 ⊢
  grind

theorem clashProb_le (H : Hashes P) (E) (ν qp q : Nat) (D) (hD : Budget D qp q) :
    (transcripts P).clashProb (cipherIn H) E qp D ≤ 2 * ν * (q + genCalls P + qp * nodeCalls P : Nat) / 2 ^ 128 +
      choose qp (ν + 1) / 2 ^ (104 * ν) + qp ^ 2 * (P.tau * (depth P + 5)) / 2 ^ 232 := by
  let f : Fns P := (cipherIn H).fns E
  have e : (transcripts P).clashProb (cipherIn H) E qp D = ex f (logged ((transcripts P).idealWorld qp D)) fun r =>
      (hiddenOf r.1.2.2).expect fun Hc => ind (clashes Hc r.2 = true) := by
    simp only [Transcripts.clashProb, prob_eq, bind_eq, expect_bind, allHidden_eq, pure_eq, expect_pure]; rfl
  have hg (g) : ex f (logged gen) g = avg fun w => avg fun seed =>
      g ((ev f (publicKey w seed), w), lg f (equations seed)) := by
    have : (gen : Prog (O P) _) = coinsOnly (vec block 2) >>= fun w => coinsOnly (bits 256) >>= fun seed =>
        publicKey w seed >>= fun pk => pure (pk, w) := rfl
    rw [this]
    simp only [exl_bind, exl_coins, exl_det f (det_publicKey ..), exl_det f (det_pure _), expect_bits, List.append_nil,
      ev_pure, lg_pure, List.nil_append, expect_eq_ex (vec _ _), ex_vec ex_block]
    simp only [publicKey, lg_bind, lg_pure, List.nil_append]
  rw [e, Transcripts.idealWorld, exl_bind, hg]
  refine avg_le fun w => avg_le fun seed => ?_
  generalize hpk : ev f (publicKey w seed) = pk
  have hs : seed = pk.seed := by rw [← hpk]; simp [publicKey]
  subst hs
  have hb : ((lg f (equations pk.seed)).filter (!·.key.msb)).length ≤ genCalls P := All.ev (all_logged (calls_equations _))
  have hc := ((covered_session (f := f) pk w).vec qp).seq fun v =>
    (Covered.of_calls (hD pk (v.toList.map (·.1)) (by simp))).seq fun _ => Covered.pure (pk, w, v.toList.map (·.2))
  refine Rat.le_trans (expect_mono_on hc (g := fun r => saltTerm P ν (r.1.2.2.map (·.2.1)) +
    (ν * (q + genCalls P + qp * nodeCalls P) : Nat) * (2 / 2 ^ 128)) fun r ⟨Q', h1, h2⟩ => ?_) ?_
  · refine clash_le _ (Q' := (lg f (equations pk.seed)).filter (!·.key.msb) ++ Q') (fun x hx hm => ?_)
      (by rw [List.length_append]; omega)
    simp only [List.mem_append, List.mem_filter, hm] at hx h2 ⊢
    grind
  · rw [expect_add, expect_const]
    have h3 := (ex_logged_fst (f := f) _ fun a : PK P × Vector K 2 × List (Seen P) =>
      saltTerm P ν (a.2.2.map (·.2.1))).trans (b := ex f (vec ((transcripts P).idealSession pk w) qp >>= fun v =>
        D pk (v.toList.map (·.1)) >>= fun _ => pure (pk, w, v.toList.map (·.2))) _)
        (c := avg fun v : Vector K qp => saltTerm P ν v.toList) (by
      simp only [ex_bind, ex_pure, ex_const, ← ex_vec_proj (salt_session (f := f) pk w), Vector.toList_map, List.map_map]
      rfl)
    have h4 := avg_saltTerm (P := P) ν qp
    rw [← h3] at h4
    simp only [ex] at h4
    simp only [withFns]
    push_cast at h4 ⊢
    grind

theorem idealBound : IdealBound := by
  intro P H ν qp q D hD qE bound
  have h1 := Ratio.hiddenCalls (scheme P) _ _ (cipherIn H) (transcripts P) sim (fit H) qp D
  have h2 : icm (fun E => (transcripts P).clashProb (cipherIn H) E qp D) ≤ bound :=
    expect_le _ fun E => clashProb_le H E ν qp q D hD
  exact ⟨Rat.le_trans h1.1 h2, Rat.le_trans h1.2 h2⟩

theorem budgetCounts : BudgetCounts := by
  intro P c q
  have : Nonempty (PK P) := ⟨⟨0, .replicate _ 0⟩⟩
  cases c <;> simp [Budget, AtMost, Call.counts] <;> grind

end Selection.MqomOne
