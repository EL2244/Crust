import NistP.Small.Extra.Every
import NistP.Small.Check.ExtraGroup
/-! # fastp_check_claims for every count whose groups are proved, from these and single claims -/
namespace NistP.Small.Extra
open Isa (W)
open NistP.Edge NistP.Edge.Sym Across

/-- Parameters: the room, the curve, the extra, the work area, the claims, the random bytes -/
def stageSum (name : String) (more claims random : ℕ) : Sum :=
  ⟨name, [.arr 0 true true, .arr 1 true true, .arr 2 true true, .arr 3 true true, .arr 4 true false, .arr 5 true false],
    [⟨8, 8 * roomWords, true⟩, ⟨8, 8 * curveWords, true⟩, ⟨8, 8 * more, true⟩, ⟨8, 8 * workWords, true⟩, ⟨1, claims, false⟩, ⟨1, random, false⟩], false, true, 0, none⟩
def groupCall (n : ℕ) : Code := .ret (calls "fastp_group" [.get 1, .get 2, .narrow (.get 3) (.num (8 * workWords)), .get 0, .get 4, .get 5, .num n])

/-- As Scene, with a room in place of the output and two inputs, which may overlap each other -/
structure Stage (P : Program) (m : Mem) (c e w r a z : Ptr) (xc xe : List W) (claims random : Bytes) : Prop where
  first : Scene P m c e w r a xc xe (8 * roomWords) claims
  second : Scene P m c e w r z xc xe (8 * roomWords) random
  room : ∃ x, Stored m r roomWords x

/-- Only room and work area have changed, and they hold words. -/
def Left (m : Mem) (w r : Ptr) (Q : ℕ → Prop) (v : Val) (m' : Mem) : Prop :=
  m'.size = m.size ∧ Frame m m' (fun b k => Within r (8 * roomWords) b k ∨ Within w (8 * workWords) b k) ∧ (∃ x, Stored m' w workWords x) ∧ (∃ x, Stored m' r roomWords x) ∧ ∃ o, v = .int o ∧ Q o

/-- The texts of some and of fastp_check_claims as they are read; the size of numbers lies 1440 bytes into the curve. -/
def someText : Func :=
  let op (o : Edge.Op) := Code.bin o i32
  ⟨7, 11, .seq (.set 7 (.get 0)) <| .seq (.set 8 (calls "fastp_group" [.get 7, .get 1, .get 2, .get 3, .get 4, .get 5, .get 6])) <| .seq (.seq (.set 9 (.num 0)) (.loop
    (.seq (.ite (.ite (op .lt (.get 9) (.get 6)) (op .eq (.get 8) (.num 2)) (.num 0)) .unset .brk)
      (.ite (calls "fastp_check_claim" [.get 0, .get 1, .get 2, .step 1 i32 (.get 4) (op .mul (op .mul (.num 6) (.load 4 (at' 7 1440))) (.get 9))]) (.ret (.num 1)) .unset))
    (.set 9 (op .add (.get 9) (.num 1))))) (.ret (op .eq (.get 8) (.num 1)))⟩
def claimsText : Func :=
  let op (o : Edge.Op) := Code.bin o u64
  ⟨7, 9, .seq (.set 7 (calls "curve.c:size_of" [.get 0, .get 1])) <| .seq (.ite (op .eq (.get 7) (.num 0)) (.ret (.num 1)) .unset) <| .seq (.seq (.set 8 .unset) (.loop
    (.seq (.ite (op .gt (.get 6) (.num 0)) .unset .brk) (.seq (.set 8 (op .div (.get 6) (op .div (op .sub (op .add (.get 6) (.num 83)) (.num 1)) (.num 83))))
      (.ite (calls "curve.c:some" [.get 0, .get 1, .get 2, .get 3, .get 4, .get 5, .cast u64 i32 (.get 8)]) (.ret (.num 1)) .unset)))
    (.seq (.set 4 (.step 1 u64 (.get 4) (op .mul (op .mul (.num 6) (.get 7)) (.get 8)))) (.seq (.set 5 (.step 1 u64 (.get 5) (op .mul (.num 16) (.get 8)))) (.set 6 (op .sub (.get 6) (.get 8))))))) (.ret (.num 0))⟩

/-- The size of the first group of n claims -/
def firstGroup (n : ℕ) : ℕ := n / ((n + 83 - 1) / 83)
theorem firstGroup_fits {n : ℕ} (h : 0 < n) : 0 < firstGroup n ∧ firstGroup n ≤ n ∧ firstGroup n ≤ 83 := by
  have k : 0 < (n + 83 - 1) / 83 ∧ (n + 83 - 1) / 83 ≤ n := by omega
  exact ⟨Nat.div_pos k.2 k.1, Nat.div_le_self .., Nat.div_le_of_le_mul (by omega)⟩
/-- The groups into which the call cuts its claims -/
def groups {α : Type} (l : List α) : List (List α) := if h : l = [] then [] else l.take (firstGroup l.length) :: groups (l.drop (firstGroup l.length))
termination_by l.length
decreasing_by have := firstGroup_fits (List.length_pos_iff.2 h); simp; omega
theorem groups_flatten {α : Type} (l : List α) : (groups l).flatten = l := by
  fun_induction groups l <;> simp [*]

/-- Claims with their random bytes, as the two inputs -/
def Rowed (s : ℕ) (l : List (Bytes × Bytes)) : Prop := ∀ x ∈ l, x.1.length = 6 * s ∧ x.2.length = 16
def firsts (l : List (Bytes × Bytes)) : Bytes := (l.map (·.1)).flatten
def seconds (l : List (Bytes × Bytes)) : Bytes := (l.map (·.2)).flatten

/-- What the two loops ask of the functions that they call, on curves and extras of which K holds.  true': a claim holds; passes: the equation of a group; listed: the groups that are proved. -/
structure Parts (s : ℕ) (P : Program) (Y : Outside) (K : List W → List W → Prop) (true' : Bytes → Prop) (passes listed : List (Bytes × Bytes) → Prop) : Prop where
  word : ∀ xc xe, K xc xe → (xc.getD 180 0).toNat % 2 ^ 32 = s
  size : ∀ m c e w o i xc xe, K xc xe → Scene P m c e w o i xc xe 0 [] → Edge.Call P Y "curve.c:size_of" [.ptr c, .ptr e] m (After m w o 0 (· = [[s]]))
  claim : ∀ m c e w o i xc xe x, x.length = 6 * s → K xc xe → Scene P m c e w o i xc xe 0 x →
    Edge.Call P Y "fastp_check_claim" [.ptr c, .ptr e, .ptr w, .ptr i] m (After m w o 0 fun out => ∃ v, out = [[v]] ∧ (v = 0 ↔ true' x))
  group : ∀ m c e w r a z xc xe l, 0 < l.length → l.length ≤ 83 → listed l → Rowed s l → K xc xe → Stage P m c e w r a z xc xe (firsts l) (seconds l) →
    Edge.Call P Y "fastp_group" [.ptr c, .ptr e, .ptr w, .ptr r, .ptr a, .ptr z, .int l.length] m (Left m w r fun o => o ≤ 2 ∧ (o = 0 → passes l) ∧ (o = 1 → ¬ ∀ x ∈ l, true' x.1))

/-- The status is 0 or 1; it is 0 if all claims hold, and only if each group passes or has true claims only. -/
def Verdict (true' : Bytes → Prop) (passes : List (Bytes × Bytes) → Prop) (gs : List (List (Bytes × Bytes))) (o : ℕ) : Prop :=
  o ≤ 1 ∧ ((∀ g ∈ gs, ∀ x ∈ g, true' x.1) → o = 0) ∧ (o = 0 → ∀ g ∈ gs, passes g ∨ ∀ x ∈ g, true' x.1)

/-- The call gives this verdict on fewer than 2^50 claims, if their groups are listed. -/
def ChecksAll (s : ℕ) (P : Program) (Y : Outside) (K : List W → List W → Prop) (true' : Bytes → Prop) (passes listed : List (Bytes × Bytes) → Prop) : Prop :=
  ∀ m c e w r a z xc xe (l : List (Bytes × Bytes)), l.length < 2 ^ 50 → Rowed s l → (∀ g ∈ groups l, listed g) → K xc xe → Stage P m c e w r a z xc xe (firsts l) (seconds l) →
    Edge.Call P Y "fastp_check_claims" [.ptr c, .ptr e, .ptr w, .ptr r, .ptr a, .ptr z, .int l.length] m (Left m w r (Verdict true' passes (groups l)))

variable {s : ℕ} {P : Program} {Y : Outside} {K true' passes listed} {m m' : Mem} {c e w r a z : Ptr} {xc xe : List W} {x y : Bytes}

theorem Stored.bytes {p n l} (h : Stored m p n l) (j) (hj : j < 8 * n) : ∃ b, m.cell p.blk (p.off + j) = .byte b :=
  ⟨_, by rw [← (h.2.2 (j / 8) _ (List.getElem?_eq_getElem (by rw [h.2.1]; omega))).2 (j % 8) (by omega)]; congr 1; omega⟩
theorem Stage.after {Q v} (S : Stage P m c e w r a z xc xe x y) (h : Left m w r Q v m') : Stage P m' c e w r a z xc xe x y :=
  let ⟨_, f, hw, ⟨_, hr⟩, _⟩ := h; ⟨S.first.after f hw hr.bytes, S.second.after f hw hr.bytes, _, hr⟩
theorem Stage.part (S : Stage P m c e w r a z xc xe x y) {i k j n} (h1 : i + k ≤ x.length) (h2 : j + n ≤ y.length) :
    Stage P m c e w r { a with off := a.off + i } { z with off := z.off + j } xc xe ((x.drop i).take k) ((y.drop j).take n) :=
  ⟨S.first.part (a := 0) (by omega) h1, S.second.part (a := 0) (by omega) h2, S.room⟩
theorem Left.trans {m2 Q Q' v v'} (h : Left m w r Q v m') (k : Left m' w r Q' v' m2) : Left m w r Q' v' m2 :=
  ⟨k.1.trans h.1, frame_trans h.1 h.2.1 k.2.1 fun _ _ => id, k.2.2⟩
theorem Left.new {Q Q' v o} (h : Left m w r Q v m') (q : Q' o) : Left m w r Q' (.int o) m' := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, o, rfl, q⟩
theorem Stage.left (S : Stage P m c e w r a z xc xe x y) : Left m w r (fun _ => True) (.int 0) m := ⟨rfl, fun _ _ => ⟨rfl, fun _ _ => rfl⟩, S.first.work.2.2, S.room, 0, rfl, trivial⟩
/-- A call without output leaves the room as it is. -/
theorem Stage.left_of (S : Stage P m c e w r a z xc xe x y) {Q v} (h : After m w { r with off := r.off + 0 } 0 Q v m') : Left m w r (fun o => Q [[o]]) v m' := by
  obtain ⟨sz, f, hw, o, k, out, rfl, lo, -, q⟩ := h
  obtain rfl := List.length_eq_zero_iff.1 lo
  obtain ⟨l, hr⟩ := S.room
  refine ⟨sz, frame_trans rfl (fun _ _ => ⟨rfl, fun _ _ => rfl⟩) f fun _ _ h => h.imp_left fun z => by unfold Within at z; omega, hw, ⟨l, room_of f hr.1, hr.2.1, fun j v hj => (hr.2.2 j v hj).congr fun t ht => ?_⟩, o, rfl, by simpa [shown] using q⟩
  have := (List.getElem?_eq_some_iff.1 hj).1
  have := hr.2.1
  exact (f _ (inside ((Mem.room_iff ..).1 hr.1).1)).2 _ fun q => q.elim (fun z => by unfold Within at z; omega) (away (List.rel_of_pairwise_cons S.first.apart (a' := (w, _)) (by simp)) ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩)

theorem rowed {l} (h : Rowed s l) (k) : ((firsts l).length = 6 * s * l.length ∧ (firsts l).drop (6 * s * k) = firsts (l.drop k) ∧ (firsts l).take (6 * s * k) = firsts (l.take k)) ∧
    (seconds l).length = 16 * l.length ∧ (seconds l).drop (16 * k) = seconds (l.drop k) ∧ (seconds l).take (16 * k) = seconds (l.take k) := by
  have a := flatten_part (l.map (·.1)) (List.forall_mem_map.2 fun x hx => (h x hx).1) k
  have b := flatten_part (l.map (·.2)) (List.forall_mem_map.2 fun x hx => (h x hx).2) k
  simpa only [firsts, seconds, List.length_map, List.map_drop, List.map_take] using And.intro a b

theorem small32 {o : Edge.Op} {v a b x y q} (h : Is v a (.int x)) (k : Is v b (.int y)) (e : o.eval i32 x y = some q) : Is v (.bin o i32 a b) (.int q) :=
  fun _ _ _ _ _ q => Wp.bin (h _ _ _ _ _ (k _ _ _ _ _ (by rw [Nat'_int, e]; exact q)))
theorem val32 {x : ℕ} (h : x < 2 ^ 31) : i32.val x = x := by simp only [Ty.val, i32]; rw [if_neg]; simp; omega
theorem mul32 {x y : ℕ} (a : x < 2 ^ 31) (b : y < 2 ^ 31) (h : x * y < 2 ^ 31) : Edge.Op.mul.eval i32 x y = some (x * y) := Op.mul_small (by simp [i32]; omega) (by simp [i32]; omega) (by simp [i32]; omega)

theorem some_does (text : P.funcs.lookup "curve.c:some" = some someText) (small : 0 < s ∧ s < 100) (T : Parts s P Y K true' passes listed) {l} (any : 0 < l.length) (few : l.length ≤ 83) (li : listed l) (ro : Rowed s l) (k : K xc xe)
    (S : Stage P m c e w r a z xc xe (firsts l) (seconds l)) : Edge.Call P Y "curve.c:some" [.ptr c, .ptr e, .ptr w, .ptr r, .ptr a, .ptr z, .int l.length] m (Left m w r (Verdict true' passes [l])) := by
  let vars (p o i : Val) : Array Val := #[.ptr c, .ptr e, .ptr w, .ptr r, .ptr a, .ptr z, .int l.length, p, o, i, .unset]
  have g0 {p o i} : Is (vars p o i) (.get 0) (.ptr c) := .get 0
  have g1 {p o i} : Is (vars p o i) (.get 1) (.ptr e) := .get 1
  have g2 {p o i} : Is (vars p o i) (.get 2) (.ptr w) := .get 2
  have g3 {p o i} : Is (vars p o i) (.get 3) (.ptr r) := .get 3
  have g4 {p o i} : Is (vars p o i) (.get 4) (.ptr a) := .get 4
  have g5 {p o i} : Is (vars p o i) (.get 5) (.ptr z) := .get 5
  have g6 {p o i} : Is (vars p o i) (.get 6) (.int l.length) := .get 6
  have g7 {o i} : Is (vars (.ptr c) o i) (.get 7) (.ptr c) := .get 7
  have g8 {p o i} : Is (vars p (.int o) i) (.get 8) (.int o) := .get 8
  have g9 {p o i} : Is (vars p o (.int i)) (.get 9) (.int i) := .get 9
  have shrink {m' : Mem} (h : m'.size = m.size) : m'.shrink m.size = m' := by simp [Array.shrink_eq_take, ← h]
  obtain ⟨fl, -⟩ := (rowed ro 0).1
  obtain ⟨-, a1, a2, -⟩ := (Mem.ok_iff ..).1 S.first.inp.1
  refine Call.enter text rfl (by decide) (Wp.seq (Wp.set (g0 (p := .unset) (o := .unset) (i := .unset) _ _ _ _ _ ⟨show 7 < 11 by decide, Wp.seq (Wp.set (Wp.call (Wp.fn (Is.args (v := vars (.ptr c) .unset .unset)
    (.cons ⟨g7, nofun⟩ (.cons ⟨g1, nofun⟩ (.cons ⟨g2, nofun⟩ (.cons ⟨g3, nofun⟩ (.cons ⟨g4, nofun⟩ (.cons ⟨g5, nofun⟩ (.cons ⟨g6, nofun⟩ .nil))))))) ?_))))⟩)))
  refine (T.group _ _ _ _ _ _ _ _ _ l any few li ro k S).mono fun v m1 L1 => ?_
  obtain ⟨o, rfl, o2, o0, o1⟩ := L1.2.2.2.2
  refine ⟨show 8 < 11 by decide, Wp.seq (Wp.seq (Wp.set (Wp.num ⟨show 9 < 11 by decide, ?_⟩)))⟩
  refine Wp.loop (fun (i : ℕ) v m' => v = vars (.ptr c) (.int o) (.int i) ∧ i ≤ l.length ∧ Left m w r (fun _ => True) (.int 0) m' ∧ (o = 2 → ∀ x ∈ l.take i, true' x.1)) (l.length - ·) (a := 0)
    ⟨rfl, by omega, L1.new trivial, by simp⟩ ?_
  rintro i _ m2 ⟨rfl, il, L2, ok⟩
  have S2 := S.after L2
  have test : Is (vars (.ptr c) (.int o) (.int i)) (.ite (.bin .lt i32 (.get 9) (.get 6)) (.bin .eq i32 (.get 8) (.num 2)) (.num 0)) (.int (decide (i < l.length ∧ o = 2)).toNat) :=
    (small32 g9 g6 (q := (decide (i < l.length)).toNat) (by simp [Edge.Op.eval, val32 (show i < _ by omega), val32 (show l.length < _ by omega)])).ite
      (fun h => small32 g8 .num (by by_cases q : o = 2 <;> simp [Edge.Op.eval, h, q])) fun h => by simpa [h] using Is.num
  refine Wp.seq (Wp.ite (test _ _ _ _ _ ?_))
  by_cases go : i < l.length ∧ o = 2; swap
  · simp only [go, decide_false, Bool.toNat_false, Val.truth, bne_self_eq_false, Opt_some, Bool.false_eq_true, if_false]
    refine Wp.brk (Wp.ret (small32 g8 .num (q := (decide (o = 1)).toNat) (by by_cases q : o = 1 <;> simp [Edge.Op.eval, q]) _ _ _ _ _ ?_))
    show Left _ _ _ _ _ _
    rw [shrink L2.1]
    refine L2.new ⟨by cases decide (o = 1) <;> decide, fun all => by simpa using fun q => o1 q (all l (.head _)), fun q => List.forall_mem_singleton.2 ?_⟩
    have : o ≠ 1 := by simpa using q
    by_cases q0 : o = 0
    · exact .inl (o0 q0)
    · exact .inr (by simpa only [List.take_of_length_le (show l.length ≤ i by omega)] using ok (by omega))
  simp only [go, and_self, decide_true, Bool.toNat_true, Val.truth, Opt_some, show (1 != 0) = true from rfl, if_true]
  obtain ⟨lt, rfl⟩ := go
  have c1 : 6 * s * i + 6 * s ≤ 6 * s * l.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ lt
  have c2 : 6 * s * l.length < 2 ^ 31 := by nlinarith
  have Sd := (S2.first.part (a := 0) (k := 0) (Nat.zero_le _) (fl ▸ c1))
  rw [(rowed ro i).1.2.1, List.drop_eq_getElem_cons lt, firsts, List.map_cons, List.flatten_cons, List.take_left' (ro _ (List.getElem_mem lt)).1] at Sd
  obtain ⟨⟨d1, d2, d3, d4, d5⟩, -⟩ := ((Mem.room_iff ..).1 S2.first.curve.1).imp_left (Mem.ok_iff ..).1
  have big : 181 ≤ curveWords := by decide
  refine Wp.unset (Wp.ite (Wp.call (Wp.fn (Wp.arg (g0 _ _ _ _ _ ⟨nofun, Wp.arg (g1 _ _ _ _ _ ⟨nofun, Wp.arg (g2 _ _ _ _ _ ⟨nofun, Wp.arg (Wp.step (g4 _ _ _ _ _ (Wp.bin (Wp.bin (Wp.num
    (Wp.load (g7.step .num ⟨d2, by omega⟩ _ _ _ _ _ ⟨?_, ?_⟩)))))))⟩)⟩)⟩)))))
  · refine (Mem.ok_iff ..).2 ⟨d1, by dsimp only; omega, by dsimp only; omega, d4, ?_⟩
    revert d5
    simp only [Mem.aligned, Array.getElem?_eq_getElem d1, Option.map_some, Option.getD_some, Block.aligned]
    split <;> simp only [Bool.and_eq_true, beq_iff_eq] <;> omega
  have rd : Edge.decode (m2.read { c with off := c.off + 1440 } 4) = some (.int s) := by
    have h := S2.first.curve.2.2 180 _ (List.getElem?_eq_getElem (by rw [S2.first.curve.2.1]; omega))
    have v := T.word _ _ k
    rw [List.getD_eq_getElem _ _ (by rw [S2.first.curve.2.1]; omega)] at v
    refine Has.decode ⟨by omega, fun j hj => (h.2 j (by omega)).trans (congrArg Cell.byte (UInt8.toNat_inj.1 ?_))⟩
    simp only [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, ← v]
    interval_cases j <;> omega
  simp only [rd, Opt_some, Nat'_int, mul32 (show 6 < _ by decide) (show s < _ by omega) (by omega)]
  refine g9 _ _ _ _ _ ?_
  simp only [Opt_some, Nat'_int, mul32 (show 6 * s < _ by omega) (show i < _ by omega) (by omega), val32 (show 6 * s * i < _ by omega), Int.one_mul]
  refine ⟨by omega, by omega, nofun, Wp.nil ?_⟩
  rw [show ((a.off : ℤ) + (6 * s * i : ℕ)).toNat = a.off + 6 * s * i by omega]
  refine (T.claim _ _ _ _ _ _ _ _ _ (ro _ (List.getElem_mem lt)).1 k Sd).mono fun v m3 A => ?_
  have L3 := L2.trans (S2.left_of A)
  obtain ⟨u, rfl, _, ⟨⟩, q⟩ := L3.2.2.2.2
  by_cases u0 : u = 0
  · subst u0
    simp only [Val.truth, bne_self_eq_false, Opt_some, Bool.false_eq_true, if_false]
    refine Wp.unset (Wp.set (small32 g9 .num (q := i + 1) (Op.add_small (by simp [i32]; omega) (by simp [i32]) (by simp [i32]; omega)) _ _ _ _ _
      ⟨show 9 < 11 by decide, i + 1, by omega, rfl, lt, L3.new trivial, fun _ => ?_⟩))
    rw [List.take_succ_eq_append_getElem lt, List.forall_mem_append]
    exact ⟨ok rfl, List.forall_mem_singleton.2 (q.1 rfl)⟩
  · simp only [Val.truth, Opt_some, bne_iff_ne, ne_eq, u0, not_false_eq_true, if_true]
    refine Wp.ret (Wp.num ?_)
    show Left _ _ _ _ _ _
    rw [shrink L3.1]
    exact L3.new ⟨le_rfl, fun all => absurd (q.2 (all l (.head _) _ (List.getElem_mem lt))) u0, nofun⟩

/-- STATUS: if the texts are these, and the functions that they call do their part, the call holds for every count whose groups are listed. -/
theorem checks_all (t1 : P.funcs.lookup "fastp_check_claims" = some claimsText) (t2 : P.funcs.lookup "curve.c:some" = some someText) (small : 0 < s ∧ s < 100) (T : Parts s P Y K true' passes listed) :
    ChecksAll s P Y K true' passes listed := by
  intro m c e w r a z xc xe l few ro li k S
  let vars (a z : Ptr) (n : ℕ) (s k : Val) : Array Val := #[.ptr c, .ptr e, .ptr w, .ptr r, .ptr a, .ptr z, .int n, s, k]
  have g0 {a z n s k} : Is (vars a z n s k) (.get 0) (.ptr c) := .get 0
  have g1 {a z n s k} : Is (vars a z n s k) (.get 1) (.ptr e) := .get 1
  have g2 {a z n s k} : Is (vars a z n s k) (.get 2) (.ptr w) := .get 2
  have g3 {a z n s k} : Is (vars a z n s k) (.get 3) (.ptr r) := .get 3
  have g4 {a z n s k} : Is (vars a z n s k) (.get 4) (.ptr a) := .get 4
  have g5 {a z n s k} : Is (vars a z n s k) (.get 5) (.ptr z) := .get 5
  have g6 {a z n s k} : Is (vars a z n s k) (.get 6) (.int n) := .get 6
  have g7 {a z n s k} : Is (vars a z n (.int s) k) (.get 7) (.int s) := .get 7
  have g8 {a z n s k} : Is (vars a z n s (.int k)) (.get 8) (.int k) := .get 8
  have shrink {m' : Mem} (h : m'.size = m.size) : m'.shrink m.size = m' := by simp [Array.shrink_eq_take, ← h]
  refine Call.enter t1 rfl (by decide) (Wp.seq (Wp.set (Wp.call (Wp.fn (Is.args (v := vars a z l.length .unset .unset) (.cons ⟨g0, nofun⟩ (.cons ⟨g1, nofun⟩ .nil)) ?_)))))
  refine (T.size m c e w _ _ xc xe k (by simpa using S.first.part (a := 0) (k := 0) (b := 0) (l := 0) (by omega) (by omega))).mono fun v m1 A => ?_
  have L1 := S.left_of A
  obtain ⟨_, rfl, ⟨⟩⟩ := L1.2.2.2.2
  refine ⟨show 7 < 9 by decide, Wp.seq (Wp.ite ((g7 (k := .unset)).bin (r := 0) .num (by simp [Edge.Op.eval, small.1.ne']) _ _ _ _ _ ?_))⟩
  simp only [Val.truth, bne_self_eq_false, Opt_some, Bool.false_eq_true, if_false]
  refine Wp.unset (Wp.seq (Wp.seq (Wp.set (Wp.unset ⟨show 8 < 9 by decide, ?_⟩))))
  refine Wp.loop (fun (u : List (Bytes × Bytes)) v m' => ∃ a z n gs, v = vars a z u.length (.int s) n ∧ u.length ≤ l.length ∧ Rowed s u ∧ groups l = gs ++ groups u ∧ Left m w r (fun _ => True) (.int 0) m' ∧
    Stage P m' c e w r a z xc xe (firsts u) (seconds u) ∧ ∀ g ∈ gs, passes g ∨ ∀ x ∈ g, true' x.1) (·.length) (a := l) ⟨a, z, .unset, [], rfl, le_rfl, ro, rfl, L1.new trivial, S.after L1, nofun⟩ ?_
  rintro u _ m2 ⟨a, z, n, gs, rfl, ul, ru, split, L2, S2, ok⟩
  refine Wp.seq (Wp.ite (g6.bin (r := (decide (0 < u.length)).toNat) .num (by simp [Edge.Op.eval, Ty.val, u64]) _ _ _ _ _ ?_))
  by_cases go : 0 < u.length; swap
  · simp only [go, decide_false, Bool.toNat_false, Val.truth, bne_self_eq_false, Opt_some, Bool.false_eq_true, if_false]
    obtain rfl : u = [] := List.length_eq_zero_iff.1 (by omega)
    refine Wp.brk (Wp.ret (Wp.num ?_))
    show Left _ _ _ _ _ _
    rw [shrink L2.1, split, groups, dif_pos rfl, List.append_nil]
    exact L2.new ⟨by decide, fun _ => rfl, fun _ => ok⟩
  simp only [go, decide_true, Bool.toNat_true, Val.truth, Opt_some, show (1 != 0) = true from rfl, if_true]
  obtain ⟨h1, h2, h3⟩ := firstGroup_fits go
  rw [show groups u = _ by rw [groups, dif_neg (List.ne_nil_of_length_pos go)]] at split
  have tl : (u.take (firstGroup u.length)).length = firstGroup u.length := by simp [h2]
  have dl : (u.drop (firstGroup u.length)).length = u.length - firstGroup u.length := List.length_drop
  obtain ⟨⟨f1, f2, f3⟩, s1, s2, s3⟩ := rowed ru (firstGroup u.length)
  have c1 : 6 * s * firstGroup u.length ≤ 6 * s * u.length := Nat.mul_le_mul_left _ h2
  have c2 : 6 * s * firstGroup u.length < 2 ^ 64 := by nlinarith
  refine Wp.unset (Wp.seq (Wp.set (g6.bin (r := firstGroup u.length) (((g6.add .num (by omega)).sub .num (by omega) (by omega)).bin .num (Op.div_unsigned rfl (by decide) (by simp [u64]; omega)))
    (Op.div_unsigned rfl (by omega) (by simp [u64]; omega)) _ _ _ _ _ ⟨show 8 < 9 by decide, Wp.ite (Wp.call (Wp.fn (Is.args (v := vars a z u.length (.int s) (.int (firstGroup u.length))) (xs := [_, _, _, _, _, _, .int (u.take (firstGroup u.length)).length])
    (.cons ⟨g0, nofun⟩ (.cons ⟨g1, nofun⟩ (.cons ⟨g2, nofun⟩ (.cons ⟨g3, nofun⟩ (.cons ⟨g4, nofun⟩ (.cons ⟨g5, nofun⟩ (.cons ⟨fun _ _ _ _ _ q => Wp.cast (g8 _ _ _ _ _ (by
      rw [Nat'_int, cast_unsigned rfl, Nat.mod_eq_of_lt (by simp [i32]; omega)]; rwa [tl] at q)), nofun⟩ .nil))))))) ?_)))⟩)))
  have Sg := S2.part (i := 0) (j := 0) (k := 6 * s * firstGroup u.length) (n := 16 * firstGroup u.length) (by omega) (by omega)
  rw [List.drop_zero, List.drop_zero, f3, s3] at Sg
  refine (some_does t2 small T (by omega) (by omega) (li _ (by simp [split])) (fun x hx => ru x (List.mem_of_mem_take hx)) k Sg).mono fun v m3 L3 => ?_
  obtain ⟨o, rfl, -, q1, q0⟩ := L3.2.2.2.2
  have L4 := L2.trans L3
  by_cases o0 : o = 0
  · subst o0
    obtain ⟨-, a1, a2, -⟩ := (Mem.ok_iff ..).1 S2.first.inp.1
    obtain ⟨-, z1, z2, -⟩ := (Mem.ok_iff ..).1 S2.second.inp.1
    have Sr := (S2.after L3).part (i := 6 * s * firstGroup u.length) (j := 16 * firstGroup u.length) (k := (firsts u).length - 6 * s * firstGroup u.length) (n := (seconds u).length - 16 * firstGroup u.length) (by omega) (by omega)
    rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp), f2, s2] at Sr
    simp only [Val.truth, bne_self_eq_false, Opt_some, Bool.false_eq_true, if_false]
    refine Wp.unset (Wp.seq (Wp.set (g4.step ((Is.num.mul g7 (by omega)).mul g8 c2) ⟨a1, by omega⟩ _ _ _ _ _ ⟨show 4 < 9 by decide, Wp.seq (Wp.set ((g5 (a := { a with off := _ })).step (Is.num.mul g8 (by omega)) ⟨z1, by omega⟩ _ _ _ _ _
      ⟨show 5 < 9 by decide, Wp.set ((g6 (a := { a with off := _ }) (z := { z with off := _ })).sub g8 h2 (by omega) _ _ _ _ _ ⟨show 6 < 9 by decide, u.drop (firstGroup u.length), by omega, _, _, _, gs ++ [u.take (firstGroup u.length)], by rw [dl]; rfl, by omega,
        fun x hx => ru x (List.mem_of_mem_drop hx), by simp [split], L4.new trivial, Sr, List.forall_mem_append.2 ⟨ok, q0 rfl⟩⟩)⟩))⟩)))
  · simp only [Val.truth, Opt_some, bne_iff_ne, ne_eq, o0, not_false_eq_true, if_true]
    refine Wp.ret (Wp.num ?_)
    show Left _ _ _ _ _ _
    rw [shrink L4.1]
    exact L4.new ⟨le_rfl, fun all => absurd (q1 (List.forall_mem_singleton.2 (all _ (by simp [split])))) o0, nofun⟩

/-- What holds of the caller that lays the words holds of the function that it calls, on a stage. -/
theorem staged {C : Curve} {X : Format C.p} {lays name f F g code xs} {Q : ℕ → Prop} (S : Stage P m c e w r a z xc xe x y) (fit : layable xe.length lays = true) (L : Laid lays xc xe)
    (eg : P.funcs.lookup name = some ⟨6, 6, laying lays g (.ret (.call (.fn f) code))⟩) (ef : P.funcs.lookup f = some F) (dat : ∀ i e, lays[i]? = some e → P.data[g + i]? = some e.datum)
    (args : Wps P Y code #[.ptr r, .ptr c, .ptr e, .ptr w, .ptr a, .ptr z] m (fun l u k => l = xs ∧ u = #[.ptr r, .ptr c, .ptr e, .ptr w, .ptr a, .ptr z] ∧ k = m) fun _ _ _ => False)
    (h : let u := stageSum name xe.length x.length y.length; ∀ b xr xw, xr.length = roomWords → xw.length = workWords → let v := xr ++ (xc ++ (xe ++ (xw ++ (asWords x ++ (asWords y ++ [])))))
      Sym.Ins m u.objs u.params b v → (u.params.zip b).Pairwise (PairOk u) →
      ∃ t o, Edge.Call P Y name b m (u.Gives m b t) ∧ Shows X (t.getLastD 0 :: t.dropLast) (byteWant 0) [[o]] ∧ Q o ∧
        ∃ σ : ℕ → W, (∀ i < v.length, σ i = v.getD i 0) ∧ (t.drop roomWords).take (curveWords + xe.length) = (overlaid roomWords xe.length lays).map (·.eval σ)) :
    Edge.Call P Y f xs m (Left m w r Q) := by
  obtain ⟨w1, w2, xw, sw⟩ := S.first.work
  obtain ⟨xr, sr⟩ := S.room
  have ap := S.first.apart
  have aq := S.second.apart
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, List.Pairwise.nil] at ap aq
  obtain ⟨⟨p1, p2, p3, p4⟩, ⟨p5, p6, p7⟩, ⟨p8, p9⟩, p10⟩ := ap
  obtain ⟨⟨-, -, -, q4⟩, ⟨-, -, q7⟩, ⟨-, q9⟩, q10⟩ := aq
  have o {p k al} (h : m.room p k al = true) := (Mem.room_iff ..).1 h
  have wl (b : Bytes) : (asWords b).length = b.length := List.length_map _
  have S1 := S.first
  obtain ⟨res, out, ⟨v, m', ran, sz, fr, t, rfl, I, st, rfl⟩, sh, q, σ, σv, keep⟩ := h [.ptr r, .ptr c, .ptr e, .ptr w, .ptr a, .ptr z] xr xw sr.2.1 sw.2.1
    ⟨_, _, _, _, rfl, rfl, (o sr.1).1, fun _ => (o sr.1).2, fun _ => rfl, by simp [sr.2.1, Sym.width], sr.2.2, rfl,
      _, _, _, _, rfl, rfl, (o S1.curve.1).1, fun _ => (o S1.curve.1).2, fun _ => rfl, by simp [S1.curve.2.1, Sym.width], S1.curve.2.2, rfl,
      _, _, _, _, rfl, rfl, (o S1.extra.1).1, fun _ => (o S1.extra.1).2, fun _ => rfl, by simp [Sym.width], S1.extra.2.2, rfl,
      _, _, _, _, rfl, rfl, (o sw.1).1, fun _ => (o sw.1).2, fun _ => rfl, by simp [sw.2.1, Sym.width], sw.2.2, rfl,
      _, _, _, _, rfl, rfl, S1.inp.1, nofun, nofun, by simp [wl, Sym.width], S1.inp.2.words, rfl,
      _, _, _, _, rfl, rfl, S.second.inp.1, nofun, nofun, by simp [wl, Sym.width], S.second.inp.2.words, rfl, rfl⟩
    (by
      simp only [stageSum, List.zip_cons_cons, List.zip_nil_right, List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, List.Pairwise.nil]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> rintro _ _ _ _ _ _ _ _ _ _ ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ <;> first | exact ⟨nofun, fun _ _ _ => by assumption⟩ | exact ⟨nofun, nofun⟩)
  obtain ⟨_, _, yo, _, ⟨⟩, ⟨⟩, oko, opo, -, lyo, wo, rfl, _, _, yc, _, ⟨⟩, ⟨⟩, -, -, -, lyc, wc, rfl, _, _, ye, _, ⟨⟩, ⟨⟩, -, -, -, lye, we, rfl, _, _, yw, _, ⟨⟩, ⟨⟩, okw, opw, -, lyw, ww, rfl, rfl⟩ := I
  simp only [Sym.width, if_true, Nat.mul_div_cancel_left _ (show 0 < 8 by decide)] at lyo lyc lye lyw
  have same : yc ++ ye = xc ++ xe := by
    rw [List.append_assoc, List.drop_left' lyo, List.append_assoc, List.append_assoc, ← List.append_assoc yc, List.take_left' (by simp [lyc, lye])] at keep
    rw [keep]
    refine overlaid_eval S1.curve.2.1 (fun k b => ?_) lays fit L
    rw [σv _ (by simp [sr.2.1, S1.curve.2.1]; omega), List.getD_append_right _ _ _ _ (by simp [sr.2.1]), sr.2.1, Nat.add_sub_cancel_left, ← List.append_assoc, List.getD_append _ _ _ _ (by simpa [S1.curve.2.1] using b)]
  obtain ⟨rfl, rfl⟩ := List.append_inj same (lyc.trans S1.curve.2.1.symm)
  refine ⟨_, m', inner eg ef ran (Comes.laying S1.loaded (Comes.call args) lays g dat fun l hl => ?_), sz, fun b hb => ⟨(fr b hb).1, fun k nk => ?_⟩, ⟨yw, (Mem.room_iff ..).2 ⟨okw, opw rfl⟩, lyw, ww⟩,
    ⟨yo, (Mem.room_iff ..).2 ⟨oko, opo rfl⟩, lyo, wo⟩, st.toNat, rfl, ?_⟩
  · obtain ⟨p, h1, h2⟩ := S1.holds fit L l hl
    refine ⟨p, ?_, h2⟩
    have := (Array.getElem?_eq_some_iff.1 h1).1
    simp only [List.size_toArray, List.length_cons, List.length_nil] at this
    generalize l.x = j at *
    interval_cases j <;> exact h1
  · by_cases x1 : Within c (8 * yc.length) b k
    · exact Words.same S1.curve.2.2 wc x1
    by_cases x2 : Within e (8 * ye.length) b k
    · exact Words.same S1.extra.2.2 we x2
    refine (fr b hb).2 k ?_
    rintro ⟨_, _, _, _, u, x, z⟩
    simp only [stageSum, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, Param.arr.injEq, Val.ptr.injEq, List.not_mem_nil, or_false] at u x
    rcases u with ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨-, -, ⟨⟩⟩, -⟩ | ⟨⟨-, -, ⟨⟩⟩, -⟩ <;> cases x
    exacts [nk (.inl z), x1 (lyc ▸ z), x2 z, nk (.inr z)]
  · simp only [stageSum, if_true, List.getLastD_concat, List.dropLast_concat, Val.nat, Option.getD_some, BitVec.ofNat_toNat, BitVec.setWidth_eq] at sh
    obtain ⟨⟨⟩, -⟩ := List.cons.inj (shows_bytes sh (Nat.zero_le _) (by simp))
    exact q

end NistP.Small.Extra
