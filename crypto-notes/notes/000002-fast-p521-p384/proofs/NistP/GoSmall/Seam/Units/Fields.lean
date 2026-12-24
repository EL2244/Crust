import NistP.GoSmall.Seam.Units.Look
/-! # The fields planes, pairs and trios -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link
set_option maxRecDepth 100000

theorem numbers_nil {l} (e : Trace.numbers l = some []) : l = [] := List.length_eq_zero_iff.1 (numbers_words (fun _ => .num 0) e).1
theorem small_untabled {ds : List Trace.Arg} (sm : ds.all small) : ∀ x ∈ ds, x matches .int _ | .const _ | .dat _ := fun x hx => by
  have := List.all_eq_true.1 sm x hx; cases x <;> first | rfl | cases this

theorem give_word {k t x r} (a : x matches .int _ | .const _ | .dat _) : give true k (.int 64 t) (.int 64 t) (x :: r) = some (wordGiven x, r) := by cases x <;> first | rfl | cases a
theorem give_tab {k t o n r} : give true k (.slice (.int 64 false)) (.slice (.int 64 false)) (.tab t o n :: r) = some (tableGiven t o n, r) := rfl
theorem give_digits {k} {ds r : List Trace.Arg} (sm : ds.all small) : give true k (.slice (.int 16 false)) (.slice (.int 16 false)) (.items ds.length :: (ds ++ r)) = some (digitsGiven ds, r) := by
  have := small_untabled sm
  show (if _ then _ else _) = _
  rw [if_pos ⟨rfl, by simp, by decide, by decide, List.all_eq_true.2 fun x hx => by have := this x (by simpa using hx); cases x <;> first | rfl | cases this⟩]; simp [digitsGiven, T.unit]

/-- A number among the arguments. -/
def Num (x : Trace.Arg) (n : ℕ) : Prop := Trace.numbers [x] = some [n]
theorem Num.word {x n} (h : Num x n) (env) : BitVec.ofNat 64 ((wordGiven x).word env) = .ofNat 64 n := by simpa using (numbers_words env h).2.2
theorem Num.give {x n} (h : Num x n) {k t r} : give true k (.int 64 t) (.int 64 t) (x :: r) = some (wordGiven x, r) := give_word ((numbers_words (fun _ => .num 0) h).2.1 x (.head _))
def isItems : Trace.Arg → Bool | .items _ => true | _ => false
def isTab : Trace.Arg → Bool | .tab .. => true | _ => false
theorem numbers_cons {x r n l} : Trace.numbers (x :: r) = some (n :: l) ↔ Num x n ∧ Trace.numbers r = some l := by
  simp only [Num, Trace.numbers, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.bind_some, List.cons.injEq]
  exact ⟨fun ⟨_, a, _, b, c, d⟩ => ⟨⟨_, a, c, trivial⟩, d ▸ b⟩, fun ⟨⟨_, a, c, _⟩, b⟩ => ⟨_, a, _, b, c, rfl⟩⟩

theorem split_items : ∀ {pre pre' : List Trace.Arg} {c c' b b'}, pre ++ .items c :: b = pre' ++ .items c' :: b' → (∀ x ∈ pre ++ b, ¬ isItems x) → pre = pre' ∧ c = c' ∧ b = b'
  | [], [], _, _, _, _, e, _ => by cases e; simp
  | [], y :: _, _, c', _, _, e, q => by cases e; exact absurd rfl (q (.items c') (by simp))
  | x :: _, [], _, _, _, _, e, p => by cases e; exact absurd rfl (p _ (.head _))
  | x :: l, y :: l', _, _, _, _, e, p => by
    obtain ⟨rfl, e'⟩ := List.cons.inj e
    obtain ⟨rfl, h⟩ := split_items (pre := l) (pre' := l') e' fun z hz => p z (.tail _ hz)
    exact ⟨rfl, h⟩

/-- What `looked` finds, if the digits stand behind `pre`. -/
theorem looked_parts {V : Trace.Vector} {r t len off ds nums} (e : V.looked r = some (t, len, off, ds, nums)) (sm : ds.all small) : .tab t off (if V.halved then len / 2 else len) ∈ r ∧ (V.halved → len % 2 = 0) ∧
    ∀ pre c b, r = pre ++ .items c :: b → ds = b.take c ∧ (pre ++ b.drop c).filter isTab = [.tab t off (if V.halved then len / 2 else len)] ∧ Trace.numbers ((pre ++ b.drop c).filter (!isTab ·)) = some nums := by
  simp only [Vector.looked] at e
  split at e; swap; · cases e
  rename_i c b hb
  split at e; swap; · cases e
  rename_i n l hp
  obtain ⟨_, x, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
  rw [List.partition_eq_filter_filter, Prod.mk.injEq] at hp
  generalize hq : List.takeWhile _ r = p at hp
  have er : r = p ++ .items c :: b := hq ▸ hb ▸ (List.takeWhile_append_dropWhile ..).symm
  have h1 : (p ++ b.drop c).filter isTab = [.tab t off n] := hp.1 ▸ List.filter_congr fun x _ => by cases x <;> rfl
  have h2 : (p ++ b.drop c).filter (!isTab ·) = l := hp.2 ▸ List.filter_congr fun x _ => by cases x <;> rfl
  have nn : (if V.halved then (if V.halved then 2 * n else n) / 2 else if V.halved then 2 * n else n) = n := by split <;> omega
  rw [nn]
  have no (y) (hy : y ∈ p ++ b.drop c) : ¬ isItems y := fun i => by
    have := (numbers_words (fun _ => .num 0) x).2.1 y (h2 ▸ List.mem_filter.2 ⟨hy, by cases y <;> first | rfl | cases i⟩)
    cases y <;> first | (cases this; done) | (cases i; done)
  refine ⟨?_, fun v => by simp [v], fun pre c' b' e' => ?_⟩
  · rcases List.mem_append.1 (List.mem_of_mem_filter (h1 ▸ List.mem_cons_self)) with y | y
    · rw [er]; simp [y]
    · rw [er]; simp [List.mem_of_mem_drop y]
  · obtain ⟨rfl, rfl, rfl⟩ := split_items (er.symm.trans e') fun y hy => by
      rw [← List.take_append_drop c b, List.mem_append, List.mem_append] at hy
      rcases hy with z | z | z
      exacts [no y (List.mem_append_left _ z), fun i => (by have := List.all_eq_true.1 sm y z; cases y <;> first | (cases this; done) | (cases i; done)), no y (List.mem_append_right _ z)]
    exact ⟨rfl, h1, h2 ▸ x⟩

/-- The orders that `ordered` admits behind twelve rows. -/
theorem ordered_flat {k : Call} {w r t o n} (x : k.args = .items 12 :: (List.range 12).map (fun j => .cells (w + 1032 * j) 1032) ++ r) (od : ordered k) (m : .tab t o n ∈ r) :
    (∃ a b t o n c q, r = a :: b :: .tab t o n :: .items c :: q ∧ q.length = c + 1) ∨ ∃ a b c q t o n, r = a :: b :: .items c :: q ∧ q.drop c = [.tab t o n] := by
  unfold ordered at od
  rw [x] at od
  simp only [List.range_succ, List.range_zero, List.map, List.nil_append, List.cons_append, List.drop_succ_cons, List.drop_zero] at od
  split at od
  · exact .inl ⟨_, _, _, _, _, _, _, rfl, Nat.eq_of_beq_eq_true od⟩
  · rcases Bool.or_eq_true _ _ ▸ od with y | y
    · simpa using List.all_eq_true.1 y (.tab t o n) (by simpa using m)
    · split at y; swap; · cases y
      exact .inr ⟨_, _, _, _, _, _, _, rfl, ‹_›⟩
  · simpa using List.all_eq_true.1 od _ m

theorem ordered_trio {k : Call} {u w r t o n} (x : k.args = .cells u 186 :: .items 9 :: (List.range 9).map (fun j => .cells (w + 680 * j) 680) ++ r) (od : ordered k) (m : .tab t o n ∈ r) :
    ∃ a t o n c q, r = a :: .tab t o n :: .items c :: q := by
  unfold ordered at od
  rw [x] at od
  simp only [List.range_succ, List.range_zero, List.map, List.nil_append, List.cons_append, List.drop_succ_cons, List.drop_zero] at od
  split at od
  · exact ⟨_, _, _, _, _, _, rfl⟩
  · simpa using List.all_eq_true.1 od _ m

/-- All but the one table are numbers. -/
theorem sorted {l : List Trace.Arg} {x t o n} (h : (x :: l).filter isTab = [.tab t o n]) (m : ∃ y ∈ l, isTab y) : isTab x = false ∧ l.filter isTab = [.tab t o n] := by
  obtain ⟨y, a, b⟩ := m
  cases e : isTab x <;> simp only [List.filter_cons, e, if_true, Bool.false_eq_true, if_false, List.cons.injEq] at h
  · exact ⟨rfl, h⟩
  · exact absurd (List.mem_filter.2 ⟨a, b⟩) (by simp [h.2])

theorem take_drop {q : List Trace.Arg} {c x l} (e : q.drop c = x :: l) : (q.take c).length = c ∧ q = q.take c ++ x :: l :=
  ⟨List.length_take_of_le (by by_contra h; rw [List.drop_of_length_le (by omega)] at e; cases e), e ▸ (List.take_append_drop ..).symm⟩

theorem beside_run {L i n x j} (hL : L ≤ 12) (rm : i + n + 4 ≤ 1032) (hx : x ∈ Planes.run L i n) (a : x.1 ≤ j) (b : j < x.1 + x.2) : j < 12 * 1032 := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
  have := List.mem_range.1 hk; dsimp only at a b; omega

theorem planes_scanned {F : Forms} {big} (v : F.vec = planes big) : Scanned F flatType X86.package := by
  refine ⟨if big then X86.«scan521» else X86.«scan384», by cases big <;> simp [X86.package], by rw [v]; cases big <;> rfl, by cases big <;> rfl, by cases big <;> rfl, by cases big <;> rfl,
    [.int 64 true, .int 64 true, .slice (.int 16 false), .slice (.int 64 false)], by cases big <;> rfl, fun k σ r t len off ds nums c vs gr od e1 e2 e3 sm => ?_⟩
  rw [v] at e1 e2 e3 ⊢
  obtain ⟨-, w, -, -, x⟩ := flat_space rfl rfl rfl rfl vs gr e1
  obtain ⟨m, -, p⟩ := looked_parts e2 sm
  simp only [planes, Planes.scan] at e3
  have L : (if big then 11 else 8) ≤ 11 := by split <;> omega
  generalize (if big then 11 else 8) = P at e3 L
  split at e3; swap; · cases e3
  rename_i d a'
  obtain ⟨⟨rfl, c0, c96, r1, r2, -, ln⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e3
  obtain ⟨G, hG, rfl⟩ := List.mem_map.1 ln
  have := List.mem_range'_1.1 hG
  have : 16 * P * G ≤ 16 * 11 * 32 := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨?_, by cases h : ds.length <;> simp_all [List.range_succ], by omega, c96, by simp, fun y hy i a b => .inr ⟨Nat.zero_le _, ?_⟩⟩; swap
  · simp only [Planes.room, decide_eq_true_eq] at r1 r2
    rcases List.mem_append.1 hy with hy | hy
    exacts [beside_run (by omega) r1 hy a b, beside_run (by omega) r2 hy a b]
  rcases ordered_flat x od m with ⟨a, b, t', o, n, c, q, rfl, ql⟩ | ⟨a, b, c, q, t', o, n, rfl, ql⟩
  · obtain ⟨-, h1, h2⟩ := p [a, b, .tab t' o n] c q rfl
    obtain ⟨z, e⟩ := List.length_eq_one_iff.1 (show (q.drop c).length = 1 by simp [ql])
    rw [e] at h1 h2
    obtain ⟨i1, h1⟩ := sorted h1 ⟨_, .tail _ (.head _), rfl⟩
    obtain ⟨i2, h1⟩ := sorted h1 ⟨_, .head _, rfl⟩
    have i3 : isTab z = false := by cases e : isTab z <;> simp_all [List.filter_cons, isTab]
    have := (numbers_words (fun _ => .num 0) h2).1
    simp [List.filter_cons, i1, i2, i3, show isTab (.tab t' o n) = true from rfl] at this
  obtain ⟨rfl, h1, h2⟩ := p [a, b] c q rfl
  rw [ql] at h1 h2
  obtain ⟨i1, h1⟩ := sorted h1 ⟨_, .tail _ (.head _), rfl⟩
  obtain ⟨i2, h1⟩ := sorted h1 ⟨_, .head _, rfl⟩
  cases h1
  simp only [List.cons_append, List.nil_append, List.filter_cons, i1, i2, Bool.not_false, if_true, numbers_cons] at h2
  obtain ⟨l, e⟩ := take_drop ql
  generalize q.take c = ds at *
  subst l e
  refine ⟨[wordGiven a, wordGiven b, digitsGiven ds, tableGiven t 0 (16 * P * G)], 3, 2, ?_, by simp, ⟨_, _, by omega, rfl, by simp⟩, rfl, ?_⟩
  · simp only [giveAll, h2.1.give, h2.2.1.give, give_digits sm, Option.bind_some]; rfl
  · rintro env _ L ⟨l, z, rfl⟩
    exact ⟨_, rfl, .cons (h2.1.word env) (.cons (h2.2.1.word env) (.cons rfl (.cons rfl (.cons trivial (.cons (BitVec.ofNat_add ..) (.cons rfl (.cons trivial .nil)))))))⟩

theorem pairs_scanned {F : Forms} {big} (v : F.vec = Trace.pairs big) : Scanned F flatType X86.package := by
  refine ⟨if big then X86.«scanPairs521» else X86.«scanPairs384», by cases big <;> simp [X86.package], by rw [v]; cases big <;> rfl, by cases big <;> rfl, by cases big <;> rfl, by cases big <;> rfl,
    [.int 64 true, .int 64 true, .slice (.int 64 false), .slice (.int 16 false), .int 64 false], by cases big <;> rfl, fun k σ r t len off ds nums c vs gr od e1 e2 e3 sm => ?_⟩
  rw [v] at e1 e2 e3 ⊢
  obtain ⟨-, w, -, -, x⟩ := flat_space rfl rfl rfl rfl vs gr e1
  obtain ⟨m, -, p⟩ := looked_parts e2 sm
  simp only [Trace.pairs, Pairs.scan] at e3
  have L : (if big then 10 else 8) ≤ 10 := by split <;> omega
  generalize (if big then 10 else 8) = P at e3 L
  split at e3; swap; · cases e3
  rename_i d n' y'
  obtain ⟨⟨c8, n1, n4, r1, y1, rfl, ln⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e3
  have ln : len ≤ 2 ^ 16 := by simp at ln; omega
  have hf : y' * (len / 2) + len / 2 ≤ len := by interval_cases y' <;> omega
  refine ⟨?_, by cases n' <;> simp_all [List.range_succ], ln, by omega, by simp, fun y hy i a b => .inr ⟨Nat.zero_le _, beside_run (L := P) (by omega) (by simpa [Pairs.room] using r1) hy a b⟩⟩
  rcases ordered_flat x od m with ⟨a, b, t', o, n, c, q, rfl, ql⟩ | ⟨a, b, c, q, t', o, n, rfl, ql⟩; swap
  · obtain ⟨-, h1, h2⟩ := p [a, b] c q rfl
    have := (numbers_words (fun _ => .num 0) h2).1
    have u := List.length_filter_le (!isTab ·) [a, b]
    rw [ql, List.filter_append, List.length_append] at this
    change _ + 0 = 3 at this; change _ ≤ 2 at u; omega
  obtain ⟨rfl, h1, h2⟩ := p [a, b, .tab t' o n] c q rfl
  obtain ⟨z, ql⟩ := List.length_eq_one_iff.1 (show (q.drop c).length = 1 by simp [ql])
  rw [ql] at h1 h2
  obtain ⟨i1, h1⟩ := sorted h1 ⟨_, .tail _ (.head _), rfl⟩
  obtain ⟨i2, h1⟩ := sorted h1 ⟨_, .head _, rfl⟩
  have i3 : isTab z = false := by cases e : isTab z <;> simp_all [List.filter_cons, isTab]
  simp only [List.cons_append, List.nil_append, List.filter_cons, i1, i2, i3, show isTab (.tab t' o n) = true from rfl, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true, numbers_cons] at h2
  replace h1 : Trace.Arg.tab t' o n :: _ = _ := h1
  cases (List.cons.inj h1).1
  obtain ⟨l, e⟩ := take_drop ql
  generalize q.take c = ds at *
  subst l e
  refine ⟨[wordGiven a, wordGiven b, tableGiven t _ (len / 2), digitsGiven ds, wordGiven z], 2, 3, ?_, by simp, ⟨_, _, hf, rfl, by simp⟩, rfl, ?_⟩
  · simp only [giveAll, h2.1.give, h2.2.1.give, h2.2.2.1.give, give_tab, give_digits sm, Option.bind_some]; rfl
  · rintro env _ L ⟨l, z, rfl⟩
    exact ⟨_, rfl, .cons (h2.1.word env) (.cons (h2.2.1.word env) (.cons (BitVec.ofNat_add ..) (.cons rfl (.cons trivial (.cons rfl (.cons trivial (.cons trivial (.cons (h2.2.2.1.word env) .nil))))))))⟩

theorem trios_scanned {F : Forms} {c L w g d} (v : F.vec = Trios.vector c L w g) (hL : L ≤ 9) (hd : d ∈ A64.package.funcs ∧ d.name = "scan" ++ c ∧ d.body = .none ∧ d.receiver = [] ∧ d.results = [] ∧
    d.params.map (·.2) = [trioType, .int 64 true, .slice (.int 64 false), .slice (.int 16 false), .int 64 false]) : Scanned F trioType A64.package := by
  refine ⟨d, hd.1, v ▸ hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, _, hd.2.2.2.2.2, fun k σ r t len off ds nums c vs gr od e1 e2 e3 sm => ?_⟩
  rw [v] at e1 e2 e3 ⊢
  obtain ⟨-, u, w, -, -, x⟩ := trio_space rfl rfl rfl rfl vs gr e1
  obtain ⟨m, -, p⟩ := looked_parts e2 sm
  simp only [Trios.vector, Trios.scan] at e3
  split at e3; swap; · cases e3
  rename_i d y'
  obtain ⟨⟨c4, -, y1, rfl, -, -, ln⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e3
  have hf : y' * (len / 2) + len / 2 ≤ len := by interval_cases y' <;> omega
  refine ⟨?_, by simp [List.range_succ], by omega, by omega, by simp, nofun⟩
  obtain ⟨a, t', o, n, c, q, rfl⟩ := ordered_trio x od m
  obtain ⟨rfl, h1, h2⟩ := p [a, .tab t' o n] c q rfl
  obtain ⟨i1, h1⟩ := sorted h1 ⟨_, .head _, rfl⟩
  replace h1 : Trace.Arg.tab t' o n :: (q.drop c).filter isTab = _ := h1
  simp only [List.cons_append, List.nil_append, List.filter_cons, i1, show isTab (.tab t' o n) = true from rfl, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true, numbers_cons, List.cons.injEq] at h1 h2
  cases h1.1
  rw [List.filter_eq_self.2 fun y hy => by simpa using List.filter_eq_nil_iff.1 h1.2 y hy] at h2
  obtain ⟨z, ql⟩ := List.length_eq_one_iff.1 (numbers_words (fun _ => .num 0) h2.2).1
  rw [ql, numbers_cons] at h2
  obtain ⟨l, e⟩ := take_drop ql
  generalize q.take c = ds at *
  subst l e
  refine ⟨[wordGiven a, tableGiven t _ (len / 2), digitsGiven ds, wordGiven z], 1, 2, ?_, by simp, ⟨_, _, hf, rfl, by simp⟩, rfl, ?_⟩
  · simp only [giveAll, h2.1.give, h2.2.1.give, give_tab, give_digits sm, Option.bind_some]; rfl
  · rintro env _ L ⟨l, z, rfl⟩
    exact ⟨_, rfl, .cons (h2.1.word env) (.cons (BitVec.ofNat_add ..) (.cons rfl (.cons trivial (.cons rfl (.cons trivial (.cons trivial (.cons (h2.2.1.word env) .nil)))))))⟩

end NistP.GoSmall.Seam
