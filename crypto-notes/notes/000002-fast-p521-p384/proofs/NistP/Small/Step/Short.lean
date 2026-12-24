import NistP.Small.Step.Prims
/-! # swift is quick, and the short forms are the functions as they are written -/
namespace NistP.Small.Step
open NistP.Edge NistP.Small.Taint
variable {E : Env} {call : String → Called}

theorem swift_eq (c : Code) : (swift E call c).ev = (quick E call c).ev ∧ (∀ s kn kv, (swift E call c).num s kn kv = (quick E call c).ev s (sorted kn kv)) ∧ (swift E call c).args = (quick E call c).args := by
  have whole (go : Go) : sorted (fun n s => force n fun n => go (.int n) s) go = go := by funext v s; cases v <;> simp only [sorted, force_eq]
  have num {f : S → GoN → Go → Option Next} {q : Quick} (h : ∀ s kn kv, f s kn kv = q.ev s (sorted kn kv)) (a : q.args = fun _ _ _ _ => none) :
      (numeric f).ev = q.ev ∧ (∀ s kn kv, (numeric f).num s kn kv = q.ev s (sorted kn kv)) ∧ (numeric f).args = q.args := ⟨by funext s go; simp only [numeric, h, whole], h, a.symm⟩
  have flat {f : S → R} {q : Quick} (h : f = q.ev) (a : q.args = fun _ _ _ _ => none) :
      (plain f).ev = q.ev ∧ (∀ s kn kv, (plain f).num s kn kv = q.ev s (sorted kn kv)) ∧ (plain f).args = q.args := h ▸ ⟨rfl, fun _ _ _ => rfl, a.symm⟩
  have known {b y} (h : fixed b = some y) : (quick E call b).ev = fun s go => go (.int y) s := by
    cases b <;> first | (cases h; rfl) | (simp only [quick, h]; rfl) | cases h
  have test {k₀ k₁ : S → Option Next} : sorted (fun n s => bif Nat.beq n 0 then k₀ s else k₁ s) (placed k₁) = fun v s => match v with | .int 0 => k₀ s | .unset | .pub | .sec => none | _ => k₁ s := by
    funext v s; rcases v with (_ | _) | _ | _ | _ | _ | _ <;> rfl
  induction c
  case num => exact ⟨rfl, fun _ _ _ => rfl, rfl⟩
  case get x => exact ⟨rfl, fun s _ _ => by simp only [swift, quick, only]; cases (getter x).run s.vars <;> rfl, rfl⟩
  case bin o t a b ia ib =>
    rw [swift, quick]
    split <;> [exact ⟨rfl, fun _ _ _ => rfl, rfl⟩; skip]
    split <;> rename_i e <;> refine num (fun s kn kv => ?_) rfl
    · simp only [only, ia.2.1, known e]; congr 1; funext x s; cases x <;> first | rfl | simp only [sorted, binA, opBy_eq, force_eq]
    · simp only [only, ia.2.1, ib.2.1, ib.1]; congr 1; funext x s; cases x <;> try rfl
      simp only [sorted]; congr 1; funext y s; cases y <;> first | rfl | simp only [sorted, binA, force_eq]
  case cast a ia => refine num (fun s kn kv => ?_) rfl; simp only [quick, only, ia.2.1]; congr 1; funext x s; cases x <;> first | rfl | simp only [sorted, castA, force_eq]
  case step a b ia ib | narrow a b ia ib =>
    refine flat ?_ rfl; funext s go; simp only [quick, only, ia.1, ib.2.1]; congr 1; funext p s; congr 1; funext i s; cases i <;> cases p <;> rfl
  case load n a ia =>
    rw [swift]; plainly
    split <;> [refine num (fun s kn kv => ?_) rfl; exact flat (by rw [ia.1]; rfl) rfl]
    subst n; simp only [quick, only, ia.1]; congr 1; funext p s
    cases p <;> try rfl
    simp only [word, loadA, reading]; plainly
    split <;> [skip; rfl]
    simp only [if_true]
    split <;> [skip; rfl]
    split <;> [skip; rfl]
    rename_i x e
    have e : ((getter _).run s.heap.t).t.get (Nat.shiftRight _ 3) = .num x := (eighth _).symm ▸ e
    simp only [Blk.load8, e, sure, force_eq, sorted]
  case set a ia | span a ia | probe a ia => exact flat (by rw [ia.1]; rfl) rfl
  case store a b ia ib => exact flat (by rw [ia.1, ib.1]; rfl) rfl
  case copy a b c ia ib ic | fill a b c ia ib ic => exact flat (by rw [ia.1, ib.1, ic.1]; rfl) rfl
  case seq a b ia ib => exact ⟨by simp only [swift, ia.1, ib.1]; rfl, fun _ _ _ => by simp only [swift, ia.1, ib.2.1]; rfl, rfl⟩
  case ite c a b ic ia ib => exact ⟨by funext s go; simp only [swift, ic.2.1, ia.1, ib.1, test]; rfl, fun _ _ _ => by simp only [swift, ic.2.1, ia.2.1, ib.2.1, test]; rfl, rfl⟩
  case call g r _ ir => cases g <;> first | exact flat rfl rfl | exact flat (by rw [ir.2.2]; rfl) rfl
  case arg a r ia ir => exact ⟨rfl, fun _ _ _ => rfl, by funext f l s go; simp only [swift, quick, ia.1, ir.2.2]; congr 1; funext v s; cases v <;> rfl⟩
  case nil => exact ⟨rfl, fun _ _ _ => rfl, rfl⟩
  all_goals exact flat rfl rfl

theorem Seg.pair_eq {α β : Type} {k : α → α → β} : ∀ {t : Seg α} {i}, t.pair i k = k (t.get i) (t.get (i + 1))
  | .leaf _, _ => rfl
  | .split p l r, i => by
    simp only [Seg.pair, Seg.get_split]; plainly
    split <;> [rw [if_pos (by omega), pair_eq]; split]
    · rw [if_pos (by omega), ‹p = _›]
    · rw [if_neg (by omega), pair_eq]

namespace Short
abbrev u : Ty := ⟨64, false, true⟩
theorem blt {a b : ℕ} (h : a < b) : Nat.blt a b = true := by simpa using h
theorem ble {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true := by simpa using h
abbrev M : ℕ := 18446744073709551616
/-- The word i of the object b holds x. -/
def Holds (h : Heap) (b hi i x : ℕ) : Prop := b < h.top ∧ 8 * i + 8 ≤ hi ∧ hi ≤ (h.t.get b).size ∧ (h.t.get b).align % 8 = 0 ∧ ∃ z, (h.t.get b).t.get i = .num z ∧ z % M = x
theorem Holds.load {s : S} {b hi i x o go} (h : Holds s.heap b hi i x) (e : o = 8 * i) : loadA E 8 (.ptr ⟨b, 0, hi, o⟩) s go = go (.int x) s := by
  obtain ⟨a, c, d, al, z, w, rfl⟩ := h
  have ok : (s.heap.t.get b).ok8 ⟨b, 0, hi, o⟩ = true := by
    have : ((s.heap.t.get b).align ||| o) % 2 ^ 3 = 0 := by rw [Nat.or_mod_two_pow, show o % 2 ^ 3 = 0 by omega]; simpa using al
    have t : Nat.land (Nat.lor (s.heap.t.get b).align o) 7 = 0 := (Step.low _).trans this
    simp only [Blk.ok8, t, ble (Nat.zero_le o), ble (show Nat.add o 8 ≤ hi by show o + 8 ≤ hi; omega), ble d, cond_true, Nat.beq_refl]
  have w : (s.heap.t.get b).t.get (Nat.shiftRight o 3) = .num z := by rw [eighth, show o / 8 = i by omega, w]
  unfold Many.get at ok w
  simp only [loadA, reading, blt a, cond_true, Nat.beq_refl, ok, Blk.load8, w, sure, force_eq]; rfl
theorem number_or {w k no} : number w k no = no () ∨ ∃ z, w = .num z ∧ number w k no = k (z % M) := by cases w <;> first | exact .inr ⟨_, rfl, rfl⟩ | exact .inl rfl
theorem step_at {s : S} {go b hi o i} {k : Int} {n : ℕ} (e : k = n) (h : o + n * i ≤ hi) : stepA k u (.ptr ⟨b, 0, hi, o⟩) (.int i) s go = go (.ptr ⟨b, 0, hi, o + n * i⟩) s := by
  subst e; simp [stepA, stepOf, force_eq, h]

/-- What the entry for a is: the place q, with the words x and y. -/
structure Entry (E : Env) (g n w hi a : ℕ) (h : Heap) (b e i x y : ℕ) : Prop where
  small : a < M
  there : ∃ z, Holds h w hi 0 z ∧ a >>> 32 &&& 4095 < z &&& 4095
  first : Holds h b e i x
  second : Holds h b e (i + 1) y
  kind : a >>> 32 &&& 4095 < n ∧ g < E.nD ∧ b = g ∧ e = (h.t.get g).size ∧ i = 2 * (a >>> 32 &&& 4095) ∨ n ≤ a >>> 32 &&& 4095 ∧ b = w ∧ e = hi ∧ i = 32 + 2 * ((a >>> 32 &&& 4095) - n)
/-- W is open. -/
def Open (h : Heap) (w hi : ℕ) (c : Seg Word) : Prop := w < h.top ∧ 256 ≤ hi ∧ hi ≤ (h.t.get w).size ∧ (h.t.get w).align % 8 = 0 ∧ c = (h.t.get w).t
theorem opened_or {W h k no} : opened W h k no = no () ∨ ∃ w hi c, W = .ptr ⟨w, 0, hi, 0⟩ ∧ Open h w hi c ∧ opened W h k no = k w hi c := by
  rcases W with _ | ⟨w, lo, hi, off⟩ | _ | _ | _ | _ <;> try exact .inl rfl
  simp only [opened]; plainly
  split <;> [rename_i c; exact .inl rfl]
  have z : (lo ||| off) ||| _ = 0 := c.2
  simp only [Nat.or_eq_zero_iff] at z
  obtain ⟨⟨rfl, rfl⟩, z⟩ := z
  exact .inr ⟨w, hi, _, rfl, ⟨c.1.1.1, c.1.1.2, c.1.2, z, rfl⟩, rfl⟩
theorem Open.word {h w hi c i z} (o : Open h w hi c) (hi' : i < 32) (e : c.get i = .num z) : Holds h w hi i (z % M) := ⟨o.1, by have := o.2.1; omega, o.2.2.1, o.2.2.2.1, z, o.2.2.2.2 ▸ e, rfl⟩
theorem pair_or {c hi i k no} : pair c hi i k no = no () ∨ ∃ x y, 8 * (i + 2) ≤ hi ∧ c.get i = .num x ∧ c.get (i + 1) = .num y ∧ pair c hi i k no = k (x % M) (y % M) := by
  unfold pair; plainly
  split <;> [rw [Seg.pair_eq]; exact .inl rfl]
  rcases number_or (w := c.get i) with e | ⟨x, a, e⟩ <;> rw [e] <;> [exact .inl rfl; skip]
  rcases number_or (w := c.get (i + 1)) with e | ⟨y, b, e⟩ <;> rw [e] <;> [exact .inl rfl; exact .inr ⟨x, y, ‹_›, a, b, rfl⟩]
theorem mask (z : ℕ) : z % M &&& 4095 = z &&& 4095 := by
  rw [show 4095 = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide)]
theorem words_or {g n w hi c a h k no} (o : Open h w hi c) : words E g n hi c a h k no = no () ∨ ∃ b e i x y, Entry E g n w hi a h b e i x y ∧ words E g n hi c a h k no = k x y := by
  unfold words; rw [force_eq]
  rcases number_or (w := c.get 0) with e | ⟨z, a0, e⟩ <;> rw [e] <;> [exact .inl rfl; skip]
  simp only [force_eq]; plainly
  split <;> [rename_i t; exact .inl rfl]
  split
  · split <;> [rename_i q; exact .inl rfl]
    rcases pair_or with e | ⟨x, y, l, a, b, e⟩ <;> rw [e] <;> [exact .inl rfl; skip]
    exact .inr ⟨g, _, _, _, _, ⟨t.2, ⟨_, o.word (by omega) a0, t.1⟩, ⟨q.1.2, Nat.le_trans (by omega) l, Nat.le_refl _, q.2, x, a, rfl⟩, ⟨q.1.2, Nat.le_trans (by omega) l, Nat.le_refl _, q.2, y, b, rfl⟩, .inl ⟨‹_›, q.1.1, rfl, rfl, rfl⟩⟩, rfl⟩
  · rcases pair_or with e | ⟨x, y, l, a, b, e⟩ <;> rw [e] <;> [exact .inl rfl; skip]
    obtain ⟨o1, o2, o3, o4, rfl⟩ := o
    exact .inr ⟨w, hi, _, _, _, ⟨t.2, ⟨_, Open.word ⟨o1, o2, o3, o4, rfl⟩ (by omega) a0, t.1⟩, ⟨o1, by omega, o3, o4, x, a, rfl⟩, ⟨o1, by omega, o3, o4, y, b, rfl⟩, .inr ⟨Nat.le_of_not_lt ‹_›, rfl, rfl, rfl⟩⟩, rfl⟩

theorem ops {ρ} (a b : ℕ) (k : ℕ → Option ρ) : (opOf .add u).run a b k = k ((a + b) % M) ∧ (opOf .mul u).run a b k = k (a * b % M) ∧ (opOf .and u).run a b k = k (a &&& b) ∧ (opOf .or u).run a b k = k (a ||| b) ∧
    (opOf .xor u).run a b k = k (a ^^^ b) ∧ (opOf .lt u).run a b k = (if a < b then k 1 else k 0) ∧ (opOf .le u).run a b k = (if a ≤ b then k 1 else k 0) ∧ (opOf .eq u).run a b k = (if a = b then k 1 else k 0) ∧
    (b < 64 → (opOf .shr u).run a b k = k (a >>> b % M)) ∧ (b < 64 → (opOf .shl u).run a b k = k (a <<< b % M)) ∧ (b ≤ a → (opOf .sub u).run a b k = k ((a - b) % M)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [opOf, plainOp, fitting, bif_eq, *] <;> rfl

theorem opened_eq {W h k no r} (hn : no () = r) (hk : ∀ w hi c, W = .ptr ⟨w, 0, hi, 0⟩ → Open h w hi c → k w hi c = r) : opened W h k no = r :=
  opened_or.elim (·.trans hn) fun ⟨w, hi, c, a, b, e⟩ => e.trans (hk w hi c a b)
theorem words_eq {g n w hi c a h k no r} (o : Open h w hi c) (hn : no () = r) (hk : ∀ b e i x y, Entry E g n w hi a h b e i x y → k x y = r) : words E g n hi c a h k no = r :=
  (words_or o).elim (·.trans hn) fun ⟨b, e, i, x, y, H, q⟩ => q.trans (hk b e i x y H)
theorem number_eq {w k no r} (hn : no () = r) (hk : ∀ z, w = .num z → k (z % M) = r) : number w k no = r := number_or.elim (·.trans hn) fun ⟨z, a, e⟩ => e.trans (hk z a)

/-! ## What code gives -/
def Ev (E : Env) (call : String → Called) (c : Code) (s : S) (v : V) (t : S) : Prop := ∀ go, (quick E call c).ev s go = go v t
abbrev N (E : Env) (call : String → Called) (c : Code) (s : S) (x : ℕ) : Prop := Ev E call c s (.int x) s
def Ret (E : Env) (call : String → Called) (c : Code) (s : S) (v : V) (h : Heap) : Prop := ∃ t : S, t.heap = h ∧ ∀ go, (straight E call c).run s go = go v t
section
variable {s t r : S} {a c d : Code} {x y : ℕ} {v w : V}
theorem Ev.num : N E call (.num x) s x := fun _ => rfl
theorem Ev.unset : Ev E call .unset s .unset s := fun _ => rfl
theorem Ev.get {i} (h : s.vars.get i = v) (k : valued v = true := by rfl) : Ev E call (.get i) s v s := fun _ => by
  unfold Many.get at h; simp only [quick, only, h]; cases v <;> first | rfl | cases k
theorem Ev.set {i} (h : Ev E call a s v t) (k : i < t.nv) : Ev E call (.set i a) s v { t with vars := t.vars.set i v } := fun _ => by simp only [quick, only, h _, setA, blt k, cond_true, setter_eq]
theorem Ev.seq (h : Ev E call a s v t) (k : Ev E call c t w r) : Ev E call (.seq a c) s w r := fun _ => by simp only [quick, only, h _, k _]
theorem Ev.yes (h : N E call a s x) (n : x ≠ 0) (k : Ev E call c s w r) : Ev E call (.ite a c d) s w r := fun _ => by cases x <;> [exact absurd rfl n; simp only [quick, only, h _, k _]]
theorem Ev.no (h : N E call a s x) (n : x = 0) (k : Ev E call d s w r) : Ev E call (.ite a c d) s w r := fun _ => by subst n; simp only [quick, only, h _, k _]
theorem Ev.bin {o z} (h : N E call a s x) (k : N E call c s y) (f : fixed (.bin o u a c) = none) (e : ∀ k : ℕ → Option Next, (opOf o u).run x y k = k z) : N E call (b o a c) s z := fun _ => by
  simp only [b, quick, f, only, h _, k _, binA, e, force_eq]
theorem Ev.and (h : N E call a s x) (k : N E call c s y) (f : fixed (.bin .and u a c) = none := by rfl) : N E call (b .and a c) s (x &&& y) := h.bin k f fun k => (ops x y k).2.2.1
theorem Ev.or (h : N E call a s x) (k : N E call c s y) (f : fixed (.bin .or u a c) = none := by rfl) : N E call (b .or a c) s (x ||| y) := h.bin k f fun k => (ops x y k).2.2.2.1
theorem Ev.add (h : N E call a s x) (k : N E call c s y) (f : fixed (.bin .add u a c) = none := by rfl) : N E call (b .add a c) s ((x + y) % M) := h.bin k f fun k => (ops x y k).1
theorem Ev.mul (h : N E call a s x) (k : N E call c s y) (f : fixed (.bin .mul u a c) = none := by rfl) : N E call (b .mul a c) s (x * y % M) := h.bin k f fun k => (ops x y k).2.1
theorem Ev.sub (h : N E call a s x) (k : N E call c s y) (l : y ≤ x) (f : fixed (.bin .sub u a c) = none := by rfl) : N E call (b .sub a c) s ((x - y) % M) := h.bin k f fun k => (ops x y k).2.2.2.2.2.2.2.2.2.2 l
theorem Ev.shr (h : N E call a s x) (k : N E call c s y) (l : y < 64) (m : x < M) (f : fixed (.bin .shr u a c) = none := by rfl) : N E call (b .shr a c) s (x >>> y) :=
  h.bin k f fun k => by rw [(ops x y k).2.2.2.2.2.2.2.2.1 l, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) m)]
theorem Ev.shl (h : N E call a s x) (k : N E call c s y) (l : y < 64) (f : fixed (.bin .shl u a c) = none := by rfl) : N E call (b .shl a c) s (x <<< y % M) := h.bin k f fun k => (ops x y k).2.2.2.2.2.2.2.2.2.1 l
theorem Ev.lt (h : N E call a s x) (k : N E call c s y) (l : x < y) (f : fixed (.bin .lt u a c) = none := by rfl) : N E call (b .lt a c) s 1 := h.bin k f fun k => by rw [(ops x y k).2.2.2.2.2.1, if_pos l]
theorem Ev.ge (h : N E call a s x) (k : N E call c s y) (l : y ≤ x) (f : fixed (.bin .lt u a c) = none := by rfl) : N E call (b .lt a c) s 0 := h.bin k f fun k => by rw [(ops x y k).2.2.2.2.2.1, if_neg (by omega)]
theorem Ev.le (h : N E call a s x) (k : N E call c s y) (l : x ≤ y) (f : fixed (.bin .le u a c) = none := by rfl) : N E call (b .le a c) s 1 := h.bin k f fun k => by rw [(ops x y k).2.2.2.2.2.2.1, if_pos l]
theorem Ev.zero (h : N E call a s x) (l : x = 0) (f : fixed (.bin .eq u a (.num 0)) = none := by rfl) : N E call (b .eq a (.num 0)) s 1 := h.bin .num f fun k => by rw [(ops x 0 k).2.2.2.2.2.2.2.1, if_pos l]
theorem Ev.same (h : N E call a s x) (k : N E call c s x) (f : fixed (.bin .xor u a c) = none := by rfl) : N E call (b .xor a c) s 0 := h.bin k f fun k => by rw [(ops x x k).2.2.2.2.1, Nat.xor_self]
theorem Ev.step {k : Int} {n p lo hi o} (h : Ev E call a s (.ptr ⟨p, lo, hi, o⟩) s) (q : N E call c s x) (e : k = (n : ℕ)) (l : lo ≤ o) (m : o + n * x ≤ hi) : Ev E call (Short.step k a c) s (.ptr ⟨p, lo, hi, o + n * x⟩) s := fun _ => by
  subst e; simp [Short.step, quick, only, h _, q _, stepA, stepOf, force_eq, m, show lo ≤ o + n * x by omega]
theorem Ev.narrow {p hi o} (h : Ev E call a s (.ptr ⟨p, 0, hi, o⟩) s) (q : N E call c s x) (m : o + x ≤ hi) : Ev E call (.narrow a c) s (.ptr ⟨p, o, o + x, o⟩) s := fun _ => by
  simp [quick, only, h _, q _, narrowA, force_eq, m]
theorem Ev.load {p hi i o} (h : Ev E call a s (.ptr ⟨p, 0, hi, o⟩) s) (k : Holds s.heap p hi i x) (e : o = 8 * i) : N E call (.load 8 a) s x := fun _ => by simp only [quick, only, h _, k.load e]
theorem Ev.glob {g} (h : g < E.nD) (k : g < s.heap.top) : Ev E call (.glob g) s (.ptr ⟨g, 0, (s.heap.t.get g).size, 0⟩) s := fun _ => by simp only [quick, only, blt h, Heap.get, blt k, cond_true]; rfl
theorem Ev.calls {f B W} (h0 : s.vars.get 0 = .ptr W) (h1 : s.vars.get 1 = B) (h2 : s.vars.get 2 = .int x) (k : valued B = true) (e : ∀ go, (call f).run [.int x, B, .ptr W] s go = go v s) : Ev E call (calls f) s v s := fun _ => by
  unfold Many.get at h0 h1 h2
  simp only [Short.calls, quick, only, h0, h1, h2]
  cases B <;> first | exact e _ | cases k
theorem Ret.seq {h} (e : Ev E call a s v t) (k : Ret E call c t w h) : Ret E call (.seq a c) s w h := let ⟨r, q, k⟩ := k; ⟨r, q, fun _ => by simp only [straight, (swift_eq _).1, e _, k _]⟩
theorem Ret.ret (e : Ev E call a s v t) : Ret E call (.ret a) s v t.heap := ⟨t, rfl, fun _ => by simp only [straight, (swift_eq _).1, e _]⟩
theorem Ret.here (e : Ev E call a s v s) : Ret E call (.ret a) s v s.heap := .ret e
theorem Ret.once {F args go} (e : ∀ k, (enter F).run args s k = k t) (k : Ret E call F.body t v s.heap) (o : v.outlive s.heap.top = v) : (once E call F).run args s go = go v s := by
  obtain ⟨r, q, k⟩ := k
  simp only [Step.once, e, k, q, o, shrunk, ble (Nat.le_refl _), cond_true]
theorem Holds.lt {h p hi i} (k : Holds h p hi i x) : x < M := let ⟨_, _, _, _, _, _, e⟩ := k; e ▸ Nat.mod_lt _ (by decide)
theorem alive {p lo hi o top} (h : p < top) : (V.ptr ⟨p, lo, hi, o⟩).outlive top = .ptr ⟨p, lo, hi, o⟩ := by simp [V.outlive, h]

variable {g n w hi e i p : ℕ} {B : V}
/-- The first three variables are W, B and the address x. -/
def Given (s : S) (w hi : ℕ) (B : V) (x : ℕ) : Prop := s.vars.get 0 = .ptr ⟨w, 0, hi, 0⟩ ∧ s.vars.get 1 = B ∧ s.vars.get 2 = .int x
def start (nv : ℕ) (a b c d e f : V) (h : Heap) : S := ⟨nv, ⟨⟨a, b, c, d, e, f, .unset, .unset⟩, Many.nil.b, Many.nil.c, Many.nil.d⟩, h⟩
theorem Given.set {j v} (h : Given s w hi B x) (k : 2 < j := by decide) (m : j < 4680 := by decide) : Given { s with vars := s.vars.set j v } w hi B x := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Many.get_set _ _ _ m, if_neg (by omega)] <;> [exact h.1; exact h.2.1; exact h.2.2]
theorem got {j v} (m : j < 4680 := by decide) : (s.vars.set j v).get j = v := by rw [Many.get_set _ _ _ m, if_pos rfl]
macro "vars" : tactic => `(tactic| (simp (disch := decide) only [Many.get_set, reduceIte, Nat.reduceEqDiff] <;> assumption))
macro "given " G:term : tactic => `(tactic| (have ⟨_, _, _⟩ := $G; refine ⟨?_, ?_, ?_⟩ <;> vars))
macro "int% " x:term : term => `(Ev.get (v := .int $x) (by vars))
variable {z z' : ℕ}
theorem Given.slot (G : Given s w hi B x) (m : x < M) : N E call slot s (x >>> 32 &&& 4095) := ((Ev.get G.2.2).shr .num (by decide) m).and .num
theorem Given.there (G : Given s w hi B x) (H : Entry E g n w hi x s.heap p e i z z') : N E call there s 1 :=
  let ⟨_, k, l⟩ := H.there; (G.slot H.small).lt (((Ev.get G.1).load k rfl).and .num) l
theorem entry_run {go} (H : Entry E g n w hi x s.heap p e i z z') : (once E call (entry g n)).run [.int x, B, .ptr ⟨w, 0, hi, 0⟩] s go = go (.ptr ⟨p, 0, e, 8 * i⟩) s := by
  refine Ret.once (t := start 4 (.ptr ⟨w, 0, hi, 0⟩) B (.int x) .unset .unset .unset s.heap) (fun _ => rfl) ?_ (alive H.first.1)
  generalize q : start _ _ _ _ _ _ _ s.heap = t
  have G : Given t w hi B x := q ▸ ⟨rfl, rfl, rfl⟩
  have th : t.heap = s.heap := q ▸ rfl
  have bound : x >>> 32 &&& 4095 ≤ 4095 := Nat.and_le_right
  have l := H.second.2.1
  refine .seq ((G.slot H.small).set (q ▸ (by decide : 3 < 4))) (th ▸ Ret.here (s := { t with vars := t.vars.set 3 (.int (x >>> 32 &&& 4095)) }) ?_)
  rcases H.kind with ⟨k, a, rfl, rfl, rfl⟩ | ⟨k, rfl, rfl, rfl⟩
  · exact .yes ((Ev.get got).lt .num k) nofun (by simpa [th, ← Nat.mul_assoc] using (Ev.glob (s := { t with vars := t.vars.set 3 (.int (x >>> 32 &&& 4095)) }) a (th ▸ H.first.1)).step (n := 16) (x := x >>> 32 &&& 4095) (.get (got (j := 3))) rfl (Nat.le_refl _) (by simp only [th]; omega))
  · refine .no ((Ev.get got).ge .num k) rfl (.seq (.yes (G.set.there (th ▸ H)) nofun .unset) ?_)
    have := (Ev.get (E := E) (call := call) (G.set (j := 3) (v := .int (x >>> 32 &&& 4095))).1).step (n := 8) (Ev.num.add (((Ev.get (got (j := 3))).sub .num k).mul (.num (x := 2))) (x := 32)) rfl (Nat.le_refl _) (by unfold M; omega)
    rwa [show 0 + 8 * ((32 + ((x >>> 32 &&& 4095) - n) % M * 2 % M) % M) = 8 * (32 + 2 * ((x >>> 32 &&& 4095) - n)) by unfold M; omega] at this

variable (hc : ∀ (s : S) (go : Go) {w hi x B p e i z z'}, Entry E g n w hi x s.heap p e i z z' → (call ".entry").run [.int x, B, .ptr ⟨w, 0, hi, 0⟩] s go = go (.ptr ⟨p, 0, e, 8 * i⟩) s)
include hc
theorem Given.entry (G : Given s w hi B x) (k : valued B = true) (H : Entry E g n w hi x s.heap p e i z z') : Ev E call (calls ".entry") s (.ptr ⟨p, 0, e, 8 * i⟩) s := .calls G.1 G.2.1 G.2.2 k fun _ => hc _ _ H
omit hc
theorem Entry.word {j} (H : Entry E g n w hi x s.heap p e i z z') (h : s.vars.get j = .ptr ⟨p, 0, e, 8 * i⟩) : N E call (.load 8 (.get j)) s z ∧ N E call (Short.second j) s z' ∧ N E call (size j) s ((z &&& 4294967295) >>> 2) :=
  have a := (Ev.get h).load H.first rfl
  ⟨a, ((Ev.get h).step (n := 8) (.num (x := 1)) rfl (Nat.zero_le _) (by have := H.second.2.1; omega)).load H.second (by omega),
    (a.and .num).shr .num (by decide) (Nat.lt_of_le_of_lt Nat.and_le_left H.first.lt)⟩
theorem Given.timed (G : Given s w hi B x) (m : x < M) (h : N E call a s (x >>> 44)) (f : fixed a = none) : N E call (timed a) s 1 :=
  (h.same ((Ev.get G.2.2).shr .num (by decide) m) (by simp [fixed, b, f])).zero rfl (by simp [fixed, b, f])
theorem inside_or {h k no} : inside p e z x h k no = no () ∨ ∃ lo m o, lo = z >>> 32 ∧ m = (z &&& 4294967295) >>> 2 ∧ o = x &&& 4294967295 ∧ lo + m ≤ e ∧ o ≤ m ∧ p < h.top ∧ inside p e z x h k no = k ⟨p, lo, lo + m, lo + o⟩ := by
  simp only [inside, force_eq]; plainly
  split <;> [rename_i c; exact .inl rfl]
  exact .inr ⟨_, _, _, rfl, rfl, rfl, c.1.1, Nat.le_of_add_le_add_left c.1.2, c.2, rfl⟩
include hc
theorem found_or {h cw k no} (o : Open h w hi cw) : found E g n w hi cw x B h k no = no () ∨ ∃ q, q.blk < h.top ∧ valued B = true ∧ x < M ∧ found E g n w hi cw x B h k no = k q ∧
    ∀ (s : S) go, s.heap = h → (once E call (place g)).run [.int x, B, .ptr ⟨w, 0, hi, 0⟩] s go = go (.ptr q) s := by
  unfold found
  rcases words_or o with e | ⟨p, e', i, z, z', H, q⟩ <;> [exact .inl e; rw [q]]
  plainly
  split <;> [rename_i c; exact .inl rfl]
  have key {p' m'} (base : ∀ t : S, t.heap = h → Given t w hi B x → t.vars.get 3 = .int z → Ev E call (.ite (b .and (.get 3) (.num 2)) (.ite (b .and (.get 3) (.num 1)) (.glob (g + 1)) (.glob g)) (.ite (b .and (.get 3) (.num 1)) (.get 1) (.get 0))) t (.ptr ⟨p', 0, m', 0⟩) t) :
      inside p' m' z x h k no = no () ∨ ∃ q, q.blk < h.top ∧ valued B = true ∧ x < M ∧ inside p' m' z x h k no = k q ∧ ∀ (s : S) go, s.heap = h → (once E call (place g)).run [.int x, B, .ptr ⟨w, 0, hi, 0⟩] s go = go (.ptr q) s := by
    rcases inside_or with e | ⟨lo, m, o, rfl, rfl, rfl, a1, a2, a3, e⟩ <;> [exact .inl e; refine .inr ⟨_, a3, c.1, H.small, e, fun s go hs => ?_⟩]
    subst hs
    refine Ret.once (t := start 4 (.ptr ⟨w, 0, hi, 0⟩) B (.int x) .unset .unset .unset s.heap) (fun _ => rfl) ?_ (alive a3)
    generalize q : start _ _ _ _ _ _ _ s.heap = t
    have G : Given t w hi B x := q ▸ ⟨rfl, rfl, rfl⟩
    have th : t.heap = s.heap := q ▸ rfl
    have nv : 3 < t.nv := q ▸ (by decide : 3 < 4)
    rw [← th] at H base ⊢
    have W := Entry.word (call := call) (s := { t with vars := t.vars.set 3 (.ptr ⟨p, 0, _, 8 * i⟩) }) H (got (j := 3))
    refine .seq ((G.entry hc c.1 H).set nv) (.seq (.yes (G.set.timed H.small ((show z' >>> 8 = x >>> 44 from c.2) ▸ W.2.1.shr .num (by decide) H.second.lt) rfl) nofun .unset) (.seq (W.1.set nv) (Ret.here (s := { t with vars := (t.vars.set 3 (.ptr ⟨p, 0, _, 8 * i⟩)).set 3 (.int z) }) ?_)))
    have G2 : Given { t with vars := (t.vars.set 3 (.ptr ⟨p, 0, e', 8 * i⟩)).set 3 (.int z) } w hi B x := by given G
    have z3 : N E call (.get 3) { t with vars := (t.vars.set 3 (.ptr ⟨p, 0, e', 8 * i⟩)).set 3 (.int z) } z := .get (by rw [Many.get_set _ _ _ (by decide), if_pos rfl])
    have := (((base { t with vars := (t.vars.set 3 (.ptr ⟨p, 0, e', 8 * i⟩)).set 3 (.int z) } rfl G2 (by rw [Many.get_set _ _ _ (by decide), if_pos rfl])).step (n := 1) (z3.shr (.num (x := 32)) (by decide) H.first.lt) rfl (Nat.le_refl _) (by omega)).narrow
      ((z3.and (.num (x := 4294967295))).shr (.num (x := 2)) (by decide) (Nat.lt_of_le_of_lt Nat.and_le_left H.first.lt)) (by omega)).step (n := 1) ((Ev.get G2.2.2).and (.num (x := 4294967295))) rfl (Nat.le_refl _) (by omega)
    simp only [Nat.zero_add, Nat.one_mul] at this
    exact this
  split <;> rename_i two <;> split <;> rename_i one
  · exact key fun t _ G h => .no ((Ev.get h).and .num) two (.no ((Ev.get h).and .num) one (.get G.1))
  · split <;> [skip; exact .inl rfl]
    split <;> [rename_i zero; exact .inl rfl]
    obtain ⟨rfl, rfl⟩ := Nat.or_eq_zero_iff.1 zero
    exact key fun t _ G h => .no ((Ev.get h).and .num) two (.yes ((Ev.get h).and .num) one (.get G.2.1))
  all_goals unfold global; plainly; split <;> [rename_i low; exact .inl rfl]
  all_goals rcases Nat.lt_or_ge _ h.top with up | up
  · exact key fun t th G h => .yes ((Ev.get h).and .num) two (.no ((Ev.get h).and .num) one (th ▸ .glob low (th ▸ up)))
  · rcases inside_or with e | ⟨_, _, _, _, _, _, _, _, a, _⟩ <;> [exact .inl e; exact absurd a (Nat.not_lt.2 up)]
  · exact key fun t th G h => .yes ((Ev.get h).and .num) two (.yes ((Ev.get h).and .num) one (th ▸ .glob low (th ▸ up)))
  · rcases inside_or with e | ⟨_, _, _, _, _, _, _, _, a, _⟩ <;> [exact .inl e; exact absurd a (Nat.not_lt.2 up)]

theorem placing_eq {args go} : (placing E g n (once E call (place g))).run args s go = (once E call (place g)).run args s go := by
  simp only [placing]
  split <;> [skip; rfl]
  refine opened_eq rfl fun w hi cw e o => ?_
  subst e
  exact (found_or hc o).elim id fun ⟨q, _, _, _, e, k⟩ => e.trans (k s go rfl).symm
theorem staying_eq {args go} : (staying E g n (once E call stays)).run args s go = (once E call stays).run args s go := by
  simp only [staying]
  split <;> [rename_i d o x B _; rfl]
  refine opened_eq rfl fun w hi cw e op => words_eq op rfl fun p e' i z z' H => ?_
  subst e
  plainly
  split <;> [rename_i c; rfl]
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ : ((valued B = true ∧ z' >>> 8 &&& 1048575 = x >>> 44) ∧ ((x &&& 4294967295) + o) % M ≤ (z &&& 4294967295) >>> 2) ∧ ((x &&& 4294967295) + o + d) % M ≤ (z &&& 4294967295) >>> 2 := c
  refine (Ret.once (t := start 6 (.ptr ⟨w, 0, hi, 0⟩) B (.int x) (.int o) (.int d) .unset s.heap) (fun _ => rfl) ?_ rfl).symm
  generalize q : start _ _ _ _ _ _ _ s.heap = t
  have G : Given t w hi B x := q ▸ ⟨rfl, rfl, rfl⟩
  have th : t.heap = s.heap := q ▸ rfl
  obtain ⟨n3, n5, v3, v4⟩ : 3 < t.nv ∧ 5 < t.nv ∧ t.vars.get 3 = .int o ∧ t.vars.get 4 = .int d := q ▸ ⟨(by decide : 3 < 6), (by decide : 5 < 6), rfl, rfl⟩
  rw [← th] at H ⊢
  have small : (z &&& 4294967295) >>> 2 < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (Nat.lt_succ_of_le Nat.and_le_right)
  have W := Entry.word (call := call) (s := { t with vars := t.vars.set 5 (.ptr ⟨p, 0, e', 8 * i⟩) }) H (got (j := 5))
  have g2 := G.2.2
  exact .ret (t := { t with vars := ((t.vars.set 5 (.ptr ⟨p, 0, e', 8 * i⟩)).set 5 (.int (((z &&& 4294967295) >>> 2 + 1) % M))).set 3 (.int (((x &&& 4294967295) + o) % M)) }) (.yes (G.there H) nofun (.seq ((G.entry hc c1 H).set n5) (.yes (G.set.timed H.small (c2 ▸ (W.2.1.shr .num (by decide) H.second.lt).and .num) rfl) nofun
    (.seq ((W.2.2.add .num).set n5) (.seq ((((int% x).and .num).add (int% o)).set n3)
      (.yes ((int% (((x &&& 4294967295) + o) % M)).lt (int% (((z &&& 4294967295) >>> 2 + 1) % M)) (by unfold M at *; omega)) nofun
        (((int% (((x &&& 4294967295) + o) % M)).add (int% d)).lt (int% (((z &&& 4294967295) >>> 2 + 1) % M)) (by unfold M at *; omega))))))))
omit hc in
theorem seven (z : ℕ) : z &&& 7 = z % 8 := Step.low z
theorem fitting_eq {args go} : (fitting E g n (once E call fits)).run args s go = (once E call fits).run args s go := by
  simp only [fitting]
  split <;> [rename_i l m o x B _; rfl]
  refine opened_eq rfl fun w hi cw e op => words_eq op rfl fun p e' i z z' H => ?_
  subst e
  plainly
  split <;> [rename_i c; rfl]
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ : (((valued B = true ∧ z' >>> 8 = x >>> 44) ∧ l ≤ z' % 8) ∧ ((x &&& 4294967295) + o) % 2 ^ l = 0) ∧ ((x &&& 4294967295) + o) % M + m ≤ (z &&& 4294967295) >>> 2 := c
  rw [← seven] at c3
  refine (Ret.once (t := start 7 (.ptr ⟨w, 0, hi, 0⟩) B (.int x) (.int o) (.int m) (.int l) s.heap) (fun _ => rfl) ?_ rfl).symm
  generalize q : start _ _ _ _ _ _ _ s.heap = t
  have G : Given t w hi B x := q ▸ ⟨rfl, rfl, rfl⟩
  have th : t.heap = s.heap := q ▸ rfl
  obtain ⟨n3, n6, v3, v4, v5⟩ : 3 < t.nv ∧ 6 < t.nv ∧ t.vars.get 3 = .int o ∧ t.vars.get 4 = .int m ∧ t.vars.get 5 = .int l := q ▸ ⟨(by decide : 3 < 7), (by decide : 6 < 7), rfl, rfl, rfl⟩
  rw [← th] at H ⊢
  have small : (z &&& 4294967295) >>> 2 < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (Nat.lt_succ_of_le Nat.and_le_right)
  have l7 : l ≤ 7 := Nat.le_trans c3 Nat.and_le_right
  refine .ret (t := { t with vars := (t.vars.set 6 (.ptr ⟨p, 0, e', 8 * i⟩)).set 3 (.int (((x &&& 4294967295) + o) % M)) }) (.yes (G.there H) nofun (.seq ((G.entry hc c1 H).set n6) (.seq ((((Ev.get G.set.2.2).and .num).add (int% o)).set n3) ?_)))
  generalize q' : ({ t with vars := (t.vars.set 6 (.ptr ⟨p, 0, e', 8 * i⟩)).set 3 (.int (((x &&& 4294967295) + o) % M)) } : S) = r
  have G' : Given r w hi B x := by subst q'; given G
  have W := Entry.word (call := call) (s := r) (show Entry E g n w hi x r.heap p e' i z z' by subst q'; exact H) (j := 6) (by subst q'; vars)
  have r3 : N E call (.get 3) r (((x &&& 4294967295) + o) % M) := .get (by subst q'; vars)
  have r4 : N E call (.get 4) r m := .get (by subst q'; vars)
  have r5 : N E call (.get 5) r l := .get (by subst q'; vars)
  have time : x >>> 44 < 2 ^ 20 := by have := H.small; rw [Nat.shiftRight_eq_div_pow]; unfold M at this; omega
  have sh := W.2.1.shr (.num (x := 8)) (by decide) H.second.lt
  refine .yes (x := 1) ?_ nofun ?_
  · rcases Nat.eq_zero_or_pos l with rfl | pos <;> [exact .no r5 rfl .num; refine .yes r5 (by omega) (.yes (x := 1) ?_ nofun ?_)]
    · have p2 : 1 <<< l % M = 2 ^ l := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (a := 2) (n := 64) (by decide) (by omega))
      have := Nat.two_pow_pos l
      have := Nat.pow_lt_pow_right (a := 2) (m := l) (n := 64) (by decide) (by omega)
      refine (r3.and ((Ev.num.shl r5 (by omega)).sub .num (by omega))).zero ?_
      rw [p2, Nat.mod_eq_of_lt (show 2 ^ l - 1 < M by unfold M; omega), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show l ≤ 64 by omega)), c4]
    · rcases Nat.eq_zero_or_pos (x >>> 32 &&& 4095) with zero | pos <;> [exact .no (G'.slot H.small) zero .num; skip]
      refine .yes (G'.slot H.small) (by omega) (.yes (G'.timed H.small ?_ rfl) nofun (r5.le (W.2.1.and .num) c3))
      have : z' >>> 8 &&& 1048575 = x >>> 44 := by rw [c2, show 1048575 = 2 ^ 20 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt time]
      exact this ▸ sh.and .num
  · rcases Nat.eq_zero_or_pos m with rfl | pos <;> [exact .no r4 rfl .num; skip]
    exact .yes r4 (by omega) (.yes (G'.timed H.small (c2 ▸ sh) rfl) nofun (.yes (r4.le W.2.2 (by omega)) nofun (r3.lt ((W.2.2.sub r4 (by omega)).add .num) (by unfold M at *; omega))))
theorem guarding_eq {rest} {outer : String → Called} (ha : ∀ args s go, (outer "fastp_at").run args s go = (once E call (place g)).run args s go) {args go} : (guarding E g n (once E outer (Short.guard rest))).run args s go = (once E outer (Short.guard rest)).run args s go := by
  simp only [guarding]
  split <;> [rename_i write m o x B _; rfl]
  refine opened_eq rfl fun w hi cw e op => number_eq rfl fun shut e28 => ?_
  subst e
  plainly
  split <;> [rename_i zero; rfl]
  generalize q : start 9 (.ptr ⟨w, 0, hi, 0⟩) B (.int x) (.int o) m (.int write) s.heap = t
  have G : Given t w hi B x := q ▸ ⟨rfl, rfl, rfl⟩
  have th : t.heap = s.heap := q ▸ rfl
  obtain ⟨nv, v3, v5⟩ : t.nv = 9 ∧ t.vars.get 3 = .int o ∧ t.vars.get 5 = .int write := q ▸ ⟨rfl, rfl, rfl⟩
  have word {r : S} {j z} (G : Given r w hi B x) (e : r.heap = s.heap) (l : j < 32) (k : cw.get j = .num z) : N E outer (.load 8 (Short.step 8 (.get 0) (.num j))) r (z % M) :=
    ((Ev.get G.1).step (n := 8) .num rfl (Nat.le_refl _) (by have := op.2.1; omega)).load (e ▸ op.word l k) (by omega)
  have key {mask r} (e1 : Ev E outer (.set 8 (.ite (.get 5) (b .or (.load 8 (Short.step 8 (.get 0) (.num 28))) (.load 8 (Short.step 8 (.get 0) (.num 23)))) (.load 8 (Short.step 8 (.get 0) (.num 28))))) t (.int mask) { t with vars := t.vars.set 8 (.int mask) })
      {c v} (e2 : x < M → Ev E outer c { t with vars := t.vars.set 8 (.int mask) } v r) (G' : Given r w hi B x) (rh : r.heap = s.heap) (body : (Short.guard rest).body = .seq (.set 8 (.ite (.get 5) (b .or (.load 8 (Short.step 8 (.get 0) (.num 28))) (.load 8 (Short.step 8 (.get 0) (.num 23)))) (.load 8 (Short.step 8 (.get 0) (.num 28))))) (.seq c (.ret (calls "fastp_at")))) :
      found E g n w hi cw x B s.heap (fun p => go (.ptr p) s) (fun _ => (once E outer (Short.guard rest)).run [.int write, m, .int o, .int x, B, .ptr ⟨w, 0, hi, 0⟩] s go) =
        (once E outer (Short.guard rest)).run [.int write, m, .int o, .int x, B, .ptr ⟨w, 0, hi, 0⟩] s go := by
    refine (found_or hc op).elim id fun ⟨p, lt, vb, small, e, k⟩ => e.trans (Ret.once (t := t) (fun _ => q ▸ rfl) ?_ (alive lt)).symm
    rw [body, ← rh]
    exact .seq e1 (.seq (e2 small) (.here (.calls G'.1 G'.2.1 G'.2.2 vb fun _ => (ha ..).trans (k r _ rh))))
  have w28 := zero ▸ word G th (by decide) e28
  split
  · exact key ((Ev.no (.get v5) ‹_› w28).set (by omega)) (fun _ => .no (int% 0) rfl .unset) G.set th rfl
  refine number_eq rfl fun fixed e23 => number_eq rfl fun first e27 => ?_
  rw [force_eq]
  split <;> [rename_i c; rfl]
  have e1 := (Ev.yes (d := .load 8 (Short.step 8 (.get 0) (.num 28))) (.get v5) ‹_› (w28.or (word G th (by decide) e23))).set (i := 8) (by omega)
  rw [Nat.zero_or] at e1
  rcases Nat.eq_zero_or_pos (fixed % M) with none | some
  · exact key e1 (fun _ => .no (int% (fixed % M)) none .unset) G.set th rfl
  obtain ⟨c1, c2⟩ : first % M ≤ ((x + o) % M) >>> 32 ∧ (first % M + 64 ≤ ((x + o) % M) >>> 32 ∨ (fixed % M) >>> (((x + o) % M) >>> 32 - first % M) &&& 1 = 0) := c
  have lt : (x + o) % M < M := Nat.mod_lt _ (by decide)
  have sm : (((x + o) % M) >>> 32 - first % M) % M = ((x + o) % M) >>> 32 - first % M := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le ..) (Nat.shiftRight_le ..)) lt)
  have G3 : Given { t with vars := ((t.vars.set 8 (.int (fixed % M))).set 6 (.int ((x + o) % M))).set 7 (.int ((((x + o) % M) >>> 32 - first % M) % M)) } w hi B x := by given G
  have G2 : Given { t with vars := (t.vars.set 8 (.int (fixed % M))).set 6 (.int ((x + o) % M)) } w hi B x := by given G
  refine key e1 (fun _ => .yes (int% (fixed % M)) (by omega) (.seq (((Ev.get G.set.2.2).add (int% o)).set (by show 6 < t.nv; omega))
    (.seq ((((int% ((x + o) % M)).shr .num (by decide) lt).sub (word G2 th (by decide) e27) c1).set (by show 7 < t.nv; omega)) (.seq (v := .unset) ?_ (.no (word G3 th (by decide) e28) zero .unset))))) G3 th rfl
  rcases Nat.lt_or_ge (((x + o) % M) >>> 32 - first % M) 64 with l | l
  · exact .yes ((int% ((((x + o) % M) >>> 32 - first % M) % M)).lt .num (sm.symm ▸ l)) nofun (.no (((int% (fixed % M)).shr (int% ((((x + o) % M) >>> 32 - first % M) % M)) (sm.symm ▸ l) (Nat.mod_lt _ (by decide))).and .num) (sm.symm ▸ c2.resolve_left (by omega)) .unset)
  · exact .no ((int% ((((x + o) % M) >>> 32 - first % M) % M)).ge .num (sm.symm ▸ l)) rfl .unset
end
end Short

open Short in
theorem inline_once : ∀ d {f F}, E.look f = some (some (F, .once)) → ∀ args s go, (inline E (d + 1) f).run args s go = (once E (inline E d) F).run args s go := fun d => by
  induction d using Nat.strongRecOn
  rename_i d ih
  intro f F e args s go
  simp only [inline, e]; plainly
  split <;> [rename_i c; rfl]
  unfold brief
  split <;> [rename_i G eG; rfl]
  generalize numbers G.body = x
  obtain ⟨g, n⟩ := x
  plainly
  split <;> [rename_i k; rfl]
  obtain rfl := eq_of_beq k.1
  have entered {j} (h : j < d) (s : S) (go : Go) {w hi x B p e i z z'} (H : Entry E g n w hi x s.heap p e i z z') :
      (inline E (j + 1) ".entry").run [.int x, B, .ptr ⟨w, 0, hi, 0⟩] s go = go (.ptr ⟨p, 0, e, 8 * i⟩) s := (ih j h eG ..).trans (entry_run H)
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 + 1 := ⟨d - 2, by omega⟩
  have one := @entered (j + 1) (by omega)
  have two := @entered j (by omega)
  have ea : E.look "fastp_at" = some (some (place g, .once)) := by have := k.2; unfold Env.once at this; split at this <;> [(cases eq_of_beq this; assumption); cases this]
  by_cases h : (F == place g) = true
  · rw [if_pos h, eq_of_beq h]; exact placing_eq one
  rw [if_neg h]
  by_cases h : (F == Short.guard (further F.body)) = true
  · rw [if_pos h]; generalize further F.body = rest at h; rw [eq_of_beq h]; exact guarding_eq two (ih (j + 1) (by omega) ea)
  rw [if_neg h]
  by_cases h : (F == stays) = true
  · rw [if_pos h, eq_of_beq h]; exact staying_eq one
  rw [if_neg h]
  by_cases h : (F == fits) = true
  · rw [if_pos h, eq_of_beq h]; exact Short.fitting_eq one
  rw [if_neg h]

end NistP.Small.Step
