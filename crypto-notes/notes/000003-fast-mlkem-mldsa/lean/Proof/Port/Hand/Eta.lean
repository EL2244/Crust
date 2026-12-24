import Proof.Port.Hand.Dsa
/-! # The portable sampler for s₁ and s₂: its trace depends only on which candidates are rejected -/
namespace PQ.Port.Hand
open NistP.Edge PQ.Dsa.C Math.Dsa

section
variable {P : Program} {X : Outside} {Λ : Leak} {v : Array Val} {m : Mem}

/-- An expression without side effects. -/
def Ex (P : Program) (X : Outside) (Λ : Leak) (v : Array Val) (m : Mem) (c : Code) (x : Val) (l : List Event) : Prop :=
  Ev P X Λ (.code c) v m (.ok [x]) v m l

theorem one {a x l} (h : Ex P X Λ v m a x l) : Ev P X Λ (.list [a]) v m (.ok [x]) v m l := .cons h .nil
theorem two {a b x y l k} (h : Ex P X Λ v m a x l) (g : Ex P X Λ v m b y k) : Ev P X Λ (.list [a, b]) v m (.ok [x, y]) v m (k ++ l) := .cons h (one g)

theorem Ex.num {n} : Ex P X Λ v m (.num n) (.int n) [] := Ev.op (e := .ok (.int n)) (l2 := []) (v2 := v) (m2 := m) rfl .nil rfl
theorem Ex.unset : Ex P X Λ v m .unset .unset [] := Ev.op (e := .ok .unset) (l2 := []) (v2 := v) (m2 := m) rfl .nil rfl
theorem Ex.get {x w} (h : v[x]? = some w) (k : w ≠ .unset) : Ex P X Λ v m (.get x) w [] :=
  Ev.op (e := .ok _) (l2 := []) rfl .nil (by simp [action, act_run, h, k])
theorem Ex.bin {o t a b x y l k r} (h : Ex P X Λ v m a (.int x) l) (g : Ex P X Λ v m b (.int y) k) (e : Op.eval o t x y = some r) :
    Ex P X Λ v m (.bin o t a b) (.int r) ((o.shows x y r).reverse ++ (k ++ l)) :=
  Ev.op (e := .ok _) rfl (two h g) (by simp only [action, bind_run, must, see, act_run, pure_run, e, Option.map_some, List.append_nil])
theorem Ex.cast {s t a x l r} (h : Ex P X Λ v m a (.int x) l) (e : t.pat (s.val x) = r) : Ex P X Λ v m (.cast s t a) (.int r) l :=
  e ▸ Ev.op (e := .ok _) (l2 := []) rfl (one h) rfl
theorem Ex.step {t : Ty} {a b p l k} {i : Nat} (h : Ex P X Λ v m a (.ptr p) l) (g : Ex P X Λ v m b (.int i) k) (u : t.val i = i) (e : p.lo ≤ p.off ∧ p.off + i ≤ p.hi) :
    Ex P X Λ v m (.step 1 t a b) (.ptr { p with off := p.off + i }) (k ++ l) :=
  Ev.op (e := .ok _) (l2 := []) rfl (two h g) (by
    simp only [action, u]; rw [ite_eq_left (by omega), pure_run, show ((p.off : Int) + 1 * i).toNat = p.off + i by omega])
theorem Ex.load {a p l b} (h : Ex P X Λ v m a (.ptr p) l) (ok : m.ok p 1 1 = true) (e : m.read p 1 = bytes [b]) :
    Ex P X Λ v m (.load 1 a) (.int b.toNat) (.touch p.blk p.off 1 :: l) :=
  Ev.op (e := .ok _) (l2 := [_]) rfl (one h) (by simp [action, fetch, bind_run, need, see, look, must, act_run, ok, e, decode_bytes, unle])
theorem Ex.ite {c a b n x l k} {t : Bool} (h : Ex P X Λ v m c (.int n) l) (e : (n != 0) = t) (g : Ex P X Λ v m (if t then a else b) x k) :
    Ex P X Λ v m (.ite c a b) x (k ++ .turn t :: l) := Ev.ite h (by subst e; rfl) g

theorem set' {x a w l} (h : Ex P X Λ v m a w l) (k : x < v.size) : Ev P X Λ (.code (.set x a)) v m (.ok [w]) (v.setIfInBounds x w) m l :=
  Ev.op (e := .ok _) (l2 := []) rfl (one h) (by simp [action, assign, bind_run, act_run, pure_run, k])
theorem store' {a b p x l k} (h : Ex P X Λ v m a (.ptr p) l) (g : Ex P X Λ v m b (.int x) k) (room : m.room p 1 1 = true) :
    Ev P X Λ (.code (.store 1 a b)) v m (.ok [.int x]) v (m.write p (bytes (le 1 x))) (.touch p.blk p.off 1 :: (k ++ l)) :=
  Ev.op (e := .ok _) (l2 := [_]) rfl (two h g) (by
    simp [action, put, bind_run, need, see, change, must, act_run, pure_run, encode_int, room, bytes, le, Cell.before]; rfl)
end

theorem cast_byte {y : Nat} (h : y < 2 ^ 8) : Ty.pat ⟨32, true, false⟩ (Ty.val ⟨8, false, true⟩ y) = y := by simp [Ty.val, Ty.pat]; omega
theorem shr_byte {y k : Nat} (h : y < 2 ^ 8) (e : k = 0 ∨ k = 1) : Op.eval .shr ⟨32, true, false⟩ y (k * 4) = some (y / 2 ^ (k * 4)) := by
  rcases e with rfl | rfl <;> simp [Op.eval, Ty.val, Ty.pat, show ¬4294967296 ≤ 2 * y by omega, Int.shiftRight_eq_div_pow] <;> omega

def nib (d : List UInt8) (t : Nat) : Nat := (d.getD (t / 2) 0).toNat / 2 ^ (t % 2 * 4) % 16
def bound (η : Nat) : Nat := if η = 2 then 15 else 9
def stored (η b : Nat) : Nat := if η = 2 then (258 - b % 5) % 256 else (260 - b) % 256
def taken (η : Nat) (d : List UInt8) (t : Nat) : List Nat := if decide (nib d t < bound η) then [stored η (nib d t)] else []

def loopOf : Code → Code
  | .seq (.seq _ l) _ => l
  | c => c

/-- The events at the head of the loop. -/
def head (t n : Nat) : List Event :=
  .turn (decide (t < 272 ∧ n < 256)) :: if t < 272 then [.word (decide (n < 256)).toNat, .turn true, .word 1] else [.turn false, .word 0]

def turn (η : Nat) (p r : Ptr) (t n : Nat) (ok : Bool) : List Event :=
  [.word ok.toNat, .turn (η == 2), .word (η == 2).toNat, .touch p.blk (p.off + n) 1] ++ (if η = 2 then [.word 6] else []) ++
  [.turn (η == 2), .word (η == 2).toNat, .word (t % 2 * 4), .word 2, .word t, .touch r.blk (r.off + t / 2) 1, .word 2, .word t] ++ head t n

def trace (η : Nat) (p r : Ptr) (ok : Nat → Bool) : Nat → Nat → Nat → List Event
  | 0, t, n => head t n
  | k + 1, t, n => if n < 256 then trace η p r ok k (t + 1) (n + (ok t).toNat) ++ turn η p r t n (ok t) else head t n

theorem eta_loop {P X Λ} {η : Nat} (hη : η = 2 ∨ η = 4) {m : Mem} {p r : Ptr} {d : List UInt8} {c0 : List Cell} {l0 : List Nat}
    (hp : m.room p 320 1 = true) (hd : m.Holds r d) (hl : d.length = 136) (ha : p.apart 320 r 136 = true) (len0 : c0.length = 320) :
    ∀ (k t : Nat) (l : List Nat) (c : List Cell) (u : Val), t + k = 272 → l.length ≤ 256 → Grown c0 c → (Has 1 c0 l0 → Has 1 c l) →
      ∃ c' u' t', Grown c0 c' ∧ (Has 1 c0 l0 → Has 1 c' ((l ++ (List.range' t k).flatMap (taken η d)).take 256)) ∧
        Ev P X Λ (.code (loopOf sampleText.eta.body)) #[.ptr p, .ptr r, .int l.length, .int η, .int t, .unset, u] (m.write p c) (.ok [.unset])
          #[.ptr p, .ptr r, .int ((l ++ (List.range' t k).flatMap (taken η d)).take 256).length, .int η, .int t', .unset, u'] (m.write p c')
          (trace η p r (fun t => decide (nib d t < bound η)) k t l.length) := by
  have ha := Ly.apart_iff.1 ha
  have fp := Ly.ok_facts (Ly.room_ok hp)
  have fr := Ly.ok_facts hd.1
  have cond (t n : Nat) (u : Val) (m : Mem) (ht : t ≤ 272) (hn : n ≤ 256) : Ex P X Λ #[.ptr p, .ptr r, .int n, .int η, .int t, .unset, u] m
      (.ite (.bin .lt ⟨32, false, true⟩ (.get 4) (.num 272)) (.bin .lt ⟨64, false, true⟩ (.get 2) (.num 256)) (.num 0))
      (.int (decide (t < 272 ∧ n < 256)).toNat) (head t n).tail := by
    by_cases c : t < 272
    · have := Ex.ite (P := P) (X := X) (Λ := Λ) (v := #[.ptr p, .ptr r, .int n, .int η, .int t, .unset, u]) (m := m) (b := .num 0) (t := true)
        (Ex.bin (o := .lt) (t := ⟨32, false, true⟩) (r := 1) (.get (x := 4) rfl nofun) (.num (n := 272)) (by simp [Op.eval, Ty.val]; omega)) rfl
        (Ex.bin (o := .lt) (t := ⟨64, false, true⟩) (r := (decide (n < 256)).toNat) (.get (x := 2) rfl nofun) (.num (n := 256)) (by simp [Op.eval, Ty.val]))
      simpa [head, c, Op.shows] using this
    · have := Ex.ite (P := P) (X := X) (Λ := Λ) (v := #[.ptr p, .ptr r, .int n, .int η, .int t, .unset, u]) (m := m)
        (a := .bin .lt ⟨64, false, true⟩ (.get 2) (.num 256)) (t := false)
        (Ex.bin (o := .lt) (t := ⟨32, false, true⟩) (r := 0) (.get (x := 4) rfl nofun) (.num (n := 272)) (by simp [Op.eval, Ty.val]; omega)) rfl (.num (n := 0))
      simpa [head, c, Op.shows] using this
  have stop (t n : Nat) (u : Val) (m : Mem) (ht : t ≤ 272) (hn : n ≤ 256) (h : ¬(t < 272 ∧ n < 256)) :
      Ev P X Λ (.code (loopOf sampleText.eta.body)) #[.ptr p, .ptr r, .int n, .int η, .int t, .unset, u] m (.ok [.unset])
        #[.ptr p, .ptr r, .int n, .int η, .int t, .unset, u] m (head t n) := by
    have := cond t n u m ht hn
    rw [decide_eq_false h] at this
    have b := Ev.ite (a := .unset) (b := .brk) (t := false) this rfl (Ev.op (e := .error .brk) (l2 := []) rfl .nil rfl)
    have e : head t n = [] ++ [] ++ .turn false :: (head t n).tail := by simp [head, h]
    rw [e]; exact Ev.leave (j := .brk) (Ev.jump (.inl ⟨_, rfl⟩) b) nofun rfl
  intro k
  induction k with
  | zero => exact fun t l c u ht hc gr hh => ⟨c, u, t, gr, fun h => by simpa using (hh h).take _, by
      simpa [trace, Nat.min_eq_right hc] using stop t l.length u _ (by omega) hc (by omega)⟩
  | succ k ih =>
    intro t l c u ht hc gr hh
    by_cases n : l.length < 256
    · have len : c.length = 320 := gr.1.trans len0
      have lt : nib d t < 16 := Nat.mod_lt _ (by decide)
      have l1 : (l ++ taken η d t).length = l.length + (decide (nib d t < bound η)).toNat := by
        unfold taken; cases decide (nib d t < bound η) <;> simp
      have b1 := Bool.toNat_le (decide (nib d t < bound η))
      obtain ⟨c', u', t', g', h', ev⟩ := ih (t + 1) (l ++ taken η d t) (splice c (1 * l.length) (bytes (le 1 (stored η (nib d t))))) (.int (nib d t))
        (by omega) (by omega) (gr.splice (by simp; omega)) fun h => (hh h).push (by omega) _
      rw [List.append_assoc, l1] at ev; rw [List.append_assoc] at h'
      refine ⟨c', u', t', g', by rwa [List.range'_succ, List.flatMap_cons], ?_⟩
      rw [List.range'_succ, List.flatMap_cons, trace, ite_eq_left n]
      have c1 := cond t l.length u (m.write p c) (by omega) hc
      rw [decide_eq_true ⟨by omega, n⟩] at c1
      have x := (d.getD (t / 2) 0).toNat_lt
      have rd : (m.write p c).read { r with off := r.off + t / 2 } 1 = bytes [d.getD (t / 2) 0] := by
        rw [Ly.read_apart (by dsimp only; omega) rfl, Ly.read_fact (Ly.holds_read hd) (by dsimp only; omega), slice_bytes, slice_one (by dsimp only; omega)]; simp
      have okr : (m.write p c).ok { r with off := r.off + t / 2 } 1 1 = true :=
        Ly.ok_intro (e := m.extent r.blk) (by simpa using fr.1) (by simp) (by omega) (Mem.aligned_one _ _ _ (by simpa using fr.1))
      have room : (m.write p c).room { p with off := p.off + l.length } 1 1 = true :=
        Ly.room_intro (Ly.ok_intro (e := m.extent p.blk) (by simpa using fp.1) (by simp) (by omega) (Mem.aligned_one _ _ _ (by simpa using fp.1))) (by simpa using Ly.room_opened hp)
      have wr : (m.write p c).write { p with off := p.off + l.length } (bytes (le 1 (stored η (nib d t)))) =
          m.write p (splice c (1 * l.length) (bytes (le 1 (stored η (nib d t))))) :=
        Ly.write_within (by simp; omega) (by omega) (by simp)
      rw [← wr] at ev
      have s6 := set' (P := P) (X := X) (Λ := Λ) (v := #[.ptr p, .ptr r, .int l.length, .int η, .int t, .unset, u]) (x := 6)
        (Ex.bin (o := .and) (t := ⟨32, true, false⟩) (r := nib d t)
          (Ex.bin (o := .shr) (t := ⟨32, true, false⟩) (r := (d.getD (t / 2) 0).toNat / 2 ^ (t % 2 * 4))
            (Ex.cast (s := ⟨8, false, true⟩) (t := ⟨32, true, false⟩) (r := (d.getD (t / 2) 0).toNat)
              (Ex.load (Ex.step (t := ⟨32, false, true⟩) (.get (x := 1) rfl nofun)
                (Ex.bin (o := .div) (t := ⟨32, false, true⟩) (r := t / 2) (.get (x := 4) rfl nofun) (.num (n := 2))
                  (by simp [Op.eval, Ty.val, Ty.fit, Ty.pat, Int.tdiv_eq_ediv_of_nonneg]; omega)) (by simp [Ty.val]) (by omega)) okr rd)
              (cast_byte x))
            (Ex.bin (o := .mul) (t := ⟨32, false, true⟩) (r := t % 2 * 4)
              (Ex.bin (o := .mod) (t := ⟨32, false, true⟩) (r := t % 2) (.get (x := 4) rfl nofun) (.num (n := 2))
                (by simp [Op.eval, Ty.val, Ty.fit, Ty.pat, Int.tmod_eq_emod_of_nonneg]; omega)) (.num (n := 4))
              (by simp [Op.eval, Ty.val, Ty.fit, Ty.pat]; omega))
            (shr_byte x (by omega)))
          (.num (n := 15)) (by rw [nib, show 16 = 2 ^ 4 from rfl, ← Nat.and_two_pow_sub_one_eq_mod]; rfl)) (by simp)
      generalize nib d t = b at *
      have test (mm : Mem) (nn : Nat) : Ex P X Λ #[.ptr p, .ptr r, .int nn, .int η, .int t, .unset, .int b] mm (.bin .eq ⟨32, true, false⟩ (.get 3) (.num 2))
          (.int (η == 2).toNat) [.word (η == 2).toNat] := Ex.bin (.get (x := 3) rfl nofun) .num rfl
      have all (Q : Nat → Prop) [DecidablePred Q] (h : ∀ b : Fin 16, Q b) : Q b := h ⟨b, lt⟩
      have g6 (mm : Mem) (nn : Nat) : Ex P X Λ #[.ptr p, .ptr r, .int nn, .int η, .int t, .unset, .int b] mm (.get 6) (.int b) [] := .get rfl nofun
      have last := set' (P := P) (X := X) (Λ := Λ) (m := (m.write p c).write { p with off := p.off + l.length } (bytes (le 1 (stored η b))))
        (v := #[.ptr p, .ptr r, .int (l.length + (decide (b < bound η)).toNat), .int η, .int t, .unset, .int b]) (x := 4)
        (Ex.bin (o := .add) (t := ⟨32, false, true⟩) (r := t + 1) (.get (x := 4) rfl nofun) (.num (n := 1)) (by simp [Op.eval, Ty.val, Ty.fit, Ty.pat]; omega)) (by simp)
      have addr : Ex P X Λ #[.ptr p, .ptr r, .int l.length, .int η, .int t, .unset, .int b] (m.write p c) _ _ _ :=
        Ex.step (t := ⟨64, false, true⟩) (.get (x := 0) rfl nofun) (.get (x := 2) rfl nofun) (by simp [Ty.val]) (by omega)
      have count (bd : Nat) (hb : bound η = bd) (cc : Code) (k) (e : Ex P X Λ #[.ptr p, .ptr r, .int l.length, .int η, .int t, .unset, .int b]
          ((m.write p c).write { p with off := p.off + l.length } (bytes (le 1 (stored η b)))) cc (.int bd) k) := set' (x := 2)
        (Ex.bin (o := .add) (t := ⟨64, false, true⟩) (r := l.length + (decide (b < bound η)).toNat) (.get (x := 2) rfl nofun)
          (Ex.cast (s := ⟨32, true, false⟩) (t := ⟨64, false, true⟩) (r := (decide (b < bound η)).toNat)
            (Ex.bin (o := .lt) (t := ⟨32, true, false⟩) (r := (decide (b < bound η)).toNat) (g6 _ _) e (by
              subst hb; rcases hη with rfl | rfl <;> exact all (fun b => Op.eval .lt ⟨32, true, false⟩ b (bound _) = some (decide (b < bound _)).toNat) (by decide)))
            (by cases decide (b < bound η) <;> rfl)) (by simp [Op.eval, Ty.val, Ty.fit, Ty.pat]; omega)) (by simp)
      have go := Ev.ite (a := .unset) (b := .brk) (t := true) c1 rfl Ex.unset
      rcases hη with rfl | rfl
      · have st := store' addr (Ex.cast (s := ⟨32, true, false⟩) (t := ⟨8, true, false⟩) (r := stored 2 b)
          (Ex.ite (b := .bin .sub ⟨32, true, false⟩ (.num 4) (.get 6)) (t := true) (test _ _) rfl
            (Ex.bin (o := .add) (t := ⟨32, true, false⟩) (r := (2 ^ 32 + 2 - b % 5) % 2 ^ 32)
              (Ex.bin (o := .sub) (t := ⟨32, true, false⟩) (r := (2 ^ 32 + 2 - b) % 2 ^ 32) (.num (n := 2)) (g6 _ _) (all (fun b => Op.eval .sub _ 2 b = some ((2 ^ 32 + 2 - b) % 2 ^ 32)) (by decide)))
              (Ex.bin (o := .mul) (t := ⟨32, true, false⟩) (r := 5 * (b / 5)) (.num (n := 5))
                (Ex.bin (o := .shr) (t := ⟨32, true, false⟩) (r := b / 5)
                  (Ex.bin (o := .mul) (t := ⟨32, true, false⟩) (r := 13 * b) (.num (n := 13)) (g6 _ _) (all (fun b => Op.eval .mul _ 13 b = some (13 * b)) (by decide)))
                  (.num (n := 6)) (all (fun b => Op.eval .shr _ (13 * b) 6 = some (b / 5)) (by decide)))
                (all (fun b => Op.eval .mul _ 5 (b / 5) = some (5 * (b / 5))) (by decide)))
              (all (fun b => Op.eval .add _ ((2 ^ 32 + 2 - b) % 2 ^ 32) (5 * (b / 5)) = some ((2 ^ 32 + 2 - b % 5) % 2 ^ 32)) (by decide))))
          (all (fun b => Ty.pat _ (Ty.val _ ((2 ^ 32 + 2 - b % 5) % 2 ^ 32)) = stored 2 b) (by decide))) room
        have := Ev.again (Ev.seq go (Ev.seq s6 (Ev.seq st (count 15 rfl _ _ (Ex.ite (b := .num 9) (t := true) (test _ _) rfl .num))))) (.inl rfl) last ev
        refine Eq.mp (congrArg _ ?_) this
        simp [turn, head, Op.shows, n, show t < 272 by omega]
      · have st := store' addr (Ex.cast (s := ⟨32, true, false⟩) (t := ⟨8, true, false⟩) (r := stored 4 b)
          (Ex.ite (a := .bin .add ⟨32, true, false⟩ (.bin .sub ⟨32, true, false⟩ (.num 2) (.get 6))
              (.bin .mul ⟨32, true, false⟩ (.num 5) (.bin .shr ⟨32, true, false⟩ (.bin .mul ⟨32, true, false⟩ (.num 13) (.get 6)) (.num 6)))) (t := false) (test _ _) rfl
            (Ex.bin (o := .sub) (t := ⟨32, true, false⟩) (r := (2 ^ 32 + 4 - b) % 2 ^ 32) (.num (n := 4)) (g6 _ _) (all (fun b => Op.eval .sub _ 4 b = some ((2 ^ 32 + 4 - b) % 2 ^ 32)) (by decide))))
          (all (fun b => Ty.pat _ (Ty.val _ ((2 ^ 32 + 4 - b) % 2 ^ 32)) = stored 4 b) (by decide))) room
        have := Ev.again (Ev.seq go (Ev.seq s6 (Ev.seq st (count 9 rfl _ _ (Ex.ite (a := .num 15) (t := false) (test _ _) rfl .num))))) (.inl rfl) last ev
        refine Eq.mp (congrArg _ ?_) this
        simp [turn, head, Op.shows, n, show t < 272 by omega]
    · have e : (l ++ (List.range' t (k + 1)).flatMap (taken η d)).take 256 = l := by rw [take_more (by omega), List.take_of_length_le hc]
      exact ⟨c, u, t, gr, by rwa [e], by rw [e, trace, ite_eq_right n]; exact stop t l.length u _ (by omega) hc (by omega)⟩

theorem trace_congr {η p r} {f g : Nat → Bool} : ∀ k t n, (∀ j, j < t + k → f j = g j) → trace η p r f k t n = trace η p r g k t n
  | 0, _, _, _ => rfl
  | k + 1, t, n, h => by rw [trace, trace, h t (by omega), trace_congr k _ _ fun j hj => h j (by omega)]

theorem nibbles {α} (g : Nat → α) (i : Bytes) : ∀ k, k ≤ i.length →
    (i.take k).flatMap (fun b => [b.toNat % 16, b.toNat / 16].map g) = (List.range (2 * k)).map fun t => g (nib (raw i) t)
  | 0, _ => rfl
  | k + 1, h => by
    have := i[k].isLt
    rw [List.take_add_one, List.flatMap_append, nibbles g i k (by omega), Nat.mul_succ, List.range_succ, List.range_succ, List.getElem?_eq_getElem h]
    simp only [nib, raw_getD]
    simp only [List.map_append, List.append_assoc, show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega, show 2 * k % 2 = 0 by omega,
      show (2 * k + 1) % 2 = 1 by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some, List.map_cons, List.map_nil,
      Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append]
    rw [Nat.zero_mul, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (show i[k].toNat / 2 ^ (1 * 4) < 16 by omega)]; rfl

theorem dsa_eta {P X Λ} (hP : Program.Extends P own) {T s η f} (hη : η = 2 ∧ f = "fastpq_dsa_eta2_portable" ∨ η = 4 ∧ f = "fastpq_dsa_eta4_portable") :
    Steady P X Λ f (Dsa.eta T s η).tight := by
  have h24 : η = 2 ∨ η = 4 := hη.imp (·.1) (·.1)
  refine Draws.tight (cs := []) (N := 320) (al := 1) (K := 256) (k := 136) (key := Dsa.verdicts η) (post := fun a i n o x =>
      let l := fill ((Dsa.small a).toList.take n) (halves η i)
      x = l.length ∧ (Dsa.small o).toList.take l.length = l)
    ⟨fun _ args key => match args with
      | [.ptr p, .ptr r, .int n] => trace η p r (fun t => key.getD t 0 == 1) 272 0 n ++ [.call "eta" [], .call f []]
      | _ => [], fun m p r i n hn hp hd li ap => ?_⟩ (by decide) ⟨rfl, rfl⟩ rfl (fun _ => rfl) (fun _ h => h) fun a i z n o x hn hx _ _ _ h => ?_
  · obtain ⟨l0, ln, pk⟩ := pick (slice (m.read p 320) 0 256) (fun a => (digits 8 (Spec.Keccak.little a) 256).take n) (n := n) fun a => by
      simp [digits]; omega
    obtain ⟨c, u, t, gr, has, ev⟩ := eta_loop (P := P) (X := X) (Λ := Λ) (l0 := l0) h24 hp hd (by simp [li]) ap (c0 := m.read p 320) (by simp) 272 0 l0 _ .unset rfl (by omega)
      (Grown.refl _) id
    rw [Mem.write_read, ln, ← List.range_eq_range'] at ev
    rw [← List.range_eq_range'] at has
    have nb {α} (g : Nat → α) := nibbles g i 136 (by omega)
    simp only [List.take_of_length_le (show i.length ≤ 136 by omega)] at nb
    have fin (Q : Nat → Prop) [DecidablePred Q] (h : ∀ b : Fin 16, Q b) (t : Nat) : Q (nib (raw i) t) := h ⟨_, Nat.mod_lt _ (by decide)⟩
    refine ⟨((l0 ++ (List.range 272).flatMap (taken η (raw i))).take 256).length, c, by rw [List.length_take]; omega, gr, ?_, fun a o ea eo => ?_⟩
    · have tr : trace η p r (fun t => (Dsa.verdicts η i).getD t 0 == 1) 272 0 n = trace η p r (fun t => decide (nib (raw i) t < bound η)) 272 0 n :=
        trace_congr _ _ _ fun j hj => by
          rw [Dsa.verdicts, nb, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.getD_some]
          rcases h24 with rfl | rfl <;>
            exact fin (fun b => ((if (Spec.Dsa.coeffFromHalfByte _ b).isSome then 1 else 0 : Spec.Byte) == 1) = decide (b < bound _)) (by decide) j
      have inner := Ev.inside (v := #[.ptr p, .ptr r, .int n]) (args := [.ptr p, .ptr r, .int n, .int η]) (hP.1 "eta" sampleText.eta rfl) rfl (by decide)
        (Ev.seq (Ev.seq (set' (x := 4) (.num (n := 0)) (by simp [sampleText.eta])) ev)
          (Ev.op (c := .ret (.get 2)) (e := .error (.ret _)) (l2 := []) rfl (one (.get rfl nofun)) rfl)) rfl
      have g (x w) (h : #[Val.ptr p, .ptr r, .int n][x]? = some w) (k : w ≠ .unset) : Ex P X Λ #[.ptr p, .ptr r, .int n] m (.get x) w [] := .get h k
      have call : Ev P X Λ (.code (.call (.fn "eta") (.arg (.get 0) (.arg (.get 1) (.arg (.get 2) (.arg (.num η) .nil)))))) _ _ _ _ _ _ :=
        Ev.call (g := "eta") (Ev.op (e := .ok (.fn "eta")) (l2 := []) (v2 := #[.ptr p, .ptr r, .int n]) (m2 := m) rfl .nil rfl) rfl
          (.cons (g 0 _ rfl nofun) (.cons (g 1 _ rfl nofun) (.cons (g 2 _ rfl nofun) (.cons Ex.num .nil)))) (by simp) inner
      have outer (hF : own.funcs.lookup f = some ⟨3, 3, .ret (.call (.fn "eta") (.arg (.get 0) (.arg (.get 1) (.arg (.get 2) (.arg (.num η) .nil)))))⟩) :=
        Ev.inside (v := #[]) (args := [.ptr p, .ptr r, .int n]) (hP.1 f _ hF) rfl (Nat.le_refl _)
          (Ev.op (c := .ret _) (e := .error (.ret _)) (l2 := []) rfl (.cons call .nil) rfl) rfl
      have sz : (m.write p c).size ≤ m.size := by simp
      have := outer (by rcases hη with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
      rw [Ly.shrink_none sz, Ly.shrink_none sz] at this
      dsimp only [List.map, List.nil_append]
      rw [tr]
      refine Eq.mp (congrArg _ ?_) this
      simp
    · obtain rfl := pk a ea
      refine appends (w := 1) (N := 320) (by decide) hn (by simp) (by simpa using gr.1) ea eo (fun x hx => ?_) ?_ has
      · obtain ⟨t, _, h⟩ := List.mem_flatMap.1 hx
        unfold taken at h; split at h
        · obtain rfl := List.mem_singleton.1 h; unfold stored; split <;> omega
        · cases h
      · have e : halves η i = (i.flatMap fun b => [b.toNat % 16, b.toNat / 16].map fun x => (Spec.Dsa.coeffFromHalfByte η x).toList).flatten := by
          clear nb has ev fin hd li
          induction i with
          | nil => rfl
          | cons x i ih => simpa [halves] using ih
        rw [e, nb, List.map_flatMap, List.flatMap_def]
        refine congrArg _ (List.map_congr_left fun t _ => ?_)
        unfold taken
        rcases h24 with rfl | rfl <;>
          exact fin (fun b => (if decide (b < bound _) then [stored _ b] else []).map (sgn (8 * 1)) = (Spec.Dsa.coeffFromHalfByte _ b).toList) (by decide) t
  · simp only [Dsa.eta, Dsa.Appends, List.getElem!_cons_zero, List.getElem!_cons_succ, little_word hx, little_word (show n < 2 ^ 64 by omega)]
    exact h

end PQ.Port.Hand
