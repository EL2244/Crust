import Sponge.LowPermA
import Sponge.Keccak
/-! The permutation in the intermediate form carries out the table. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
open Sponge (lanesOf toSt Lanes lanesOf_toSt lanes_ext lanes_lanesOf lanesOf_inj byte_lanesOf)
variable {π : Sponge.St → Sponge.St} {O : Oracle} {dur : Nat → Bool} {ρ : Places}

def Leaks (n : Nat) (t : Events) : Prop := t.length = n ∧ ∀ e ∈ t, ∃ l, e = .leak l
theorem Leaks.append {n k : Nat} {t u : Events} (h : Leaks n t) (h' : Leaks k u) : Leaks (n + k) (t ++ u) :=
  ⟨by rw [List.length_append, h.1, h'.1], fun e he => (List.mem_append.1 he).elim (h.2 e) (h'.2 e)⟩
theorem Leaks.one (l : List Nat) : Leaks 1 [.leak l] := ⟨rfl, fun _ he => ⟨l, List.mem_singleton.1 he⟩⟩
theorem Shown.leaks {s e v t} (h : Shown s e v t) : Leaks 2 t := h.2 ▸ (Leaks.one _).append (.one _)
theorem Leaks.turns {n : Nat} {t : Events} (h : Leaks n t) (j : Nat) (κ : Unit → Tr) :
    Turns (K.rep (fun _ => do let _ ← K.get; pure ()) n j κ) t [] (κ ()) := by
  induction n generalizing t j with
  | zero => rw [List.eq_nil_of_length_eq_zero h.1]; exact .refl _
  | succ n ih =>
    match t, h with
    | e :: t, h =>
      obtain ⟨l, rfl⟩ := h.2 e List.mem_cons_self
      exact Turns.get_leak (k := fun _ => K.rep _ n (j + 1) κ) l
        (ih ⟨Nat.succ.inj h.1, fun e he => h.2 e (List.mem_cons_of_mem _ he)⟩ (j + 1))
theorem Leaks.quiet {n : Nat} {t : Events} (h : Leaks n t) : noLeak t = [] :=
  List.filter_eq_nil_iff.2 fun e he => by obtain ⟨l, rfl⟩ := h.2 e he; simp [Ev.isLeak]

theorem big_sets : ∀ (L : List Nat) (m : Lang.St) k t r, (∀ j ∈ L, j < m.vars.size) →
    Big O dur (L.foldr (fun j => .seq (.set j (.get 0 (.lit j)))) .skip) ρ m k t r →
    ∃ m', r = some (m', k) ∧ m'.arrs = m.arrs ∧ Leaks L.length t ∧
      ∀ j, m'.var j = if j ∈ L then rd (m.read (ρ.at 0)) j else m.var j
  | [], m, _, _, _, _, h => ⟨m, h.2, rfl, h.1 ▸ ⟨rfl, nofun⟩, fun _ => rfl⟩
  | j :: L, m, k, t, r, hL, h => by
    obtain ⟨t1, r1, ⟨v, ev, rfl, rfl⟩, t2, h2, rfl⟩ := h
    have hv : v = rd (m.read (ρ.at 0)) j := by
      simp only [Expr.eval, Option.bind_eq_bind, Option.bind_some, given, view_arr] at ev
      split at ev <;> cases ev; rfl
    obtain ⟨m', e1, e2, e3, e4⟩ := big_sets L (m.set j v) k t2 r
      (fun i hi => by simpa [Lang.St.set] using hL i (List.mem_cons_of_mem _ hi)) h2
    refine ⟨m', e1, e2, by rw [List.length_cons, Nat.add_comm]; exact (Leaks.one _).append e3, fun i => ?_⟩
    rw [e4]
    by_cases a : i ∈ L
    · rw [if_pos a, if_pos (List.mem_cons_of_mem _ a)]; rfl
    · rw [if_neg a]
      show rd (wr m.vars j v) i = _
      rw [rd_wr]
      by_cases b : i = j
      · subst b; rw [if_pos ⟨rfl, hL i List.mem_cons_self⟩, if_pos List.mem_cons_self, hv]
      · rw [if_neg fun z => b z.1, if_neg (by simp [a, b])]; rfl
theorem big_puts {e : Nat → Expr} {V : Nat → Nat} : ∀ (L : List Nat) (m : Lang.St) k t r,
    (∀ j (u : Lang.St), u.vars = m.vars → (e j).eval u = some (V j)) →
    Big O dur (L.foldr (fun j => .seq (.put 0 (.lit j) (e j))) .skip) ρ m k t r →
    ∃ m', r = some (m', k) ∧ m'.arrs.size = m.arrs.size ∧ (∀ c, (m'.arr c).size = (m.arr c).size) ∧ Leaks (3 * L.length) t ∧
      ∀ c i, rd (m'.arr c) i = if c = (ρ.at 0).a ∧ (ρ.at 0).off ≤ i ∧ i - (ρ.at 0).off ∈ L ∧ i < (m.arr c).size then V (i - (ρ.at 0).off)
        else rd (m.arr c) i
  | [], m, _, _, _, _, h => ⟨m, h.2, rfl, fun _ => rfl, h.1 ▸ ⟨rfl, nofun⟩, fun _ _ => by simp⟩
  | j :: L, m, k, t, r, he, h => by
    obtain ⟨t1, r1, ⟨j', v, t0, sh, ev, -, rfl, rfl⟩, t2, h2, rfl⟩ := h
    obtain rfl : j = j' := Option.some.inj sh.1
    obtain rfl : V j = v := Option.some.inj ((he j (ρ.view m) rfl).symm.trans ev)
    have sz : ∀ c, ((m.change (ρ.at 0).a (wr · ((ρ.at 0).off + j) (V j))).arr c).size = (m.arr c).size := fun c => by
      rw [arr_change]; split
      · rename_i z; rw [size_wr, z.1]
      · rfl
    obtain ⟨m', e1, e2, e3, e4, e5⟩ := big_puts L (m.change (ρ.at 0).a (wr · ((ρ.at 0).off + j) (V j))) k t2 r he h2
    refine ⟨m', e1, e2.trans (by simp [St.change]), fun c => (e3 c).trans (sz c), ?_, fun c i => ?_⟩
    · have := (sh.leaks.append (.one ((e j).leak (ρ.view m)))).append e4
      rwa [show 2 + 1 + 3 * L.length = 3 * (j :: L).length by rw [List.length_cons]; omega] at this
    · rw [e5, sz]
      split
      · rename_i p; rw [if_pos ⟨p.1, p.2.1, List.mem_cons_of_mem _ p.2.2.1, p.2.2.2⟩]
      · rename_i p
        rw [arr_change]
        by_cases q : c = (ρ.at 0).a ∧ i = (ρ.at 0).off + j ∧ i < (m.arr c).size
        · obtain ⟨rfl, rfl, q⟩ := q
          rw [if_pos ⟨rfl, lt_of_size (by omega)⟩, rd_wr_same q, if_pos ⟨rfl, by omega, by simp, q⟩, Nat.add_sub_cancel_left]
        · rw [if_neg (c := c = _ ∧ _) fun z => (List.mem_cons.1 z.2.2.1).elim (fun w => q ⟨z.1, by omega, z.2.2.2⟩)
            fun w => p ⟨z.1, z.2.1, w, z.2.2.2⟩]
          split
          · rename_i z
            obtain ⟨rfl, -⟩ := z
            rw [rd_wr]
            exact if_neg fun w => q ⟨rfl, w.1, by omega⟩
          · rfl
theorem hit_fold (u : Lang.St) (c : Nat → Nat) (L : List Nat) :
    (L.foldr (fun j => Expr.bin .and .u8 (.bin .eq .u64 (.var j) (.lit (c j)))) (.lit 1)).eval u = some (bit (∀ j ∈ L, u.var j = c j)) := by
  induction L with
  | nil => simp [Expr.eval, bit]
  | cons j L ih =>
    simp only [List.foldr_cons, Expr.eval, ih, Op.eval, Option.bind_eq_bind, Option.bind_some, List.forall_mem_cons]
    by_cases b : ∀ j ∈ L, u.var j = c j
    · rw [bit_pos b]
      by_cases a : u.var j = c j
      · rw [bit_pos a, bit_pos ⟨a, b⟩]; rfl
      · rw [bit_neg a, bit_neg fun z => a z.1]; rfl
    · rw [bit_neg b, bit_neg (p := _ ∧ _) fun z => b z.2, Nat.and_zero]
open Classical in
theorem pick_value (u : Lang.St) (y : Sponge.St) (h : ∀ j < 25, u.var j = rd (lanesOf y) j) (i : Nat) (L : List Sponge.St) :
    (pick π i L).eval u = some (if y ∈ L then rd (lanesOf (π y)) i else 0) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have e : (∀ j ∈ List.range 25, u.var j = rd (lanesOf x) j) ↔ y = x :=
      ⟨fun k => lanesOf_inj (vec_ext ((lanes_lanesOf y).1.trans (lanes_lanesOf x).1.symm) fun j hj => by
        rw [(lanes_lanesOf y).1] at hj
        rw [← h j hj, k j (List.mem_range.2 hj)]), fun k j hj => k ▸ h j (List.mem_range.1 hj)⟩
    simp only [pick, hit, Expr.eval, hit_fold, ih, Option.bind_eq_bind, Option.bind_some, given, bit_le, if_true, bit_eq_one, e]
    by_cases a : y = x
    · simp [a]
    · simp [a]
theorem big_table {m : Lang.St} {k t r} (y : Sponge.St) (hv : 25 < m.vars.size) (hy : m.read (ρ.at 0) = lanesOf y)
    (h : Big O dur (table π) ρ m k t r) :
    ∃ m', r = some (m', k) ∧ m'.arrs.size = m.arrs.size ∧ (∀ c, (m'.arr c).size = (m.arr c).size) ∧ Leaks 104 t ∧
      ∀ c i, rd (m'.arr c) i = if c = (ρ.at 0).a ∧ (ρ.at 0).off ≤ i ∧ i - (ρ.at 0).off < 25 ∧ i < (m.arr c).size then
        rd (lanesOf (π y)) (i - (ρ.at 0).off) else rd (m.arr c) i := by
  obtain ⟨t1, r1, ⟨l, hi, u1, u2, u3, s1, s2, it, rfl⟩, h⟩ := h
  obtain rfl : 0 = l := Option.some.inj s1.1
  obtain rfl : 0 = hi := Option.some.inj s2.1
  obtain ⟨rfl, rfl⟩ := it
  obtain ⟨t2, ⟨t3, r3, b1, b2⟩, rfl⟩ := h
  obtain ⟨m1, rfl, a1, l1, v1⟩ := big_sets _ m k t3 r3 (fun j hj => by have := List.mem_range.1 hj; omega) b1
  obtain ⟨t4, b2, rfl⟩ := b2
  obtain ⟨m2, rfl, a2, a3, l2, v2⟩ := big_puts (V := rd (lanesOf (π y))) _ m1 k t4 r (fun j u hu => by
    rw [pick_value u y (fun i hi => by rw [Lang.St.var, hu, ← Lang.St.var, v1, if_pos (List.mem_range.2 hi), hy]), if_pos (MM.mem_univ y)]) b2
  have ar : ∀ c, m1.arr c = m.arr c := fun c => by simp only [St.arr, a1]
  refine ⟨m2, rfl, a2.trans (by rw [a1]), fun c => (a3 c).trans (by rw [ar]), ?_, fun c i => by simp only [v2, ar, List.mem_range]⟩
  rw [List.length_range] at l1 l2
  exact (s1.leaks.append (s2.leaks.append (k := 0) (u := []) ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩)).append (l1.append l2)

attribute [local irreducible] K.rep in
theorem permFlow_turns {t : Events} (h : Leaks 104 t) (d : Dyn) (κ : Unit → Tr) : Turns (permFlow d κ) (t ++ [.leak []])
    [.leak [d.io, 1], .leak [d.ad.getD 0 0], .leak [d.ad.getD 0 0]] (κ ()) :=
  (((h.append (.one [])).turns 0 fun _ => .put [d.io, 1] (.put [d.ad.getD 0 0] (.put [d.ad.getD 0 0] (κ ())))).trans
    ((((Turns.refl (κ ())).put _).put _).put _)).cast (List.append_nil _) rfl
theorem on_kf : Kp.keccak_f.on π = { Kp.keccak_f with body := table π } := by
  rw [Proc.on, Proc.with, if_pos (by rfl)]
attribute [local irreducible] store load number lanesOf in
theorem perm_mapOk : MapOk (Kp.keccak_f.on π) (permFn π) permFlow := by
  rw [on_kf]
  intro G hs hr dep d bl vs rs m s t r _ _ hd hm ha hv hb
  have p1 : Kp.keccak_f.head.params = [⟨"a", .u64, .any, some 25, true⟩] := rfl
  have p2 : Kp.keccak_f.head.locals = [] := rfl
  have p3 : Kp.keccak_f.head.nargs = 0 := rfl
  have p4 : 25 < Kp.keccak_f.head.vars.length := by decide +kernel
  have p5 : Kp.keccak_f.res = .lit 0 := rfl
  dsimp only at ha hv hb ⊢
  rw [p5]
  generalize Kp.keccak_f.head = g at *
  obtain ⟨⟨l1, -, l3, l4⟩, -, ly, ft, -⟩ := ha
  rw [p3] at l1
  rw [p1] at l3 hv ⊢
  obtain rfl := List.eq_nil_of_length_eq_zero l1
  obtain ⟨r0, rfl⟩ := List.length_eq_one_iff.1 l3
  obtain ⟨a, ea⟩ := List.length_eq_one_iff.1 l4
  have len : r0.len = 25 := by simp [Head.fits, p1] at ft; omega
  have ly := ly 0 r0 rfl
  simp only [Head.arr, p1, ea, List.cons_append, List.getD_cons_zero] at ly
  rw [ea] at hv ⊢
  obtain ⟨z1, z2, z3⟩ := hm.holds ly
  have z3 : inside s.write a 200 = true := by simpa [len, nb, sh] using z3 rfl
  have en : (entered g [] m).arrs = m.arrs := by simp [entered, Head.frame, p2]
  have ar : ∀ c, (entered g [] m).arr c = m.arr c := fun c => by simp only [St.arr, en]
  have at0 : (inner g [r0] m).at 0 = r0 := rfl
  have w8 : ∀ j < 25, load s.mem (a + 8 * j) 8 = rd (m.read r0) j := fun j hj => by
    rw [← z2.2 j (by omega), shl_sh, Nat.mul_comm]; rfl
  have hy : m.read r0 = lanesOf (stateAt s.mem a) := by
    have lz : Lanes (m.read r0) := ⟨z1.trans len, fun j => by
      show rd _ j < _
      by_cases hj : j < 25
      · rw [← w8 j hj]; exact load_lt
      · rw [rd_of_le (by omega)]; decide⟩
    rw [← lanesOf_toSt lz]
    refine congrArg _ (funext fun p => Fin.ext ?_)
    have := p.isLt
    show Keccak.byte _ p % 256 = rd s.mem (a + p) % 256
    rw [Keccak.byte, Nat.mod_mod, show (m.read r0).getD (p / 8) 0 = rd (m.read r0) (p / 8) from rfl, ← w8 _ (by omega),
      Nat.shiftRight_eq_div_pow, Nat.pow_mul, load_byte (Nat.mod_lt _ (by decide))]
    congr 2; omega
  obtain ⟨m', rfl, a1, a2, lk, a3⟩ := big_table (stateAt s.mem a) (by simpa [entered, Head.frame, p3] using p4)
    (by rw [at0, ← hy, Lang.St.read, Lang.St.read, ar]) hb
  rw [at0] at a3
  obtain ⟨s', e, k1, k2, k3, k4⟩ := (perm_exec (π := π) (E := G.E) (enter := run G.E dep) (fp := d.fp) (frame := (permFn π).frame)
    (io := G.E.io) (a := a) s (by rw [hv]; rfl) (by rw [hv]; rfl)).2 z3
  generalize π (stateAt s.mem a) = y at a3 k1
  have la : (left m m').arrs = m'.arrs := by
    show m'.arrs.extract 0 m.arrs.size = _
    rw [← en, ← a1, Array.extract_size]
  have lr : ∀ c, (left m m').arr c = m'.arr c := fun c => by simp only [St.arr, la]
  obtain ⟨b, hb', bw, rfl, le, hw⟩ := ly
  obtain ⟨sz, ho, -⟩ := hm.blk _ b hb'
  have n8 : nb b.w = 8 := by rw [bw]; rfl
  have s8 : ∀ i : Nat, i <<< sh .u64 = i * 8 := fun i => shl_sh i _
  have top := inside_le z3 fun q hq => (hm.safe q hq).2.2
  have out : ∀ i, i < b.a + r0.off <<< sh .u64 ∨ b.a + r0.off <<< sh .u64 + 200 ≤ i →
      rd (store s.mem (b.a + r0.off <<< sh .u64) (number y) 200) i = rd s.mem i := fun _ p => rd_store_out p
  have mem := hm.change (j := r0.a) (m' := left m m') z3 size_store out (by rw [la, a1, en]) (fun i b' e' z => ⟨?_, ?_⟩) fun b' e' => ?_
  · refine ⟨rfl, m', _, rfl, fun v ev => ?_⟩
    cases ev
    refine ⟨lim_pos _, _, s', e, rfl, k4, mem.same (n := 0) ⟨by exact k1, k2, rfl, k4, nofun⟩, fun x p q => ?_, lk.quiet.symm, fun κ => ?_⟩
    · rw [k1]
      exact Framed.of_block (G := G) (fp := d.fp) (List.mem_of_getElem? hb') (hw rfl) (Nat.le_add_right ..) (by rw [n8, s8]; omega) out x p q
    · have := permFlow_turns lk d fun _ => κ s.done
      rw [ea, hd.2.1] at this
      rw [Nat.mod_eq_of_lt hs.2.2]
      exact this
  · rw [lr]
    exact vec_ext ((a2 i).trans (by rw [ar])) fun j _ => by rw [a3, if_neg fun p => z p.1, ar]
  · have := hm.apart _ _ _ _ hb' e' (Ne.symm z) (hw rfl)
    simp only [Processor.apart, Blk.range, n8, s8] at this ⊢
    omega
  · obtain rfl : b = b' := Option.some.inj (hb'.symm.trans e')
    rw [lr]
    refine ⟨(a2 _).trans (by rw [ar, sz]), fun i hi => ?_⟩
    rw [a3, ar, shl_sh i, n8]
    split
    · rename_i p
      have lt : rd (lanesOf y) (i - r0.off) < 2 ^ (8 * 8) := (lanes_lanesOf y).2 _
      refine load_of_bytes (fun j hj => ?_) lt
      have h1 := hm.size
      rw [s8] at top ⊢
      rw [rd_store, if_pos (by omega), Nat.mod_mod, show b.a + i * 8 + j - (b.a + r0.off * 8) = 8 * (i - r0.off) + j by omega]
      have h2 := number_byte y ⟨8 * (i - r0.off) + j, by omega⟩
      have h3 := byte_lanesOf y ⟨8 * (i - r0.off) + j, by omega⟩
      rw [← h3] at h2
      rw [h2, Keccak.byte, show (8 * (i - r0.off) + j) / 8 = i - r0.off by omega, show (8 * (i - r0.off) + j) % 8 = j by omega]
      rfl
    · rename_i p
      rw [load_store_out (by rw [s8]; omega), ← ho.2 i (by omega), shl_sh i, n8]
end Small
