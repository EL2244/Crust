import NistP.GoSmall.Trace.Poly
import NistP.SmallBase.Check.RowsMap
/-! # The run on unknowns is sound -/
namespace NistP.GoSmall.Trace
variable {p : ℕ} {I : Impl p} {D : Ideal} {ι : ℕ → List ℕ} {ρ : ℕ → ZMod p} {κ : ℕ → List (List ℕ)} {L : Ways} {O : Oracle}

/-- The conditions along the path hold, and it returns `r`. -/
def RTree.Holds (D : Ideal) : RTree (List ℕ) → List (List ℕ) → Prop
  | .ret n v, r => (∀ x ∈ n, D.pre x.1 x.2) ∧ v = r
  | .fork n c a b, r => (∀ x ∈ n, D.pre x.1 x.2) ∧ ∃ k, c = [k] ∧ if k ≠ 0 then a.Holds D r else b.Holds D r
  | .more, _ => False

def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .ret n v => .ret (n.map fun x => (x.1, x.2.map f)) (v.map f)
  | .fork n c a b => .fork (n.map fun x => (x.1, x.2.map f)) (f c) (a.map f) (b.map f)
  | .more => .more

/-- The shortcuts are right. -/
structure Ways.Right (L : Ways) (D : Ideal) : Prop where
  opened : ∀ k n a f c, L.opened k n a f c = L.act k ⟨n, a, f, c⟩
  quick : ∀ k n a q f, L.quick k n a = some q → kindOf n a = .prim ∧ (∀ x ∈ a, ∃ c, x = .cell c) ∧ L.wide n a = none ∧ L.act (fun l => k (l.headD 0)) ⟨n, a, f, 0⟩ = some q.act
  wide : ∀ n a d w k f c x, L.wide n a = some (d, w) → L.act k ⟨n, a, f, c⟩ = some x → ∀ i ∈ x.junk, d ≤ i ∧ i < d + w
  free : ∀ f, L.free f → ∀ a, D.pre f a

/-- The cell is what its mark says. -/
def Marked (I : Impl p) (val : ℕ → ZMod p) (cs : ℕ → List I.Cell) (next x : ℕ) (c : I.Cell) : Prop :=
  (x = 1 → c = I.zero) ∧ (1024 ≤ x → x / 1024 < next ∧ (cs (x / 1024))[x % 16]? = some c ∧
    (cs (x / 1024)).length = I.limbs (x / 16 % 64) ∧ I.limbs (x / 16 % 64) ≤ 16 ∧ I.rep (x / 16 % 64) (cs (x / 1024)) (val (x / 1024)))

def Cells (I : Impl p) (val : ℕ → ZMod p) (get : ℕ → ℕ) (next : ℕ) (m : ℕ → I.Cell) : Prop := 0 < next ∧ ∃ cs, ∀ a, Marked I val cs next (get a) (m a)

def Needed (D : Ideal) (ι : ℕ → List ℕ) (ρ : ℕ → ZMod p) (κ : ℕ → List (List ℕ)) (O : Oracle) (k : ℕ) : Prop :=
  ∀ f l y, O.look (.call f l) = some y → k.testBit y.1 → D.pre f (l.map (·.eval ι ρ κ))

structure Inv (D : Ideal) (ι : ℕ → List ℕ) (ρ : ℕ → ZMod p) (κ : ℕ → List (List ℕ)) (O : Oracle) (s : Sym) (t : St I) : Prop where
  cells : Cells I (fun v => (O.value v).eval ρ) s.mem.get s.next t.mem
  data : ∀ h, (s.datum h).good → h < s.fresh ∧ I.is (t.env h) ((s.datum h).eval ι ρ κ)
  known : Needed D ι ρ κ O s.known
  room : s.fresh ≤ 65536

theorem classOf_eq (m) : classOf m = m / 16 % 64 := by
  rw [classOf, show Nat.shiftRight m 4 = m / 16 from Nat.shiftRight_eq_div_pow m 4]; exact Nat.and_two_pow_sub_one_eq_mod _ 6

theorem marked_spec {mem : Mem} {d} : ∀ {l m n}, marked mem d l m n ↔ l.length = n ∧ ∀ k (h : k < l.length), mem.get l[k] = m + d * k
  | [], _, n => ⟨fun h => ⟨(Nat.eq_of_beq_eq_true h).symm, nofun⟩, fun h => by rw [← h.1]; rfl⟩
  | a :: l, m, n => by
    simp only [marked, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, marked_spec (l := l), List.length_cons]
    constructor
    · rintro ⟨a, b, c, e⟩
      refine ⟨by omega, fun k h => ?_⟩
      cases k with
      | zero => exact a
      | succ k => rw [List.getElem_cons_succ, e]; ring
    · rintro ⟨a, e⟩
      exact ⟨e 0 (by simp), by omega, by omega, fun k h => (e (k + 1) (by simpa using h)).trans (by ring)⟩

theorem read_rep (e : I.toLayout = L.toLayout) {s : Sym} {m} (h : Cells I (fun v => (O.value v).eval ρ) s.mem.get s.next m) {a q}
    (r : s.read L O a = some q) : I.rep a.cls (a.cells.map m) (q.eval ρ) := by
  obtain ⟨-, cs, h⟩ := h
  simp only [Sym.read, ← e, Bool.cond_eq_ite, Nat.beq_eq, Bool.and_eq_true, Nat.ble_eq, marked_spec, classOf_eq] at r
  split at r <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq] at r
  · obtain ⟨⟨l, z⟩, rfl⟩ := r
    have : a.cells.map m = .replicate (I.limbs a.cls) I.zero :=
      List.ext_getElem (by simp [l]) fun k a b => by simpa using (h _).1 ((z k (by simpa using a)).trans (by simp))
    rw [this]; exact I.rep_zero _
  · obtain ⟨⟨z1, z2, z3, l, z⟩, rfl⟩ := r
    replace z2 : _ % 16 = 0 := (Nat.and_two_pow_sub_one_eq_mod _ 4).symm.trans z2
    rw [show Nat.shiftRight _ 10 = _ / 1024 from Nat.shiftRight_eq_div_pow _ 10]
    obtain ⟨-, -, len, top, rep⟩ := (h _).2 z1
    generalize s.mem.get (a.cells.headD 0) = x at *
    have : a.cells.map m = cs (x / 1024) := by
      refine List.ext_getElem (by simp [len, l]) fun k k1 k2 => ?_
      have k3 : k < a.cells.length := by simpa using k1
      have := ((h a.cells[k]).2 (by rw [z]; omega)).2.1
      rw [z, show (x + 1 * k) / 1024 = x / 1024 by omega, show (x + 1 * k) % 16 = k by omega] at this
      rw [List.getElem?_eq_getElem k2] at this
      simpa using (Option.some.inj this).symm
    rw [this]; exact I.rep_mono z3 rep

theorem mark_get {d} (a : ℕ) : ∀ (l : List ℕ) (mem : Mem) (m : ℕ), m + d * l.length < 2 ^ 32 →
    (∃ k, l[k]? = some a ∧ (mark d l mem m).get a = m + d * k) ∨ (mark d l mem m).get a = mem.get a ∧ (a ∉ l ∨ 524288 ≤ a)
  | [], _, _, _ => .inr ⟨rfl, .inl (by simp)⟩
  | x :: r, mem, m, h => by
    rw [List.length_cons, Nat.mul_succ] at h
    rw [mark]
    rcases mark_get (d := d) a r (mem.put x m) (m + d) (by omega) with ⟨k, hk, e⟩ | ⟨e, c⟩
    · exact .inl ⟨k + 1, hk, e.trans (by ring)⟩
    · rw [e, Mem.get_put _ (by omega)]
      split
      · exact .inl ⟨0, by simp [*], rfl⟩
      · rename_i z
        refine .inr ⟨rfl, c.elim (fun c => ?_) .inr⟩
        by_cases q : a = x
        · exact .inr (by omega)
        · exact .inl (by simp [q, c])

theorem Marked.none {val cs next c} : Marked I val cs next 0 c := ⟨nofun, nofun⟩
theorem Marked.later {val cs next x c v l} (h : Marked I val cs next x c) (hv : next ≤ v) : Marked I val (Function.update cs v l) (v + 1) x c :=
  ⟨h.1, fun z => by have := h.2 z; rw [Function.update_of_ne (by omega)]; exact ⟨by omega, this.2⟩⟩
theorem Marked.new {val cs v} {d : Src} {m : ℕ → I.Cell} {k a} (v0 : 0 < v) (c : d.cls < 64) (l : d.cells.length = I.limbs d.cls) (t : I.limbs d.cls ≤ 16) (hk : d.cells[k]? = some a)
    (r : I.rep d.cls (d.cells.map m) (val v)) : Marked I val (Function.update cs v (d.cells.map m)) (v + 1) (1024 * v + 16 * d.cls + 1 * k) (m a) := by
  have := (List.getElem?_eq_some_iff.1 hk).1
  refine ⟨by omega, fun _ => ?_⟩
  rw [show (1024 * v + 16 * d.cls + 1 * k) / 1024 = v by omega, show (1024 * v + 16 * d.cls + 1 * k) % 16 = k by omega,
    show (1024 * v + 16 * d.cls + 1 * k) / 16 % 64 = d.cls by omega, Function.update_self]
  exact ⟨by omega, by simp [hk], by simp [l], t, r⟩

theorem enter_get : ∀ (l : List DT) (env : Tab DT 16) (f h : ℕ), f + l.length ≤ 65536 → h < 65536 →
    Tab.get 16 (enter l env f) h = if c : f ≤ h ∧ h - f < l.length then l[h - f] else Tab.get 16 env h
  | [], _, _, _, _, _ => by simp [enter]
  | d :: l, env, f, h, a, b => by
    rw [List.length_cons] at a
    rw [enter, enter_get l _ _ _ (by omega) b, withDatum_eq, withDatumC, Tab.get_set_lt _ _ (by omega) b]
    by_cases c : h = f
    · subst c; simp
    · rw [if_neg c]
      split
      · rw [dif_pos (by simp; omega)]; simp [show h - f = h - (f + 1) + 1 by omega]
      · rw [dif_neg (by simp; omega)]

theorem datum_eq (s : Sym) (h) : s.datum h = if h < 65536 then Tab.get 16 s.env h else .bad := by
  simp only [Sym.datum, Bool.cond_eq_ite, Nat.blt_eq, datumAt_eq, datumAtC]

variable (H : O.Right D ι ρ κ) (e : I.toLayout = L.toLayout)
include H e in
theorem write_cells {m : ℕ → I.Cell} : ∀ {l ps} {s s' : Sym} (cs : ℕ → List I.Cell), s.write L O l ps = some s' → 0 < s.next →
    List.Forall₂ (fun x q => I.rep x.1.cls (x.1.cells.map m) (Poly.eval ρ q)) l ps →
    (∀ a, (∀ x ∈ l, a ∉ x.1.cells) → Marked I (fun v => (O.value v).eval ρ) cs s.next (s.mem.get a) (m a)) →
    Cells I (fun v => (O.value v).eval ρ) s'.mem.get s'.next m ∧ s'.env = s.env ∧ s'.fresh = s.fresh ∧ s'.known = s.known
  | _, _, _, _, cs, w, h0, .nil, h => by cases w; exact ⟨⟨h0, cs, fun a => h a nofun⟩, rfl, rfl, rfl⟩
  | (d, _) :: l, q :: ps, s, s', cs, w, h0, .cons r rs, h => by
    simp only [Sym.write, Sym.room, ← e, Bool.cond_eq_ite, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, Option.ite_none_right_eq_some] at w
    obtain ⟨⟨⟨c1, c2, c3⟩, c4, c5⟩, w⟩ := w
    refine write_cells (s := { s with mem := _, next := s.next + 1 }) (Function.update cs s.next (d.cells.map m)) w (Nat.succ_pos _) rs fun a ha => ?_
    rcases mark_get (d := 1) a d.cells s.mem (1024 * s.next + 16 * d.cls) (by omega) with ⟨k, hk, z⟩ | ⟨z, c | c⟩ <;> simp only [z]
    · exact .new h0 c1 c4 c2 hk (by rw [H.put c5]; exact r)
    · exact (h a (List.forall_mem_cons.2 ⟨c, ha⟩)).later le_rfl
    · rw [Mem.get_eq, if_neg (by omega)]; exact .none

theorem each_some {α β : Type} {f : α → Option β} : ∀ {l r}, each f l = some r → List.Forall₂ (fun a b => f a = some b) l r
  | [], _, e => by cases e; exact .nil
  | a :: l, _, e => by
    simp only [each] at e
    split at e; · cases e
    split at e <;> cases e
    exact .cons ‹_› (each_some ‹_›)

theorem arg_eval (s : Sym) (a : Arg) : (s.arg a).eval ι ρ κ = a.ideal fun h => (s.datum h).eval ι ρ κ := by
  cases a <;> simp [Sym.arg, Arg.ideal, DT.eval]

/-- The values of the sources. -/
def Sym.ν (L : Ways) (O : Oracle) (ρ : ℕ → ZMod p) (s : Sym) (a : Src) : ZMod p := ((s.read L O a).getD []).eval ρ

theorem reads_sum {s : Sym} : ∀ {l r}, List.Forall₂ (fun a b => s.read L O a = some b) l r →
    (total p r).eval ρ = (l.map (s.ν L O ρ)).sum ∧ ∀ x ∈ l, (s.read L O x).isSome
  | _, _, .nil => ⟨rfl, by simp⟩
  | _, _, .cons h t => by
    have := reads_sum t
    exact ⟨by simp [total, Poly.eval_add, this.1, Sym.ν, h], List.forall_mem_cons.2 ⟨by simp [h], this.2⟩⟩

theorem sig_two {f : Poly → Poly → Option Poly} {a b : Option Poly} {q} (h : two f a b = some q) :
    ∃ x y, a = some x ∧ b = some y ∧ f x y = some q := by unfold two at h; split at h; exacts [⟨_, _, rfl, rfl, h⟩, nomatch h]

theorem Chain.steps_map {α β : Type} {A : Ops α} {B : Ops β} {f} (h : SmallBase.Hom A B f) (x y) : ∀ n s, steps B (f ∘ x) (f ∘ y) n (s.map f) = (steps A x y n s).map f
  | 0, _ => rfl
  | n + 1, s => by rw [steps, steps, ← steps_map h x y n, ← h.turn]; rfl
theorem Chain.run_map {α β : Type} {A : Ops α} {B : Ops β} {f} (h : SmallBase.Hom A B f) (c : Chain) (l) :
    c.run B (l.map f) = ((c.run A l).1.map f, (c.run A l).2.map (SmallBase.both f)) := by
  have g (k) : (l.map f).getD k B.zero = f (l.getD k A.zero) := by rw [← h.zero, List.getD_map]
  have s (x y : ℕ → α) (n a b c d e) : steps B (fun j => f (x j)) (fun j => f (y j)) n ⟨f a, f b, f c, f d, f e⟩ = _ := steps_map h x y n ⟨a, b, c, d, e⟩
  have z (c : Prop) [Decidable c] (a) : (if c then B.zero else f a) = f (if c then A.zero else a) := by rw [apply_ite f, h.zero]
  cases c <;> simp only [run, g, z, ← h.mul, s, h.plane, h.doubles] <;> simp [h.add, h.sub, h.mul, SmallBase.Plane.map, SmallBase.Turn.map, SmallBase.both]

abbrev Both (ρ : ℕ → ZMod p) := {x : Option Poly × ZMod p // ∀ q, x.1 = some q → q.eval ρ = x.2}
def twins [NeZero p] (H : O.Right D ι ρ κ) : Ops (Both ρ) where
  zero := ⟨((O.sig p).zero, 0), by rintro _ ⟨⟩; rfl⟩
  one := ⟨((O.sig p).one, 1), by rintro _ ⟨⟩; simp [Poly.eval, mono_one]⟩
  add a b := ⟨((O.sig p).add a.1.1 b.1.1, a.1.2 + b.1.2), fun q e => by
    obtain ⟨x, y, hx, hy, ⟨⟩⟩ := sig_two e; rw [Poly.eval_add, a.2 x hx, b.2 y hy]⟩
  sub a b := ⟨((O.sig p).sub a.1.1 b.1.1, a.1.2 - b.1.2), fun q e => by
    obtain ⟨x, y, hx, hy, e⟩ := sig_two e; rw [← Option.some.inj e, Poly.eval_sub, a.2 x hx, b.2 y hy]⟩
  mul a b := ⟨((O.sig p).mul a.1.1 b.1.1, a.1.2 * b.1.2), fun q e => by
    obtain ⟨x, y, hx, hy, e⟩ := sig_two e; rw [mul_eval H e, a.2 x hx, b.2 y hy]⟩

variable [NeZero p] (B : D.Basic p) (hp : L.p = p)
include H hp in
theorem chain_sound {s : Sym} {c l j q} (h : s.elem L O (.chain c l j) = some q) :
    q.eval ρ = (c.run (ring p) (l.map (s.ν L O ρ))).1.getD j 0 ∧ (∀ y ∈ l, (s.read L O y).isSome) ∧ ∀ e ∈ (c.run (ring p) (l.map (s.ν L O ρ))).2, e.1 = e.2 := by
  simp only [Sym.elem, hp, Bool.cond_eq_ite, Bool.and_eq_true, List.all_eq_true, Option.ite_none_right_eq_some] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  let t : List (Both ρ) := l.map fun a => ⟨(s.read L O a, s.ν L O ρ a), fun q e => by simp [Sym.ν, show s.read L O a = some q from e]⟩
  have a := Chain.run_map (A := twins H) (B := (O.sig p).toOps) (f := (·.1.1)) ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ c t
  have b := Chain.run_map (A := twins H) (B := ring p) (f := (·.1.2)) ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ c t
  simp only [t, List.map_map, Function.comp_def] at a b
  rw [a] at h2 h3; rw [b]
  refine ⟨?_, h1, fun e he => ?_⟩
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at h3 ⊢
    generalize (_ : List (Both ρ))[j]? = z at h3 ⊢
    cases z with
    | none => cases h3
    | some z => exact z.2 q h3
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he
    obtain ⟨_, u⟩ := Option.isSome_iff_exists.1 (h2 _ (List.mem_map_of_mem hz))
    obtain ⟨x, y, hx, hy, u⟩ := sig_two u
    have : x.same y := by revert u; cases x.same y <;> simp
    exact (z.1.2 x hx).symm.trans (Poly.same_eq this ▸ z.2.2 y hy)

include H B hp

theorem cast_sound {s : Sym} {f args q} (h : s.cast L O f args = some q) : q.eval ρ = D.cast (fun h => (s.datum h).eval ι ρ κ) f args := by
  rw [Sym.cast, hp] at h
  rw [castOf_eval H h, callOf_eval H B (by revert h; cases callOf .. <;> simp [castOf, DT.good]), Ideal.cast]
  simp only [List.map_map, Function.comp_def, arg_eval]

theorem elem_sound {s : Sym} {x q} (h : s.elem L O x = some q) :
    q.eval ρ = x.value D (fun h => (s.datum h).eval ι ρ κ) (s.ν L O ρ) ∧ (∀ y ∈ x.srcs, (s.read L O y).isSome) ∧
      ∀ l f args, x = .join l f args → ∀ y ∈ l, s.ν L O ρ y = q.eval ρ := by
  cases x
  case chain => exact ⟨(chain_sound H hp h).1, (chain_sound H hp h).2.1, nofun⟩
  all_goals simp only [Sym.elem, Oracle.sig, hp] at h
  · obtain ⟨a, b, ha, hb, h⟩ := sig_two h; simp [mul_eval H h, Elem.value, Elem.srcs, Sym.ν, ha, hb]
  · obtain ⟨a, b, ha, hb, h⟩ := sig_two h; cases h; simp [Poly.eval_add, Elem.value, Elem.srcs, Sym.ν, ha, hb]
  · obtain ⟨a, b, ha, hb, h⟩ := sig_two h; cases h; simp [Poly.eval_sub, Elem.value, Elem.srcs, Sym.ν, ha, hb]
  · obtain ⟨_, _, ha, hb, h⟩ := sig_two h; cases h
    obtain ⟨a, ha', rfl⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨b, hb', rfl⟩ := Option.map_eq_some_iff.1 hb
    have x := reads_sum (ρ := ρ) (each_some ha')
    have y := reads_sum (ρ := ρ) (each_some hb')
    exact ⟨by rw [Poly.eval_sub, x.1, y.1]; rfl, fun z hz => (List.mem_append.1 hz).elim (x.2 z) (y.2 z), nofun⟩
  · exact ⟨cast_sound H B hp h, nofun, nofun⟩
  · simp only [Option.filter_eq_some_iff, List.all_eq_true, Option.any_eq_true] at h
    refine ⟨cast_sound H B hp h.1, fun y hy => ?_, ?_⟩
    · obtain ⟨r, z, -⟩ := h.2 y hy; simp [z]
    · rintro _ _ _ ⟨⟩ y hy
      obtain ⟨r, z, w⟩ := h.2 y hy; simp [Sym.ν, z, Poly.same_eq w]
  · obtain ⟨a, b, ha, hb, h⟩ := sig_two h
    simp [mul_eval H h, cast_sound H B hp hb, Elem.value, Elem.srcs, Sym.ν, ha]

omit hp in
theorem out_sound {s : Sym} {o d} (h : s.out L O o = some d) :
    (d.good → d.eval ι ρ κ = o.value D (fun h => (s.datum h).eval ι ρ κ) (s.ν L O ρ)) ∧ ∀ x ∈ o.srcs, (s.read L O x).isSome := by
  cases o <;> simp only [Sym.out, Option.map_eq_some_iff, Option.some.injEq] at h
  · subst h; exact ⟨fun g => by simp [callOf_eval H B g, Out.value, Function.comp_def, arg_eval], nofun⟩
  · obtain ⟨a, ha, rfl⟩ := h; simp [DT.eval, Out.value, Out.srcs, Sym.ν, ha]
  · obtain ⟨l, hl, rfl⟩ := h
    have := each_some hl
    refine ⟨fun g => ?_, (reads_sum (ρ := ρ) this).2⟩
    rw [callOf_eval H B g]
    simp only [B.table, Out.value, List.map_cons, DT.eval, List.getD_cons_zero, List.flatten_cons, List.singleton_append, List.cons.injEq, true_and]
    clear hl g
    induction this with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons, List.flatten_cons, ih]; simp [DT.eval, Sym.ν, h]

variable (W : L.Right D)
include e W
theorem prim_sound {Φ name args first count} (M : Meets I D Φ ⟨name, args, first, count⟩) {s s' : Sym} {t : St I} (h : Inv D ι ρ κ O s t)
    (r : s.prim L O name args first count = some s') : ∃ t', Φ ⟨name, args, first, count⟩ t = some t' ∧ Inv D ι ρ κ O s' t' := by
  unfold Sym.prim at r
  split at r; · cases r
  rename_i a ha
  split at r; · cases r
  rename_i ps hps
  split at r; · cases r
  rename_i ds hds
  simp only [Bool.cond_eq_ite, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, List.all_eq_true, Option.ite_none_right_eq_some] at r
  obtain ⟨⟨z1, z2, z3, z4, z5⟩, r⟩ := r
  split at r; · cases r
  rename_i mem hm
  rw [W.opened] at ha
  have hps := each_some hps
  have hds := each_some hds
  have lane (x) (hx : x ∈ a.lanes) : ∃ q, s.elem L O x.2 = some q := by
    obtain ⟨k, k1, rfl⟩ := List.getElem_of_mem hx
    exact ⟨_, (List.forall₂_iff_get.1 hps).2 k k1 (hps.length_eq ▸ k1)⟩
  have out (x) (hx : x ∈ a.outs) : ∃ q, s.out L O x = some q := by
    obtain ⟨k, k1, rfl⟩ := List.getElem_of_mem hx
    exact ⟨_, (List.forall₂_iff_get.1 hds).2 k k1 (hds.length_eq ▸ k1)⟩
  have N (x) (hx : x ∈ a.asks) : D.pre x.1 (x.2.map (·.ideal fun h => (s.datum h).eval ι ρ κ)) := by
    have := z5 x hx
    simp only [Sym.meets, onBytes_eq, onBytesC, Bool.or_eq_true, Option.any_eq_true] at this
    rcases this with c | c | ⟨y, c, k⟩
    · exact W.free _ c _
    · have e : x.2.map (·.ideal fun h => (s.datum h).eval ι ρ κ) = (x.2.map s.arg).map (·.eval ι ρ κ) := by simp [Function.comp_def, arg_eval]
      rw [e]; unfold residue at c
      split at c
      · rw [code_inj (Nat.eq_of_beq_eq_true c), ‹x.2.map s.arg = _›]; exact B.residue _
      · cases c
    · simpa [Function.comp_def, arg_eval] using h.known _ _ _ c k
  have bf : Before I D ⟨name, args, first, count⟩ a (fun h => (s.datum h).eval ι ρ κ) (s.ν L O ρ) t := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun x c l j hx => (lane _ hx).elim fun _ hq => (chain_sound H hp hq).2.2, ?_⟩
    · rintro k (hk | ⟨o, j, hk⟩) <;> exact (h.data k (z4 _ hk)).2
    · intro x hx
      have : (s.read L O x).isSome := by
        rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
        · obtain ⟨q, hq⟩ := lane y hy; exact (elem_sound H B hp hq).2.1 x hx
        · obtain ⟨q, hq⟩ := out y hy; exact (out_sound H B hq).2 x hx
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 this
      simpa [Sym.ν, hq] using read_rep e h.cells hq
    · exact fun x f args hx => N (f, args) (List.mem_append_left _ (List.mem_filterMap.2 (hx.elim (⟨_, ·, rfl⟩) fun h => h.elim (fun ⟨_, h⟩ => ⟨_, h, rfl⟩) fun ⟨_, h⟩ => ⟨_, h, rfl⟩)))
    · exact fun f j args hx => N (f, args) (List.mem_append_right _ (List.mem_append_left _ (List.mem_filterMap.2 ⟨_, hx, rfl⟩)))
    · intro x l f args hx y hy
      obtain ⟨q, hq⟩ := lane _ hx
      rw [(elem_sound H B hp hq).2.2 _ _ _ rfl y hy, (elem_sound H B hp hq).1]; rfl
    · exact fun x hx => N _ (List.mem_append_right _ (List.mem_append_right _ hx))
  obtain ⟨t', e', T⟩ := M _ a _ _ t (e ▸ ha) bf
  obtain ⟨c0, cs, c1⟩ := h.cells
  have junk (k) : mem.get k = 0 ∨ mem.get k = s.mem.get k ∧ k ∉ a.junk := by
    split at hm
    · rename_i d n w
      rw [Mem.get_fill (by decide) hm]
      split; · exact .inl rfl
      exact .inr ⟨rfl, fun c => ‹¬ _› (W.wide _ _ _ _ _ _ _ _ w ha k c)⟩
    · cases hm
      rcases mark_get (d := 0) k a.junk s.mem 0 (by simp) with ⟨_, -, z⟩ | ⟨z, c | c⟩
      exacts [.inl (by simpa using z), .inr ⟨z, c⟩, .inl (by rw [z, Mem.get_eq, if_neg (by omega)])]
  obtain ⟨w0, w1, w2, w3⟩ := write_cells H e (m := t'.mem) cs r c0 (List.forall₂_iff_get.2 ⟨hps.length_eq, fun i i1 i2 => by
      rw [(elem_sound H B hp ((List.forall₂_iff_get.1 hps).2 i i1 i2)).1]; exact T.lanes _ (List.getElem_mem i1)⟩) fun k hk => by
    rcases junk k with z | ⟨z, j⟩ <;> simp only [z]
    · exact .none
    · rw [T.rest k j hk]; exact c1 k
  refine ⟨t', e', w0, fun k hk => ?_, w3 ▸ h.known, w2 ▸ z3⟩
  have old := h.data k
  simp only [datum_eq, w1, w2] at hk old ⊢
  split at hk; swap; · cases hk
  rename_i k0
  rw [if_pos k0] at old ⊢
  rw [enter_get _ _ _ _ (by omega) k0] at hk ⊢
  split at hk
  · rename_i c
    have k3 : k - s.fresh < a.outs.length := hds.length_eq ▸ c.2
    have := T.outs _ _ (List.getElem?_eq_getElem k3)
    have q := (out_sound H B ((List.forall₂_iff_get.1 hds).2 _ k3 c.2)).1 hk
    simp only [List.get_eq_getElem] at q
    rw [← q, show first + (k - s.fresh) = k by omega] at this
    exact ⟨by omega, by rwa [dif_pos c]⟩
  · rw [dif_neg ‹_›, T.old k (by have := (old hk).1; dsimp only; omega)]
    exact ⟨by have := (old hk).1; omega, (old hk).2⟩

omit H B hp W e [NeZero p] in
theorem readRun_read {s : Sym} {w} {a : ℕ × ℕ} {q} (i : Mem.inside a.1 w) (w0 : 0 < w) (w1 : w ≤ 16) (r : s.readRun L O w a.1 a.2 = some q) : s.read L O (consecutive w a) = some q := by
  have g (k) (hk : k < w) := Mem.dig_near (m := s.mem) i hk
  have m0 : Nat.land (s.mem.near a.1 w) 4294967295 = s.mem.get ((consecutive w a).cells.headD 0) := by
    rw [show (consecutive w a).cells.headD 0 = a.1 + 0 by obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero w0.ne'; simp [consecutive, List.range_succ_eq_map], ← g 0 w0]
    exact Nat.and_two_pow_sub_one_eq_mod _ 32
  simp only [Sym.readRun, Sym.read, m0, Bool.cond_eq_ite, Nat.beq_eq, Bool.and_eq_true, Nat.ble_eq, marked_spec, forced_eq, forcedC, Ways.suits, Bool.if_false_right, Bool.and_true, decide_eq_true_eq] at r ⊢
  have lt := s.mem.get_lt ((consecutive w a).cells.headD 0)
  generalize s.mem.get ((consecutive w a).cells.headD 0) = m at *
  split at r <;> simp only [Option.ite_none_right_eq_some, *, if_true, if_false] at r ⊢
  · refine ⟨⟨by simpa [consecutive] using r.1.2, fun k hk => ?_⟩, r.2⟩
    have hk : k < w := by simpa [consecutive] using hk
    simpa [consecutive, ← g k hk, r.1.1] using (Mem.ones_spec (x := 1) le_rfl w).2 k hk
  · refine ⟨⟨r.1.1, r.1.2.1, r.1.2.2.1.1, by simpa [consecutive] using r.1.2.2.1.2, fun k hk => ?_⟩, r.2⟩
    have hk : k < w := by simpa [consecutive] using hk
    have : m % 16 = 0 := (Nat.and_two_pow_sub_one_eq_mod _ 4).symm.trans r.1.2.1
    simpa [consecutive, ← g k hk, r.1.2.2.2] using (Mem.from_spec (x := m) (n := w) (by omega)).2 k hk

omit H B W e [NeZero p] hp in
theorem Inv.same {s s' : Sym} {t : St I} (h : Inv D ι ρ κ O s t) (a : s'.mem.get = s.mem.get) (b : s'.env = s.env) (c : s.next ≤ s'.next) (d : s'.fresh = s.fresh)
    (k : Needed D ι ρ κ O s'.known) : Inv D ι ρ κ O s' t := by
  obtain ⟨c0, cs, c1⟩ := h.cells
  exact ⟨⟨by omega, cs, fun x => a ▸ ⟨(c1 x).1, fun z => ⟨((c1 x).2 z).1.trans_le c, ((c1 x).2 z).2⟩⟩⟩, fun x => by simpa only [Sym.datum, b, d] using h.data x, k, d ▸ h.room⟩

omit H B e [NeZero p] hp in
theorem quick_prim {s s' : Sym} {name args first q} (fr : s.fresh ≤ 65536) (hq : L.quick (fun a => classOf (s.mem.get a)) name args = some q) (n : q.near) (r : s.quick L O q = some s') :
    ∃ u, s.prim L O name args first 0 = some u ∧ s'.mem.get = u.mem.get ∧ s'.env = u.env ∧ s'.next = u.next ∧ s'.fresh = u.fresh ∧ s'.known = u.known := by
  obtain ⟨-, a1, a2, a3⟩ := W.quick _ _ _ _ first hq
  obtain ⟨op, w, ⟨z, c⟩, x, y⟩ := q
  simp only [Quick.near, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at n
  obtain ⟨⟨⟨w0, w1⟩, iz⟩, ix, iy⟩ := n
  simp only [Sym.quick] at r
  split at r; · cases r
  rename_i v hv
  simp only [Bool.cond_eq_ite, Option.ite_none_right_eq_some, Option.some.injEq, Nat.beq_eq] at r hv
  obtain ⟨room, rfl⟩ := r
  replace room : (s.room L c && (Nat.beq w (L.limbs c) && O.put s.next v)) = true := by
    simp only [forced_eq, forcedC, Ways.takes, Sym.room, Bool.cond_eq_ite, Bool.if_false_right, Bool.and_true, decide_eq_true_eq, Bool.and_eq_true] at room ⊢; tauto
  have el : s.elem L O ((if op = 1 then Elem.mul else if op = 2 then .add else .sub) (consecutive w x) (consecutive w y)) = some v := by
    split_ifs at hv ⊢ <;> obtain ⟨_, _, ha, hb, h⟩ := sig_two hv <;> simp only [Sym.elem, readRun_read ix w0 w1 ha, readRun_read iy w0 w1 hb] <;> exact h
  have g : args.all (fun x => (s.arg x).good) := List.all_eq_true.2 fun x hx => by obtain ⟨_, rfl⟩ := a1 x hx; rfl
  have k : (Quick.act ⟨op, w, (z, c), x, y⟩).asks = [] := by simp only [Act.asks, Quick.act]; split_ifs <;> rfl
  have len : (consecutive w (z, c)).cells.length = w := by simp [consecutive]
  refine ⟨{ s with mem := mark 1 (consecutive w (z, c)).cells s.mem (1024 * s.next + 16 * c), next := s.next + 1 }, ?_, funext fun b => ?_, rfl, rfl, rfl, rfl⟩
  · simp only [Sym.prim, W.opened, a3, k, a2, g]
    simp only [Quick.act, each, el, Sym.write, len, mark, enter]
    rw [show (s.fresh + 0).ble 65536 = true from Nat.ble_eq ▸ fr]
    exact congrArg (cond · _ _) room
  · simp only [Sym.room, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at room
    have f := Mem.from_spec (x := 1024 * s.next + 16 * c) (n := w) (by omega)
    have := (Mem.inside_iff.1 iz).2
    simp only [Mem.get_putNear iz f.1]
    rcases mark_get (d := 1) b (consecutive w (z, c)).cells s.mem (1024 * s.next + 16 * c) (by omega) with ⟨j, hj, e⟩ | ⟨e, n⟩ <;> rw [e]
    · have j0 := len ▸ (List.getElem?_eq_some_iff.1 hj).1
      have : z + j = b := by simpa [consecutive, j0] using hj
      rw [if_pos (by omega), f.2 _ (by omega)]; omega
    · refine if_neg fun m => n.elim (fun n => n ?_) (by omega)
      exact List.mem_map.2 ⟨b - z, List.mem_range.2 (by omega), by dsimp only; omega⟩

theorem step_sound {Φ c} (M : Meets I D Φ c) {s s' : Sym} {t : St I} (h : Inv D ι ρ κ O s t) (r : s.step L O c = some s') :
    ∃ t', step Φ t c = some t' ∧ Inv D ι ρ κ O s' t' := by
  obtain ⟨name, args, first, count⟩ := c
  have kind : Call.kind ⟨name, args, first, count⟩ = kindOf name args := rfl
  obtain ⟨c0, cs, c1⟩ := h.cells
  simp only [Sym.step] at r
  simp only [step, kind]
  split at r
  · rename_i q hq
    rw [(W.quick _ _ _ _ 0 hq).1]
    simp only [Bool.cond_eq_ite, Bool.and_eq_true, Nat.beq_eq] at r
    split at r
    · obtain ⟨rfl, n⟩ := ‹_ ∧ _›
      obtain ⟨u, r, a, b, c, d, k⟩ := quick_prim W h.room hq n r
      obtain ⟨t', x, y⟩ := prim_sound H e B hp W M h r
      exact ⟨t', x, y.same a b c.ge d (k ▸ y.known)⟩
    · exact prim_sound H e B hp W M h r
  split at r <;> rename_i k <;> simp only [k]
  · rename_i d a n
    have : s'.env = s.env ∧ s'.next = s.next ∧ s'.fresh = s.fresh ∧ s'.known = s.known ∧ ∀ b, s'.mem.get b = if d ≤ b ∧ b < d + n then s.mem.get (a + (b - d)) else s.mem.get b := by
      simp only [Bool.cond_eq_ite, Bool.and_eq_true] at r
      split at r
      · rename_i i
        cases r
        refine ⟨rfl, rfl, rfl, rfl, fun b => ?_⟩
        simp only [Mem.get_putNear i.1 (Mem.near_lt ..)]
        split; exacts [Mem.dig_near i.2 (by omega), rfl]
      · obtain ⟨m, x, rfl⟩ := Option.map_eq_some_iff.1 r
        exact ⟨rfl, rfl, rfl, rfl, Mem.get_copy x⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := this
    refine ⟨_, rfl, ⟨a2 ▸ c0, cs, fun b => ?_⟩, fun x => by simpa only [Sym.datum, a1, a3] using h.data x, a4 ▸ h.known, a3 ▸ h.room⟩
    simp only [a5, a2]; split <;> exact c1 _
  · obtain ⟨m, x, rfl⟩ := Option.map_eq_some_iff.1 r
    refine ⟨_, rfl, ⟨c0, cs, fun b => ?_⟩, h.data, h.known, h.room⟩
    simp only [Mem.get_fill le_rfl x]; split
    exacts [⟨fun _ => rfl, nofun⟩, c1 _]
  · cases r; exact ⟨_, rfl, h⟩
  · exact prim_sound H e B hp W M h r

theorem steps_sound {Φ} : ∀ {l : List Call} {s s' : Sym} {t : St I}, (∀ c ∈ l, Meets I D Φ c) → Inv D ι ρ κ O s t → l.foldlM (Sym.step L O) s = some s' →
    ∃ t', l.foldlM (step Φ) t = some t' ∧ Inv D ι ρ κ O s' t'
  | [], _, _, t, _, h, r => by cases r; exact ⟨t, rfl, h⟩
  | c :: l, s, s', t, M, h, r => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at r ⊢
    obtain ⟨u, e1, e2⟩ := r
    obtain ⟨t1, r1, h1⟩ := step_sound H e B hp W (M c List.mem_cons_self) h e1
    obtain ⟨t2, r2, h2⟩ := steps_sound (fun x h => M x (List.mem_cons_of_mem _ h)) h1 e2
    exact ⟨t2, ⟨t1, r1, r2⟩, h2⟩

/-- The conditions of the atoms along the path hold, and it returns `r`. -/
def XTree.Holds (D : Ideal) (ι : ℕ → List ℕ) (ρ : ℕ → ZMod p) (κ : ℕ → List (List ℕ)) (O : Oracle) : XTree → List (List ℕ) → Prop
  | .ret k v, r => Needed D ι ρ κ O k ∧ (v.all (·.good) → v.map (·.eval ι ρ κ) = r)
  | .fork k c a b, r => Needed D ι ρ κ O k ∧ ∃ j, (c.good → c.eval ι ρ κ = [j]) ∧ if j ≠ 0 then a.Holds D ι ρ κ O r else b.Holds D ι ρ κ O r
  | .more, _ => False

omit H B W e [NeZero p] hp in
theorem Inv.knowing {s : Sym} {t : St I} {k} (h : Inv D ι ρ κ O s t) (N : Needed D ι ρ κ O k) (n) : Inv D ι ρ κ O (s.knowing k n) t :=
  h.same rfl rfl (Nat.le_max_left ..) rfl fun f l y a b => by
    rcases Bool.or_eq_true _ _ ▸ (Nat.testBit_or s.known k y.1 ▸ b : _) with b | b; exacts [h.known f l y a b, N f l y a b]

theorem tree_sound {Φ keep r} : ∀ {T : Tree} {X : XTree} {s : Sym} {n} {t : St I}, (∀ c ∈ T.calls, Meets I D Φ c) → Sym.tree L O keep T X s = some n →
    X.Holds D ι ρ κ O r → Inv D ι ρ κ O s t → ∃ vs t', eval Φ T t = some (vs, t') ∧ t'.Kept keep ∧ List.Forall₂ t'.Has vs r
  | _, .more, _, _, _, _, _, h, _ => h.elim
  | .more, .ret .., _, _, _, _, x, _, _ | .more, .fork .., _, _, _, _, x, _, _ | .ret .., .fork .., _, _, _, _, x, _, _ | .fork .., .ret .., _, _, _, _, x, _, _ => by cases x
  | .ret calls vs, .ret k v, s, _, t, M, x, h, i => by
    simp only [Sym.tree, Option.bind_eq_some_iff, Bool.cond_eq_ite, Option.ite_none_right_eq_some, Sym.ends, Bool.and_eq_true, List.all_eq_true, Option.any_eq_true, List.isEmpty_iff] at x
    obtain ⟨u, e1, z, -⟩ := x
    obtain ⟨t', e', i'⟩ := steps_sound H e B hp W (l := calls) M (i.knowing h.1 0) e1
    refine ⟨vs, t', by simp only [eval, e', Option.map_some], fun x hx => ?_, ?_⟩
    · obtain ⟨_, g, rfl⟩ := z.1 x hx
      exact read_rep e i'.cells g
    obtain ⟨rfl, g⟩ := sames_eq z.2
    rw [← h.2 g]
    simp only [List.map_map, List.forall₂_map_right_iff, List.forall₂_same]
    intro a ha
    have := List.all_eq_true.1 g _ (List.mem_map_of_mem ha)
    cases a <;> first | exact (i'.data _ this).2 | simp [St.Has, Sym.arg, Arg.ideal, DT.eval]
  | .fork calls k a b, .fork n c y z, s, _, t, M, x, h, i => by
    simp only [Sym.tree, Option.bind_eq_some_iff, Bool.cond_eq_ite, Option.ite_none_right_eq_some] at x
    obtain ⟨u, e1, same, m, e2, e3⟩ := x
    obtain ⟨N, j, hj, h⟩ := h
    obtain ⟨t', e', i'⟩ := steps_sound H e B hp W (fun x h => M x (by simp [Tree.calls, h])) (i.knowing N 0) e1
    obtain ⟨rfl, g⟩ := DT.same_eq same
    have := I.truth_is (show I.is (t'.env k) [j] from hj g ▸ (i'.data k g).2)
    simp only [eval, e', Option.bind_some, this]
    by_cases c : j = 0
    · simpa [c] using tree_sound (fun x h => M x (by simp [Tree.calls, h])) e3 (by simpa [c] using h) (i'.knowing (fun _ _ _ _ b => by simp at b) m)
    · simpa [c] using tree_sound (fun x h => M x (by simp [Tree.calls, h])) e2 (by simpa [c] using h) i'

end NistP.GoSmall.Trace
