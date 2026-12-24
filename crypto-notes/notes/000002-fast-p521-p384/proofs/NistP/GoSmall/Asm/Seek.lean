import NistP.GoSmall.Asm.SeekFns
/-! # The checks of Check/Scan.lean give a lookup on words -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Scanner

set_option maxHeartbeats 2000000

/-- The stack pointer, the space, the table, the digits, the places of x and y, the number of digits and that of groups. -/
structure Seek where
  (sp w τ δ : W)
  (d a n G : Nat)

variable {env : Env} {p : Program} {U : Scanner} {g : Seek} {s0 : State}

namespace Seek
def room (g : Seek) : Room := ⟨g.sp, 0, 80, g.w, 12 * 1032⟩
def bare (g : Seek) : Room := ⟨0, 0, 0, g.w, 12 * 1032⟩
def pos (g : Seek) (L t h : Nat) : Nat → Nat ⊕ W
  | 0 => .inl (g.d + 4 * t) | 1 => .inl (g.a + 4 * t) | 2 => .inr (g.δ + .ofNat 64 (8 * t)) | _ => .inr (g.τ + .ofNat 64 (8 * (16 * L * h)))
/-- Among the first n elements of the two runs. -/
def Run (g : Seek) (L n i : Nat) : Prop := ∃ k, k < L ∧ ∃ j, j < n ∧ (i = 1032 * k + g.d + j ∨ i = 1032 * k + g.a + j)
def Other (g : Seek) (L : Nat) (e : Event) : Prop := e.isStore = false ∧ (Within g.τ (8 * (16 * L * g.G)) e ∨ Within g.δ (2 * g.n + 16) e)
def digit (g : Seek) (s0 : State) (j : Nat) : Nat := digitAt s0.mem g.δ j % 2 ^ 15
/-- Row c of the entry that digit j names. -/
def entry (g : Seek) (L : Nat) (s0 : State) (j c : Nat) : W := word s0.mem g.τ (g.digit s0 j / 2 / 8 * 16 * L + c * 8 + g.digit s0 j / 2 % 8)

structure Entry (env : Env) (p : Program) (U : Scanner) (g : Seek) (s : State) : Prop where
  rip : s.rip = env.sym (.code U.entry)
  sp : s.reg 4 = g.sp
  args : [1, 2, 3, 4, 5, 7, 8].map (word s.mem g.sp) = [g.w, .ofNat 64 g.d, .ofNat 64 g.a, g.δ, .ofNat 64 g.n, g.τ, .ofNat 64 (16 * U.limbs * g.G)]
  ok : g.room.Ok env p s.mem
  sizes : U.limbs ≤ 11 ∧ 0 < g.n ∧ g.n ≤ 96 ∧ 0 < g.G ∧ g.G ≤ 32 ∧ g.d + g.n + 4 ≤ 1032 ∧ g.a + g.n + 4 ≤ 1032 ∧ (g.d + g.n ≤ g.a ∨ g.a + g.n ≤ g.d)
  nowrap : g.τ.toNat + 8 * (16 * U.limbs * g.G) ≤ 2 ^ 64 ∧ g.δ.toNat + 2 * g.n + 16 ≤ 2 ^ 64
  apart : ∀ i, g.Run U.limbs g.n i → Apart g.τ (8 * (16 * U.limbs * g.G)) (g.w + .ofNat 64 (8 * i)) 8 ∧ Apart g.δ (2 * g.n) (g.w + .ofNat 64 (8 * i)) 8

/-- The first nx of the x and the first ny of the y are in place. -/
structure Upto (U : Scanner) (g : Seek) (nx ny : Nat) (s0 : State) (m : Mem) : Prop where
  rest : g.room.Changed (g.Run U.limbs g.n) s0.mem m
  x : ∀ j, j < nx → j < g.n → g.digit s0 j / 2 < 8 * g.G → ∀ k, k < U.limbs → word m g.w (1032 * k + g.d + j) = g.entry U.limbs s0 j k
  y : ∀ j, j < ny → j < g.n → g.digit s0 j / 2 < 8 * g.G → ∀ k, k < U.limbs → word m g.w (1032 * k + g.a + j) =
    if g.digit s0 j % 2 = 1 then U.bias.getD k 0 - g.entry U.limbs s0 j (U.limbs + k) else g.entry U.limbs s0 j (U.limbs + k)

structure Steady (U : Scanner) (g : Seek) (t : Nat) (s0 s : State) : Prop where
  r1 : s.reg 1 = .ofNat 64 (g.n - 4 * t)
  r2 : s.reg 2 = g.δ + .ofNat 64 (8 * t)
  r4 : s.reg 4 = g.sp
  r5 : s.reg 5 = s0.reg 5
  r6 : s.reg 6 = g.w + .ofNat 64 (8 * (g.a + 4 * t))
  r7 : s.reg 7 = g.w + .ofNat 64 (8 * (g.d + 4 * t))
  r9 : s.reg 9 = g.τ
  r10 : s.reg 10 = .ofNat 64 (16 * U.limbs * g.G)
  mx : s.reg Loc.mxcsr = s0.reg Loc.mxcsr
  eight : ∀ j, j < 4 → s.reg (Loc.v 3 j) = 8

/-- After h groups. -/
structure Found (U : Scanner) (g : Seek) (t h from' : Nat) (s0 s : State) : Prop where
  steady : Steady U g t s0 s
  mask : s.reg (Loc.k 7) = Scanner.mask (g.n - 4 * t)
  odd : ∀ j, j < 4 → 4 * t + j < g.n → (s.reg (Loc.k 1)).toNat >>> j % 2 = g.digit s0 (4 * t + j) % 2
  found : ∀ j, j < 4 → 4 * t + j < g.n → ∀ c, from' ≤ c → c < 2 * U.limbs → s.reg (Loc.v (8 + c) j) =
    if g.digit s0 (4 * t + j) / 2 < 8 * h then g.entry U.limbs s0 (4 * t + j) c else .ofNat 64 (g.digit s0 (4 * t + j) / 2)

abbrev Goes (env : Env) (p : Program) (U : Scanner) (g : Seek) (u : Nat → Loc → W) (s : State) (T : List Event) (Q : State → Prop) : Prop :=
  ∃ k s', run env k u s = some (s', T) ∧ Q s' ∧ ∀ e ∈ T, g.room.Sees env p (g.Run U.limbs (g.n + 4)) (g.Other U.limbs) e

theorem Goes.then {u s T T' Q Q'} (a : Goes env p U g u s T Q) (b : ∀ s' u, Q s' → Goes env p U g u s' T' Q') : Goes env p U g u s (T ++ T') Q' := by
  obtain ⟨k, s1, r, q, e⟩ := a
  obtain ⟨k', s2, r', q', e'⟩ := b s1 (fun i => u (i + k)) q
  exact ⟨_, s2, Abi.run_append env _ _ u _ _ _ _ _ r r', q', fun x hx => (List.mem_append.1 hx).elim (e x) (e' x)⟩

theorem run_lt (E : Entry env p U g s0) (i) (h : g.Run U.limbs g.n i) : i < g.room.size := by
  obtain ⟨k, hk, j, hj, h⟩ := h
  have := E.sizes; show i < 12 * 1032; omega

theorem Upto.ok (E : Entry env p U g s0) {a b m} (h : Upto U g a b s0 m) : g.room.Ok env p m ∧ g.bare.Ok env p m := by
  have o := h.rest.ok E.ok (run_lt E)
  refine ⟨o, fun j d e => ?_, by simp [bare], o.space, .inr (by simp [bare])⟩
  obtain ⟨a, b, c, k⟩ := o.data j d e
  exact ⟨a, b, c, List.forall_mem_cons.2 ⟨k _ (.head _), by simp [bare, Apart]⟩⟩

theorem Upto.byte (E : Entry env p U g s0) {a b m} (h : Upto U g a b s0 m) {x : W} {n o} (nw : x.toNat + n ≤ 2 ^ 64) (ho : o < n)
    (ap : ∀ i, g.Run U.limbs g.n i → Apart x n (g.w + .ofNat 64 (8 * i)) 8) : m (x + .ofNat 64 o) = s0.mem (x + .ofNat 64 o) := by
  rcases h.rest (x + .ofNat 64 o) with e | ⟨_, c, _⟩ | ⟨i, q, k, hk, e⟩
  · exact e
  · cases c
  · have := run_lt E i q; have := E.ok.space; have a := ap i q
    simp only [room] at *
    have t : (g.w + BitVec.ofNat 64 (8 * i)).toNat = g.w.toNat + 8 * i := toNat_plus (by omega)
    have := plus_inj (by omega) (by omega) e
    unfold Apart at a; omega

theorem bare_sees {near other e} (h : g.bare.Sees env p near other e) : g.room.Sees env p near other e := by
  rcases h with h | h | ⟨o, h, -⟩ | ⟨-, o, h, -⟩ | h
  exacts [.inl h, .inr (.inl h), .inl (by simp only [bare] at h; omega), .inl (by simp only [bare] at h; omega), .inr (.inr (.inr (.inr h)))]
theorem bare_changed {Q m m'} (h : g.bare.Changed Q m m') : g.room.Changed Q m m' := fun a => (h a).imp_right (Or.imp_left fun ⟨_, c, _⟩ => nomatch c)

theorem eights_at {j} (h : j < 4) : (Loc.v 3 j, Val.c 8) ∈ eights := List.mem_map.2 ⟨j, List.mem_range.2 h, rfl⟩
theorem Steady.keep {t s s'} (h : Steady U g t s0 s) (k : ∀ l ∈ 1 :: 2 :: steady ++ eights.map (·.1), s'.reg l = s.reg l) : Steady U g t s0 s' :=
  ⟨(k _ (by decide)).trans h.r1, (k _ (by decide)).trans h.r2, (k _ (by decide)).trans h.r4, (k _ (by decide)).trans h.r5, (k _ (by decide)).trans h.r6, (k _ (by decide)).trans h.r7,
    (k _ (by decide)).trans h.r9, (k _ (by decide)).trans h.r10, (k _ (by decide)).trans h.mx, fun j hj => (k _ (List.mem_append_right _ (List.mem_map_of_mem (eights_at hj)))).trans (h.eight j hj)⟩
theorem at_exit {β} {c : Contract} {x y s s' i} (P : c.Post env p β x y s s') (e : c.exit = .code i) : s'.rip = env.sym (.code i) := by have := P.rip; rwa [e] at this

variable {R : Room} {L t h : Nat}
theorem b1 : R.bases env p (g.pos L t h) (p.data.length + 1) = R.w + .ofNat 64 (8 * (g.d + 4 * t)) := Room.b_space (i := 0) rfl
theorem b2 : R.bases env p (g.pos L t h) (p.data.length + 2) = R.w + .ofNat 64 (8 * (g.a + 4 * t)) := Room.b_space (i := 1) rfl
theorem b3 : R.bases env p (g.pos L t h) (p.data.length + 3) = g.δ + .ofNat 64 (8 * t) := Room.b_other (i := 2) rfl
theorem b4 : R.bases env p (g.pos L t h) (p.data.length + 4) = g.τ + .ofNat 64 (8 * (16 * L * h)) := Room.b_other (i := 3) rfl

theorem mem_ins {l : List Place} {first e} (h : e ∈ ins l first) : ∃ i, l[i]? = some e.1 ∧ e.2 = .inp (first + i) := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  exact ⟨x.2, List.mem_zipIdx_iff_getElem?.1 hx, rfl⟩

/-- The value of a place. -/
def look (β : Nat → W) (s : State) : Place → W
  | .reg l => s.reg l
  | .cell b k => word s.mem (β b) k

theorem ins_is {β s} {l : List Place} {e more y} (h : e ∈ ins l 0) : e.2.Is env β (l.map (look β s) ++ more) y (look β s e.1) := by
  obtain ⟨i, a, b⟩ := mem_ins h
  have := (List.getElem?_eq_some_iff.1 a).1
  rw [b]; simp [Val.Is, List.getD_eq_getElem?_getD, List.getElem?_append_left, this, ← (List.getElem?_eq_some_iff.1 a).2]

theorem lanes_at (r n k j) (hk : k < n) (hj : j < 4) : (lanes r n)[4 * k + j]? = some (.reg (Loc.v (r + k) j)) := by
  simp only [lanes, List.getElem?_map, List.getElem?_range (show 4 * k + j < 4 * n by omega), Option.map_some, show (4 * k + j) / 4 = k by omega, show (4 * k + j) % 4 = j by omega]
theorem cells_at (b k j) (hk : k < U.limbs) (hj : j < 4) : (U.cells b)[4 * k + j]? = some (.cell b (1032 * k + j)) := by
  simp only [cells, List.getElem?_map, List.getElem?_range (show 4 * k + j < 4 * U.limbs by omega), Option.map_some, show (4 * k + j) / 4 = k by omega, show (4 * k + j) % 4 = j by omega]
theorem lanes_length (r n) : (lanes r n).length = 4 * n := by simp [lanes]
theorem cells_length (b) : (U.cells b).length = 4 * U.limbs := by simp [cells]
theorem getD_look {β s} {l : List Place} {i x more} (h : l[i]? = some x) : (l.map (look β s) ++ more).getD i 0 = look β s x := by
  have := (List.getElem?_eq_some_iff.1 h).1
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, this, ← (List.getElem?_eq_some_iff.1 h).2]

variable (hl : Loaded env p)
include hl

theorem first_sound (ok : U.firstOk p = true) : ∃ T, ∀ s0 u, Entry env p U g s0 →
    Goes env p U g u s0 T fun s => s.rip = env.sym (.code U.block) ∧ Steady U g 0 s0 s ∧ Upto U g 0 0 s0 s.mem := by
  obtain ⟨c, f, a1, a2, a3, a4, a5, a6, q, V⟩ := runs_sound hl rfl ok none'
  obtain ⟨T, V⟩ := piece V a3
  simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_cons, List.all_nil, and_true] at q
  obtain ⟨⟨⟨⟨⟨na, same⟩, q7, q6, q2, q1, q9, q10⟩, gv⟩, f5⟩, fm⟩ := q
  simp only [Scanner.first, Scanner.job] at a1 a2 a4 a5
  let x := [g.w, .ofNat 64 g.d, .ofNat 64 g.a, g.δ, .ofNat 64 g.n, g.τ, .ofNat 64 (16 * U.limbs * g.G)]
  refine ⟨T (g.room.bases env p (g.pos U.limbs 0 0)) (c.pub.map (x.getD · 0)), fun s0 u E => ?_⟩
  have ar := E.args
  simp only [List.map, List.cons.injEq, and_true] at ar
  obtain ⟨k, s, r, P, S⟩ := V g.room (g.pos U.limbs 0 0) x s0 u E.ok (by rw [a2]; simp [Room.Fits, room]) (by rw [a2]; simp [Room.Sep]) (a1 ▸ E.rip)
    (fun l v h => by rw [a4] at h; simp [ins] at h; obtain ⟨rfl, rfl⟩ := h; simpa [Val.Is, Room.b_low, room] using E.sp)
    (fun b k v h => by
      rw [a4] at h; simp [ins] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ <;> rw [Room.b_low] <;> simp only [Val.Is, room, ar] <;> rfl)
    (noAsserts_pre na _ _)
  have e (i : Nat) : Op.eval .shl (BitVec.ofNat 64 i) 3 0 = BitVec.ofNat 64 (8 * i) := BitVec.eq_of_toNat_eq (by
    simp [Op.eval, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
  have ptr : f.eval none' x = [g.w + .ofNat 64 (8 * g.d), g.w + .ofNat 64 (8 * g.a)] := by rw [sameFn_sound (Inlines.nil _) same, ← e, ← e]; rfl
  have H := gives_sound P.post gv nofun
  refine ⟨k, s, r, ⟨at_exit P.post a6, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => H _ (.tail _ (eights_at hj))⟩, P.mem.mono fun i ⟨r, hr, w, _⟩ => by rw [a2] at hr; simp at hr; simp [hr] at w, nofun, nofun⟩,
    fun e he => (S e he).mono (fun i ⟨r, hr, _, b, _, c, _⟩ => by rw [a2] at hr; simp at hr; simp [hr] at c; omega) fun ⟨_, r, hr, b, _, c, _⟩ => by rw [a2] at hr; simp at hr; simp [hr] at c; omega⟩
  · exact P.post.places _ q1
  · exact (P.post.places _ q2).trans (by simp [x])
  · exact (H _ (.head _)).trans (by simp [Room.b_low, room])
  · exact free_reg P.post f5
  · exact (P.post.places _ q6).trans (by rw [ptr]; rfl)
  · exact (P.post.places _ q7).trans (by rw [ptr]; rfl)
  · exact P.post.places _ q9
  · exact P.post.places _ q10
  · exact free_reg P.post fm

theorem head_sound (ht : 4 * t < g.n) (ok : U.headOk p (g.n - 4 * t) = true) (fn : U.headFnOk (min (g.n - 4 * t) 4) = true) : ∃ T, ∀ s0 s u a b, Entry env p U g s0 →
    s.rip = env.sym (.code U.block) → Steady U g t s0 s → Upto U g a b s0 s.mem → Goes env p U g u s T fun s' => s'.rip = env.sym (.code U.group) ∧ Found U g t 0 0 s0 s' ∧ Upto U g a b s0 s'.mem ∧
      s'.reg 0 = g.τ + .ofNat 64 (8 * (16 * U.limbs * 0)) ∧ s'.reg 3 = .ofNat 64 (16 * U.limbs * (g.G - 0)) ∧
      ∀ j, j < 4 → 4 * t + j < g.n → s'.reg (Loc.v 0 j) = .ofNat 64 (g.digit s0 (4 * t + j) / 2) - .ofNat 64 (8 * 0) := by
  obtain ⟨c, f, a1, a2, a3, a4, a5, a6, q, V⟩ := runs_sound hl rfl ok scanCalls
  obtain ⟨T, V⟩ := piece V a3
  simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_cons, List.all_nil, and_true, beq_iff_eq] at q
  obtain ⟨⟨⟨rfl, outs⟩, q0, q3, q7⟩, kp⟩ := q
  simp only [headFnOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at fn
  obtain ⟨⟨⟨⟨na, -⟩, odd⟩, idx⟩, cp⟩ := fn
  simp only [Scanner.head, Scanner.job] at a1 a2 a4 a5
  refine ⟨T (g.bare.bases env p (g.pos U.limbs t 0)) [], fun s0 s u a b E rip I M => ?_⟩
  have sz := E.sizes; have nw := E.nowrap
  have dn : (g.δ + BitVec.ofNat 64 (8 * t)).toNat = g.δ.toNat + 8 * t := toNat_plus (by omega)
  let x := [word s.mem (g.δ + .ofNat 64 (8 * t)) 0, word s.mem (g.δ + .ofNat 64 (8 * t)) 1, g.τ, .ofNat 64 (16 * U.limbs * g.G)]
  have pre : ∀ l v, (Place.reg l, v) ∈ c.pre → v.Is env (g.bare.bases env p (g.pos U.limbs t 0)) x [] (s.reg l) := fun l v h => by
    rw [a4] at h; simp at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [I.r1, (I.r2).trans (by simp [b3]), I.r9, I.r10]
  obtain ⟨k, s', r, P, S⟩ := V g.bare (g.pos U.limbs t 0) x s u (M.ok E).2
    (by rw [a2]; exact List.forall_mem_singleton.2 (.inr ⟨2, rfl, .inr ⟨_, rfl, rfl, by dsimp only; omega, .inr (by simp [bare])⟩⟩)) (by rw [a2]; simp [Room.Sep]) (a1 ▸ rip) pre
    (fun b k v h => by rw [a4] at h; simp at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ <;> rw [b3] <;> rfl) (noAsserts_pre na _ _)
  rw [a5] at r S
  have same : s'.mem = s.mem := funext fun z => (P.mem z).elim id fun c => c.elim (fun ⟨_, c, _⟩ => nomatch c) fun ⟨i, ⟨r, hr, w, _⟩, _⟩ => by rw [a2] at hr; simp at hr; simp [hr] at w
  have dg (j) (hj : j < 4) (lt : 4 * t + j < g.n) : (x.getD 0 0).toNat >>> (16 * j) % 2 ^ 16 = digitAt s0.mem g.δ (4 * t + j) := by
    rw [digitAt_eq, ← M.byte E (n := 2 * g.n) (by omega) (by omega) fun i h => (E.apart i h).2, ← M.byte E (n := 2 * g.n) (by omega) (by omega) fun i h => (E.apart i h).2]
    exact digit_word _ _ _ _ hj
  have out (i pl) (h : (Place.reg (Loc.k 1) :: lanes 0 1 ++ lanes 8 (2 * U.limbs))[i]? = some (.reg pl)) : s'.reg pl = (Fn.eval scanCalls _ x).getD i 0 :=
    P.post.places (.reg pl, .out i) (List.contains_iff_mem.1 (List.all_eq_true.1 outs (.reg pl, i) (List.mem_zipIdx_iff_getElem?.2 h)))
  have y0 (j) (hj : j < 4) (lt : 4 * t + j < g.n) : ((U.heads.getD (min (g.n - 4 * t) 4 - 1) default).eval scanCalls x).getD (1 + j) 0 = .ofNat 64 (g.digit s0 (4 * t + j) / 2) := by
    rw [callsOne_sound (idx j (by omega)), show scanFns.getD (6 + j) default = indexFn j by interval_cases j <;> rfl]
    exact (index_fn j _).trans (by simp only [Atom.eval, dg j hj lt]; rfl)
  refine ⟨k, s', r, ⟨at_exit P.post a6, ⟨I.keep fun l hl => kept_sound P.post pre (List.all_eq_true.1 (by simpa only [List.all_cons, Bool.and_eq_true, List.cons_append] using kp) l hl), P.post.places _ q7, fun j hj lt => ?_, fun j hj lt c _ hc => ?_⟩,
    same ▸ M, (P.post.places _ q0).trans (by simp [x]), P.post.places _ q3, fun j hj lt => ?_⟩, fun e he => bare_sees ((S e he).mono (fun i ⟨r, hr, _, b, _, c, d, _⟩ => ?_) fun ⟨st, r, hr, b, z, c, d, o, _, o2, e⟩ => ?_)⟩
  · have m4 : min (g.n - 4 * t) 4 ≤ 4 := Nat.min_le_right ..
    rw [out 0 _ rfl, callsOne_sound odd, show scanFns.getD (10 + min (g.n - 4 * t) 4) default = oddFn (min (g.n - 4 * t) 4) by generalize min (g.n - 4 * t) 4 = m at m4; interval_cases m <;> rfl]
    refine (odd_fn m4 (by omega) _).trans ?_
    have := dg j hj lt
    simp only [digit, ← this, Atom.eval]; omega
  · rw [if_neg (by omega), out (5 + (4 * c + j)) _ (by
      rw [show 5 + (4 * c + j) = (4 + (4 * c + j)) + 1 by omega, List.cons_append, List.getElem?_cons_succ, List.getElem?_append_right (by simp [lanes_length]), lanes_length]
      simpa using lanes_at 8 _ c j hc hj), ← y0 j hj lt]
    have := cp (4 * c + j) (by omega)
    rw [show (4 * c + j) % 4 = j by omega] at this
    generalize U.heads.getD _ default = f at this ⊢
    simp only [Fn.eval, List.getD_eq_getElem?_getD, List.getElem?_map, this]
  · rw [out (1 + j) _ (by
      rw [Nat.add_comm, List.cons_append, List.getElem?_cons_succ, List.getElem?_append_left (by simpa [lanes_length])]
      simpa using lanes_at 0 1 0 j Nat.one_pos hj), y0 j hj lt]; simp
  · rw [a2] at hr; simp at hr; subst hr
    obtain rfl : b = 2 := by dsimp only at c; omega
    cases d
  · rw [a2] at hr; simp at hr; subst hr
    obtain rfl : b = 2 := by dsimp only at c; omega
    cases d
    exact ⟨st, .inr ⟨8 * t + o, by dsimp only at o2; omega, by rw [e, plus]⟩⟩

theorem body_sound (hh : h < g.G) (ok : U.bodyOk p (g.G - h) = true) (fn : U.bodyFnOk = true) : ∃ T, ∀ s0 s u a b, Entry env p U g s0 →
    s.rip = env.sym (.code U.group) → Found U g t h 0 s0 s → Upto U g a b s0 s.mem → s.reg 0 = g.τ + .ofNat 64 (8 * (16 * U.limbs * h)) → s.reg 3 = .ofNat 64 (16 * U.limbs * (g.G - h)) →
    (∀ j, j < 4 → 4 * t + j < g.n → s.reg (Loc.v 0 j) = .ofNat 64 (g.digit s0 (4 * t + j) / 2) - .ofNat 64 (8 * h)) →
    Goes env p U g u s T fun s' => s'.rip = env.sym (.code (if 1 < g.G - h then U.group else U.out)) ∧ Found U g t (h + 1) 0 s0 s' ∧ Upto U g a b s0 s'.mem ∧
      s'.reg 0 = g.τ + .ofNat 64 (8 * (16 * U.limbs * (h + 1))) ∧ s'.reg 3 = .ofNat 64 (16 * U.limbs * (g.G - (h + 1))) ∧
      ∀ j, j < 4 → 4 * t + j < g.n → s'.reg (Loc.v 0 j) = .ofNat 64 (g.digit s0 (4 * t + j) / 2) - .ofNat 64 (8 * (h + 1)) := by
  obtain ⟨c, f, a1, a2, a3, a4, a5, a6, q, V⟩ := runs_sound hl rfl ok scanCalls
  obtain ⟨T, V⟩ := piece V a3
  simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_cons, List.all_nil, and_true, beq_iff_eq, List.cons_append] at q
  obtain ⟨⟨⟨rfl, outs⟩, q0, q3⟩, k1, k2, kk1, kk7, kp⟩ := q
  simp only [bodyFnOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at fn
  obtain ⟨⟨⟨na, -⟩, less⟩, pk⟩ := fn
  simp only [Scanner.body, Scanner.job] at a1 a2 a4 a5
  refine ⟨T (g.bare.bases env p (g.pos U.limbs t h)) [], fun s0 s u a b E rip I M r0 r3 y0 => ?_⟩
  have sz := E.sizes; have nw := E.nowrap
  have mul : 16 * U.limbs * h + 16 * U.limbs ≤ 16 * U.limbs * g.G := Nat.mul_le_mul_left _ hh
  let β := g.bare.bases env p (g.pos U.limbs t h)
  let l := lanes 0 1 ++ lanes 8 (2 * U.limbs) ++ (List.range (16 * U.limbs)).map (Place.cell (p.data.length + 4))
  let x := l.map (look β s) ++ []
  have pre : ∀ r v, (Place.reg r, v) ∈ c.pre → v.Is env β x [] (s.reg r) := fun r v hv => by
    rw [a4] at hv
    rcases List.mem_append.1 hv with hv | hv
    · simp [Asm.regs, eights, List.range_succ] at hv
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [r0.trans (by simp [β, b4]), r3, I.steady.eight 0 (by decide), I.steady.eight 1 (by decide), I.steady.eight 2 (by decide), I.steady.eight 3 (by decide)]
    · exact ins_is hv
  obtain ⟨k, s', r, P, S⟩ := V g.bare (g.pos U.limbs t h) x s u (M.ok E).2
    (by rw [a2]; exact List.forall_mem_singleton.2 (.inr ⟨3, rfl, .inr ⟨_, rfl, rfl, by
      have := (g.τ + BitVec.ofNat 64 (8 * (16 * U.limbs * h))).isLt
      by_cases z : U.limbs = 0
      · dsimp only; omega
      · rw [toNat_plus (by omega)]; dsimp only; omega, .inr (by simp [bare])⟩⟩)) (by rw [a2]; simp [Room.Sep]) (a1 ▸ rip) pre
    (fun b k v hv => by
      rw [a4] at hv
      exact ins_is (e := (.cell b k, v)) ((List.mem_append.1 hv).resolve_left (by simp [Asm.regs]))) (noAsserts_pre na _ _)
  rw [a5] at r S
  have same : s'.mem = s.mem := funext fun z => (P.mem z).elim id fun c => c.elim (fun ⟨_, c, _⟩ => nomatch c) fun ⟨i, ⟨r, hr, w, _⟩, _⟩ => by rw [a2] at hr; simp at hr; simp [hr] at w
  have out (i pl) (h : (lanes 0 1 ++ lanes 8 (2 * U.limbs))[i]? = some (Place.reg pl)) : s'.reg pl = (Fn.eval scanCalls _ x).getD i 0 :=
    P.post.places (.reg pl, .out i) (List.contains_iff_mem.1 (List.all_eq_true.1 outs (.reg pl, i) (List.mem_zipIdx_iff_getElem?.2 h)))
  have p0 (j) (hj : j < 4) : (lanes 0 1 ++ lanes 8 (2 * U.limbs))[j]? = some (Place.reg (Loc.v 0 j)) := by
    rw [List.getElem?_append_left (by simpa [lanes_length])]; simpa using lanes_at 0 1 0 j Nat.one_pos hj
  have p8 (c j) (hc : c < 2 * U.limbs) (hj : j < 4) : (lanes 0 1 ++ lanes 8 (2 * U.limbs))[4 + (4 * c + j)]? = some (Place.reg (Loc.v (8 + c) j)) := by
    rw [List.getElem?_append_right (by simp [lanes_length]), lanes_length]; simpa using lanes_at 8 _ c j hc hj
  have up {i z} (h : (lanes 0 1 ++ lanes 8 (2 * U.limbs))[i]? = some z) : x.getD i 0 = look β s z :=
    getD_look (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h])
  have tab (i) (hi : i < 16 * U.limbs) : x.getD (4 + 8 * U.limbs + i) 0 = word s0.mem g.τ (16 * U.limbs * h + i) := by
    rw [getD_look (x := .cell (p.data.length + 4) i) (by rw [List.getElem?_append_right (by simp [lanes_length]; omega)]; simp [lanes_length, hi, show 4 + 8 * U.limbs + i - (4 + 4 * (2 * U.limbs)) = i by omega])]
    simp only [look, β, b4, word_plus]
    exact word_congr fun j hj => M.byte E nw.1 (by omega) fun i h => (E.apart i h).1
  have small (j) : g.digit s0 j / 2 < 2 ^ 14 := by unfold digit; omega
  refine ⟨k, s', r, ⟨at_exit P.post a6, ⟨I.steady.keep fun l hl => kept_sound P.post pre (List.all_eq_true.1 (by simp only [List.all_cons, List.cons_append, k1, k2, kp, Bool.and_self]) l hl),
      (kept_sound P.post pre kk7).trans I.mask, fun j hj lt => kept_sound P.post pre kk1 ▸ I.odd j hj lt, fun j hj lt c _ hc => ?_⟩,
    same ▸ M, (P.post.places _ q0).trans (by rw [b4, plus]; congr 2; ring), (P.post.places _ q3).trans (by rw [Nat.sub_sub]), fun j hj lt => ?_⟩,
    fun e he => bare_sees ((S e he).mono (fun i ⟨r, hr, _, b, _, c, d, _⟩ => ?_) fun ⟨st, r, hr, b, z, c, d, o, _, o2, e⟩ => ?_)⟩
  · rw [out _ _ (p8 c j hc hj), callsOne_sound (pk (4 * c + j) (by omega))]
    simp only [List.map_cons, List.map_map, Atom.eval, Function.comp_def, show (4 * c + j) % 4 = j by omega, show (4 * c + j) / 4 = c by omega]
    rw [show scanFns.getD 0 default = pickFn from rfl, pick_fn, up (p0 j hj), up (p8 c j hc hj)]
    simp only [look, y0 j hj lt, I.found j hj lt c (Nat.zero_le _) hc]
    have := small (4 * t + j)
    unfold entry
    generalize g.digit s0 (4 * t + j) / 2 = e at *
    have hy : (BitVec.ofNat 64 e - BitVec.ofNat 64 (8 * h)).toNat < 8 ↔ 8 * h ≤ e ∧ e < 8 * (h + 1) := by rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    by_cases c1 : e < 8 * h
    · rw [if_neg (by omega), if_pos c1, if_pos (by omega)]
    · rw [if_neg c1]
      by_cases c2 : e < 8 * (h + 1)
      · rw [if_pos (by omega), if_pos c2, Nat.add_assoc, show (BitVec.ofNat 64 e).toNat % 8 = e % 8 by simp only [BitVec.toNat_ofNat]; omega, tab _ (by omega), show e / 8 = h by omega]
        congr 1; ring
      · rw [if_neg (by omega), if_neg c2]
  · rw [out _ _ (p0 j hj), callsOne_sound (less j hj)]
    show x.getD j 0 - 8 = _
    rw [up (p0 j hj), look, y0 j hj lt, Nat.mul_succ, BitVec.ofNat_add, BitVec.sub_sub]; rfl
  · rw [a2] at hr; simp at hr; subst hr
    obtain rfl : b = 3 := by dsimp only at c; omega
    cases d
  · rw [a2] at hr; simp at hr; subst hr
    obtain rfl : b = 3 := by dsimp only at c; omega
    cases d
    exact ⟨st, .inl ⟨8 * (16 * U.limbs * h) + o, by dsimp only at o2; omega, by rw [e, plus]⟩⟩

omit hl in
theorem window_fits (E : Entry env p U g s0) {R : Room} (sz : R.size = 12 * 1032) {i k} (e : g.pos U.limbs t 0 i = .inl k) (hk : k + 4 ≤ 1032) :
    ∀ r ∈ U.window (p.data.length + 1 + i), R.Fits p.data.length (g.pos U.limbs t 0) r := fun r hr => by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
  have := List.mem_range.1 hj; have := E.sizes.1
  exact .inr ⟨i, rfl, .inl ⟨k, e, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩⟩

omit hl in
theorem covers {nD i k w z} {rs : List Region} (e : g.pos U.limbs t 0 i = .inl k) (hr : ∀ r ∈ rs, r.base = nD ∨ r ∈ U.window (nD + 1 + i)) (c : Covers nD (g.pos U.limbs t 0) rs w z) :
    ∃ q, q < U.limbs ∧ ∃ j, j < 4 ∧ z = 1032 * q + k + j := by
  obtain ⟨r, m, -, b, k', hb, hp, l1, l2⟩ := c
  rcases hr r m with h | h
  · omega
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
    obtain rfl : b = i := by dsimp only at hb; omega
    obtain rfl : k' = k := Sum.inl.inj (hp.symm.trans e)
    exact ⟨q, List.mem_range.1 hq, z - (1032 * q + k'), by dsimp only at l1 l2; omega, by dsimp only at l1 l2; omega⟩

omit hl in
theorem no_other {nD i k} {rs : List Region} {e : Event} (h : g.pos U.limbs t 0 i = .inl k) (hr : ∀ r ∈ rs, r.base = nD ∨ r ∈ U.window (nD + 1 + i))
    (c : e.isStore = false ∧ ∃ r ∈ rs, ∃ b a, r.base = nD + 1 + b ∧ g.pos U.limbs t 0 b = .inr a ∧ ∃ o, r.lo ≤ o ∧ o + e.size ≤ r.hi ∧ e.addr = a + .ofNat 64 o) : g.Other U.limbs e := by
  obtain ⟨-, r, m, b, a, hb, hp, -⟩ := c
  rcases hr r m with x | x
  · omega
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 x
    obtain rfl : b = i := by dsimp only at hb; omega
    cases h.symm.trans hp

omit hl in
theorem in_window {b k j} (hk : k < U.limbs) (hj : j < 4) : ∃ r ∈ U.window b, r.base = b ∧ r.lo ≤ 8 * (1032 * k + j) ∧ 8 * (1032 * k + j) + 8 ≤ r.hi :=
  ⟨_, List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩, rfl, by dsimp only; omega, by dsimp only; omega⟩

theorem put_sound (ht : 4 * t < g.n) (ok : U.putOk p (min (g.n - 4 * t) 16) = true) : ∃ T, ∀ s0 s u, Entry env p U g s0 →
    s.rip = env.sym (.code U.out) → Found U g t g.G 0 s0 s → Upto U g (4 * t) (4 * t) s0 s.mem →
    Goes env p U g u s T fun s' => s'.rip = env.sym (.code U.signs) ∧ Found U g t g.G U.limbs s0 s' ∧ Upto U g (4 * t + 4) (4 * t) s0 s'.mem := by
  obtain ⟨c, f, a1, a2, a3, a4, a5, a6, q, V⟩ := runs_sound hl rfl ok none'
  obtain ⟨T, V⟩ := piece V a3
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at q
  obtain ⟨⟨na, outs⟩, kp⟩ := q
  simp only [Scanner.put, Scanner.job] at a1 a2 a4 a5
  refine ⟨T (g.bare.bases env p (g.pos U.limbs t 0)) [], fun s0 s u E rip I M => ?_⟩
  have sz := E.sizes
  let β := g.bare.bases env p (g.pos U.limbs t 0)
  let l := lanes 8 U.limbs ++ U.cells (p.data.length + 1)
  let x := l.map (look β s) ++ []
  have pre : ∀ r v, (Place.reg r, v) ∈ c.pre → v.Is env β x [] (s.reg r) := fun r v hv => by
    rw [a4] at hv
    rcases List.mem_append.1 hv with hv | hv
    · simp at hv
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(I.steady.r7).trans (by simp [β, b1, bare]), I.mask.trans (by simp [Scanner.mask])]
    · exact ins_is hv
  have rs : ∀ r ∈ c.regions, r.base = p.data.length ∨ r ∈ U.window (p.data.length + 1 + 0) := fun r hr => .inr (a2 ▸ hr)
  obtain ⟨k, s', r, P, S⟩ := V g.bare (g.pos U.limbs t 0) x s u (M.ok E).2 (a2 ▸ window_fits E rfl (i := 0) rfl (by omega))
    (fun r hr _ r' hr' i i' _ b b' ne => by
      rw [a2] at hr hr'
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hr; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hr'
      dsimp only at b b'; omega) (a1 ▸ rip) pre
    (fun b k v hv => by rw [a4] at hv; exact ins_is (e := (.cell b k, v)) ((List.mem_append.1 hv).resolve_left (by simp))) (noAsserts_pre na _ _)
  rw [a5] at r S
  have cell (k j) (hk : k < U.limbs) (hj : j < 4) : word s'.mem g.w (1032 * k + (g.d + 4 * t) + j) =
      if 4 * t + j < g.n then s.reg (Loc.v (8 + k) j) else word s.mem g.w (1032 * k + (g.d + 4 * t) + j) := by
    have := P.cell _ _ _ (outs (_, 4 * k + j) (List.mem_zipIdx_iff_getElem?.2 (cells_at _ k j hk hj))) (a2 ▸ in_window hk hj)
    simp only [b1, word_plus, Val.Is, bare, show (4 * k + j) % 4 = j by omega] at this
    rw [show 1032 * k + (g.d + 4 * t) + j = g.d + 4 * t + (1032 * k + j) by omega, this]
    by_cases lt : 4 * t + j < g.n
    · rw [if_pos lt, if_pos (by omega)]
      exact getD_look (x := .reg _) (by rw [List.getElem?_append_left (by rw [lanes_length]; omega), lanes_at 8 _ k j hk hj])
    · rw [if_neg lt, if_neg (by omega), getD_look (x := .cell _ _) (by rw [List.getElem?_append_right (by rw [lanes_length]; omega), lanes_length, Nat.add_sub_cancel_left, cells_at _ k j hk hj])]
      simp only [look, β, b1, word_plus, bare]
  have ch : g.room.Changed (fun i => ∃ k, k < U.limbs ∧ ∃ j, j < 4 ∧ 4 * t + j < g.n ∧ i = 1032 * k + (g.d + 4 * t) + j) s.mem s'.mem :=
    (bare_changed P.mem).trim fun i ci => by
      obtain ⟨k, hk, j, hj, rfl⟩ := covers (i := 0) rfl rs ci
      by_cases lt : 4 * t + j < g.n
      exacts [.inl ⟨k, hk, j, hj, lt, rfl⟩, .inr ((cell k j hk hj).trans (if_neg lt))]
  have old (i) (hi : i < 12 * 1032) := ch.word (M.ok E).1 (by rintro _ ⟨k, hk, j, hj, lt, rfl⟩; show _ < 12 * 1032; omega) (i := i) hi
  have keep (r) (h : r ∈ _) := kept_sound P.post pre (kp r h)
  refine ⟨k, s', r, ⟨at_exit P.post a6, ⟨I.steady.keep fun l hl => keep l (by simp only [List.mem_cons, List.cons_append, List.mem_append] at hl ⊢; tauto), (keep _ (by simp)).trans I.mask,
      fun j hj lt => keep (Loc.k 1) (by simp) ▸ I.odd j hj lt, fun j hj lt c h1 h2 => ?_⟩,
      M.rest.trans (ch.mono fun i ⟨k, hk, j, hj, lt, e⟩ => ⟨k, hk, 4 * t + j, lt, .inl (by omega)⟩), fun j hj lt e k hk => ?_, fun j hj lt e k hk => ?_⟩,
    fun e he => bare_sees ((S e he).mono (fun i ci => ?_) (no_other (i := 0) rfl rs))⟩
  · rw [keep _ (List.mem_append_right _ (List.mem_map.2 ⟨4 * (c - U.limbs) + j, List.mem_range.2 (by omega), by congr 1 <;> omega⟩)), I.found j hj lt c (Nat.zero_le _) h2]
  · by_cases b : j < 4 * t
    · exact (old _ (by omega) (by rintro ⟨k', _, j', _, _, e⟩; omega)).trans (M.x j b lt e k hk)
    · obtain ⟨j, rfl⟩ : ∃ i, j = 4 * t + i := ⟨j - 4 * t, by omega⟩
      rw [show 1032 * k + g.d + (4 * t + j) = 1032 * k + (g.d + 4 * t) + j by omega, cell k j hk (by omega), if_pos lt, I.found j (by omega) lt k (Nat.zero_le _) (by omega), if_pos e]
  · exact (old _ (by omega) (by rintro ⟨k', _, j', _, _, e⟩; omega)).trans (M.y j hj lt e k hk)
  · obtain ⟨k, hk, j, hj, rfl⟩ := covers (i := 0) rfl rs ci
    exact ⟨k, hk, 4 * t + j, by omega, .inl (by omega)⟩

def Exit (U : Scanner) (g : Seek) (s0 s : State) : Prop := Returned s0 s false ∧ s.reg (Loc.k 1) = 0 ∧ s.reg (Loc.k 2) = 0 ∧ Upto U g g.n g.n s0 s.mem

theorem tail_sound (ht : 4 * t < g.n) (ok : U.tailOk p (g.n - 4 * t) = true) (fn : U.tailFnOk (min (g.n - 4 * t) 4) = true) : ∃ T, ∀ s0 s u, Entry env p U g s0 →
    s.rip = env.sym (.code U.signs) → Found U g t g.G U.limbs s0 s → Upto U g (4 * t + 4) (4 * t) s0 s.mem →
    Goes env p U g u s T fun s' => if 4 < g.n - 4 * t then s'.rip = env.sym (.code U.block) ∧ Steady U g (t + 1) s0 s' ∧ Upto U g (4 * (t + 1)) (4 * (t + 1)) s0 s'.mem else Exit U g s0 s' := by
  obtain ⟨c, f, a1, a2, a3, a4, a5, a6, q, V⟩ := runs_sound hl rfl ok scanCalls
  obtain ⟨T, V⟩ := piece V a3
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, beq_iff_eq] at q
  obtain ⟨⟨⟨⟨rfl, outs⟩, kp⟩, gk⟩, last⟩ := q
  simp only [tailFnOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at fn
  obtain ⟨⟨na, nIn⟩, fn⟩ := fn
  simp only [Scanner.tail, Scanner.job] at a1 a2 a4 a5
  refine ⟨T (g.room.bases env p (g.pos U.limbs t 0)) [], fun s0 s u E rip I M => ?_⟩
  have sz := E.sizes
  let β := g.room.bases env p (g.pos U.limbs t 0)
  let l := .reg (Loc.k 1) :: lanes (8 + U.limbs) U.limbs ++ U.cells (p.data.length + 2) ++ [Place.cell p.data.length 0]
  let x := l.map (look β s) ++ []
  have pre : ∀ r v, (Place.reg r, v) ∈ c.pre → v.Is env β x [] (s.reg r) := fun r v hv => by
    rw [a4] at hv
    rcases List.mem_append.1 hv with hv | hv
    · simp [Asm.regs] at hv
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(I.steady.r4).trans (by simp [β, Room.b_low, room]), (I.steady.r7).trans (by simp [β, b1, room]),
        (I.steady.r6).trans (by simp [β, b2, room]), (I.steady.r2).trans (by simp [β, b3]), I.steady.r1, I.mask]
    · exact ins_is hv
  have rs : ∀ r ∈ c.regions, r.base = p.data.length ∨ r ∈ U.window (p.data.length + 1 + 1) := fun r hr => (List.mem_cons.1 (a2 ▸ hr)).imp_left fun e => by rw [e]
  obtain ⟨k, s', r, P, S⟩ := V g.room (g.pos U.limbs t 0) x s u (M.ok E).1
    (a2 ▸ List.forall_mem_cons.2 ⟨.inl ⟨rfl, .inr ⟨rfl, Nat.le_refl _, by simp [room]⟩⟩, window_fits E rfl (i := 1) rfl (by omega)⟩)
    (fun r hr _ r' hr' i i' _ b b' ne => by
      rcases rs r hr with h | h; · omega
      rcases rs r' hr' with h' | h'; · omega
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; obtain ⟨_, _, rfl⟩ := List.mem_map.1 h'
      dsimp only at b b'; omega) (a1 ▸ rip) pre
    (fun b k v hv => by rw [a4] at hv; exact ins_is (e := (.cell b k, v)) ((List.mem_append.1 hv).resolve_left (by simp [Asm.regs]))) (noAsserts_pre na _ _)
  rw [a5] at r S
  have xr (k j) (hk : k < U.limbs) (hj : j < 4) : x.getD (1 + (4 * k + j)) 0 = s.reg (Loc.v (8 + (U.limbs + k)) j) := getD_look (x := .reg _) (by
    unfold l
    rw [Nat.add_comm 1, List.cons_append, List.cons_append, List.getElem?_cons_succ, List.append_assoc, List.getElem?_append_left (by rw [lanes_length]; omega), lanes_at _ _ k j hk hj, Nat.add_assoc])
  have cell (k j) (hk : k < U.limbs) (hj : j < 4) : word s'.mem g.w (1032 * k + (g.a + 4 * t) + j) =
      if 4 * t + j < g.n then (if g.digit s0 (4 * t + j) % 2 = 1 then U.bias.getD k 0 - s.reg (Loc.v (8 + (U.limbs + k)) j) else s.reg (Loc.v (8 + (U.limbs + k)) j))
      else word s.mem g.w (1032 * k + (g.a + 4 * t) + j) := by
    have := P.cell _ _ _ (outs (_, 4 * k + j) (List.mem_zipIdx_iff_getElem?.2 (cells_at _ k j hk hj))) (by
      obtain ⟨r, m, e⟩ := in_window (U := U) (b := p.data.length + 2) hk hj; exact ⟨r, a2 ▸ .tail _ m, e⟩)
    simp only [b2, word_plus, Val.Is, room] at this
    rw [show 1032 * k + (g.a + 4 * t) + j = g.a + 4 * t + (1032 * k + j) by omega, this]
    have fn := fn (4 * k + j) (by omega)
    rw [show (4 * k + j) % 4 = j by omega, show (4 * k + j) / 4 = k by omega] at fn
    by_cases lt : 4 * t + j < g.n
    · rw [if_pos (by omega)] at fn
      rw [if_pos lt, callsOne_sound fn, show scanFns.getD (2 + j) default = signFn j by interval_cases j <;> rfl]
      refine (sign_fn ..).trans ?_
      simp only [Atom.eval, xr k j hk hj, show x.getD 0 0 = s.reg (Loc.k 1) from rfl, I.odd j hj lt]
    · rw [if_neg (by omega), beq_iff_eq] at fn
      rw [if_neg lt, Fn.eval, List.getD_eq_getElem?_getD, List.getElem?_map, fn, Option.map_some, Option.getD_some, Atom.eval, Fn.nodes_in _ _ _ _ (by omega),
        getD_look (x := .cell (p.data.length + 2) (1032 * k + j)) (by
          unfold l
          rw [show 1 + 4 * U.limbs + (4 * k + j) = 4 * U.limbs + (4 * k + j) + 1 by omega, List.cons_append, List.cons_append, List.getElem?_cons_succ,
            List.getElem?_append_left (by rw [List.length_append, lanes_length, cells_length]; omega), List.getElem?_append_right (by rw [lanes_length]; omega), lanes_length,
            Nat.add_sub_cancel_left, cells_at _ k j hk hj])]
      simp only [look, β, b2, word_plus, room]
  have ch : g.room.Changed (fun i => ∃ k, k < U.limbs ∧ ∃ j, j < 4 ∧ 4 * t + j < g.n ∧ i = 1032 * k + (g.a + 4 * t) + j) s.mem s'.mem :=
    P.mem.trim fun i ci => by
      obtain ⟨k, hk, j, hj, rfl⟩ := covers (i := 1) rfl rs ci
      by_cases lt : 4 * t + j < g.n
      exacts [.inl ⟨k, hk, j, hj, lt, rfl⟩, .inr ((cell k j hk hj).trans (if_neg lt))]
  have old (i) (hi : i < 12 * 1032) := ch.word (M.ok E).1 (by rintro _ ⟨k, hk, j, hj, lt, rfl⟩; show _ < 12 * 1032; omega) (i := i) hi
  have up (m) (hm : ∀ j, j < m → j < g.n → j < 4 * t + 4) : Upto U g m m s0 s'.mem := by
    refine ⟨M.rest.trans (ch.mono fun i ⟨k, hk, j, hj, lt, e⟩ => ⟨k, hk, 4 * t + j, lt, .inr (by omega)⟩), fun j hj lt e k hk => ?_, fun j hj lt e k hk => ?_⟩
    · exact (old _ (by omega) (by rintro ⟨k', _, j', _, _, e⟩; omega)).trans (M.x j (hm j hj lt) lt e k hk)
    · by_cases b : j < 4 * t
      · exact (old _ (by omega) (by rintro ⟨k', _, j', _, _, e⟩; omega)).trans (M.y j b lt e k hk)
      · have := hm j hj lt
        obtain ⟨j, rfl⟩ : ∃ i, j = 4 * t + i := ⟨j - 4 * t, by omega⟩
        rw [show 1032 * k + g.a + (4 * t + j) = 1032 * k + (g.a + 4 * t) + j by omega, cell k j hk (by omega), if_pos lt, I.found j (by omega) lt _ (by omega) (by omega), if_pos e]
  have keep (r) (h : r ∈ _) := kept_sound P.post pre (kp r h)
  have K := gives_sound P.post gk nofun
  have rp := P.post.rip
  rw [a6] at rp
  refine ⟨k, s', r, ?_, fun e he => (S e he).mono (fun i ci => ?_) (no_other (i := 1) rfl rs)⟩
  · split <;> rename_i c4
    · rw [if_pos c4, Bool.and_eq_true] at last; rw [if_pos c4] at rp
      have H := gives_sound P.post last.1 nofun
      have k2 (r) (h : r ∈ _) := kept_sound P.post pre (List.all_eq_true.1 last.2 r h)
      refine ⟨rp, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => (k2 _ (.tail _ (List.mem_map_of_mem (eights_at hj)))).trans (I.steady.eight j hj)⟩, up _ fun j h _ => by omega⟩
      · exact (H _ (.tail _ (.tail _ (.tail _ (.head _))))).trans (by rw [Nat.sub_sub]; rfl)
      · exact (H _ (.tail _ (.tail _ (.head _)))).trans (by rw [b3]; exact plus _ _ 8)
      · exact (k2 _ (by decide)).trans (I.steady.r4)
      · exact (keep _ (by decide)).trans (I.steady.r5)
      · exact (H _ (.tail _ (.head _))).trans (by rw [b2]; exact plus _ _ 32)
      · exact (H _ (.head _)).trans (by rw [b1]; exact plus _ _ 32)
      · exact (keep _ (by decide)).trans (I.steady.r9)
      · exact (keep _ (by decide)).trans (I.steady.r10)
      · exact (keep _ (by decide)).trans (I.steady.mx)
    · rw [if_neg c4] at last rp
      have H := gives_sound P.post last nofun
      refine ⟨⟨?_, ?_, (keep _ (by decide)).trans (I.steady.r5), (keep _ (by decide)).trans (I.steady.mx), fun r l hr l1 l2 => ?_⟩,
        K _ (.head _), K _ (.tail _ (.head _)), up _ fun j h _ => by omega⟩
      · rw [show s'.rip = _ from rp, getD_look (x := .cell p.data.length 0) (by
          rw [List.getElem?_append_right (by simp [lanes_length, cells_length]; omega)]; simp [lanes_length, cells_length, show 1 + 8 * U.limbs - (4 * U.limbs + 4 * U.limbs + 1) = 0 by omega]), E.sp]
        simp only [look, β, Room.b_low]
        exact M.rest.stack E.ok (run_lt E) (Nat.zero_le _) (by simp [room])
      · exact (H _ (.head _)).trans (by rw [Room.b_low, E.sp]; rfl)
      · have := H _ (.tail _ (List.mem_map.2 ⟨6 * r + (l - 2), List.mem_range.2 (by omega), rfl⟩))
        rwa [show (6 * r + (l - 2)) / 6 = r by omega, show 2 + (6 * r + (l - 2)) % 6 = l by omega] at this
  · obtain ⟨k, hk, j, hj, rfl⟩ := covers (i := 1) rfl rs ci
    exact ⟨k, hk, 4 * t + j, by omega, .inr (by omega)⟩

theorem groups_sound (fn : U.bodyFnOk = true) (ok : ∀ r, 0 < r → r ≤ g.G → U.bodyOk p r = true) : ∀ r h, 0 < r → h + r = g.G → ∃ T, ∀ s0 s u a b, Entry env p U g s0 →
    s.rip = env.sym (.code U.group) → Found U g t h 0 s0 s → Upto U g a b s0 s.mem → s.reg 0 = g.τ + .ofNat 64 (8 * (16 * U.limbs * h)) → s.reg 3 = .ofNat 64 (16 * U.limbs * (g.G - h)) →
    (∀ j, j < 4 → 4 * t + j < g.n → s.reg (Loc.v 0 j) = .ofNat 64 (g.digit s0 (4 * t + j) / 2) - .ofNat 64 (8 * h)) →
    Goes env p U g u s T fun s' => s'.rip = env.sym (.code U.out) ∧ Found U g t g.G 0 s0 s' ∧ Upto U g a b s0 s'.mem
  | r + 1, h, _, e => by
    obtain ⟨T, B⟩ := body_sound (g := g) (t := t) (h := h) hl (by omega) (ok _ (by omega) (by omega)) fn
    by_cases z : r = 0
    · refine ⟨T, fun s0 s u a b E r1 r2 r3 r4 r5 r6 => ?_⟩
      obtain ⟨k, s', x, y, w⟩ := B s0 s u a b E r1 r2 r3 r4 r5 r6
      rw [if_neg (by omega), show h + 1 = g.G by omega] at y
      exact ⟨k, s', x, ⟨y.1, y.2.1, y.2.2.1⟩, w⟩
    · obtain ⟨T', C⟩ := groups_sound fn ok r (h + 1) (by omega) (by omega)
      exact ⟨T ++ T', fun s0 s u a b E r1 r2 r3 r4 r5 r6 => (B s0 s u a b E r1 r2 r3 r4 r5 r6).then fun s' u y =>
        C s0 s' u a b E (by rw [y.1, if_pos (by omega)]) y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2⟩

theorem blocks_sound (ok : U.fnsOk p = true) (counts : ∀ x, 0 < x → x ≤ 96 → U.headOk p x = true ∧ U.tailOk p x = true) (sz : g.n ≤ 96 ∧ 0 < g.G ∧ g.G ≤ 32) :
    ∀ r t, g.n - 4 * t = r → 4 * t < g.n → ∃ T, ∀ s0 s u, Entry env p U g s0 → s.rip = env.sym (.code U.block) → Steady U g t s0 s → Upto U g (4 * t) (4 * t) s0 s.mem →
      Goes env p U g u s T (Exit U g s0) := by
  simp only [fnsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range'_1] at ok
  obtain ⟨⟨⟨⟨-, bf⟩, fns⟩, puts⟩, bodies⟩ := ok
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro t hr ht
    have m := fns (min (g.n - 4 * t) 4) (by simp only [List.mem_cons, List.not_mem_nil]; omega)
    obtain ⟨T1, A⟩ := head_sound (t := t) hl ht (counts _ (by omega) (by omega)).1 m.1
    obtain ⟨T2, B⟩ := groups_sound (t := t) hl bf (fun r a b => bodies r (by omega)) g.G 0 sz.2.1 (Nat.zero_add _)
    obtain ⟨T3, C⟩ := put_sound (t := t) hl ht (puts _ (by omega))
    obtain ⟨T4, D⟩ := tail_sound (t := t) hl ht (counts _ (by omega) (by omega)).2 m.2
    have one (s0 s u) (E : Entry env p U g s0) r1 r2 r3 := (((A s0 s u _ _ E r1 r2 r3).then fun s u y => B s0 s u _ _ E y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2).then
      fun s u y => C s0 s u E y.1 y.2.1 y.2.2).then fun s u y => D s0 s u E y.1 y.2.1 y.2.2
    by_cases c : 4 < g.n - 4 * t
    · obtain ⟨T5, F⟩ := ih (r - 4) (by omega) (t + 1) (by omega) (by omega)
      exact ⟨_, fun s0 s u E r1 r2 r3 => (one s0 s u E r1 r2 r3).then fun s u y => by rw [if_pos c] at y; exact F s0 s u E y.1 y.2.1 y.2.2⟩
    · simp only [if_neg c] at one
      exact ⟨_, one⟩

theorem sound (ok : U.fnsOk p = true) (counts : ∀ x, 0 < x → x ≤ 96 → U.headOk p x = true ∧ U.tailOk p x = true) (g : Seek) :
    ∃ T, ∀ s u, Entry env p U g s → Goes env p U g u s T (Exit U g s) := by
  by_cases sz : 0 < g.n ∧ g.n ≤ 96 ∧ 0 < g.G ∧ g.G ≤ 32
  · obtain ⟨T1, A⟩ := first_sound (g := g) hl (by simp only [fnsOk, Bool.and_eq_true] at ok; exact ok.1.1.1.1)
    obtain ⟨T2, B⟩ := blocks_sound hl ok counts sz.2 _ 0 rfl sz.1
    exact ⟨_, fun s u E => (A s u E).then fun s' u y => B s s' u E y.1 y.2.1 y.2.2⟩
  · exact ⟨[], fun s u E => absurd (by have := E.sizes; omega) sz⟩

end Seek
end NistP.GoSmall.Asm
