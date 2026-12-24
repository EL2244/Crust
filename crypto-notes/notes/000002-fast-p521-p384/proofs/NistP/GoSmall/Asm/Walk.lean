import NistP.GoSmall.Asm.Space
import NistP.GoSmall.Check.Segments
/-! # Walks through code, piece by piece -/
namespace NistP.GoSmall.Asm.Arm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

set_option maxHeartbeats 400000
variable {env : Env} {p : Program} {ι σ : Type}

/-- From P to Q, with events that follow from the public part g of the parameters. -/
def Walk (env : Env) (A : ι → σ → Event → Prop) (P Q : ι → σ → State → Prop) : Prop :=
  ∃ T : ι → List Event, ∀ g x s u, P g x s → ∃ k s', run env k u s = some (s', T g) ∧ Q g x s' ∧ ∀ e ∈ T g, A g x e

namespace Walk
variable {A : ι → σ → Event → Prop} {P Q R : ι → σ → State → Prop}
theorem stay (h : ∀ g x s, P g x s → Q g x s) : Walk env A P Q := ⟨fun _ => [], fun g x s _ k => ⟨0, s, rfl, h g x s k, nofun⟩⟩
theorem trans (a : Walk env A P Q) (b : Walk env A Q R) : Walk env A P R := by
  obtain ⟨T, a⟩ := a; obtain ⟨U, b⟩ := b
  refine ⟨fun g => T g ++ U g, fun g x s u h => ?_⟩
  obtain ⟨k, s1, r, q, e⟩ := a g x s u h
  obtain ⟨k', s2, r', q', e'⟩ := b g x s1 (fun t => u (t + k)) q
  exact ⟨_, s2, Abi.run_append env _ _ u _ _ _ _ _ r r', q', List.forall_mem_append.2 ⟨e, e'⟩⟩
theorem mono {P' Q'} (a : Walk env A P Q) (h : ∀ g x s, P' g x s → P g x s) (k : ∀ g x s, Q g x s → Q' g x s) : Walk env A P' Q' :=
  ((stay h).trans a).trans (stay k)
/-- By a public choice among walks. -/
theorem cases {κ : Type} (c : ι → κ) (h : ∀ j, Walk env A (fun g x s => c g = j ∧ P g x s) Q) : Walk env A P Q := by
  choose T h using h
  exact ⟨fun g => T (c g) g, fun g x s u k => h _ g x s u ⟨rfl, k⟩⟩
theorem never (h : ∀ g x s, ¬ P g x s) : Walk env A P Q := stay fun g x s k => absurd k (h g x s)
/-- The turns 0 to N g − 1. -/
theorem loop {I : Nat → ι → σ → State → Prop} (N : ι → Nat)
    (h : Walk env (fun (g : ι × Nat) => A g.1) (fun g x s => g.2 < N g.1 ∧ I g.2 g.1 x s) fun g => I (g.2 + 1) g.1) : Walk env A (I 0) fun g => I (N g) g := by
  obtain ⟨T, h⟩ := h
  have : ∀ n, Walk env A (fun g x s => n ≤ N g ∧ I 0 g x s) fun g => I n g := fun n => by
    induction n with
    | zero => exact stay fun _ _ _ k => k.2
    | succ n ih =>
      obtain ⟨U, ih⟩ := ih
      refine ⟨fun g => U g ++ T (g, n), fun g x s u k => ?_⟩
      obtain ⟨a, s1, r, q, e⟩ := ih g x s u ⟨by omega, k.2⟩
      obtain ⟨b, s2, r', q', e'⟩ := h (g, n) x s1 (fun t => u (t + a)) ⟨k.1, q⟩
      exact ⟨_, s2, Abi.run_append env _ _ u _ _ _ _ _ r r', q', List.forall_mem_append.2 ⟨e, e'⟩⟩
  choose U this using this
  exact ⟨fun g => U (N g) g, fun g x s u k => this _ g x s u ⟨le_rfl, k⟩⟩
end Walk

/-- The lowest word of the frame, its words and those above it that are read, the space, and the places of the moving bases. -/
structure Where where
  sp : W
  below : Nat
  stack : Nat
  w : W
  size : Nat
  o : Nat → Nat

def Where.room (z : Where) : Room := ⟨z.sp, 8 * z.below, 8 * z.stack, z.w, z.size⟩
def Where.pos (z : Where) : Nat → Nat ⊕ W
  | 0 => .inl 0 | b + 1 => .inl (z.o b)
def Where.β (env : Env) (p : Program) (z : Where) : Nat → W := z.room.bases env p z.pos
def Where.get (z : Where) (s : State) : Place → W
  | .reg l => s.reg l
  | .cell 0 k => word s.mem z.sp k
  | .cell 1 k => word s.mem z.w k
  | .cell (b + 2) k => word s.mem z.w (z.o b + k)
def Where.Is (z : Where) (env : Env) (x : List W) : Val → W → Prop
  | .c v, a => a = v
  | .ptr 0 d, a => a = z.sp + d
  | .ptr 1 d, a => a = z.w + d
  | .ptr (b + 2) d, a => a = z.w + .ofNat 64 (8 * z.o b) + d
  | .code i, a => a = env.sym (.code i)
  | .inp i, a => a = x.getD i 0
  | .any, _ => True
  | _, _ => False

namespace Seg
variable (S : Seg) (o : Nat → Nat)
/-- Plane 0 is taken to begin at word `zero`. -/
def Fits (zero size : Nat) : Prop :=
  zero + S.stride * S.limbs ≤ size ∧ (∀ r ∈ S.flats, r.2.1 ≤ zero ∧ r.1 < r.2.1) ∧ (∀ v ∈ S.wins, zero ≤ o v.b + v.lo ∧ o v.b + v.hi ≤ zero + S.stride ∧ v.lo < v.hi) ∧
    ∀ v ∈ S.wins, v.w → ∀ v' ∈ S.wins, v.b ≠ v'.b → o v.b + v.hi ≤ o v'.b + v'.lo ∨ o v'.b + v'.hi ≤ o v.b + v.lo
/-- What the run needs. -/
def Lies (size : Nat) : Prop :=
  (∀ r ∈ S.flats, r.2.1 ≤ size ∧ r.1 < r.2.1) ∧ (∀ v ∈ S.wins, v.lo < v.hi ∧ ∀ k < S.limbs, o v.b + S.stride * k + v.hi ≤ size ∧ ∀ r ∈ S.flats, r.2.1 ≤ o v.b + v.lo) ∧
    ∀ v ∈ S.wins, v.w → ∀ v' ∈ S.wins, v.b ≠ v'.b → ∀ k < S.limbs, ∀ k' < S.limbs,
      o v.b + S.stride * k + v.hi ≤ o v'.b + S.stride * k' + v'.lo ∨ o v'.b + S.stride * k' + v'.hi ≤ o v.b + S.stride * k + v.lo
def Sees (store : Bool) (i : Nat) : Prop :=
  (∃ r ∈ S.flats, (store → r.2.2) ∧ r.1 ≤ i ∧ i < r.2.1) ∨ ∃ v ∈ S.wins, (store → v.w) ∧ ∃ k < S.limbs, o v.b + S.stride * k + v.lo ≤ i ∧ i < o v.b + S.stride * k + v.hi

structure After (env : Env) (F : Calls) (z : Where) (s s' : State) : Prop where
  rip : z.Is env (S.ins.map (z.get s)) S.exit s'.rip
  outs : S.outs.map (z.get s') = ((total S.control).fn 0 (S.nums.map (z.get s))).take S.outs.length
  left : ∀ e ∈ S.left, z.Is env (S.ins.map (z.get s)) e.2 (z.get s' e.1)
  kept : ∀ l ∈ S.kept, s'.reg l = s.reg l
  pieces : ∀ x ∈ S.pieces, (S.places x.out).map (z.get s') = (List.range S.limbs).map ((F.fn x.fn (x.ins.flatMap fun e => (S.places e).map (z.get s))).getD · 0)
  ends : S.ends ≠ [] → S.ends.map (z.get s') = S.program.eval F (S.ins.map (z.get s))
  mem : z.room.Changed (S.Sees z.o true) s.mem s'.mem
  frame : S.saves = false → ∀ i < z.below, word s'.mem z.sp i = word s.mem z.sp i

def Touch (env : Env) (p : Program) (z : Where) (e : Event) : Prop := z.room.Sees env p (S.Sees z.o e.isStore) (fun _ => False) e

variable {S o}
theorem calling_eval (F : Calls) (n fn args k) (x : List W) (h : ∀ a ∈ args, a < n) :
    (calling n fn args k).eval F x = (List.range k).map ((F.fn fn (args.map (x.getD · 0))).getD · 0) := by
  have : args.map (fun a => (((List.range n).map (x.getD · 0)).toArray).getD a 0) = args.map (x.getD · 0) := List.map_congr_left fun a ha => by simp [h a ha]
  simp only [calling, Fn.eval, Fn.nodes, List.foldl_cons, List.foldl_nil, Stmt.exec, List.map_map, Function.comp_def, Atom.eval, this]
  exact List.map_congr_left fun j hj => by simp [append_list, List.mem_range.1 hj]

theorem nodes_opened (F : Calls) (f : Fn) (l x) : (opened f l).nodes F.fn x = f.nodes F.fn x := by
  have : ∀ (b : List Stmt) v, (b.filter makes).foldl (Stmt.exec F.fn) v = b.foldl (Stmt.exec F.fn) v := fun b => by
    induction b with
    | nil => intro; rfl
    | cons s r ih => intro v; cases s <;> simp [List.filter_cons, ih, Stmt.exec, makes]
  simp only [Fn.nodes, opened, this]

theorem β_0 (z : Where) : z.β env p (p.data.length + 0) = z.sp := Room.b_low
theorem β_1 (z : Where) : z.β env p (p.data.length + 1) = z.w := (Room.b_space (R := z.room) (pos := z.pos) (i := 0) (k := 0) rfl).trans (by simp [Where.room])
theorem β_2 (z : Where) (b) : z.β env p (p.data.length + (b + 2)) = z.w + .ofNat 64 (8 * z.o b) := by
  rw [show p.data.length + (b + 2) = p.data.length + 1 + (b + 1) by omega]; exact Room.b_space (R := z.room) (pos := z.pos) rfl

theorem get_moved (z : Where) (s : State) (b k) : word s.mem (z.β env p (p.data.length + b)) k = z.get s (.cell b k) := by
  match b with
  | 0 => rw [β_0]; rfl
  | 1 => rw [β_1]; rfl
  | b + 2 => rw [β_2, word_plus]; rfl

theorem ptr_moved (z : Where) (x y a b d) : (Val.ptr (p.data.length + b) d).Is env (z.β env p) x y a ↔ z.Is env x (.ptr b d) a := by
  match b with
  | 0 => rw [Val.Is, β_0]; rfl
  | 1 => rw [Val.Is, β_1]; rfl
  | b + 2 => rw [Val.Is, β_2]; rfl

theorem is_moved {z : Where} {x x' y a v} (h : z.Is env x v a) (e : ∀ i, v = .inp i → x = x') : (movedVal p.data.length v).Is env (z.β env p) x' y a := by
  cases v <;> first | exact (ptr_moved ..).2 (by rename_i b _; match b with | 0 | 1 | _ + 2 => exact h) | exact h | exact e _ rfl ▸ h | cases h
theorem moved_is {z : Where} {x y a v} (h : (movedVal p.data.length v).Is env (z.β env p) x y a) (ok : plain v) : z.Is env x v a := by
  cases v <;> first | exact (ptr_moved ..).1 h | exact h | cases ok

theorem mem_regions {nD r} : r ∈ S.regions nD ↔ (S.below ≠ 0 ∧ r = ⟨nD, 0, 8 * S.below, S.saves⟩) ∨ r = ⟨nD, 8 * S.below, 8 * (S.below + S.stack), false⟩ ∨ (∃ x ∈ S.flats, r = ⟨nD + 1, 8 * x.1, 8 * x.2.1, x.2.2⟩) ∨
    ∃ v ∈ S.wins, ∃ k < S.limbs, r = ⟨nD + 2 + v.b, 8 * (S.stride * k + v.lo), 8 * (S.stride * k + v.hi), v.w⟩ := by
  simp [regions, eq_comm (a := r)]

theorem plane_lt {a k L : Nat} (h : k < L) : a * k + a ≤ a * L := Nat.mul_succ a k ▸ Nat.mul_le_mul_left a h

theorem Fits.lies {zero size} (h : S.Fits o zero size) : S.Lies o size := by
  obtain ⟨f1, f2, f3, f4⟩ := h
  refine ⟨fun r hr => by have := f2 r hr; omega, fun v hv => ⟨(f3 v hv).2.2, fun k hk => ?_⟩, fun v hv w v' hv' ne j hj j' hj' => ?_⟩
  · have := f3 v hv; have := plane_lt (a := S.stride) hk
    exact ⟨by omega, fun r hr => by have := f2 r hr; omega⟩
  · have := f3 v hv; have := f3 v' hv'; have := f4 v hv w v' hv' ne
    rcases Nat.lt_trichotomy j j' with h | rfl | h
    · have := plane_lt (a := S.stride) h; omega
    · omega
    · have := plane_lt (a := S.stride) h; omega

theorem run_ok (hl : Loaded env p) {table} (h : S.ok p table = true) {F : Calls} (hF : Inlines F table) :
    ∃ T : (Nat → W) → List W → List Event, ∀ (z : Where) s u, z.room.Ok env p s.mem → z.sp.toNat % 16 = 0 → S.below = z.below ∧ S.stack ≤ z.stack → S.Lies z.o z.size → s.rip = env.sym (.code S.entry) →
      (∀ e ∈ S.given, z.Is env [] e.2 (z.get s e.1)) → (∀ a ∈ ((total S.control).fn 0 (S.nums.map (z.get s))).drop S.outs.length, a ≠ 0) →
      ∃ k s', run env k u s = some (s', T (z.β env p) (S.nums.map (z.get s))) ∧ S.After env F z s s' ∧ ∀ e ∈ T (z.β env p) (S.nums.map (z.get s)), S.Touch env p z e := by
  simp only [ok, Bool.and_eq_true] at h
  obtain ⟨⟨pe, pl, pg⟩, h⟩ := h
  obtain ⟨c, f, c1, c2, c3, c4, c5, c6, q, V⟩ := runs_sound hl rfl h F
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.contains_iff_mem] at q pl pg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, -⟩, q6⟩, q7⟩, q8, q9⟩, q11⟩, q10⟩ := q
  obtain ⟨T, V⟩ := aligned_piece V
  refine ⟨T, fun z s u ok al st ⟨f2, f3, f4⟩ rip giv asr => ?_⟩
  simp only [job] at c1 c2 c3 c4 c5
  let x := S.ins.map (z.get s)
  have na (l) : noAsserts (opened f l) = true := List.all_eq_true.2 fun a ha => by
    have b := List.mem_filter.1 ha; have := q4 a b.1
    cases a
    exacts [rfl, rfl, rfl, absurd this (by simp [noCall]), absurd b.2 (by simp [makes])]
  have ev (G : Calls) (l) : (opened f l).eval G x = l.map (·.eval (f.nodes F.fn x)) := by rw [noAsserts_eval (na l) G F, Fn.eval, nodes_opened]; rfl
  have lt : S.nums.length ≤ S.ins.length := by simp [ins]
  have nums : (List.range S.nums.length).map (x.getD · 0) = S.nums.map (z.get s) := List.ext_getElem (by simp) fun i a b => by
    have : i < S.nums.length := by simpa using a
    simp [x, ins, List.getD_eq_getElem?_getD, List.getElem?_append_left, this]
  have ctl := sameFn_sound (inlines_lane q8) q9 x
  rw [ev, calling_eval _ _ _ _ _ _ fun a ha => by have := List.mem_range.1 ha; omega, nums] at ctl
  have len : ((total S.control).fn 0 (S.nums.map (z.get s))).length = S.control.outs.length := List.length_map ..
  replace ctl : (f.outs.take S.outs.length ++ asserts f).map (·.eval (f.nodes F.fn x)) = (total S.control).fn 0 (S.nums.map (z.get s)) :=
    ctl.trans (List.ext_getElem (by simp [len]) fun i a b => by simp [List.getD_eq_getElem?_getD, b])
  have lo : (f.outs.take S.outs.length).length = S.outs.length := by rw [List.length_take, q7, results, List.length_append]; omega
  have pre (e) (he : e ∈ c.pre) : ∃ a v, e = (moved p.data.length a, v) ∧ v.Is env (z.β env p) x [] (z.get s a) := by
    rw [c4] at he
    rcases List.mem_append.1 he with he | he <;> obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
    · exact ⟨_, _, rfl, is_moved (giv y hy) fun i k => by have := pg y hy; rw [k] at this; cases this⟩
    · exact ⟨_, _, rfl, by have := List.mem_zipIdx_iff_getElem?.1 hy; simp [Val.Is, x, List.getD_eq_getElem?_getD, this]⟩
  obtain ⟨k, s', r, R, E⟩ := V z.room z.pos x s u ok (by rw [c3]; simp only [List.forall_mem_singleton, Room.b_low]; exact al) (fun r hr => by
      rw [c2] at hr
      rcases mem_regions.1 hr with ⟨-, rfl⟩ | rfl | ⟨a, ha, rfl⟩ | ⟨v, hv, k, hk, rfl⟩
      · exact .inl ⟨rfl, .inl (by simp only [Where.room]; omega)⟩
      · exact .inl ⟨rfl, .inr ⟨rfl, by simp only [Where.room]; omega, by simp only [Where.room]; omega⟩⟩
      · have := f2 a ha
        exact .inr ⟨0, rfl, .inl ⟨0, rfl, by simp, by simp, by dsimp only; omega, by simp only [Where.room]; omega⟩⟩
      · have := (f3 v hv).1; have := ((f3 v hv).2 k hk).1
        exact .inr ⟨v.b + 1, by dsimp only; omega, .inl ⟨_, rfl, by simp, by simp, by dsimp only; omega, by simp only [Where.room]; omega⟩⟩)
    (fun r hr w r' hr' i i' k b b' ne e => by
      rw [c2] at hr hr'
      rcases mem_regions.1 hr with ⟨-, rfl⟩ | rfl | ⟨a, ha, rfl⟩ | ⟨v, hv, j, hj, rfl⟩ <;> rcases mem_regions.1 hr' with ⟨-, rfl⟩ | rfl | ⟨a', ha', rfl⟩ | ⟨v', hv', j', hj', rfl⟩ <;> dsimp only at b b' w ⊢ <;> try omega
      · obtain rfl : i = 0 := by omega
        obtain rfl : i' = v'.b + 1 := by omega
        cases e; have := ((f3 v' hv').2 j' hj').2 a ha; simp only [Where.pos]; omega
      · obtain rfl : i' = 0 := by omega
        obtain rfl : i = v.b + 1 := by omega
        cases e; have := ((f3 v hv).2 j hj).2 a' ha'; simp only [Where.pos]; omega
      · obtain rfl : i' = v'.b + 1 := by omega
        obtain rfl : i = v.b + 1 := by omega
        cases e; have := f4 v hv w v' hv' (by omega) j hj j' hj'
        simp only [Where.pos]; omega)
    (c1 ▸ rip) (fun l v h => by obtain ⟨_ | _, _, e, k⟩ := pre _ h <;> cases e; exact k)
    (fun b k v h => by obtain ⟨_ | _, _, e, k⟩ := pre _ h <;> cases e; exact (get_moved z s _ _).symm ▸ k)
    (fun a ha => by
      cases a <;> try trivial
      · exact absurd (q4 _ ha) (by simp [noCall])
      · rename_i a
        refine asr _ ?_
        rw [← ctl, List.map_append, List.drop_left' (by rw [List.length_map, lo])]
        exact List.mem_map_of_mem (List.mem_filterMap.2 ⟨_, ha, rfl⟩))
  rw [c5, nums] at r E
  have post {a v} (h : (moved p.data.length a, v) ∈ c.post) (i : S.inside a) : v.Is env (z.β env p) x (f.eval F x) (z.get s' a) := by
    cases a with
    | reg l => exact R.post.places _ h
    | cell b k =>
      rw [← get_moved]
      refine R.cell _ _ _ h ?_
      simp only [inside, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at i
      obtain ⟨r, hr, ⟨e1, e2⟩, e3⟩ := i
      refine ⟨{ r with base := p.data.length + b }, c2 ▸ mem_regions.2 ?_, rfl, e2, e3⟩
      rcases mem_regions.1 hr with ⟨nz, rfl⟩ | rfl | ⟨a, ha, rfl⟩ | ⟨v, hv, j, hj, rfl⟩ <;> subst e1
      exacts [.inl ⟨nz, rfl⟩, .inr (.inl rfl), .inr (.inr (.inl ⟨a, ha, rfl⟩)), .inr (.inr (.inr ⟨v, hv, j, hj, by simp [Nat.add_assoc]⟩))]
  have res : S.results.map (z.get s') = f.eval F x := List.ext_getElem (by simp [Fn.eval, q7]) fun i a b => by
    have l : i < S.results.length := by simpa using a
    have := q1 (S.results[i], i) (List.mem_zipIdx_iff_getElem?.2 (by simp [l]))
    simpa [Val.Is, List.getD_eq_getElem?_getD, b] using post this.1 this.2
  have cov {st i} (h : Covers p.data.length z.pos c.regions st i) : S.Sees z.o st i := by
    obtain ⟨r, hr, w, b, k, e1, e2, e3, e4⟩ := h
    rw [c2] at hr
    rcases mem_regions.1 hr with ⟨-, rfl⟩ | rfl | ⟨a, ha, rfl⟩ | ⟨v, hv, j, hj, rfl⟩ <;> dsimp only at e1 e3 e4 w
    · omega
    · omega
    · obtain rfl : b = 0 := by omega
      cases e2; exact .inl ⟨a, ha, w, by omega, by omega⟩
    · obtain rfl : b = v.b + 1 := by omega
      cases e2; exact .inr ⟨v, hv, w, j, hj, by omega, by omega⟩
  have lp (e) : (S.places e).length = S.limbs := by cases e <;> simp [places]
  have lq : (S.pieces.flatMap (S.places ·.out)).length = S.limbs * S.pieces.length := by simp [List.length_flatMap, lp, Nat.mul_comm]
  refine ⟨k, s', r, ⟨?_, ?_, fun e he => moved_is (post (q2 e he).1 (q2 e he).2) (pl e he), fun l hl => free_reg R.post (q3 l hl), fun y hy => ?_, fun ne => ?_, R.mem.mono fun _ => cov, fun n i hi => R.stack i (by simp only [Where.room]; omega) fun r hr b w => by
      rw [c2] at hr
      rcases mem_regions.1 hr with ⟨-, rfl⟩ | rfl | ⟨a, ha, rfl⟩ | ⟨v, hv, j, hj, rfl⟩ <;> dsimp only at b w <;> first | omega | simp_all⟩, fun e he => (E e he).mono (fun _ => cov) ?_⟩
  · have := R.post.rip; rw [c6] at this
    revert pe this; cases S.exit <;> first | exact fun _ h => h | simp
  · rw [← ctl, List.map_append, List.take_left' (by rw [List.length_map, lo]), List.map_take, ← Fn.eval, ← res, results, List.map_append, List.take_left' (List.length_map ..)]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    obtain ⟨a, b⟩ := q10 (_, i) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi))
    have := sameFn_sound hF b x
    have at' {α} (g : α → El) : ∀ (l : List α) (i) (h : i < l.length), ((l.flatMap fun a => S.places (g a)).drop (S.limbs * i)).take S.limbs = S.places (g l[i]) := fun l => by
      induction l with
      | nil => nofun
      | cons a l ih =>
        rintro (_ | i) h
        · simp [List.take_left' (lp _)]
        · rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (lp _)]; exact ih i (by simpa using h)
    have idx (e) (he : e ∈ S.els) : (List.range S.limbs).map (fun k => x.getD (S.first e + k) 0) = (S.places e).map (z.get s) ∧ S.first e + S.limbs ≤ S.ins.length := by
      have l := List.idxOf_lt_length_of_mem he
      have t := at' id S.els _ l
      have ln : (S.els.flatMap S.places).length = S.limbs * S.els.length := by simp [List.length_flatMap, lp, Nat.mul_comm]
      have := plane_lt (a := S.limbs) l
      refine ⟨?_, by simp only [first, ins, List.length_append, ln]; omega⟩
      rw [List.getElem_idxOf, id] at t
      rw [← t]
      refine List.ext_getElem (by simp only [id, List.length_map, List.length_range, List.length_take, List.length_drop, ln]; omega) fun k k1 k2 => ?_
      have : k < S.limbs := by simpa using k1
      simp only [x, ins, first, id, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_append_right (by simp; omega), List.getElem?_eq_getElem (by simp only [ln, List.length_append]; omega)]
      simp only [List.length_append, Option.map_some, Option.getD_some]
      congr 2; omega
    rw [ev, call, calling_eval _ _ _ _ _ _ fun n hn => by
      obtain ⟨e, he, hn⟩ := List.mem_flatMap.1 hn
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hn
      have := (idx e (a e he)).2; have := List.mem_range.1 hk; omega, List.map_take, List.map_drop, ← Fn.eval, ← res, results, ← List.map_drop, ← List.map_take,
      ← List.drop_drop, List.drop_left, List.drop_append_of_le_length (by have := plane_lt (a := S.limbs) hi; dsimp only; omega),
      List.take_append_of_le_length (by have := plane_lt (a := S.limbs) hi; rw [List.length_drop]; dsimp only; omega), at' _ _ _ hi] at this
    rw [this, List.map_flatMap]
    rw [List.flatMap_congr fun e he => (List.map_map ..).trans (idx e (a e he)).1]
  · have := sameFn_sound hF ((Bool.or_eq_true _ _ ▸ q11).resolve_left (by simpa using ne)) x
    rwa [ev, List.map_drop, ← Fn.eval, ← res, results, ← List.map_drop, ← List.drop_drop, List.drop_left, List.drop_left' lq] at this
  · rintro ⟨-, r, -, b, a, -, e, -⟩
    cases b <;> cases e

theorem walk' (hl : Loaded env p) {table} (h : S.ok p table = true) {F : Calls} (hF : Inlines F table) (z : ι → Where) (nums : ι → List W)
    {A : ι → σ → Event → Prop} {P Q : ι → σ → State → Prop}
    (pre : ∀ g x s, P g x s → ((z g).room.Ok env p s.mem ∧ (z g).sp.toNat % 16 = 0 ∧ S.below = (z g).below ∧ S.stack ≤ (z g).stack) ∧ S.Lies (z g).o (z g).size ∧ s.rip = env.sym (.code S.entry) ∧
      (∀ e ∈ S.given, (z g).Is env [] e.2 ((z g).get s e.1)) ∧ S.nums.map ((z g).get s) = nums g ∧ (∀ a ∈ ((total S.control).fn 0 (nums g)).drop S.outs.length, a ≠ 0) ∧
      ∀ e, S.Touch env p (z g) e → A g x e)
    (post : ∀ g x s s', P g x s → S.After env F (z g) s s' → Q g x s') : Walk env A P Q := by
  obtain ⟨T, h⟩ := run_ok hl h hF
  refine ⟨fun g => T ((z g).β env p) (nums g), fun g x s u k => ?_⟩
  obtain ⟨a, b, c, d, e, f, t⟩ := pre g x s k
  obtain ⟨n, s', r, q, v⟩ := h (z g) s u a.1 a.2.1 a.2.2 b c d (e ▸ f)
  rw [e] at r v
  exact ⟨n, s', r, post g x s s' k q, fun y hy => t y (v y hy)⟩

/-- As a walk: `z` and the public inputs follow from g. -/
theorem walk (hl : Loaded env p) {table} (h : S.ok p table = true) {F : Calls} (hF : Inlines F table) (z : ι → Where) (nums : ι → List W) (zero : Nat)
    {A : ι → σ → Event → Prop} {P Q : ι → σ → State → Prop}
    (pre : ∀ g x s, P g x s → ((z g).room.Ok env p s.mem ∧ (z g).sp.toNat % 16 = 0 ∧ S.below = (z g).below ∧ S.stack ≤ (z g).stack) ∧ S.Fits (z g).o zero (z g).size ∧ s.rip = env.sym (.code S.entry) ∧
      (∀ e ∈ S.given, (z g).Is env [] e.2 ((z g).get s e.1)) ∧ S.nums.map ((z g).get s) = nums g ∧ (∀ a ∈ ((total S.control).fn 0 (nums g)).drop S.outs.length, a ≠ 0) ∧
      ∀ e, S.Touch env p (z g) e → A g x e)
    (post : ∀ g x s s', P g x s → S.After env F (z g) s s' → Q g x s') : Walk env A P Q := by
  exact walk' hl h hF z nums (fun g x s k => (pre g x s k).imp_right (And.imp_left Fits.lies)) post
end Seg

end NistP.GoSmall.Asm.Arm
