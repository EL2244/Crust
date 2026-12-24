import NistP.GoSmall.Asm.Pass
/-! # sum and move: two elements a turn -/
namespace NistP.GoSmall.Asm.Arm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word Trace Trace.Trios
set_option maxHeartbeats 400000

variable {env : Env} {p : Program} {m : ℕ} {K : Kind} {table : Trie Fn} {c : String} {width : ℕ} {range : ℕ → List (ℤ × ℤ)}

theorem Walk.comap {ι κ σ : Type} {A : ι → σ → Event → Prop} {P Q : ι → σ → State → Prop} (f : κ → ι) (h : Walk env A P Q) : Walk env (fun g => A (f g)) (fun g => P (f g)) fun g => Q (f g) :=
  let ⟨T, h⟩ := h; ⟨fun g => T (f g), fun g => h (f g)⟩

/-- The call of a unit without a frame. -/
def bare : Abi := { a64 := true }
def Shown.flat (g : Shown) (o : ℕ → ℕ) : Where := ⟨g.sp - .ofNat 64 0, 0, g.args.length + 2, g.w, 6312, o⟩

structure Leaf (env : Env) (p : Program) (g : Shown) (x : State × Task) (s : State) : Prop where
  ok : (g.flat id).room.Ok env p s.mem
  aligned : (g.sp - .ofNat 64 0).toNat % 16 = 0
  mem : (g.flat id).room.Changed (· ∈ x.2.written) x.1.mem s.mem
  regs : ∀ l ∈ Kind.all, s.reg l = x.1.reg l

theorem Leaf.next {g x s s' S F o} (h : Leaf env p g x s) (f : Seg.Fits S o 190 6312) (A : S.After env F (g.flat o) s s') (k : ∀ l ∈ Kind.all, s'.reg l = s.reg l) (w : ∀ i, S.Sees o true i → i ∈ x.2.written) : Leaf env p g x s' :=
  ⟨A.mem.ok h.ok fun _ => sees_lt (z := g.flat o) f, h.aligned, h.mem.trans (A.mem.mono w), fun l hl => (k l hl).trans (h.regs l hl)⟩
theorem seen {g : Shown} {x : State × Task} {S : Seg} {o e} (h : S.Touch env p (g.flat o) e) (n : ∀ st i, S.Sees o st i → x.2.Near i) : Seen env p bare g x e :=
  Room.Sees.touches (A := bare) (size := 6312) (Room.Sees.mono h (n _) id)

theorem mem_sides {α} {f : ℕ → α} {n t} : t ∈ ((List.range' 1 n).map f).zipIdx 1 ↔ ∃ b, 1 ≤ b ∧ b ≤ n ∧ t = (f b, b) := by
  obtain ⟨a, i⟩ := t
  simp only [List.mk_mem_zipIdx_iff_le_and_getElem?_sub, List.getElem?_map, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h, b, e, rfl⟩
    obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 e
    simp at l ⊢; exact ⟨h, by omega, by congr 1; omega⟩
  · rintro ⟨b, h, k, rfl, rfl⟩
    exact ⟨h, i, by rw [List.getElem?_range' (by omega)]; congr 1; omega, rfl⟩

def Turn (how n i : ℕ) : Prop := if how = 0 then i + 2 < n else if how = 1 then i + 2 = n else i + 1 = n
def sidesAt (P : Pass) (count d : ℕ) (src : ℕ → ℕ) : List (Option ℕ) := (List.range' 1 count).map fun b => sideOf P d (src b)
def twoPass (how : ℕ) (s : List (Option ℕ)) : Pass := ⟨if how = 2 then 1 else 2, 2, 2, 0, s⟩
def Keep (L : ℕ) (w : W) (d i top : ℕ) (m m' : Mem) : Prop := ∀ e < top, e < d ∨ d + i ≤ e → elem L m' w e = elem L m w e

section
variable (K) (turn count : ℕ) (k : W) (d n : Shown → ℕ) (src : Shown → ℕ → ℕ) (C : Shown → State × Task → Prop) (X : Shown → State × Task → State → Prop) (R : Shown → State × Task → ℕ → List W → Prop)

structure Going (env : Env) (p : Program) (g : Shown) (x : State × Task) (s : State) (i : ℕ) : Prop where
  call : C g x
  leaf : Leaf env p g x s
  keep : Keep K.limbs g.w (d g) i 678 x.1.mem s.mem
  done : ∀ j < i, R g x j (elem K.limbs s.mem g.w (d g + j))
def Ready (env : Env) (g : Shown) (x : State × Task) (s : State) (i : ℕ) : Prop :=
  s.rip = env.sym (.code turn) ∧ s.reg (A64.xLoc 0) = addr g.w (d g + i) ∧ (∀ b, 1 ≤ b → b ≤ count → s.reg (A64.xLoc b) = addr g.w (src g b + i)) ∧
    s.reg (A64.xLoc 5) = .ofNat 64 (n g - i) ∧ s.reg (A64.xLoc 6) = k ∧ X g x s

variable {K turn count k d n src C X R}
theorem twos (hl : Loaded env p) (hF : Inlines (meaning table) table) (L9 : K.limbs ≤ 9) (two : count ≤ 2) (pieces : Pass → List Piece)
    (facts : ∀ g x, C g x → x.1.reg (A64.xLoc 30) = g.lr ∧ 1 ≤ n g ∧ d g + n g ≤ 668 ∧ (∀ c, InEl K.limbs (d g + 2) (n g) c → c ∈ x.2.written) ∧
      ∀ b, 1 ≤ b → b ≤ count → src g b + n g ≤ 676 ∧ (src g b = d g ∨ Trios.apart (d g) (n g) (src g b) (n g)) ∧ ∀ c, InEl K.limbs (src g b) (n g + 4) c → x.2.Near c)
    (segs : ∀ how ≤ 2, ∀ g x i, C g x → Turn how (n g) i → (K.twoAt turn how k (sidesAt (twoPass how []) count (d g + i) (src g · + i)) pieces).Ruled (Kind.twoRule how) p table)
    (new : ∀ g x i s s' P o, C g x → i + P.r ≤ n g → P.r ≤ 2 → o 0 = 190 + (d g + i) → P.sides.length = count → X g x s →
      (∀ t ∈ P.sides.zipIdx 1, ∀ j < P.r, ((K.leaf 0 default).places (sideEl j t)).map ((g.flat o).get s) = elem K.limbs x.1.mem g.w (src g t.2 + (i + j))) →
      (∀ y ∈ pieces P, ((K.leaf 0 default).places y.out).map ((g.flat o).get s') =
        (List.range K.limbs).map (((meaning table).fn y.fn (y.ins.flatMap fun e => ((K.leaf 0 default).places e).map ((g.flat o).get s))).getD · 0)) →
      (∀ j < P.r, R g x (i + j) (((K.leaf 0 default).places (.plane 0 (2 + j))).map ((g.flat o).get s'))) ∧ X g x s') :
    Walk env (Seen env p bare) (fun g x s => Going K d C R env p g x s 0 ∧ Ready turn count k d n src X env g x s 0) fun g x s => Going K d C R env p g x s (n g) ∧ s.rip = g.lr := by
  have step (how) (hh : how ≤ 2) : Walk env (fun (g : Shown × ℕ) => Seen env p bare g.1) (fun g x s => Turn how (n g.1) g.2 ∧ Going K d C R env p g.1 x s g.2 ∧ Ready turn count k d n src X env g.1 x s g.2)
      fun g x s => Turn how (n g.1) g.2 ∧ Going K d C R env p g.1 x s (g.2 + (twoPass how []).r) ∧ if how = 0 then Ready turn count k d n src X env g.1 x s (g.2 + 2) else s.rip = g.1.lr := by
    refine Walk.cases (fun g => sidesAt (twoPass how []) count (d g.1 + g.2) (src g.1 · + g.2)) fun l => ?_
    by_cases ex : ∃ g x i, C g x ∧ Turn how (n g) i ∧ sidesAt (twoPass how []) count (d g + i) (src g · + i) = l; swap
    · exact Walk.never fun g x s h => ex ⟨_, _, _, h.2.2.1.call, h.2.1, h.1⟩
    obtain ⟨g0, x0, i0, c0, t0, e0⟩ := ex
    obtain ⟨ctl, rule, h⟩ := e0 ▸ segs how hh g0 x0 i0 c0 t0
    clear c0 t0 e0
    let y (g : Shown × ℕ) (b : ℕ) := (if b = 0 then d g.1 else src g.1 b) + g.2
    have room {g : Shown × ℕ} (t : Turn how (n g.1) g.2) : g.2 + (twoPass how l).r ≤ n g.1 ∧ 1 ≤ (twoPass how l).r ∧ (twoPass how l).r ≤ 2 ∧ ((twoPass how l).r = 1 → g.2 + 1 = n g.1) ∧
        (Kind.twoRule how).lo ≤ n g.1 - g.2 ∧ (n g.1 ≤ 680 → n g.1 - g.2 ≤ (Kind.twoRule how).hi) := by
      simp only [Turn, twoPass, Kind.twoRule] at t ⊢; split_ifs at t ⊢ <;> omega
    have mem {g : Shown × ℕ} (e : sidesAt (twoPass how []) count (d g.1 + g.2) (src g.1 · + g.2) = l) {t} : t ∈ (twoPass how l).sides.zipIdx 1 ↔ ∃ b, 1 ≤ b ∧ b ≤ count ∧ t = (sideOf (twoPass how l) (y g 0) (y g b), b) := by
      subst e; refine mem_sides.trans (exists_congr fun b => and_congr_right fun h => ?_); simp only [y, if_neg (show b ≠ 0 by omega)]; rfl
    have good {g : Shown × ℕ} {x} (e : sidesAt (twoPass how []) count (d g.1 + g.2) (src g.1 · + g.2) = l) (t : Turn how (n g.1) g.2) (cl : C g.1 x) : (twoPass how l).Good (y g) := by
      obtain ⟨-, f1, f2, -, f3⟩ := facts _ _ cl
      have := room t
      refine ⟨⟨by omega, by simp only [y, if_true]; omega, Nat.two_pos, Nat.zero_le _⟩, fun u hu => ?_⟩
      obtain ⟨b, b1, b2, rfl⟩ := (mem e).1 hu
      obtain ⟨u1, u2, -⟩ := f3 b b1 b2
      simp only [Trios.apart, Bool.or_eq_true, decide_eq_true_eq] at u2
      refine ⟨by omega, by simp only [y, if_neg (show b ≠ 0 by omega), twoPass, if_true]; omega, rfl, fun h => ?_⟩
      simp only [sideOf, ne_eq, ite_eq_left_iff, not_forall] at h
      have := h.1
      simp only [y, if_neg (show b ≠ 0 by omega), if_true, show (twoPass how l).lo = 2 from rfl, show (twoPass how l).len = 2 from rfl] at this ⊢
      omega
    have sees {g : Shown × ℕ} {x st i} (e : sidesAt (twoPass how []) count (d g.1 + g.2) (src g.1 · + g.2) = l) (t : Turn how (n g.1) g.2) (cl : C g.1 x) (v : (K.twoAt turn how k l pieces).Sees (place (y g)) st i) : i ∈ x.2.written ∨ st = false ∧ x.2.Near i := by
      obtain ⟨-, f1, f2, f0, f3⟩ := facts _ _ cl
      have := room t
      rcases (good e t cl).sees (S := K.twoAt turn how k l pieces) rfl rfl v with ⟨_, h, _⟩ | h | ⟨_, _, a, b⟩ | ⟨st, u, hu, h⟩
      · cases h
      · exact .inl (f0 _ (h.mono (by simp [y]) (by simp only [y, if_true]; omega)))
      · simp only [twoPass] at b; omega
      · obtain ⟨b, b1, b2, rfl⟩ := (mem e).1 hu
        exact .inr ⟨st, (f3 b b1 b2).2.2 _ (h.mono (by simp only [y, if_neg (show b ≠ 0 by omega)]; omega) (by simp only [y, if_neg (show b ≠ 0 by omega), twoPass]; omega))⟩
    have fits {g : Shown × ℕ} {x} (e : sidesAt (twoPass how []) count (d g.1 + g.2) (src g.1 · + g.2) = l) (t : Turn how (n g.1) g.2) (cl : C g.1 x) := (good e t cl).fits (S := { K.twoAt turn how k l pieces with control := ctl }) rfl ⟨rfl, L9⟩ nofun
    have zero (g : Shown × ℕ) (a b : ℕ) (e : b = 16 + 8 * a) : addr g.1.w (d g.1 + (g.2 + a)) = g.1.w + .ofNat 64 (8 * place (y g) 0) + .ofNat 64 b := addr_plus _ (by simp [place, y]; omega)
    have spec {g : Shown × ℕ} {x} (t : Turn how (n g.1) g.2) (cl : C g.1 x) (w : W) := Rule.spec rule (room (g := g) t).2.2.2.2.1 ((room t).2.2.2.2.2 (by have := facts _ _ cl; omega)) (x := [.ofNat 64 (n g.1 - g.2), w]) (BitVec.sub_zero _).symm
    refine h.walk hl hF (fun g => g.1.flat (place (y g))) (fun g => [.ofNat 64 (n g.1 - g.2), g.1.lr]) 190 ?_ ?_
    · rintro g x s ⟨e, t, G, rip, r0, rb, r5, r6, -⟩
      refine ⟨⟨G.leaf.ok, G.leaf.aligned, rfl, Nat.le_add_left 1 _⟩, fits e t G.call, rip, ?_, congrArg₂ ([·, ·]) r5 ((G.leaf.regs _ (.head _)).trans (facts _ _ G.call).1), (spec t G.call _).1,
        fun _ h => seen h fun _ _ v => (sees e t G.call v).elim .inl (·.2)⟩
      refine List.forall_mem_cons.2 ⟨r0.trans (zero g 0 16 rfl), List.forall_mem_cons.2 ⟨r6, fun u hu => ?_⟩⟩
      obtain ⟨u, hv, rfl⟩ := List.mem_map.1 hu
      clear hu; have hu : u ∈ (twoPass how l).sides.zipIdx 1 := hv
      have := (good e t G.call).pointer (env := env) (z := g.1.flat (place (y g))) rfl hu 0 []
      obtain ⟨b, b1, b2, rfl⟩ := (mem e).1 hu
      refine (congrArg ((g.1.flat (place (y g))).Is env [] _) ((rb b b1 b2).trans ?_)).mpr this
      simp only [minus_zero, y, if_neg (show b ≠ 0 by omega)]; rfl
    · rintro g x s s' ⟨e, t, G, rip, r0, rb, r5, r6, ex⟩ A
      have gd := good e t G.call; have f := fits e t G.call; have rm := room t
      obtain ⟨lr, f1, f2, -, f3⟩ := facts _ _ G.call
      have kp {j} (a : j < 678) (b : j < d g.1 + g.2 ∨ d g.1 + g.2 + (twoPass how l).r ≤ j) : elem K.limbs s'.mem g.1.w j = elem K.limbs s.mem g.1.w j :=
        gd.keep (z := g.1.flat (place (y g))) rfl ⟨rfl, L9⟩ rfl G.leaf.ok f A rfl (e := j) a b
      have l30 : s'.reg (A64.xLoc 30) = s.reg (A64.xLoc 30) := A.left (Arm.x 30, .inp 1) (.head _)
      obtain ⟨n1, n2⟩ := new g.1 x g.2 s s' (twoPass how l) (place (y g)) G.call rm.1 rm.2.2.1 (by simp [place, y]) (by rw [← e]; simp [twoPass, sidesAt]) ex (fun u hu j hj => by
        rw [gd.source (S := K.leaf 0 default) rfl rfl hu]
        obtain ⟨b, b1, b2, rfl⟩ := (mem e).1 hu
        obtain ⟨u1, u2, -⟩ := f3 b b1 b2
        simp only [Trios.apart, Bool.or_eq_true, decide_eq_true_eq] at u2
        simp only [y, if_neg (show b ≠ 0 by omega), Nat.add_assoc]
        exact G.keep _ (by omega) (by omega)) A.pieces
      refine ⟨t, ⟨G.call, G.leaf.next f A (List.forall_mem_cons.2 ⟨l30, A.kept⟩) fun _ v => (sees e t G.call v).resolve_right (by simp), fun j a b => (kp a (by change _ ∨ d g.1 + (g.2 + (twoPass how l).r) ≤ _ at b; omega)).trans (G.keep j a (by omega)), fun j hj => ?_⟩, ?_⟩
      · by_cases q : j < g.2
        · rw [kp (j := d g.1 + j) (by omega) (by omega)]; exact G.done j q
        · have := n1 (j - g.2) (by change j < g.2 + (twoPass how l).r at hj; omega)
          rwa [places_elem (i := d g.1 + j) rfl (by simp only [Shown.flat, place, y]; simp; omega), show g.2 + (j - g.2) = j by omega] at this
      · have rp := A.rip
        split
        · subst how
          have lf (u) (hu) := A.left u (.tail _ hu)
          refine ⟨rp, (lf _ (.head _)).trans (zero g 2 32 rfl).symm, fun b b1 b2 => ?_, ?_, lf _ (.tail _ (.head _)), n2⟩
          · have hu := (mem e).2 ⟨b, b1, b2, rfl⟩
            refine (is_eq (lf _ (.tail _ (.tail _ (List.mem_map_of_mem hu)))) (gd.pointer (env := env) (z := g.1.flat (place (y g))) rfl hu (-16) []) (by dsimp only; cases sideOf .. <;> rfl)).trans ?_
            simp only [y, if_neg (show b ≠ 0 by omega), BitVec.sub_neg, addr, Shown.flat]
            exact (plus _ _ 16).trans (by congr 2)
          · have o : [s'.reg (A64.xLoc 5)] = ((total ctl).fn 0 [s.reg (A64.xLoc 5), s.reg (A64.xLoc 30)]).take 1 := A.outs
            have := (spec t G.call (s.reg (A64.xLoc 30))).2.1 nofun
            rw [← r5] at this
            rw [show s'.reg (A64.xLoc 5) = _ from (congrArg (·.getD 0 0) o).trans (take_one _), this, r5]
            exact (sub_ofNat (k := 2) (by simp only [Turn, if_true] at t; omega)).trans (by congr 1)
        · simp only [Kind.twoAt, Kind.leaf, if_neg ‹_›] at rp
          exact rp.trans ((G.leaf.regs _ (.head _)).trans lr)
  refine (Walk.loop (I := fun t g x s => Going K d C R env p g x s (2 * t) ∧ Ready turn count k d n src X env g x s (2 * t)) (fun g => (n g - 1) / 2)
    (((step 0 (by decide)).comap fun g : Shown × ℕ => (g.1, 2 * g.2)).mono (fun g x s h => ⟨by simp only [Turn, if_true]; omega, h.2⟩) fun _ _ _ h => h.2)).trans
    (Walk.cases (fun g => n g % 2) fun j => ?_)
  by_cases e : j = 0
  · refine ((step 1 (by decide)).comap fun g => (g, 2 * ((n g - 1) / 2))).mono (fun g x s h => ⟨?_, h.2⟩) fun g x s h => ⟨(show _ + 2 = n g from h.1) ▸ h.2.1, h.2.2⟩
    have := (facts _ _ h.2.1.call).2.1; simp [Turn]; omega
  · refine ((step 2 (by decide)).comap fun g => (g, 2 * ((n g - 1) / 2))).mono (fun g x s h => ⟨?_, h.2⟩) fun g x s h => ⟨(show _ + 1 = n g from h.1) ▸ h.2.1, h.2.2⟩
    have := (facts _ _ h.2.1.call).2.1; simp [Turn]; omega
end

theorem leaf_head (hl : Loaded env p) (hF : Inlines (meaning table) table) {q exit n k outs unit} {V : Vector} (h : (K.leafHead q exit n k outs).Passes p table) (L9 : K.limbs ≤ 9) (sz : V.size = 6312)
    (P : Shown → State × Task → Prop) (len : ∀ g x, P g x → g.args.length = n ∧ .ofNat 64 (g.args.getD (n - 1) 0) = k ∧ 0 < n) (same : (Kind.pointers n (n - 2) false).outs.length = outs.length) :
    Walk env (Seen env p bare) (fun g x s => P g x ∧ s = x.1 ∧ Called env p bare V unit (q.headD 0) g x) fun g x s => (P g x ∧ Called env p bare V unit (q.headD 0) g x) ∧ Leaf env p g x s ∧
      s.rip = env.sym (.code exit) ∧ outs.map (fun r => s.reg (A64.xLoc r)) = (total (Kind.pointers n (n - 2) false)).fn 0 ((g.w :: g.args.map (.ofNat 64)).take n) ∧ s.reg (A64.xLoc 6) = k ∧
      ∀ e < 680, elem K.limbs s.mem g.w e = elem K.limbs x.1.mem g.w e := by
  have f : (K.leafHead q exit n k outs).Fits id 190 6312 := ⟨by show 190 + 680 * K.limbs ≤ _; omega, nofun, nofun, nofun⟩
  have no (st i) : ¬ (K.leafHead q exit n k outs).Sees id st i := by rintro (⟨_, h, _⟩ | ⟨_, h, _⟩) <;> cases h
  have arg {g x} (C : Called env p bare V unit (q.headD 0) g x) (i) (hi : i < g.args.length + 1) : word x.1.mem (g.sp - .ofNat 64 0) (i + 1) = (g.w :: g.args.map (.ofNat 64)).getD i 0 := by
    have := C.entry.given
    simp only [List.length_map, bare, Abi.sp, if_true, C.sp] at this
    rw [← this, getD_range_map _ _ _ _ hi]; simp
  have nums {g x} (a : P g x) (C : Called env p bare V unit (q.headD 0) g x) : (K.leafHead q exit n k outs).nums.map ((g.flat id).get x.1) = (g.w :: g.args.map (.ofNat 64)).take n := by
    have l := (len g x a).1
    refine List.ext_getElem (by simp [Kind.leafHead, l]) fun i h1 h2 => ?_
    have : i < n := by simpa [Kind.leafHead] using h1
    simp only [Kind.leafHead, List.getElem_map, List.getElem_range, List.getElem_take, Where.get, Shown.flat, Nat.add_comm 1, arg C i (by omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]; rfl
  have ok {g x} (C : Called env p bare V unit (q.headD 0) g x) : (g.flat id).room.Ok env p x.1.mem := by
    have := C.entry.ok.1
    simp only [bare, Abi.sp, if_true, C.sp, List.length_map, sz] at this
    exact this
  have al {g x} (C : Called env p bare V unit (q.headD 0) g x) : (g.sp - .ofNat 64 0).toNat % 16 = 0 := by simpa [bare, Abi.sp, C.sp] using C.entry.aligned.1 rfl
  have ln (l) : ((total (Kind.pointers n (n - 2) false)).fn 0 l).length = outs.length := (List.length_map ..).trans same
  refine h.walk hl hF (fun g => g.flat id) (fun g => (g.w :: g.args.map (.ofNat 64)).take n) 190 ?_ ?_
  · rintro g x _ ⟨a, rfl, C⟩
    obtain ⟨l, e, n0⟩ := len g x a
    refine ⟨⟨ok C, al C, rfl, l ▸ le_rfl⟩, f, C.entry.rip, ?_, nums a C, ?_, fun e h => seen h fun _ _ c => (no _ _ c).elim⟩
    · refine List.forall_mem_cons.2 ⟨C.sp.trans (by simp [Shown.flat]), List.forall_mem_singleton.2 ((arg C n (by omega)).trans ?_)⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
      rw [← e, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      show (Option.map _ g.args[n]?).getD 0 = BitVec.ofNat 64 (g.args[n]?.getD 0)
      cases g.args[n]? <;> rfl
    · show ∀ a ∈ List.drop (outs.map Arm.x).length _, _
      rw [List.drop_of_length_le (by exact (ln _).trans_le (by simp))]; nofun
  · rintro g x _ s ⟨a, rfl, C⟩ A
    have o := A.outs
    rw [nums a C, List.take_of_length_le (by exact (ln _).trans_le (by simp [Kind.leafHead]))] at o
    refine ⟨⟨a, C⟩, ⟨A.mem.ok (ok C) fun _ c => (no _ _ c).elim, al C, A.mem.mono fun _ c => (no _ _ c).elim, ?_⟩, A.rip, .trans (by simp [Kind.leafHead, Arm.x, Where.get]) o, A.left _ (.tail _ (.head _)),
      fun e he => elem_keep (z := g.flat id) (ok C) f A rfl L9 he fun _ _ => no _ _⟩
    exact List.forall_mem_cons.2 ⟨A.kept _ (.head _), List.forall_mem_cons.2 ⟨(A.left _ (.head _)).trans (C.sp.trans (by simp [Shown.flat])).symm, fun l hl => A.kept l (.tail _ hl)⟩⟩

theorem Leaf.back {g x s V unit entry} (h : Leaf env p g x s) (C : Called env p bare V unit entry g x) (r : s.rip = g.lr) (sz : V.size = 6312) :
    bare.Back x.1 s ∧ (bare.room V.size g.w g.sp g.args.length).Changed (· ∈ x.2.written) x.1.mem s.mem :=
  ⟨⟨r.trans C.lr.symm, fun l hl => h.regs l (by revert l; decide)⟩, sz ▸ h.mem⟩

theorem sides_mem {how count d src l} (near : List (Option ℕ)) (h : ∀ b, 1 ≤ b → b ≤ count → sideOf (twoPass how l) d (src b) ∈ near) : ∀ s ∈ sidesAt (twoPass how l) count d src, s ∈ near := fun s hs => by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hs
  have := List.mem_range'_1.1 hb
  exact h b this.1 (by omega)
theorem close_mem {how n i d a} (hh : how ≤ 2) (t : Turn how n i) (h : a = d ∨ Trios.apart d n a n) : sideOf (twoPass how []) (d + i) (a + i) ∈ (if a = d then [some 2] else if how = 2 then [none, some 1] else [none]) := by
  simp only [Trios.apart, Bool.or_eq_true, decide_eq_true_eq, Turn, sideOf, twoPass] at *
  split_ifs at * <;> simp <;> omega

theorem el_cls (L i c) : (el L i c).cls = c := rfl

theorem sum_ok (hl : Loaded env p) (lanes : Lanes K table) (V0 : K.vector = vector c K.limbs width range) (L9 : K.limbs ≤ 9) (h : K.Sums p table) : Performs env p ("Lgo_sum" ++ K.name) bare K.vector K.prime "sum" := by
  obtain ⟨q, lab, h⟩ := h
  have maps := lanes.maps
  rw [V0] at maps ⊢
  set V := vector c K.limbs width range with hV
  let a (i : ℕ) (g : Shown) := g.args.getD i 0
  let C := Called env p bare V "sum" (q.headD 0)
  have task {g x} (k : C g x) : g.args = [a 0 g, a 1 g, a 2 g, a 3 g, a 4 g] ∧ sum K.limbs (a 0 g) (a 1 g) (a 2 g) (a 3 g) (a 4 g) = some x.2 := by
    have := k.task
    obtain ⟨_, _, _, l⟩ := g
    rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ <;> first | exact ⟨rfl, this⟩ | cases this
  refine performs_of rfl lab (Walk.cases (fun g => decide (a 4 g ≠ 0)) fun minus => ?_)
  let D (g : Shown) (x : State × Task) := (decide (a 4 g ≠ 0) = minus ∧ C g x) ∧ C g x
  let R (g : Shown) (x : State × Task) (j : ℕ) (y : List W) := ∀ u v, V.Holds K.prime 16 (elem K.limbs x.1.mem g.w (a 1 g + j)) u → V.Holds K.prime 16 (elem K.limbs x.1.mem g.w (a 2 g + j)) v →
    V.Holds K.prime 17 y (if minus then u - v else u + v)
  have cond {g x} (k : C g x) := Option.ite_none_right_eq_some.1 (task k).2
  refine ((leaf_head hl lanes.inlines (h minus).1 L9 rfl (fun g x => decide (a 4 g ≠ 0) = minus ∧ C g x) (fun g x k => ?_) rfl).mono (fun g x s k => ⟨⟨k.1, k.2.2⟩, k.2⟩) ?_).trans
    ((twos (turn := Kind.lab q 0) (count := 2) (k := Kind.sign minus) (d := a 0) (n := a 3) (src := fun g b => a b g) (C := D) (X := fun _ _ _ => True) (R := R) hl lanes.inlines L9 le_rfl
      (fun P => (List.range P.r).map fun j => ⟨8 + 2 * minus.toNat + j, P.ins j, .plane 0 (2 + j)⟩) ?_ ?_ ?_).mono (fun _ _ _ k => k) ?_)
  · refine ⟨by rw [(task k.2).1]; rfl, ?_, by decide⟩
    obtain ⟨rfl, k⟩ := k
    rcases (cond k).1.2.2.2.2.2.2 with e | e <;> simp only [show g.args.getD (5 - 1) 0 = a 4 g from rfl, e] <;> rfl
  · rintro g x s ⟨k, l, rip, o, r6, e⟩
    rw [(task k.2).1] at o
    have o : [s.reg (A64.xLoc 0), s.reg (A64.xLoc 1), s.reg (A64.xLoc 2), s.reg (A64.xLoc 5)] = [g.w + 1536 + Op.eval .shl (.ofNat 64 (a 0 g)) 3 0, g.w + 1536 + Op.eval .shl (.ofNat 64 (a 1 g)) 3 0, g.w + 1536 + Op.eval .shl (.ofNat 64 (a 2 g)) 3 0, .ofNat 64 (a 3 g)] := o
    simp only [pointers_at, List.cons.injEq] at o
    exact ⟨⟨k, l, fun j hj _ => e j (by omega), nofun⟩, rip, o.1, fun b b1 b2 => match b, b1, b2 with | 1, _, _ => o.2.1 | 2, _, _ => o.2.2.1, o.2.2.2.1, r6, trivial⟩
  · rintro g x ⟨-, k⟩
    obtain ⟨⟨c1, c2, c3, c4, c5, c6, -⟩, e⟩ := cond k
    have e := (Option.some.inj e).symm
    refine ⟨k.lr, c1, c2, fun _ => lanes_mem (cl := fun _ => 17) (more := []) (by rw [e, List.append_nil]), fun b b1 b2 => ?_⟩
    match b, b1, b2 with
    | 1, _, _ => exact ⟨by omega, c5.imp_left Eq.symm, fun _ h => .inr (.inr ((around_mem h).imp fun _ h => ⟨e ▸ List.mem_append_left _ h.1, h.2⟩))⟩
    | 2, _, _ => exact ⟨by omega, c6.imp_left Eq.symm, fun _ h => .inr (.inr ((around_mem h).imp fun _ h => ⟨e ▸ List.mem_append_right _ h.1, h.2⟩))⟩
  · rintro how hh g x i ⟨-, k⟩ t
    obtain ⟨⟨c1, c2, c3, c4, c5, c6, -⟩, -⟩ := cond k
    have w {y} (h : a 0 g = y ∨ Trios.apart (a 0 g) (a 3 g) y (a 3 g)) : sideOf (twoPass how []) (a 0 g + i) (y + i) ∈ Kind.close how := by
      have := close_mem hh t (h.imp_left Eq.symm)
      unfold Kind.close; split_ifs at this ⊢ <;> simp at this ⊢ <;> tauto
    refine (h minus).2 (K.sumTurn q minus how [_, _], _) (List.mem_flatMap.2 ⟨how, by simp; omega, List.mem_map_of_mem (List.mem_flatMap.2 ⟨_, w c5, List.mem_map_of_mem (w c6)⟩)⟩)
  · rintro g x i s s' ⟨r, lo, ln, sp, _ | ⟨sa, _ | ⟨sb, _ | _⟩⟩⟩ o - _ r2 _ ⟨⟩ - src pc
    refine ⟨fun j hj u v hu hv => ?_, trivial⟩
    have := (maps (8 + 2 * minus.toNat + j) (by have : j < 2 := hj.trans_le r2; cases minus <;> simp [Kind.laneIds] <;> omega))
    rw [runClasses, if_neg (by omega)] at this
    have := this.two (u := (_, u)) (v := (_, v)) hu hv ((pc _ (List.mem_map_of_mem (List.mem_range.2 hj))).trans (by
      simp only [Pass.ins, List.zipIdx, List.map, List.flatMap_cons, List.flatMap_nil, src (sa, 1) (.head _) j hj, src (sb, 1 + 1) (.tail _ (.head _)) j hj]; rfl))
    have j2 : j < 2 := hj.trans_le r2
    cases minus
    · rwa [runFormula, if_neg (by simp), if_pos (by simp; omega)] at this
    · rwa [runFormula, if_neg (by simp; omega), if_neg (by simp)] at this
  · rintro g x s ⟨G, rip⟩
    obtain ⟨⟨mi, -⟩, k⟩ := G.call
    obtain ⟨b1, b2⟩ := G.leaf.back k rip rfl
    refine ⟨b1, fun known t ht ν src _ y hy => ?_, b2⟩
    rw [(task k).1] at ht
    obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 (show sum K.limbs (a 0 g) (a 1 g) (a 2 g) (a 3 g) (a 4 g) = some t from ht)
    cases e
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    have s1 (e) (he) := src e (List.mem_flatMap.2 ⟨_, hy, he⟩)
    have := G.done j (List.mem_range.1 hj) _ _ (elem_el .. ▸ s1 (el K.limbs (a 1 g + j) 16) (by dsimp only; split <;> simp [Elem.srcs])) (elem_el .. ▸ s1 (el K.limbs (a 2 g + j) 16) (by dsimp only; split <;> simp [Elem.srcs]))
    rw [elem_el]
    subst mi
    by_cases z : a 4 g = 0 <;> simpa [z, Elem.value, el_cls] using this

theorem move_ok (hl : Loaded env p) (lanes : Lanes K table) (V0 : K.vector = vector c K.limbs width range) (L9 : K.limbs ≤ 9) (h : K.Moves p table) : Performs env p ("Lgo_move" ++ K.name) bare K.vector K.prime "move" := by
  obtain ⟨q, lab, h, hr⟩ := h
  simp only [Kind.movePlain, List.forall_mem_cons] at h
  obtain ⟨h1, h0, ld, -⟩ := h
  rw [V0]
  set V := vector c K.limbs width range with hV
  let a (i : ℕ) (g : Shown) := g.args.getD i 0
  let C := Called env p bare V "move" (q.headD 0)
  have task {g x} (k : C g x) : g.args = [a 0 g, a 1 g, a 2 g, a 3 g] ∧ move K.limbs (fun _ => 0) (a 0 g) (a 1 g) (a 2 g) (a 3 g) = some x.2 := by
    have := k.task
    obtain ⟨_, _, _, l⟩ := g
    rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ <;> first | exact ⟨rfl, this⟩ | cases this
  have cond {g x} (k : C g x) := Option.ite_none_right_eq_some.1 (task k).2
  let R (g : Shown) (x : State × Task) (j : ℕ) (y : List W) := y = elem K.limbs x.1.mem g.w (a 1 g + j * a 3 g)
  have wr {g x} (k : C g x) (c) : InEl K.limbs (a 0 g + 2) (a 2 g) c → c ∈ x.2.written := lanes_mem (more := []) (by rw [← Option.some.inj (cond k).2, List.append_nil])
  have near {g x} (k : C g x) (c) (h : InEl K.limbs (a 1 g) (a 2 g * a 3 g + 4) c) : x.2.Near c := .inr (.inr (Option.some.inj (cond k).2 ▸ around_mem h))
  have regs {g x} {s : State} (k : C g x) (o : [0, 1, 5].map (fun r => s.reg (A64.xLoc r)) = (total (Kind.pointers 4 (4 - 2) false)).fn 0 ((g.w :: g.args.map (.ofNat 64)).take 4)) :
      s.reg (A64.xLoc 0) = addr g.w (a 0 g) ∧ s.reg (A64.xLoc 1) = addr g.w (a 1 g) ∧ s.reg (A64.xLoc 5) = .ofNat 64 (a 2 g) := by
    rw [(task k).1] at o
    have o : [s.reg (A64.xLoc 0), s.reg (A64.xLoc 1), s.reg (A64.xLoc 5)] = [g.w + 1536 + Op.eval .shl (.ofNat 64 (a 0 g)) 3 0, g.w + 1536 + Op.eval .shl (.ofNat 64 (a 1 g)) 3 0, .ofNat 64 (a 2 g)] := o
    simpa only [pointers_at, List.cons.injEq, and_true] using o
  have lp (e) (z : Where) (s) : (((K.leaf 0 default).places e).map (z.get s)).length = K.limbs := by cases e <;> simp [Seg.places, Kind.leaf]
  have fin {D : Shown → State × Task → Prop} (d : ∀ g x, D g x → C g x) (g x s) (h : Going K (a 0) D R env p g x s (a 2 g) ∧ s.rip = g.lr) : bare.Back x.1 s ∧ V.Does K.prime "move" g.args (word x.1.mem g.w) (word s.mem g.w) ∧
      (bare.room V.size g.w g.sp g.args.length).Changed (· ∈ x.2.written) x.1.mem s.mem := by
    obtain ⟨G, rip⟩ := h
    have k := d _ _ G.call
    obtain ⟨b1, b2⟩ := G.leaf.back k rip rfl
    refine ⟨b1, fun known t ht ν src _ y hy => ?_, b2⟩
    rw [(task k).1] at ht
    obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 (show move K.limbs known (a 0 g) (a 1 g) (a 2 g) (a 3 g) = some t from ht)
    cases e
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    have := src _ (List.mem_flatMap.2 ⟨_, hy, List.mem_append_left _ (.head _)⟩)
    rw [elem_el] at this ⊢
    rw [G.done j (List.mem_range.1 hj)]
    simpa [Elem.value, el_cls] using this
  refine performs_of rfl lab (Walk.cases (fun g => decide (a 3 g = 1)) fun step => ?_)
  cases step
  · let D (g : Shown) (x : State × Task) := (a 3 g = 0 ∧ C g x) ∧ C g x
    let X (g : Shown) (x : State × Task) (s : State) := ∀ j < 2, (List.range K.limbs).map (fun k => s.reg (Loc.v (0 + k) j)) = elem K.limbs x.1.mem g.w (a 1 g)
    have f {g x} (k : C g x) : (K.moveLoad q).Fits (fun _ => 192 + a 1 g) 190 6312 := by
      have := (cond k).1.2.2.1
      exact ⟨by show 190 + 680 * K.limbs ≤ _; omega, nofun, List.forall_mem_singleton.2 (by show _ ∧ _ ≤ 190 + 680 ∧ _; dsimp only; omega), List.forall_mem_singleton.2 nofun⟩
    have sees {g x st i} (k : C g x) (v : (K.moveLoad q).Sees (fun _ => 192 + a 1 g) st i) : st = false ∧ x.2.Near i := by
      rcases v with ⟨_, h, _⟩ | ⟨_, h, w, j, hj, u, v⟩
      · cases h
      · cases List.mem_singleton.1 h
        change 192 + a 1 g + 680 * j + 0 ≤ _ at u; change _ < 192 + a 1 g + 680 * j + 1 at v
        exact ⟨by simpa using w, near k _ ⟨j, hj, by omega, by omega⟩⟩
    refine ((leaf_head hl lanes.inlines h0 L9 rfl (fun g x => a 3 g = 0 ∧ C g x) (fun g x k => ⟨by rw [(task k.2).1]; rfl, congrArg _ k.1, by decide⟩) rfl).mono
      (fun g x s k => ⟨⟨by have := (cond k.2.2).1.2.2.2; have := of_decide_eq_false k.1; omega, k.2.2⟩, k.2⟩) fun _ _ _ k => k).trans (Walk.trans (ld.walk hl lanes.inlines (fun g => g.flat fun _ => 192 + a 1 g) (fun _ => []) 190 ?_ ?_)
      ((twos (turn := Kind.lab q 0) (count := 0) (k := 0) (d := a 0) (n := a 2) (src := fun g b => 0) (C := D) (X := X) (R := R) hl lanes.inlines L9 (by decide)
      (fun P => (List.range P.r).map (fun j => ⟨7, [.lane 0 j], .plane 0 (2 + j)⟩) ++ [0, 1].map fun j => ⟨7, [.lane 0 j], .lane 0 j⟩) ?_ ?_ ?_).mono (fun _ _ _ k => k) (fin fun _ _ k => k.2)))
    · rintro g x s ⟨k, l, rip, o, -⟩
      exact ⟨⟨l.ok, l.aligned, rfl, Nat.le_add_left 1 _⟩, f k.2, rip, List.forall_mem_singleton.2 ((regs k.2 o).2.1.trans (BitVec.add_zero _).symm), rfl, nofun, fun _ h => seen h fun _ _ v => (sees k.2 v).2⟩
    · rintro g x s s' ⟨k, l, rip, o, r6, e⟩ A
      have b := (cond k.2).1.2.2.1
      have kp : ∀ r ∈ [0, 5, 6].map A64.xLoc ++ Kind.all, s'.reg r = s.reg r := A.kept
      have el {j} (hj : j < 680) : elem K.limbs s'.mem g.w j = elem K.limbs s.mem g.w j := elem_keep (z := g.flat fun _ => 192 + a 1 g) l.ok (f k.2) A rfl L9 hj fun _ _ v => absurd (sees k.2 v).1 nofun
      refine ⟨⟨k, l.next (f k.2) A (fun r hr => kp r (List.mem_append_right _ hr)) fun _ v => absurd (sees k.2 v).1 nofun, fun j hj _ => (el (by omega)).trans (e j (by omega)), nofun⟩,
        A.rip, (kp (A64.xLoc 0) (by decide)).trans (regs k.2 o).1, fun _ _ _ => by omega, (kp (A64.xLoc 5) (by decide)).trans (regs k.2 o).2.2, (kp (A64.xLoc 6) (by decide)).trans r6, fun j hj => ?_⟩
      have pc := A.pieces ⟨7, [.plane 0 0], .lane 0 j⟩ (List.mem_map_of_mem (f := fun j => (⟨7, [.plane 0 0], .lane 0 j⟩ : Piece)) (show j ∈ [0, 1] by simp; omega))
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, places_lane] at pc
      rw [places_elem (i := a 1 g) rfl rfl] at pc
      exact pc.trans ((copy_fn lanes.copies (by simp [elem, Kind.moveLoad, Kind.leaf])).trans ((el (by omega)).symm.trans ((el (by omega)).trans (e _ (by omega)))))
    · exact fun g x k => ⟨k.2.lr, (cond k.2).1.1, (cond k.2).1.2.1, wr k.2, fun _ _ _ => by omega⟩
    · exact fun how hh g x i _ _ => hr (K.fillTurn q how, _) (.tail _ (List.mem_flatMap.2 ⟨how, by simp; omega, .tail _ (.head _)⟩))
    · rintro g x i s s' P o k _ r2 _ _ ex - pc
      have one {j out} (hj : j < 2) (hy : (⟨7, [.lane 0 j], out⟩ : Piece) ∈ (List.range P.r).map (fun j => (⟨7, [.lane 0 j], .plane 0 (2 + j)⟩ : Piece)) ++ [0, 1].map fun j => ⟨7, [.lane 0 j], .lane 0 j⟩) : ((K.leaf 0 default).places out).map ((g.flat o).get s') = elem K.limbs x.1.mem g.w (a 1 g) := by
        refine (pc _ hy).trans ?_
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact (copy_fn lanes.copies (lp ..)).trans (places_lane.trans (ex j hj))
      exact ⟨fun j hj => (one (hj.trans_le r2) (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hj)))).trans (by rw [k.1.1]; rfl),
        fun j hj => (places_lane (S := K.leaf 0 default) (z := g.flat o)).symm.trans (one hj (List.mem_append_right _ (List.mem_map_of_mem (by simp; omega))))⟩
  · let D (g : Shown) (x : State × Task) := (a 3 g = 1 ∧ C g x) ∧ C g x
    have far {g x} (k : D g x) : a 1 g + a 2 g ≤ 676 ∧ Trios.apart (a 0 g) (a 2 g) (a 1 g) (a 2 g) := by
      obtain ⟨-, -, c3, c4⟩ := (cond k.2).1
      rw [k.1.1] at c3 c4; exact ⟨by omega, (c4.resolve_left nofun).2⟩
    refine ((leaf_head hl lanes.inlines h1 L9 rfl (fun g x => a 3 g = 1 ∧ C g x) (fun g x k => ⟨by rw [(task k.2).1]; rfl, congrArg _ k.1, by decide⟩) rfl).mono
      (fun g x s k => ⟨⟨of_decide_eq_true k.1, k.2.2⟩, k.2⟩) ?_).trans
      ((twos (turn := Kind.lab q 0) (count := 1) (k := 1) (d := a 0) (n := a 2) (src := fun g b => a 1 g) (C := D) (X := fun _ _ _ => True) (R := R) hl lanes.inlines L9 (by decide)
      (fun P => (List.range P.r).map fun j => ⟨7, P.ins j, .plane 0 (2 + j)⟩) ?_ ?_ ?_).mono (fun _ _ _ k => k) (fin fun _ _ k => k.2))
    · rintro g x s ⟨k, l, rip, o, r6, e⟩
      exact ⟨⟨k, l, fun j hj _ => e j (by omega), nofun⟩, rip, (regs k.2 o).1, fun b b1 b2 => match b, b1, b2 with | 1, _, _ => (regs k.2 o).2.1, (regs k.2 o).2.2, r6, trivial⟩
    · exact fun g x k => ⟨k.2.lr, (cond k.2).1.1, (cond k.2).1.2.1, wr k.2, fun _ _ _ => ⟨(far k).1, .inr (far k).2, fun _ h => near k.2 _ (by rwa [k.1.1, Nat.mul_one])⟩⟩
    · intro how hh g x i k t
      have := close_mem hh t (.inr (far k).2)
      have ne : a 1 g ≠ a 0 g := by have := (far k).2; have := (cond k.2).1.1; simp [Trios.apart] at *; omega
      rw [if_neg ne] at this
      show (K.moveTurn q how (sideOf (twoPass how []) (a 0 g + i) (a 1 g + i))).Ruled (Kind.twoRule how) p table
      generalize sideOf (twoPass how []) (a 0 g + i) (a 1 g + i) = u at this
      have non := hr (K.moveTurn q how none, Kind.twoRule how) (.tail _ (List.mem_flatMap.2 ⟨how, by simp; omega, .head _⟩))
      split at this <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      · rcases this with rfl | rfl
        · exact non
        · subst how; exact hr (K.moveTurn q 2 (some 1), Kind.twoRule 2) (.head _)
      · subst u; exact non
    · rintro g x i s s' ⟨r, lo, ln, sp, _ | ⟨sa, _ | _⟩⟩ o k _ r2 _ ⟨⟩ - src pc
      refine ⟨fun j hj => (pc _ (List.mem_map_of_mem (List.mem_range.2 hj))).trans ?_, trivial⟩
      simp only [Pass.ins, List.zipIdx, List.map, List.flatMap_cons, List.flatMap_nil, List.append_nil, src (sa, 1) (.head _) j hj]
      exact (copy_fn lanes.copies (by simp [elem])).trans (by rw [k.1.1, Nat.mul_one])

end NistP.GoSmall.Asm.Arm
