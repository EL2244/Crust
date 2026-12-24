import NistP.GoSmall.Seam.Serving
import NistP.GoSmall.Seam.Touch
import NistP.GoSmall.Asm.Lemmas
import NistP.GoSmall.Words.UnitsBase
/-! # From the entry under ABI0 to the contracts of the units of the inversion -/
namespace NistP.GoSmall.Seam
open Isa Isa.Core Isa.X86 Asm

variable {env : Env} {p : Program} {c : Contract} {arm name args kept changed} {σ : State}

/-- Data at their symbols, the frame of k words below the stack pointer, then the objects. -/
def bases (env : Env) (p : Program) (sp : W) (k : ℕ) (a : ℕ → ℕ) (j : ℕ) : W :=
  if j < p.data.length then env.sym (.data j) else if j = p.data.length then sp - .ofNat 64 (8 * k) else .ofNat 64 (a (j - p.data.length - 1))

theorem bases_frame {sp k a} : bases env p sp k a p.data.length = sp - .ofNat 64 (8 * k) := by simp [bases]
theorem bases_object {sp k a} (i) : bases env p sp k a (p.data.length + 1 + i) = .ofNat 64 (a i) := by
  rw [bases, if_neg (by omega), if_neg (by omega)]; congr 2; omega

theorem Enter.layout (E : Enter arm env p name args kept changed σ) {k a} {sz : ℕ → ℕ} {cnt} (hk : k ≤ 8) (hc : ∀ i < cnt, changed (0, a i) (sz i))
    (ap : ∀ i < cnt, ∀ j < cnt, i ≠ j → Apart (0, a i) (sz i) (0, a j) (sz j))
    (regions : ∀ r ∈ c.regions, r.base = p.data.length ∧ r.hi ≤ 8 * (k + 1 + args.length) ∧ (r.w → r.hi ≤ 8 * k) ∨ ∃ i < cnt, r.base = p.data.length + 1 + i ∧ r.hi ≤ sz i)
    (al : ∀ x ∈ c.aligns, x = (p.data.length, 16, 0) ∧ arm = true ∧ k = 0) :
    Layout env p c (bases env p (σ.reg (if arm then A64.spLoc else 4)) k a) ∧ DataIn p (bases env p (σ.reg (if arm then A64.spLoc else 4)) k a) σ.mem := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := E.stack
  generalize σ.reg _ = sp at *
  simp only [room] at s1 s4 s5
  have fr : (bases env p sp k a p.data.length).toNat = sp.toNat - 8 * k := by rw [bases_frame, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have ob (i) (hi : i < cnt) : (bases env p sp k a (p.data.length + 1 + i)).toNat = a i ∧ a i + sz i + 64 ≤ 2 ^ 64 ∧ (a i + sz i ≤ sp.toNat - 64 ∨ sp.toNat + 8 * (args.length + 1) ≤ a i) := by
    obtain ⟨-, x, y⟩ := s4 _ _ (.inr (hc i hi))
    simp only [Apart, ne_eq, not_true, false_or] at x y
    rw [bases_object, BitVec.toNat_ofNat]; omega
  have da (j d) (e : p.data[j]? = some d) : bases env p sp k a j = env.sym (.data j) := if_pos (List.getElem?_eq_some_iff.1 e).1
  have far (j) (d : Isa.Core.Data) (e : p.data[j]? = some d) (r) (hr : r ∈ c.regions) (w : r.w = true) :
      (bases env p sp k a r.base).toNat + r.hi ≤ (env.sym (.data j)).toNat ∨ (env.sym (.data j)).toNat + d.size ≤ (bases env p sp k a r.base).toNat := by
    rcases regions r hr with ⟨b, -, h⟩ | ⟨i, hi, b, h⟩
    · have := (s5 j d e).2.2.2 _ (.head _)
      have := h w
      simp only [Asm.Apart, BitVec.toNat_ofNat] at *
      rw [b, fr]; omega
    · have := (s6 _ _ (hc i hi) j d e).2.2.2 _ (.head _)
      have o := ob i hi
      simp only [Asm.Apart, BitVec.toNat_ofNat] at *
      rw [b, o.1]; omega
  refine ⟨⟨fun j d e => ⟨da j d e, da j d e ▸ (s5 j d e).1⟩, fun r hr => ?_, fun x hx => ?_, fun r hr r' hr' w ne => ?_⟩, fun j d e o ho => by rw [addr, da j d e]; exact (s5 j d e).2.2.1 o ho⟩
  · rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨j, d, e, rfl⟩ := Sym.dataRegions_mem hr
      simp only [Nat.zero_add, da j d e]; exact (s5 j d e).2.1
    · rcases regions r hr with ⟨b, h, -⟩ | ⟨i, hi, b, h⟩
      · rw [b, fr]; omega
      · have := ob i hi; rw [b]; omega
  · obtain ⟨rfl, rfl, rfl⟩ := al x hx
    simpa [fr] using s3
  · rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨j, d, e, rfl⟩ := Sym.dataRegions_mem hr; cases w
    rcases List.mem_append.1 hr' with hr' | hr'
    · obtain ⟨j, d, e, rfl⟩ := Sym.dataRegions_mem hr'
      have := far j d e r hr w
      simp only [Nat.zero_add, da j d e]; omega
    rcases regions r hr with ⟨b, h, -⟩ | ⟨i, hi, b, h⟩ <;> rcases regions r' hr' with ⟨b', h', -⟩ | ⟨i', hi', b', h'⟩
    · exact absurd (b.trans b'.symm) ne
    · have := ob i' hi'; rw [b, b', fr]; omega
    · have := ob i hi; rw [b, b', fr]; omega
    · have := ob i hi; have := ob i' hi'
      have := ap i hi i' hi' (by omega)
      simp only [Apart, ne_eq, not_true, false_or] at this
      rw [b, b']; omega

theorem Enter.safe (E : Enter arm env p name args kept changed σ) {k a} {sz : ℕ → ℕ} {cnt stored loaded x} (hk : k ≤ 8 ∧ (arm → k = 0))
    (regions : ∀ r ∈ c.regions, r.base = p.data.length ∧ r.hi ≤ 8 * (k + 1 + args.length) ∧ (r.w → r.hi ≤ 8 * k) ∨
      ∃ i < cnt, r.base = p.data.length + 1 + i ∧ r.hi ≤ sz i ∧ (stored (0, a i) (sz i) ∨ r.w = false ∧ loaded (0, a i) (sz i)))
    (h : Event.Safe (bases env p (σ.reg (if arm then A64.spLoc else 4)) k a) (c.all p) x) : Touch arm env p args.length stored loaded σ x := by
  by_cases z : x.size = 0; · exact .inl z
  obtain y | ⟨r, hr, o, -, hi, ad, st⟩ := h; · exact .inl y
  have ld (w : r.w = false) : x.isStore = false := by cases q : x.isStore; rfl; rw [st q] at w; cases w
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨j, d, e, rfl⟩ := Sym.dataRegions_mem hr
    exact .inr (.inl ⟨ld rfl, j, d, e, o, hi, by rw [ad, addr, Nat.zero_add, bases, if_pos (List.getElem?_eq_some_iff.1 e).1]⟩)
  rcases regions r hr with ⟨b, h1, h2⟩ | ⟨i, -, b, h1, h2⟩
  · refine .inr (.inr (.inl (within_low (b := 8 * k) (k := r.hi) (by unfold room; omega) E.stack.1 ⟨o, hi, by rw [ad, addr, b, bases_frame]⟩ ?_)))
    unfold room
    cases q : x.isStore
    · simp only [Bool.false_eq_true, if_false]; omega
    · have := h2 (st q)
      cases arm
      · simp only [Bool.false_eq_true, if_false, if_true]; omega
      · have := hk.2 rfl; omega
  · exact .inr (.inr (.inr ⟨_, _, h2.imp_right fun y => ⟨ld y.1, y.2⟩, o, by omega, by rw [ad, addr, b, bases_object]⟩))

theorem Enter.arg (E : Enter arm env p name args kept changed σ) {i w} (h : args[i]? = some w) : word σ.mem (σ.reg (if arm then A64.spLoc else 4)) (i + 1) = w := by
  have := congrArg (·[i]?) E.given
  simp only [List.getElem?_map, List.getElem?_range (List.getElem?_eq_some_iff.1 h).1, Option.map_some, h, Option.some.injEq] at this
  exact this

theorem word_frame (m : Isa.Core.Mem) (sp : W) (k i) : word m (sp - .ofNat 64 (8 * k)) (k + i) = word m sp i := by
  unfold word; congr 1
  rw [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- What a contract leaves of an object: the cells that it names as results, and the others. -/
theorem object_after {β x y s'} (L : Layout env p c β) (P : c.Post env p β x y σ s') {b o} (old : ∀ v, (Place.cell b (o / 8), v) ∉ c.post)
    (r0 : Region) (h0 : r0 ∈ c.regions) (has : r0.Has b o) : s'.mem (addr β b o) = σ.mem (addr β b o) := by
  rcases P.mem (addr β b o) with h | ⟨r, hr, w, o', h', e, v, hv⟩
  · exact h
  exfalso
  obtain ⟨rfl, l0, u0⟩ := has
  have n0 := L.nowrap r0 (List.mem_append_right _ h0)
  have n1 := L.nowrap r (List.mem_append_right _ hr)
  have := plus_inj (by omega) (by have := h'.2.2; omega) e
  by_cases q : r.base = r0.base
  · rw [q] at this hv
    exact old v ((show o' = o by omega) ▸ hv)
  · have := L.sep r (List.mem_append_right _ hr) r0 (List.mem_append_right _ h0) w q
    have := h'.2.1; have := h'.2.2; omega

theorem object_result {β x y s'} (P : c.Post env p β x y σ s') {b i j} (h : (Place.cell b i, Val.out j) ∈ c.post) (r : Region) (hr : r ∈ c.regions) (e : r.base = b ∧ r.lo ≤ 8 * i ∧ 8 * i + 8 ≤ r.hi) :
    word s'.mem (β b) i = y.getD j 0 := by
  obtain ⟨w, rfl, k⟩ := P.places _ h
  exact Abi.eq_of_bytes _ _ fun t ht => (byte_word _ _ _ _ ht).trans (k r (List.mem_append_right _ hr) t ht ⟨e.1, by omega, by omega⟩)

/-- What the contracts of divide, update, divide30 and update30 have in common. -/
structure Divides (p : Program) (c : Contract) (n k mx : ℕ) (nums outs : List ℕ) : Prop where
  small : k ≤ 8
  regions : ∀ r ∈ c.regions, r.base = p.data.length ∧ r.hi ≤ 8 * (k + 1 + (nums.length + 1)) ∧ (r.w → r.hi ≤ 8 * k) ∨ ∃ i < 1, r.base = p.data.length + 1 + i ∧ r.hi ≤ 8 * n
  aligns : c.aligns = []
  pre : c.pre = [(.reg 4, .ptr p.data.length (.ofNat 64 (8 * k))), (.reg Loc.mxcsr, .c (.ofNat 64 mx)), (.cell p.data.length (k + 1), .ptr (p.data.length + 1) 0)] ++
      nums.zipIdx.map (fun e => (.cell p.data.length (k + 2 + e.2), .c (.ofNat 64 e.1))) ++
      ((List.range n).map (Place.cell (p.data.length + 1)) ++ [Place.reg 5, .cell p.data.length k]).zipIdx.map fun e => (e.1, .inp e.2)
  exit : c.exit = .inp (n + 1)
  kept : (Place.reg 4, Val.ptr p.data.length (.ofNat 64 (8 * k + 8))) ∈ c.post ∧ (Place.reg 5, Val.inp n) ∈ c.post ∧ (Place.reg Loc.mxcsr, Val.c 0x1fbf) ∈ c.post ∧
    ∀ r < 16, ∀ l < 8, 2 ≤ l → (Place.reg (Loc.v r l), Val.c 0) ∈ c.post
  cover : ∀ i < n, ∃ r ∈ c.regions, r.base = p.data.length + 1 ∧ r.lo ≤ 8 * i ∧ 8 * i + 8 ≤ r.hi
  outs : ∀ i < n, if i ∈ outs then (Place.cell (p.data.length + 1) i, Val.out (outs.idxOf i)) ∈ c.post else ∀ e ∈ c.post, e.1 ≠ .cell (p.data.length + 1) i

theorem division {n k mx nums outs A} {φ : List W → List W} (D : Divides p c n k mx nums outs) (V : Valid env p c (fun x => φ (x.take n)) fun _ => True)
    (E : Enter false env p name (.ofNat 64 A :: nums.map (.ofNat 64)) kept changed σ) (hc : changed (0, A) (8 * n))
    (entry : p.labels.lookup ("Lgo_" ++ name.toLower) = some c.entry) (hm : σ.reg Loc.mxcsr = .ofNat 64 mx) (u) {own} (ho : ∀ o < 8 * n, own (0, A + o))
    {stored loaded} (hs : stored (0, A) (8 * n)) :
    ∃ σ', Returns false env u own (Touch false env p (nums.length + 1) stored loaded σ) σ σ' ∧ ∀ i < n, word σ'.mem (.ofNat 64 A) i =
      if i ∈ outs then (φ ((List.range n).map (word σ.mem (.ofNat 64 A)))).getD (outs.idxOf i) 0 else word σ.mem (.ofNat 64 A) i := by
  obtain ⟨L, dat⟩ := E.layout (c := c) (a := fun _ => A) (sz := fun _ => 8 * n) (cnt := 1) D.small (fun _ _ => hc) (fun _ _ _ _ _ => by omega) (by simpa using D.regions) (by simp [D.aligns])
  simp only [Bool.false_eq_true, if_false] at L dat
  set β := bases env p (σ.reg 4) k fun _ => A with hβ
  have b0 : β p.data.length = σ.reg 4 - .ofNat 64 (8 * k) := bases_frame
  have b1 : β (p.data.length + 1) = .ofNat 64 A := bases_object 0
  obtain ⟨T, V⟩ := V
  obtain ⟨e, he, rip⟩ := E.rip
  let l := (List.range n).map (word σ.mem (.ofNat 64 A))
  have ll : l.length = n := by simp [l]
  have cell {x b i v} (h : Val.Is env β x [] v (word σ.mem (β b) i)) : Place.Is env β (c.all p) x [] σ (.cell b i, v) := ⟨_, h, cellIs_word _ _ _ _⟩
  obtain ⟨steps, σ', run, post, safe⟩ := V β (l ++ [σ.reg 5, word σ.mem (σ.reg 4) 0]) σ u L ⟨rip.trans (by rw [Option.some.inj (he.symm.trans entry)]), dat, fun x hx => by
    rw [D.pre] at hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hx
    rcases hx with ((rfl | rfl | rfl) | ⟨⟨v, i⟩, hv, rfl⟩) | ⟨⟨pl, i⟩, hv, rfl⟩
    · show σ.reg 4 = _; rw [b0, BitVec.sub_add_cancel]
    · exact hm
    · refine cell ?_
      show _ = _
      rw [b0, word_frame, b1]; exact (E.arg (i := 0) rfl).trans (BitVec.add_zero _).symm
    · refine cell ?_
      show _ = _
      rw [b0, show k + 2 + i = k + (i + 1 + 1) by omega, word_frame]
      exact E.arg (i := i + 1) (by simpa using ⟨v, List.mem_zipIdx_iff_getElem?.1 hv, rfl⟩)
    · have hv := List.mem_zipIdx_iff_getElem?.1 hv
      dsimp only at hv ⊢
      by_cases q : i < n
      · rw [List.getElem?_append_left (by simpa using q)] at hv
        simp only [List.getElem?_map, List.getElem?_range q, Option.map_some, Option.some.injEq] at hv
        subst hv
        refine cell ?_
        show _ = _
        rw [b1, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]; simp [l, q]
      · rw [List.getElem?_append_right (by simpa using q)] at hv
        simp only [List.length_map, List.length_range] at hv
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.1 q)
        rw [Nat.add_sub_cancel_left] at hv
        obtain _ | _ | t := t
        · cases hv
          show _ = _
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]; simp [ll]
        · cases hv
          refine cell ?_
          show _ = _
          rw [b0, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← word_frame σ.mem (σ.reg 4) k 0]; simp [ll]
        · cases hv⟩ trivial
  have ret : σ'.rip = word σ.mem (σ.reg 4) 0 := by
    have := post.rip
    rw [D.exit] at this
    rw [show σ'.rip = _ from this, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]; simp [ll]
  have st := E.stack
  simp only [Bool.false_eq_true, if_false, room] at st
  refine ⟨σ', ⟨⟨steps, _, run, fun x hx => ?_⟩, ⟨ret, ?_, ?_, ?_, fun r l a b c => post.places _ (D.kept.2.2.2 r a l c b)⟩, fun x => ?_⟩, fun i hi => ?_⟩
  · simpa using E.safe (c := c) (a := fun _ => A) (sz := fun _ => 8 * n) (cnt := 1) ⟨D.small, nofun⟩
      (fun r hr => (D.regions r hr).imp (by simp) fun ⟨i, x, y, z⟩ => ⟨i, x, y, z, .inl hs⟩) (safe x hx)
  · rw [show σ'.reg 4 = _ from post.places _ D.kept.1, b0, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]; rfl
  · rw [show σ'.reg 5 = _ from post.places _ D.kept.2.1, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]; simp [ll]
  · rw [show σ'.reg Loc.mxcsr = _ from post.places _ D.kept.2.2.1]; rfl
  · rcases post.mem x with h | ⟨r, hr, w, o, has, rfl, -⟩
    · exact .inl h
    have nw := L.nowrap r (List.mem_append_right _ hr)
    have := has.2.2
    have sm := D.small
    rw [addr, toNat_plus (by omega)]
    rcases D.regions r hr with ⟨b, -, h⟩ | ⟨i, hi, b, h⟩
    · have := h w
      refine .inr (.inr ?_)
      simp only [Bool.false_eq_true, if_false, room]
      rw [b, b0, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    · obtain rfl : i = 0 := by omega
      have far := (st.2.2.2.1 _ _ (.inr hc)).2.1
      rw [b, Nat.add_zero, b1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only at far; omega)]
      exact .inr (.inl (ho o (by omega)))
  obtain ⟨r, hr, e⟩ := D.cover i hi
  have o := D.outs i hi
  rw [← b1]
  split <;> rename_i q
  · rw [if_pos q] at o
    rw [object_result post o r hr e, b1]; dsimp only; rw [List.take_left' ll]
  · rw [if_neg q] at o
    exact word_congr fun j hj => object_after L post (fun v hv => o _ hv (by rw [show (8 * i + j) / 8 = i by omega])) r hr ⟨e.1, by omega, by omega⟩

end NistP.GoSmall.Seam
