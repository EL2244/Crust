import NistP.Edge.Sym.MemLemmas
/-!
# Objects and memory
-/
set_option linter.deprecated false
namespace NistP.Edge.Sym
open Isa Isa.Sym NistP.Word

variable {F : Calls} {σ : Nat → W} {Γ : Ctx} {s t : S} {E : Env} {P : Program} {X : Outside} {v : Array Val} {m : Mem}

theorem Rel.loaded (G : Γ.Ok E P) (h : Rel Γ σ s v m) : P.Loaded m := fun g d e => by
  have e0 := G.loaded g d e
  have hg : g < Γ.m0.size := (Array.getElem?_eq_some_iff.1 e0).1
  obtain ⟨f1, f2⟩ := h.frame g hg
  rw [← e0]
  refine block_eq f1 fun o => f2 o ?_
  rintro ⟨j, w, ej, wo, rfl, -⟩
  have hj : j < Γ.nArg := (List.getElem?_eq_some_iff.1 ej).1
  obtain ⟨u, -, -, p, -⟩ := h.objs j (Nat.lt_of_lt_of_le hj h.size.1)
  have p6 := p.2.2.2.2.2
  simp only [hj, if_true, ej, Option.some.injEq] at p6
  have := p.opened (by rw [p6] at wo; exact wo)
  simp only [Ctx.blkOf, hj, if_true, (shape_facts f1).2.1] at this
  simp [Mem.opened, e0] at this


theorem le_top_mem (w : W) : w.toNat ≤ top := by have := w.isLt; unfold top; omega

theorem objOf_obj {j st : Nat} {o : Obj} (e : objOf E s (.obj j st) = some o) : j < s.top ∧ s.objs.get j = some o ∧ o.stamp = st := by
  simp only [objOf, Option.filter_eq_some_iff, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at e
  exact ⟨e.2.1, e.1, e.2.2⟩

theorem objOf_live {r : Ref} {o : Obj} (e : objOf E s r = some o) : s.Live r := by
  cases r with
  | glob g => trivial
  | obj j st => exact ⟨(objOf_obj e).1, o, (objOf_obj e).2⟩

theorem alive_live {a : V} (e : alive E s a = true) : ∀ f, a.ref = some f → s.Live f := by
  intro f hf
  cases a <;> cases hf <;> exact objOf_live (Option.isSome_iff_exists.1 e).choose_spec

theorem alive_set {a : V} (e : alive E s a = true) {x} (h : a.Is Γ σ s x) : x ≠ .unset := by
  have l := alive_live e
  cases a <;> simp only [V.Is] at h
  case k | test | fn => subst h; nofun
  case w | least | cap => obtain ⟨_, h⟩ := h; first | (rw [h.1]; nofun) | (rw [h.2]; nofun)
  case ix | d => obtain ⟨_, _, h, _⟩ := h; subst h; nofun
  case less => obtain ⟨_, _, _, h⟩ := h; subst h; nofun
  case lin | far => obtain ⟨_, h, _⟩ := h; subst h; nofun
  case ptr => obtain ⟨_, h, _⟩ := h.2 (l _ rfl); subst h; nofun
  case row => obtain ⟨_, _, h, _⟩ := h.2 (l _ rfl); subst h; nofun
  all_goals cases e

theorem objOf_rel (O : E.Ok P X F) (G : Γ.Ok E P) (h : Rel Γ σ s v m) {r : Ref} {o : Obj} (e : objOf E s r = some o) :
    Γ.Placed m r o ∧ Γ.Cells σ m r o := by
  cases r with
  | glob g => exact O.globs g o e Γ σ m G.loaded (h.loaded G)
  | obj j st =>
    obtain ⟨a, b, _⟩ := objOf_obj e
    obtain ⟨u, eu, -, p⟩ := h.objs j a
    cases b.symm.trans eu
    exact p


theorem glob_is (O : E.Ok P X F) (G : Γ.Ok E P) (h : Rel Γ σ s v m) {g : Nat} {o : Obj} (e : E.globs.get g = some o) :
    ∃ k, m[g]?.map (·.cells.size) = some k ∧ (V.ptr (.glob g) 0 o.len 0 true).Is Γ σ s (.ptr ⟨g, 0, k, 0⟩) := by
  obtain ⟨⟨-, a, -, -, -, b, -, -, c⟩, -⟩ := O.globs g o e Γ σ m G.loaded (h.loaded G)
  simp only [Ctx.blkOf] at a
  refine ⟨o.len, by simp [c, Mem.extent, Array.getElem?_eq_getElem a], trivial, fun _ => ⟨_, rfl, rfl, rfl, Nat.le_refl _, ?_, .inl ?_, ?_⟩⟩
  · simp [Ctx.offOf]
  · simp [Ctx.offOf]
  · rintro _ ⟨⟩; exact b


theorem settle_good (n p : V) : Good F σ (settle E s n p) fun r => den σ r.2 = 0 → ∀ x, p.Is Γ σ s x → r.1.Is Γ σ s x := by
  unfold settle
  split
  · split
    · refine .some?' fun o _ => .cond' (fun _ => (below_good _ _).bind' fun y => .pure' fun hy z x hx => ⟨hx.1, fun l => ?_⟩)
        fun _ => .pure' fun _ _ h => h
      obtain ⟨q, i, a, b, c⟩ := hx.2 l
      exact ⟨q, i, a, (hy z i b).1, c⟩
    · exact .fail'
  · exact .pure' fun _ _ h => h


theorem load_good (O : E.Ok P X F) (G : Γ.Ok E P) (n : Nat) (p : V) : Good F σ (load E s n p) fun r =>
    ∀ v m x, Rel Γ σ s v m → p.Is Γ σ s x →
      ∃ q w, x = .ptr q ∧ m.ok q n n = true ∧ decode (m.read q n) = some w ∧ r.Is Γ σ s w := by
  unfold load
  split
  · rename_i r lo hi off ex
    refine .some?' fun o eo => .check' fun c => .some?' fun a ea => (seen_good (Γ := Γ) (s := s) n a).mono fun w hw v m x h hp => ?_
    obtain ⟨rfl, c1, c2, c3, c4⟩ := fits_iff c
    obtain ⟨q, rfl, A⟩ := hp.2 (objOf_live eo)
    obtain ⟨pl, ce⟩ := objOf_rel O G h eo
    obtain ⟨-, k, k1, k2⟩ := ce _ _ ea
    rw [mul_div_of c1, ← A.1, ← A.2.1] at k2
    exact ⟨q, _, rfl, A.ok pl h.frame c2 c3 c4 (.inr ⟨rfl, c1⟩), k2.decode, hw k k1 k2.1⟩
  · rename_i r lo hi y k c ex mov
    refine .some?' fun o eo => .some?' fun mm em => .check' fun hn => .some?' fun l el => (sel_good _ _).bind' fun u =>
      (seen_good (Γ := Γ) (s := s) n _).mono fun w hw hu v m x h hp => ?_
    obtain rfl : n = o.ew := by simpa using hn
    obtain ⟨c1, -, c2, -, c3, -, c4⟩ := rows_some em
    obtain ⟨q, i, rfl, ⟨rfl, hi⟩, A⟩ := hp.2 (objOf_live eo)
    obtain ⟨pl, ce⟩ := objOf_rel O G h eo
    obtain ⟨l1, l2⟩ := cellsAt_some el
    have hl : (den σ y.v).toNat < l.length := by omega
    obtain ⟨-, z, k1, k2⟩ := ce _ _ (l2 _ _ (List.getElem?_eq_getElem hl))
    obtain ⟨d1, d2, d3⟩ := c4 _ (l1 ▸ hl)
    have al := row_index (i := (den σ y.v).toNat) c1 c2
    rw [al, ← A.1, ← A.2.1] at k2
    refine ⟨q, _, rfl, A.ok pl h.frame d1 d2 d3 (.inr ⟨rfl, by rw [← al]; simp⟩), k2.decode, hw z ⟨?_, ?_⟩ k2.1⟩
    · rw [k1.1, sel_row hu (List.getElem?_eq_getElem hl)]
    · rw [k1.1]; exact le_top_mem _
  · exact .fail'


theorem partLoad_le {n p x} (e : partLoad E s n p = some x) : Good F σ x fun _ => True := by
  unfold partLoad at e
  split at e
  case h_2 => cases e
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at e
  obtain ⟨_, -, _, -, _, -, rfl⟩ := e
  exact (op_good _ _ _ _).bind' fun _ => .pure' fun _ => trivial

theorem partLoad_good (O : E.Ok P X F) (G : Γ.Ok E P) {n p x} (e : partLoad E s n p = some x) : Good F σ x fun r =>
    ∀ v m y, Rel Γ σ s v m → p.Is Γ σ s y → ∃ q w, y = .ptr q ∧ m.ok q n n = true ∧ decode (m.read q n) = some w ∧ r.Is Γ σ s w := by
  unfold partLoad at e
  split at e
  case h_2 => cases e
  rename_i r lo hi off ex
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, guard] at e
  obtain ⟨o, eo, _, c, a, ea, rfl⟩ := e
  split at c
  case isFalse => cases c
  clear c; rename_i c
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq] at c
  obtain ⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c8⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := c
  refine (op_good _ _ _ _).bind' fun w => .pure' fun ew v m y h hp => ?_
  obtain ⟨q, rfl, A⟩ := hp.2 (objOf_live eo)
  obtain ⟨pl, ce⟩ := objOf_rel O G h eo
  obtain ⟨-, k, k1, k2⟩ := ce _ _ ea
  have ok := A.ok pl h.frame c4 c5 c6 (.inl rfl)
  have fit : off % o.ew + n ≤ o.ew := by
    obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero c2
    obtain ⟨b, hb⟩ := (Nat.dvd_mod_iff (Nat.dvd_of_mod_eq_zero c2)).2 (Nat.dvd_of_mod_eq_zero c3)
    have : off % o.ew < o.ew := Nat.mod_lt _ (by omega)
    rw [hb, ha] at this; rw [hb, ha, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left this)
  have val : (den σ w).toNat = k >>> (8 * (off % o.ew)) % 256 ^ n := by
    rw [ew, k1.1, show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul]
    simp only [Isa.Op.eval, W.ext, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega)))
  have lt : (den σ w).toNat < 256 ^ n := val ▸ Nat.mod_lt _ (Nat.pow_pos (by decide))
  refine ⟨q, _, rfl, ?_, Has.decode ⟨lt, fun t ht => ?_⟩, mk_is (by omega)⟩
  · rw [Mem.ok_iff] at ok ⊢
    refine ⟨ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1, Mem.aligned_of m pl.2.2.2.1 A.1 c2 ?_⟩
    rw [A.2.1, Nat.add_mod, c3]; simp
  · have := k2.2 (off % o.ew + t) (by omega)
    rw [A.1, A.2.1, show Γ.offOf r + off + t = Γ.offOf r + o.ew * (off / o.ew) + (off % o.ew + t) by have := Nat.div_add_mod off o.ew; omega, this, val]
    congr 1
    apply UInt8.toNat_inj.1
    simp only [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
    rw [show 256 ^ n = 2 ^ (8 * t) * (2 ^ 8 * 2 ^ (8 * (n - t - 1))) by rw [← Nat.pow_add, ← Nat.pow_add, show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul]; congr 1; omega,
      Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_add]

theorem rawLoad_is (O : E.Ok P X F) (G : Γ.Ok E P) (h : Rel Γ σ s v m) {n p r x} (e : rawLoad E n p = some r) (hp : p.Is Γ σ s x) :
    ∃ q w, x = .ptr q ∧ m.ok q n n = true ∧ decode (m.read q n) = some w ∧ r.Is Γ σ s w := by
  unfold rawLoad at e
  split at e
  case h_2 => cases e
  rename_i g lo hi off ex
  simp only [bind, Option.bind_eq_some_iff, guard] at e
  obtain ⟨d, ed, o, eo, _, c, w, ew, e⟩ := e
  split at c
  case isFalse => cases c
  clear c; rename_i c
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at c
  obtain ⟨q, rfl, A⟩ := hp.2 trivial
  obtain ⟨i, ei, rfl⟩ := O.raw g d ed
  have em := h.loaded G g i ei
  have ok := A.ok (n := n) (O.globs g o eo Γ σ m G.loaded (h.loaded G)).1 h.frame c.1.1.1.1 c.1.1.1.2 c.1.1.2 (.inl rfl)
  have b : q.blk = g := A.1
  have f : q.off = off := by simpa [Ctx.offOf] using A.2.1
  refine ⟨q, w, rfl, ?_, ?_, ?_⟩
  · simp only [Mem.ok, b, em, Option.any_some, Block.aligned, Bool.and_eq_true, beq_iff_eq] at ok ⊢
    exact ⟨ok.1, c.1.2, f ▸ c.2⟩
  · rw [← ew]; simp only [Mem.read, Mem.cell, b, f, em, Option.bind_some, Array.getD_eq_getD_getElem?]
  · split at e
    · cases e; rfl
    · cases e; rfl
    · rename_i p
      obtain ⟨u, eu, e⟩ := Option.bind_eq_some_iff.1 e
      cases e
      have := (O.globs _ u eu Γ σ m G.loaded (h.loaded G)).1.2.2.2.2.2.1
      exact ⟨trivial, fun _ => ⟨p, rfl, rfl, by simp [Ctx.offOf], by simp [Ctx.offOf], by simp [Ctx.offOf], .inl (by simp [Ctx.offOf]), by rintro _ ⟨⟩; exact this⟩⟩
    · cases e

/-- The state after `wrote`. -/
def S.after (E : Env) (s : S) (w : Write) : S :=
  let objs := s.objs.set w.1 { w.2.1 with cells := w.2.2 }
  { s with objs := bif E.over && Nat.blt w.1 E.nArg then forget objs E.nArg else objs }

theorem wrote_eq (j o c) : wrote E j o c s = some ((), s.after E (j, o, c)) := rfl
theorem after_get {w : Write} (e : s.objs.get w.1 = some w.2.1) {i y} (h : (s.after E w).objs.get i = some y) :
    ∃ x, s.objs.get i = some x ∧ y.stamp = x.stamp ∧ y.ew = x.ew ∧ y.len = x.len ∧ y.out = x.out ∧
      (i = w.1 ∧ y = { w.2.1 with cells := w.2.2 } ∨ y.cells = .nil ∨
        i ≠ w.1 ∧ y = x ∧ (E.over = true → w.1 < E.nArg → i < E.nArg → x.out = true)) := by
  simp only [S.after] at h
  generalize ec : (_ && _) = c at h
  cases c <;> simp only [cond_true, cond_false, forget_get, Trie.get_set, Option.map_eq_some_iff] at h
  · split at h
    · cases h; subst i; exact ⟨_, e, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    · refine ⟨y, h, rfl, rfl, rfl, rfl, .inr (.inr ⟨by omega, rfl, fun a b => ?_⟩)⟩
      rw [a, Nat.blt_eq.mpr b] at ec; cases ec
  · obtain ⟨z, h1, rfl⟩ := h
    split at h1
    · cases h1; subst i
      refine ⟨_, e, ?_⟩
      split
      · exact ⟨rfl, rfl, rfl, rfl, .inr (.inl rfl)⟩
      · exact ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    · refine ⟨z, h1, ?_⟩
      split
      · exact ⟨rfl, rfl, rfl, rfl, .inr (.inl rfl)⟩
      · rename_i ne c
        exact ⟨rfl, rfl, rfl, rfl, .inr (.inr ⟨by omega, rfl, fun _ _ d => by simpa [d] using c⟩)⟩

theorem after_some {w : Write} {i x} (h : s.objs.get i = some x) : ∃ y, (s.after E w).objs.get i = some y := by
  simp only [S.after]
  generalize (_ && _) = c
  cases c <;> simp only [cond_true, cond_false, forget_get, Trie.get_set] <;> split <;> simp [h]

theorem after_le {w : Write} {st} (e : objOf E s (.obj w.1 st) = some w.2.1) : Le F s (s.after E w) := ⟨Bld.le_refl _, fun _ h => h, Nat.le_refl _, fun r _ l => by
  cases r with
  | glob g => trivial
  | obj i k =>
    obtain ⟨a, o, b, c⟩ := l
    obtain ⟨u, eu, d, -⟩ := after_get (objOf_obj e).2.1 b
    exact ⟨a, u, eu, d ▸ c⟩⟩


/-- A write inside the object, after which its known elements are right. -/
theorem after_rel (G : Γ.Ok E P) (h : Rel Γ σ s v m) {w : Write} {st} (e : objOf E s (.obj w.1 st) = some w.2.1) (o : w.2.1.out = true)
    {m' : Mem} (hs : m'.size = m.size)
    (hf : Frame m m' fun b x => b = Γ.blkOf (.obj w.1 st) ∧ Γ.offOf (.obj w.1 st) ≤ x ∧ x < Γ.offOf (.obj w.1 st) + w.2.1.len)
    (hc : Γ.Cells σ m' (.obj w.1 st) { w.2.1 with cells := w.2.2 }) : Rel Γ σ (s.after E w) v m' := by
  obtain ⟨j, u, c⟩ := w
  simp only at e o hf hc
  obtain ⟨e1, e2, -⟩ := objOf_obj e
  have l := after_le (F := ⟨fun _ _ => [], fun _ _ => True⟩) (w := (j, u, c)) e
  obtain ⟨u', eu, su, pu, -⟩ := h.objs j e1
  cases e2.symm.trans eu
  have pj := pu.2.2.2.2.2
  have hm := h.size
  refine ⟨⟨h.vars.1, fun x a ex => ⟨(h.vars.2 x a ex).1, (h.vars.2 x a ex).2.mono l⟩⟩, ⟨hm.1, hs.trans hm.2⟩, fun b hb => ?_,
    fun i hi => ?_, h.nz⟩
  · obtain ⟨f1, f2⟩ := hf b (by omega)
    refine ⟨f1.trans (h.frame b hb).1, fun x hx => (f2 x ?_).trans ((h.frame b hb).2 x hx)⟩
    rintro ⟨rfl, a1, a2⟩
    by_cases d : j < Γ.nArg <;> simp only [Ctx.blkOf, Ctx.offOf, d, if_true, if_false] at pj a1 a2 hb hx
    · exact hx ⟨j, _, pj, o, rfl, a1, a2⟩
    · omega
  · obtain ⟨x, ex, sx, px, cx⟩ := h.objs i hi
    obtain ⟨y, ey⟩ := after_some (E := E) (w := (j, u, c)) ex
    obtain ⟨x', ex', y1, y2, y3, y4, y5⟩ := after_get e2 ey
    cases ex.symm.trans ex'
    refine ⟨y, ey, y1 ▸ sx, px.congr (hf _ px.2.1).1 y2 y3 y4, ?_⟩
    rcases y5 with ⟨rfl, rfl⟩ | y5 | ⟨ne, rfl, y5⟩
    · exact hc
    · intro _ _ z; rw [y5] at z; simp at z
    · refine cx.congr fun z hz => (hf _ px.2.1).2 _ ?_
      rintro ⟨a0, a1, a2⟩
      have pi := px.2.2.2.2.2
      by_cases d : j < Γ.nArg <;> by_cases d' : i < Γ.nArg <;>
        simp only [Ctx.blkOf, Ctx.offOf, d, d', if_true, if_false] at pj pi a0 a1 a2
      · have := G.apart i j _ _ pi pj ne (.inr o) (by
          cases ho : E.over
          · exact .inl rfl
          · exact .inr ⟨y5 ho (G.nArg ▸ d) (G.nArg ▸ d'), o⟩)
        simp only at this; omega
      · have := G.inside j _ pj; omega
      · have := G.inside i _ pi; omega
      · omega


/-- What a prepared write says. -/
def Writes (Γ : Ctx) (σ : Nat → W) (E : Env) (s : S) (w : Write) (Q : Mem → (Mem → Prop) → Prop) : Prop :=
  ∀ v m, Rel Γ σ s v m → Q m fun m' => Rel Γ σ (s.after E w) v m'

theorem commit_some {x : S → BM Write} {u} (e : commit E x s = some (u, t)) :
    ∃ w b, x s s.b = some (w, b) ∧ t = S.after E { s with b } w := by
  obtain ⟨w, s1, e1, e2⟩ := bind_some e
  obtain ⟨b, e3, rfl⟩ := lift_some e1
  cases e2
  exact ⟨w, b, e3, rfl⟩


theorem store_obj {n p a b w b'} (e : store E n p a s b = some (w, b')) : ∃ st, objOf E s (.obj w.1 st) = some w.2.1 := by
  unfold store at e
  obtain ⟨_, _, -, e⟩ := bind_some e
  obtain ⟨_, _, -, e⟩ := bind_some e
  split at e
  all_goals first
    | exact (fail_some e).elim
    | (obtain ⟨o, _, e1, e⟩ := bind_some e
       repeat (first | (obtain ⟨rfl, -⟩ := pure_some e; exact ⟨_, (some?_some e1).1⟩) | obtain ⟨_, _, -, e⟩ := bind_some e))

theorem fill_obj {n p a b w b'} (e : fill E p a n s b = some (w, b')) : ∃ st, objOf E s (.obj w.1 st) = some w.2.1 := by
  unfold fill at e
  split at e
  all_goals first
    | exact (fail_some e).elim
    | (obtain ⟨o, _, e1, e⟩ := bind_some e
       repeat (first | (obtain ⟨rfl, -⟩ := pure_some e; exact ⟨_, (some?_some e1).1⟩) | obtain ⟨_, _, -, e⟩ := bind_some e))

theorem copy_obj {o n p a b w b'} (e : copy E o p a n s b = some (w, b')) : ∃ st, objOf E s (.obj w.1 st) = some w.2.1 := by
  unfold copy at e
  split at e
  all_goals first
    | exact (fail_some e).elim
    | (obtain ⟨o, _, e1, e⟩ := bind_some e
       repeat (first | (obtain ⟨rfl, -⟩ := pure_some e; exact ⟨_, (some?_some e1).1⟩) | obtain ⟨_, _, -, e⟩ := bind_some e))


theorem Good.le {α : Type} {x : BM α} (h : Good ⟨fun _ _ => [], fun _ _ => True⟩ (fun _ => 0) x fun _ => True) {b r b'}
    (e : x b = some (r, b')) : b.le b' := (h _ _ _ e).1
theorem Good.then {α β : Type} {x : BM α} {f : α → BM β} {Q : α → Prop} (h : Good F σ x Q) (k : ∀ a, Good F σ (f a) fun _ => True) :
    Good F σ (x >>= f) fun _ => True := h.bind' fun a => (k a).mono fun _ _ _ => trivial
theorem seen_le (ew : Nat) (a : Num) : Good F σ (seen ew a) fun _ => True :=
  .cond' (fun _ => (op_good _ _ _ _).then fun _ => .pure' trivial) fun _ => .pure' trivial

theorem load_le {k p b r b'} (e : load E s k p b = some (r, b')) : b.le b' := by
  refine Good.le ?_ e
  unfold load
  split
  · exact .some?' fun _ _ => .check' fun _ => .some?' fun _ _ => seen_le _ _
  · exact .some?' fun _ _ => .some?' fun _ _ => .check' fun _ => .some?' fun _ _ => (sel_good _ _).then fun _ => seen_le _ _
  · exact .fail'
theorem store_le {k p a b r b'} (e : store E k p a s b = some (r, b')) : b.le b' := by
  refine Good.le ?_ e
  unfold store
  refine (num_good _).then fun _ => .check' fun _ => ?_
  split
  · exact .some?' fun _ _ => .check' fun _ => .pure' trivial
  · exact .some?' fun _ _ => .some?' fun _ _ => .check' fun _ => .some?' fun _ _ => (muxRows_good _ _ _ _).then fun _ => .pure' trivial
  · exact .fail'
theorem fill_le {k p a b r b'} (e : fill E k p a s b = some (r, b')) : b.le b' := by
  refine Good.le ?_ e
  unfold fill
  split
  · exact .some?' fun _ _ => .check' fun _ => .pure' trivial
  · exact .fail'
theorem copy_le {o k p a b r b'} (e : copy E o k p a s b = some (r, b')) : b.le b' := by
  refine Good.le ?_ e
  unfold copy
  split
  · exact .some?' fun _ _ => .some?' fun _ _ => .some?' fun _ _ => .check' fun _ => (selRows_good _ _ _ _ _ _).then fun _ => .pure' trivial
  · exact .some?' fun _ _ => .some?' fun _ _ => .check' fun _ => .check' fun _ => .pure' trivial
  · exact .fail'

/-- A write through a pointer into the object. -/
theorem write_rel (G : Γ.Ok E P) (h : Rel Γ σ s v m) {j st o c lo hi off ex q l} (e : objOf E s (.obj j st) = some o) (out : o.out = true)
    (A : Γ.At (.obj j st) lo hi off ex q) (hl : off + l.length ≤ o.len)
    (hc : Γ.Cells σ (m.write q l) (.obj j st) { o with cells := c }) : Rel Γ σ (s.after E (j, o, c)) v (m.write q l) :=
  after_rel (w := (j, o, c)) G h e out (Mem.size_write ..)
    (A.1 ▸ frame_write (by rw [A.2.1]; exact Nat.le_add_right ..) (by rw [A.2.1, Nat.add_assoc]; exact Nat.add_le_add_left hl _)) hc

theorem Ctx.At.inside {r o lo hi off ex q n} (A : Γ.At r lo hi off ex q) (p : Γ.Placed m r o) (h : off + n ≤ o.len) :
    q.off + n ≤ m.extent q.blk := by have := p.2.2.1; rw [A.1, A.2.1]; omega

theorem has_write {q : Ptr} {n x : Nat} (hx : x < 256 ^ n) (he : q.off + n ≤ m.extent q.blk) :
    Has (m.write q (bytes (le n x))) q.blk q.off n x :=
  ⟨hx, fun i hi => by rw [cell_in (by simpa using he) (by simpa using hi), getD_le hi]⟩

theorem bytes_before (l : Bytes) (b : Nat) : (bytes l).all (·.before b) = true := by simp [bytes, Cell.before]

theorem sepBlocks_sound (O : E.Ok P X F) (G : Γ.Ok E P) (h : Rel Γ σ s v m) {a b oa ob} (ea : objOf E s a = some oa)
    (eb : objOf E s b = some ob) (e : sepBlocks E a b (oa.out || ob.out) = true) : Γ.blkOf a ≠ Γ.blkOf b := by
  have pa := (objOf_rel O G h ea).1
  have pb := (objOf_rel O G h eb).1
  have qa := pa.2.2.2.2.2
  have qb := pb.2.2.2.2.2
  have n := G.nArg
  cases a <;> cases b <;>
    simp only [sepBlocks, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Nat.ble_eq] at e qa qb
  · rename_i i _ j _
    have := Nat.ne_of_beq_eq_false e.1
    by_cases d : i < Γ.nArg <;> by_cases d' : j < Γ.nArg <;> simp only [Ctx.blkOf, d, d', if_true, if_false] at qa qb ⊢
    · omega
    · have := G.inside _ _ qa; omega
    · have := G.inside _ _ qb; omega
    · omega
  · rcases e with e | e | e
    · simp only [Ctx.blkOf]; rw [if_neg (by omega)]; omega
    · exact Mem.ne_of_opened (pa.opened e) qb.2.2.1
    · rw [qb.2.1] at e; cases e
  · rcases e with e | e | e
    · simp only [Ctx.blkOf]; rw [if_neg (by omega)]; omega
    · rw [qa.2.1] at e; cases e
    · exact (Mem.ne_of_opened (pb.opened e) qa.2.2.1).symm
  · exact Nat.ne_of_beq_eq_false e

theorem apart_of {p q : Ptr} {n k : Nat} (h : p.blk ≠ q.blk ∨ p.off + n ≤ q.off ∨ q.off + k ≤ p.off) : p.apart n q k = true := by
  simp only [Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, or_assoc]; exact h

theorem sepRanges_sound (O : E.Ok P X F) (G : Γ.Ok E P) (h : Rel Γ σ s v m) {a b oa ob x n y k} (ea : objOf E s a = some oa)
    (eb : objOf E s b = some ob) (hx : x + n ≤ oa.len) (hy : y + k ≤ ob.len) (e : sepRanges E a oa.out x n b ob.out y k = true) :
    Γ.blkOf a ≠ Γ.blkOf b ∨ Γ.offOf a + x + n ≤ Γ.offOf b + y ∨ Γ.offOf b + y + k ≤ Γ.offOf a + x := by
  simp only [sepRanges, Bool.or_eq_true] at e
  rw [← Bool.or_eq_true] at e
  cases c : sepBlocks E a b (oa.out || ob.out)
  case true => exact .inl (sepBlocks_sound O G h ea eb c)
  have qa := (objOf_rel O G h ea).1.2.2.2.2.2
  have qb := (objOf_rel O G h eb).1.2.2.2.2.2
  rw [c, Bool.false_or] at e
  cases a <;> cases b <;> simp only [reduceCtorEq, Bool.or_eq_true, Nat.ble_eq] at e
  · rename_i i _ j _
    cases d : Nat.beq i j <;> simp only [d, cond_true, cond_false, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at e
    · simp only [sepBlocks, d, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff, G.nArg] at c
      have c1 : i < Γ.nArg := Nat.lt_of_not_le fun z => by rw [Nat.ble_eq.mpr z] at c; cases c.1
      have c2 : j < Γ.nArg := Nat.lt_of_not_le fun z => by rw [Nat.ble_eq.mpr z] at c; cases c.2
      simp only [Ctx.blkOf, Ctx.offOf, c1, c2, if_true] at qa qb ⊢
      have := G.apart i j _ _ qa qb (Nat.ne_of_beq_eq_false d) (e.elim (fun z => .inl z.1) (·.2)) (e.symm.imp (·.1) id)
      simp only at this; omega
    · cases Nat.eq_of_beq_eq_true d
      simp only [Ctx.offOf]; omega
  · simp only [Ctx.offOf]; omega


theorem store_good (O : E.Ok P X F) (G : Γ.Ok E P) (n : Nat) (p a : V) : Good F σ (store E n p a s) fun w =>
    ∀ x y, p.Is Γ σ s x → a.Is Γ σ s y → Writes Γ σ E s w fun m K => ∃ q l, x = .ptr q ∧ encode n y = some l ∧
      m.room q l.length n = true ∧ l.all (·.before (q.blk + 1)) = true ∧ K (m.write q l) := by
  unfold store
  refine (num_good a).bind' fun u => .check' fun hu => ?_
  rw [Nat.blt_eq] at hu
  split
  · rename_i j st lo hi off ex
    refine .some?' fun o eo => .check' fun c => .pure' fun ha x y hp hy v m h => ?_
    rw [Bool.and_eq_true] at c
    obtain ⟨rfl, c1, c2, c3, c4⟩ := fits_iff c.1
    obtain ⟨k, rfl, hk⟩ := ha _ _ _ hy
    obtain ⟨q, rfl, A⟩ := hp.2 (objOf_live eo)
    obtain ⟨pl, ce⟩ := objOf_rel O G h eo
    have al := mul_div_of c1
    refine ⟨q, _, rfl, encode_int _ _, ?_, bytes_before _ _, write_rel G h eo c.2 A (by simp; omega) ?_⟩
    · rw [Mem.room_iff, A.1]
      exact ⟨A.ok pl h.frame c2 (by simpa using c3) c4 (.inr ⟨rfl, c1⟩), pl.opened c.2⟩
    · refine ce.write (L := [u]) (by rw [al]; exact A.2.1) (by simp) (by simp; omega) fun t a e => ?_
      cases t with
      | succ t => cases e
      | zero =>
        cases e
        exact ⟨k, hk, A.1 ▸ has_write (Nat.lt_of_le_of_lt hk.2 hu) (A.inside pl (by omega))⟩
  · rename_i j st lo hi z k c ex mov
    refine .some?' fun o eo => .some?' fun mm em => .check' fun hc => .some?' fun l el => (muxRows_good _ _ _ _).bind' fun r =>
      .pure' fun hr ha x y hp hy v m h => ?_
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    obtain ⟨out, rfl⟩ := hc
    obtain ⟨c1, -, c2, c0, c3, c5, c4⟩ := rows_some em
    obtain ⟨w, rfl, hw⟩ := ha _ _ _ hy
    obtain ⟨q, i, rfl, ⟨ei, hi⟩, A⟩ := hp.2 (objOf_live eo)
    obtain ⟨pl, ce⟩ := objOf_rel O G h eo
    obtain ⟨l1, l2⟩ := cellsAt_some el
    obtain ⟨r1, r2⟩ := hr (by omega)
    obtain ⟨d1, d2, d3⟩ := c4 i (by omega)
    have al := row_index (i := i) c1 c2
    have k0 : 0 < k / o.ew := Nat.pos_of_ne_zero fun z => by have := mul_div_of c2; rw [z] at this; omega
    have old : ∀ x a n, x ≠ c / o.ew + k / o.ew * i → Has m (Γ.blkOf (.obj j st)) (Γ.offOf (.obj j st) + o.ew * x) o.ew n → a = n →
        Has (m.write q (bytes (le o.ew w))) (Γ.blkOf (.obj j st)) (Γ.offOf (.obj j st) + o.ew * x) o.ew n := fun x _ n ne hn _ =>
      hn.congr fun t ht => cell_out (.inr (by
        have := elem_apart ne ht
        rw [A.2.1, ← al]; simp only [length_bytes, length_le]; omega))
    refine ⟨q, _, rfl, encode_int _ _, ?_, bytes_before _ _, write_rel G h eo out A (by simp; omega) fun x a e => ?_⟩
    · rw [Mem.room_iff, A.1]
      exact ⟨A.ok pl h.frame d1 (by simpa using d2) d3 (.inr ⟨rfl, by rw [← al]; simp⟩), pl.opened out⟩
    · rcases setCells_get k0 e with ⟨t, rfl, e2⟩ | ⟨e1, e2⟩
      · obtain ⟨d, ed, hd⟩ := r2 t a e2
        obtain ⟨b1, n, b2, b3⟩ := ce _ _ (l2 t d ed)
        rw [← ei, Nat.zero_add] at hd
        by_cases it : i = t
        · subst it
          refine ⟨b1, w, hd w (by simpa using hw), ?_⟩
          show Has _ _ (_ + o.ew * _) o.ew w
          rw [al, ← A.1, ← A.2.1]
          exact has_write (Nat.lt_of_le_of_lt hw.2 hu) (A.inside pl (by omega))
        · exact ⟨b1, n, hd n (by simpa [it] using b2),
            old _ n n (fun z => it (Nat.eq_of_mul_eq_mul_left k0 (by omega))) b3 rfl⟩
      · obtain ⟨b1, n, b2, b3⟩ := ce _ _ e1
        exact ⟨b1, n, b2, old _ n n (e2 i (by omega)) b3 rfl⟩
  · exact .fail'


theorem fill_good (O : E.Ok P X F) (G : Γ.Ok E P) (p a n : V) : Good F σ (fill E p a n s) fun w =>
    ∀ x y z, p.Is Γ σ s x → a.Is Γ σ s y → n.Is Γ σ s z → Writes Γ σ E s w fun m K => ∃ q c k, x = .ptr q ∧ y = .int c ∧ z = .int k ∧
      m.room q k 1 = true ∧ K (m.write q (.replicate k (.byte (UInt8.ofNat c)))) := by
  unfold fill
  split
  · rename_i j st lo hi off ex k
    refine .some?' fun o eo => .check' fun c => .pure' fun x y z hp hy hz v m h => ?_
    rw [Bool.and_eq_true] at c
    obtain ⟨c1, c0, c2, c3, c4⟩ := spans_iff c.1
    cases hy; cases hz
    obtain ⟨q, rfl, A⟩ := hp.2 (objOf_live eo)
    obtain ⟨pl, ce⟩ := objOf_rel O G h eo
    have al := mul_div_of c1
    have ak := mul_div_of c0
    refine ⟨q, 0, k, rfl, rfl, rfl, ?_, write_rel G h eo c.2 A (by simp; omega) ?_⟩
    · rw [Mem.room_iff, A.1]
      exact ⟨A.ok pl h.frame c2 c3 c4 (.inl rfl), pl.opened c.2⟩
    · refine .same (lay_list _ _ _ _) (ce.write (by rw [al]; exact A.2.1) (by simp [ak]) (by simp; omega) fun t a e => ?_)
      obtain ⟨ht, rfl⟩ := List.getElem?_eq_some_iff.1 e
      simp only [List.length_replicate] at ht
      have := Nat.mul_le_mul_left o.ew (show t + 1 ≤ k / o.ew from ht)
      rw [Nat.mul_add, ak] at this
      refine ⟨0, by simp [Num.Is, den_cst_eq], Nat.pow_pos (by omega), fun i hi => ?_⟩
      rw [← A.1, Nat.add_assoc, cell_in (by simpa using A.inside pl (by omega)) (by simp; omega)]
      simp [List.getD, show o.ew * t + i < k by omega]
  · exact .fail'


theorem copy_good (O : E.Ok P X F) (G : Γ.Ok E P) (over : Bool) (d p n : V) : Good F σ (copy E over d p n s) fun w =>
    ∀ x y z, d.Is Γ σ s x → p.Is Γ σ s y → n.Is Γ σ s z → Writes Γ σ E s w fun m K => ∃ q q' k, x = .ptr q ∧ y = .ptr q' ∧ z = .int k ∧
      (over || q.apart k q' k) = true ∧ m.ok q' k 1 = true ∧ m.room q k 1 = true ∧
      (m.read q' k).all (·.before (q.blk + 1)) = true ∧ K (m.write q (m.read q' k)) := by
  unfold copy
  split
  · rename_i j st lo hi off ex r lo' hi' z k c ex' mov n
    refine .some?' fun o eo => .some?' fun o' eo' => .some?' fun mm em => .check' fun hc => (selRows_good _ _ _ _ _ _).bind' fun l =>
      .pure' fun hl x y w hd hp hn v m h => ?_
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    obtain ⟨⟨⟨sp, out⟩, ew⟩, sep⟩ := hc
    obtain ⟨c1, c0, c2, c3, c4⟩ := spans_iff sp
    obtain ⟨r1, -, r2, -, r3, -, r4⟩ := rows_some em
    cases hn
    obtain ⟨q, rfl, A⟩ := hd.2 (objOf_live eo)
    obtain ⟨q', i, rfl, ⟨ei, hi⟩, B⟩ := hp.2 (objOf_live eo')
    obtain ⟨pl, ce⟩ := objOf_rel O G h eo
    obtain ⟨pl', ce'⟩ := objOf_rel O G h eo'
    rw [← ei] at hl
    obtain ⟨l1, l2⟩ := hl (by omega)
    obtain ⟨d1, d2, d3⟩ := r4 i (by omega)
    have al := mul_div_of c1
    have ak := mul_div_of c0
    have src : ∀ t a, l[t]? = some a → ∃ n, a.Is σ n ∧ Has m q'.blk (q'.off + o.ew * t) o.ew n := fun t a e => by
      obtain ⟨b, e1, e2, e3⟩ := l2 t a e
      obtain ⟨-, n, n1, n2⟩ := ce' _ _ e1
      have := n2.1
      refine ⟨n, ⟨by rw [e2]; exact n1.1, by omega⟩, ?_⟩
      rw [← ew] at n2 r1 r2
      rw [B.1, B.2.1, ← row_index (i := i) r1 r2, Nat.add_assoc, ← Nat.mul_add, Nat.add_right_comm]; exact n2
    refine ⟨q, q', n, rfl, rfl, rfl, ?_, B.ok pl' h.frame d1 d2 d3 (.inl rfl), ?_,
      all_before c0 pl.1 fun t ht => (src t _ (List.getElem?_eq_getElem (l1 ▸ ht))).imp fun _ z => z.2,
      write_rel G h eo out A (by simp; omega) ?_⟩
    · cases over
      · have := sepRanges_sound O G h eo eo' (x := 0) (y := 0) (n := o.len) (k := o'.len) (by omega) (by omega) (by rw [out]; exact sep)
        exact apart_of (by rw [A.1, B.1, A.2.1, B.2.1]; omega)
      · rfl
    · rw [Mem.room_iff, A.1]
      exact ⟨A.ok pl h.frame c2 c3 c4 (.inl rfl), pl.opened out⟩
    · refine ce.write (by rw [al]; exact A.2.1) (by simp [l1, ak]) (by simp; omega) fun t a e => ?_
      have := Nat.mul_le_mul_left o.ew (show t + 1 ≤ n / o.ew from l1 ▸ (List.getElem?_eq_some_iff.1 e).1)
      rw [Nat.mul_add, ak] at this
      exact (src t a e).imp fun _ z => ⟨z.1, A.1 ▸ z.2.copy (by omega) (A.inside pl (by omega))⟩
  · rename_i j st lo hi off ex r lo' hi' off' ex' n
    refine .some?' fun o eo => .some?' fun o' eo' => .check' fun hc => .check' fun el => .pure' fun x y w hd hp hn v m h => ?_
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    obtain ⟨⟨⟨⟨sp, sp'⟩, out⟩, ew⟩, sep⟩ := hc
    obtain ⟨c1, c0, c2, c3, c4⟩ := spans_iff sp
    obtain ⟨r1, -, d1, d2, d3⟩ := spans_iff sp'
    cases hn
    obtain ⟨q, rfl, A⟩ := hd.2 (objOf_live eo)
    obtain ⟨q', rfl, B⟩ := hp.2 (objOf_live eo')
    obtain ⟨pl, ce⟩ := objOf_rel O G h eo
    obtain ⟨pl', ce'⟩ := objOf_rel O G h eo'
    obtain ⟨l, ⟨l1, l2⟩, l3⟩ := paste_list el o.cells (off / o.ew)
    have al := mul_div_of c1
    have ak := mul_div_of c0
    have src : ∀ t a, l[t]? = some a → ∃ n, a.Is σ n ∧ Has m q'.blk (q'.off + o.ew * t) o.ew n := fun t a e => by
      obtain ⟨-, n, n1, n2⟩ := ce' _ _ (l2 t a e)
      rw [← ew] at n2 r1
      rw [Nat.one_mul, Nat.mul_add, mul_div_of r1, ← Nat.add_assoc, ← B.1, ← B.2.1] at n2
      exact ⟨n, n1, n2⟩
    refine ⟨q, q', n, rfl, rfl, rfl, ?_, B.ok pl' h.frame d1 d2 d3 (.inl rfl), ?_,
      all_before c0 pl.1 fun t ht => (src t _ (List.getElem?_eq_getElem (l1 ▸ ht))).imp fun _ z => z.2,
      write_rel G h eo out A (by simp; omega) ?_⟩
    · cases over
      · have := sepRanges_sound O G h eo eo' (x := off) (y := off') (n := n) (k := n) (by omega) (by omega) (by rw [out]; exact sep)
        exact apart_of (by rw [A.1, B.1, A.2.1, B.2.1]; omega)
      · rfl
    · rw [Mem.room_iff, A.1]
      exact ⟨A.ok pl h.frame c2 c3 c4 (.inl rfl), pl.opened out⟩
    · refine .same l3 (ce.write (by rw [al]; exact A.2.1) (by simp [l1, ak]) (by simp; omega) fun t a e => ?_)
      have := Nat.mul_le_mul_left o.ew (show t + 1 ≤ n / o.ew from l1 ▸ (List.getElem?_eq_some_iff.1 e).1)
      rw [Nat.mul_add, ak] at this
      exact (src t a e).imp fun _ z => ⟨z.1, A.1 ▸ z.2.copy (by omega) (A.inside pl (by omega))⟩
  · exact .fail'


theorem apart_sound (O : E.Ok P X F) (G : Γ.Ok E P) (h : Rel Γ σ s v m) {p n q k : V} (e : apart E s p n q k = true) {x y z w}
    (hp : p.Is Γ σ s x) (hn : n.Is Γ σ s y) (hq : q.Is Γ σ s z) (hk : k.Is Γ σ s w) :
    ∃ a i b j, x = .ptr a ∧ y = .int i ∧ z = .ptr b ∧ w = .int j ∧ a.apart i b j = true := by
  unfold apart at e
  split at e
  case h_2 => cases e
  split at e
  case h_2 => cases e
  rename_i oa ob ea eb
  obtain ⟨a, rfl, A⟩ := hp.2 (objOf_live ea)
  obtain ⟨b, rfl, B⟩ := hq.2 (objOf_live eb)
  have blk : ∀ i j, sepBlocks E _ _ (oa.out || ob.out) = true → a.apart i b j = true := fun _ _ c =>
    apart_of (.inl (by rw [A.1, B.1]; exact sepBlocks_sound O G h ea eb c))
  split at e
  · cases hn; cases hk
    refine ⟨a, _, b, _, rfl, rfl, rfl, rfl, ?_⟩
    rw [Bool.or_eq_true] at e
    refine e.elim (blk _ _) fun c => apart_of ?_
    simp only [Bool.and_eq_true, Nat.ble_eq] at c
    rw [A.1, B.1, A.2.1, B.2.1]
    exact sepRanges_sound O G h ea eb c.1.1 c.1.2 c.2
  · obtain ⟨_, -, rfl⟩ := hn; obtain ⟨_, -, rfl⟩ := hk; exact ⟨a, _, b, _, rfl, rfl, rfl, rfl, blk _ _ e⟩
  · obtain ⟨_, -, rfl⟩ := hn; cases hk; exact ⟨a, _, b, _, rfl, rfl, rfl, rfl, blk _ _ e⟩
  · cases hn; obtain ⟨_, -, rfl⟩ := hk; exact ⟨a, _, b, _, rfl, rfl, rfl, rfl, blk _ _ e⟩
  · cases e


theorem probe_sound (O : E.Ok P X F) (G : Γ.Ok E P) (h : Rel Γ σ s v m) {r lo hi off ex o x k} (e : objOf E s r = some o)
    (h1 : lo ≤ off) (h2 : off + k ≤ hi) (h3 : hi ≤ o.len) (h4 : k = 1 ∨ k = o.ew ∧ off % o.ew = 0) (hp : (V.ptr r lo hi off ex).Is Γ σ s x) :
    ∃ q, x = .ptr q ∧ m.ok q k k = true := 
  let ⟨q, e1, A⟩ := hp.2 (objOf_live e)
  ⟨q, e1, A.ok (objOf_rel O G h e).1 h.frame h1 h2 h3 h4⟩

theorem birth_some {n al a} (e : birth n al s = some (a, t)) : 0 < al ∧ al % min al 8 = 0 ∧ a = .ptr (.obj s.top s.fresh) 0 n 0 true ∧
    t = { s with objs := s.objs.set s.top ⟨s.fresh, min al 8, n, true, .nil⟩, top := s.top + 1, fresh := s.fresh + 1 } := by
  simp only [birth] at e
  generalize ec : (_ && _) = c at e
  cases c <;> cases e
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at ec
  exact ⟨ec.1, ec.2, rfl, rfl⟩




theorem birth_le {n al a} (e : birth n al s = some (a, t)) : Le F s t ∧ t.top = s.top + 1 ∧ t.b = s.b ∧ t.fault = s.fault := by
  obtain ⟨-, -, -, rfl⟩ := birth_some e
  refine ⟨⟨Bld.le_refl _, fun _ h => h, Nat.le_succ _, fun r k l => ?_⟩, rfl, rfl, rfl⟩
  cases r with
  | glob g => trivial
  | obj j st =>
    obtain ⟨a, o, b, c⟩ := l
    simp only [Trie.get_set] at a b
    split at b
    · cases b; exact absurd k (by simp only [S.Known]; simp only at c; omega)
    · exact ⟨by omega, o, b, c⟩

theorem birth_rel {n al a} (e : birth n al s = some (a, t)) (h : Rel Γ σ s v m) :
    Rel Γ σ t v (m.push ⟨.replicate n .unset, true, al, none⟩) ∧ a.Is Γ σ t (.ptr ⟨m.size, 0, n, 0⟩) := by
  have l := (birth_le (F := ⟨fun _ _ => [], fun _ _ => True⟩) e).1
  obtain ⟨h1, h2, rfl, rfl⟩ := birth_some e
  have hm := h.size
  have d : ¬s.top < Γ.nArg := by omega
  have eb : ∀ st, Γ.blkOf (.obj s.top st) = m.size := fun _ => by simp only [Ctx.blkOf, d, if_false]; omega
  have eo : ∀ st, Γ.offOf (.obj s.top st) = 0 := fun _ => by simp only [Ctx.offOf, d, if_false]
  refine ⟨⟨⟨h.vars.1, fun x a ex => ⟨(h.vars.2 x a ex).1, (h.vars.2 x a ex).2.mono l⟩⟩, ⟨by simp only; omega, by simp only [Mem.size_push]; omega⟩,
    fun b hb => ?_, fun i hi => ?_, h.nz⟩, Nat.lt_succ_self _, fun _ => ⟨_, rfl, (eb _).symm, by simp [eo], by simp, by simp [eo], .inl (by simp [eo]), nofun⟩⟩
  · have g := get_push m ⟨.replicate n .unset, true, al, none⟩ (show b < m.size by omega)
    exact ⟨(shape_of g).trans (h.frame b hb).1, fun o ho => (cell_of g o).trans ((h.frame b hb).2 o ho)⟩
  · simp only [Trie.get_set]
    split
    · subst i
      refine ⟨_, rfl, Nat.lt_succ_self _, ⟨by simp only; omega, by simp [eb], by simp [eb, eo, Mem.extent_push], ?_, ?_, by simp [d]⟩, ?_⟩
      · simp [eb, eo, Mem.aligned_push, Block.aligned, h2]
      · simp [eb, Mem.opened_push]
      · intro _ _ z; simp at z
    · obtain ⟨o, a, b, c, f⟩ := h.objs i (by simp only at hi; omega)
      have g := get_push m ⟨.replicate n .unset, true, al, none⟩ c.2.1
      exact ⟨o, a, Nat.lt_succ_of_lt b, c.congr (shape_of g) rfl rfl rfl, f.congr fun _ _ => cell_of g _⟩


theorem setVar_le {x a u} (e : setVar x a s = some (u, t)) : Le F s t ∧ t.top = s.top := by
  simp only [setVar] at e
  cases c : Nat.blt x s.nvars <;> rw [c] at e <;> cases e
  exact ⟨⟨Bld.le_refl _, fun _ h => h, Nat.le_refl _, fun r _ k => by cases r <;> exact k⟩, rfl⟩

theorem setVar_rel {x a u y} (e : setVar x a s = some (u, t)) (h : Rel Γ σ s v m) (k : a.Is Γ σ s y) :
    x < v.size ∧ Rel Γ σ t (v.setIfInBounds x y) m := by
  have l := (setVar_le (F := ⟨fun _ _ => [], fun _ _ => True⟩) e).1
  simp only [setVar] at e
  cases c : Nat.blt x s.nvars <;> rw [c] at e <;> cases e
  have hx : x < v.size := h.vars.1 ▸ Nat.blt_eq.mp c
  refine ⟨hx, ⟨by simpa using h.vars.1, fun z b ez => ?_⟩, h.size, h.frame, h.objs, h.nz⟩
  simp only [Trie.get_set] at ez
  split at ez
  · cases ez; subst z
    exact ⟨Nat.blt_eq.mp c, by simpa [hx] using k.mono l⟩
  · rename_i ne
    refine ⟨(h.vars.2 z b ez).1, ?_⟩
    simpa [Array.getElem?_setIfInBounds_ne (Ne.symm ne)] using (h.vars.2 z b ez).2.mono l


/-- Values after the end of the objects from number `t.top` on. -/
theorem outlive_is (G : Γ.Ok E P) (hf : s.fresh ≤ t.fresh) (hl : ∀ r, t.Live r → s.Live r) (hk : Γ.nArg ≤ t.top) {a : V} {x : Val}
    (h : a.Is Γ σ s x) : a.Is Γ σ t (x.outlive (Γ.m0.size + (t.top - Γ.nArg))) := by
  replace h := h.move hf fun r _ => hl r
  have keep : ∀ {r lo hi off ex p}, t.Live r → Γ.At r lo hi off ex p → (Val.ptr p).outlive (Γ.m0.size + (t.top - Γ.nArg)) = .ptr p :=
    fun {r _ _ _ _ p} l A => by
      have : p.blk < Γ.m0.size + (t.top - Γ.nArg) := by
        rw [A.1]
        cases r with
        | glob g => have := A.2.2.2.2.2 g rfl; simp only [Ctx.blkOf]; omega
        | obj j st =>
          have := l.1
          simp only [Ctx.blkOf]; split
          · rename_i c; have := G.inside j _ (List.getElem?_eq_getElem c); omega
          · omega
      simp [Val.outlive, Val.before, this]
  cases a <;> simp only [V.Is] at h ⊢
  case k | test | fn | void => subst h; rfl
  case w | lin => obtain ⟨_, rfl, k⟩ := h; exact ⟨_, rfl, k⟩
  case far => obtain ⟨p, rfl, k⟩ := h; exact ⟨p, by simp [Val.outlive, Val.before, show p.blk < _ from Nat.lt_of_lt_of_le k.1.2.2.2.2.1 (Nat.le_add_right ..)], k⟩
  case least | cap => obtain ⟨_, k, rfl⟩ := h; exact ⟨_, k, rfl⟩
  case ix | d => obtain ⟨_, _, rfl, k⟩ := h; exact ⟨_, _, rfl, k⟩
  case less => obtain ⟨_, a, b, rfl⟩ := h; exact ⟨_, a, b, rfl⟩
  case ptr => exact ⟨h.1, fun l => let ⟨p, e, A⟩ := h.2 l; ⟨p, by rw [e, keep l A], A⟩⟩
  case row => exact ⟨h.1, fun l => let ⟨p, i, e, b, A⟩ := h.2 l; ⟨p, i, by rw [e, keep l A], b, A⟩⟩

theorem Rel.shrink (G : Γ.Ok E P) (h : Rel Γ σ s v m) {k : Nat} (hk : Γ.nArg ≤ k) (ht : k ≤ s.top) {vars nvars v'}
    (hv : Vars Γ σ { s with vars, nvars, top := k } vars nvars v') :
    Rel Γ σ { s with vars, nvars, top := k } v' (m.shrink (Γ.m0.size + (k - Γ.nArg))) := by
  have hm := h.size
  refine ⟨hv, ⟨hk, by simp; omega⟩, fun b hb => ?_, fun j hj => ?_, h.nz⟩
  · have g := get_shrink m (show b < Γ.m0.size + (k - Γ.nArg) by omega)
    exact ⟨(shape_of g).trans (h.frame b hb).1, fun o ho => (cell_of g o).trans ((h.frame b hb).2 o ho)⟩
  · obtain ⟨o, a, b, c, f⟩ := h.objs j (Nat.lt_of_lt_of_le hj ht)
    have g := get_shrink m (show Γ.blkOf (.obj j 0) < Γ.m0.size + (k - Γ.nArg) by
      simp only [Ctx.blkOf] at hj ⊢; split
      · rename_i c; have := G.inside j _ (List.getElem?_eq_getElem c); omega
      · omega)
    exact ⟨o, a, b, c.congr (shape_of g) rfl rfl rfl, f.congr fun _ _ => cell_of g _⟩

theorem live_down {k : Nat} (ht : k ≤ s.top) {vars nvars} (r : Ref) (l : S.Live { s with vars, nvars, top := k } r) : s.Live r := by
  cases r with
  | glob g => trivial
  | obj j st => exact ⟨Nat.lt_of_lt_of_le l.1 ht, l.2⟩

theorem pop_le {k u} (e : pop k s = some (u, t)) : Le F s t := by
  simp only [pop] at e
  cases c : Nat.ble k s.top <;> rw [c] at e <;> cases e
  exact ⟨Bld.le_refl _, fun _ h => h, Nat.le_refl _, fun r _ => live_down (Nat.ble_eq.mp c) r⟩

/-- The objects from number `k` on end. -/
theorem pop_rel {k u} (e : pop k s = some (u, t)) (hk : Γ.nArg ≤ k) (h : Rel Γ σ s v m) (G : Γ.Ok E P) :
    let b := Γ.m0.size + (k - Γ.nArg)
    Rel Γ σ t (v.map (·.outlive b)) (m.shrink b) ∧ ∀ (a : V) x, a.Is Γ σ s x → a.Is Γ σ t (x.outlive b) := by
  simp only [pop] at e
  cases c : Nat.ble k s.top <;> rw [c] at e <;> cases e
  have c := Nat.ble_eq.mp c
  have o : ∀ (a : V) x, a.Is Γ σ s x → a.Is Γ σ { s with top := k } (x.outlive (Γ.m0.size + (k - Γ.nArg))) := fun _ _ =>
    outlive_is (s := s) (t := { s with top := k }) G (Nat.le_refl _) (live_down c) hk
  refine ⟨h.shrink G hk c ⟨by simpa using h.vars.1, fun x a ex => ⟨(h.vars.2 x a ex).1, ?_⟩⟩, o⟩
  have hx : x < v.size := h.vars.1 ▸ (h.vars.2 x a ex).1
  simpa [hx] using o _ _ (h.vars.2 x a ex).2


theorem enter_le {G args old} (e : enter G args s = some (old, t)) : Le F s t ∧ old = (s.vars, s.nvars, s.top) := by
  simp only [enter] at e
  generalize (_ && _) = c at e
  cases c <;> cases e
  exact ⟨⟨Bld.le_refl _, fun _ h => h, Nat.le_refl _, fun r _ k => by cases r <;> exact k⟩, rfl⟩

theorem enter_rel {G args old xs} (e : enter G args s = some (old, t)) (h : Rel Γ σ s v m) (hl : xs.length = args.length)
    (k : ∀ x ∈ args.zip xs, x.1.Is Γ σ s x.2) : xs.length = G.params ∧ G.params ≤ G.vars ∧
      Rel Γ σ t (xs.toArray ++ Array.replicate (G.vars - G.params) .unset) m := by
  have l := (enter_le (F := ⟨fun _ _ => [], fun _ _ => True⟩) e).1
  simp only [enter] at e
  generalize ec : (_ && _) = c at e
  cases c <;> cases e
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at ec
  refine ⟨hl.trans ec.1, ec.2, ⟨by simp; omega, fun x a ex => ?_⟩, h.size, h.frame, h.objs, h.nz⟩
  simp only [Trie.get_ofList] at ex
  obtain ⟨hx, rfl⟩ := List.getElem?_eq_some_iff.1 ex
  have hx' : x < xs.length := hl ▸ hx
  refine ⟨by simp only; omega, ?_⟩
  have := k (args[x], xs[x]) (List.mem_iff_getElem.2 ⟨x, by simp; omega, by simp⟩)
  simpa [Array.getElem?_append_left, hx'] using this.mono l

theorem leave_le {old u} (e : leave old s = some (u, t)) : Le F s t := by
  simp only [leave] at e
  cases c : Nat.ble old.2.2 s.top <;> rw [c] at e <;> cases e
  exact ⟨Bld.le_refl _, fun _ h => h, Nat.le_refl _, fun r _ => live_down (Nat.ble_eq.mp c) r⟩

/-- `s0` is the state at the call, `v0` its variables. -/
theorem leave_rel {s0 : S} {v0 m0 u} (e : leave (s0.vars, s0.nvars, s0.top) s = some (u, t)) (h0 : Rel Γ σ s0 v0 m0) (l : Le F s0 s)
    (h : Rel Γ σ s v m) (G : Γ.Ok E P) :
    Rel Γ σ t v0 (m.shrink m0.size) ∧ ∀ (a : V) x, a.Is Γ σ s x → a.Is Γ σ t (x.outlive m0.size) := by
  simp only [leave] at e
  cases c : Nat.ble s0.top s.top <;> rw [c] at e <;> cases e
  have c := Nat.ble_eq.mp c
  rw [h0.size.2]
  exact ⟨h.shrink G h0.size.1 c ⟨h0.vars.1, fun x a ex => ⟨(h0.vars.2 x a ex).1,
      (h0.vars.2 x a ex).2.move (t := { s with vars := s0.vars, nvars := s0.nvars, top := s0.top }) l.fresh fun r k z => l.live r k (live_down c r z)⟩⟩,
    fun _ _ => outlive_is (s := s) (t := { s with vars := s0.vars, nvars := s0.nvars, top := s0.top }) G (Nat.le_refl _) (live_down c) h0.size.1⟩


def Alike (a b : Obj) : Prop := a.stamp = b.stamp ∧ a.ew = b.ew ∧ a.len = b.len ∧ a.out = b.out

theorem mergeObj_good (c : SV) (a b : Obj) : Good F σ (mergeObj c a b) fun r => Alike r a ∧ Alike r b ∧
    ∀ (Γ : Ctx) m f, Γ.Cells σ m f (if den σ c ≠ 0 then a else b) → Γ.Cells σ m f r :=
  .check' fun h => (mergeCells_good (mergeNum_good c) (fun a => by split <;> exact fun _ h => h) _ _ _ _ _).bind' fun t => .pure' fun k => by
    simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨h1, h2, h3, h4⟩, fun Γ m f z i r e => ?_⟩
    simp only [Cells.get_split] at e
    split at e
    · cases e
    obtain ⟨x, y, ex, ey, q⟩ := k i r (Nat.zero_le _) (by omega) e
    by_cases d : den σ c ≠ 0 <;> simp only [d, if_true, if_false, ne_eq, not_false_eq_true] at z q
    · obtain ⟨z1, n, z2, z3⟩ := z i x ex
      exact ⟨z1, n, q n z2, z3⟩
    · obtain ⟨z1, n, z2, z3⟩ := z i y ey
      rw [← h2] at z1 z3
      exact ⟨h3 ▸ z1, n, q n z2, z3⟩

theorem merge_good (c : SV) (y n : S) : Good F σ (merge c y n) fun r => y.top = n.top ∧ y.nvars = n.nvars ∧
    (∀ x a, r.1.get x = some a → ∃ a', (if den σ c ≠ 0 then y else n).vars.get x = some a' ∧
      ∀ Γ s v, a'.Is Γ σ s v → a.Is Γ σ s v) ∧
    (∀ j o, r.2.1.get j = some o → (∃ b, n.objs.get j = some b ∧ Alike o b) ∧
      ∃ a, (if den σ c ≠ 0 then y else n).objs.get j = some a ∧ Alike o a ∧ ∀ (Γ : Ctx) m f, Γ.Cells σ m f a → Γ.Cells σ m f o) ∧
    (∀ j, j < n.top → (r.2.1.get j).isSome) ∧ den σ r.2.2 = den σ (if den σ c ≠ 0 then y else n).fault :=
  .check' fun h => (mergeT_good (mergeV_good c) _ _ _).bind' fun vs => (mergeT_good (mergeObj_good c) _ _ _).bind' fun os =>
    (op_good _ _ _ _).bind' fun f => .pure' fun k3 k2 k1 => by
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨h1, h2, fun x a e => ?_, fun j o e => ?_, fun j hj => k2.2 j hj (allLive_spec h3 j (h1 ▸ hj)) (allLive_spec h4 j hj), ?_⟩
    · obtain ⟨-, a1, a2, e1, e2, q⟩ := k1.1 x a e
      split at q <;> rename_i d <;> simp only [d, if_true, if_false, ne_eq, not_false_eq_true]
      · exact ⟨a1, e1, q⟩
      · exact ⟨a2, e2, q⟩
    · obtain ⟨-, a1, a2, e1, e2, q1, q2, q⟩ := k2.1 j o e
      refine ⟨⟨a2, e2, q2⟩, ?_⟩
      split at q <;> rename_i d <;> simp only [d, if_true, if_false, ne_eq, not_false_eq_true]
      · exact ⟨a1, e1, q1, q⟩
      · exact ⟨a2, e2, q2, q⟩
    · show den σ f = _
      rw [k3]
      split <;> rename_i d
      · exact if_neg d
      · exact if_pos (Decidable.not_not.1 d)

/-- The stamps of a merge, whatever the nodes are. -/
theorem mergeT_from {α : Type} {f : α → α → BM α} {Q : α → α → Prop} (h : ∀ a b c r c', f a b c = some (r, c') → Q b r) {x y : Trie α} :
    ∀ {n b t b'}, mergeT f x y n b = some (t, b') → ∀ i r, t.get i = some r → ∃ b, y.get i = some b ∧ Q b r
  | 0, _, _, _, e => by cases e; simp
  | n + 1, _, _, _, e => by
    unfold mergeT at e
    cases ea : x.get n <;> cases eb : y.get n <;> simp only [ea, eb] at e
    rotate_right
    · rename_i a b
      obtain ⟨r, _, e1, e⟩ := bind_some e
      obtain ⟨t, _, e2, e⟩ := bind_some e
      obtain ⟨rfl, -⟩ := pure_some e
      intro i u eu
      rw [Trie.get_set] at eu
      split at eu
      · cases eu; subst i; exact ⟨b, eb, h _ _ _ _ _ e1⟩
      · exact mergeT_from h e2 i u eu
    all_goals exact mergeT_from h e

theorem merge_stamps {c y n b r b'} (e : merge c y n b = some (r, b')) {j o} (h : r.2.1.get j = some o) :
    ∃ x, n.objs.get j = some x ∧ o.stamp = x.stamp := by
  obtain ⟨_, _, -, e⟩ := bind_some e
  obtain ⟨_, _, -, e⟩ := bind_some e
  obtain ⟨_, _, e1, e⟩ := bind_some e
  obtain ⟨_, _, -, e⟩ := bind_some e
  obtain ⟨rfl, -⟩ := pure_some e
  refine mergeT_from (Q := fun b r => r.stamp = b.stamp) (fun a b c r c' e => ?_) e1 j o h
  obtain ⟨_, _, e1, e⟩ := bind_some e
  obtain ⟨_, _, -, e⟩ := bind_some e
  obtain ⟨rfl, -⟩ := pure_some e
  have := (check_some e1).1
  simp only [Bool.and_eq_true, Nat.beq_eq] at this
  exact this.1.1.1

/-- Both arms and their merge: the arm that is taken gives the state. -/
theorem branch_some {α : Type} {c : SV} {a b : SM α} {join : α → α → BM α} {r : α} (e : branch c a b join s = some (r, t))
    (ha : ∀ x y, a { s with nz := c :: s.nz } = some (x, y) → Le F { s with nz := c :: s.nz } y)
    (hb : ∀ s' x y, b s' = some (x, y) → Le F s' y) (hj : ∀ x z b r b', join x z b = some (r, b') → b.le b') :
    ∃ x y z n b1, a { s with nz := c :: s.nz } = some (x, y) ∧ b { s with b := y.b, fresh := y.fresh } = some (z, n) ∧
      join x z n.b = some (r, b1) ∧ b1.le t.b ∧ Le F s t ∧
      ∀ σ, Fine F σ t → (∀ a ∈ s.nz, den σ a ≠ 0) →
        let u := if den σ c ≠ 0 then y else n
        Fine F σ u ∧ ∀ Γ v m, Rel Γ σ u v m → Rel Γ σ t v m ∧ ∀ (a : V) x, a.Is Γ σ u x → a.Is Γ σ t x := by
  simp only [branch, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨⟨x, y⟩, e1, ⟨z, n⟩, e2, ⟨r', b1⟩, e3, ⟨w, b2⟩, e4, rfl, rfl⟩ := e
  simp only at e2 e3 e4
  have l1 := ha _ _ e1
  have l2 := hb _ _ _ e2
  have l3 := hj _ _ _ _ _ e3
  have g := fun σ => merge_good (F := F) (σ := σ) c y n _ _ _ e4
  have l4 := (g fun _ => 0).1
  have f1 : s.fresh ≤ y.fresh := l1.fresh
  have f2 : y.fresh ≤ n.fresh := l2.fresh
  have fine : ∀ σ, b2.Holds F σ → den σ w.2.2 = 0 → Fine F σ (if den σ c ≠ 0 then y else n) := fun σ h1 h2 => by
    refine ⟨?_, ((g σ).2 h1).2.2.2.2.2 ▸ h2⟩
    have := (h1.mono l4).mono l3
    split
    · exact this.mono l2.b
    · exact this
  refine ⟨x, y, z, n, b1, e1, e2, e3, l4, ⟨Bld.le_trans (Bld.le_trans l1.b l2.b) (Bld.le_trans l3 l4), fun σ h => ?_,
    Nat.le_trans f1 f2, fun r k l => ?_⟩, fun σ h nz => ⟨fine σ h.1 h.2, fun Γ v m R => ?_⟩⟩
  · have := fine σ h.1 h.2
    split at this
    · exact l1.fine σ this
    · exact ⟨(l2.fine σ this).1.mono l1.b, (l2.fine σ this).2⟩
  · cases r with
    | glob g => trivial
    | obj j st =>
      obtain ⟨a, o, b, d⟩ := l
      obtain ⟨u, eu, f⟩ := merge_stamps e4 b
      exact l2.live (.obj j st) (Nat.lt_of_lt_of_le k f1) ⟨a, u, eu, f ▸ d⟩
  · obtain ⟨g1, g2, g3, g4, g5, -⟩ := (g σ).2 h.1
    generalize eu : (if den σ c ≠ 0 then y else n) = u at R g3 g4 ⊢
    have u1 : u.top = n.top ∧ u.nvars = n.nvars ∧ u.fresh ≤ n.fresh := by
      subst eu; split
      · exact ⟨g1, g2, f2⟩
      · exact ⟨rfl, rfl, Nat.le_refl _⟩
    have mv : ∀ (a : V) x, a.Is Γ σ u x →
        a.Is Γ σ { n with b := b2, vars := w.1, objs := w.2.1, fault := w.2.2, nz := s.nz } x := fun a x k =>
      k.move (t := { n with b := b2, vars := w.1, objs := w.2.1, fault := w.2.2, nz := s.nz }) u1.2.2 fun r _ l => by
        cases r with
        | glob g => trivial
        | obj j st =>
          obtain ⟨a, o, b, d⟩ := l
          obtain ⟨-, q, eq, f, -⟩ := g4 j o b
          exact ⟨u1.1 ▸ a, q, eq, f.1 ▸ d⟩
    refine ⟨⟨⟨u1.2.1 ▸ R.vars.1, fun x a ex => ?_⟩, u1.1 ▸ R.size, R.frame, fun j hj => ?_, nz⟩, mv⟩
    · obtain ⟨a', ea, q⟩ := g3 x a ex
      exact ⟨u1.2.1 ▸ (R.vars.2 x a' ea).1, q _ _ _ (mv _ _ (R.vars.2 x a' ea).2)⟩
    · obtain ⟨o, eo⟩ := Option.isSome_iff_exists.1 (g5 j hj)
      obtain ⟨-, q, eq, f, k⟩ := g4 j o eo
      obtain ⟨q', eq', a1, a2, a3⟩ := R.objs j (u1.1 ▸ hj)
      cases eq.symm.trans eq'
      exact ⟨o, eo, f.1 ▸ Nat.lt_of_lt_of_le a1 u1.2.2, a2.congr rfl f.2.1 f.2.2.1 f.2.2.2, k _ _ _ a3⟩


theorem Rel.yes {c : SV} (h : Rel Γ σ s v m) (k : den σ c ≠ 0) : Rel Γ σ { s with nz := c :: s.nz } v m := ⟨⟨h.vars.1, fun x a e => ⟨(h.vars.2 x a e).1, (h.vars.2 x a e).2.move (Nat.le_refl _) fun r _ k => by cases r <;> exact k⟩⟩,
   h.size, h.frame, h.objs, fun a ha => (List.mem_cons.1 ha).elim (· ▸ k) (h.nz a)⟩

theorem Rel.no {b : Bld} {f : Nat} (h : Rel Γ σ s v m) (k : s.fresh ≤ f) : Rel Γ σ { s with b, fresh := f } v m := ⟨⟨h.vars.1, fun x a e => ⟨(h.vars.2 x a e).1, (h.vars.2 x a e).2.move k fun r _ k => by cases r <;> exact k⟩⟩,
   h.size, h.frame, fun j hj => let ⟨o, a, b, c⟩ := h.objs j hj; ⟨o, a, Nat.lt_of_lt_of_le b k, c⟩, h.nz⟩


theorem globsOf_ok {g o} (e : (globsOf P.data 0).get g = some o) (Γ : Ctx) (σ m) (h0 : P.Loaded Γ.m0) (h : P.Loaded m) :
    Γ.Placed m (.glob g) o ∧ Γ.Cells σ m (.glob g) o := by
  obtain ⟨d, -, ed, e⟩ := globsOf_get e
  have e0 := h0 g d ed
  have e1 := h g d ed
  simp only [globOf, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, guard] at e
  obtain ⟨_, c, l, el, rfl⟩ := e
  split at c
  case isFalse => cases c
  clear c
  rename_i c
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at c
  obtain ⟨l1, l2⟩ := initNums_some (σ := σ) (Nat.min_le_right ..) el
  refine ⟨⟨by simp only; omega, (Array.getElem?_eq_some_iff.1 e1).1, ?_, ?_, rfl, (Array.getElem?_eq_some_iff.1 e0).1, rfl, ?_, ?_⟩,
    fun i a ea => ?_⟩
  · simp [Ctx.blkOf, Ctx.offOf, Mem.extent, e1, -List.length_flatMap, l1]
  · simp [Ctx.blkOf, Ctx.offOf, Mem.aligned, e1, Block.aligned, c.2]
  · simp [Mem.opened, e1]
  · simp [Mem.extent, e1, -List.length_flatMap, l1]
  · rcases setCells_get Nat.one_pos ea with ⟨j, rfl, e2⟩ | ⟨e2, -⟩
    · obtain ⟨x, x1, x2, x3⟩ := l2 j a e2
      have := Nat.mul_le_mul_left (min d.1 8) (show j + 1 ≤ l.length from (List.getElem?_eq_some_iff.1 e2).1)
      refine ⟨by simpa [Nat.mul_comm] using this, x, x1, x2, fun t ht => ?_⟩
      simp only [Ctx.blkOf, Ctx.offOf, Mem.cell, e1, Nat.zero_add, Nat.one_mul, Option.bind_some, List.getElem?_toArray, x3 t ht, Option.getD_some]
    · simp at e2


theorem resolve_is (G : Γ.Ok E P) (h : Rel Γ σ s v m) {a e z r p} (c : resolve E s a e z = some r) (hp : Γ.Far a p) :
    ∃ ew : Nat, (∀ k, z = some k → k = ew) ∧ 0 < ew ∧ 0 ≤ e.eval Γ.nu ∧ ew * (e.eval Γ.nu).toNat < (Γ.reg a).2.2 ∧ (Γ.reg a).2.2 < 2 ^ 63 ∧
      r.Is Γ σ s (.ptr { p with off := p.off + ew * (e.eval Γ.nu).toNat }) := by
  obtain ⟨⟨⟨a', o'⟩, j⟩, hm, c⟩ := List.exists_of_findSome?_eq_some c
  obtain ⟨o, ho, c⟩ := Option.bind_eq_some_iff.1 c
  simp only at c ho
  generalize hc : (_ && _) = q at c
  cases q <;> cases c
  simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq, decide_eq_true_eq, Nat.blt_eq] at hc
  obtain ⟨⟨⟨⟨⟨rfl, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩ := hc
  obtain ⟨l, e1, e2⟩ := objOf_obj ho
  obtain ⟨o1, e3, st, pl, _⟩ := h.objs j l
  cases e1.symm.trans e3
  have jn : j < Γ.nArg := G.nArg ▸ c5
  have sh := pl.2.2.2.2.2
  simp only [jn, ite_true] at sh
  obtain ⟨w1, w2, w3, w4, w5⟩ := G.wins j a' o' _ (by simpa using List.mem_zipIdx_iff_getElem?.1 hm) sh
  simp only at w3 w4
  have ev : e.eval Γ.nu = o'.eval Γ.nu + (e.c - o'.c).toNat := by simp only [ProcC.At.eval, c1]; omega
  have tn : (e.eval Γ.nu).toNat = (o'.eval Γ.nu).toNat + (e.c - o'.c).toNat := by omega
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hp
  refine ⟨o.ew, fun k hk => by subst hk; exact (Nat.eq_of_beq_eq_true c4).symm, pl.1, by omega,
    by rw [tn, Nat.mul_add, Nat.mul_comm _ (_ - _ : Int).toNat]; omega, w5, by show 0 < s.fresh; omega, fun _ => ⟨_, rfl, ?_⟩⟩
  simp only [Ctx.At, Ctx.blkOf, Ctx.offOf, jn, ite_true]
  refine ⟨f1.trans w1.symm, by rw [tn, Nat.mul_add, Nat.mul_comm _ (_ - _ : Int).toNat]; omega, by omega, by omega, .inr ⟨trivial, f5, f6⟩, nofun⟩

theorem near_is (G : Γ.Ok E P) (h : Rel Γ σ s v m) {a r x} (c : near E s a = some r) (k : a.Is Γ σ s x) : r.Is Γ σ s x := by
  unfold near at c
  split at c
  · obtain ⟨p, rfl, hp, _⟩ := k
    obtain ⟨ew, _, _, _, _, _, z⟩ := resolve_is G h c hp
    simpa [ProcC.At.eval] using z
  · cases c; exact k

theorem farStep_is (G : Γ.Ok E P) (h : Rel Γ σ s v m) {a z u i r p y} (c : farStep E s a z u i = some r) (hp : Γ.Far a p)
    (k : i.Is Γ σ s y) : ∃ n, y = .int n ∧ (p.lo : Int) ≤ p.off + z * u.val n ∧ p.off + z * u.val n ≤ p.hi ∧
      r.Is Γ σ s (.ptr { p with off := (p.off + z * u.val n).toNat }) := by
  have fin : ∀ n e, 0 < z → resolve E s a e z.toNat = some r → (0 ≤ e.eval Γ.nu → e.eval Γ.nu < 2 ^ 63 → u.val n = e.eval Γ.nu) →
      (p.lo : Int) ≤ p.off + z * u.val n ∧ p.off + z * u.val n ≤ p.hi ∧ r.Is Γ σ s (.ptr { p with off := (p.off + z * u.val n).toNat }) :=
    fun n e z0 c q => by
      obtain ⟨ew, e1, e2, e3, e4, e5, e6⟩ := resolve_is G h c hp
      obtain rfl := e1 _ rfl
      have := Nat.le_mul_of_pos_left (e.eval Γ.nu).toNat e2
      have m : z * e.eval Γ.nu = (z.toNat * (e.eval Γ.nu).toNat : Nat) := by
        rw [Int.natCast_mul, Int.toNat_of_nonneg e3, Int.toNat_of_nonneg (Int.le_of_lt z0)]
      obtain ⟨_, _, f3, f4, _⟩ := hp
      rw [q e3 (by omega), m]
      exact ⟨by omega, by omega, e6⟩
  unfold farStep at c
  split at c
  · cases q : decide (0 < z) <;> simp only [q, cond_true, cond_false, reduceCtorEq] at c
    exact ⟨_, k, fin _ _ (of_decide_eq_true q) c fun _ _ => by simp [ProcC.At.eval]⟩
  · generalize hc : (_ && _) = q at c
    cases q <;> simp only [cond_true, cond_false, reduceCtorEq] at c
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, Bool.not_eq_true'] at hc
    obtain ⟨n, rfl, k1, k2⟩ := k
    have := k1.1 ▸ (den σ _).isLt
    exact ⟨n, rfl, fin _ _ hc.1.1 c fun _ _ => by rw [Ty.val_unsigned hc.2]; omega⟩
  · cases c

end NistP.Edge.Sym
