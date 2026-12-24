import NistP.Machine.Safe.OpSound
import NistP.Machine.Safe.Check
import Mathlib.Data.Nat.ModEq
import Isa.ReachLemmas
import Isa.Sym.EvalSound
/-! # Soundness of the abstract steps -/
namespace Isa.Safe
open Isa.Core X86 Sym

structure Cfg.WF (g : Cfg) (cx : Cx) : Prop where
  loaded : Loaded cx.env g.p
  outer : Outer cx.env g.p g.c cx.β g.nD g.rs g.al
  rs : g.rs = g.c.all g.p
  al : g.al.Ok cx.β
  code : ∀ i, (g.sems.get i).bind (·.get) = g.p.code[i]?.bind sem
  data : ∀ j, g.data.get j = (g.p.data[j]?).map fun d => (d.size, Trie.ofList d.words)
  sums : ∀ i l, g.sums.get i = some l → ∀ u ∈ l, u.Usable cx.env g.p ∧ u.c.tidy g.nD u.nOut = true

def cellOf (m : Trie (Trie AV)) (b k : Nat) : Option AV := (m.get b).bind (·.get k)

def CellsAre (g : Cfg) (cx : Cx) (γ : Nat → W) (n : Nat) (m : Trie (Trie AV)) (mem : Mem) : Prop :=
  ∀ b k v, cellOf m b k = some v → accOk g.rs b (8 * k) 8 false = true ∧ v.Is cx γ n (wd cx.β mem b (8 * k))

def RegsAre (cx : Cx) (γ : Nat → W) (n : Nat) (t : Trie AV) (reg : Loc → W) : Prop :=
  ∀ l, ((t.get l).getD .top).Is cx γ n (reg l)

structure Rel (g : Cfg) (cx : Cx) (r0 : Loc → W) (γ : Nat → W) (S : St) (s : State) : Prop where
  names : S.N.Ok cx γ
  regs : RegsAre cx γ S.N.next S.regs s.reg
  cells : CellsAre g cx γ S.N.next S.cells s.mem
  rip : S.rip.Is cx γ S.N.next s.rip
  data : DataIn g.p cx.β s.mem
  high : ∀ l, Loc.count ≤ l → s.reg l = r0 l

variable {g : Cfg} {cx : Cx} {γ γ' : Nat → W} {n n' : Nat} {N : Names} {S : St} {s : State} {r0 : Loc → W}

theorem RegsAre.ext {t reg} (h : RegsAre cx γ n t reg) (e : Ext γ n γ' n') : RegsAre cx γ' n' t reg := fun l => (h l).ext e

theorem CellsAre.ext {m mem} (h : CellsAre g cx γ n m mem) (e : Ext γ n γ' n') : CellsAre g cx γ' n' m mem :=
  fun b k v c => ⟨(h b k v c).1, (h b k v c).2.ext e⟩

theorem RegsAre.set {t reg l v x} (h : RegsAre cx γ n t reg) (i : AV.Is cx γ n v x) :
    RegsAre cx γ n (t.set l v) fun y => if y = l then x else reg y := fun y => by
  rw [Trie.get_set]; dsimp only; split
  · exact i
  · exact h y

theorem RegsAre.erase {t reg l x} (h : RegsAre cx γ n t reg) :
    RegsAre cx γ n (t.erase l) fun y => if y = l then x else reg y := fun y => by
  rw [Trie.get_erase]; dsimp only; split
  · trivial
  · exact h y

theorem cellOf_set (m b k v b' k') : cellOf (setCell m b k v) b' k' = if b' = b ∧ k' = k then some v else cellOf m b' k' := by
  simp only [cellOf, setCell, Trie.get_set]
  by_cases e : b' = b
  · subst e
    cases m.get b' <;> simp
  · simp [e]

theorem eraseFrom_get {v : AV} : ∀ (c k : Nat) (t : Trie AV) (j : Nat), (eraseFrom t c k).get j = some v →
    t.get j = some v ∧ (j < k ∨ k + c ≤ j)
  | 0, k, t, j, h => ⟨h, by omega⟩
  | c + 1, k, t, j, h => by
    obtain ⟨a, b⟩ := eraseFrom_get c (k + 1) _ j h
    split at a
    · rw [Trie.get_erase] at a
      split at a
      · cases a
      · exact ⟨a, by omega⟩
    · rename_i z
      refine ⟨a, ?_⟩
      have : j ≠ k := fun e => by subst e; simp [a] at z
      omega

theorem cellOf_forget {m b lo hi b' k v} (h : cellOf (forget m b lo hi) b' k = some v) :
    cellOf m b' k = some v ∧ (b ≠ b' ∨ hi ≤ 8 * k ∨ 8 * k + 8 ≤ lo) := by
  unfold forget at h
  split at h
  · rename_i t e
    simp only [cellOf, Trie.get_set] at h ⊢
    split at h
    · subst b'
      obtain ⟨a, c⟩ := eraseFrom_get _ _ _ _ h
      exact ⟨by rw [e]; exact a, by omega⟩
    · exact ⟨h, Or.inl (Ne.symm ‹_›)⟩
  · rename_i e
    refine ⟨h, Or.inl fun k => ?_⟩
    subst k; simp [cellOf, e] at h

theorem covered_of {rs b o n st} (h : accOk rs b o n st = true) : Covered rs b o (o + n) :=
  let ⟨r, a, b, c, d, _⟩ := accOk_iff.1 h; ⟨r, a, b, c, d⟩

theorem CellsAre.forget (G : g.WF cx) {m mem mem' b lo hi} (h : CellsAre g cx γ n m mem)
    (md : Mods cx.β [⟨b, lo, hi, true⟩] mem mem') (i : Inside [⟨b, lo, hi, true⟩] g.c.writable) :
    CellsAre g cx γ n (forget m b lo hi) mem' := fun b' k v c => by
  obtain ⟨c, d⟩ := cellOf_forget c
  obtain ⟨a, x⟩ := h b' k v c
  refine ⟨a, ?_⟩
  rw [G.outer.wd_frame md i (covered_of a) fun r hr => by cases List.mem_singleton.1 hr; exact d]
  exact x

theorem Cfg.WF.nowrap (G : g.WF cx) : ∀ r ∈ g.rs, (cx.β r.base).toNat + r.hi ≤ 2 ^ 64 := G.rs ▸ G.outer.layout.nowrap

def LdIs (cx : Cx) (γ : Nat → W) (n : Nat) (ld : List AV) (lw : Nat → W) : Prop := ∀ i, (ld.getD i .top).Is cx γ n (lw i)

theorem LdIs.ext {ld lw} (h : LdIs cx γ n ld lw) (e : Ext γ n γ' n') : LdIs cx γ' n' ld lw := fun i => (h i).ext e

theorem srcA_is {ld reg lw} (r : RegsAre cx γ n S.regs reg) (l : LdIs cx γ n ld lw) (x : Src) :
    (srcA S ld x).Is cx γ n (x.eval reg lw) := by
  cases x with
  | loc a => exact r a
  | m k => exact l k
  | c v => exact ⟨trivial, rfl⟩

theorem evalA_sound (G : g.WF cx) {i : Nat} {ld : List AV} {reg : Loc → W} {lw : Nat → W} :
    ∀ (e : E) {γ : Nat → W} {N : Names}, N.Ok cx γ → RegsAre cx γ N.next S.regs reg → LdIs cx γ N.next ld lw →
      Res cx γ N (evalA g i S ld e N) (e.eval cx.env.sym (cx.env.sym (.code (i + 1))) reg lw)
  | .src x, γ, N, h, r, l => Res.same h (srcA_is r l x)
  | .sym (.code j), γ, N, h, _, _ => Res.same h rfl
  | .sym (.data j), γ, N, h, _, _ => by
    refine Res.same h ?_
    split
    · rename_i k
      rw [← G.outer.count] at k
      exact ⟨trivial, by simp [E.eval, Off.val, (G.outer.layout.data j _ (List.getElem?_eq_getElem k)).1]⟩
    · trivial
  | .next, γ, N, h, _, _ => Res.same h rfl
  | .sel x alts, γ, N, h, r, l => by
    obtain ⟨γ1, e1, h1, i1⟩ := evalA_sound G x h r l
    have i2 := norm_is h1 i1
    simp only [evalA, E.eval]
    split
    · rename_i v q
      rw [q] at i2
      rw [i2.2]
      exact ⟨γ1, e1, h1, srcA_is (r.ext e1) (l.ext e1) _⟩
    · exact ⟨γ1, e1, h1, trivial⟩
  | .op o a b c, γ, N, h, r, l => by
    simp only [evalA, E.eval]
    split
    · rename_i k
      simp only [Bool.and_eq_true] at k
      obtain ⟨γ1, e1, h1, i1⟩ := evalA_sound G c h r l
      rw [← sameE_eq k.2, cancels_eval k.1]
      obtain ⟨γ2, e2, h2, i2⟩ := mkA_sound (o := o) G.nowrap G.al h1 (a := .w (.k 0)) (b := .w (.k 0)) ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ i1
      exact ⟨γ2, e1.trans e2, h2, i2⟩
    · obtain ⟨γ1, e1, h1, i1⟩ := evalA_sound G a h r l
      obtain ⟨γ2, e2, h2, i2⟩ := evalA_sound G b h1 (r.ext e1) (l.ext e1)
      obtain ⟨γ3, e3, h3, i3⟩ := evalA_sound G c h2 (r.ext (e1.trans e2)) (l.ext (e1.trans e2))
      obtain ⟨γ4, e4, h4, i4⟩ := mkA_sound (o := o) G.nowrap G.al h3 (i1.ext (e2.trans e3)) (i2.ext e3) i3
      exact ⟨γ4, ((e1.trans e2).trans e3).trans e4, h4, i4⟩

theorem readNat_lt (m : Mem) : ∀ (n : Nat) (a : W), m.readNat a n < 2 ^ (8 * n)
  | 0, _ => by simp [Mem.readNat]
  | n + 1, a => by
    have := readNat_lt m n (a + 1)
    have := (m a).isLt
    rw [Mem.readNat, show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add]; omega

theorem wordA_is (G : g.WF cx) {mem : Mem} (c : CellsAre g cx γ n S.cells mem) (d : DataIn g.p cx.β mem) {b k v}
    (h : wordA g S b k = some v) : v.Is cx γ n (wd cx.β mem b (8 * k)) := by
  unfold wordA at h
  split at h
  · rename_i m t q
    split at h
    · cases h
      rw [G.data] at q
      obtain ⟨dd, q1, q2⟩ := Option.map_eq_some_iff.1 q
      cases q2
      exact ⟨trivial, (wd_data d q1 (by omega)).trans (by simp [Off.val, List.getD_eq_getElem?_getD])⟩
    · cases h
  · exact (c b k v h).2

theorem loadA_sound (G : g.WF cx) (h : N.Ok cx γ) {mem : Mem} (c : CellsAre g cx γ N.next S.cells mem) (d : DataIn g.p cx.β mem)
    {b size : Nat} {f : Fact} {x : Nat} (lo : f.lo ≤ x) (hi : x ≤ f.hi) :
    Res cx γ N (loadA g S b f size N) (mem.word (addr cx.β b x) size 0) := by
  have un : Res cx γ N (if 8 < size then (.top, N) else N.range { hi := 2 ^ (8 * min size 8) - 1 }) (mem.word (addr cx.β b x) size 0) := by
    split
    · exact res_top h _
    · refine res_hi h ((ofNat_le _).trans ?_)
      have := readNat_lt mem (min 8 (size - 8 * 0)) (addr cx.β b x + BitVec.ofNat 64 (8 * 0))
      rw [show min size 8 = min 8 (size - 8 * 0) by omega]; omega
  simp only [loadA]
  split
  · rename_i k
    split
    · rename_i v q
      have i := wordA_is G c d q
      split
      · subst size
        exact Res.same h ((show 8 * (f.lo / 8) = x by omega) ▸ i)
      · have : mem.word (addr cx.β b x) size 0 = W.ext (wd cx.β mem b (8 * (f.lo / 8))) (8 * (f.lo % 8)) (8 * size) := by
          rw [word_eq_rd, show x + 8 * 0 = 8 * (f.lo / 8) + f.lo % 8 by omega, show min 8 (size - 8 * 0) = size by omega]
          exact rd_one _ _ _ _ _ _ _ k.2 fun j _ _ => by rw [wd_eq_rd]; exact (byteOf_rd _ _ _ _ 8 j (by omega) (Nat.le_refl _)).symm
        rw [this]
        exact mkA_sound (o := .ext _ _) G.nowrap G.al h i (y := 0) (z := 0) ⟨trivial, rfl⟩ ⟨trivial, rfl⟩
    · exact un
  · exact un

theorem alignedA_sound (G : g.WF cx) {b k : Nat} {f : Fact} {x : W} {M} (h : f.Holds M γ n x) (a : alignedA g.al b f k = true) :
    (cx.β b + x).toNat % k = 0 := by
  unfold alignedA at a
  split at a
  · have := h.lo; have := h.hi
    have e : x = BitVec.ofNat 64 f.lo := BitVec.eq_of_toNat_eq (by have := x.isLt; rw [BitVec.toNat_ofNat]; omega)
    rw [e]; exact alignOk_sound G.al a
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at a
    rcases a with rfl | ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩
    · exact Nat.mod_one _
    · have := alignOk_sound G.al a4
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero a1)] at this ⊢
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a3] at this
      exact Eq.trans (Nat.ModEq.add_left _ (h.res.of_dvd (Nat.dvd_of_mod_eq_zero a2))) this

theorem mods_write (β : Nat → W) (m : Mem) (b x size lo hi : Nat) (ws : List W) (l : lo ≤ x) (u : x + size ≤ hi) :
    Mods β [⟨b, lo, hi, true⟩] m (m.write (addr β b x) size ws) := fun a => by
  by_cases k : ∃ j, j < size ∧ a = addr β b (x + j)
  · obtain ⟨j, j1, j2⟩ := k
    exact Or.inr ⟨_, List.mem_singleton.2 rfl, x + j, by simp only; omega, by simp only; omega, j2⟩
  · exact Or.inl (write_out m β b x size ws a fun j hj e => k ⟨j, hj, e⟩)

theorem inside_of (G : g.WF cx) {b lo n : Nat} (h : accOk g.rs b lo n true = true) :
    Inside [⟨b, lo, lo + n, true⟩] g.c.writable := fun r hr => by
  cases List.mem_singleton.1 hr
  obtain ⟨y, hy, yb, y1, y2, yw⟩ := accOk_iff.1 h
  rw [G.rs] at hy
  exact ⟨y, List.mem_filter.2 ⟨writable_mem hy (yw rfl), yw rfl⟩, yb, y1, y2⟩

def accAddr (cx : Cx) (i : Nat) (s : State) (x : Access) : W :=
  x.addr.eval cx.env.sym (cx.env.sym (.code (i + 1))) s.reg fun _ => 0

def accLd (cx : Cx) (i : Nat) (s : State) : Option Access → Nat → W
  | some x => if x.load then s.mem.word (accAddr cx i s x) x.size else fun _ => 0
  | none => fun _ => 0

def accMem (cx : Cx) (i : Nat) (s : State) : Option Access → Mem
  | some x => if x.store.isEmpty then s.mem else s.mem.write (accAddr cx i s x) x.size
      (x.store.map (E.eval cx.env.sym (cx.env.sym (.code (i + 1))) s.reg (accLd cx i s (some x))))
  | none => s.mem

theorem moreWords_is (G : g.WF cx) {mem : Mem} (c : CellsAre g cx γ n S.cells mem) (d : DataIn g.p cx.β mem)
    {b size : Nat} {f : Fact} {x : Nat} (lo : f.lo ≤ x) (hi : x ≤ f.hi) :
    LdIs cx γ n (moreWords g S b f size) (mem.word (addr cx.β b x) size) := fun j => by
  unfold moreWords
  split
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases k : j < size / 8
    · rw [List.getElem?_range k]
      simp only [Option.map_some, Option.getD_some]
      cases q : wordA g S b (f.lo / 8 + j) with
      | none => trivial
      | some v =>
        rw [word_eq_rd, show x + 8 * j = 8 * (f.lo / 8 + j) by omega, show min 8 (size - 8 * j) = 8 by omega, ← wd_eq_rd]
        exact wordA_is G c d q
    · rw [List.getElem?_eq_none (by simpa using k)]; trivial
  · trivial

theorem storeWords_sound (G : g.WF cx) {i b : Nat} {ld : List AV} {reg : Loc → W} {lw : Nat → W} {mem : Mem} :
    ∀ (n k : Nat) (l : List E) {γ : Nat → W} {N : Names} {m}, N.Ok cx γ → RegsAre cx γ N.next S.regs reg → LdIs cx γ N.next ld lw →
      CellsAre g cx γ N.next m mem →
      (∀ j e, j < n → l[j]? = some e → accOk g.rs b (8 * (k + j)) 8 false = true ∧
        wd cx.β mem b (8 * (k + j)) = e.eval cx.env.sym (cx.env.sym (.code (i + 1))) reg lw) →
      ∃ γ', Ext γ N.next γ' (storeWords g i S ld b n k l m N).2.next ∧ (storeWords g i S ld b n k l m N).2.Ok cx γ' ∧
        CellsAre g cx γ' (storeWords g i S ld b n k l m N).2.next (storeWords g i S ld b n k l m N).1 mem
  | 0, _, _, γ, _, _, h, _, _, c, _ => ⟨γ, Ext.refl _ _, h, c⟩
  | _ + 1, _, [], γ, _, _, h, _, _, c, _ => ⟨γ, Ext.refl _ _, h, c⟩
  | n + 1, k, e :: l, γ, N, m, h, r, d, c, w => by
    obtain ⟨γ1, e1, h1, i1⟩ := evalA_sound G (i := i) e h r d
    have c1 : CellsAre g cx γ1 (evalA g i S ld e N).2.next
        (if (evalA g i S ld e N).1 = .top then m else setCell m b k (evalA g i S ld e N).1) mem := by
      split
      · exact c.ext e1
      · intro b' k' v q
        rw [cellOf_set] at q
        split at q
        · rename_i z
          obtain ⟨rfl, rfl⟩ := z
          cases q
          obtain ⟨w1, w2⟩ := w 0 e (by omega) rfl
          exact ⟨w1, (show wd cx.β mem b' (8 * k') = _ from w2) ▸ i1⟩
        · exact c.ext e1 b' k' v q
    obtain ⟨γ2, e2, r2⟩ := storeWords_sound G n (k + 1) l h1 (r.ext e1) (d.ext e1) c1 fun j x hj hx => by
      rw [show k + 1 + j = k + (j + 1) by omega]; exact w (j + 1) x (by omega) hx
    exact ⟨γ2, e1.trans e2, r2⟩

theorem normed_sound {r : AV × Names} {x : W} (h : Res cx γ N r x) : Res cx γ N (normed r) x :=
  let ⟨γ', e, o, i⟩ := h; ⟨γ', e, o, norm_is o i⟩

theorem ext_wd (m : Mem) (β : Nat → W) (b k r : Nat) (h : r + 4 ≤ 8) : W.ext (wd β m b (8 * k)) (8 * r) 32 = rd m β b (8 * k + r) 4 :=
  (rd_one _ _ _ _ _ 4 _ h fun j _ _ => by rw [wd_eq_rd]; exact (byteOf_rd _ _ _ _ 8 j (by omega) (Nat.le_refl _)).symm).symm

theorem ext_ext (x : W) (a : Nat) : W.ext (W.ext x a 32) 0 32 = W.ext x a 32 :=
  BitVec.eq_of_toNat_eq (by simp only [ext_toNat, Nat.shiftRight_zero, Nat.mod_mod])

theorem rd_congr {m m' : Mem} {β b o} (h : ∀ j, j < 4 → m' (addr β b (o + j)) = m (addr β b (o + j))) : rd m' β b o 4 = rd m β b o 4 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [rd_bit, rd_bit]
  by_cases k : i < 8 * 4
  · rw [h _ (by omega)]
  · simp [k]

theorem rd_of_bytes {m : Mem} {β b o} {v : W} (h : ∀ j, j < 4 → m (addr β b (o + j)) = byteOf [v] j) : rd m β b o 4 = W.ext v 0 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [rd_bit, W.ext_bit]
  by_cases k : i < 32
  · rw [h _ (by omega), W.byte_bit _ _ _ (by omega), show 8 * (i / 8) + i % 8 = 0 + i by omega]
    simp [k, show i % 8 < 8 by omega]
  · simp [k]

theorem storeHalf_sound (G : g.WF cx) {i b o : Nat} {ld : List AV} {reg : Loc → W} {lw : Nat → W} {mem mem' : Mem} {e : E} {m}
    (h : N.Ok cx γ) (r : RegsAre cx γ N.next S.regs reg) (d : LdIs cx γ N.next ld lw) (c : CellsAre g cx γ N.next S.cells mem)
    (c' : CellsAre g cx γ N.next m mem') (o4 : o % 4 = 0) (ok : accOk g.rs b (8 * (o / 8)) 8 false = true)
    (new : rd mem' cx.β b o 4 = W.ext (e.eval cx.env.sym (cx.env.sym (.code (i + 1))) reg lw) 0 32)
    (old : rd mem' cx.β b (8 * (o / 8) + (4 - o % 8)) 4 = rd mem cx.β b (8 * (o / 8) + (4 - o % 8)) 4) :
    ∃ γ', Ext γ N.next γ' (storeHalf g i S ld b o e m N).2.next ∧ (storeHalf g i S ld b o e m N).2.Ok cx γ' ∧
      CellsAre g cx γ' (storeHalf g i S ld b o e m N).2.next (storeHalf g i S ld b o e m N).1 mem' := by
  obtain ⟨γ1, e1, h1, i1⟩ := evalA_sound G (i := i) e h r d
  have ic : ((S.cell b (o / 8)).getD .top).Is cx γ1 (evalA g i S ld e N).2.next (wd cx.β mem b (8 * (o / 8))) := by
    cases q : S.cell b (o / 8) with
    | none => trivial
    | some v => exact (c b _ v q).2.ext e1
  obtain ⟨γ2, e2, h2, i2⟩ := mkA_sound (o := .ext (8 * (4 - o % 8)) 32) G.nowrap G.al h1 ic (y := 0) (z := 0)
    (b := .w (.k 0)) (c := .w (.k 0)) ⟨trivial, rfl⟩ ⟨trivial, rfl⟩
  have i1 := i1.ext e2
  simp only [storeHalf]
  split
  · rename_i x y q1 q2
    rw [q1] at i1; rw [q2] at i2
    refine ⟨γ2, e1.trans e2, h2, fun b' k' v q => ?_⟩
    rw [cellOf_set] at q
    split at q
    · rename_i z
      obtain ⟨rfl, rfl⟩ := z
      cases q
      refine ⟨ok, ?_⟩
      have a1 : W.ext (wd cx.β mem' b' (8 * (o / 8))) (8 * (o % 8)) 32 = W.ext (x.val γ2) 0 32 := by
        rw [ext_wd _ _ _ _ _ (by omega), Nat.div_add_mod, new, i1.2]
      have a2 : W.ext (wd cx.β mem' b' (8 * (o / 8))) (8 * (4 - o % 8)) 32 = W.ext (y.val γ2) 0 32 := by
        rw [ext_wd _ _ _ _ _ (by omega), old, ← ext_wd _ _ _ _ _ (by omega), ← i2.2]; exact (ext_ext _ _).symm
      split
      · rename_i z; rw [z] at a1 a2; exact ⟨⟨i1.1, i2.1⟩, a1, a2⟩
      · rw [show o % 8 = 4 by omega] at a1 a2; exact ⟨⟨i2.1, i1.1⟩, a2, a1⟩
    · exact c'.ext (e1.trans e2) b' k' v q
  · exact ⟨γ2, e1.trans e2, h2, c'.ext (e1.trans e2)⟩

theorem accessA_sound (G : g.WF cx) {i : Nat} (h : S.N.Ok cx γ) (r : RegsAre cx γ S.N.next S.regs s.reg)
    (c : CellsAre g cx γ S.N.next S.cells s.mem) (d : DataIn g.p cx.β s.mem) {acc ld m N}
    (e : accessA g i S acc = some (ld, m, N)) :
    ∃ γ', Ext γ S.N.next γ' N.next ∧ N.Ok cx γ' ∧ LdIs cx γ' N.next ld (accLd cx i s acc) ∧
      CellsAre g cx γ' N.next m (accMem cx i s acc) ∧ Mods cx.β g.c.writable s.mem (accMem cx i s acc) ∧
      ∀ x, acc = some x → (accAddr cx i s x).toNat % x.align = 0 ∧
        ∃ q ∈ g.c.all g.p, ∃ o, q.lo ≤ o ∧ o + x.size ≤ q.hi ∧ accAddr cx i s x = addr cx.β q.base o ∧
          ((!x.store.isEmpty) = true → q.w = true) := by
  cases acc with
  | none => cases e; exact ⟨γ, Ext.refl _ _, h, fun _ => trivial, c, Mods.refl _ _ _, fun _ k => by cases k⟩
  | some x =>
    simp only [accessA] at e
    obtain ⟨γ1, e1, h1, i1⟩ := normed_sound (evalA_sound G (i := i) (ld := []) (lw := fun _ => 0) x.addr h r fun _ => trivial)
    split at e
    case h_2 => cases e
    rename_i b o N1 q
    rw [q] at e1 h1 i1
    dsimp only at e1 h1 i1
    clear q
    split at e
    case isFalse => cases e
    rename_i k
    obtain ⟨_, k2, k3⟩ := k
    have f := h1.fact o
    have flo := f.lo; have fhi := f.hi
    have ea : accAddr cx i s x = addr cx.β b (o.val γ1).toNat := by rw [addr_toNat]; exact i1.2
    have tail : ∀ y, some x = some y → (accAddr cx i s y).toNat % y.align = 0 ∧
        ∃ q ∈ g.c.all g.p, ∃ o, q.lo ≤ o ∧ o + y.size ≤ q.hi ∧ accAddr cx i s y = addr cx.β q.base o ∧
          ((!y.store.isEmpty) = true → q.w = true) := fun y k => by
      cases k
      obtain ⟨z, z1, z2, z3, z4, z5⟩ := accOk_iff.1 k2
      exact ⟨by rw [ea, addr_toNat]; exact alignedA_sound G f k3, z, G.rs ▸ z1, _, by omega, by omega, z2 ▸ ea, z5⟩
    generalize hL : (if x.load = true then
        if x.size ≤ 8 then ([(loadA g S b (N1.fact o) x.size N1).1], (loadA g S b (N1.fact o) x.size N1).2)
        else (if g.isDeep i = true then moreWords g S b (N1.fact o) x.size else [], N1)
      else ([], N1) : List AV × Names) = L at e
    have l : ∃ γ2, Ext γ1 N1.next γ2 L.2.next ∧ L.2.Ok cx γ2 ∧ LdIs cx γ2 L.2.next L.1 (accLd cx i s (some x)) := by
      subst hL
      simp only [accLd]
      split
      · rw [ea]
        split
        · obtain ⟨γ2, e2, h2, i2⟩ := loadA_sound (S := S) (b := b) (size := x.size) G h1 (c.ext e1) d flo fhi
          exact ⟨γ2, e2, h2, fun j => by cases j; exact i2; trivial⟩
        · refine ⟨γ1, Ext.refl _ _, h1, ?_⟩
          split
          · exact moreWords_is G (c.ext e1) d flo fhi
          · exact fun _ => trivial
      · exact ⟨γ1, Ext.refl _ _, h1, fun _ => trivial⟩
    obtain ⟨γ2, e2, h2, i2⟩ := l
    have e12 := e1.trans e2
    split at e
    · rename_i st
      cases e
      have : accMem cx i s (some x) = s.mem := by simp [accMem, st]
      rw [this]
      exact ⟨γ2, e12, h2, i2, c.ext e12, Mods.refl _ _ _, tail⟩
    · rename_i ne
      simp only [Bool.not_eq_true] at ne
      simp only [ne, Bool.not_false] at k2
      have ins := inside_of G k2
      have md : Mods cx.β [⟨b, (N1.fact o).lo, (N1.fact o).lo + ((N1.fact o).hi - (N1.fact o).lo + x.size), true⟩] s.mem (accMem cx i s (some x)) := by
        simp only [accMem, ne, ea]
        exact mods_write _ _ _ _ _ _ _ _ flo (by omega)
      have c' := (c.ext e12).forget G md ins
      rw [show (N1.fact o).lo + ((N1.fact o).hi - (N1.fact o).lo + x.size) = (N1.fact o).hi + x.size by omega] at c'
      split at e
      · rename_i k
        obtain ⟨rfl, e'⟩ := Prod.mk.inj (Option.some.inj e)
        obtain ⟨γ3, e3, h3, c3⟩ := storeWords_sound (S := S) (i := i) (b := b) G (x.size / 8) ((N1.fact o).lo / 8) x.store h2 (r.ext e12) i2 c'
          fun j v hj hv => by
            obtain ⟨z, z1, z2, z3, z4, _⟩ := accOk_iff.1 k2
            refine ⟨accOk_iff.2 ⟨z, z1, z2, by omega, by omega, by simp⟩, wd_of_bytes fun t ht => ?_⟩
            have sz : x.size ≤ 2 ^ 64 := by have := G.nowrap z z1; omega
            simp only [accMem, ne, ea]
            rw [show 8 * ((N1.fact o).lo / 8 + j) + t = (o.val γ1).toNat + (8 * j + t) by omega]
            refine (write_in _ _ _ _ _ _ _ (by omega) sz).trans ?_
            simp [byteOf, show (8 * j + t) / 8 = j by omega, show (8 * j + t) % 8 = t by omega, Nat.div_eq_of_lt ht,
              Nat.mod_eq_of_lt ht, List.getD_eq_getElem?_getD, hv]
        rw [e'] at e3 h3 c3
        exact ⟨γ3, e12.trans e3, h3, i2.ext e3, c3, md.mono ins, tail⟩
      · split at e
        · rename_i k
          obtain ⟨rfl, e'⟩ := Prod.mk.inj (Option.some.inj e)
          obtain ⟨k1, k4, ks, ok⟩ := k
          have eo : (o.val γ1).toNat = (N1.fact o).lo := by omega
          obtain ⟨γ3, e3, h3, c3⟩ := storeHalf_sound (S := S) (i := i) (e := x.store.headD .next) G h2 (r.ext e12) i2 (c.ext e12) c' k4 ok
            (rd_of_bytes fun j hj => by
              simp only [accMem, ne, ea, eo]
              refine (write_in _ _ _ _ _ _ _ (by omega) (by omega)).trans ?_
              cases st : x.store with
              | nil => simp [st] at ne
              | cons v vs => simp [byteOf, Nat.div_eq_of_lt (show j < 8 by omega)])
            (rd_congr fun j hj => G.outer.byte_frame md ins ((covered_of ok).outer G.outer |>.imp fun y z =>
                ⟨z.1, z.2.1, (by have := z.2.2.1; omega : y.lo ≤ 8 * ((N1.fact o).lo / 8) + (4 - (N1.fact o).lo % 8)),
                  (by have := z.2.2.2; omega : 8 * ((N1.fact o).lo / 8) + (4 - (N1.fact o).lo % 8) + 4 ≤ y.hi)⟩)
              (fun y hy => by cases List.mem_singleton.1 hy; simp only; omega) (by omega) (by omega))
          rw [e'] at e3 h3 c3
          exact ⟨γ3, e12.trans e3, h3, i2.ext e3, c3, md.mono ins, tail⟩
        · cases e
          exact ⟨γ2, e12, h2, i2, c', md.mono ins, tail⟩

theorem named_sound {l : Loc} {r : AV × Names} {x : W} (h : Res cx γ N r x) : Res cx γ N (named l r) x := by
  unfold named
  split
  · split
    · obtain ⟨γ1, e1, h1, _⟩ := h
      obtain ⟨γ2, e2, h2, i2⟩ := res_any h1 x
      exact ⟨γ2, e1.trans e2, h2, i2⟩
    · exact h
  · exact h

theorem setsA_sound (G : g.WF cx) {i : Nat} {ld : List AV} {reg : Loc → W} {lw : Nat → W} :
    ∀ (l : List (Loc × E)) {γ : Nat → W} {N : Names} {out : Trie AV} {cur : Loc → W} {out' N'}, N.Ok cx γ →
      RegsAre cx γ N.next S.regs reg → LdIs cx γ N.next ld lw → RegsAre cx γ N.next out cur →
      setsA g i S ld l out N = some (out', N') →
      ∃ γ', Ext γ N.next γ' N'.next ∧ N'.Ok cx γ' ∧ (∀ e ∈ l, e.1 < Loc.count) ∧
        RegsAre cx γ' N'.next out' (setAll cur (l.map fun p => (p.1, p.2.eval cx.env.sym (cx.env.sym (.code (i + 1))) reg lw)))
  | [], γ, N, out, cur, out', N', h, _, _, o, e => by cases e; exact ⟨γ, Ext.refl _ _, h, by simp, o⟩
  | (a, x) :: l, γ, N, out, cur, out', N', h, r, d, o, e => by
    simp only [setsA] at e
    split at e
    · rename_i k
      obtain ⟨γ1, e1, h1, i1⟩ := named_sound (l := a) (evalA_sound G (i := i) x h r d)
      obtain ⟨γ2, e2, h2, k2, o2⟩ := setsA_sound G l h1 (r.ext e1) (d.ext e1) ((o.ext e1).set i1) e
      refine ⟨γ2, e1.trans e2, h2, fun y hy => ?_, o2⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact k.elim (fun k => Nat.lt_trans k (by decide)) (·.2)
      · exact k2 y hy
    · split at e
      · rename_i k
        have o1 : RegsAre cx γ N.next (if (out.get a).isSome then out.erase a else out)
            fun y => if y = a then x.eval cx.env.sym (cx.env.sym (.code (i + 1))) reg lw else cur y := by
          split
          · exact o.erase
          · rename_i z
            intro y
            by_cases q : y = a
            · subst q; cases w : out.get y <;> simp [w] at z ⊢; trivial
            · simp only [q, ite_false]; exact o y
        obtain ⟨γ2, e2, h2, k2, o2⟩ := setsA_sound G l h r d o1 e
        refine ⟨γ2, e2, h2, fun y hy => ?_, o2⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact k
        · exact k2 y hy
      · cases e

theorem undefA_sound {u : Loc → W} : ∀ (l : List Loc) {out out' : Trie AV} {cur : Loc → W}, RegsAre cx γ n out cur →
    undefA l out = some out' → (∀ a ∈ l, a < Loc.count) ∧ RegsAre cx γ n out' (setAll cur (l.map fun a => (a, u a)))
  | [], _, _, _, o, e => by cases e; exact ⟨by simp, o⟩
  | a :: l, out, out', cur, o, e => by
    simp only [undefA] at e
    split at e
    · obtain ⟨k, o2⟩ := undefA_sound (u := u) l o.erase e
      exact ⟨fun y hy => by rcases List.mem_cons.1 hy with rfl | hy; assumption; exact k y hy, o2⟩
    · cases e

theorem requireA_sound (G : g.WF cx) {i : Nat} {ld : List AV} {reg : Loc → W} {lw : Nat → W} :
    ∀ (l : List E) {γ : Nat → W} {N N' : Names}, N.Ok cx γ → RegsAre cx γ N.next S.regs reg → LdIs cx γ N.next ld lw →
      requireA g i S ld l N = some N' → ∃ γ', Ext γ N.next γ' N'.next ∧ N'.Ok cx γ' ∧
        ∀ e ∈ l, e.eval cx.env.sym (cx.env.sym (.code (i + 1))) reg lw ≠ 0
  | [], γ, N, N', h, _, _, e => by cases e; exact ⟨γ, Ext.refl _ _, h, by simp⟩
  | x :: l, γ, N, N', h, r, d, e => by
    simp only [requireA] at e
    obtain ⟨γ1, e1, h1, i1⟩ := evalA_sound G (i := i) x h r d
    split at e
    · rename_i c t
      split at e
      · rename_i z
        obtain ⟨γ2, e2, h2, k2⟩ := requireA_sound G l h1 (r.ext e1) (d.ext e1) e
        obtain ⟨ci, ct⟩ := test_spec i1 t
        refine ⟨γ2, e1.trans e2, h2, fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · refine ct.1 (Classical.byContradiction fun q => ?_)
          obtain ⟨_, a, _⟩ := assume_keeps h1 (Cond.not_in ci) (Cond.not_holds.2 q)
          simp [a] at z
        · exact k2 y hy
      · cases e
    · cases e

theorem setAll_append (reg : Loc → W) : ∀ a b : List (Loc × W), setAll reg (a ++ b) = setAll (setAll reg a) b
  | [], _ => rfl
  | _ :: a, b => setAll_append _ a b

theorem setAll_high : ∀ (a : List (Loc × W)) (reg : Loc → W) (l : Loc), (∀ e ∈ a, e.1 < Loc.count) → Loc.count ≤ l →
    setAll reg a l = reg l
  | [], _, _, _, _ => rfl
  | (x, v) :: a, reg, l, h, k => by
    have : l ≠ x := fun e => Nat.not_le.2 (h (x, v) List.mem_cons_self) (e ▸ k)
    rw [setAll, setAll_high a _ l (fun e he => h e (List.mem_cons_of_mem _ he)) k, ite_eq_right this]

/-- One of the abstract states describes the state, with the old names kept. -/
def OneOf (g : Cfg) (cx : Cx) (r0 : Loc → W) (γ : Nat → W) (n : Nat) (l : List St) (s : State) : Prop :=
  ∃ S ∈ l, ∃ γ', Ext γ n γ' S.N.next ∧ Rel g cx r0 γ' S s

theorem nextA_sound (G : g.WF cx) {i : Nat} {ld : List AV} {reg : Loc → W} {lw : Nat → W} {regs m} {s' : State} (nx : Next)
    (h : N.Ok cx γ) (r : RegsAre cx γ N.next S.regs reg) (d : LdIs cx γ N.next ld lw)
    (r' : RegsAre cx γ N.next regs s'.reg) (c' : CellsAre g cx γ N.next m s'.mem) (dd : DataIn g.p cx.β s'.mem)
    (hi : ∀ l, Loc.count ≤ l → s'.reg l = r0 l)
    (rip : s'.rip = match nx with
      | .fall => cx.env.sym (.code (i + 1))
      | .jump t => t.eval cx.env.sym (cx.env.sym (.code (i + 1))) reg lw
      | .branch c t => if c.eval cx.env.sym (cx.env.sym (.code (i + 1))) reg lw = 0 then cx.env.sym (.code (i + 1))
          else t.eval cx.env.sym (cx.env.sym (.code (i + 1))) reg lw) :
    OneOf g cx r0 γ N.next (nextA g i S ld regs m N nx) s' := by
  cases nx with
  | fall => exact ⟨_, List.mem_singleton.2 rfl, γ, Ext.refl _ _, h, r', c', rip, dd, hi⟩
  | jump t =>
    obtain ⟨γ1, e1, h1, i1⟩ := evalA_sound G (i := i) t h r d
    exact ⟨_, List.mem_singleton.2 rfl, γ1, e1, h1, r'.ext e1, c'.ext e1, rip ▸ i1, dd, hi⟩
  | branch c t =>
    obtain ⟨γ1, e1, h1, i1⟩ := evalA_sound G (i := i) t h r d
    obtain ⟨γ2, e2, h2, i2⟩ := evalA_sound G (i := i) c h1 (r.ext e1) (d.ext e1)
    have e := e1.trans e2
    simp only at rip
    simp only [nextA]
    split
    · rename_i k q
      obtain ⟨ci, ct⟩ := test_spec i2 q
      split at rip
      · rename_i z
        obtain ⟨N', a, o, w⟩ := assume_keeps h2 (Cond.not_in ci) (Cond.not_holds.2 fun y => ct.1 y z)
        refine ⟨⟨regs, m, .code (i + 1), N'⟩, List.mem_append_right _ (by simp [a]), γ2, w ▸ e, o, ?_, ?_, rip, dd, hi⟩
        · exact w ▸ r'.ext e
        · exact w ▸ c'.ext e
      · rename_i z
        obtain ⟨N', a, o, w⟩ := assume_keeps h2 ci (ct.2 z)
        refine ⟨⟨regs, m, _, N'⟩, List.mem_append_left _ (by simp [a]; rfl), γ2, w ▸ e, o, ?_, ?_, ?_, dd, hi⟩
        · exact w ▸ r'.ext e
        · exact w ▸ c'.ext e
        · exact w ▸ rip ▸ i1.ext e2
    · split at rip
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, γ2, e, h2, r'.ext e, c'.ext e, rip, dd, hi⟩
      · exact ⟨_, List.mem_cons_self, γ2, e, h2, r'.ext e, c'.ext e, rip ▸ i1.ext e2, dd, hi⟩

theorem OneOf.from {l s} {m} (h : OneOf g cx r0 γ' n' l s) (e : Ext γ m γ' n') : OneOf g cx r0 γ m l s :=
  let ⟨S, a, γ2, e2, r⟩ := h; ⟨S, a, γ2, e.trans e2, r⟩

theorem stepMicro_sound (G : g.WF cx) {i ins μ l} (R : Rel g cx r0 γ S s) (hr : S.rip = .code i)
    (hi : g.p.code[i]? = some ins) (hs : sem ins = some μ) (e : stepMicro g i μ S = some l) :
    Reach cx.env g.p g.c cx.β s (OneOf g cx r0 γ S.N.next l) := fun u => by
  simp only [stepMicro] at e
  split at e
  · cases e
  rename_i ld m N1 q1
  split at e
  · cases e
  rename_i N2 q2
  split at e
  · cases e
  rename_i regs N3 q3
  split at e
  · cases e
  rename_i regs' q4
  cases e
  have h0 : Names.Ok cx γ { S.N with memo := [] } := ⟨R.names.facts, by simp, by simp⟩
  obtain ⟨γ1, e1, h1, i1, c1, md, ac⟩ := accessA_sound (S := { S with N := { S.N with memo := [] } }) G h0 R.regs R.cells R.data q1
  obtain ⟨γ2, e2, h2, rq⟩ := requireA_sound G μ.require h1 (R.regs.ext e1) i1 q2
  have e12 := e1.trans e2
  obtain ⟨γ3, e3, h3, k3, o3⟩ := setsA_sound G μ.sets h2 (R.regs.ext e12) (i1.ext e2) (R.regs.ext e12) q3
  obtain ⟨k4, o4⟩ := undefA_sound (u := u 0) μ.undef o3 q4
  have e13 := e12.trans e3
  have rip : s.rip = cx.env.sym (.code i) := by have := R.rip; rw [hr] at this; exact this
  have st : ∃ s' ev, step cx.env (u 0) s = some (s', ev) ∧ Event.Safe cx.β (g.c.all g.p) ev ∧ s'.mem = accMem cx i s μ.acc ∧
      s'.reg = setAll s.reg (μ.sets.map (fun p => (p.1, p.2.eval cx.env.sym (cx.env.sym (.code (i + 1))) s.reg (accLd cx i s μ.acc))) ++
        μ.undef.map fun a => (a, u 0 a)) ∧
      s'.rip = match μ.next with
      | .fall => cx.env.sym (.code (i + 1))
      | .jump t => t.eval cx.env.sym (cx.env.sym (.code (i + 1))) s.reg (accLd cx i s μ.acc)
      | .branch c t => if c.eval cx.env.sym (cx.env.sym (.code (i + 1))) s.reg (accLd cx i s μ.acc) = 0 then cx.env.sym (.code (i + 1))
          else t.eval cx.env.sym (cx.env.sym (.code (i + 1))) s.reg (accLd cx i s μ.acc) := by
    simp only [step, rip, G.loaded i ins hi, hs, Micro.step]
    have rq' : (μ.require.map (E.eval cx.env.sym (cx.env.sym (.code (i + 1))) s.reg (accLd cx i s μ.acc))).all (· != 0) = true := by
      simp only [List.all_map, List.all_eq_true, Function.comp, bne_iff_ne]; exact rq
    cases ha : μ.acc with
    | none =>
      rw [ha] at rq'
      exact ⟨_, _, ite_eq_left (by simp only [Bool.true_and]; exact rq'), Or.inl rfl, rfl, rfl, rfl⟩
    | some x =>
      rw [ha] at rq'
      obtain ⟨al, sf⟩ := ac x ha
      exact ⟨_, _, ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨beq_iff_eq.2 al, rq'⟩), Or.inr sf, rfl, rfl, rfl⟩
  obtain ⟨s', ev, s1, s2, s3, s4, s5⟩ := st
  have hi : ∀ a, Loc.count ≤ a → s'.reg a = s.reg a := fun a ha => by
    rw [s4, setAll_high _ _ a _ ha]
    intro y hy
    rcases List.mem_append.1 hy with hy | hy <;> obtain ⟨z, z1, rfl⟩ := List.mem_map.1 hy
    · exact k3 z z1
    · exact k4 z z1
  refine ⟨1, s', [ev], by simp only [run, s1], by simpa using s2, ⟨s3 ▸ md, hi⟩, ?_⟩
  refine (nextA_sound G μ.next h3 (R.regs.ext e13) (i1.ext (e2.trans e3)) ?_ ?_ ?_ ?_ s5).from e13
  · rw [s4, setAll_append]; exact o4
  · rw [s3]; exact c1.ext (e2.trans e3)
  · rw [s3]; exact G.outer.dataIn md R.data
  · exact fun a ha => (hi a ha).trans (R.high a ha)

end Isa.Safe
