import Proof.Stack.Run
import Mathlib.Data.Nat.ModEq
import Isa.AbiLayout
/-! # The second run, for contracts -/
namespace PQ.Stack
open Isa Isa.Core Isa.X86 Isa.Sym Isa.Abi

def Accepted (p : Program) (a64 : Bool) (fixed : List Loc) (entry : Nat) : Prop :=
  ∀ n, Ok (arch a64 fixed) (kinds (arch a64 fixed) (Trie.ofList p.code).meanings) n entry (start a64)

/-- Base `b` is the stack area and nothing else. -/
structure Shape (p : Program) (c : Contract) (g : Sig) (b k : Nat) : Prop where
  data : p.data.length ≤ b
  size : g.stack ≤ 512 ∧ g.stack % 8 = 0
  regions : ∀ r ∈ c.regions, r.base = b → r = ⟨b, 0, g.stack, true⟩ ∨ g.a64 = false ∧ r = ⟨b, g.stack, g.stack + 8, false⟩
  stack : 0 < g.stack → ⟨b, 0, g.stack, true⟩ ∈ c.regions
  cell : g.a64 = false → ⟨b, g.stack, g.stack + 8, false⟩ ∈ c.regions
  aligns : ∀ a ∈ c.aligns, a.1 = b → a.2.1 = 16
  sp : (.reg g.sp, .ptr b (.ofNat 64 g.stack)) ∈ c.pre
  pre : ∀ e ∈ c.pre, e = (.reg g.sp, .ptr b (.ofNat 64 g.stack)) ∨ e.1 ≠ .reg g.sp ∧ ∀ o, e.2 ≠ .ptr b o
  link : (if g.a64 then .reg A64.link else .cell b (g.stack / 8), .inp k) ∈ c.pre

theorem Shape.framed {p c g b k fixed P} (Z : Shape p c g b k) (ok : Accepted p g.a64 fixed c.entry)
    (ret : ∀ env β x s u, Loaded env p → Layout env p c β → (∀ b, (β b).toNat < 2 ^ 64 - 2 ^ 32) → c.Pre env p β x s → P x →
      Runs env (x.getD k 0) (Event.Safe β (c.all p)) u s) : Framed p c P g fixed := by
  intro env β x s u page hp L low ⟨room, free⟩ pre px
  generalize 4096 * page = v at room free
  have low' r (m : r ∈ c.all p) : (β r.base).toNat + r.hi ≤ 2 ^ 64 ∧
      ((β r.base).toNat + r.hi ≤ v ∨ v + 4096 ≤ (β r.base).toNat) := ⟨L.nowrap r m, free _ (List.mem_map_of_mem m)⟩
  obtain ⟨hS, h8⟩ := Z.size
  have sp : s.reg g.sp = β b + .ofNat 64 g.stack := pre.places _ Z.sp
  have lb := low b
  obtain ⟨new, n1, n2, n3⟩ : ∃ new : W, v + 1024 ≤ new.toNat ∧ new.toNat ≤ v + 1056 ∧ new.toNat % 16 = (β b).toNat % 16 :=
    ⟨.ofNat 64 (16 * (v / 16 + 65) + (β b).toNat % 16), by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega⟩
  let β' := fun j => if j = b then new else β j
  let t : State := ⟨fun l => if l = g.sp then new + .ofNat 64 g.stack else s.reg l,
    fun a => if (a - new).toNat < g.stack + 8 then s.mem (β b + (a - new)) else s.mem a, s.rip⟩
  have b1 : β' b = new := if_pos rfl
  have b2 {j} (h : j ≠ b) : β' j = β j := if_neg h
  have tsp : t.reg g.sp = new + .ofNat 64 g.stack := if_pos rfl
  have own r (m : r ∈ c.all p) (e : r.base = b) : r = ⟨b, 0, g.stack, true⟩ ∨ g.a64 = false ∧ r = ⟨b, g.stack, g.stack + 8, false⟩ := by
    rcases List.mem_append.1 m with m | m
    · obtain ⟨j, d, hd, rfl⟩ := mem_dataRegions m
      have := (List.getElem?_eq_some_iff.1 hd).1; have := Z.data; simp only at e; omega
    · exact Z.regions r m e
  have hi r (m : r ∈ c.all p) (e : r.base = b) : r.hi ≤ g.stack + 8 := by rcases own r m e with rfl | ⟨-, rfl⟩ <;> simp
  have nat {j o} (h : (β j).toNat + o < 2 ^ 64) : (addr β j o).toNat = (β j).toNat + o := by
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have apart a (h : a.toNat < v ∨ v + 4096 ≤ a.toNat) : t.mem a = s.mem a := if_neg (by bv_omega)
  have mem r (m : r ∈ c.all p) o (h : o < r.hi) : t.mem (addr β' r.base o) = s.mem (addr β r.base o) := by
    by_cases e : r.base = b
    · have := hi r m e
      have q : addr β' b o - new = .ofNat 64 o := by rw [addr, b1, BitVec.add_comm, BitVec.add_sub_cancel]
      simp only [t, e, q]
      exact if_pos (by rw [BitVec.toNat_ofNat]; omega)
    · have := low' r m
      rw [addr, b2 e]; exact apart _ (by rw [← addr, nat] <;> omega)
  have dat j d (hd : p.data[j]? = some d) : j ≠ b := by have := (List.getElem?_eq_some_iff.1 hd).1; have := Z.data; omega
  have L' : Layout env p c β' := ⟨fun j d hd => b2 (dat j d hd) ▸ L.data j d hd, fun r m => ?_, fun a m => ?_, fun r m r' m' w n => ?_⟩
  rotate_left
  · by_cases e : r.base = b
    · have := hi r m e; rw [e, b1]; omega
    · rw [b2 e]; exact L.nowrap r m
  · by_cases e : a.1 = b
    · have := L.align a m; rw [e, Z.aligns a m e] at this ⊢; rw [b1, n3, this]
    · rw [b2 e]; exact L.align a m
  · have := low' r m; have := low' r' m'
    by_cases e : r.base = b <;> by_cases e' : r'.base = b
    · exact absurd (e.trans e'.symm) n
    · have := hi r m e; rw [e, b1, b2 e']; omega
    · have := hi r' m' e'; rw [e', b1, b2 e]; omega
    · rw [b2 e, b2 e']; exact L.sep r m r' m' w n
  clear n3
  have pre' : c.Pre env p β' x t := ⟨pre.rip, fun j d hd o ho => ?_, fun e m => ?_⟩
  rotate_left
  · exact (mem ⟨j, 0, d.size, false⟩ (List.mem_append_left _ (by simpa using dataRegions_mem (k := 0) hd)) o ho).trans (pre.data j d hd o ho)
  · rcases Z.pre e m with rfl | ⟨n1, n2⟩
    · show t.reg g.sp = β' b + _; rw [b1, tsp]
    · have is w (h : e.2.Is env β x [] w) : e.2.Is env β' x [] w := by
        cases q : e.2 <;> rw [q] at h <;> try exact h
        show w = β' _ + _; rw [b2 fun z => n2 _ (z ▸ q)]; exact h
      have := pre.places e m
      obtain ⟨pl, v⟩ := e
      cases pl with
      | reg l => show v.Is env β' x [] (if l = g.sp then _ else _); rw [if_neg fun z : l = g.sp => n1 (z ▸ rfl)]; exact is _ this
      | cell j i =>
        obtain ⟨w, h1, h2⟩ := this
        exact ⟨w, is w h1, fun r mr q hq hr => (hr.1 ▸ mem r mr _ hr.2.2).trans (h2 r mr q hq hr)⟩
  have at1 o (h : 1024 - g.stack ≤ o) (h' : o < 1032) : (pos (s.reg g.sp - 1024) o).toNat = (β b).toNat + (o + g.stack - 1024) := by
    rw [sp]; simp only [pos]; bv_omega
  have at2 o (h' : o < 1032) : (pos (t.reg g.sp - 1024) o).toNat + 1024 = new.toNat + o + g.stack := by
    rw [tsp]; simp only [pos]; bv_omega
  have stop : (arch g.a64 fixed).stop = if g.a64 then 1024 else 1032 := by cases g.a64 <;> rfl
  have app {r} (m : r ∈ c.regions) : r ∈ c.all p := List.mem_append_right _ m
  refine undisturbed (N := fun a => ∃ r ∈ c.all p, r.base ≠ b ∧ ∃ o, r.lo ≤ o ∧ o < r.hi ∧ a = addr β r.base o) (t := t) hp hS ok
    ⟨fun e e' q q' ea es st k hk => ?_, fun e' o q' st ea fit z => ?_, ?_⟩ pre.rip rfl (fun l n => if_neg n) ?_ (fun a j hj => ?_) ?_
    (ret env β x s u hp L low pre px)
    (ret env β' x t u hp L' (fun j => by
      by_cases e : j = b
      · rw [e, b1]; omega
      · rw [b2 e]; have := low j; omega) pre' px)
  · obtain ⟨r, m, o, h1, h2, h3, -⟩ := q.resolve_left (by omega)
    obtain ⟨r', m', o', k1, k2, k3, k4⟩ := q'.resolve_left (by omega)
    have := low' r m; have := low' r' m'
    have n : r'.base ≠ b := fun z => by
      have := hi r' m' z
      have := congrArg BitVec.toNat (h3.symm.trans (ea.symm.trans k3))
      rw [nat (by omega), addr, z, b1] at this
      bv_omega
    have e0 : pos e.addr k = addr β r'.base (o' + k) := by rw [← ea, k3, addr, b2 n]; exact pos_pos ..
    refine ⟨⟨r', m', n, o' + k, by omega, by omega, e0⟩, fun w o ar z => ?_⟩
    have := congrArg BitVec.toNat (e0.symm.trans z)
    have ar2 := ar.2
    rw [stop] at ar2
    rw [nat (by omega), at1 o ar.1 (by split at ar2 <;> omega)] at this
    have ar1 := ar.1
    by_cases c : o < 1024
    · have := L.sep r' m' _ (app (Z.stack (by omega))) (k4 (st.trans w)) n
      simp only at this; omega
    · have a : g.a64 = false := by cases q : g.a64; rfl; rw [q] at ar2; simp at ar2; omega
      have := L.sep r' m' _ (app (Z.cell a)) (k4 (st.trans w)) n
      rw [a] at ar2; simp only [Bool.false_eq_true, if_false] at this ar2; omega
  · obtain ⟨r', m', o', k1, k2, k3, k4⟩ := q'.resolve_left (by omega)
    have h := at2 o (by omega)
    rw [← ea, k3] at h
    by_cases n : r'.base = b
    · have := hi r' m' n
      rw [addr, n, b1] at h
      bv_omega
    · have := low' r' m'
      rw [addr, b2 n, ← addr, nat (by omega)] at h; omega
  · rintro _ ⟨r, m, n, o, h1, h2, rfl⟩
    have := low' r m
    refine ⟨fun j hj z => ?_, fun j h3 h4 z => ?_⟩ <;> have z := congrArg BitVec.toNat z <;> rw [nat (by omega)] at z
    · have := at2 j hj; omega
    · have := L.sep _ (app (Z.stack (by omega))) r m rfl n.symm
      rw [at1 j h3 (by omega)] at z
      simp only at this; omega
  · rintro _ ⟨r, m, n, o, -, h2, rfl⟩
    have := mem r m o h2
    rwa [addr, b2 n] at this
  · have := mem _ (app (Z.cell a)) (g.stack + j) (by simp only; omega)
    rwa [addr, addr, b1, ← add_ofNat, ← add_ofNat, ← tsp, ← sp] at this
  · have := pre.places _ Z.link
    cases a : g.a64 <;> rw [a] at this
    · obtain ⟨w, rfl, h⟩ := this
      refine eq_of_bytes _ _ fun j hj => ?_
      rw [← h _ (app (Z.cell a)) j hj ⟨rfl, by simp only; omega, by simp only; omega⟩]
      simp only [Bool.false_eq_true, if_false]
      rw [← word_byte _ _ 8 0 j hj (by omega), sp, add_ofNat, addr]
      congr 3; omega
    · exact this.symm

theorem arg_ne (g : Sig) (i) : g.arg i ≠ g.sp := by
  unfold Sig.arg Sig.sp; split
  · show (32 + 8 * i + 7 : Nat) ≠ 32 + 8 * 31 + 5; omega
  · match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => simp [argReg, Isa.rsp]

theorem shape {p : Program} {g : Sig} (w : g.wordwise = true) (entry) :
    Shape p (g.contract p.data.length entry) g p.data.length (g.size + g.saved.length) := by
  simp only [Sig.wordwise, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at w
  refine ⟨Nat.le_refl _, ⟨w.1.1.1.2, w.1.1.2⟩, fun r m e => ?_, fun h => ?_, fun h => ?_, fun a m e => ?_, List.mem_cons_self .., fun e m => ?_, ?_⟩
  · simp only [Sig.contract, Sig.regions, List.mem_append, List.mem_flatMap] at m
    rcases m with (m | m) | ⟨x, -, m⟩
    · split at m <;> simp_all
    · split at m <;> simp_all
    · exfalso
      split at m
      · split at m <;> simp at m; subst m; simp only at e; omega
      · simp only [List.mem_cons, List.mem_map] at m
        rcases m with rfl | ⟨_, -, rfl⟩ <;> simp only at e <;> omega
      · cases m
  · simp [Sig.contract, Sig.regions, Nat.ne_of_gt h]
  · simp [Sig.contract, Sig.regions, h]
  · simp only [Sig.contract, Sig.aligns, List.mem_cons, List.mem_filterMap] at m
    rcases m with rfl | ⟨x, -, m⟩
    · rfl
    · exfalso
      split at m <;> try split at m
      all_goals cases m
      all_goals simp only at e; omega
  · simp only [Sig.contract, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at m
    rcases m with m | (((m | m) | m) | m) | rfl
    · exact .inl m
    all_goals right
    · unfold Sig.control at m
      split at m <;> simp at m
      subst m; rename_i h
      simp_all [Sig.sp, Loc.mxcsr, Isa.rsp]
    · simp only [Sig.pointers, List.mem_flatMap] at m
      obtain ⟨x, -, m⟩ := m
      split at m <;> simp only [List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at m
      · subst m; simp [arg_ne]
      · subst m; simp [arg_ne]; omega
      · rcases m with rfl | ⟨_, -, rfl⟩ <;> simp [arg_ne] <;> omega
    · obtain ⟨x, z, rfl⟩ := List.mem_map.1 m
      replace m := List.fst_mem_of_mem_zipIdx z
      refine ⟨?_, nofun⟩
      simp only [Sig.ins, List.mem_flatMap] at m
      obtain ⟨y, -, m⟩ := m
      intro e
      split at m <;> simp only [List.mem_cons, List.mem_map, List.mem_append, List.mem_flatMap, Span.cells, List.not_mem_nil, or_false] at m
      · rw [m] at e; exact arg_ne _ _ (Place.reg.inj e)
      · obtain ⟨_, ⟨_, -, _, -, rfl⟩, m⟩ := m; rw [← m] at e; cases e
      · rcases m with ⟨_, ⟨_, -, _, -, rfl⟩, m⟩ | ⟨_, -, _, ⟨_, -, rfl⟩, m⟩ <;> rw [← m] at e <;> cases e
    · obtain ⟨x, z, rfl⟩ := List.mem_map.1 m
      replace m := List.fst_mem_of_mem_zipIdx z
      refine ⟨fun e => ?_, nofun⟩
      rw [Place.reg.inj e] at m
      revert m; unfold Sig.sp Sig.saved; cases g.a64 <;> decide
    · refine ⟨?_, nofun⟩
      unfold Sig.link Sig.sp; cases g.a64 <;> simp; decide
  · simp [Sig.contract, Sig.link]

theorem routine_framed {p a64 f} (h : ∀ entry, p.labels.lookup f = some entry → Accepted p a64 (modes a64) entry) : FramedRoutine p a64 f := by
  rintro μ entry rfl w ⟨e, he, A⟩ hl
  cases he.symm.trans hl
  refine (shape w entry).framed (h entry hl) fun env β x s u hp L low pre px => ?_
  obtain ⟨T, hT⟩ := A env hp
  obtain ⟨s', y, a, b, -, c⟩ := hT β x s u L low pre px
  exact ⟨s', _, a, b.rip, c⟩

theorem edge_framed {p a64 f} (h : ∀ entry, p.labels.lookup f = some entry → Accepted p a64 (if a64 then [A64.xLoc 18] else []) entry) :
    FramedEdge p a64 f := by
  rintro ins post P F entry ni ⟨e, he, A⟩ hl
  cases he.symm.trans hl
  have ret env β x s u (hp : Loaded env p) (L : Layout env p (Edge.contract a64 ins post p.data.length entry) β)
      (pre : (Edge.contract a64 ins post p.data.length entry).Pre env p β x s) (px : P x) :
      Runs env (x.getD ins.length 0) (Event.Safe β ((Edge.contract a64 ins post p.data.length entry).all p)) u s := by
    obtain ⟨T, hT⟩ := A env hp
    obtain ⟨s', a, b, c⟩ := hT β x s u L pre px
    exact ⟨s', _, a, by have := b.rip; cases a64 <;> exact this, c⟩
  cases a64
  · refine Shape.framed (b := p.data.length) (k := ins.length) ⟨Nat.le_refl _, by decide, ?_, ?_, ?_, ?_, List.mem_cons_self .., fun e m => ?_, ?_⟩
      (h entry hl) fun env β x s u hp L _ => ret env β x s u hp L
    all_goals try (simp [Edge.contract]; done)
    simp only [Edge.contract, Bool.false_eq_true, if_false, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at m
    rcases m with m | ⟨x, m, rfl⟩ | rfl
    · exact .inl m
    · exact .inr ⟨fun e => ni (Place.reg.inj e ▸ List.fst_mem_of_mem_zipIdx m), nofun⟩
    · exact .inr ⟨nofun, nofun⟩
  · intro env β x s u page hp L _ ⟨room, free⟩ pre px
    let t : State := { s with reg := fun l => if l = A64.spLoc then .ofNat 64 (4096 * page + 1024) else s.reg l }
    have pre' : (Edge.contract true ins post p.data.length entry).Pre env p β x t := ⟨pre.rip, pre.data, fun e m => by
      have := pre.places e m
      simp only [Edge.contract, if_true, List.mem_append, List.mem_map, List.mem_singleton] at m
      rcases m with ⟨y, m, rfl⟩ | rfl
      · exact (if_neg fun e : y.1 = A64.spLoc => ni (show A64.spLoc ∈ ins from e ▸ List.fst_mem_of_mem_zipIdx m)).trans this
      · exact this⟩
    refine undisturbed (N := fun a => a.toNat < 4096 * page ∨ 4096 * page + 4096 ≤ a.toNat) (t := t) hp (by decide) (h entry hl) ⟨fun e _ q _ _ _ _ k hk => ⟨?_, fun _ o a => ?_⟩, fun e o q st _ _ z => ?_,
      fun a n => ⟨fun o ho z => ?_, fun o a b => ?_⟩⟩ pre.rip rfl (fun l n => if_neg n) (fun _ _ => rfl) nofun ?_
      (ret env β x s u hp L pre px) (ret env β x t u hp L pre' px)
    · obtain ⟨r, m, o, -, h2, h3, -⟩ := q.resolve_left (by omega)
      have := L.nowrap r m
      have : (β r.base).toNat + r.hi ≤ _ ∨ _ ≤ (β r.base).toNat := free _ (List.mem_map_of_mem m)
      rw [h3]; simp only [pos, addr]; bv_omega
    · have := a.1; have := a.2; simp [arch] at *; omega
    · obtain ⟨r, m, o, -, -, -, w⟩ := q.resolve_left (by omega)
      obtain ⟨j, d, -, rfl⟩ := mem_dataRegions (by simpa [Contract.all, Edge.contract] using m)
      cases w st
    · have : t.reg A64.spLoc = .ofNat 64 (4096 * page + 1024) := rfl
      change a = pos (t.reg A64.spLoc - 1024) o at z
      rw [this] at z; simp only [pos] at z; bv_omega
    · simp at a; omega
    · exact (pre.places (.reg A64.link, .inp ins.length) (by simp [Edge.contract])).symm

theorem copy_framed {p a64 f} (h : ∀ entry, p.labels.lookup f = some entry → Accepted p a64 (modes a64) entry) : FramedCopy p a64 f := by
  rintro env s u n entry page ⟨e, he, A⟩ hl hp rip h2 h32 lt lf ls ⟨room, free⟩ ap ap'
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at free
  obtain ⟨ft, ff, fs⟩ := free
  cases he.symm.trans hl
  obtain ⟨T, hT⟩ := A env hp
  let g : Sig := { a64, params := [] }
  let new : W := .ofNat 64 (4096 * page + 1024)
  let t : State := ⟨fun l => if l = g.sp then new else s.reg l, fun a => if (a - new).toNat < 8 then s.mem (s.reg g.sp + (a - new)) else s.mem a, s.rip⟩
  have tsp : t.reg g.sp = new := if_pos rfl
  have regs l (n : l ≠ g.sp) : t.reg l = s.reg l := if_neg n
  have nn : new.toNat = 4096 * page + 1024 := by rw [BitVec.toNat_ofNat]; omega
  have cell k (hk : k < 8) : t.mem (pos (t.reg g.sp) k) = s.mem (pos (s.reg g.sp) k) := by
    have q : pos new k - new = .ofNat 64 k := by rw [pos, BitVec.add_comm, BitVec.add_sub_cancel]
    rw [tsp]; simp only [t, q]; exact if_pos (by rw [BitVec.toNat_ofNat]; omega)
  obtain ⟨s', a1, a2, -, -, -, a3⟩ := hT s u _ _ _ n rip rfl rfl h2 rfl h32 lt lf ap
    fun e => ⟨ls, ap' e⟩
  obtain ⟨t', b1, b2, -, -, -, b3⟩ := hT t u (s.reg (g.arg 0)) (s.reg (g.arg 1)) new n rip (regs _ (arg_ne g 0)) (regs _ (arg_ne g 1))
    ((regs _ (arg_ne g 2)).trans h2) tsp h32 lt lf ap
    fun e => ⟨by omega, ft.symm.imp (fun _ => by simp only [g]; omega) fun _ => by simp only [g]; omega⟩
  refine undisturbed (g := g) (N := fun a => a.toNat < 4096 * page ∨ 4096 * page + 4096 ≤ a.toNat) (t := t) hp (Nat.zero_le _) (h entry hl) ⟨fun e _ q _ _ _ _ k hk => ?_, fun e o q st ea fit z => ?_,
    fun a n => ⟨fun o ho z => ?_, fun o a b => ?_⟩⟩ rip rfl regs (fun a n => if_neg (by bv_omega)) (fun _ => cell) rfl ⟨s', _, a1, a2, a3⟩ ⟨t', _, b1, b2.trans ?_, b3⟩
  · change (s.reg (g.arg 0)).toNat + n < _ at lt; change (s.reg (g.arg 1)).toNat + n < _ at lf; change (s.reg g.sp).toNat + 8 ≤ _ at ls
    change (s.reg (g.arg 0)).toNat + n ≤ _ ∨ _ ≤ (s.reg (g.arg 0)).toNat at ft; change (s.reg (g.arg 1)).toNat + n ≤ _ ∨ _ ≤ (s.reg (g.arg 1)).toNat at ff
    change (s.reg g.sp).toNat + 8 ≤ _ ∨ _ ≤ (s.reg g.sp).toNat at fs
    change _ ∨ Edge.Within e (s.reg (g.arg 0)) n ∨ _ ∧ (Edge.Within e (s.reg (g.arg 1)) n ∨ _ ∧ Edge.Within e (s.reg g.sp) 8) at q
    change a64 = false → (s.reg g.sp).toNat + 8 ≤ (s.reg (g.arg 0)).toNat ∨ (s.reg (g.arg 0)).toNat + n ≤ (s.reg g.sp).toNat at ap'
    simp only [Edge.Within] at q
    refine ⟨?_, fun st o a z => ?_⟩
    · simp only [pos]; rcases q with q | q | ⟨-, q | ⟨-, q⟩⟩ <;> bv_omega
    · have a1 : 1024 ≤ o := a.1
      have a2 := a.2
      simp only [st, reduceCtorEq, false_and, or_false] at q
      cases a64
      · have := ap' rfl
        change o < 1032 at a2
        simp only [pos] at z; bv_omega
      · change o < 1024 at a2; omega
  · change (s.reg (g.arg 0)).toNat + n < _ at lt
    change (s.reg (g.arg 0)).toNat + n ≤ _ ∨ _ ≤ (s.reg (g.arg 0)).toNat at ft
    simp only [st, reduceCtorEq, false_and, or_false, Edge.Within, ea, tsp, pos] at q
    bv_omega
  · rw [tsp] at z; simp only [pos] at z; bv_omega
  · have : 1024 ≤ o := a
    omega
  · cases a64
    · exact word_congr _ _ _ _ _ _ fun j hj _ => by simpa [tsp] using cell j hj
    · exact regs A64.link (by decide)

end PQ.Stack
