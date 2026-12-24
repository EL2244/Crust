import Proof.Sample.Exec
import Isa.Sym.Sound
import Isa.Abi
/-! # Soundness of the execution with logs -/
namespace PQ.Sample
open Isa Isa.Core X86 Sym

/-- The functions read memory: the number encodes the size and, for a table, its location. -/
def reads (β : Nat → W) (m : Mem) : Calls :=
  ⟨fun f args => (List.range ((f % 256 + 7) / 8)).map (m.word
    ((if f / 256 % 65536 = 0 then 0 else β (f / 256 % 65536 - 1) + BitVec.ofNat 64 (f / 2 ^ 24)) + args.headD 0) (f % 256)),
   fun _ _ => True⟩

theorem reads_word (β m) {size : Nat} (h : size < 256) (a : W) :
    (reads β m).fn size [a] = (List.range ((size + 7) / 8)).map (m.word a size) := by
  simp [reads, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]

theorem reads_table (β m) {size b : Nat} (off : W) (h : size < 256) (hb : b < 65535) (a : W) :
    (reads β m).fn (tableId size b off) [a] = (List.range ((size + 7) / 8)).map (m.word (β b + off + a) size) := by
  have h1 : tableId size b off % 256 = size := by unfold tableId; omega
  have h2 : tableId size b off / 256 % 65536 = b + 1 := by unfold tableId; omega
  have h3 : tableId size b off / 2 ^ 24 = off.toNat := by unfold tableId; omega
  simp [reads, h1, h2, h3]

def Inside (a : W) (n : Nat) (lo : W) (size : Nat) : Prop := lo.toNat ≤ a.toNat ∧ a.toNat + n ≤ lo.toNat + size

def apply (σ : Nat → W) : List Store → Mem → Mem
  | [], m => m
  | s :: r, m => (apply σ r m).write (s.addr.eval σ) s.size (s.words.map (·.eval σ))

/-- The output, what may be read, and the memory at the call. -/
structure World where
  out : W
  size : Nat
  rd : W → Nat → Prop
  m0 : Mem

def World.Same (w : World) (m : Mem) : Prop := ∀ a, ¬ Within a w.out w.size → m a = w.m0 a

structure World.Ok (w : World) (env : Env) (g : Cfg) (β : Nat → W) : Prop where
  top : w.out.toNat + w.size ≤ 2 ^ 64
  rd : ∀ a n, w.rd a n → a.toNat + n ≤ 2 ^ 64 ∧ Apart a n w.out w.size
  layout : Layout env g.p g.c β
  data : DataIn g.p β w.m0
  apart : ∀ j d, g.p.data[j]? = some d → Apart (β j) d.size w.out w.size

def World.Safe (w : World) (g : Cfg) (β : Nat → W) (e : Event) : Prop :=
  e.size = 0 ∨ (e.isStore = true ∧ Inside e.addr e.size w.out w.size) ∨
    (e.isStore = false ∧ (w.rd e.addr e.size ∨ Event.Safe β g.rs e))

def Load.Fine (w : World) (g : Cfg) (σ : Nat → W) (l : Load) : Prop :=
  match l.tab with
  | none => w.rd (l.addr.eval σ) l.size
  | some (b, off, al) => alignOk g.al b (off + l.addr.eval σ) al = true ∧ b < g.nData ∧
      accOk (dataRegions 0 g.p.data) b (off + l.addr.eval σ).toNat l.size false = true

def Fine (w : World) (g : Cfg) (σ : Nat → W) (R : Run) : Prop :=
  (∀ l ∈ R.loads, l.Fine w g σ) ∧ ∀ s ∈ R.stores, Inside (s.addr.eval σ) s.size w.out w.size

def Assumed (σ : Nat → W) (R : Run) : Prop := ∀ a ∈ R.asm, (a.1.eval σ != 0) = a.2

structure Rel (cx : Ctx) (r0 : Loc → W) (m1 : Mem) (R : Run) (s : State) : Prop where
  rip : R.rip.Is cx s.rip
  regs : RegRel cx r0 R.regs s.reg
  mem : s.mem = apply cx.σ R.stores m1

structure Grows (R : Run) (B : Bld) (R' : Run) (B' : Bld) : Prop where
  le : B.le B'
  leaks : ∀ a ∈ R.leaks, a ∈ R'.leaks
  loads : ∀ a ∈ R.loads, a ∈ R'.loads
  stores : ∀ a ∈ R.stores, a ∈ R'.stores
  asm : ∀ a ∈ R.asm, a ∈ R'.asm
  seen : ∀ a ∈ R'.asm, a ∈ R.asm ∨ a.1 ∈ R'.leaks

def Follows (env : Env) (g : Cfg) (R : Run) (B : Bld) (R' : Run) (B' : Bld) : Prop :=
  Grows R B R' B' ∧ ∃ T : (Nat → W) → (Nat → W) → List Event, Only R'.leaks T ∧
    ∀ (w : World) (cx : Ctx) r0 m1 s u, cx.env = env → w.Ok env g cx.β → w.Same m1 → B'.Holds (reads cx.β w.m0) cx.σ →
      Fine w g cx.σ R' → Assumed cx.σ R' → Rel cx r0 m1 R s →
      ∃ n s', run env n u s = some (s', T cx.β cx.σ) ∧ Rel cx r0 m1 R' s' ∧ ∀ e ∈ T cx.β cx.σ, w.Safe g cx.β e

theorem write_outside {m : Mem} {a : W} {n : Nat} {ws : List W} {lo : W} {size : Nat} (h : Inside a n lo size)
    (top : lo.toNat + size ≤ 2 ^ 64) {x : W} (hx : ¬ Within x lo size) : m.write a n ws x = m x := by
  unfold Mem.write
  rw [ite_eq_right]
  intro c
  apply hx
  have := x.isLt
  simp only [Inside, Within, BitVec.toNat_sub] at *
  omega

theorem apply_same {w : World} {σ m1} (top : w.out.toNat + w.size ≤ 2 ^ 64) (h1 : w.Same m1) : ∀ {l : List Store},
    (∀ s ∈ l, Inside (s.addr.eval σ) s.size w.out w.size) → w.Same (apply σ l m1)
  | [], _ => h1
  | s :: r, h => fun a ha => by
    rw [apply, write_outside (h s (List.mem_cons_self ..)) top ha]
    exact apply_same top h1 (fun t ht => h t (List.mem_cons_of_mem _ ht)) a ha

theorem same_at {w : World} {m} (h : w.Same m) {a : W} {n j : Nat} (top : a.toNat + n ≤ 2 ^ 64) (ap : Apart a n w.out w.size)
    (hj : j < n) : m (a + BitVec.ofNat 64 j) = w.m0 (a + BitVec.ofNat 64 j) := by
  apply h
  simp only [Within, Apart, BitVec.toNat_add, BitVec.toNat_ofNat] at *
  omega

theorem same_word {w : World} {m} (h : w.Same m) {a : W} {n : Nat} (top : a.toNat + n ≤ 2 ^ 64) (ap : Apart a n w.out w.size)
    (k : Nat) : m.word a n k = w.m0.word a n k := by
  unfold Mem.word
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  rw [readNat_bit, readNat_bit]
  by_cases c : i < 8 * min 8 (n - 8 * k)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, same_at h top ap (by omega)]
  · simp [c]

theorem nodesFrom_get (cx : Ctx) : ∀ (n i k : Nat), ((nodesFrom i n).getD k (.c 0)).Is cx (if k < n then cx.σ (i + k) else 0)
  | 0, _, _ => rfl
  | n + 1, i, 0 => by simp [nodesFrom, SV.Is]
  | n + 1, i, k + 1 => by
    have := nodesFrom_get cx n (i + 1) k
    simp only [nodesFrom, List.getD_cons_succ, Nat.add_lt_add_iff_right]
    rwa [show i + 1 + k = i + (k + 1) by omega] at this

theorem word_beyond (m : Mem) (a : W) (n k : Nat) (h : ¬ k < (n + 7) / 8) : m.word a n k = 0 := by
  unfold Mem.word
  rw [show min 8 (n - 8 * k) = 0 by omega]; rfl

theorem push_le (B : Bld) (s : Stmt) : B.le (B.push s) := by
  obtain ⟨base, next, rev, memo, flags, want, hits, h⟩ := B
  exact ⟨rfl, fun _ _ H e he => H e (List.mem_cons_of_mem _ he)⟩

theorem push_holds {B : Bld} {s F σ} (H : (B.push s).Holds F σ) : s.Sat F σ B.next := by
  obtain ⟨base, next, rev, memo, flags, want, hits, h⟩ := B
  exact (H _ (List.mem_cons_self ..)).1

theorem atoms_eval {cx : Ctx} {vs ws} {as : List Atom} (A : AllIs cx vs ws) (len : as.length = vs.length)
    (h : ∀ i w, (vs.getD i (.c 0)).Is cx w → (as.getD i (.c 0)).eval cx.σ = w) : as.map (·.eval cx.σ) = ws := by
  have l2 : ∀ {vs ws}, AllIs cx vs ws → vs.length = ws.length := by
    intro vs; induction vs with
    | nil => intro ws h; cases ws; rfl; cases h
    | cons v r ih => intro ws h; cases ws; cases h; simp [ih h.2]
  apply List.ext_getElem
  · simp [len, l2 A]
  · intro i h1 h2
    have := h i _ (A.getD i)
    simp only [List.length_map] at h1
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

theorem access_sound {env : Env} {g : Cfg} {F0 : Calls} (G : g.WF env F0) {i R B acc ld lk loads stores B'}
    (e : access g (SMem.init g.p.data) i R B acc = some (ld, lk, loads, stores, B')) :
    B.le B' ∧ (∀ a ∈ R.leaks, a ∈ lk) ∧ (∀ a ∈ R.loads, a ∈ loads) ∧ (∀ a ∈ R.stores, a ∈ stores) ∧
    ∃ A : (Nat → W) → (Nat → W) → W, Only lk A ∧ ∀ (w : World) (cx : Ctx) r0 m1 (s : State), cx.env = env → w.Ok env g cx.β →
      w.Same m1 → B'.Holds (reads cx.β w.m0) cx.σ → (∀ l ∈ loads, l.Fine w g cx.σ) →
      (∀ t ∈ stores, Inside (t.addr.eval cx.σ) t.size w.out w.size) →
      RegRel cx r0 R.regs s.reg → s.mem = apply cx.σ R.stores m1 →
      accAddr env.sym (env.sym (.code (i + 1))) s acc = A cx.β cx.σ ∧ accAligned (A cx.β cx.σ) acc = true ∧
      LdIs cx ld (accLd s (A cx.β cx.σ) acc) ∧
      accMem s (A cx.β cx.σ) (E.eval env.sym (env.sym (.code (i + 1))) s.reg (accLd s (A cx.β cx.σ) acc)) acc =
        apply cx.σ stores m1 ∧
      ∀ rip l, w.Safe g cx.β (accEvent rip (A cx.β cx.σ) l acc) := by
  unfold access at e
  split at e
  · rename_i ld1 m1' lk1 B1 e1
    cases e
    split at e1
    case isFalse => cases e1
    rename_i ns
    replace ns := (Bool.and_eq_true_iff.1 ns).1
    obtain ⟨l1, k1, A, o1, s1⟩ := doAccess_sound e1
    refine ⟨l1, k1, fun _ h => h, fun _ h => h, A, o1, fun w cx r0 m1 s he W S H _ st RR M => ?_⟩
    subst he
    have same : w.Same s.mem := M ▸ apply_same W.top S st
    have D : DataIn g.p cx.β s.mem := fun j d hd o ho => by
      have nw := W.layout.nowrap ⟨j, 0, d.size, false⟩ (List.mem_append_left _ (by simpa using mem_dataRegions (j := 0) hd))
      rw [← W.data j d hd o ho]
      exact same_at same nw (W.apart j d hd) ho
    obtain ⟨a1, a2, a3, _, a5⟩ := s1 (reads cx.β w.m0) cx r0 s.mem s (G.ok W.layout) (G.rs ▸ W.layout.lay) RR
      (G.rs ▸ SMem.init_sound G.regions D) H
    refine ⟨a1, a2, a3, ?_, fun rip l => ?_⟩
    · cases acc with
      | none => exact M
      | some x => simp only [noStore] at ns; simp only [accMem, ns, ite_true, M]
    · cases acc with
      | none => exact Or.inl rfl
      | some x => simp only [noStore] at ns; exact Or.inr (Or.inr ⟨by simp [accEvent, ns], Or.inr (a5 rip l)⟩)
  · split at e
    · cases e
    rename_i x _
    unfold tableAccess at e
    split at e
    case h_2 =>
      rename_i b off a B1 e1
      split at e
      case isFalse => cases e
      rename_i c
      cases e
      simp only [Bool.and_eq_true, Nat.blt_eq] at c
      obtain ⟨⟨⟨⟨ns, hl⟩, _⟩, c1⟩, c2⟩ := c
      obtain ⟨l1, s1⟩ := splitAddr_sound e1
      refine ⟨Bld.le_trans l1 (push_le ..), fun _ h => List.mem_cons_of_mem _ h,
        fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, fun β σ => β b + off + a.eval σ,
        fun β σ τ h => by simp only [h a (List.mem_cons_self ..)], fun w cx r0 m1 s he W S H rd st RR M => ?_⟩
      subst he
      have same : w.Same s.mem := M ▸ apply_same W.top S st
      obtain ⟨r1, _, r3⟩ := rd _ (List.mem_cons_self ..)
      have ok := G.ok W.layout
      obtain ⟨r, hr, hc⟩ := List.any_eq_true.1 r3
      obtain ⟨j, d, hd, rfl⟩ := dataRegions_mem hr
      simp only [Region.covers, Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq,
        Nat.zero_add] at hc
      obtain ⟨⟨rfl, _⟩, hc⟩ := hc
      have nw := W.layout.nowrap _ (List.mem_append_left _ hr)
      have ap := W.apart j d hd
      have ea : cx.β j + off + a.eval cx.σ = addr cx.β j (off + a.eval cx.σ).toNat := by rw [addr_toNat, BitVec.add_assoc]
      have va : (cx.β j + off + a.eval cx.σ).toNat = (cx.β j).toNat + (off + a.eval cx.σ).toNat := by
        rw [ea]; exact addr_val (by simp only [Nat.zero_add] at nw; omega)
      refine ⟨s1 _ cx r0 _ ok RR ((push_le ..).2 _ _ H), ?_, fun k => ?_, by simp only [accMem, ns, ite_true, M],
        fun rip l => Or.inr (Or.inr ⟨by simp [accEvent, ns], Or.inr (Or.inr ⟨⟨j, 0, d.size, false⟩, by rw [G.rs]; exact List.mem_append_left _ (by simpa using hr),
          (off + a.eval cx.σ).toNat, Nat.zero_le _, hc, by simpa [accEvent] using ea, by simp [accEvent, ns]⟩)⟩)⟩
      · have := alignOk_sound ok.al r1
        simp only [accAligned, beq_iff_eq, BitVec.add_assoc]; exact this
      · have n1 := nodesFrom_get cx ((x.size + 7) / 8) B1.next k
        have sat := push_holds H
        simp only [Nat.zero_add] at nw
        simp only [accLd, hl, ite_true, same_word same (a := cx.β j + off + a.eval cx.σ) (n := x.size) (by omega)
          (by simp only [Apart] at *; omega)]
        by_cases ck : k < (x.size + 7) / 8
        · rw [ite_eq_left ck, sat k ck] at n1
          simpa [reads_table _ _ _ c1 c2, List.getD_eq_getElem?_getD, ck] using n1
        · rw [ite_eq_right ck] at n1
          rwa [word_beyond _ _ _ _ ck]
    unfold wordAccess at e
    split at e
    rename_i v B1 e1
    split at e
    · cases e
    rename_i a B2 e2
    have l1 : B.le B1 := by have := evalE_le g i R.regs [] x.addr B; rwa [e1] at this
    obtain ⟨l2, s2⟩ := toAtom_sound e2
    have ad : ∀ (w : World) (cx : Ctx) r0 (s : State), cx.env = env → w.Ok env g cx.β → B2.Holds (reads cx.β w.m0) cx.σ →
        RegRel cx r0 R.regs s.reg → accAddr env.sym (env.sym (.code (i + 1))) s (some x) = a.eval cx.σ := by
      intro w cx r0 s he W H RR
      subst he
      have := evalE_sound (i := i) (G.ok W.layout) RR (ldIs_nil cx) x.addr B (by rw [e1]; exact l2.2 _ _ H)
      rw [e1] at this
      exact (s2 _ cx _ H this).symm
    split at e
    case isFalse => cases e
    rename_i c
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at c
    have al : ∀ y : W, accAligned y (some x) = true := fun y => by simp [accAligned, c.1.1, Nat.mod_one]
    split at e
    · rename_i ns
      split at e
      case isFalse => cases e
      rename_i hl
      cases e
      refine ⟨Bld.le_trans l1 (Bld.le_trans l2 (push_le ..)), fun _ h => List.mem_cons_of_mem _ h,
        fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, fun _ σ => a.eval σ,
        fun β σ τ h => h a (List.mem_cons_self ..), fun w cx r0 m1 s he W S H rd st RR M => ?_⟩
      have same : w.Same s.mem := M ▸ apply_same W.top S st
      have r1 : w.rd (a.eval cx.σ) x.size := rd _ (List.mem_cons_self ..)
      refine ⟨ad w cx r0 s he W ((push_le ..).2 _ _ H) RR, al _, fun k => ?_, by simp only [accMem, ns, ite_true, M],
        fun rip l => Or.inr (Or.inr ⟨by simp [accEvent, ns], Or.inl r1⟩)⟩
      have n1 := nodesFrom_get cx ((x.size + 7) / 8) B2.next k
      have sat := push_holds H
      simp only [accLd, hl, ite_true, same_word same (W.rd _ _ r1).1 (W.rd _ _ r1).2]
      by_cases ck : k < (x.size + 7) / 8
      · rw [ite_eq_left ck, sat k ck] at n1
        simpa [reads_word _ _ c.2, List.getD_eq_getElem?_getD, ck] using n1
      · rw [ite_eq_right ck] at n1
        rwa [word_beyond _ _ _ _ ck]
    · rename_i ns
      split at e
      · cases e
      rename_i hl
      split at e
      rename_i ws B3 e3
      split at e
      · cases e
      rename_i as B4 e4
      cases e
      have l3 : B2.le B3 := by have := evalList_le g i R.regs [] x.store B2; rwa [e3] at this
      obtain ⟨l4, len, s4⟩ := toAtoms_sound e4
      refine ⟨Bld.le_trans l1 (Bld.le_trans l2 (Bld.le_trans l3 l4)), fun _ h => List.mem_cons_of_mem _ h,
        fun _ h => h, fun _ h => List.mem_cons_of_mem _ h, fun _ σ => a.eval σ,
        fun β σ τ h => h a (List.mem_cons_self ..), fun w cx r0 m1 s he W S H rd st RR M => ?_⟩
      have z : accLd s (a.eval cx.σ) (some x) = fun _ => 0 := by simp [accLd, hl]
      refine ⟨ad w cx r0 s he W (l3.2 _ _ (l4.2 _ _ H)) RR, al _, z ▸ ldIs_nil cx, ?_,
        fun rip l => Or.inr (Or.inl ⟨by simp [accEvent, ns], st _ (List.mem_cons_self ..)⟩)⟩
      subst he
      have A := evalList_sound (i := i) (G.ok W.layout) RR (ldIs_nil cx) x.store B2 (by rw [e3]; exact l4.2 _ _ H)
      rw [e3] at A
      simp only [accMem, ns, apply, z, M, atoms_eval A len (s4 _ cx H)]
      rfl

theorem next_sound {g : Cfg} {i regs ld way B nx v oa B'} (e : next g i regs ld way B nx = some (v, oa, B')) :
    B.le B' ∧ ∀ F (cx : Ctx) r0 r f, g.Ok cx → RegRel cx r0 regs r → LdIs cx ld f → B'.Holds F cx.σ →
      (∀ a, oa = some a → (a.eval cx.σ != 0) = way.getD false) →
      v.Is cx (nextRip (cx.env.sym (.code (i + 1))) (E.eval cx.env.sym (cx.env.sym (.code (i + 1))) r f) nx) := by
  have plain : ∀ nx, (doNext g i regs ld [] [] B nx).map (fun r => (r.1, (none : Option Atom), r.2.2.2)) = some (v, oa, B') →
      B.le B' ∧ ∀ F (cx : Ctx) r0 r f, g.Ok cx → RegRel cx r0 regs r → LdIs cx ld f → B'.Holds F cx.σ →
      (∀ a, oa = some a → (a.eval cx.σ != 0) = way.getD false) →
      v.Is cx (nextRip (cx.env.sym (.code (i + 1))) (E.eval cx.env.sym (cx.env.sym (.code (i + 1))) r f) nx) := by
    intro nx e
    obtain ⟨⟨v1, lk, pa, B1⟩, h, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    obtain ⟨l, _, s⟩ := doNext_sound h
    exact ⟨l, fun F cx r0 r f G R L H _ => s F cx r0 r f G R L H⟩
  unfold next at e
  split at e
  · rename_i c t
    split at e
    · exact plain _ e
    rename_i b
    split at e
    rename_i vc B1 e1
    split at e
    · cases e
    rename_i a B2 e2
    split at e
    rename_i v3 B3 e3
    cases e
    have l1 : B.le B1 := by have := evalE_le g i regs ld c B; rwa [e1] at this
    have l3 : B2.le B' := by have := evalE_le g i regs ld t B2; rwa [e3] at this
    obtain ⟨l2, s2⟩ := toAtom_sound e2
    refine ⟨Bld.le_trans l1 (Bld.le_trans l2 l3), fun F cx r0 r f G R L H ha => ?_⟩
    have c1 := evalE_sound (i := i) G R L c B (by rw [e1]; exact l2.2 _ _ (l3.2 _ _ H))
    rw [e1] at c1
    have c2 := s2 F cx _ (l3.2 _ _ H) c1
    have c3 := evalE_sound (i := i) G R L t B2 (by rw [e3]; exact H)
    rw [e3] at c3
    have := ha a rfl
    rw [c2] at this
    cases b
    · simp only [Option.getD_some, bne_eq_false_iff_eq] at this
      simp only [nextRip, this, ite_true]; rfl
    · simp only [Option.getD_some, bne_iff_ne] at this
      simp only [nextRip, this, ite_false, ite_true]; exact c3
  · split at e
    · cases e
    · exact plain _ e

theorem next_none {g : Cfg} {i regs ld B nx v oa B'} (e : next g i regs ld none B nx = some (v, oa, B')) : oa = none := by
  unfold next at e
  split at e
  · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e
    cases e; rfl
  · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e
    cases e; rfl

theorem micro_sound {env : Env} {g : Cfg} {F0 : Calls} (G : g.WF env F0) {i ins μ way R B R' B'}
    (hr : R.rip = .code i) (hi : g.p.code[i]? = some ins) (hs : sem ins = some μ)
    (e : micro g (SMem.init g.p.data) i μ way R B = some (R', B')) :
    Follows env g R B R' B' ∧ (R'.asm = R.asm ∨ ∃ a b, way = some b ∧ R'.asm = (a, b) :: R.asm) := by
  unfold micro at e
  split at e
  · cases e
  rename_i ld lk1 loads stores B1 e1
  split at e
  · cases e
  rename_i out B2 e2
  split at e
  · cases e
  rename_i out' e3
  split at e
  · cases e
  rename_i lk B4 e4
  simp only [] at e
  split at e
  · cases e
  rename_i B4' e4'
  obtain ⟨l1, k1, k1l, k1s, A, o1, s1⟩ := access_sound G e1
  obtain ⟨l2, s2⟩ := evalSets_sound e2
  obtain ⟨l4, k4, Lk, o4, s4⟩ := doLeaks_sound env e4
  obtain ⟨l6, s6⟩ := addAsserts_sound e4'
  have l7 := evalList_le g i R.regs ld μ.require B4
  have main : ∀ rip oa lk' asm', next g i R.regs ld way B4' μ.next = some (rip, oa, B') → (∀ a ∈ lk, a ∈ lk') →
      (∀ a ∈ R.asm, a ∈ asm') → (∀ a ∈ asm', a ∈ R.asm ∨ a.1 ∈ lk') → (∀ a, oa = some a → (a, way.getD false) ∈ asm') →
      Follows env g R B ⟨out', rip, lk', loads, stores, asm'⟩ B' := by
    intro rip oa lk' asm' e5 k5 ka kb kc
    obtain ⟨l5', s5⟩ := next_sound e5
    have l5 := Bld.le_trans l7 (Bld.le_trans l6 l5')
    refine ⟨⟨Bld.le_trans l1 (Bld.le_trans l2 (Bld.le_trans l4 l5)), fun a h => k5 a (k4 a (k1 a h)), k1l, k1s, ka, kb⟩,
      fun β σ => [accEvent (env.sym (.code i)) (A β σ) (Lk β σ) μ.acc], ?_, fun w cx r0 m1 s u he W S H fine asm RR => ?_⟩
    · intro β σ τ h
      simp only [o4.mono k5 β σ τ h, (o1.mono k4).mono k5 β σ τ h]
    · have H4 := l5.2 _ _ H
      have H2 := l4.2 _ _ H4
      have H1 := l2.2 _ _ H2
      obtain ⟨a1, a2, a3, a4, a5⟩ := s1 w cx r0 m1 s he W S H1 fine.1 fine.2 RR.regs RR.mem
      subst he
      have ok := G.ok W.layout
      have rip0 : s.rip = cx.env.sym (.code i) := by have := RR.rip; rw [hr] at this; exact this
      have lk0 := s4 _ cx _ _ _ rfl ok RR.regs a3 (fun h => by rw [h]; rfl) H4
      have st : Isa.Core.step cx.env (u 0) s = μ.step cx.env.sym (cx.env.sym (.code (i + 1))) (u 0) s := by
        simp only [Isa.Core.step, rip0, G.loaded i ins hi, hs]
      have H6 := l5'.2 _ _ H
      have rq := s6 _ cx _ H6 (evalList_sound ok RR.regs a3 μ.require B4 (l6.2 _ _ H6))
      rw [micro_step_eq] at st
      simp only [a1, a2, rq, Bool.and_self, ite_true, lk0, setAll_append, rip0] at st
      refine ⟨1, _, run_one st, ⟨s5 _ cx _ _ _ ok RR.regs a3 H fun a ha => asm _ (kc a ha),
        setUndef_sound (u 0) e3 (s2 _ cx _ _ _ _ ok RR.regs a3 H2 RR.regs), a4⟩, ?_⟩
      intro ev hev
      rw [List.mem_singleton.1 hev]
      exact a5 _ _
  split at e
  · cases e
  · rename_i rip B5 e5
    cases e
    exact ⟨main _ _ _ _ e5 (fun _ h => h) (fun _ h => h) (fun _ h => Or.inl h) (fun _ h => nomatch h), Or.inl rfl⟩
  · rename_i rip a B5 e5
    cases e
    refine ⟨main _ _ _ _ e5 (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => List.mem_cons_of_mem _ h) (fun x h => ?_)
      (fun _ h => by cases h; exact List.mem_cons_self ..), ?_⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inl h
    · cases way with
      | some b => exact Or.inr ⟨a, b, rfl, rfl⟩
      | none => exact absurd (next_none e5) (by simp)

theorem step_sound {env : Env} {g : Cfg} {F0 : Calls} (G : g.WF env F0) {way R B R' B'}
    (e : step g (SMem.init g.p.data) way R B = some (R', B')) :
    Follows env g R B R' B' ∧ (R'.asm = R.asm ∨ ∃ a b, way = some b ∧ R'.asm = (a, b) :: R.asm) := by
  unfold step at e
  split at e
  case h_2 => cases e
  rename_i i hr
  split at e
  case h_2 => cases e
  rename_i μ h
  obtain ⟨ins, hi, hs⟩ := Option.bind_eq_some_iff.1 h
  exact micro_sound G hr (G.code i ▸ hi) hs e

theorem Follows.refl (env : Env) (g : Cfg) (R B) : Follows env g R B R B :=
  ⟨⟨Bld.le_refl _, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => Or.inl h⟩, fun _ _ => [], fun _ _ _ _ => rfl,
    fun _ _ _ _ s _ _ _ _ _ _ _ RR => ⟨0, s, rfl, RR, fun _ h => nomatch h⟩⟩

theorem Follows.trans {env g R1 B1 R2 B2 R3 B3} (h : Follows env g R1 B1 R2 B2) (k : Follows env g R2 B2 R3 B3) :
    Follows env g R1 B1 R3 B3 := by
  obtain ⟨g1, T1, o1, s1⟩ := h
  obtain ⟨g2, T2, o2, s2⟩ := k
  refine ⟨⟨Bld.le_trans g1.le g2.le, fun a h => g2.leaks a (g1.leaks a h), fun a h => g2.loads a (g1.loads a h),
    fun a h => g2.stores a (g1.stores a h), fun a h => g2.asm a (g1.asm a h), fun a h => ?_⟩,
    fun β σ => T1 β σ ++ T2 β σ, ?_, fun w cx r0 m1 s u he W S H fine asm RR => ?_⟩
  · rcases g2.seen a h with h | h
    · exact (g1.seen a h).imp id (g2.leaks _)
    · exact Or.inr h
  · intro β σ τ h
    simp only [o1.mono g2.leaks β σ τ h, o2 β σ τ h]
  · obtain ⟨n, s', r1, R1, a1⟩ := s1 w cx r0 m1 s u he W S (g2.le.2 _ _ H)
      ⟨fun l h => fine.1 l (g2.loads l h), fun l h => fine.2 l (g2.stores l h)⟩ (fun a h => asm a (g2.asm a h)) RR
    obtain ⟨m, s'', r2, R2, a2⟩ := s2 w cx r0 m1 s' (fun t => u (t + n)) he W S H fine asm R1
    exact ⟨m + n, s'', run_append env n m u s s' s'' _ _ r1 r2, R2, fun e he => (List.mem_append.1 he).elim (a1 e) (a2 e)⟩

theorem Follows.later {env g R1 B1 R2 B2 B3} (h : Follows env g R1 B1 R2 B2) (l : B2.le B3) : Follows env g R1 B1 R2 B3 := by
  obtain ⟨g1, T, o, s⟩ := h
  exact ⟨⟨Bld.le_trans g1.le l, g1.leaks, g1.loads, g1.stores, g1.asm, g1.seen⟩, T, o,
    fun w cx r0 m1 s' u he W S H => s w cx r0 m1 s' u he W S (l.2 _ _ H)⟩

theorem Follows.earlier {env g R1 B0 B1 R2 B2} (l : Bld.le B0 B1) (h : Follows env g R1 B1 R2 B2) : Follows env g R1 B0 R2 B2 := by
  obtain ⟨g1, r⟩ := h
  exact ⟨⟨Bld.le_trans l g1.le, g1.leaks, g1.loads, g1.stores, g1.asm, g1.seen⟩, r⟩

theorem steps_sound {env : Env} {g : Cfg} {F0 : Calls} (G : g.WF env F0) : ∀ {n R B R' B'},
    steps g (SMem.init g.p.data) n R B = some (R', B') → Follows env g R B R' B' ∧ R'.asm = R.asm
  | 0, _, _, _, _, e => by cases e; exact ⟨Follows.refl .., rfl⟩
  | n + 1, R, B, R', B', e => by
    simp only [steps] at e
    split at e
    · cases e
    rename_i R1 B1 e1
    obtain ⟨f1, a1⟩ := step_sound G e1
    obtain ⟨f2, a2⟩ := steps_sound G e
    refine ⟨f1.trans f2, a2.trans ?_⟩
    rcases a1 with a1 | ⟨_, _, h, _⟩
    · exact a1
    · cases h

/-- Every end is reached as described, and one of the ends fits each valuation. -/
theorem explore_sound {env : Env} {g : Cfg} {F0 : Calls} (G : g.WF env F0) : ∀ {pl : Plan} {R B l B'},
    explore g (SMem.init g.p.data) pl R B = some (l, B') →
      B.le B' ∧ (∀ R' ∈ l, Follows env g R B R' B') ∧ ∀ σ, Assumed σ R → ∃ R' ∈ l, Assumed σ R'
  | .leaf n, R, B, l, B', e => by
    obtain ⟨⟨R1, B1⟩, h, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    obtain ⟨f, a⟩ := steps_sound G h
    exact ⟨f.1.le, fun _ h => List.mem_singleton.1 h ▸ f, fun σ h => ⟨R1, List.mem_singleton.2 rfl, fun x hx => h x (a ▸ hx)⟩⟩
  | .fork n t f, R, B, l, B', e => by
    simp only [explore] at e
    split at e
    · cases e
    rename_i R0 B0 e0
    split at e
    · cases e
    rename_i R1 B1 e1
    split at e
    · cases e
    rename_i l1 B2 e2
    split at e
    · cases e
    rename_i R2 B3 e3
    split at e
    case isFalse => cases e
    rename_i hd
    split at e
    · cases e
    rename_i l2 B4 e4
    cases e
    obtain ⟨f0, a0⟩ := steps_sound G e0
    obtain ⟨f1, a1⟩ := step_sound G e1
    obtain ⟨x2, f2, c2⟩ := explore_sound G e2
    obtain ⟨f3, a3⟩ := step_sound G e3
    obtain ⟨x4, f4, c4⟩ := explore_sound G e4
    refine ⟨Bld.le_trans f0.1.le (Bld.le_trans f1.1.le (Bld.le_trans x2 (Bld.le_trans f3.1.le x4))), fun R' h => ?_, fun σ h => ?_⟩
    · rcases List.mem_append.1 h with h | h
      · exact ((f0.trans f1).trans (f2 R' h)).later (Bld.le_trans f3.1.le x4)
      · exact f0.trans ((f3.trans (f4 R' h)).earlier (Bld.le_trans f1.1.le x2))
    · have h0 : Assumed σ R0 := fun x hx => h x (a0 ▸ hx)
      have left : Assumed σ R1 → ∃ R' ∈ l1 ++ l2, Assumed σ R' := fun k =>
        let ⟨R', m, a⟩ := c2 σ k; ⟨R', List.mem_append_left _ m, a⟩
      have right : Assumed σ R2 → ∃ R' ∈ l1 ++ l2, Assumed σ R' := fun k =>
        let ⟨R', m, a⟩ := c4 σ k; ⟨R', List.mem_append_right _ m, a⟩
      rcases a1 with a1 | ⟨a, _, h1, a1⟩
      · exact left fun x hx => h0 x (a1 ▸ hx)
      rcases a3 with a3 | ⟨b, _, h3, a3⟩
      · exact right fun x hx => h0 x (a3 ▸ hx)
      cases h1; cases h3
      rw [a1, a3] at hd
      have : a = b := by simpa using hd
      subst this
      cases c : (a.eval σ != 0)
      · refine right fun x hx => ?_
        rcases List.mem_cons.1 (a3 ▸ hx) with rfl | hx
        · exact c
        · exact h0 x hx
      · refine left fun x hx => ?_
        rcases List.mem_cons.1 (a1 ▸ hx) with rfl | hx
        · exact c
        · exact h0 x hx

end PQ.Sample
