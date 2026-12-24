import TCB.Modes
import Isa.AbiLemmas
import Isa.Sym.Bytes
/-! # A loop that copies 32 bytes per iteration, with the last 32 bytes read first and written last -/
namespace PQ.Edge
open Isa
open Isa.Core
open Isa.X86

def block (m : Mem) (a : W) : List W := [m.word a 32 0, m.word a 32 1, m.word a 32 2, m.word a 32 3]

def off (a : W) (k : Nat) : W := a + BitVec.ofNat 64 k

theorem byte_block (m : Mem) (a : W) {j : Nat} (h : j < 32) : byteOf (block m a) j = m (off a j) := by
  have one : ∀ i, i < 4 → ∀ r, r < 8 → byteOf [m.word a 32 i] r = m (off a (8 * i + r)) := fun i hi r hr => by
    have := byteOf_rd m (fun _ => a) 0 (8 * i) 8 r hr (Nat.le_refl _)
    have e := word_eq_rd m (fun _ => a) 0 0 32 i
    rw [show min 8 (32 - 8 * i) = 8 by omega, Nat.zero_add] at e
    rw [← e] at this
    simpa [addr, off] using this
  have := one (j / 8) (by omega) (j % 8) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod] at this
  rw [← this]
  have : j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 ∨ j / 8 = 3 := by omega
  rcases this with e | e | e | e <;> simp [byteOf, block, e, Nat.div_eq_of_lt (Nat.mod_lt j (show 0 < 8 by decide))]

theorem off_toNat {a : W} {k : Nat} (h : a.toNat + k < 2 ^ 64) : (off a k).toNat = a.toNat + k := by
  rw [off, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem sub_toNat (x a : W) : (x - a).toNat = (x.toNat + (2 ^ 64 - a.toNat)) % 2 ^ 64 := by
  rw [BitVec.toNat_sub]; congr 1; omega

/-- The first `k` bytes have been copied. -/
def Copied (m m' : Mem) (t f : W) (k : Nat) : Prop := ∀ a, m' a = if (a - t).toNat < k then m (f + (a - t)) else m a

/-- One more block, read where the memory is unchanged. -/
theorem Copied.write {m m' src : Mem} {t f : W} {k j n : Nat} (h : Copied m m' t f k) (hj : j ≤ k) (hk : k ≤ j + 32) (hn : j + 32 ≤ n)
    (ht : t.toNat + n < 2 ^ 64) (old : ∀ r, r < 32 → src (off (off f j) r) = m (off (off f j) r)) :
    Copied m (m'.write (off t j) 32 (block src (off f j))) t f (j + 32) := fun a => by
  have e := sub_toNat a (off t j)
  have e' := sub_toNat a t
  have la := a.isLt
  rw [off_toNat (by omega)] at e
  unfold Mem.write
  split
  · rename_i c
    rw [byte_block _ _ c, old _ c, ite_eq_left (by omega)]
    congr 1
    simp only [off, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.add_assoc]; congr 1
    bv_omega
  · rw [h a]
    by_cases c : (a - t).toNat < k
    · rw [ite_eq_left c, ite_eq_left (by omega)]
    · rw [ite_eq_right c, ite_eq_right (by omega)]

def ev (env : Env) (i : Nat) (a : W := 0) (size := 0) (store := false) : Event := ⟨env.sym (.code i), a, size, store, []⟩

/-- The three parts of the code. -/
structure Parts (env : Env) (a64 : Bool) (entry more fin : Nat) (At : W → W → Nat → Nat → List W → State → Prop)
    (End : W → Nat → List W → State → Prop) (Th : W → Nat → List Event) (Tb : W → W → Nat → List Event)
    (Tt : W → Nat → W → List Event) (g : Sig) : Prop where
  head : ∀ (s : State) u t f n, s.rip = env.sym (.code entry) → s.reg (g.arg 0) = t → s.reg (g.arg 1) = f →
    s.reg (g.arg 2) = BitVec.ofNat 64 n → 32 ≤ n →
    ∃ k s', run env k u s = some (s', Th f n) ∧ s'.rip = env.sym (.code more) ∧ At t f n 0 (block s.mem (off f (n - 32))) s' ∧
      s'.mem = s.mem ∧ ∀ l ∈ g.sp :: A64.link :: g.saved ++ g.fixed, s'.reg l = s.reg l
  body : ∀ (s : State) u t f n i V, s.rip = env.sym (.code more) → At t f n i V s → 32 * i + 32 ≤ n → n < 2 ^ 64 →
    ∃ k s', run env k u s = some (s', Tb t f i) ∧ s'.mem = s.mem.write (off t (32 * i)) 32 (block s.mem (off f (32 * i))) ∧
      (∀ l ∈ g.sp :: A64.link :: g.saved ++ g.fixed, s'.reg l = s.reg l) ∧
      if 32 * i + 64 < n then s'.rip = env.sym (.code more) ∧ At t f n (i + 1) V s' else s'.rip = env.sym (.code fin) ∧ End t n V s'
  tail : ∀ (s : State) u t n m a sp, s.rip = env.sym (.code fin) → End t n (block m a) s → s.reg g.sp = sp → 32 ≤ n →
    ∃ k s', run env k u s = some (s', Tt t n sp) ∧ s'.mem = s.mem.write (off t (n - 32)) 32 (block m a) ∧
      s'.rip = (if a64 then s.reg A64.link else s'.mem.word sp 8 0) ∧ s'.reg g.sp = (if a64 then sp else sp + 8) ∧
      ∀ l ∈ g.saved ++ g.fixed, s'.reg l = s.reg l
  headSafe : ∀ f n, ∀ e ∈ Th f n, e.size = 0 ∨ e.isStore = false ∧ e.addr = off f (n - 32) ∧ e.size = 32
  bodySafe : ∀ t f i, ∀ e ∈ Tb t f i, e.size = 0 ∨ e.size = 32 ∧ (e.addr = off t (32 * i) ∨ e.isStore = false ∧ e.addr = off f (32 * i))
  tailSafe : ∀ t n sp, ∀ e ∈ Tt t n sp, e.size = 0 ∨ e.size = 32 ∧ e.addr = off t (n - 32) ∨
    a64 = false ∧ e.isStore = false ∧ e.addr = sp ∧ e.size = 8

theorem within {e : Event} {a : W} {j n : Nat} (h : e.addr = off a j) (hn : j + e.size ≤ n) : Within e a n := by
  rw [Within, h, off, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega

/-- The iterations from number `i` on, of which there are `c + 1`. -/
def turns (Tb : W → W → Nat → List Event) (t f : W) : Nat → Nat → List Event
  | 0, i => Tb t f i
  | c + 1, i => Tb t f i ++ turns Tb t f c (i + 1)

theorem Parts.loop {env a64 entry more fin At End Th Tb Tt g} (P : Parts env a64 entry more fin At End Th Tb Tt g) {t f : W} {n V m}
    (ht : t.toNat + n < 2 ^ 64) (hf : f.toNat + n < 2 ^ 64) (apart : t.toNat + 32 ≤ f.toNat ∨ f.toNat + n ≤ t.toNat) :
    ∀ c i (s : State) u, s.rip = env.sym (.code more) → At t f n i V s → Copied m s.mem t f (32 * i) →
      32 * (i + c) + 32 ≤ n → (c = 0 ∨ 32 * (i + c) + 32 < n) → n ≤ 32 * (i + c) + 64 →
      ∃ k s', run env k u s = some (s', turns Tb t f c i) ∧ s'.rip = env.sym (.code fin) ∧ End t n V s' ∧
        Copied m s'.mem t f (32 * (i + c) + 32) ∧ (∀ l ∈ g.sp :: A64.link :: g.saved ++ g.fixed, s'.reg l = s.reg l) ∧
        ∀ e ∈ turns Tb t f c i, e.size = 0 ∨ Within e t n ∨ e.isStore = false ∧ Within e f n := by
  have turn : ∀ i (s s' : State), Copied m s.mem t f (32 * i) → 32 * i + 32 ≤ n →
      s'.mem = s.mem.write (off t (32 * i)) 32 (block s.mem (off f (32 * i))) → Copied m s'.mem t f (32 * i + 32) := by
    intro i s s' h hi e
    refine e ▸ h.write (Nat.le_refl _) (by omega) hi ht fun r hr => ?_
    have := sub_toNat (off (off f (32 * i)) r) t
    rw [off_toNat (by rw [off_toNat (by omega)]; omega), off_toNat (by omega)] at this
    rw [h, ite_eq_right (by omega)]
  have safe : ∀ i, 32 * i + 32 ≤ n → ∀ e ∈ Tb t f i, e.size = 0 ∨ Within e t n ∨ e.isStore = false ∧ Within e f n := fun i hi e he => by
    rcases P.bodySafe t f i e he with z | ⟨z, a | ⟨b, a⟩⟩
    · exact .inl z
    · exact .inr (.inl (within a (by omega)))
    · exact .inr (.inr ⟨b, within a (by omega)⟩)
  intro c
  induction c with
  | zero =>
    intro i s u rip at_ cp h1 _ h3
    obtain ⟨k, s', r, mem, keep, nx⟩ := P.body s u t f n i V rip at_ h1 (by omega)
    rw [ite_eq_right (by omega)] at nx
    exact ⟨k, s', r, nx.1, nx.2, turn i s s' cp h1 mem, keep, safe i h1⟩
  | succ c ih =>
    intro i s u rip at_ cp h1 h2 h3
    obtain ⟨k, s1, r, mem, keep, nx⟩ := P.body s u t f n i V rip at_ (by omega) (by omega)
    rw [ite_eq_left (by omega)] at nx
    obtain ⟨k2, s2, r2, a, b, cp2, keep2, sf⟩ := ih (i + 1) s1 (fun x => u (x + k)) nx.1 nx.2 (turn i s s1 cp (by omega) mem)
      (by omega) (by omega) (by omega)
    refine ⟨k + k2, s2, Abi.run_append env k k2 u s s1 s2 _ _ r r2, a, b, ?_, fun l hl => (keep2 l hl).trans (keep l hl), fun e he => ?_⟩
    · rwa [show i + 1 + c = i + (c + 1) by omega] at cp2
    · exact (List.mem_append.1 he).elim (safe i (by omega) e) (sf e)

theorem word_congr {m m' : Mem} {a : W} (h : ∀ j, j < 8 → m' (off a j) = m (off a j)) : m'.word a 8 0 = m.word a 8 0 := by
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6; have := h 7
  simp_all [Mem.word, Mem.readNat, off, BitVec.add_assoc]

theorem copies {p name a64 entry} (label : p.labels.lookup name = some entry)
    (h : ∀ env, Loaded env p → ∃ more fin At End Th Tb Tt,
      Parts env a64 entry more fin At End Th Tb Tt { a64, params := [], mx := false }) : Copies p name a64 := by
  refine ⟨entry, label, fun env hl => ?_⟩
  obtain ⟨more, fin, At, End, Th, Tb, Tt, P⟩ := h env hl
  refine ⟨fun t f n sp => Th f n ++ turns Tb t f ((n - 33) / 32) 0 ++ Tt t n sp,
    fun s u t f sp n rip a0 a1 a2 hsp n32 ht hf apart stack => ?_⟩
  obtain ⟨k1, s1, r1, rip1, at1, mem1, keep1⟩ := P.head s u t f n rip a0 a1 a2 n32
  obtain ⟨k2, s2, r2, rip2, end2, cp, keep2, safe⟩ := P.loop (m := s.mem) ht hf apart ((n - 33) / 32) 0 s1 (fun x => u (x + k1)) rip1 at1
    (fun a => by simp [mem1]) (by omega) (by omega) (by omega)
  obtain ⟨k3, s3, r3, mem3, rip3, sp3, keep3⟩ := P.tail s2 (fun x => u (x + (k1 + k2))) t n _ _ sp rip2 end2
    ((keep2 _ (by simp)).trans ((keep1 _ (by simp)).trans hsp)) n32
  have all : Copied s.mem s3.mem t f n := by
    have := cp.write (src := s.mem) (j := n - 32) (n := n) (by omega) (by omega) (by omega) ht fun _ _ => rfl
    rwa [← mem3, show n - 32 + 32 = n by omega] at this
  refine ⟨s3, steps_iff.2 ⟨_, Abi.run_append env _ k3 u s s2 s3 _ _ (Abi.run_append env k1 k2 u s s1 s2 _ _ r1 r2) r3⟩, ?_, sp3,
    fun l hl => (keep3 l hl).trans ((keep2 l (by simp at hl ⊢; simp [hl])).trans (keep1 l (by simp at hl ⊢; simp [hl]))), all, fun e he => ?_⟩
  · rw [rip3]
    cases a64
    · obtain ⟨c1, c2⟩ := stack rfl
      refine word_congr fun j hj => ?_
      have := sub_toNat (off sp j) t
      rw [off_toNat (by omega)] at this
      rw [all, ite_eq_right (by omega)]
    · exact (keep2 _ (by simp)).trans (keep1 _ (by simp))
  · rcases List.mem_append.1 he with he | he
    · rcases List.mem_append.1 he with he | he
      · exact (P.headSafe f n e he).imp_right fun ⟨a, b, c⟩ => .inr ⟨a, .inl (within b (by omega))⟩
      · exact (safe e he).imp_right (·.imp_right fun ⟨a, b⟩ => ⟨a, .inl b⟩)
    · rcases P.tailSafe t n sp e he with z | ⟨a, b⟩ | ⟨a, b, c, d⟩
      · exact .inl z
      · exact .inr (.inl (within b (by omega)))
      · exact .inr (.inr ⟨b, .inr ⟨a, by simp [Within, c, d]⟩⟩)

end PQ.Edge
