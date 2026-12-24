import Proof.Link.Text
import Proof.Link.Through
import Proof.Port.Keccak
import Proof.Port.Touching
import Proof.Sha3.Final
import Proof.Dsa.Apart
/-! # The functions that call Keccak on strings of any length, in the linked program -/
namespace PQ.Port
open NistP.Edge PQ.Top Dsa.C

variable {L : Program} {X : Outside} {Λ : Leak}

theorem Touching.steady {f} {μ : Meaning} (h : Touching L X Λ f μ) (k : ∀ m n a, μ.sig.touched m a = μ.sig.touched n a) : Steady L X Λ f μ :=
  let ⟨s, h⟩ := h
  ⟨fun z a x => s z a x (μ.sig.touched #[] a), fun m a i h1 h2 h3 h4 h5 => let ⟨v, m', e, r⟩ := h m a i h1 h2 h3 h4 h5; ⟨v, m', _, e, by rw [k m #[]], r⟩⟩

theorem alike_loaded {m n : Mem} (h : Alike m n) (k : L.Loaded n) : L.Loaded m := fun g d e => by
  have := congrArg (·[g]?) h
  simp only [calm, Array.getElem?_map, k g d e, Option.map_some, Option.map_eq_some_iff] at this
  obtain ⟨x, a, b⟩ := this
  have w : x.writable = false := congrArg Block.writable b
  rw [a, ← show calmBlock x = x by cases x; cases w; rfl, b]; rfl

theorem one_inside {f a64 st r n T} (h : ServesWith L X Λ f ((Common.one a64 r n).meaning st) T) {m p q ins} (ld : L.Loaded m)
    (fit : (Keccak.oneSig a64 st r n).Fits m [.ptr p, .ptr q, .int n]) (e : (Keccak.oneSig a64 st r n).inCells m [.ptr p, .ptr q, .int n] = List.map cells ins) :
    ∃ m' l, Ev L X Λ (.call f [.ptr p, .ptr q, .int n]) #[] m (.ok [.unset]) #[] m' l ∧ T m.size [.ptr p, .ptr q, .int n] [] l ∧ L.Loaded m' ∧
      Alike m' (m.write p (bytes (raw (Isa.bytesOf (Keccak.oneResult a64 r n (toWords ins.flatten)) 200)))) := by
  have room : m.room p 200 1 = true := by
    obtain ⟨-, l, e, ok, -⟩ := fit
    simp [Keccak.oneSig, Param.both, Param.input, Param.areas] at e
    subst e
    exact (ok _ (List.mem_cons_self ..)).2 rfl
  have plain {x : Ptr} {k b} (c : m.read (plus x 0) (k - 0) = cells b) (j) (hj : j < k) : plainCell (m.cell x.blk (x.off + j)) := by
    have := congrArg (·[j]?) c
    simp only [Mem.read, plus, Nat.sub_zero, List.getElem?_map, List.getElem?_range hj, Option.map_some, cells] at this
    obtain ⟨y, -, z⟩ := Option.map_eq_some_iff.1 this.symm
    exact .inr ⟨_, z.symm⟩
  obtain ⟨a, b, rfl⟩ : ∃ a b, ins = [a, b] := match ins, (show 2 = (ins.map cells).length from congrArg List.length e) with | [a, b], _ => ⟨a, b, rfl⟩
  obtain ⟨v, m', l, ev, t, res, sz, fm, fr⟩ := h m _ _ ld fit (fun _ _ _ _ _ _ x k => by
    simp [Common.meaning, onWords, Keccak.oneSig, Param.both, Param.input] at k
    rcases k with ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩
    · exact plain (List.head_eq_of_cons_eq e)
    · exact plain (List.head_eq_of_cons_eq (List.tail_eq_of_cons_eq e))) e trivial
  obtain ⟨_, ⟨_, rfl, rfl⟩, oc, hv⟩ := res.resolve_right fun x => x.2.1
  obtain rfl : v = .unset := hv
  have oc : m'.read p 200 = cells (Isa.bytesOf (Keccak.oneResult a64 r n (toWords [a, b].flatten)) 200) := List.head_eq_of_cons_eq oc
  generalize ho : Isa.bytesOf _ 200 = o at oc ⊢
  have lo : o.length = 200 := by simp [← ho]
  rw [cells_eq] at oc
  have f := Ly.ok_facts (Ly.room_ok room)
  have al : Alike m' (m.write p (bytes (raw o))) := by
    refine alike_of (fun b => (fm b).trans (Mem.shape_write ..).symm) fun b x => ?_
    rw [Mem.cell_write]
    split
    · rename_i h
      have l : x - p.off < 200 := by simpa [bytes, lo] using h.2.2.1
      rw [← oc, h.1]; simp [Mem.read, l, show p.off + (x - p.off) = x by omega]
    · rename_i h
      refine (fr b x).resolve_right fun ⟨⟨_, _, _, _, _, _, p', s', k, k', w⟩, _⟩ => h ?_
      simp [Common.meaning, onWords, Keccak.oneSig, Param.both, Param.input] at k
      rcases k with ⟨⟨-, -, -, rfl, rfl, -⟩, rfl⟩ | ⟨⟨-, -, -, rfl, rfl, -⟩, rfl⟩ <;> simp at k'
      subst k'
      obtain ⟨rfl, w⟩ := w
      simp [bytes, lo] at w ⊢; omega
  exact ⟨m', l, ev, t, alike_loaded al (loaded_write ld room _), al⟩

def pair : Sha3.Pair := ⟨"fastpq_keccak_one136_portable", "fastpq_keccak_one168_portable", true, 0⟩

/-- The two routines satisfy their contracts in their file. -/
def Hashing : Prop := ∀ f μ, pair.Routines f μ → ∀ X Λ, Steady (wrapped keccakText) X Λ f μ

theorem hashing (a : ∀ c ∈ Keccak.counts, Absorbing pair.a 17 c) (b : ∀ c ∈ Keccak.counts, Absorbing pair.b 21 c) : Hashing := by
  have c : ∀ n < 13, 1 ≤ n → n ∈ Keccak.counts := by decide
  rintro f μ ⟨n, hn, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  exacts [a n (c n (by omega) hn.1), b n (c n (by omega) hn.1)]

theorem Hashing.linked (h : Hashing) {f μ} (r : pair.Routines f μ) : Steady image X Λ f μ := by
  have := Touching.linked (X := X) (Λ := Λ) keccak_in (by obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := r <;> exact fun _ => id) (.of (h f μ r nowhere silent))
  rw [exported (f := f) (by obtain ⟨_, _, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := r <;> decide +kernel)] at this
  have k (r n) (m m' : Mem) (a) : (Keccak.oneSig true 0 r n).touched m a = (Keccak.oneSig true 0 r n).touched m' a := by
    rcases a with _ | ⟨u, _ | ⟨v, _ | ⟨w, _⟩⟩⟩ <;> (try cases u) <;> (try cases v) <;> (try cases w) <;> rfl
  obtain ⟨n, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := r <;> exact this.steady (k _ _)

theorem obeying : ∃ X Λ, ∀ f μ, pair.Routines f μ → Obeys X f μ ∧ Shows Λ f μ := by
  refine (obeyed ?_ ?_).2
  · rintro f μ ⟨n, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ <;>
      exact ⟨Common.total _ rfl, by simp [Common.meaning, onWords, Keccak.oneSig, Sig.tidy, Param.both, Param.input, spansApart]⟩
  · rintro f μ μ' m m' args ⟨n, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ ⟨n', -, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩ a b
    · cases (a.const (i := 2) rfl).symm.trans (b.const (i := 2) rfl); rfl
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · cases (a.const (i := 2) rfl).symm.trans (b.const (i := 2) rfl); rfl

/-- One trace function for all calls of the two routines. -/
theorem Hashing.traces (h : Hashing) : ∃ G : Nat → String → List Val → List Event, ∀ f r n, f = pair.a ∧ r = 17 ∨ f = pair.b ∧ r = 21 → 1 ≤ n ∧ n ≤ 12 →
    ServesWith image X Λ f ((Common.one true r n).meaning 0) fun z a s l => a.getLast? = some (.int n) → s = [] → l = G z f a := by
  have : ∀ f n, ∃ s : Nat → List Val → List Bytes → List Event, ∀ r, f = pair.a ∧ r = 17 ∨ f = pair.b ∧ r = 21 → 1 ≤ n ∧ n ≤ 12 →
      ServesWith image X Λ f ((Common.one true r n).meaning 0) fun z a x l => l = s z a x := fun f n => by
    by_cases c : ∃ r, (f = pair.a ∧ r = 17 ∨ f = pair.b ∧ r = 21) ∧ 1 ≤ n ∧ n ≤ 12
    · obtain ⟨r, c, k⟩ := c
      obtain ⟨s, e⟩ := h.linked (X := X) (Λ := Λ) (f := f) (μ := (Common.one true r n).meaning 0) ⟨n, k, by rcases c with ⟨a, rfl⟩ | ⟨a, rfl⟩; exacts [.inl ⟨a, rfl⟩, .inr ⟨a, rfl⟩]⟩
      refine ⟨s, fun r' c' _ => ?_⟩
      rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases c' with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> first | exact e | exact absurd y (by decide)
    · exact ⟨fun _ _ _ => [], fun r a b => (c ⟨r, a, b⟩).elim⟩
  obtain ⟨s, e⟩ := Classical.skolem.1 fun f => Classical.skolem.1 (this f)
  refine ⟨fun z f a => s f ((a.getLast?.bind Val.nat).getD 0) z a [], fun f r n c k m a i h1 h2 h3 h4 h5 => ?_⟩
  obtain ⟨v, m', l, x, y, z⟩ := e f n r c k m a i h1 h2 h3 h4 h5
  exact ⟨v, m', l, x, fun u w => by rw [y, w]; simp only [u]; rfl, z⟩

def msg := msgFor pair.a
quiet_plan msgPlan for msg, [("message_state", [])], ["fastpq_keccak_one136_portable"], []

theorem Hashing.message (h : Hashing) {T s} (g : Sig) (like : Like (Dsa.messageState T s).sig g) :
    Steady image X Λ "message_state" { Dsa.messageState T s with sig := g } := by
  obtain ⟨Y, _, o⟩ := obeying
  obtain ⟨G, k⟩ := h.traces (X := X) (Λ := Λ)
  have ho : ∀ n, 1 ≤ n → n ≤ 12 → Obeys Y pair.a (one true 0 n) := fun n a b => (o _ _ ⟨n, ⟨a, b⟩, .inl ⟨rfl, rfl⟩⟩).1
  refine Steady.into (P := msg) (G := G) (by decide +kernel) (fun a m => ite_eq_right fun x => absurd x.1 (by decide)) (fun f a m r e => ?_)
    (.of_check (by decide +kernel)) (fun f a m r n e al ld => ?_) ((message_only (ι := Unit) (.refl _) (by decide +kernel) msgPlan.quiet (fun _ => ho) g like).at ())
  all_goals
    obtain ⟨rfl, c, ins, h1, h2, fit, i⟩ := proper e
    obtain ⟨p, q, rfl, -, x⟩ := only_call ho h1 h2 fit i
    cases x.symm.trans e
  · simp
  · obtain ⟨fit, i⟩ := Proper.alike al fit i
    obtain ⟨n', l, ev, t, ld', a⟩ := one_inside (k _ 17 c (.inl ⟨rfl, rfl⟩) ⟨h1, h2⟩) ld fit i
    exact ⟨n', (al.write ..).trans a.symm, ld', by rw [al.size]; cases t rfl rfl; exact ev⟩

def zeros : Nat × List Init := Text.portable.data.headD default
def part : Program := pair.part zeros
quiet_plan spongePlan for part, [("absorb_at", []), ("squeeze_at", [])], ["fastpq_keccak_one136_portable", "fastpq_keccak_one168_portable", "keccak_one"], []
def sponge : Program := ⟨part.funcs ++ [("keccak_one", Text.portable.keccak_one), ("fastpq_sha3_absorb_portable", Text.portable.fastpq_sha3_absorb_portable),
  ("fastpq_sha3_squeeze_portable", Text.portable.fastpq_sha3_squeeze_portable)], part.data⟩

theorem pair_in {P} (c : pair.checks zeros "portable" P = true) : pair.In zeros "portable" P := by
  simp only [Sha3.Pair.checks, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.all_cons, List.all_nil, and_true] at c
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4, c5⟩, ne⟩, one⟩, c6⟩, c7⟩ := c
  exact ⟨.of_check (by simpa using c1), .of_check c2, c3, ⟨c4.1, c5.1, c4.2, c5.2⟩, ne, one, c6, c7, fun _ => spongePlan.quiet⟩

theorem Hashing.sha3 (h : Hashing) {f μ} (a : Sha3.api Sha3.Stands "portable" f μ) (g : Sig) (like : Like μ.sig g) : Steady image X Λ f { μ with sig := g } := by
  obtain ⟨Y, _, o⟩ := obeying
  obtain ⟨G, k⟩ := h.traces (X := X) (Λ := Λ)
  have I : pair.In zeros "portable" sponge := pair_in (by decide +kernel)
  refine Steady.into (P := sponge) (G := G) (by decide +kernel) (fun a m => ite_eq_right ?_) (fun f a m r e => ?_)
    (.of_check (by decide +kernel)) (fun f a m r n e al ld => ?_) ((Sha3.steady_held (ι := Unit) I fun _ => o).elim fun s k => ⟨s f, k () f μ a g like⟩)
  · rintro ⟨_, _, _, _, _, _, ⟨x, -⟩ | ⟨x, -⟩, -⟩ <;> exact absurd x (by decide)
  all_goals
    obtain ⟨r, p, q, j, s, d, c, rfl, fit⟩ := pair.proper e
    rw [(pair.held_eq o c fit).1] at e; cases e
  · simp
  · obtain ⟨lc, ld', hn, room, hc, hd, ap⟩ := fit
    rw [al.room] at room
    have hc := al.holds hc
    have hd := al.holds hd
    obtain ⟨n', l, ev, t, ld', a⟩ := one_inside (p := p) (q := q) (ins := [cooked s, cooked d]) (k _ r j c hn) ld
      ⟨rfl, [[⟨p, 200, 1, true⟩], [⟨q, 8 * r * j, 1, false⟩], []], by simp [Keccak.oneSig, Param.both, Param.input, Param.areas], by
        have := hd.1; rw [ld'] at this
        simp [widen, room, Ly.room_ok room, this], by simpa using ap⟩
      (by
        have h1 := hc.2; have h2 := hd.2
        rw [lc] at h1; rw [ld'] at h2
        simp [Sig.inCells, Keccak.oneSig, Param.both, Param.input, spanCells, plus, cells_eq, raw_cooked, bytes, ← h1, ← h2])
    exact ⟨n', (al.write ..).trans a.symm, ld', by rw [al.size]; cases t rfl rfl; exact ev⟩

end PQ.Port
