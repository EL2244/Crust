import Refine.MoulinMajorityFull.Proof.ProgramModel
open Refine.MoulinMajorityFull Moulin
noncomputable section
namespace MoulinMajority
open Classical Finset Shared.Games Moulin.Proof
variable {S α β : Type}

def Program.first : Program S α → List (Relation S) | .step c _ => c | _ => []
def Program.next : Program S α → List (Fp × S) → Program S α | .step _ k, r => k r | p, _ => p
def Program.Live : Program S α → Prop | .fail => False | _ => True
def Program.Flies : Program S α → Prop | .step .. => True | _ => False
def nexts : List (Program S α) → List (Fp × S) → List (Program S α)
  | [], _ => []
  | p :: l, r => p.next (r.take p.first.length) :: nexts l (r.drop p.first.length)
def beside (l : List (Program S α)) : Program S (List α) := l.foldr (fun x y => (fun z => z.1 :: z.2) <$> x.par y) (pure [])

namespace Tie
abbrev _root_.Refine.MoulinMajorityFull.Ys := ℕ → Fp
def _root_.Refine.MoulinMajorityFull.masksAt (pts : Bool → ℕ → Fp) : List (Relation Fp) → (Bool → ℕ) → List Fp × (Bool → ℕ)
  | [], n => ([], n)
  | c :: l, n => let y := masksAt pts l fun b => if c.mask = some b then n b + 1 else n b
    (c.mask.elim 0 (fun b => pts b (n b)) :: y.1, y.2)
namespace Prog
variable (pts : Bool → ℕ → Fp) (ys : Ys) (m m' : Prog)
def _root_.Refine.MoulinMajorityFull.Prog.board : List (List (Fp × Fp) × Fp) := m.claims.map fun c => (c.pairs.map fun p => (m.val ys p.1, m.val ys p.2), m.added ys c)
def _root_.Refine.MoulinMajorityFull.Prog.reply (c : List (Relation Fp)) : List (Fp × Fp) :=
  (masksAt pts c m.taken).1.zipIdx.map fun z => (ys (m.count + z.2), z.1 + ys (m.count + z.2))
structure _root_.Refine.MoulinMajorityFull.Prog.Fine : Prop where
  one : m.one < m.wires
  dealt : ∀ w ≤ m.one, m.wait w = false ∧ ∀ ys, m.val ys w = Prog.dealtVal m.dealt pts w
  taken : ∀ b, m.taken b ≤ m.dealt b
  unused : ∀ b k, m.taken b ≤ k → k < m.dealt b → m.first b + k ∉ m.used
  claims : ∀ c ∈ m.claims, (∀ p ∈ c.pairs, p.1 < m.wires ∧ p.2 < m.wires) ∧ ∀ w ∈ c.add, w < m.wires
  shown : m.values.length ≤ m.count
  bare : m.follows = true → m.kept = []
def _root_.Refine.MoulinMajorityFull.Prog.Rooted : Prop := 0 < m.landed ∧ (m.follows = false → m.signs ≤ m.kept.length) ∧ m.signs ≤ m.dealt false ∧ m.signs < 2 ^ 31
def _root_.Refine.MoulinMajorityFull.Prog.Fits (n : ℕ) : Prop := m.wires + n < 2 ^ 32 - 1 ∧ m.lists.length + n < 2 ^ 32
structure _root_.Refine.MoulinMajorityFull.Prog.Grows (n : ℕ) : Prop where
  same : m'.follows = m.follows ∧ m'.signs = m.signs ∧ m'.dealt = m.dealt ∧ m'.landed = m.landed ∧ m'.values = m.values
  wires : m.wires ≤ m'.wires ∧ m'.wires ≤ m.wires + n
  old : ∀ w < m.wires, m'.wait w = m.wait w ∧ ∀ ys, m'.val ys w = m.val ys w
  lists : m.lists <+: m'.lists ∧ m'.lists.length ≤ m.lists.length + n
  kept : m.kept <+: m'.kept
  taken : ∀ b, m.taken b ≤ m'.taken b
  used : ∀ w ∈ m'.used, w ∈ m.used ∨ ∃ b k, m.taken b ≤ k ∧ k < m'.taken b ∧ w = m.first b + k
  claims : m.claims <+: m'.claims
def _root_.Refine.MoulinMajorityFull.Prog.Boards (c : List (Relation Fp)) : Prop :=
  m'.board ys = m.board ys ++ List.zipWith (fun c r => (c.pairs, c.v - r)) c (masksAt pts c m.taken).1 ∧
    m'.taken = (masksAt pts c m.taken).2
def _root_.Refine.MoulinMajorityFull.Prog.Steps (l l' : List (Program Fp α)) : Prop :=
  (∀ p ∈ l, p.Live) ∧ Prog.Boards pts ys m m' (l.flatMap Program.first) ∧ l' = nexts l (Prog.reply pts ys m (l.flatMap Program.first))
def _root_.Refine.MoulinMajorityFull.Prog.Quiet : Prop := m'.claims = m.claims ∧ m'.taken = m.taken
def _root_.Refine.MoulinMajorityFull.Prog.Val (w : ℕ) (f : Ys → Fp) : Prop := w < m.wires ∧ ∀ ys, m.val ys w = f ys
structure _root_.Refine.MoulinMajorityFull.Prog.Has (v : Wv) (n : ℕ) (f : Ys → ℕ → Fp) : Prop where
  len : v.len = n
  listed : v.listed ≠ 0 → v.base + n ≤ m.lists.length
  val : ∀ i < n, m.Val (v.get m.lists i) (f · i)
def _root_.Refine.MoulinMajorityFull.Prog.sign (n : ℕ) : Fp := m.kept.getD n 0 * pts false n
def _root_.Refine.MoulinMajorityFull.Prog.spend (masks : Wv) : Prog := { m with used := m.used ∪ (Finset.range masks.len).image fun i => masks.get m.lists i }

variable {pts ys m m'} {m'' : Prog} {n k : ℕ} {v : Wv} {f g : Ys → ℕ → Fp}
theorem _root_.Refine.MoulinMajorityFull.Prog.Grows.refl (m : Prog) (n : ℕ) : m.Grows m n :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨le_rfl, by omega⟩, fun _ _ => ⟨rfl, fun _ => rfl⟩, ⟨List.prefix_rfl, by omega⟩, List.prefix_rfl,
    fun _ => le_rfl, fun _ h => .inl h, List.prefix_rfl⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.Grows.mono (h : m.Grows m' n) (e : n ≤ k) : m.Grows m' k :=
  { h with wires := ⟨h.wires.1, by have := h.wires.2; omega⟩, lists := ⟨h.lists.1, by have := h.lists.2; omega⟩ }
theorem _root_.Refine.MoulinMajorityFull.Prog.Grows.first (h : m.Grows m' n) (b : Bool) : m'.first b = m.first b := by simp [Prog.first, h.same.2.2.1]
theorem _root_.Refine.MoulinMajorityFull.Prog.Grows.one (h : m.Grows m' n) : m'.one = m.one := by simp [Prog.one, h.same.2.2.1]
theorem _root_.Refine.MoulinMajorityFull.Prog.Grows.trans (h : m.Grows m' n) (h' : m'.Grows m'' k) : m.Grows m'' (n + k) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.same
  obtain ⟨b1, b2, b3, b4, b5⟩ := h'.same
  have := h.wires; have := h'.wires; have := h.lists.2; have := h'.lists.2
  refine ⟨⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩, by omega, fun w hw => ?_,
    ⟨h.lists.1.trans h'.lists.1, by omega⟩, h.kept.trans h'.kept, fun b => (h.taken b).trans (h'.taken b), fun w hw => ?_,
    h.claims.trans h'.claims⟩
  · have a := h.old w hw; have b := h'.old w (by omega)
    exact ⟨b.1.trans a.1, fun ys => (b.2 ys).trans (a.2 ys)⟩
  · rcases h'.used w hw with a | ⟨b, k, a1, a2, a3⟩
    · exact (h.used w a).imp id fun ⟨b, k, a1, a2, a3⟩ => ⟨b, k, a1, a2.trans_le (h'.taken b), a3⟩
    · exact .inr ⟨b, k, (h.taken b).trans a1, a2, h.first b ▸ a3⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.Fits.mono (h : m.Fits n) (e : k ≤ n) : m.Fits k := ⟨by have := h.1; omega, by have := h.2; omega⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.Fits.after (h : m.Fits (n + k)) (g : m.Grows m' n) : m'.Fits k :=
  ⟨by have := h.1; have := g.wires.2; omega, by have := h.2; have := g.lists.2; omega⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.Rooted.grows (h : m.Rooted) (g : m.Grows m' n) : m'.Rooted :=
  ⟨g.same.2.2.2.1 ▸ h.1, fun e => g.same.2.1 ▸ (h.2.1 (g.same.1 ▸ e)).trans g.kept.length_le,
    by rw [g.same.2.1, g.same.2.2.1]; exact h.2.2⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.Val.grows {w : ℕ} {x : Ys → Fp} (h : m.Val w x) (g : m.Grows m' n) : m'.Val w x :=
  ⟨h.1.trans_le g.wires.1, fun ys => ((g.old w h.1).2 ys).trans (h.2 ys)⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.Val.congr {w : ℕ} {x y : Ys → Fp} (h : m.Val w x) (e : ∀ ys, x ys = y ys) : m.Val w y := ⟨h.1, fun ys => (h.2 ys).trans (e ys)⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.Has.get_grows (h : m.Has v k f) (g : m.Grows m' n) {i : ℕ} (hi : i < k) : v.get m'.lists i = v.get m.lists i := by
  unfold Wv.get
  split
  · rfl
  · next e =>
    obtain ⟨t, ht⟩ := g.lists.1
    have := h.listed e
    rw [← ht, List.getD_append _ _ _ _ (by omega)]
theorem _root_.Refine.MoulinMajorityFull.Prog.Has.grows (h : m.Has v k f) (g : m.Grows m' n) : m'.Has v k f :=
  ⟨h.len, fun e => (h.listed e).trans g.lists.1.length_le, fun i hi => h.get_grows g hi ▸ (h.val i hi).grows g⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.Has.congr (h : m.Has v k f) (e : ∀ ys, ∀ i < k, f ys i = g ys i) : m.Has v k g :=
  ⟨h.len, h.listed, fun i hi => (h.val i hi).congr fun ys => e ys i hi⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.Has.made (h : m.Has v k f) : m.Made v := fun i hi => (h.val i (h.len ▸ hi)).1
theorem _root_.Refine.MoulinMajorityFull.Prog.Has.ready (h : m.Has v k f) (g : m.Grows m' n) (w : ¬ m.Waits v) : ¬ m'.Waits v := fun ⟨i, hi, e⟩ =>
  w ⟨i, hi, by rwa [h.get_grows g (h.len ▸ hi), (g.old _ (h.val i (h.len ▸ hi)).1).1] at e⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.get_slice (l : List ℕ) (v : Wv) (a b i : ℕ) : (v.slice a b).get l i = v.get l (a + i) := by
  by_cases e : v.listed = 0 <;> simp [Wv.get, Wv.slice, e, mul_add, add_assoc]
theorem _root_.Refine.MoulinMajorityFull.Prog.Has.slice (h : m.Has v k f) {a b : ℕ} (ab : a ≤ b) (hb : b ≤ k) : m.Has (v.slice a b) (b - a) fun ys => after a (f ys) :=
  ⟨rfl, fun e => by have := h.listed e; simp only [Wv.slice] at e ⊢; rw [if_pos e]; omega,
    fun i hi => Prog.get_slice .. ▸ h.val (a + i) (by omega)⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.ready_slice (w : ¬ m.Waits v) {a b : ℕ} (hb : b ≤ v.len) : ¬ m.Waits (v.slice a b) := fun ⟨i, hi, e⟩ =>
  w ⟨a + i, by simp only [Wv.slice] at hi; omega, Prog.get_slice .. ▸ e⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.get_every (l : List ℕ) (e : v.listed = 0) (s i : ℕ) : (v.every s).get l i = v.get l (s * i) := by
  simp [Wv.get, Wv.every, e, mul_assoc]
theorem _root_.Refine.MoulinMajorityFull.Prog.every_lt {s i : ℕ} (hs : 0 < s) (hi : i < (k + s - 1) / s) : s * i < k := by
  have := Nat.mul_le_of_le_div _ _ _ (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul, mul_comm] at this; omega
theorem _root_.Refine.MoulinMajorityFull.Prog.Has.every (h : m.Has v k f) (e : v.listed = 0) {s : ℕ} (hs : 0 < s) :
    m.Has (v.every s) ((k + s - 1) / s) fun ys i => f ys (s * i) :=
  ⟨by simp [Wv.every, h.len], fun e' => absurd e e', fun i hi => Prog.get_every _ e .. ▸ h.val _ (Prog.every_lt hs hi)⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.ready_every (w : ¬ m.Waits v) (e : v.listed = 0) {s : ℕ} (hs : 0 < s) : ¬ m.Waits (v.every s) := fun ⟨i, hi, e'⟩ =>
  w ⟨s * i, Prog.every_lt hs hi, Prog.get_every _ e .. ▸ e'⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.Fine.val_one (h : m.Fine pts) : m.Val m.one fun _ => 1 :=
  ⟨h.one, fun ys => by rw [(h.dealt _ le_rfl).2, Prog.dealtVal, if_neg (by simp [Prog.one]), if_neg (by simp [Prog.one])]⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.has_rep {w : ℕ} {x : Ys → Fp} (h : m.Val w x) (n : ℕ) : m.Has (Wv.rep w n) n fun ys _ => x ys :=
  ⟨rfl, fun e => absurd rfl e, fun i _ => by simpa [Wv.get, Wv.rep] using h⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.Fine.has_dealt (h : m.Fine pts) (b : Bool) {a n : ℕ} (hn : a + n ≤ m.dealt b) :
    m.Has (Wv.run (m.first b + a) n) n (fun _ => after a (pts b)) ∧ ¬ m.Waits (Wv.run (m.first b + a) n) := by
  have get (i : ℕ) : (Wv.run (m.first b + a) n).get m.lists i = m.first b + a + i := by simp [Wv.get, Wv.run]
  have le (i : ℕ) (hi : i < n) : m.first b + a + i < m.one := by cases b <;> simp [Prog.first, Prog.one] <;> omega
  refine ⟨⟨rfl, fun e => absurd rfl e, fun i hi => ⟨by have := h.one; have := le i hi; rw [get]; omega, fun ys => ?_⟩⟩,
    fun ⟨i, hi, e⟩ => by rw [get, (h.dealt _ (le i hi).le).1] at e; cases e⟩
  rw [get, (h.dealt _ (le i hi).le).2, Prog.dealtVal, after]
  cases b
  · rw [if_pos (by simp [Prog.first]; omega)]; simp [Prog.first]
  · rw [if_neg (by simp [Prog.first]; omega), if_pos (by simp [Prog.first]; omega)]; simp [Prog.first, add_assoc]
theorem _root_.Refine.MoulinMajorityFull.Prog.Has.land (h : m.Has v k f) (s : List Fp) : (m.land s).Has v k f := ⟨h.len, h.listed, h.val⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.ready_land (s : List Fp) (v : Wv) : ¬ (m.land s).Waits v := fun ⟨_, _, e⟩ => by cases e
theorem _root_.Refine.MoulinMajorityFull.Prog.Fine.land (h : m.Fine pts) {s : List Fp} (e : m.PreLand s) : (m.land s).Fine pts :=
  ⟨h.one, fun w hw => ⟨rfl, (h.dealt w hw).2⟩, h.taken, h.unused, h.claims, by
    have : m.values.length + s.length = m.count := e
    simp [Prog.land, Prog.count] at this ⊢; omega, h.bare⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.Rooted.land (h : m.Rooted) (e : m.claims ≠ []) (s : List Fp) : (m.land s).Rooted := ⟨List.length_pos_iff.2 e, h.2⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.Rooted.sign (h : m.Rooted) (f : m.Fine pts) (f' : m'.Fine pts) (g : m.Grows m' n) {i : ℕ} (hi : i < m.signs) :
    m'.sign pts i = m.sign pts i := by
  unfold Prog.sign
  cases e : m.follows
  · obtain ⟨t, ht⟩ := g.kept
    rw [← ht, List.getD_append _ _ _ _ (hi.trans_le (h.2.1 e))]
  · rw [f.bare e, f'.bare (g.same.1.trans e)]
end Prog
end Tie
end MoulinMajority
