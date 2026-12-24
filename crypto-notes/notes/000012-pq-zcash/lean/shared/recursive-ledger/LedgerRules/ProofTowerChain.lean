/-! The proof tower above the rows: chains, glue of B and M, soundness off collisions.
    H a b y: a call in hand hashes (a, b) to y. Up a b: a lift row in hand puts anchor a under anchor b. -/
namespace LedgerRules.Chain
variable {W : Type} (z : W) (H : W → W → W → Prop) (Up : W → W → Prop)
/-- chain value of a list, last element first -/
inductive Ch : List W → W → Prop
  | nil : Ch [] z
  | cons {l p x c} : Ch l p → H p x c → Ch (x :: l) c
/-- x is met when c is opened from its end -/
inductive In : W → W → Prop
  | top {p x c} : H p x c → In c x
  | low {p y c x} : H p y c → In p x → In c x
def Near (a b : W) : Prop := a = b ∨ Up a b
/-- what the rows of B give: N = statement, cells = (itemV, itemS) of the batch's slots -/
def GlueB (N : W) (cells : List (W × W)) : Prop := ∃ l o an, Ch z H l o ∧ H o an N ∧
  ∀ w ∈ l, ∃ D a v s, (v, s) ∈ cells ∧ H D s w ∧ H D a v ∧ Near Up a an
/-- what the rows of M give: N0, N1 = the children's statements -/
def GlueM (N N0 N1 : W) : Prop := ∃ l o an c0 a0 c1 a1, Ch z H l o ∧ H o an N ∧ H c0 a0 N0 ∧ H c1 a1 N1 ∧
  Near Up a0 an ∧ Near Up a1 an ∧ ∀ x ∈ l, In H c0 x ∨ In H c1 x
/-- r levels of M over statements with evidence a -/
def Tr (a : W → Prop) : Nat → W → Prop
  | 0, N => a N
  | r + 1, N => ∃ N0 N1, GlueM z H Up N N0 N1 ∧ Tr a r N0 ∧ Tr a r N1
def Base (e : W × W → Prop) (N : W) : Prop := ∃ cells, GlueB z H Up N cells ∧ ∀ y ∈ cells, e y
inductive Le : Nat → W → W → Prop
  | refl k a : Le k a a
  | step {k a b c} : Le k a b → Up b c → Le (k + 1) a c
variable {z H Up}
section mono
variable {H' : W → W → W → Prop} {Up' : W → W → Prop} (h : ∀ a b y, H a b y → H' a b y) (u : ∀ a b, Up a b → Up' a b)
include h
theorem Ch.mono {l c} (k : Ch z H l c) : Ch z H' l c := by
  induction k with | nil => exact .nil | cons _ a i => exact .cons i (h _ _ _ a)
theorem In.mono {c x} (k : In H c x) : In H' c x := by
  induction k with | top a => exact .top (h _ _ _ a) | low a _ i => exact .low (h _ _ _ a) i
include u
theorem GlueB.mono {N c} : GlueB z H Up N c → GlueB z H' Up' N c
  | ⟨l, o, n, a, b, k⟩ => ⟨l, o, n, a.mono h, h _ _ _ b, fun w m =>
    let ⟨D, a, v, s, i, x, y, q⟩ := k w m; ⟨D, a, v, s, i, h _ _ _ x, h _ _ _ y, q.imp_right (u _ _)⟩⟩
theorem GlueM.mono {N a b} : GlueM z H Up N a b → GlueM z H' Up' N a b
  | ⟨l, o, n, c, a, d, b, k1, k2, k3, k4, k5, k6, k⟩ => ⟨l, o, n, c, a, d, b, k1.mono h, h _ _ _ k2, h _ _ _ k3, h _ _ _ k4,
    k5.imp_right (u _ _), k6.imp_right (u _ _), fun x m => (k x m).imp (·.mono h) (·.mono h)⟩
theorem Tr.mono {a a' : W → Prop} (i : ∀ N, a N → a' N) : ∀ r N, Tr z H Up a r N → Tr z H' Up' a' r N
  | 0, N, k => i N k
  | r + 1, _, ⟨x, y, g, p, q⟩ => ⟨x, y, g.mono h u, Tr.mono i r _ p, Tr.mono i r _ q⟩
theorem Base.mono {e e' : W × W → Prop} (i : ∀ y, e y → e' y) {N} : Base z H Up e N → Base z H' Up' e' N
  | ⟨c, g, k⟩ => ⟨c, g.mono h u, fun y m => i y (k y m)⟩
end mono
/-- one more level at the bottom -/
theorem Tr.down {a : W → Prop} : ∀ r N, Tr z H Up (Tr z H Up a 1) r N → Tr z H Up a (r + 1) N
  | 0, _, k => k
  | r + 1, _, ⟨x, y, g, p, q⟩ => ⟨x, y, g, Tr.down r _ p, Tr.down r _ q⟩
theorem Le.near {k a b c} (h : Le Up k a b) (n : Near Up b c) : Le Up (k + 1) a c := by
  rcases n with rfl | n
  · induction h with | refl => exact .refl .. | step _ u i => exact .step i u
  · exact .step h n
theorem Ch.in {l c x} (k : Ch z H l c) (m : x ∈ l) : In H c x := by
  induction k with
  | nil => cases m
  | cons _ a i => cases m with | head => exact .top a | tail _ m => exact .low a (i m)
variable (inj : ∀ a b a' b' y, H a b y → H a' b' y → a = a' ∧ b = b') (nz : ∀ a b, ¬ H a b z)
include inj nz
theorem In.mem {c x l} (k : In H c x) (g : Ch z H l c) : x ∈ l := by
  induction k generalizing l with
  | top a => cases g with | nil => exact absurd a (nz _ _) | cons _ b => exact (inj _ _ _ _ _ a b).2 ▸ .head _
  | low a _ i => cases g with | nil => exact absurd a (nz _ _) | cons g b => exact .tail _ (i ((inj _ _ _ _ _ a b).1 ▸ g))
/-- SOUND. A word met under a statement of rank r + 1 is the word of a cell with evidence, at most r + 1 lifts below. -/
theorem sound {e : W × W → Prop} {D s w} (j : H D s w) : ∀ r N c an, Tr z H Up (Base z H Up e) r N → H c an N → In H c w →
    ∃ a v, e (v, s) ∧ H D a v ∧ Le Up (r + 1) a an
  | 0, _, _, _, ⟨_, ⟨_, _, _, g, n, k⟩, ev⟩, h, i => by
    obtain ⟨rfl, rfl⟩ := inj _ _ _ _ _ h n
    obtain ⟨_, a, v, _, m, x, y, q⟩ := k w (i.mem inj nz g); obtain ⟨rfl, rfl⟩ := inj _ _ _ _ _ j x
    exact ⟨a, v, ev _ m, y, (Le.refl 0 a).near q⟩
  | r + 1, _, _, _, ⟨_, _, ⟨_, _, _, _, _, _, _, g, n, n0, n1, u0, u1, k⟩, p, q⟩, h, i => by
    obtain ⟨rfl, rfl⟩ := inj _ _ _ _ _ h n
    rcases k w (i.mem inj nz g) with i | i
    · obtain ⟨a, v, x, y, l⟩ := sound j r _ _ _ p n0 i; exact ⟨a, v, x, y, l.near u0⟩
    · obtain ⟨a, v, x, y, l⟩ := sound j r _ _ _ q n1 i; exact ⟨a, v, x, y, l.near u1⟩
end LedgerRules.Chain
#print axioms LedgerRules.Chain.sound
