import PackedResponses.Statement.Class
import PackedResponses.Statement.Game
/-! # Packed responses: seeds, and the new games of Theorem 1

In the protocol a stream of a set is the value of a random oracle on the set's seed of 32 bytes, and a cover is its value on a
lock seed, which a response shows. The first claim is Lemma 2 of proofs/packed-responses.md with both stops: a call that holds a hidden set seed, or a lock
seed of an honest pair that has not shown. The second adds the draw of nonces on classes, so it joins what Theorem 1 changes in
Games 3, 5, 6 and 7 of Rime in turns and of the ramp. Hidden seeds are uniform, by (Z1) for sets and for locks by the step to random functions under pair keys
(Lemma 1 (f) of proofs/rime.md, and on a ramp Game 3 of proofs/rime-wider.md). A seed with a corrupt holder is known with its streams, which κ holds, so the
oracle here does not serve them. -/
set_option synthInstance.maxSize 2048
noncomputable section
namespace PackedResponses
open Classical Finset Function Common
open scoped ENNReal
variable {P α : Type} [Fintype P] [LinearOrder P] {ρ : Row P} {L : Labels ρ}

abbrev Key := Fin 32 → Fin 256
/-- The place (label, l, g) of a cover, which its input names beside the seed. -/
abbrev Spot (L : Labels ρ) := L.Lab × P × P
/-- The set and the label of a stream: a class of a party, or a lasting mask. -/
abbrev Stream (L : Labels ρ) := ρ.Sets × (P × L.Cls ⊕ L.Mask)
/-- A step at an honest party, or a call of the oracle on a lock seed or on a set seed. -/
abbrev Seeded (L : Labels ρ) := Call L ⊕ Key × Spot L ⊕ Key × Stream L
abbrev Seeded.Reply : Seeded L → Type
  | .inl (.respond ..) => Option (ρ.High × (P → Key) × ρ.Point) | .inl x => Option x.Value
  | .inr (.inl _) => ρ.Point | .inr (.inr _) => ρ.Low
/-- The seeds, and the oracle's two tables. -/
abbrev Tables (L : Labels ρ) := (Spot L ⊕ ρ.Sets → Key) × (Key × Spot L → ρ.Point) × (Key × Stream L → ρ.Low)
/-- The streams that the seeds give, beside the masks of ω. -/
def Tables.streams (r : Tables L) (ω : Streams L) : Streams L :=
  (fun i n U => r.2.2 (r.1 (.inr U), U, .inl (i, n)), fun ν U => r.2.2 (r.1 (.inr U), U, .inr ν), ω.openMask, ω.highMask,
    fun x l g => r.2.1 (r.1 (.inl (x, l, g)), x, l, g))
namespace Setting
variable (G : Setting L) (K : Secrets L)
/-- The seeds that the response of i shows: those for the other honest members of O. -/
def seeds (r : Tables L) (x : L.Lab) (i l : P) : Key := if l ∈ (L.O x).erase i \ G.C then r.1 (.inl (x, l, i)) else 0
/-- The honest code on the streams of the seeds, and the oracle. -/
def seededHost (w : Streams L × Tables L) : (x : Seeded L) → Log L → PMF (x.Reply × Log L) :=
  let ω := w.2.streams w.1
  fun
  | .inr (.inl z), log => pure (w.2.2.1 z, log)
  | .inr (.inr z), log => pure (w.2.2.2 z, log)
  | .inl (.respond x i), log => pure (if G.Passes log (.respond x i) then
      let r := G.code K ω log (.respond x i); (some (r.1, G.seeds w.2 x i, r.2.2), (x, i) :: log) else (none, log))
  | .inl (.openMask ν W i), log => pure (if G.Passes log (.openMask ν W i) then some (G.code K ω log _) else none, log)
  | .inl (.carry x l), log => pure (if G.Passes log (.carry x l) then some (G.code K ω log _) else none, log)
/-- The real game with seeds, given that each state's nonce lies on its class. -/
def seeded (A : Prog (Seeded L) Seeded.Reply α) : PMF α :=
  (given (unif (Streams L × Tables L)) fun w => ∀ t ∈ G.St, res _ (K.y t) = (G.mix (w.2.streams w.1)).classOf t.1 t.2).bind fun w =>
    Prod.fst <$> lawWith (G.seededHost K w) A []
/-- The reduction's layer. It holds seeds and tables of its own, passes each step on, and keeps the covers that show. A call on a
lock seed that has shown gets the cover, and each other call gets the table's value. -/
def layer (r : Tables L) : (x : Seeded L) → (Spot L → Option ρ.Point) → Adversary L (x.Reply × (Spot L → Option ρ.Point))
  | .inr (.inl z), kept => pure (if z.1 = r.1 (.inl z.2) then (kept z.2).getD (r.2.1 z) else r.2.1 z, kept)
  | .inr (.inr z), kept => pure (r.2.2 z, kept)
  | .inl (.respond x i), kept => (fun
      | some v => (some (v.1, G.seeds r x i, v.2.2),
          fun z => if z.1 = x ∧ z.2.2 = i ∧ z.2.1 ∈ (L.O x).erase i \ G.C then some (v.2.1 z.2.1) else kept z)
      | none => (none, kept)) <$> call (Call.respond x i)
  | .inl (.openMask ν W i), kept => (·, kept) <$> call (Call.openMask ν W i)
  | .inl (.carry x l), kept => (·, kept) <$> call (Call.carry x l)
/-- The adversary of the game on ideal streams. It runs A once, and makes one call for each step of A. -/
def unseeded (A : Prog (Seeded L) Seeded.Reply α) : Adversary L α := do
  let r ← sample (unif _)
  Prod.fst <$> A.serve (G.layer r) fun _ => none
end Setting
/-- **Lemma 2 with both stops.** An adversary with q classical calls of the oracle tells the real game with seeds from the
simulator, which reads released sums alone, by at most q / 2^256. Theorem 1 pays 2 Q_h 2^-256 for these stops. -/
def Locks : Prop := ∀ (P : Type) [Fintype P] [LinearOrder P] (ρ : Row P), ρ.Fits → ∀ (L : Labels ρ) (G : Setting L)
  (K : Secrets L), G.Shares K → ∀ (α : Type) (A : Prog (Seeded L) Seeded.Reply α) (q : ℕ), A.Calls Sum.isRight q →
    statDist (G.seeded K A) (Prod.fst <$> G.ideal K (G.unseeded A)) ≤ q / 2 ^ 256

/-! ## Nonces on classes -/
/-- The draw of one nonce: its covariance, its centre and its chance to be kept. -/
structure Draw where (S : Matrix Place Place ℝ) (u : Place → ℝ) (g : Pair → ℝ≥0∞)
def Draw.Fits (d : Draw) (p : ℕ) (γ₀ : ℝ) : Prop := Wide p d.S ∧ (∀ y, d.g y ≤ 1) ∧ .ofReal γ₀ ≤ mean (plain d.S d.u) d.g
/-- The adversary may also open the state number t. It then gets the whole nonce, which stands for all that later steps of the
base show of it. -/
abbrev Opener (L : Labels ρ) (m : ℕ) (α : Type) := Prog (Seeded L ⊕ Fin m) (Two Seeded.Reply fun _ => Pair) α
section
variable (G : Setting L) (s : Vec 5 ℤ) (share : Finset P → P → Vec 5 ℤ) {m : ℕ} (st : Fin m ≃ G.St) (d : Fin m → Draw)
  (B : Opener L m α)
/-- The secrets, with the nonce y t at the state number t. -/
def secrets (y : Fin m → Pair) : Secrets L := ⟨s, share, fun t => if h : t ∈ G.St then (y (st.symm ⟨t, h⟩)).1 else 0⟩
/-- A state responds only after it has opened. -/
def opening (y : Fin m → Pair) : (z : Seeded L ⊕ Fin m) → Finset (Fin m) →
    Prog (Seeded L) Seeded.Reply (Two Seeded.Reply (fun _ => Pair) z × Finset (Fin m))
  | .inr t, O => pure (y t, insert t O)
  | .inl (.inl (.respond x i)), O => if ∃ t ∈ O, (st t).1 = (i, L.cls x i) then (·, O) <$> call (Sum.inl (Call.respond x i))
      else pure (none, O)
  | .inl z, O => (·, O) <$> call z
def opened (y : Fin m → Pair) : Prog (Seeded L) Seeded.Reply α := Prod.fst <$> B.serve (opening G st y) ∅
/-- The protocol: uniform seeds and tables, each nonce drawn on the class that they give, all draws kept, and the honest code. -/
def protocol : PMF α :=
  (kept ((unif (Streams L × Tables L)).bind fun w => (w, ·) <$> each m fun t =>
      onClass ρ.p₁ (d t).S (d t).u ((G.mix (w.2.streams w.1)).classOf (st t).1.1 (st t).1.2)) fun z => ∏ t, (d t).g (z.2 t)).bind
    fun z => Prod.fst <$> lawWith (G.seededHost (secrets G s share st z.2) z.1) (opened G st B z.2) []
/-- The simulator, with the nonces drawn from ν given a keep. -/
def simulation (ν : Draw → PMF Pair) : PMF α := (each m fun t => kept (ν (d t)) (d t).g).bind fun y =>
  Prod.fst <$> G.ideal (secrets G s share st y) (G.unseeded (opened G st B y))
end
/-- **The new games of Theorem 1,** in turns and on a ramp. The honest states are any number, and their draws meet Lemma 1. A state
is one nonce. An adversary makes q calls of the oracle and opens n states, which proofs/packed-responses.md counts as Q_a times the workers. The protocol lies within q / 2^256 of
the simulator on nonces drawn on classes, and this lies within the Rényi cost n Λ_c, at the order 2^14, of the simulator on
nonces with no class. The third line joins the two. Each state's draw is named before the game. Dropped draws and their
number are left out: their classes are uniform here, where the protocol conditions them on the drop. -/
def Joined : Prop := ∀ (P : Type) [Fintype P] [LinearOrder P] (ρ : Row P), ρ.Fits → ∀ (L : Labels ρ) (G : Setting L) s share
  (m : ℕ) (st : Fin m ≃ G.St) (d : Fin m → Draw) (γ₀ : ℝ), 0 < γ₀ → (∀ t, (d t).Fits ρ.p₁ γ₀) → G.Shares ⟨s, share, 0⟩ →
  ∀ (α : Type) (B : Opener L m α) (q n : ℕ), B.Calls (Sum.elim Sum.isRight fun _ => false) q → B.Calls Sum.isRight n →
    let real := protocol G s share st d B
    let middle := simulation G s share st d B fun d => classed ρ.p₁ d.S d.u
    let ideal := simulation G s share st d B fun d => plain d.S d.u
    statDist real middle ≤ q / 2 ^ 256 ∧ renyi (2 ^ 14) middle ideal ≤ .ofReal (Real.exp ((2 ^ 14 - 1) * (n * cost γ₀))) ∧
    ∀ E : Set α, (real.toOuterMeasure E).toReal ≤
      q / 2 ^ 256 + Real.exp (n * cost γ₀) * (ideal.toOuterMeasure E).toReal ^ (1 - 1 / 2 ^ 14 : ℝ)
end PackedResponses
