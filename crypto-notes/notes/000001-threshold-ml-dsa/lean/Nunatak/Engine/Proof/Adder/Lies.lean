import Nunatak.Engine.Proof.Adder.Sim
/-! # What a corrupt signer receives when it lies

With the top bits of the hidden index uniform, each bit that the honest signer sends is a fresh uniform bit plus a value
of what came before, whatever the corrupt signer sent: a bit of seed `A` at a dealt slot or a step, and a top bit of the
hidden index at a top place. So for every fixed list of calls the answers are uniform, as the simulator's are, and a
program that picks its calls from earlier answers gains nothing (`law_of_answers`). -/
noncomputable section
namespace Nunatak.Engine.Adder
open Classical Common Finset Nunatak.Adder
open scoped ENNReal

section Answers
variable {Q σ Rc : Type}

/-- The answers of a host without draws along a list of calls, in order. -/
def answers (h : Q → σ → Rc × σ) : List Q → σ → List Rc
  | [], _ => []
  | x :: cs, s => (h x s).1 :: answers h cs (h x s).2

/-- The state of a host without draws after a list of calls. -/
def after (h : Q → σ → Rc × σ) : List Q → σ → σ
  | [], s => s
  | x :: cs, s => after h cs (h x s).2

theorem answers_append (h : Q → σ → Rc × σ) (x : Q) : ∀ (pre : List Q) (s : σ),
    answers h (pre ++ [x]) s = answers h pre s ++ [(h x (after h pre s)).1] ∧
      after h (pre ++ [x]) s = (h x (after h pre s)).2
  | [], s => ⟨rfl, rfl⟩
  | y :: pre, s => by
    obtain ⟨e1, e2⟩ := answers_append h x pre (h y s).2
    exact ⟨by simp only [List.cons_append, answers, e1, after], by simp only [List.cons_append, after, e2]⟩

theorem mean_tsum {β γ : Type} (p : PMF β) (g : γ → β → ℝ≥0∞) :
    mean p (fun b => ∑' c, g c b) = ∑' c, mean p (g c) := by
  unfold mean
  simp only [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm

/-- Two hosts without draws, from drawn states, whose answers along every fixed list of calls have one distribution, give
every program one distribution of its result. -/
theorem law_of_answers {σ' : Type} (h : Q → σ → Rc × σ) (h' : Q → σ' → Rc × σ') (μ : PMF σ) (μ' : PMF σ')
    (H : ∀ cs, μ.map (answers h cs) = μ'.map (answers h' cs)) {α : Type} (A : Prog Q (fun _ => Rc) α) :
    μ.bind (fun s => (lawWith (fun x s => PMF.pure (h x s)) A s).map Prod.fst) =
      μ'.bind (fun s => (lawWith (fun x s => PMF.pure (h' x s)) A s).map Prod.fst) := by
  have key : ∀ (A : Prog Q (fun _ => Rc) α) (pre : List Q) (φ : List Rc → α → ℝ≥0∞),
      mean μ (fun s => mean (lawWith (fun x s => PMF.pure (h x s)) A (after h pre s)) fun r => φ (answers h pre s) r.1) =
      mean μ' (fun s => mean (lawWith (fun x s => PMF.pure (h' x s)) A (after h' pre s))
        fun r => φ (answers h' pre s) r.1) := by
    intro A
    induction A with
    | ret a =>
      intro pre φ
      simp only [lawWith, mean_pure]
      have := congrArg (fun p => mean p fun l => φ l a) (H pre)
      simpa only [mean_map] using this
    | draw l k ih =>
      intro pre φ
      simp only [lawWith, mean_bind]
      rw [mean_comm μ l, mean_comm μ' l]
      congr 1; funext b; exact ih b pre φ
    | ask x k ih =>
      intro pre φ
      simp only [lawWith, PMF.pure_bind]
      have split : ∀ {τ : Type} (g : Q → τ → Rc × τ) (ν : PMF τ),
          mean ν (fun s => mean (lawWith (fun x s => PMF.pure (g x s)) (k (g x (after g pre s)).1)
            (g x (after g pre s)).2) fun r => φ (answers g pre s) r.1) =
          ∑' y : Rc, mean ν (fun s => mean (lawWith (fun x s => PMF.pure (g x s)) (k y) (after g (pre ++ [x]) s))
            fun r => (fun l a => if l.getLast? = some y then φ l.dropLast a else 0) (answers g (pre ++ [x]) s) r.1) := by
        intro τ g ν
        rw [← mean_tsum]
        congr 1; funext s
        simp only [(answers_append g x pre s).1, (answers_append g x pre s).2, List.getLast?_append, List.getLast?_singleton,
          Option.some_or, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton, List.append_nil,
          Option.some.injEq]
        rw [tsum_eq_single (g x (after g pre s)).1 fun y hy => ?_]
        · simp
        · simp only [show ¬ (g x (after g pre s)).1 = y from fun e => hy e.symm, if_false]; exact mean_zero_of_support _ _ fun _ _ => rfl
      rw [split h μ, split h' μ']
      congr 1; funext y
      exact ih y (pre ++ [x]) (fun l a => if l.getLast? = some y then φ l.dropLast a else 0)
  refine ext_mean fun φ => ?_
  have := key A [] fun _ a => φ a
  simp only [after, answers] at this
  simpa only [mean_bind, mean_map] using this
end Answers

section Table
variable {ι : Type} [Fintype ι] (S : Shape)

/-- A host that reads a fixed table: the halves `d`, the honest signer's bits `bits` by place, and the current place. -/
structure Table (ι : Type) (n : ℕ) where
  d : ι → Slot n → Bit
  bits : ι → ℕ → Bit
  p : ℕ

def tableHost : Call S.n ι → Table ι S.n → (ι → Bit) × Table ι S.n
  | .dealt l, s => (fun x => s.d x l, s)
  | .peek, s => (fun x => s.bits x s.p, s)
  | .reply _, s => (fun x => s.bits x (if s.p < S.n then s.p + 1 else s.p),
      ⟨s.d, s.bits, if s.p < S.n then s.p + 1 else s.p⟩)

/-- The corrupt signer's bits by place in a list of calls agree with `v` from place `p` on. -/
def Agree (v : ℕ → ι → Bit) : ℕ → List (Call S.n ι) → Prop
  | _, [] => True
  | p, .dealt _ :: cs => Agree v p cs
  | p, .peek :: cs => Agree v p cs
  | p, .reply v' :: cs => (p < S.n → v' = v p) ∧ Agree v (if p < S.n then p + 1 else p) cs

/-- The corrupt signer's bits by place that a list of calls sends from place `p` on. -/
def vFor : ℕ → List (Call S.n ι) → ℕ → ι → Bit
  | _, [] => fun _ _ => 0
  | p, .dealt _ :: cs => vFor p cs
  | p, .peek :: cs => vFor p cs
  | p, .reply v' :: cs => if p < S.n then Function.update (vFor (p + 1) cs) p v' else vFor p cs

theorem agree_congr {v v' : ℕ → ι → Bit} : ∀ (cs : List (Call S.n ι)) (p : ℕ), (∀ q, p ≤ q → v q = v' q) →
    (Agree S v p cs ↔ Agree S v' p cs)
  | [], _, _ => Iff.rfl
  | .dealt _ :: cs, p, h => agree_congr cs p h
  | .peek :: cs, p, h => agree_congr cs p h
  | .reply v'' :: cs, p, h => by
    simp only [Agree]
    rw [agree_congr cs _ fun q hq => h q (by split_ifs at hq <;> omega)]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun hp => ?_, h2⟩
    · rw [h1 hp, h p le_rfl]
    · rw [h1 hp, ← h p le_rfl]

theorem agree_vFor : ∀ (cs : List (Call S.n ι)) (p : ℕ), Agree S (vFor S p cs) p cs
  | [], _ => trivial
  | .dealt _ :: cs, p => agree_vFor cs p
  | .peek :: cs, p => agree_vFor cs p
  | .reply v' :: cs, p => by
    simp only [Agree, vFor]
    by_cases hp : p < S.n
    · simp only [if_pos hp]
      refine ⟨fun _ => by simp, ?_⟩
      exact (agree_congr S cs (p + 1) fun q hq => by rw [Function.update_of_ne (by omega)]).2 (agree_vFor cs (p + 1))
    · simp only [if_neg hp]; exact ⟨fun h => absurd h hp, agree_vFor cs p⟩

/-- The honest signer's bits by place when the corrupt signer sends `v`, 0 outside the places `w` to `n - 1`. -/
def realBits (loc : ι → Local S.n) (r : ι → ℕ → Bit) (v : ℕ → ι → Bit) (x : ι) (p : ℕ) : Bit :=
  if S.w ≤ p ∧ p < S.n then sent S (loc x) (r x) (fun q => v q x) p else 0

theorem answers_real (v : ℕ → ι → Bit) : ∀ (cs : List (Call S.n ι)) (s : (ι → Slot S.n → Bit) × Signer ι S.n),
    S.w ≤ s.2.p → Agree S v s.2.p cs →
    (∀ x, s.2.c x = shareAt S (s.2.loc x) (s.2.r x) (fun q => v q x) s.2.p) →
    answers (host S) cs s = answers (tableHost S) cs ⟨s.1, realBits S s.2.loc s.2.r v, s.2.p⟩
  | [], _, _, _, _ => rfl
  | .dealt l :: cs, s, hw, ha, hc => by
    simp only [answers, host, tableHost]
    exact congrArg _ (answers_real v cs s hw ha hc)
  | .peek :: cs, s, hw, ha, hc => by
    simp only [answers, host, tableHost]
    congr 1
    · funext x; simp only [Signer.bits, realBits, sent, hc x]
      split_ifs <;> first | rfl | omega
    · exact answers_real v cs s hw ha hc
  | .reply v' :: cs, s, hw, ha, hc => by
    obtain ⟨ha1, ha2⟩ := ha
    by_cases hp : s.2.p < S.n
    · have hn : s.2.next S v' = { s.2 with p := s.2.p + 1, c := fun x => move S (s.2.loc x) (s.2.r x) s.2.p (s.2.c x) (v' x) } := by
        simp [Signer.next, hp]
      have hc' : ∀ x, (s.2.next S v').c x = shareAt S (s.2.loc x) (s.2.r x) (fun q => v q x) (s.2.p + 1) := by
        intro x; rw [hn, shareAt_succ S _ _ _ hw, ← hc x, ha1 hp]
      have hp' : (s.2.next S v').p = s.2.p + 1 := by rw [hn]
      simp only [answers, host, tableHost, if_pos hp]
      have IH := answers_real v cs (s.1, s.2.next S v') (by rw [hp']; omega) (by rw [hp']; simpa [hp] using ha2)
        (by rw [hp']; simpa using hc')
      simp only [Signer.next_loc, Signer.next_r, hp'] at IH
      congr 1
      · funext x; simp only [Signer.bits, realBits, sent, hp', hc' x, Signer.next_loc, Signer.next_r]
        split_ifs <;> first | rfl | omega
    · have hn : s.2.next S v' = s.2 := by simp [Signer.next, hp]
      simp only [answers, host, tableHost, if_neg hp, hn]
      congr 1
      · funext x; simp only [Signer.bits, realBits, if_neg hp]; split_ifs <;> first | rfl | omega
      · exact answers_real v cs s hw (by simpa [hp] using ha2) hc
end Table

section SimTable
variable {ι : Type} [Fintype ι] (S : Shape)

theorem answers_sim (hS : S.Ok) : ∀ (cs : List (Call S.n ι)) (s : Sim ι S.n), SimReach S s →
    answers (simHost S false) cs s = answers (tableHost S) cs ⟨(toViewSim S s).h, (toViewSim S s).v₁, s.dev.p⟩
  | [], _, _ => rfl
  | .dealt l :: cs, s, hs => by
    simp only [answers, simHost, tableHost]
    exact congrArg _ (answers_sim hS cs s hs)
  | .peek :: cs, s, hs => by
    simp only [answers, simHost, tableHost]
    congr 1
    · rw [(simBits_reach S hS s hs).1]; simp
    · exact answers_sim hS cs s hs
  | .reply v :: cs, s, hs => by
    have hs' := simReach_step S hS false (.reply v) s hs
    have IH := answers_sim hS cs _ hs'
    have hv : toViewSim S (simHost S false (.reply v) s).2 = ⟨(toViewSim S s).h, (toViewSim S s).v₁, (toViewSim S s).v₂,
        (simHost S false (.reply v) s).2.dev.p, (simHost S false (.reply v) s).2.cut⟩ := by
      show toViewSim S ⟨s.u, s.g, s.dev.next S (simBits S s), s.two, _⟩ = _
      simp only [toViewSim, Signer.next_loc, Signer.next_r]
      rfl
    have hp : (simHost S false (.reply v) s).2.dev.p = if s.dev.p < S.n then s.dev.p + 1 else s.dev.p := by
      show (s.dev.next S (simBits S s)).p = _; rw [Signer.next_p]
    simp only [answers, tableHost]
    rw [hv, hp] at IH
    congr 1
    · have e1 : (simHost S false (.reply v) s).1 = simBits S (simHost S false (.reply v) s).2 := rfl
      rw [e1, (simBits_reach S hS _ hs').1, hv, hp]
end SimTable

section Cells
variable (S : Shape)

/-- The cells of one coordinate: a slot of a seed, or a top place (as its place less `b`). -/
abbrev Cell (S : Shape) := Slot S.n ⊕ Fin (S.n - S.b)

/-- The bits of a filling of the cells at the top places, by place, and 0 elsewhere. -/
def topOf (ω : Cell S → Bit) (p : ℕ) : Bit := if h : S.b ≤ p ∧ p < S.n then ω (.inr ⟨p - S.b, by omega⟩) else 0

/-- The seed in a filling of the cells. -/
def seedOf (ω : Cell S → Bit) : Seed S.n := fun l => ω (.inl l)

/-- What a corrupt signer receives, read from a filling of the cells: the cells of the dealt slots as halves, and as bits
by place the cells of the masks at the steps and the cells of the top places. -/
def projV (W : Cell S → Bit) : (Slot S.n → Bit) × (ℕ → Bit) :=
  (fun l => if Dealt S l then W (.inl l) else 0, fun p => if S.w ≤ p ∧ p < S.b then maskAt (seedOf S W) p else topOf S W p)

theorem devShare_congr_out (L : Local S.n) (r step : ℕ → Bit) {out out' : ℕ → Bit} :
    ∀ P, (∀ q < P, out q = out' q) → devShare S L r step out P = devShare S L r step out' P := by
  intro P
  induction P with
  | zero => intro _; rfl
  | succ P ih =>
    intro h
    simp only [devShare]
    split_ifs
    · rfl
    · rw [ih fun q hq => h q (by omega)]
      simp only [simBitAt, h P (by omega)]

/-- The simulator's bits as a triangular map of the cells: nothing is added to a slot, and the bit at a top place is its
cell plus the corrupt signer's bit as it should be, which reads the slots and the earlier top places. -/
def fSim (Lf : (Cell S → Bit) → Local S.n) (r : ℕ → Bit) : Cell S → (Cell S → Bit) → Bit
  | .inl _, _ => 0
  | .inr j, ω => send S (Lf ω) r (S.b + j.val) (devShare S (Lf ω) r (maskAt (seedOf S ω)) (topOf S ω) (S.b + j.val))

/-- The times of the cells for the simulator: the slots first, then the top places in order. -/
def τSim : Cell S → ℕ
  | .inl _ => 0
  | .inr j => j.val + 1

theorem fSim_local (Lf : (Cell S → Bit) → Local S.n) (r : ℕ → Bit)
    (hL : ∀ ω ω', (∀ l, ω (.inl l) = ω' (.inl l)) → Lf ω = Lf ω') :
    ∀ j ω ω', (∀ i, τSim S i < τSim S j → ω i = ω' i) → fSim S Lf r j ω = fSim S Lf r j ω' := by
  intro j ω ω' h
  cases j with
  | inl l => rfl
  | inr j =>
    have hl : ∀ l, ω (.inl l) = ω' (.inl l) := fun l => h _ (by simp [τSim])
    have hs : seedOf S ω = seedOf S ω' := funext hl
    simp only [fSim, hL ω ω' hl, hs]
    rw [devShare_congr_out S _ r _ _ fun q hq => ?_]
    simp only [topOf]
    split_ifs with hq'
    · exact h _ (by simp [τSim]; omega)
    · rfl

theorem simW₁_tri (hS : S.Ok) (Lf : (Cell S → Bit) → Local S.n) (r : ℕ → Bit) (ω : Cell S → Bit) :
    simW₁ S (Lf ω) r (maskAt (seedOf S ω)) (topOf S ω) = (projV S (tri (fSim S Lf r) ω)).2 := by
  have hb := hS.2.1; have hn := hS.2.2
  have hseed : seedOf S (tri (fSim S Lf r) ω) = seedOf S ω := by
    funext l; simp [seedOf, tri, fSim]
  funext p
  simp only [projV, hseed, simW₁, simBitAt]
  by_cases h1 : S.w ≤ p ∧ p < S.b
  · rw [if_pos ⟨h1.1, by omega⟩, if_pos h1.2, if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : S.b ≤ p ∧ p < S.n
    · rw [if_pos ⟨by omega, h2.2⟩, if_neg (by omega), if_pos h2.2]
      simp only [topOf, dif_pos h2, tri, fSim, Nat.add_sub_cancel' h2.1]
    · have : ¬ (S.w ≤ p ∧ p < S.n) := by omega
      rw [if_neg this]
      simp only [topOf, dif_neg h2]
end Cells

section Congr
variable (S : Shape)

theorem carries_congr {x x' : ℕ → Bit} (y : ℕ → Bit) : ∀ i, (∀ q < i, x q = x' q) → carries x y i = carries x' y i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih => intro h; simp only [carries, h i (by omega), ih fun q hq => h q (by omega)]

theorem firstDigit_congr' {L L' : Local S.n} (r : ℕ → Bit) (hw : S.w = 2 ∨ S.w = 3) (ha : ∀ i < S.w, L.a i = L'.a i)
    (hf : ∀ j, L.half (.first j) = L'.half (.first j)) : L.firstDigit r S.w = L'.firstDigit r S.w := by
  unfold Local.firstDigit
  rcases hw with h | h
  · rw [if_pos h, if_pos h, ha 0 (by omega), ha 1 (by omega), hf]
  · rw [if_neg (by omega), if_neg (by omega), ha 0 (by omega), ha 1 (by omega), ha 2 (by omega), hf, hf, hf, hf]

theorem shareAt_congr_L (L L' : Local S.n) (r v : ℕ → Bit) (hone : L.one = L'.one)
    (hfd : L.firstDigit r S.w = L'.firstDigit r S.w) : ∀ p,
    (∀ q < p, L.a q = L'.a q ∧ maskAt L.half q = maskAt L'.half q ∧ prodAt L.half q = prodAt L'.half q) →
    shareAt S L r v p = shareAt S L' r v p := by
  intro p
  induction p with
  | zero => intro _; exact hfd
  | succ p ih =>
    intro h
    simp only [shareAt]
    split_ifs
    · exact hfd
    · obtain ⟨h1, h2, h3⟩ := h p (by omega)
      rw [ih fun q hq => h q (by omega)]
      simp only [move, send, Local.sends, Local.step, Local.top, Local.topCarry, h1, h2, h3, hone]
end Congr

section Real₂
variable (S : Shape) (lo iB : ℕ) (r : ℕ → Bit) (sB : Seed S.n) (v : ℕ → Bit)

/-- The bits of `I_A = lo + 2^b U` from a filling of the cells: the bits of `lo` below `b`, and the cells of the top places. -/
def ownOf (ω : Cell S → Bit) (p : ℕ) : Bit := if p < S.b then bit lo p else topOf S ω p

/-- The first signer's values from a filling of the cells. -/
def L₁ω (ω : Cell S → Bit) : Local S.n := ⟨ownOf S lo ω, seedOf S ω, 1⟩

/-- The dealt values, from a filling of the cells. -/
def valueω (ω : Cell S → Bit) (l : Slot S.n) : Bit :=
  dealtValue (fun i => ownOf S lo ω i + bit iB i + carries (ownOf S lo ω) (bit iB) i) (carries (ownOf S lo ω) (bit iB))
    (fun i => maskAt (seedOf S ω) i + maskAt sB i) l

/-- The first signer's bits and the dealer's halves as a triangular map of the cells, against fixed bits `v` of the second
signer: a dealt slot gets its dealt value, a mask at a step the first signer's share, and a top place the rest of the first
signer's bit. -/
def fR₂ : Cell S → (Cell S → Bit) → Bit
  | .inl l, ω => if Dealt S l then valueω S lo iB sB ω l else
      match l with
      | .mask p => if S.w ≤ p.val ∧ p.val < S.b then shareAt S (L₁ω S lo ω) r v p.val else 0
      | _ => 0
  | .inr j, ω => carryAt (seedOf S ω) (S.b + j.val) + r (S.b + j.val) + shareAt S (L₁ω S lo ω) r v (S.b + j.val)

/-- The times of the cells: place by place, the carry, the mask, the product and the top bit. -/
def τR₂ : Cell S → ℕ
  | .inl (.carry q) => 4 * q.val
  | .inl (.first _) => 0
  | .inl (.mask q) => 4 * q.val + 1
  | .inl (.prod q) => 4 * q.val + 2
  | .inr j => 4 * (S.b + j.val) + 3

variable {S} {ω ω' : Cell S → Bit} {T : ℕ}

theorem ownOf_agree (h : ∀ i, τR₂ S i < T → ω i = ω' i) {q : ℕ} (hq : 4 * q + 3 < T) : ownOf S lo ω q = ownOf S lo ω' q := by
  unfold ownOf topOf
  split_ifs with h1 h2 <;> try rfl
  exact h _ (by simp only [τR₂]; omega)

theorem ownOf_low (ω ω' : Cell S → Bit) {q : ℕ} (hq : q < S.b) : ownOf S lo ω q = ownOf S lo ω' q := by
  simp only [ownOf, if_pos hq]

theorem carryAt_agree (h : ∀ i, τR₂ S i < T → ω i = ω' i) {q : ℕ} (hq : 4 * q < T) :
    carryAt (seedOf S ω) q = carryAt (seedOf S ω') q := by
  unfold carryAt; split_ifs <;> try rfl
  exact h _ (by simp only [τR₂]; omega)

theorem maskAt_agree (h : ∀ i, τR₂ S i < T → ω i = ω' i) {q : ℕ} (hq : 4 * q + 1 < T) :
    maskAt (seedOf S ω) q = maskAt (seedOf S ω') q := by
  unfold maskAt; split_ifs <;> try rfl
  exact h _ (by simp only [τR₂]; omega)

theorem prodAt_agree (h : ∀ i, τR₂ S i < T → ω i = ω' i) {q : ℕ} (hq : 4 * q + 2 < T) :
    prodAt (seedOf S ω) q = prodAt (seedOf S ω') q := by
  unfold prodAt; split_ifs <;> try rfl
  exact h _ (by simp only [τR₂]; omega)

theorem share₁_agree (hS : S.Ok) (h : ∀ i, τR₂ S i < T → ω i = ω' i) {p : ℕ} (hwp : S.w ≤ p) (hT : 4 * p ≤ T) :
    shareAt S (L₁ω S lo ω) r v p = shareAt S (L₁ω S lo ω') r v p := by
  have ha : ∀ q < p, (L₁ω S lo ω).a q = (L₁ω S lo ω').a q := fun q hq => by
    simp only [Local.a, L₁ω, ownOf_agree lo h (show 4 * q + 3 < T by omega), carryAt_agree h (show 4 * q < T by omega)]
  refine shareAt_congr_L S (L₁ω S lo ω) (L₁ω S lo ω') r v rfl (firstDigit_congr' S r hS.1 (fun i hi => ha i (by omega))
    fun j => h (.inl (.first j)) (by simp only [τR₂]; have := hS.1; omega)) p fun q hq => ⟨ha q hq, ?_, ?_⟩
  · exact maskAt_agree h (by omega)
  · exact prodAt_agree h (by omega)
end Real₂

section Real₂Tri
variable (S : Shape) (lo iB : ℕ) (r : ℕ → Bit) (sB : Seed S.n) (v : ℕ → Bit)

theorem firstProducts_congr {a a' : ℕ → Bit} (h : ∀ i < 3, a i = a' i) (j : Fin 4) :
    firstProducts a j = firstProducts a' j := by
  unfold firstProducts
  split <;> simp only [h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num)]

theorem a_low (ω ω' : Cell S → Bit) {i : ℕ} (hi : i < S.b) :
    ownOf S lo ω i + bit iB i + carries (ownOf S lo ω) (bit iB) i =
      ownOf S lo ω' i + bit iB i + carries (ownOf S lo ω') (bit iB) i := by
  rw [ownOf_low lo ω ω' hi, carries_congr _ i fun q hq => ownOf_low lo ω ω' (by omega)]

theorem fR₂_local (hS : S.Ok) (hwb : S.w < S.b) :
    ∀ j ω ω', (∀ i, τR₂ S i < τR₂ S j → ω i = ω' i) → fR₂ S lo iB r sB v j ω = fR₂ S lo iB r sB v j ω' := by
  have hw := hS.1
  intro j ω ω' h
  rcases j with l | j
  · cases l with
    | carry q =>
      simp only [fR₂]; split_ifs with hD
      · simp only [valueω, dealtValue]
        exact carries_congr _ _ fun i hi => ownOf_agree lo h (by simp only [τR₂]; omega)
      · rfl
    | first j =>
      simp only [fR₂]; split_ifs with hD
      · simp only [valueω, dealtValue]
        exact firstProducts_congr (fun i hi => a_low S lo iB ω ω' (by omega)) j
      · rfl
    | mask q =>
      simp only [fR₂, show ¬ Dealt S (.mask q) from id, if_false]
      split_ifs with hq
      · exact share₁_agree lo r v hS h hq.1 (by simp only [τR₂]; omega)
      · rfl
    | prod q =>
      simp only [fR₂]; split_ifs with hD
      · have hq : S.w ≤ q.val ∧ q.val < S.b := hD
        simp only [valueω, dealtValue]
        rw [maskAt_agree h (by simp only [τR₂]; omega), a_low S lo iB ω ω' hq.2]
      · rfl
  · simp only [fR₂]
    rw [carryAt_agree h (by simp only [τR₂]; omega), share₁_agree lo r v hS h (by omega) (by simp only [τR₂]; omega)]

theorem real₂_tri (hS : S.Ok) (hwb : S.w < S.b) (ω : Cell S → Bit) :
    projV S (tri (fR₂ S lo iB r sB v) ω) = (fun l => if Dealt S l then seedOf S ω l + valueω S lo iB sB ω l else 0,
      fun p => if S.w ≤ p ∧ p < S.n then sent S (L₁ω S lo ω) r v p else 0) := by
  have hb := hS.2.1; have hn := hS.2.2
  refine Prod.ext (funext fun l => ?_) (funext fun p => ?_)
  · simp only [projV, tri, fR₂]; split_ifs <;> rfl
  · simp only [projV]
    by_cases h1 : S.w ≤ p ∧ p < S.b
    · rw [if_pos h1, if_pos ⟨h1.1, by omega⟩, sent, send_step S _ r _ h1.1 h1.2]
      simp only [maskAt, dif_pos (show p < S.n by omega), seedOf, tri, fR₂, show ¬ Dealt S (.mask ⟨p, _⟩) from id,
        if_false, if_pos h1, L₁ω]
      rw [add_comm]
    · rw [if_neg h1]
      by_cases h2 : S.b ≤ p ∧ p < S.n
      · rw [if_pos ⟨by omega, h2.2⟩, sent, send_top S _ r _ h2.1]
        simp only [topOf, dif_pos h2, tri, fR₂, Nat.add_sub_cancel' h2.1, Local.top, Local.a, L₁ω, ownOf,
          if_neg (show ¬ p < S.b by omega)]
        ring
      · rw [if_neg (by omega)]
        simp only [topOf, dif_neg h2]
end Real₂Tri

theorem carries_congr' (x : ℕ → Bit) {y y' : ℕ → Bit} : ∀ i, (∀ q < i, y q = y' q) → carries x y i = carries x y' i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih => intro h; simp only [carries, h i (by omega), ih fun q hq => h q (by omega)]

section Real₁
variable (S : Shape) (lo iA : ℕ) (r : ℕ → Bit) (sA : Seed S.n) (v : ℕ → Bit)

/-- The dealer's halves for the second signer when `I_B = lo + 2^b U` and seed `B` come from a filling of the cells. -/
def dealtω (ω : Cell S → Bit) (l : Slot S.n) : Bit :=
  if Dealt S l then dealtValue (fun i => bit iA i + ownOf S lo ω i + carries (bit iA) (ownOf S lo ω) i)
    (carries (bit iA) (ownOf S lo ω)) (fun i => maskAt sA i + maskAt (seedOf S ω) i) l + sA l else 0

/-- The second signer's values from a filling of the cells. -/
def L₂ω (ω : Cell S → Bit) : Local S.n :=
  ⟨ownOf S lo ω, fun l => match l with | .mask i => seedOf S ω (.mask i) | l => dealtω S lo iA sA ω l, 0⟩

/-- The second signer's bits against fixed bits `v` of the first signer as a triangular map of the cells. -/
def fR₁ : Cell S → (Cell S → Bit) → Bit
  | .inl (.mask p), ω => if S.w ≤ p.val ∧ p.val < S.b then shareAt S (L₂ω S lo iA sA ω) r v p.val else 0
  | .inl _, _ => 0
  | .inr j, ω => carryAt (L₂ω S lo iA sA ω).half (S.b + j.val) + shareAt S (L₂ω S lo iA sA ω) r v (S.b + j.val)

/-- The times of the cells: the masks and the top bits place by place, the other slots first. -/
def τR₁ : Cell S → ℕ
  | .inl (.mask q) => 2 * q.val + 1
  | .inl _ => 0
  | .inr j => 2 * (S.b + j.val) + 2

variable {S} {ω ω' : Cell S → Bit} {T : ℕ}

theorem ownOf_agree₁ (h : ∀ i, τR₁ S i < T → ω i = ω' i) {q : ℕ} (hq : 2 * q + 2 < T) :
    ownOf S lo ω q = ownOf S lo ω' q := by
  unfold ownOf topOf
  split_ifs with h1 h2 <;> try rfl
  exact h _ (by simp only [τR₁]; omega)

theorem maskAt_agree₁ (h : ∀ i, τR₁ S i < T → ω i = ω' i) {q : ℕ} (hq : 2 * q + 1 < T) :
    maskAt (seedOf S ω) q = maskAt (seedOf S ω') q := by
  unfold maskAt; split_ifs <;> try rfl
  exact h _ (by simp only [τR₁]; omega)

theorem dealtω_agree (hS : S.Ok) (hwb : S.w < S.b) (h : ∀ i, τR₁ S i < T → ω i = ω' i) (l : Slot S.n)
    (hl : (∀ q : Fin S.n, l = .carry q → 2 * q.val < T) ∧ (∀ q : Fin S.n, l = .prod q → 2 * q.val + 1 < T)) :
    dealtω S lo iA sA ω l = dealtω S lo iA sA ω' l := by
  have hw := hS.1
  unfold dealtω
  split_ifs with hD
  · congr 1
    cases l with
    | carry q =>
      simp only [dealtValue]
      exact carries_congr' _ _ fun i hi => ownOf_agree₁ lo h (by have := hl.1 q rfl; omega)
    | first j =>
      simp only [dealtValue]
      exact firstProducts_congr (fun i hi => by
        rw [ownOf_low lo ω ω' (show i < S.b by omega), carries_congr' _ i fun q hq => ownOf_low lo ω ω' (by omega)]) j
    | mask q => exact absurd hD id
    | prod q =>
      have hq : S.w ≤ q.val ∧ q.val < S.b := hD
      simp only [dealtValue]
      rw [maskAt_agree₁ h (hl.2 q rfl), ownOf_low lo ω ω' hq.2,
        carries_congr' _ q.val fun i hi => ownOf_low lo ω ω' (by omega)]
  · rfl
end Real₁

section Real₁Tri
variable (S : Shape) (lo iA : ℕ) (r : ℕ → Bit) (sA : Seed S.n) (v : ℕ → Bit)

theorem carryAt_L₂ω (ω : Cell S → Bit) (q : ℕ) : carryAt (L₂ω S lo iA sA ω).half q = carryAt (dealtω S lo iA sA ω) q := by
  unfold carryAt; split <;> rfl
theorem maskAt_L₂ω (ω : Cell S → Bit) (q : ℕ) : maskAt (L₂ω S lo iA sA ω).half q = maskAt (seedOf S ω) q := by
  unfold maskAt; split <;> rfl
theorem prodAt_L₂ω (ω : Cell S → Bit) (q : ℕ) : prodAt (L₂ω S lo iA sA ω).half q = prodAt (dealtω S lo iA sA ω) q := by
  unfold prodAt; split <;> rfl

variable {S} {ω ω' : Cell S → Bit} {T : ℕ}

theorem share₂_agree (hS : S.Ok) (hwb : S.w < S.b) (h : ∀ i, τR₁ S i < T → ω i = ω' i) {p : ℕ} (hwp : S.w ≤ p)
    (hT : 2 * p < T) : shareAt S (L₂ω S lo iA sA ω) r v p = shareAt S (L₂ω S lo iA sA ω') r v p := by
  have hn := hS.2.2
  have ha : ∀ q < p, (L₂ω S lo iA sA ω).a q = (L₂ω S lo iA sA ω').a q := fun q hq => by
    simp only [Local.a, carryAt_L₂ω]
    rw [show (L₂ω S lo iA sA ω).own = ownOf S lo ω from rfl, show (L₂ω S lo iA sA ω').own = ownOf S lo ω' from rfl,
      ownOf_agree₁ lo h (show 2 * q + 2 < T by omega)]
    congr 1
    unfold carryAt; split_ifs with hc <;> try rfl
    exact dealtω_agree lo iA sA hS hwb h _ ⟨fun q' e => (by cases e; simp; omega), fun q' e => (by cases e)⟩
  refine shareAt_congr_L S (L₂ω S lo iA sA ω) (L₂ω S lo iA sA ω') r v rfl (firstDigit_congr' S r hS.1
    (fun i hi => ha i (by omega)) fun j => dealtω_agree lo iA sA hS hwb h _ ⟨fun q e => (by cases e), fun q e => (by cases e)⟩)
    p fun q hq => ⟨ha q hq, ?_, ?_⟩
  · rw [maskAt_L₂ω, maskAt_L₂ω]; exact maskAt_agree₁ h (by omega)
  · rw [prodAt_L₂ω, prodAt_L₂ω]
    unfold prodAt; split_ifs with hc <;> try rfl
    exact dealtω_agree lo iA sA hS hwb h _ ⟨fun q' e => (by cases e), fun q' e => (by cases e; simp; omega)⟩

theorem fR₁_local (hS : S.Ok) (hwb : S.w < S.b) :
    ∀ j ω ω', (∀ i, τR₁ S i < τR₁ S j → ω i = ω' i) → fR₁ S lo iA r sA v j ω = fR₁ S lo iA r sA v j ω' := by
  intro j ω ω' h
  rcases j with l | j
  · cases l with
    | mask q =>
      simp only [fR₁]; split_ifs with hq
      · exact share₂_agree lo iA r sA v hS hwb h hq.1 (by simp only [τR₁]; omega)
      · rfl
    | carry q => rfl
    | first j => rfl
    | prod q => rfl
  · simp only [fR₁, carryAt_L₂ω]
    have hP : S.b + j.val < S.n := by omega
    rw [share₂_agree lo iA r sA v hS hwb h (by omega) (by simp only [τR₁]; omega)]
    congr 1
    unfold carryAt; split_ifs with hc <;> try rfl
    exact dealtω_agree lo iA sA hS hwb h _ ⟨fun q e => (by cases e; simp only [τR₁]; omega), fun q e => (by cases e)⟩

theorem real₁_tri (hS : S.Ok) (ω : Cell S → Bit) :
    (projV S (tri (fR₁ S lo iA r sA v) ω)).2 = fun p => if S.w ≤ p ∧ p < S.n then sent S (L₂ω S lo iA sA ω) r v p else 0 := by
  have hb := hS.2.1; have hn := hS.2.2
  funext p
  simp only [projV]
  by_cases h1 : S.w ≤ p ∧ p < S.b
  · rw [if_pos h1, if_pos ⟨h1.1, by omega⟩, sent, send_step S _ r _ h1.1 h1.2, maskAt_L₂ω]
    simp only [maskAt, dif_pos (show p < S.n by omega), seedOf, tri, fR₁, if_pos h1]
    rw [add_comm]
  · rw [if_neg h1]
    by_cases h2 : S.b ≤ p ∧ p < S.n
    · rw [if_pos ⟨by omega, h2.2⟩, sent, send_top S _ r _ h2.1]
      simp only [topOf, dif_pos h2, tri, fR₁, Nat.add_sub_cancel' h2.1, Local.top, Local.a]
      rw [show (L₂ω S lo iA sA ω).own p = ownOf S lo ω p from rfl, show (L₂ω S lo iA sA ω).one = 0 from rfl]
      simp only [ownOf, if_neg (show ¬ p < S.b by omega), topOf, dif_pos h2]
      ring
    · rw [if_neg (by omega)]
      simp only [topOf, dif_neg h2]
end Real₁Tri

section Fill
variable (S : Shape)

/-- A seed and a number below `2^(n - b)` as a filling of the cells: the seed at the slots, and the bits of the number at the
top places. -/
def fill : Seed S.n × Fin (2 ^ (S.n - S.b)) ≃ (Cell S → Bit) :=
  (Equiv.prodCongr (Equiv.refl _) finFunctionFinEquiv.symm).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm

theorem fill_inl (u : Seed S.n) (G : Fin (2 ^ (S.n - S.b))) (l : Slot S.n) : fill S (u, G) (.inl l) = u l := rfl

theorem fill_inr (u : Seed S.n) (G : Fin (2 ^ (S.n - S.b))) (j : Fin (S.n - S.b)) : fill S (u, G) (.inr j) = bit G.val j := by
  have e := ZMod.val_natCast (n := 2) (G.val / 2 ^ j.val)
  exact Fin.ext ((finFunctionFinEquiv_symm_apply_val G j).trans e.symm)

theorem bit_lt {x : ℕ} {j m : ℕ} (hx : x < 2 ^ m) (hj : m ≤ j) : bit x j = 0 := by
  simp only [bit, Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hj)), Nat.cast_zero]

theorem bit_split {lo b : ℕ} (hlo : lo < 2 ^ b) (G p : ℕ) :
    bit (lo + 2 ^ b * G) p = if p < b then bit lo p else bit G (p - b) := by
  split_ifs with hp
  · obtain ⟨k, rfl⟩ : ∃ k, b = p + (k + 1) := ⟨b - p - 1, by omega⟩
    simp only [bit]
    rw [show lo + 2 ^ (p + (k + 1)) * G = lo + 2 ^ p * (2 ^ (k + 1) * G) by ring, Nat.add_mul_div_left _ _ (by positivity)]
    push_cast
    rw [pow_succ]; simp [show (2 : ZMod 2) = 0 from rfl]
  · simp only [bit]
    rw [show p = b + (p - b) by omega, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hlo, zero_add, Nat.add_sub_cancel_left]

/-- The bits of `lo + 2^b G` are those of the filling's `ownOf`. -/
theorem bit_fill (hS : S.Ok) {lo : ℕ} (hlo : lo < 2 ^ S.b) (u : Seed S.n) (G : Fin (2 ^ (S.n - S.b))) :
    bit (lo + 2 ^ S.b * G.val) = ownOf S lo (fill S (u, G)) := by
  funext p
  rw [bit_split hlo, ownOf]
  split_ifs with hp
  · rfl
  · simp only [topOf]
    split_ifs with h2
    · rw [fill_inr]
    · exact bit_lt G.2 (by have := hS.2.2; omega)
end Fill

section CoordLaw
variable (S : Shape)

theorem simW₁_congr_out (L : Local S.n) (r step : ℕ → Bit) {out out' : ℕ → Bit}
    (h : ∀ p, S.b ≤ p → p < S.n → out p = out' p) : simW₁ S L r step out = simW₁ S L r step out' := by
  have hb : ∀ p c, simBitAt S L r step out p c = simBitAt S L r step out' p c := by
    intro p c; unfold simBitAt; split_ifs with h1 h2 <;> try rfl
    rw [h p (by omega) h2]
  have hd : ∀ p, devShare S L r step out p = devShare S L r step out' p := by
    intro p
    induction p with
    | zero => rfl
    | succ p ih => simp only [devShare, ih, hb]
  funext p; simp only [simW₁, hd, hb]

theorem aBits_fun (x y : ℕ) : aBits x y = fun i => bit x i + bit y i + carries (bit x) (bit y) i := rfl

theorem seedOf_fill (u : Seed S.n) (G : Fin (2 ^ (S.n - S.b))) : seedOf S (fill S (u, G)) = u := rfl

theorem topOf_fill (u : Seed S.n) (G : Fin (2 ^ (S.n - S.b))) (p : ℕ) (hbp : S.b ≤ p) (hpn : p < S.n) :
    topOf S (fill S (u, G)) p = bit G.val (p - S.b) := by
  simp only [topOf, dif_pos (And.intro hbp hpn), fill_inr]

theorem law_tri {f : Cell S → (Cell S → Bit) → Bit} (t : Cell S → ℕ)
    (hf : ∀ j ω ω', (∀ i, t i < t j → ω i = ω' i) → f j ω = f j ω') {β : Type} (F : Seed S.n × Fin (2 ^ (S.n - S.b)) → β)
    (P : (Cell S → Bit) → β) (e : ∀ su, F su = P (tri f (fill S su))) :
    (unif (Seed S.n × Fin (2 ^ (S.n - S.b)))).map F = (unif (Cell S → Bit)).map P := by
  have : F = P ∘ tri f ∘ fill S := funext e
  rw [this, ← PMF.map_comp, ← PMF.map_comp, unif_map_equiv, unif_map_tri t f hf]

/-- Against fixed bits of a corrupt second signer, the dealer's halves and the first signer's bits in one coordinate have
the distribution of the simulator's, when seed `A` and the top bits of `I_A` are uniform. -/
theorem coord₂ (hS : S.Ok) (hwb : S.w < S.b) {lo : ℕ} (hlo : lo < 2 ^ S.b) (iB : ℕ) (r : ℕ → Bit) (sB : Seed S.n)
    (v : ℕ → Bit) :
    (unif (Seed S.n × Fin (2 ^ (S.n - S.b)))).map (fun su => (dealt S (lo + 2 ^ S.b * su.2.val) iB su.1 sB,
      fun p => if S.w ≤ p ∧ p < S.n then sent S (local₁ (lo + 2 ^ S.b * su.2.val) su.1) r v p else 0)) =
    (unif (Seed S.n × Fin (2 ^ (S.n - S.b)))).map (fun ug => (fun l => if Dealt S l then ug.1 l else 0,
      simW₁ S (local₂ iB sB fun l => if Dealt S l then ug.1 l else 0) r (maskAt ug.1) (fun p => bit ug.2.val (p - S.b)))) := by
  have h1 : ∀ su : Seed S.n × Fin (2 ^ (S.n - S.b)), (dealt S (lo + 2 ^ S.b * su.2.val) iB su.1 sB,
      fun p => if S.w ≤ p ∧ p < S.n then sent S (local₁ (lo + 2 ^ S.b * su.2.val) su.1) r v p else 0) =
      projV S (tri (fR₂ S lo iB r sB v) (fill S su)) := by
    rintro ⟨u, G⟩
    rw [real₂_tri S lo iB r sB v hS hwb]
    have hb := bit_fill S hS hlo u G
    refine Prod.ext (funext fun l => ?_) (funext fun p => ?_)
    · simp only [dealt, valueω, seedOf_fill]
      rw [aBits_fun, hb]
      split_ifs <;> first | rfl | exact add_comm (G := Bit) _ _
    · simp only [local₁, hb, L₁ω, seedOf_fill]
  have h2 : ∀ ug : Seed S.n × Fin (2 ^ (S.n - S.b)), (fun l => if Dealt S l then ug.1 l else 0,
      simW₁ S (local₂ iB sB fun l => if Dealt S l then ug.1 l else 0) r (maskAt ug.1) (fun p => bit ug.2.val (p - S.b))) =
      projV S (tri (fSim S (fun ω => local₂ iB sB fun l => if Dealt S l then seedOf S ω l else 0) r) (fill S ug)) := by
    rintro ⟨u, G⟩
    refine Prod.ext (funext fun l => ?_) ?_
    · simp only [projV, tri, fSim, add_zero, fill_inl]
    · rw [← simW₁_tri S hS _ r, seedOf_fill]
      exact simW₁_congr_out S _ r _ fun p hbp hpn => (topOf_fill S u G p hbp hpn).symm
  rw [law_tri S (τR₂ S) (fR₂_local S lo iB r sB v hS hwb) _ (projV S) h1,
    law_tri S (τSim S) (fSim_local S (fun ω => local₂ iB sB fun l => if Dealt S l then seedOf S ω l else 0) r
      fun ω ω' h => by simp only [seedOf, h]) _ (projV S) h2]

/-- The mirror: against fixed bits of a corrupt first signer, the second signer's bits in one coordinate have the
distribution of the simulator's, when seed `B` and the top bits of `I_B` are uniform. -/
theorem coord₁ (hS : S.Ok) (hwb : S.w < S.b) {lo : ℕ} (hlo : lo < 2 ^ S.b) (iA : ℕ) (r : ℕ → Bit) (sA : Seed S.n)
    (v : ℕ → Bit) :
    (unif (Seed S.n × Fin (2 ^ (S.n - S.b)))).map (fun su => fun p => if S.w ≤ p ∧ p < S.n then
      sent S (local₂ (lo + 2 ^ S.b * su.2.val) su.1 (dealt S iA (lo + 2 ^ S.b * su.2.val) sA su.1)) r v p else 0) =
    (unif (Seed S.n × Fin (2 ^ (S.n - S.b)))).map (fun ug =>
      simW₁ S (local₁ iA sA) r (maskAt ug.1) (fun p => bit ug.2.val (p - S.b))) := by
  have h1 : ∀ su : Seed S.n × Fin (2 ^ (S.n - S.b)), (fun p => if S.w ≤ p ∧ p < S.n then
      sent S (local₂ (lo + 2 ^ S.b * su.2.val) su.1 (dealt S iA (lo + 2 ^ S.b * su.2.val) sA su.1)) r v p else 0) =
      (projV S (tri (fR₁ S lo iA r sA v) (fill S su))).2 := by
    rintro ⟨u, G⟩
    rw [real₁_tri lo iA r sA v hS]
    have hb := bit_fill S hS hlo u G
    have hd : dealt S iA (lo + 2 ^ S.b * G.val) sA u = dealtω S lo iA sA (fill S (u, G)) := by
      funext l; simp only [dealt, dealtω, seedOf_fill]; rw [aBits_fun, hb]
    have hL : local₂ (lo + 2 ^ S.b * G.val) u (dealt S iA (lo + 2 ^ S.b * G.val) sA u) = L₂ω S lo iA sA (fill S (u, G)) := by
      simp only [local₂, L₂ω, hb, hd, seedOf_fill]
      congr 1; funext l; cases l <;> rfl
    simp only [hL]
  have h2 : ∀ ug : Seed S.n × Fin (2 ^ (S.n - S.b)),
      simW₁ S (local₁ iA sA) r (maskAt ug.1) (fun p => bit ug.2.val (p - S.b)) =
      (projV S (tri (fSim S (fun _ => local₁ iA sA) r) (fill S ug))).2 := by
    rintro ⟨u, G⟩
    rw [← simW₁_tri S hS _ r, seedOf_fill]
    exact simW₁_congr_out S _ r _ fun p hbp hpn => (topOf_fill S u G p hbp hpn).symm
  rw [law_tri S (τR₁ S) (fR₁_local lo iA r sA v hS hwb) _ (fun W => (projV S W).2) h1,
    law_tri S (τSim S) (fSim_local S (fun _ => local₁ iA sA) r fun _ _ _ => rfl) _ (fun W => (projV S W).2) h2]
end CoordLaw

section Main
variable (S : Shape) {ι : Type} [Fintype ι]

theorem lawObs_unit {σ α : Type} (h : (x : Call S.n ι) → σ → (ι → Bit) × σ) (μ : PMF σ) (A : Prog (Call S.n ι) (Ans ι) α) :
    lawObs h μ (fun _ => ()) A = (μ.bind fun s => (lawWith (fun x s => PMF.pure (h x s)) A s).map Prod.fst).map (·, ()) := by
  unfold lawObs; rw [PMF.map_bind]; simp only [PMF.map_comp]; rfl

/-- The coordinates of a vector of pairs, drawn uniformly, as a pair of vectors. -/
theorem unif_pair_vec {A B C D : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (f : ι → A × B → C) (g : ι → A × B → C)
    (h : ∀ x, (unif (A × B)).map (f x) = (unif (A × B)).map (g x)) (F : (ι → C) → D) :
    (unif ((ι → A) × (ι → B))).map (fun su => F fun x => f x (su.1 x, su.2 x)) =
      (unif ((ι → A) × (ι → B))).map (fun su => F fun x => g x (su.1 x, su.2 x)) := by
  rw [← unif_map_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => A) (fun _ => B)), PMF.map_comp, PMF.map_comp]
  have e : ∀ k : ι → A × B → C, ((fun su : (ι → A) × (ι → B) => F fun x => k x (su.1 x, su.2 x)) ∘
      Equiv.arrowProdEquivProdArrow ι (fun _ => A) (fun _ => B)) = F ∘ fun w x => k x (w x) := fun k => rfl
  rw [e, e, ← PMF.map_comp, ← PMF.map_comp, unif_pi_map f g h]

/-- The answers along a list of calls of the table with the halves and bits of each coordinate. -/
def tabF (cs : List (Call S.n ι)) (t : ι → (Slot S.n → Bit) × (ℕ → Bit)) : List (ι → Bit) :=
  answers (tableHost S) cs ⟨fun x => (t x).1, fun x => (t x).2, S.w⟩

/-- What a corrupt second signer receives in one coordinate against its fixed bits `v`. -/
def realF₂ (lo iB iC : ι → ℕ) (sB : ι → Seed S.n) (v : ℕ → ι → Bit) (x : ι) (su : Seed S.n × Fin (2 ^ (S.n - S.b))) :
    (Slot S.n → Bit) × (ℕ → Bit) :=
  (dealt S (lo x + 2 ^ S.b * su.2.val) (iB x) su.1 (sB x), fun p => if S.w ≤ p ∧ p < S.n then
    sent S (local₁ (lo x + 2 ^ S.b * su.2.val) su.1) (bit (iC x + 1)) (fun q => v q x) p else 0)

/-- What the simulator shows a corrupt second signer in one coordinate. -/
def simF₂ (iB iC : ι → ℕ) (sB : ι → Seed S.n) (x : ι) (ug : Seed S.n × Fin (2 ^ (S.n - S.b))) :
    (Slot S.n → Bit) × (ℕ → Bit) :=
  (fun l => if Dealt S l then ug.1 l else 0, simW₁ S (local₂ (iB x) (sB x) fun l => if Dealt S l then ug.1 l else 0)
    (bit (iC x + 1)) (maskAt ug.1) (fun p => bit ug.2.val (p - S.b)))

/-- What a corrupt first signer receives in one coordinate against its fixed bits `v`. -/
def realF₁ (iA lo iC : ι → ℕ) (sA : ι → Seed S.n) (v : ℕ → ι → Bit) (x : ι) (su : Seed S.n × Fin (2 ^ (S.n - S.b))) :
    (Slot S.n → Bit) × (ℕ → Bit) :=
  (fun _ => 0, fun p => if S.w ≤ p ∧ p < S.n then sent S (local₂ (lo x + 2 ^ S.b * su.2.val) su.1
    (dealt S (iA x) (lo x + 2 ^ S.b * su.2.val) (sA x) su.1)) (bit (iC x + 1)) (fun q => v q x) p else 0)

/-- What the simulator shows a corrupt first signer in one coordinate. -/
def simF₁ (iA iC : ι → ℕ) (sA : ι → Seed S.n) (x : ι) (ug : Seed S.n × Fin (2 ^ (S.n - S.b))) :
    (Slot S.n → Bit) × (ℕ → Bit) :=
  (fun _ => 0, simW₁ S (local₁ (iA x) (sA x)) (bit (iC x + 1)) (maskAt ug.1) (fun p => bit ug.2.val (p - S.b)))

theorem lieHides : LieHides := by
  intro S ι _ lo iC α A hS hwb hlo
  refine ⟨fun iB sB => ?_, fun iA sA => ?_⟩
  · rw [lawObs_unit, lawObs_unit]
    congr 1
    refine law_of_answers (host S) (simHost S false) _ _ (fun cs => ?_) A
    rw [PMF.map_comp, PMF.map_comp]
    have eR : (answers (host S) cs ∘ fun su : (ι → Seed S.n) × (ι → Fin (2 ^ (S.n - S.b))) =>
        start₂ S (fun x => lo x + 2 ^ S.b * (su.2 x).val) iB iC su.1 sB) =
        fun su => tabF S cs fun x => realF₂ S lo iB iC sB (vFor S S.w cs) x (su.1 x, su.2 x) :=
      funext fun su => answers_real S (vFor S S.w cs) cs _ le_rfl (agree_vFor S cs S.w) fun x => (shareAt_w S _ _ _).symm
    have eS : (answers (simHost S false) cs ∘ fun ug : (ι → Seed S.n) × (ι → Fin (2 ^ (S.n - S.b))) =>
        simStart₂ S iB iC sB ug.1 fun x => (ug.2 x).val) =
        fun ug => tabF S cs fun x => simF₂ S iB iC sB x (ug.1 x, ug.2 x) := by
      funext ug
      rw [Function.comp_apply, answers_sim S hS cs (simStart₂ S iB iC sB ug.1 _) (simReach_start S _ _ _ _ _)]
      simp [tabF, simF₂, toViewSim, simStart₂, Signer.init]
    rw [eR, eS]
    exact unif_pair_vec _ _ (fun x => coord₂ S hS hwb (hlo x) (iB x) _ (sB x) _) _
  · rw [lawObs_unit, lawObs_unit]
    congr 1
    refine law_of_answers (host S) (simHost S false) _ _ (fun cs => ?_) A
    rw [PMF.map_comp, PMF.map_comp]
    have eR : (answers (host S) cs ∘ fun su : (ι → Seed S.n) × (ι → Fin (2 ^ (S.n - S.b))) =>
        start₁ S iA (fun x => lo x + 2 ^ S.b * (su.2 x).val) iC sA su.1) =
        fun su => tabF S cs fun x => realF₁ S iA lo iC sA (vFor S S.w cs) x (su.1 x, su.2 x) :=
      funext fun su => answers_real S (vFor S S.w cs) cs _ le_rfl (agree_vFor S cs S.w) fun x => (shareAt_w S _ _ _).symm
    have eS : (answers (simHost S false) cs ∘ fun ug : (ι → Seed S.n) × (ι → Fin (2 ^ (S.n - S.b))) =>
        simStart₁ S iA iC sA ug.1 fun x => (ug.2 x).val) =
        fun ug => tabF S cs fun x => simF₁ S iA iC sA x (ug.1 x, ug.2 x) := by
      funext ug
      rw [Function.comp_apply, answers_sim S hS cs (simStart₁ S iA iC sA ug.1 _) (simReach_start S _ _ _ _ _)]
      simp [tabF, simF₁, toViewSim, simStart₁, Signer.init]
    rw [eR, eS]
    refine unif_pair_vec _ _ (fun x => ?_) _
    have := congrArg (PMF.map fun t => (((fun _ => (0 : Bit)) : Slot S.n → Bit), t))
      (coord₁ S hS hwb (hlo x) (iA x) (bit (iC x + 1)) (sA x) (fun q => vFor S S.w cs q x))
    rw [PMF.map_comp, PMF.map_comp] at this
    exact this
end Main

section UniformSec
variable (S : Shape)

theorem freshView_fill (hS : S.Ok) (ug : Seed S.n × Fin (2 ^ (S.n - S.b))) : freshView S ug = projV S (fill S ug) := by
  obtain ⟨u, G⟩ := ug
  refine Prod.ext (funext fun l => ?_) (funext fun p => ?_)
  · simp only [freshView, projV, fill_inl]
  · simp only [freshView, projV, seedOf_fill]
    split_ifs with h1 h2
    · rfl
    · exact (topOf_fill S u G p h2.1 h2.2).symm
    · simp only [topOf, dif_neg h2]

theorem uniform : Uniform := by
  intro S lo r t hS hwb hlo
  have hfr : (unif (Seed S.n × Fin (2 ^ (S.n - S.b)))).map (freshView S) = (unif (Cell S → Bit)).map (projV S) := by
    have : freshView S = projV S ∘ fill S := funext (freshView_fill S hS)
    rw [this, ← PMF.map_comp, unif_map_equiv]
  refine ⟨fun iB sB => ?_, fun iA sA => ?_⟩
  · rw [hfr, law_tri S (τR₂ S) (fR₂_local S lo iB r sB t hS hwb) _ (projV S) fun su => ?_]
    obtain ⟨u, G⟩ := su
    rw [real₂_tri S lo iB r sB t hS hwb]
    have hb := bit_fill S hS hlo u G
    refine Prod.ext (funext fun l => ?_) (funext fun p => ?_)
    · simp only [dealt, valueω, seedOf_fill]
      rw [aBits_fun, hb]
      split_ifs <;> first | rfl | exact add_comm (G := Bit) _ _
    · simp only [local₁, hb, L₁ω, seedOf_fill]
  · have hfr₂ : (unif (Seed S.n × Fin (2 ^ (S.n - S.b)))).map (fun ug => (freshView S ug).2) =
        (unif (Cell S → Bit)).map (fun W => (projV S W).2) := by
      have := congrArg (PMF.map Prod.snd) hfr
      rw [PMF.map_comp, PMF.map_comp] at this
      exact this
    rw [hfr₂, law_tri S (τR₁ S) (fR₁_local lo iA r sA t hS hwb) _ (fun W => (projV S W).2) fun su => ?_]
    obtain ⟨u, G⟩ := su
    rw [real₁_tri lo iA r sA t hS]
    have hb := bit_fill S hS hlo u G
    have hd : dealt S iA (lo + 2 ^ S.b * G.val) sA u = dealtω S lo iA sA (fill S (u, G)) := by
      funext l; simp only [dealt, dealtω, seedOf_fill]; rw [aBits_fun, hb]
    have hL : local₂ (lo + 2 ^ S.b * G.val) u (dealt S iA (lo + 2 ^ S.b * G.val) sA u) = L₂ω S lo iA sA (fill S (u, G)) := by
      simp only [local₂, L₂ω, hb, hd, seedOf_fill]
      congr 1; funext l; cases l <;> rfl
    simp only [hL]
end UniformSec
end Nunatak.Engine.Adder
