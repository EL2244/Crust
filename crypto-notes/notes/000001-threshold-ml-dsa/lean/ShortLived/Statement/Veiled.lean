import Common.Hops.Statement.Boxes
/-! # A box of commitments whose openings are hidden until they are shown

A caller commits, under a handle `h` and a label `x`, to the image `f w` of a secret `w`, and may later ask to see the opening with
the secret. In the early box all is drawn at the commitment, from one oracle. In the late box the digest and the pad of a commitment are fresh, the opening is drawn when it is shown, the oracle's
value at the opening is written then, and at all other points the pad is a function of the label and the digest. For the
handles in `J` the secret too is drawn when it is shown. The box is lost if a look finds the digest of a known commitment
with another pad, or if a commitment draws a digest that was noted before. It checks nothing else: an ask never loses it, a look may find the
digest of an unshown commitment under `J`, and a show writes its cell whatever an earlier call read there. `Veiling` bounds the
chance of a caller at the early box by its chance at the late one with no handle deferred, in that direction alone and under a
root, and so pays for these. `Deferring` then passes to any `J`. Reductions keep the late box
as their table of the protocol's hash. -/
noncomputable section
namespace ShortLived.Veiled
open Common Common.Hop Classical Function
variable {H St Sd D W : Type} {Pd : St → Type}

/-- `ask` calls the oracle, and `look` is the same call as a message. Each handle commits once and is shown once. -/
inductive Call (H Sd D W : Type) (Pd : St → Type)
  | ask (x : St) (n : Sd) | look (x : St) (n : Sd) | note (x : St) (d : D)
  | commit (h : H) (x : St) (p : PMF W) (f : W → Pd x) | «show» (h : H)
abbrev Call.Reply : Call H Sd D W Pd → Type
  | .ask x _ => D × Pd x | .look x _ => D × Pd x | .note .. => Unit | .commit _ x .. => Option (D × Pd x)
  | .show _ => Option (Sd × W)
def Call.isAsk : Call H Sd D W Pd → Bool | .ask .. => true | _ => false
/-- The messages that the bound counts. -/
def Call.counts : Call H Sd D W Pd → Bool | .look .. => true | .note .. => true | .commit .. => true | _ => false
variable [Fintype Sd] [Nonempty Sd] [Fintype D] [Nonempty D] [∀ x, Fintype (Pd x)] [∀ x, AddCommGroup (Pd x)]

/-- The used handles; the label, digest, body, distribution and map of each commitment that is not yet shown; the label,
digest and pad of each commitment whose pad is known; the noted digests; the written cells; and whether the game is lost. -/
structure Late (H Sd D W : Type) (Pd : St → Type) where
  (used : List H) (made : H → Option ((x : St) × D × Pd x × PMF W × (W → Pd x))) (known : List ((x : St) × D × Pd x))
  (noted : List (St × D)) (cells : (p : St × Sd) → Option (D × Pd p.1)) (lost : Prop)
/-- The digest of each opening and the pad of each digest, under each label. -/
abbrev Cell (Sd D : Type) (Pd : St → Type) := SmallRange.Cell (St × Sd) D Pd
def Cell.law : (z : St × Sd ⊕ St × D) → PMF (Cell Sd D Pd z) | .inl _ => unif D | .inr c => unif (Pd c.1)
/-- A written cell, or the digest with the pad of that digest. -/
def Late.read (s : Late H Sd D W Pd) (p : St × Sd) : Prog _ (Cell Sd D Pd) (D × Pd p.1) :=
  (s.cells p).elim (SmallRange.factored Prod.fst p) pure
def lateHost (J : Set H) : (c : Call H Sd D W Pd) → Late H Sd D W Pd → Prog _ (Cell Sd D Pd) (c.Reply × Late H Sd D W Pd)
  | .ask x n, s => (·, s) <$> s.read (x, n)
  | .look x n, s => (fun v => (v, { s with lost := s.lost ∨ ∃ pad, ⟨x, v.1, pad⟩ ∈ s.known ∧ pad ≠ v.2 })) <$> s.read (x, n)
  | .note x d, s => pure ((), { s with noted := (x, d) :: s.noted })
  | .commit h x p f, s => if h ∈ s.used then pure (none, s) else if h ∈ J then do
      let v ← sample (unif (D × Pd x))
      pure (some v, ⟨h :: s.used, update s.made h (some ⟨x, v.1, v.2, p, f⟩), s.known, s.noted, s.cells,
        s.lost ∨ (x, v.1) ∈ s.noted⟩)
    else do
      let w ← sample p; let v ← sample (unif (D × Pd x))
      pure (some (v.1, f w + v.2), ⟨h :: s.used, update s.made h (some ⟨x, v.1, f w + v.2, PMF.pure w, f⟩),
        ⟨x, v⟩ :: s.known, s.noted, s.cells, s.lost ∨ (x, v.1) ∈ s.noted⟩)
  | .show h, s => match s.made h with
    | some ⟨x, d, body, p, f⟩ => do
      let w ← sample p; let n ← sample (unif Sd)
      pure (some (n, w), ⟨s.used, update s.made h none, ⟨x, d, body - f w⟩ :: s.known, s.noted,
        update s.cells (x, n) (some (d, body - f w)), s.lost⟩)
    | none => pure (none, s)

/-! ## The early box, and what the change of boxes costs -/
/-- The used handles, and the opening and secret of each commitment that is not yet shown. -/
structure Early (H Sd W : Type) where (used : List H) (made : H → Option (Sd × W))
def earlyHost : (c : Call H Sd D W Pd) → Early H Sd W → Prog (St × Sd) (fun p => D × Pd p.1) (c.Reply × Early H Sd W)
  | .ask x n, s => (·, s) <$> call (x, n)
  | .look x n, s => (·, s) <$> call (x, n)
  | .note .., s => pure ((), s)
  | .commit h x p f, s => if h ∉ s.used then do
      let w ← sample p; let n ← sample (unif Sd); let v ← call (x, n)
      pure (some (v.1, f w + v.2), ⟨h :: s.used, update s.made h (some (n, w))⟩)
    else pure (none, s)
  | .show h, s => pure (s.made h, ⟨s.used, update s.made h none⟩)
variable (H Sd D W Pd) in
def early : Game Unit (Call.Reply (H := H) (Sd := Sd) (D := D) (W := W) (Pd := Pd)) Bool :=
  box (fun _ => unif _) ⟨[], fun _ => none⟩ earlyHost fun _ => True

variable (Sd D W Pd) in
def late (J : Set H) : Game Unit (Call.Reply (H := H) (Sd := Sd) (D := D) (W := W) (Pd := Pd)) Bool :=
  box Cell.law ⟨[], fun _ => none, [], [], fun _ => none, False⟩ (lateHost J) fun s => ¬ s.lost

/-- The bound, for a caller with at most `N` counted messages: a look that loses is a collision of digests, two openings may
agree, the openings are hidden until shown, the oracle is replaced by one whose pads are functions of the digests, and a
fresh digest may hit a noted one. The number `m` counts all handles, used or not. -/
def Veiling : Prop := ∀ (H St Sd D W : Type) (Pd : St → Type) [Fintype H] [Fintype Sd] [Nonempty Sd] [Fintype D] [Nonempty D]
  [∀ x, Fintype (Pd x)] [∀ x, AddCommGroup (Pd x)] (M N n : ℕ)
  (B : Caller (Call.Reply (H := H) (Sd := Sd) (D := D) (W := W) (Pd := Pd))) (v : Gains),
  0 < M → M ≤ Fintype.card D → Law.Calls Call.counts (B ()) N → 2 * (N + 2) ≤ n → v.Bounds Call.isAsk B →
  let m : ℝ := Fintype.card H
  let μ : ℝ := m / Fintype.card Sd
  let root := √((late Sd D W Pd (∅ : Set H)).chance B + v.hideE 1 n μ + v.factor 1 n M + N * m / M) + v.hideX 1 n μ
  (early H Sd D W Pd).chance B ≤ v.collide 1 n (1 / M) + m ^ 2 / (2 * Fintype.card Sd) + root ^ 2 ∧ 0 ≤ root
/-- The secrets of any handles may be drawn when they are shown. Fewer pads are known, so the game is lost less often. -/
def Deferring : Prop := ∀ (H St Sd D W : Type) (Pd : St → Type) [Fintype H] [Fintype Sd] [Nonempty Sd] [Fintype D] [Nonempty D]
  [∀ x, Fintype (Pd x)] [∀ x, AddCommGroup (Pd x)] [Countable W] (J : Set H)
  (B : Caller (Call.Reply (H := H) (Sd := Sd) (D := D) (W := W) (Pd := Pd))),
  (late Sd D W Pd (∅ : Set H)).chance B ≤ (late Sd D W Pd J).chance B
end ShortLived.Veiled
