import Aggregate.Outer.Statement.Transcript
open Aggregate.Iop.Keccak Aggregate.Iop.WordReading

namespace Aggregate.Reader
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading
open Aggregate.Iop.Fields (K E2 E4)

def Act.on {A : Type} (a : Act A) (g : Cell Srt → Val) (t : Tx) : Option (A × Tx) := (a t).on g

theorem Calls.on_bind {O O' : Type} (g : Cell Srt → Val) (k : O → Calls O') :
    ∀ p : Calls O, (p.bind k).on g = (k (p.on g)).on g
  | .ret _ => rfl
  | .call c n => Calls.on_bind g k (n (g c))

@[simp] theorem Act.on_pure {A : Type} (x : A) (g t) : (pure x : Act A).on g t = some (x, t) := rfl
@[simp] theorem Act.on_refuse {A : Type} (g t) : (refuse : Act A).on g t = none := rfl
theorem Act.on_bind {A B : Type} (a : Act A) (k : A → Act B) (g t) :
    (a >>= k).on g t = (a.on g t).bind fun x => (k x.1).on g x.2 := by
  show ((a t).bind _).on g = _
  rw [Calls.on_bind, Act.on]
  cases (a t).on g <;> rfl
theorem on_need (p : Prop) (g t) : (need p).on g t = if p then some ((), t) else none := by
  unfold need; split <;> rfl

namespace Ref

noncomputable def ground {C : Type} (gv : ℕ) (d : Decode C) : Act C := do
  let x ← draws gv (Decode.word.pair d)
  need (passes gv x.1)
  pure x.2

noncomputable def round {M : Type} (d : Decode M) (deg : ℕ) : Act (M × E2) := do
  let m ← recv d
  let r ← ground (powG deg) (Decode.elem e2)
  pure (m, r)

noncomputable def points : Act (Fin 5 → E2 × E2) := do
  let pt ← draws 0 (Decode.points e2 5)
  need (Distinct pt)
  pure pt

noncomputable def cubic (claim : E2) : Act (E2 × E2) := do
  let (c, r) ← round (three e2) 3
  pure (c.1 + r * (claim + (r + 1) * (c.2.1 + (r + 1) * c.2.2)), r)

noncomputable def eqRound (n : ℕ) (o claim : E2) : Act (E2 × E2) := do
  let (h, r) ← round (reads e2 n) n
  pure (claim + o * ∑ i, h i + ∑ i : Fin n, r ^ (i.1 + 1) * h i, r)

noncomputable def close (w : Fin 5 → E2) (claim : E2) : Act (E2 × E2) := do
  let (B, η) ← round (reads e2 5) 5
  pure (claim + ∑ x, w x * (B x + B (x + 2) + B (x + 1) * B (x + 2)) + ∑ x : Fin 5, η ^ (x.1 + 1) * B x, η)

noncomputable def column (claim : E2) : Act (E2 × E2) := do
  let (c, r) ← round (two e2) 2
  pure (c.1 + r * (claim + c.2 + r * c.2), r)

noncomputable def rounds (rnd : ℕ → E2 → Act (E2 × E2)) (claim : E2) : ℕ → Act (E2 × (ℕ → E2))
  | 0 => pure (claim, 0)
  | n + 1 => do
    let o ← rounds rnd claim n
    let d ← rnd n o.1
    pure (d.1, Function.update o.2 n d.2)

noncomputable def top (ly : Layout) : Act (Form E2) := do
  let d ← ground (powG (13 + ly.fv)) ((Decode.elem e2).pair (reads e2 (9 + ly.fv)))
  let o ← rounds (fun k => eqRound
    (if (6 ≤ k ∧ k < 9) ∨ (9 + (ly.lu - 3) ≤ k ∧ k < 9 + (ly.lu - 2 + ly.lf)) then 3 else 2) (pt0 d.2 k)) 0 (9 + ly.fv)
  let c ← close (topWeight ly d.1 o.2) o.1
  pure ⟨c.1, c.2, o.2, topCarried ly (topWeight ly d.1 o.2) c.2 o.2⟩

noncomputable def lower (ly : Layout) (i : ℕ) (f : Form E2) : Act (Form E2) := do
  let o ← rounds (fun k => if k < 9 then cubic else eqRound 2 (f.r k)) f.claim (9 + ly.fv)
  let c ← close (lowWeight f o.2) o.1
  let kf := pl o.2 0 * shifted f (fun z => eqv 6 o.2 z) 0
  pure ⟨c.1, c.2, o.2, (f.car.map fun e => (e.1, e.2.1, e.2.2 * kf)) ++
    constants i (lowWeight f o.2 0 * pl o.2 0)⟩

noncomputable def lincheck (ly : Layout) (f : Form E2) : Act ((ℕ → E2) × (Fin 64 → E2)) := do
  let o ← rounds (fun _ => column) (f.claim + known ly f) (6 + ly.lf)
  let s ← recv (list e2 64)
  need (lastSum ly f o.2 s = o.1)
  pure (fun i => if i < ly.lu then onU ly f.r i else if i < ly.lu + 6 + ly.lf then o.2 (i - ly.lu) else 0, s)

noncomputable def step3 (ly : Layout) : Act ((ℕ → E2) × (Fin 64 → E2)) := do
  let f ← top ly
  let f ← [4, 3, 2, 1, 0].foldlM (fun f i => lower ly i f) f
  lincheck ly f

noncomputable def rowRounds (τ : ℕ → E2) : ℕ → E2 × (ℕ → E2) → Act (E2 × (ℕ → E2))
  | 0, st => pure st
  | k + 1, st =>
    if 5 ≤ k then do
      let (c, r) ← round (two e2) 3
      rowRounds τ k (st.1 + r * (r + 1) * c.2 + (r + τ k) * c.1, Function.update st.2 k r)
    else do
      let (c, r) ← round (three e2) 4
      rowRounds τ k (c.1 + r * (st.1 + c.2.1 + c.2.2) + r ^ 2 * c.2.1 + r ^ 3 * c.2.2, Function.update st.2 k r)

noncomputable def steps456 (S : Sys K E2 E4) (rp : ℕ → E2) (s : Fin 64 → E2) : Act (E2 × ((ℕ → E2) → E2)) := do
  let d ← ground (powG (S.ly.m + 7)) (reads e2 (S.ly.m + 7))
  let δ := pt0 d
  let τ := drop 6 δ
  let st ← rowRounds τ S.ly.m (0, τ)
  let v ← recv ((WordReading.map quad e4).pair ((WordReading.map quad e4).pair (WordReading.map quad e4)))
  need (wl τ st.2 * S.lam (τ S.ly.m) (v.1 * v.2.1 + v.2.2) = st.1)
  let d' ← ground S.gm (reads e2 (S.ly.sl + 5))
  let rs := pt0 d'
  let ts := drop 3 rs
  pure (S.switchClaim δ s + ts S.ly.sl * S.rowClaim rs (rs 2) v + ts (S.ly.sl + 1) * S.stClaim ts,
    S.om0 δ rp st.2 rs (rs 2) ts (ts S.ly.sl) (ts (S.ly.sl + 1)))

noncomputable def folds : ℕ → St E2 5 → Act (St E2 5)
  | 0, st => do
    let m ← recv (four e2)
    let d ← ground (powG 4) ((Decode.elem e2).pair (Decode.elem e2))
    need (d.1 ≠ 1)
    pure (st.fold 0 m d.1 d.2 st.pt)
  | c + 1, st => do
    let m ← recv (four e2)
    let d ← ground (powG 4) (((Decode.elem e2).pair (Decode.elem e2)).pair (Decode.points e2 5))
    need (d.1.1 ≠ 1 ∧ Distinct d.2)
    let hv ← recv (Decode.points e2 5)
    let η ← ground (powG 1) (Decode.pi 5 (Decode.elem e2))
    folds c (St.merge { st.fold (c + 1) m d.1.1 d.1.2 d.2 with hv := hv } η)

noncomputable def final (om0 : (ℕ → E2) → E2) (n : ℕ) (G : ℕ → E2) : ℕ → St E2 5 → Act Unit
  | 0, st =>
    let p := fun b => st.ro.getD b 0
    need ((om0 p + (st.out.map fun e => e.2.1 * ∏ b ∈ range e.1, (1 + p b + p b * sb e.2.2 b)).sum) *
      ∑ j ∈ range (2 ^ n), eqv n p j * G j = st.claim)
  | i + 1, st => do
    let (m, r) ← round (two e2) 2
    final om0 n G i { st with claim := m.1 + r * (st.claim + m.2 + r * m.2), ro := r :: st.ro }

end Ref

end Aggregate.Reader
