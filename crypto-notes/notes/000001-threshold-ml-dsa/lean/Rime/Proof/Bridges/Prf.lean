import Common.Hops.Proof.LawPlay
import Common.Hops.Proof.Table
import Common.OracleGames.Proof.Mean
import Common.Tools.Law
import Common.Tools.Mean
import Common.Tools.Prog
import Rime.Statement.Problems
/-! # The advantage against F by uses is the advantage against F as a PRF

The proof counts the advantage of a program that calls F by uses. The statement counts the advantage of the same program
with each use read from its blocks. The two are equal. Under a key both sides compute the same values. A random function
to blocks is a random function to bytes, and no two uses read one byte, so each use gets an independent uniform answer. -/
noncomputable section
namespace Rime
open Classical Function Common

namespace Bridges.Blocks
section Tables
variable {Z X Y β : Type}

theorem fixed_via {V : Z → Type} {V' : X → Type} (g : (x : X) → V' x) (h : (z : Z) → Prog X V' (V z)) (g' : (z : Z) → V z)
    (e : ∀ z, fixed g (h z) = .pure (g' z)) (p : Prog Z V β) : fixed g (p.via h) = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext ih)
  | ask z k ih => exact (Hop.fixed_bind g (h z) _).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem fixed_of_via {V : X → Type} (g : (x : X) → V x) {p : Prog X V β} {b : β}
    (e : (p.via fun x => (pure (g x) : Closed _)) = pure b) : fixed g p = .pure b := by
  rw [← fixed_via (fun _ : Empty => ()) (fun x => (pure (g x) : Closed _)) g (fun _ => rfl) p, e]; rfl

/-- Programs with one distribution under each fixed function have one distribution under a random oracle. -/
theorem lazy_of_fixed {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (T : Tab V) {p p' : Prog Z V β}
    (e : ∀ g, fixed g p = fixed g p') : lazy ν p T = lazy ν p' T := by
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  exact ext_mean fun φ => by simp only [← avg_eq_mean, lazy_eq_integral, e]

/-- Points that the table holds are read with no draw. -/
theorem lazy_each (ν : X → PMF Y) {m : ℕ} (q : Fin m → X) (g : Fin m → Y) (T : Tab fun _ : X => Y)
    (hT : ∀ i, T (q i) = some (g i)) (k : (Fin m → Y) → Prog X (fun _ => Y) β) :
    lazy ν ((each m fun i => call (q i)) >>= k) T = lazy ν (k g) T := by
  induction m with
  | zero => rw [each_zero, pure_bind, Subsingleton.elim g Fin.elim0]
  | succ m ih =>
    simp only [each_succ, LawfulMonad.bind_assoc, pure_bind]
    rw [← Prog.ask_eq, lazy_ask_some _ (hT 0), ih (fun i => q i.succ) (fun i => g i.succ) fun i => hT i.succ]
    exact congrArg (fun v => lazy ν (k v) T) (Fin.cons_self_tail g)
/-- Reads a finite family of points. -/
def readAll {W : Type} [Fintype W] (q : W → X) : Prog X (fun _ => Y) (W → Y) :=
  (fun v w => v (Fintype.equivFin W w)) <$> each (Fintype.card W) fun i => call (q ((Fintype.equivFin W).symm i))
theorem lazy_readAll {W : Type} [Fintype W] (ν : X → PMF Y) (q : W → X) (g : W → Y) (T : Tab fun _ : X => Y)
    (hT : ∀ w, T (q w) = some (g w)) (k : (W → Y) → Prog X (fun _ => Y) β) :
    lazy ν (readAll q >>= k) T = lazy ν (k g) T := by
  rw [readAll, bind_map_left, lazy_each ν _ (fun i => g ((Fintype.equivFin W).symm i)) T fun i => hT _]
  simp only [Equiv.symm_apply_apply]
theorem fixed_readAll {W : Type} [Fintype W] (g : X → Y) (q : W → X) :
    fixed (V := fun _ => Y) g (readAll q) = .pure fun w => g (q w) :=
  fixed_of_via g (by simp only [readAll, via_map, via_each, via_call, each_pure, map_pure, Equiv.symm_apply_apply])

variable {W : Z → Type} {pt : (z : Z) → W z → X}
/-- A table of rows, read as a table on the points that the rows fill. -/
def flat (pt : (z : Z) → W z → X) (T : Tab fun z => W z → Y) : Tab fun _ : X => Y := fun x =>
  if h : ∃ c : (z : Z) × W z, pt c.1 c.2 = x then (T h.choose.1).map (· h.choose.2) else none
theorem flat_at (hpt : Injective fun c : (z : Z) × W z => pt c.1 c.2) (T : Tab fun z => W z → Y) (z : Z) (w : W z) :
    flat pt T (pt z w) = (T z).map (· w) := by
  have h : ∃ c : (z : Z) × W z, pt c.1 c.2 = pt z w := ⟨⟨z, w⟩, rfl⟩
  have e : h.choose = ⟨z, w⟩ := hpt h.choose_spec
  rw [flat, dif_pos h, e]
theorem flat_off (T : Tab fun z => W z → Y) {x : X} (h : ¬ ∃ c : (z : Z) × W z, pt c.1 c.2 = x) : flat pt T x = none :=
  dif_neg h
theorem flat_none : flat (Y := Y) pt (fun _ => none) = fun _ => none := by
  funext x; unfold flat; split <;> rfl

variable [Fintype Y] [Nonempty Y] [∀ z, Fintype (W z)] [∀ z, Fintype (W z → Y)]
/-- A random oracle with uniform rows is a random oracle on the points of the rows, when no two rows share a point. -/
theorem lazy_rows (hpt : Injective fun c : (z : Z) × W z => pt c.1 c.2) (p : Prog Z (fun z => W z → Y) β)
    (T : Tab fun z => W z → Y) :
    lazy (fun _ => unif Y) (p.via fun z => readAll (pt z)) (flat pt T) = lazy (fun z => unif (W z → Y)) p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext fun b => ih b T)
  | ask z k ih =>
    change lazy _ (readAll (pt z) >>= fun r => (k r).via _) _ = _
    cases h : T z with
    | some g => rw [lazy_ask_some k h, lazy_readAll _ _ g _ fun i => by rw [flat_at hpt, h]; rfl, ih]
    | none =>
      rw [lazy_ask_none k h]
      refine (Hop.Moment.fill_all (V := fun _ => Y) (e := pt z) (T := flat pt T) (fun a b c => ?_) (fun _ => rfl)
        (fun i => by rw [flat_at hpt, h]; rfl) (fun g => flat pt (update T z (some g)))
        (fun g i => by rw [flat_at hpt, update_self]; rfl) (fun g x c => ?_) _).symm.trans ?_
      · simpa using hpt (a₁ := ⟨z, a⟩) (a₂ := ⟨z, b⟩) c
      · by_cases hx : ∃ c : (z : Z) × W z, pt c.1 c.2 = x
        · obtain ⟨⟨z', i⟩, rfl⟩ := hx
          rw [flat_at hpt, flat_at hpt, update_of_ne]
          rintro rfl
          exact c i rfl
        · rw [flat_off _ hx, flat_off _ hx]
      · refine congrArg _ (funext fun g => ?_)
        rw [lazy_readAll _ _ g _ fun i => by rw [flat_at hpt, update_self]; rfl, ih]
/-- The same for answers computed from the rows. -/
theorem lazy_answers {A : Z → Type} {ν : (z : Z) → PMF (A z)} (hpt : Injective fun c : (z : Z) × W z => pt c.1 c.2)
    (ans : (z : Z) → (W z → Y) → A z) (hans : ∀ z, (unif (W z → Y)).map (ans z) = ν z) (p : Prog Z A β) :
    lazy (fun _ => unif Y) (p.via fun z => ans z <$> readAll (pt z)) (fun _ => none) = lazy ν p fun _ => none := by
  rw [← Hop.Moment.tables.1 Z Z β A (fun z => W z → Y) ν (fun z => unif (W z → Y)) id ans p injective_id hans,
    ← lazy_rows hpt, flat_none, via_via]
  rfl
end Tables

/-- Names for the bytes that a use reads. -/
abbrev Byte : Use → Type
  | .id .. => Fin 64
  | .sd _ => Fin 48
  | .rnd _ => Fin 32
  | .tag .. => Fin 80
  | .mask .. => Fin 99 × Fin 136
  | .coins _ => Fin 160 × Fin 8
  | .seeds _ => Fin 160 × (Fin 48 ⊕ Fin 48)
  | .nonce _ | .piece _ | .dither _ => Fin 320 × Fin 136
instance (u : Use) : Fintype (Byte u) := by cases u <;> infer_instance
/-- The block of each byte of a use, as a purpose, a counter and a label, and its place in the block. -/
def place : (u : Use) → Byte u → (ℕ × ℕ × Dig) × Fin 136
  | .id c lab, j => ((1, c, lab), .ofNat _ (0 + j.val))
  | .nonce lab, w => ((2, w.1.val, lab), w.2)
  | .mask m lab, w => ((3, 256 * m + w.1.val, lab), w.2)
  | .sd lab, j => ((4, 2, lab), .ofNat _ (0 + j.val))
  | .rnd lab, j => ((4, 3, lab), .ofNat _ (0 + j.val))
  | .coins lab, w => ((5, w.1.val, lab), .ofNat _ (0 + w.2.val))
  | .piece lab, w => ((7, w.1.val, lab), w.2)
  | .seeds lab, w => ((8, w.1.val, lab), .ofNat _ (w.2.elim (0 + ·.val) (48 + ·.val)))
  | .dither lab, w => ((9, w.1.val, lab), w.2)
  | .tag c lab, j => ((4, c, lab), .ofNat _ ((if c = 2 then 48 else if c = 3 then 32 else 0) + j.val))
/-- The answer of a use, from its bytes. -/
def answer : (u : Use) → (Byte u → Fin 256) ≃ u.Ans
  | .id .. | .sd _ | .rnd _ | .tag .. => .refl _
  | .nonce _ | .mask .. | .piece _ | .dither _ | .coins _ => .curry _ _ _
  | .seeds _ => (Equiv.curry _ _ _).trans ((Equiv.refl _).arrowCongr (.sumArrowEquivProdArrow _ _ _))

/-- No two uses read one byte, and no use reads a byte twice. -/
theorem place_injective : Injective fun c : (u : Use) × Byte u => place c.1 c.2 := by
  rintro ⟨u, w⟩ ⟨u', w'⟩ h
  cases u <;> cases u' <;> simp only [place, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at h <;>
    obtain ⟨⟨h₁, h₂, rfl⟩, h₃⟩ := h <;> (try omega)
  case id.id | tag.tag => subst h₂; exact congrArg _ (Fin.ext (by (try split_ifs at h₃) <;> omega))
  case sd.sd | rnd.rnd => exact congrArg _ (Fin.ext (by omega))
  case sd.tag | rnd.tag | tag.sd | tag.rnd => subst h₂; simp only [↓reduceIte, Nat.reduceEqDiff] at h₃; omega
  case nonce.nonce | piece.piece | dither.dither | coins.coins =>
    exact congrArg _ (Prod.ext (Fin.ext h₂) (Fin.ext (by omega)))
  case mask.mask m _ m' =>
    obtain rfl : m = m' := by omega
    exact congrArg _ (Prod.ext (Fin.ext (by omega)) (Fin.ext h₃))
  case seeds.seeds =>
    obtain ⟨i, j | j⟩ := w <;> obtain ⟨i', j' | j'⟩ := w' <;> simp only [Sum.elim_inl, Sum.elim_inr] at h₃ <;>
      first | omega | (obtain rfl : i = i' := Fin.ext h₂; obtain rfl : j = j' := (by omega); rfl)
theorem unif_equiv {A B : Type} {_ : Fintype A} [Nonempty A] {_ : Fintype B} [Nonempty B] (e : A ≃ B) :
    (unif A).map e = unif B := unif_map_equiv e
theorem unif_answer (u : Use) : (unif (Byte u → Fin 256)).map (answer u) = u.law := by
  cases u <;> exact unif_equiv _
/-- A function to bytes, as a keyed function to blocks that ignores its key. -/
def blockOf (g : (ℕ × ℕ × Dig) × Fin 136 → Fin 256) : Prf := fun _ p c lab j => g ((p, c, lab), j)
theorem answer_place (g : (ℕ × ℕ × Dig) × Fin 136 → Fin 256) (K : Key) (u : Use) :
    answer u (fun w => g (place u w)) = (blockOf g).use K u := by
  cases u <;> rfl

/-- Under a key, the blocks of a use give the value of the use. -/
theorem keyed_blocks (F : Prf) (K : Key)
    (h : (x : Empty ⊕ (ℕ × ℕ × Dig)) → Closed (Two (fun _ => Unit) (fun _ => Block) x))
    (hh : ∀ x, h (.inr x) = pure (F K x.1 x.2.1 x.2.2)) (u : Use) : (blocks u).via h = pure (F.use K u) := by
  cases u <;> simp only [blocks, via_each, via_map, via_call, hh, map_pure, each_pure, Prf.use]
/-- Over a random function to blocks, the uses get independent uniform answers. -/
theorem lazy_blocks (D : Prog Use Use.Ans Bool) :
    lazy (fun _ => unif Block) (Hop.raise (D.via blocks)) (fun _ => none) = lazy Use.law D fun _ => none := by
  rw [← lazy_answers place_injective (fun u => answer u) unif_answer D,
    ← lazy_rows (pt := fun (x : ℕ × ℕ × Dig) (j : Fin 136) => (x, j)) (fun a b e => by cases a; cases b; cases e; rfl), flat_none]
  refine lazy_of_fixed _ _ fun g => ?_
  rw [fixed_via g _ _ fun x => fixed_readAll g _, Hop.raise, via_via,
    fixed_via _ _ ((blockOf g).use fun _ => 0) fun u => fixed_of_via _ ((via_via ..).trans (keyed_blocks _ _ _ (fun _ => rfl) u)),
    fixed_via g _ ((blockOf g).use fun _ => 0) fun u => by rw [Hop.fixed_map, fixed_readAll, PMF.pure_map, answer_place]]
theorem map_true (μ : PMF Bool) : μ.map (fun b => b = true) True = μ true := by
  rw [PMF.map_apply, tsum_bool]; simp
end Bridges.Blocks
open Bridges.Blocks

/-- The advantage against F by uses equals the advantage against F as a PRF on blocks. -/
theorem prf_eq (F : Prf) (D : Prog Use Use.Ans Bool) : Rime.prf F D = prfAdv F D := by
  unfold Rime.prf prfAdv Common.prf odds Env.Pr
  congr 3
  · rw [← Env.law_fixed, ← map_true, Env.law_sample_seq, Env.law_sample_seq, PMF.map_bind]
    refine congrArg (fun f => (unif Key).bind f True) (funext fun K => ?_)
    rw [via_map, via_via, Env.law_map, funext (keyed_blocks F K _ fun _ => rfl)]
    rfl
  · rw [Env.closed, Env.law_fixed, Hop.fixed_aside, Hop.raise_map, lazy_map, map_true, lazy_blocks]
end Rime
