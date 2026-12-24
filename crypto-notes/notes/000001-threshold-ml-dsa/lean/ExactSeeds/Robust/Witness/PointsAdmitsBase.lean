import ExactSeeds.Robust.Witness.PointsBase
import RobustTools.Proof.VeilsSpan
/-! # Tools for the controls on answers

A holder answers on a summary with its point on the form plus its point on the veil. This file gives these points, what admitted forms have in
common, and the game with other tests in place of the two that guard an answer. -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Controls
open Classical Finset Function Common Engine Proof
open SeedEngine (Points Sets)
open SeedEngine.Points (Shares)
open RobustTools (Affine Lies veil holding only)
open Shares (Rg Seat Place Product Wire)
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule}

/-! ## Answers -/

section Answers
variable (d : Dealt G) (t : G.Streams) (y : G.Summary) (sm : G.Dg)
/-- The point of `l` on the form of the summary. -/
def formPoint (l : G.H) (c : Rg) : G.K c := y.Δ c (d.own t l, cells t l c)
/-- The point of `l` on the veil of the prover `j`. -/
def veilPoint (j : G.H) (sm : G.Dg) (l : G.H) (c : Rg) : G.K c := veil (G.ptsK c) ((G.slotsK c).a 0) j (t.veil j sm c) l
/-- The answer of `l` on the summary, under the digest `sm`. -/
def answerOf (l : G.H) (c : Rg) : G.K c := formPoint d t y l c + veilPoint t y.j sm l c
/-- This is what the honest holders answer. -/
theorem answers_eq {Q : Type} {R : Q → Type} (cap oracle hash a s hid) (m : G.Mem ρ) (l x) :
    (parties (Q := Q) (R := R) ρ cap oracle hash a s hid).answers m l y sm x =
      pure (answerOf ⟨Shares.Wire.value a.2 s x.1.values, m.named⟩ (hid.mix m.streams) y sm l, x) := rfl
end Answers
/-- The summary of `j` with the form `F` on stores in the ring `c`, and zero in the other rings. -/
def onStore (j : G.H) (st : G.Dg) (c : Rg) (F : G.Store → G.K c) : G.Summary := ⟨j, st, Pi.single c fun v => F v.1⟩
theorem onStore_at (j st c) (F : G.Store → G.K c) (v) : (onStore j st c F).Δ c v = F v.1 := by simp only [onStore, Pi.single_eq_same]
theorem admits_onStore {m : G.Mem ρ} (j st) {c} {F : G.Store → G.K c} (h : F ∈ G.forms m.Out m.shown c) : m.Admits (onStore j st c F) := by
  intro c'
  by_cases e : c' = c
  · subst e
    exact ⟨F, h, 0, fun u v => by simp [onStore_at]⟩
  · exact ⟨0, zero_mem _, 0, fun u v => by simp [onStore, Pi.single_eq_of_ne e]⟩
/-- The form that reads one wire in one slot. -/
def reads (c : Rg) (w : Wire c) (s : G.Sl) (h : G.Store) : G.K c := G.emb c (h.wire c w s)
theorem reads_mem {ok ok'} {c : Rg} {w : Wire c} (h : ok c w) (s : G.Sl) : reads c w s ∈ G.forms ok ok' c :=
  Submodule.subset_span (Reads.wire w s h)
/-- The value at `p_l` of the polynomial with zeros on `C⁺` and the value 1 at the slot `s`. -/
def rise (c : Rg) (s : G.Sl) (l : G.H) : G.K c := (G.ptsK c).phi ((G.slotsK c).a s) G.plus.1 ((G.ptsK c).x l)
theorem rise_ne (c : Rg) (s : G.Sl) {l : G.H} (h : l ∉ G.plus.1) : rise c s l ≠ 0 := (Points.isUnit_phi ((G.slotsK c).slot s) h).ne_zero
/-- Points of degree `f` with zeros on `C⁺` are multiples of it. -/
theorem eq_rise {c : Rg} {s : G.Sl} {y : G.H → G.K c} {v} (h : Sh (G.ptsK c) ((G.slotsK c).a s) Γ.f y v) (z : ∀ l ∈ G.plus.1, y l = 0) (l) :
    y l = v * rise c s l :=
  ((h.mono G.plus.2.ge).eq_fill ((G.slotsK c).slot s) (Set.subset_univ _) trivial).trans (by
    rw [Points.fill, sum_eq_zero fun i hi => by rw [z i hi, zero_mul], add_zero, rise])
theorem shares_reads (d : Dealt G) (t c w s) : Sh (G.ptsK c) ((G.slotsK c).a s) Γ.f (fun l => reads c w s (d.own t l))
    (G.emb c (G.up c (d.val c w))) := Sh.emb (shares_wires d.val d.named c w s)
/-- If the named points on a wire are zero, each point is the value times a known factor. -/
theorem reads_rise (d : Dealt G) (t) {c w s} (z : ∀ l ∈ G.plus.1, d.named l c w s = 0) (l) :
    reads c w s (d.own t l) = G.emb c (G.up c (d.val c w)) * rise c s l :=
  eq_rise (shares_reads d t c w s) (fun i hi => by
    rw [reads, show (d.own t i).wire = d.named i from wires_mem _ _ hi, z i hi, map_zero]) l
/-- If `f` holders are corrupt, the veil of an honest prover has no hidden piece, and that of a corrupt prover has one. -/
theorem veil_full (full : G.corrupt = G.plus.1) (hid known : G.Streams) (j sm l c) : veilPoint (hid.mix known) j sm l c =
    veilPoint known j sm l c + (if j ∈ G.corrupt then hid.veil j sm c G.plus - known.veil j sm c G.plus else 0) * rise c 0 l := by
  simp only [veilPoint, RobustTools.Proof.Veil.veil_eq]
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single_of_mem G.plus (mem_univ _) fun U _ n => ?_]
  · simp only [Streams.mix, full, subset_rfl, if_true, rise]
    split_ifs <;> ring
  · have : ¬ G.corrupt ⊆ U.1 := fun s => n (Subtype.ext (eq_of_subset_of_card_le (full ▸ s) (by rw [U.2, G.plus.2])).symm)
    refine sub_eq_zero.2 ?_
    simp only [Streams.mix, if_neg this]
    congr
/-- The streams with all pieces zero. -/
def quiet : G.Streams := ⟨0, 0, 0, 0, 0, 0⟩
theorem veil_quiet (j sm l c) : veilPoint (quiet : G.Streams) j sm l c = 0 := RobustTools.Proof.Veil.veil_zero l

/-! ## Admitted forms -/

section Forms
variable {ok : (c : Rg) → Wire c → Prop} {ok' : G.Dg → Prop} {c : Rg} {F : G.Store → G.K c} (h : F ∈ G.forms ok ok' c)
include h
/-- A form of degree one reads admitted wires of its own ring only. -/
theorem forms_read (u : G.Store) {x x' : G.Wires} (e : ∀ w, ok c w → x c w = x' c w) : F { u with wire := x } = F { u with wire := x' } := by
  induction h using Submodule.span_induction with
  | mem F h => cases h with
    | wire w s k => exact congrArg (fun z => G.emb c (z s)) (e w k)
    | _ => rfl
  | zero => rfl
  | add F F' _ _ a b => exact congrArg₂ (· + ·) a b
  | smul k F _ a => exact congrArg (k • ·) a
/-- It is additive in the wires, up to its value at zero. -/
theorem forms_add (u : G.Store) (x x' : G.Wires) :
    F { u with wire := x + x' } + F { u with wire := 0 } = F { u with wire := x } + F { u with wire := x' } := by
  induction h using Submodule.span_induction with
  | mem F h => cases h with
    | wire w s k => simp
    | _ => rfl
  | zero => rfl
  | add F F' _ _ a b => simp only [Pi.add_apply]; linear_combination a + b
  | smul k F _ a => simp only [Pi.smul_apply, smul_eq_mul]; linear_combination k * a
end Forms
/-- An admitted summary on stores differs from a form of degree one by nothing. -/
theorem mem_of_admits {m : G.Mem ρ} {j st c} {F : G.Store → G.K c} (h : m.Admits (onStore j st c F)) : F ∈ G.forms m.Out m.shown c := by
  obtain ⟨a, ha, l, e⟩ := h c
  exact (funext fun u => by simpa [onStore_at] using e u 0 : F = a) ▸ ha

/-! ## The game with other tests on answers -/

/-- The test on the signature. -/
def Signed (m : G.Mem ρ) (y : G.Summary) (sm : G.Dg) : Prop := y.j ∈ G.corrupt ∨ m.signed y.j sm
section Loose
variable (adm : G.Mem ρ → G.Summary → Prop) (sig : G.Mem ρ → G.Summary → G.Dg → Prop)
/-- The order of acts, where `adm` stands for the test on the form of a summary and `sig` for that on its signature. -/
def loose {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (oracle : (z : G.Hash) → Prog Q R z.Ans)
    (hash : Bytes → Prog Q R Out) (pk : Online.Key) (side : G.Side ρ Q R τ) :
    (x : (Q₀ ⊕ G.Hash) ⊕ G.Ask ρ) → G.Mem ρ × τ → Prog Q R (Two (Two R₀ Hash.Ans) (fun _ => G.Answer ρ) x × G.Mem ρ × τ)
  | .inr (.answer l y), (m, x) => if m.known ≠ none ∧ l ∉ G.corrupt ∧ adm m y then do
      let sm : G.Dg ← oracle (.summary y)
      if sig m y sm then (fun z => (.value z.1, m, z.2)) <$> side.answers m l y sm x else pure (.refused, m, x)
    else pure (.refused, m, x)
  | z, s => front up oracle hash pk side z s
variable (W : World) (cap : ℕ) (a : Rho × Mat) (s : Pair)
/-- These acts over the honest holders, with the hidden streams `hid`. -/
def looseActs (hid : G.Streams) :=
  let up (y : W.Q) := call (R := Two W.R (Hash.Ans (G := G))) (Sum.inl y)
  let oracle (z : G.Hash) := call (R := Two W.R Hash.Ans) (Sum.inr z)
  let hash (x : Bytes) := (W.hash x).via up
  loose adm sig up oracle hash (a, image a.2 s) (parties ρ cap oracle hash a s hid)
/-- A program against the holders on points, with these tests. -/
def onLoose {α : Type} (B : G.Caller ρ W α) : W.Prog (Ends ρ α) := do
  let hid ← sample (unif G.Streams)
  aside G.uniform ((fun y => (y.1, y.2.2.1.signed, y.2.2.1.given, y.2.2.1.values)) <$>
    B.serve (looseActs adm sig W cap a s hid) (Mem.start G ρ, State.start (Held.empty ρ), .start _))
end Loose
/-- With the two tests of the parties these are the acts of the statement. -/
theorem loose_standard {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (oracle hash pk)
    (side : G.Side ρ Q R τ) : loose Mem.Admits Signed up oracle hash pk side = front up oracle hash pk side := by
  funext x ⟨m, y⟩
  rcases x with x | x
  · rfl
  · cases x
    case answer => simp only [loose, front, Signed]; congr! <;> congr
    all_goals rfl
/-- With them it is the game of the statement. -/
theorem onLoose_standard (W : World) (cap a s) {α : Type} (B : G.Caller ρ W α) :
    onLoose Mem.Admits Signed W cap a s B = G.onPoints ρ W cap a s B := by
  simp only [onLoose, looseActs, loose_standard]; rfl

section Steps
variable {adm : G.Mem ρ → G.Summary → Prop} {sig : G.Mem ρ → G.Summary → G.Dg → Prop} (W : World) (cap : ℕ) (a : Rho × Mat) (s : Pair)
/-- One ask. -/
def asks (y : G.Ask ρ) : G.Caller ρ W (G.Answer ρ) := call (R := Two (Two W.R Hash.Ans) fun _ => G.Answer ρ) (Sum.inr y)
/-- The value of an answer in one ring. -/
def valueOf (c : Rg) : G.Answer ρ → Option (G.K c) | .value z => some (z c) | _ => none
variable (ρ) in
/-- The memory after all known streams and all points on the key are named as zero. -/
def zeroed : G.Mem ρ := { (Mem.start G ρ).name none 0 with known := some quiet }
theorem zeroed_named : (zeroed ρ : G.Mem ρ).named = 0 := by
  funext l c w; exact ite_self _
theorem onLoose_leaves {α : Type} {B : G.Caller ρ W α} {P : α → Prop} (h : ∀ hid, Goes (looseActs adm sig W cap a s hid) (keeps G.uniform)
    (fun r => P r.1.1 ∧ r.1.2.2.1.signed = []) B (Mem.start G ρ, State.start (Held.empty ρ), .start _) fun _ => none) :
    Leaves (fun r => P r.1 ∧ r.2.1 = []) (onLoose adm sig W cap a s B) := fun hid => by
  simp only [aside, serve_map, Functor.map_map]
  exact leaves_bind (k := fun r => pure _) (h hid) fun _ h => h
theorem loose_fix (hid x) : looseActs adm sig W cap a s hid (.inr (.fix quiet 0)) (Mem.start G ρ, x) = pure (.plain .done, zeroed ρ, x) := by
  simp only [looseActs, loose, front]; exact if_pos rfl
/-- An answer that passes both tests calls `H'` on the summary. -/
theorem loose_answer (hid) {m : G.Mem ρ} {l y} (x) (k : m.known ≠ none) (hl : l ∉ G.corrupt) (h : adm m y) (h' : ∀ sm, sig m y sm) (T) :
    Leaves (fun r => ∃ sm, r.2 (.summary y) = some sm ∧ (∀ v, T (.summary y) = some v → sm = v) ∧
      r.1 = (.value (answerOf ⟨Shares.Wire.value a.2 s x.1.values, m.named⟩ (hid.mix m.streams) y sm l), m, x))
    ((looseActs adm sig W cap a s hid (.inr (.answer l y)) (m, x)).serve (keeps G.uniform) T) := by
  simp only [looseActs, loose]
  rw [if_pos ⟨k, hl, h⟩]
  simp only [if_pos (h' _), answers_eq, map_pure, serve_seq, serve_call, keeps]
  split
  · rename_i v e
    exact ⟨v, e, fun _ e' => Option.some.inj (e.symm.trans e'), rfl⟩
  · rename_i e
    exact fun v => ⟨v, (update_self (Hash.summary y) (some v) T :), fun _ e' => (by cases e.symm.trans e'), rfl⟩
/-- An answer that fails a test is refused. -/
theorem loose_refuses (hid) {m : G.Mem ρ} {l y} (x) (h : ¬ adm m y ∨ ∀ sm, ¬ sig m y sm) :
    Leaves (· = (.refused, m, x)) (looseActs adm sig W cap a s hid (.inr (.answer l y)) (m, x)) := by
  simp only [looseActs, loose]
  split_ifs with k
  · simp only [if_neg (h.resolve_left (not_not.2 k.2.2) _)]
    exact fun _ => rfl
  · rfl
end Steps
end ExactSeeds.Robust.Witness.Controls
