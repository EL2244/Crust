import Refine.Flat.Proof.Game.Shown
import Refine.Flat.Proof.Game.Mean
import Refine.Flat203.Proof.Game.Cells
import Refine.Flat203.Statement.Held
import Refine.Flat203.Proof.Model.Check
import Refine.Flat203.Proof.Model.Length
import Refine.Flat.Proof.Witness.Run
import Refine.Flat.Proof.Witness.Sample
import Aggregate.Flat3.Main
import Aggregate.Half.Main
/-! # Valid signatures give an object that the code accepts, at 203 bits -/
noncomputable section
namespace Refine.Flat203.Witness
open Aeneas Aeneas.Std Result Classical Common Finset _root_.Aggregate Aggregate.Iop Aggregate.Iop.Compile Refine.Flat Refine.Flat.Witness
open aggregate_flat_verify_203
open Refine.Aggregate (bytes slice)
open Aggregate.Reader (wordsOf)
open Aggregate.Flat3 (Val Srt Tx)
open Aggregate.Flat (Addr addr digestWords Table)
open Aggregate.Flat.Ring (Stream)
attribute [local irreducible] Accepts

theorem noDraw_of {C V α : Type} : ∀ p : Prog C (fun _ => V) α, Plain p → NoDraw p
  | .ret _, _ => trivial
  | .draw _ _, n => n
  | .ask _ k, n => fun v => noDraw_of (k v) (n v)
theorem most_le : (∀ z ∈ Flat3.systems, mostWords z.2 ⟨z.2.n, 13, z.2.lo, 0, 1⟩ 0 ≤ 2 ^ 20 ∧ z.2.lo ≤ z.2.n) ∧
    ∀ z ∈ Half.systems, mostWords z.2 ⟨z.2.n, 10, z.2.lo, 3, 7⟩ (z.2.n + 16) ≤ 2 ^ 20 ∧ z.2.lo ≤ z.2.n := by
  decide +kernel

theorem whole_noDraw (T : Table) (x π) : NoDraw (Flat3.system.verify (T, x) π) :=
  named_noDraw Flat3.core (·.2.hashes) Flat3.cv (x := (T, x)) (π := π) fun u => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (Flat3.lookup_three x)
    show NoDraw (Flat3.verify T x π u)
    unfold Flat3.verify
    rw [hy, Option.elim_some]
    split
    exacts [noDraw_map _ _ (noDraw_of _ (plain_run _ _ _)), trivial]
theorem whole_short (T : Table) {x : Aggregate.Flat.Shown} (hx : x.Sized) {G : In → Val} {π : List Word}
    (h : Accepts G (Flat3.system.verify (T, x) π)) : π.length ≤ 2 ^ 20 := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (Flat3.lookup_three x)
  obtain ⟨u, κ, G', e⟩ := named_rest Flat3.core (·.2.hashes) Flat3.cv (x := (T, x)) (π := π) (G := G) h
  dsimp only [Flat3.verify] at e
  rw [hy, Option.elim_some] at e
  split at e
  · have hm := Flat3.mem_of_lookup hy
    exact (run_length _ hm ⟨Flat3.digest_ok hx hy _ _ _, rfl, (most_le.1 _ hm).2, Flat3.slots_eq hm _ _ _ _⟩
      ((leaves_iff _ _ (plain_run _ _ _)).1 e)).trans (most_le.1 _ hm).1
  · exact e.elim
theorem whole_honest (T : Table) {x : Aggregate.Flat.Claim} {sig} (hx : x.Sized) (hs : x.Signs sig)
    (inj : Set.InjOn (fun i => addr (x.key i)) x.signers) : ∃ ct : List Word,
      ct.length = digestWords (Aggregate.Flat.Shown.rounded ⟨x, []⟩) ∧ Hashed.Completes Flat3.system (T, ⟨x, ct⟩) (2 ^ 30) (1 / 2 ^ 43) := by
  obtain ⟨z, hz⟩ := Flat3.onHash.1 x sig hx hs
  obtain ⟨⟨ct, hc⟩, h⟩ := Flat3.onHash.2 T x sig z hx hs hz
  exact ⟨ct, hc.1, h ct hc inj⟩

theorem half_congr (T : Table) (x : Aggregate.Flat.Shown) {w w' : ℕ → Bytes} (h : ∀ i ∈ x.signers, w i = w' i) (π) :
    Half.system.verify (T, ⟨x, w⟩) π = Half.system.verify (T, ⟨x, w'⟩) π := by
  have i (j) (hj : j < #x.signers) : w (x.index j) = w' (x.index j) := h _ (Aggregate.Flat.index_nth hj).2
  have k : Half.Shown.known ⟨x, w⟩ = Half.Shown.known ⟨x, w'⟩ := funext fun id => by
    simp only [Half.Shown.known, Half.Shown.tilde, Half.Shown.rep]
    rw [List.flatMap_congr (l := List.range #x.signers) (f := fun j => wordsOf (Half.Shake.X.h (_ ++ w (x.index j)) 48) ++ wordsOf (w (x.index j)))
      fun j hj => by rw [i j (List.mem_range.1 hj)]]
  have v : Half.verify T ⟨x, w⟩ π = Half.verify T ⟨x, w'⟩ π := funext fun id => by
    unfold Half.verify
    refine congrArg _ (funext fun y => ?_)
    have d : Half.dataOf y T #x.signers (fun j => x.key (x.index j)) (fun j => Half.Shown.tilde ⟨x, w⟩ (x.index j))
        (fun j => w (x.index j)) x.ct = Half.dataOf y T #x.signers (fun j => x.key (x.index j))
        (fun j => Half.Shown.tilde ⟨x, w'⟩ (x.index j)) (fun j => w' (x.index j)) x.ct := by
      refine congrArg₂ (Half.Data.mk _) (funext₂ fun j u => ?_) (funext fun j => ?_) <;> split_ifs with hj
      exacts [by simp only [Half.Shown.tilde, Half.Shown.rep, i j hj], rfl, congrArg _ (i j hj), rfl]
    refine if_congr (and_congr_right' (and_congr_right' (and_congr_right' (forall₂_congr fun a ha => ?_)))) ?_ rfl
    · simp only [Half.Shown.tilde, Half.Shown.rep, h a ha]
    · dsimp only; rw [d, k]; rfl
  exact congrArg₂ (fun (kn : Val → List Word) (vf : Val → Flat3.Calls Prop) =>
    Prog.ask ((none, .keys (none, x.hashes)) : In) fun n => Prog.ask ((none, .keys (some (Flat3.cv n), x.words)) : In) fun u =>
    Prog.ask ((none, .round (Half.Shown.byte ⟨x, w⟩) 0 0 (Aggregate.Reader.cut (kn u))) : In) fun z =>
      ((vf u).via fun c => call (R := fun _ => Val) (Outer.nameCell (Flat3.cv n) c)).via
        fun c => call (R := fun _ => Val) (Outer.keyCell (Flat3.cv z) c)) k v

theorem half_lookup (x : Half.Shown) : ∃ y, Half.systems.lookup x.byte.val = some y := Option.isSome_iff_exists.1 (by
  unfold Half.Shown.byte Flat3.byte; split_ifs <;> decide +kernel)
theorem half_noDraw (T : Table) (x π) : NoDraw (Half.system.verify (T, x) π) :=
  named_noDraw Half.core (·.2.hashes) Flat3.cv (x := (T, x)) (π := π) fun u => by
    obtain ⟨y, hy⟩ := half_lookup x
    show NoDraw (Half.verify T x π u)
    unfold Half.verify
    rw [hy, Option.elim_some]
    split
    exacts [noDraw_map _ _ (noDraw_of _ (plain_half _ _ _)), trivial]
theorem half_short (T : Table) {x : Half.Shown} (hx : x.Sized) {G : In → Val} {π : List Word}
    (h : Accepts G (Half.system.verify (T, x) π)) : π.length ≤ 2 ^ 20 := by
  obtain ⟨y, hy⟩ := half_lookup x
  obtain ⟨u, κ, G', e⟩ := named_rest Half.core (·.2.hashes) Flat3.cv (x := (T, x)) (π := π) (G := G) h
  dsimp only [Half.verify] at e
  rw [hy, Option.elim_some] at e
  split at e
  · have hm := Half.mem_of_lookup hy
    exact (half_length _ hm ⟨Half.data_ok hx hy _ _ _ _, rfl, (most_le.2 _ hm).2, Half.slots_eq hm _ _ _ _ _⟩ rfl
      ((leaves_iff _ _ (plain_half _ _ _)).1 e)).trans (most_le.2 _ hm).1
  · exact e.elim
theorem half_honest (T : Table) {x : Aggregate.Flat.Claim} {w₁ : ℕ → Bytes} {v : ℕ → Fin 5 → Fin 256 → ℤ} (hx : x.Sized)
    (hs : ∀ i ∈ x.signers, Half.Relaxed (x.key i) (x.message i) (w₁ i) (v i))
    (inj : Set.InjOn (fun i => addr (x.key i)) x.signers) : ∃ ct : List Word,
      ct.length = digestWords (Aggregate.Flat.Shown.rounded ⟨x, []⟩) ∧
      Hashed.Completes Half.system (T, ⟨⟨x, ct⟩, w₁⟩) (2 ^ 30) (1 / 2 ^ 43) := by
  obtain ⟨⟨z, hz⟩, h⟩ := Half.complete.2 T x w₁ v ⟨hx, hs⟩
  obtain ⟨⟨ct, hc⟩, -⟩ := h z hz
  exact ⟨ct, hc.1, Half.onHash T x w₁ v z ct hx inj hs hz hc⟩

theorem flat_part {f : ℕ → Bytes} : ∀ {n : ℕ}, (∀ j < n, (f j).length = 768) →
    ((List.range n).flatMap f).length = 768 * n ∧ ∀ j < n, ∀ t, (((List.range n).flatMap f ++ t).drop (768 * j)).take 768 = f j
  | 0, _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, h => by
    obtain ⟨a, b⟩ := flat_part (f := f) (n := n) fun j hj => h j (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by rw [List.length_append, a, h n (by omega)]; omega, fun j hj t => ?_⟩
    rw [List.append_assoc]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    exacts [b j hj _, by rw [List.drop_left' a, List.take_left' (h j hj)]]

variable (c : Refined) (list : Slice (Array U8 1952#usize)) (m : statement.held.Messages) (s : Finset ℕ)
  {keys : List Bytes} (e : (list.val.map fun k => bytes k.val) = keys) (hk : Holdable keys) (hn : ∀ n ∈ countOf m, n = keys.length)
  (h0 : s.Nonempty) (hs : s ⊆ range keys.length) (T : Addr → Stream) (hp : Placed T keys s)
include c e hk hn h0 hs hp

theorem whole_code {ct : List Word} (lc : ct.length = digestWords (Aggregate.Flat.Shown.rounded ⟨⟨keys, s, textOf m, false⟩, []⟩))
    (G : In → Val) (r) (π : List Word)
    (h : Accepts G (Flat3.system.verify (Streams.matrices Aggregate.Flat.Ring.source T, ⟨⟨keys, s, textOf m, false⟩, ct⟩) π)) :
    code .Whole (cells.withStreams.patch (both G T) r) ⟨list, m, slice (objectOf keys.length s [] (ct ++ π))⟩ =
      ok (some ((s.sort (· ≤ ·)).map fun i => (keys.getD i [], textOf m i))) := by
  have l := whole_short _ (x := ⟨⟨keys, s, textOf m, false⟩, ct⟩) (sized hk h0 hs _ _) h
  have hc : ([] : Bytes).length = 8 * 0 := rfl
  have := hk.2.1
  have : ct.length ≤ 5248 := by rw [lc, digestWords]; split <;> omega
  have b := Refine.Flat.bytes_slice (b := objectOf keys.length s [] (ct ++ π)) (by
    rw [object_length hc, mapWords, List.length_append]; omega)
  let y : Play := ⟨list, m, slice (objectOf keys.length s [] (ct ++ π))⟩
  have k : y.keys = keys := (if_pos (by have := hk.2.1; rw [← e] at this; simpa using this)).trans e
  refine (c .Whole _ G T (apart.2 _ _) y).trans ?_
  simp only [Passed, wholeOf, shownAt, k, y, b, signers_object hc hs, body_object hc, Refine.Aggregate.Lists.wordsOf_nil,
    List.nil_append, List.drop_zero, ← lc, List.take_left', List.drop_left']
  rw [if_pos ⟨hk, verdict_of hc hs h0 hn hp h⟩]

theorem half_code {w₁ : ℕ → Bytes} (hw₁ : ∀ i ∈ s, (w₁ i).length = 768) {ct : List Word}
    (lc : ct.length = digestWords (Aggregate.Flat.Shown.rounded ⟨⟨keys, s, textOf m, false⟩, []⟩)) : ∃ w : Bytes,
    ∀ (G : In → Val) r (π : List Word),
      Accepts G (Half.system.verify (Streams.matrices Aggregate.Flat.Ring.source T, ⟨⟨⟨keys, s, textOf m, false⟩, ct⟩, w₁⟩) π) →
      code .Half (cells.withStreams.patch (both G T) r) ⟨list, m, slice (objectOf keys.length s w (ct ++ π))⟩ =
        ok (some ((s.sort (· ≤ ·)).map fun i => (keys.getD i [], textOf m i))) := by
  let x : Aggregate.Flat.Claim := ⟨keys, s, textOf m, false⟩
  obtain ⟨f1, f2⟩ := flat_part (f := fun j => w₁ (x.index j)) (n := #s) fun j hj => hw₁ _ (Aggregate.Flat.index_nth (x := x) hj).2
  generalize hw : (List.range #s).flatMap (fun j => w₁ (x.index j)) = w at f1 f2
  refine ⟨w, fun G r π h => ?_⟩
  have l := half_short _ (x := ⟨⟨x, ct⟩, w₁⟩) (sized hk h0 hs _ _) h
  have hc : w.length = 8 * (96 * #s) := by omega
  have := hk.2.1
  have : #s ≤ keys.length := (card_le_card hs).trans_eq (card_range _)
  have : ct.length ≤ 5248 := by rw [lc, digestWords]; split <;> omega
  have b := Refine.Flat.bytes_slice (b := objectOf keys.length s w (ct ++ π)) (by
    rw [object_length hc, mapWords, List.length_append]; omega)
  let y : Play := ⟨list, m, slice (objectOf keys.length s w (ct ++ π))⟩
  have k : y.keys = keys := (if_pos (by have := hk.2.1; rw [← e] at this; simpa using this)).trans e
  refine (c .Half _ G T (apart.2 _ _) y).trans ?_
  simp only [Passed, halfOf, shownAt, k, y, b, signers_object hc hs, body_object hc,
    List.drop_left' (Refine.Aggregate.Lists.bytesOf_wordsOf _ _ hc).2]
  rw [← lc, List.take_left' rfl, List.drop_left' rfl]
  refine congrArg ok (if_pos ⟨hk, verdict_of hc hs h0 hn hp
    ((congrArg (Accepts G) (half_congr _ ⟨x, ct⟩ (fun i hi => ?_) π)).mpr h)⟩)
  obtain ⟨hj, ej⟩ := index_rank (x := x) hi
  rw [objectOf, ← List.drop_drop, List.drop_left' (by simp [bitmap_length])]
  exact (f2 _ hj _).trans (congrArg w₁ ej)

theorem whole_complete (r) {sig} (hsig : Aggregate.Flat.Claim.Signs ⟨keys, s, textOf m, false⟩ sig) : ∃ (G : In → Val) (o : _),
    code .Whole (cells.withStreams.patch (both G T) r) ⟨list, m, o⟩ =
      ok (some ((s.sort (· ≤ ·)).map fun i => (keys.getD i [], textOf m i))) := by
  obtain ⟨ct, lc, h⟩ := whole_honest (Streams.matrices Aggregate.Flat.Ring.source T) (sized hk h0 hs _ _) hsig hp.1
  obtain ⟨G, π, h⟩ := accepts_of_completes _ h (by norm_num) (whole_noDraw _ _)
  exact ⟨G, _, whole_code c list m s e hk hn h0 hs T hp lc G r π h⟩
theorem whole_completes [Fintype (Slice U8)] [Fintype Refine.Aggregate.Block] {sig}
    (hsig : Aggregate.Flat.Claim.Signs ⟨keys, s, textOf m, false⟩ sig) : SomeProver T (27 * 2 ^ 30) (1 / 2 ^ 43) fun h o =>
      code .Whole h ⟨list, m, o⟩ = ok (some ((s.sort (· ≤ ·)).map fun i => (keys.getD i [], textOf m i))) := by
  obtain ⟨ct, lc, h⟩ := whole_honest (Streams.matrices Aggregate.Flat.Ring.source T) (sized hk h0 hs _ _) hsig hp.1
  exact serves_of cells_inj cells_width (by decide) Flat3.system.finite Flat3.system.inhabited Flat3.system.rel
    Flat3.system.verify Flat3.system.extract h (whole_noDraw _ _) T _ _ (whole_code c list m s e hk hn h0 hs T hp lc)

variable {w₁ : ℕ → Bytes} {v : ℕ → Fin 5 → Fin 256 → ℤ} (hsig : ∀ i ∈ s, Half.Relaxed (keys.getD i []) (textOf m i) (w₁ i) (v i))
include hsig
theorem half_complete (r) : ∃ (G : In → Val) (o : _), code .Half (cells.withStreams.patch (both G T) r) ⟨list, m, o⟩ =
    ok (some ((s.sort (· ≤ ·)).map fun i => (keys.getD i [], textOf m i))) := by
  obtain ⟨ct, lc, h⟩ := half_honest (x := ⟨keys, s, textOf m, false⟩) (Streams.matrices Aggregate.Flat.Ring.source T)
    (sized hk h0 hs _ _) hsig hp.1
  obtain ⟨G, π, h⟩ := accepts_of_completes _ h (by norm_num) (half_noDraw _ _)
  obtain ⟨w, f⟩ := half_code c list m s e hk hn h0 hs T hp (fun i hi => (hsig i hi).2.1) lc
  exact ⟨G, _, f G r π h⟩
theorem half_completes [Fintype (Slice U8)] [Fintype Refine.Aggregate.Block] : SomeProver T (27 * 2 ^ 30) (1 / 2 ^ 43) fun h o =>
    code .Half h ⟨list, m, o⟩ = ok (some ((s.sort (· ≤ ·)).map fun i => (keys.getD i [], textOf m i))) := by
  obtain ⟨ct, lc, h⟩ := half_honest (x := ⟨keys, s, textOf m, false⟩) (Streams.matrices Aggregate.Flat.Ring.source T)
    (sized hk h0 hs _ _) hsig hp.1
  obtain ⟨w, f⟩ := half_code c list m s e hk hn h0 hs T hp (fun i hi => (hsig i hi).2.1) lc
  exact serves_of cells_inj cells_width (by decide) Half.system.finite Half.system.inhabited Half.system.rel
    Half.system.verify Half.system.extract h (half_noDraw _ _) T _ _ f

end Refine.Flat203.Witness
