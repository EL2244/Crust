import Refine.Flat.Statement
import Refine.Flat.Proof.Game.Cells
import Refine.Flat.Proof.Game.Mean
import Refine.Flat.Proof.Model.Length
import Refine.Flat.Proof.Witness.Run
import Refine.Flat.Proof.Witness.Sample
import Refine.Aggregate.Proof.Calls.Main
import Aggregate.Flat.Main
/-! # Valid signatures give an object that the code accepts, at 142 bits -/
noncomputable section
namespace Refine.Flat.Witness
open Aeneas Aeneas.Std Result Classical Common Finset _root_.Aggregate Aggregate.Iop Aggregate.Reader Refine.Aggregate
open aggregate_flat_verify
open Aggregate.Flat (Addr addr system digestSystem plain withDigest digestWords Table)
open Aggregate.Flat.Ring (Stream)

theorem noDraw_prog {O : Type} : ∀ p : Calls O, NoDraw (Outer.prog p)
  | .ret _ => trivial
  | .call _ n => fun v => noDraw_prog (n v)
theorem on_of_accepts {G : Refine.Aggregate.In → Val} {κ} {p : Calls (Option Tx)} (h : Leaves id ((((· ≠ none) <$> Outer.prog p).via
    fun c => call (Outer.keyCell κ c)).via fun c => (pure (G c) : Aggregate.Closed Val))) : (p.on fun c => G (Outer.keyCell κ c)) ≠ none := by
  rw [Common.via_map, Common.via_map, leaves_map'] at h
  exact (leaves_prog (fun a => a ≠ none) G _ (fun c => Common.via_call _ _) p).1 h
theorem most_le : (∀ z ∈ plain.systems, mostWords z.2 ≤ 2 ^ 20) ∧ ∀ z ∈ (withDigest 0).systems, mostWords z.2 ≤ 2 ^ 20 := by
  decide +kernel
theorem mem_of {α : Type} {l : List (ℕ × α)} {b y} (h : l.lookup b = some y) : (b, y) ∈ l := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h
  rw [e]; simp

theorem plain_noDraw (x π) : NoDraw (system.verify x π) :=
  named_noDraw Aggregate.Flat.core _ _ fun _ => noDraw_map _ _ (noDraw_prog _)
theorem shown_noDraw (T : Table) (x π) : NoDraw (digestSystem.verify (T, x) π) :=
  named_noDraw Aggregate.Flat.digestCore (·.2.hashes) cv (x := (T, x)) (π := π) fun _ => noDraw_map _ _ (noDraw_prog _)
theorem plain_short {x : Aggregate.Flat.Claim} (hx : x.Sized) {G : In → Val} {π : List Word} (h : Accepts G (system.verify x π)) :
    π.length ≤ 2 ^ 20 := by
  obtain ⟨u, κ, G', e⟩ := named_rest Aggregate.Flat.core _ _ h
  replace e := on_of_accepts (p := Aggregate.Flat.verify x π u) e
  unfold Aggregate.Flat.verify at e
  rw [if_pos hx] at e
  cases hy : plain.systems.lookup x.byte.val with
  | none => rw [Aggregate.Flat.Suite.run, hy] at e; exact (e rfl).elim
  | some y => exact (plain_length hy (Aggregate.Flat.pub_ok hx hy).1.2.2 e).trans (most_le.1 _ (mem_of hy))
theorem shown_short (T : Table) {x : Aggregate.Flat.Claim} (hx : x.Sized) (inj : Set.InjOn (fun i => addr (x.key i)) x.signers)
    {ct : List Word} (lc : ct.length = digestWords (Aggregate.Flat.Shown.rounded ⟨x, []⟩)) {G : In → Val} {π : List Word}
    (h : Accepts G (digestSystem.verify (T, ⟨x, ct⟩) π)) : π.length ≤ 2 ^ 20 := by
  obtain ⟨u, κ, G', e⟩ := named_rest Aggregate.Flat.digestCore (·.2.hashes) cv (x := (T, ⟨x, ct⟩)) (π := π) (G := G) h
  replace e := on_of_accepts (p := Aggregate.Flat.Shown.verify T ⟨x, ct⟩ π u) e
  unfold Aggregate.Flat.Shown.verify at e
  rw [if_pos ⟨hx, inj, lc⟩] at e
  cases hy : (withDigest T).systems.lookup (Aggregate.Flat.Shown.byte ⟨x, ct⟩).val with
  | none => rw [Aggregate.Flat.Suite.run, hy] at e; exact (e rfl).elim
  | some y =>
    exact (digest_length T hy (Aggregate.Flat.digest_ok (x := ⟨x, ct⟩) hx hy).1.2.2 e).trans
      (most_le.2 _ ((Aggregate.Flat.digest_twin T 0).1 ▸ mem_of hy))
theorem shown_honest (T : Table) {x : Aggregate.Flat.Claim} {sig} (hx : x.Sized) (hs : x.Signs sig)
    (inj : Set.InjOn (fun i => addr (x.key i)) x.signers) : ∃ ct : List Word,
      ct.length = digestWords (Aggregate.Flat.Shown.rounded ⟨x, []⟩) ∧ Hashed.Completes digestSystem (T, ⟨x, ct⟩) (2 ^ 32) (1 / 2 ^ 35) := by
  obtain ⟨z, hz⟩ := Aggregate.Flat.digestAccepted.1 x sig hx hs
  obtain ⟨⟨ct, hc⟩, h⟩ := Aggregate.Flat.digestAccepted.2 T x sig z hx hs hz
  exact ⟨ct, hc.1, h ct hc inj⟩

variable (c : Refined) (list : Slice (Array U8 1952#usize)) (sm : Bool) (m : statement.held.Messages) (s : Finset ℕ)
  {keys : List Bytes} (e : (list.val.map fun k => bytes k.val) = keys) (hk : Holdable keys) (hn : ∀ n ∈ countOf m, n = keys.length)
  (h0 : s.Nonempty) (hs : s ⊆ range keys.length) (T : Addr → Stream)
include c e hk hn h0 hs

theorem plain_code (G : In → Val) (r) (π : List Word) (h : Accepts G (system.verify ⟨keys, s, textOf m, sm⟩ π)) :
    code false (cells.withStreams.patch (both G T) r) ⟨list, sm, m, slice (objectOf keys.length s [] π)⟩ =
      ok (some ((s.sort (· ≤ ·)).map fun i => (keys.getD i [], textOf m i))) := by
  have l := plain_short (sized hk h0 hs _ _) h
  have hc : ([] : Bytes).length = 8 * 0 := rfl
  have := hk.2.1
  have b := bytes_slice (b := objectOf keys.length s [] π) (by rw [object_length hc, mapWords]; omega)
  let y : Play := ⟨list, sm, m, slice (objectOf keys.length s [] π)⟩
  have k : y.keys = keys := (if_pos (by rw [← e] at this; simpa using this)).trans e
  refine (c false _ G T (apart.2 _ _) y).trans ?_
  simp only [Play.plain, plainOf, k, y, b, signers_object hc hs, body_object hc, Lists.wordsOf_nil, List.nil_append]
  rw [if_pos ⟨hk, verdict_of hc hs h0 hn (by simp) (by simpa using h)⟩]

theorem shown_code (hp : Placed T keys s) {ct : List Word}
    (lc : ct.length = digestWords (Aggregate.Flat.Shown.rounded ⟨⟨keys, s, textOf m, sm⟩, []⟩)) (G : In → Val) (r) (π : List Word)
    (h : Accepts G (digestSystem.verify (Streams.matrices Aggregate.Flat.Ring.source T, ⟨⟨keys, s, textOf m, sm⟩, ct⟩) π)) :
    code true (cells.withStreams.patch (both G T) r) ⟨list, sm, m, slice (objectOf keys.length s [] (ct ++ π))⟩ =
      ok (some ((s.sort (· ≤ ·)).map fun i => (keys.getD i [], textOf m i))) := by
  have l := shown_short _ (sized hk h0 hs _ _) hp.1 lc h
  have hc : ([] : Bytes).length = 8 * 0 := rfl
  have := hk.2.1
  have : ct.length ≤ 5248 := by rw [lc, digestWords]; split <;> omega
  have b := bytes_slice (b := objectOf keys.length s [] (ct ++ π)) (by
    rw [object_length hc, mapWords, List.length_append]; omega)
  let y : Play := ⟨list, sm, m, slice (objectOf keys.length s [] (ct ++ π))⟩
  have k : y.keys = keys := (if_pos (by have := hk.2.1; rw [← e] at this; simpa using this)).trans e
  refine (c true _ G T (apart.2 _ _) y).trans ?_
  simp only [Play.shown, shownOf, plainOf, k, y, b, signers_object hc hs, body_object hc, Lists.wordsOf_nil, List.nil_append,
    ← lc, List.take_left', List.drop_left']
  rw [if_pos ⟨hk, verdict_of hc hs h0 hn (fun _ => hp) (by simpa using h)⟩]

variable {sig : ℕ → Bytes} (hsig : Aggregate.Flat.Claim.Signs ⟨keys, s, textOf m, sm⟩ sig)
include hsig
theorem complete_of (dig : Bool) (r) (hp : dig → Placed T keys s) : ∃ (G : In → Val) (o : _),
    code dig (cells.withStreams.patch (both G T) r) ⟨list, sm, m, o⟩ =
      ok (some ((s.sort (· ≤ ·)).map fun i => (keys.getD i [], textOf m i))) := by
  cases dig
  · obtain ⟨G, π, h⟩ := accepts_of_completes _ (Aggregate.Flat.accepted _ sig (sized hk h0 hs _ _) hsig) (by norm_num) (plain_noDraw _)
    exact ⟨G, _, plain_code c list sm m s e hk hn h0 hs T G r π h⟩
  · obtain ⟨ct, lc, h⟩ := shown_honest (Streams.matrices Aggregate.Flat.Ring.source T) (sized hk h0 hs _ _) hsig (hp rfl).1
    obtain ⟨G, π, h⟩ := accepts_of_completes _ h (by norm_num) (shown_noDraw _ _)
    exact ⟨G, _, shown_code c list sm m s e hk hn h0 hs T (hp rfl) lc G r π h⟩
theorem completes_of [Fintype (Slice U8)] [Fintype Block] (dig : Bool) (hp : dig → Placed T keys s) :
    SomeProver T (14 * 2 ^ 32) (1 / 2 ^ 35) fun h o => code dig h ⟨list, sm, m, o⟩ =
      ok (some ((s.sort (· ≤ ·)).map fun i => (keys.getD i [], textOf m i))) := by
  cases dig
  · exact serves_of cells_inj cells_width (by decide) system.finite system.inhabited system.rel system.verify system.extract
      (Aggregate.Flat.accepted _ sig (sized hk h0 hs _ _) hsig) (plain_noDraw _) T _ _ (plain_code c list sm m s e hk hn h0 hs T)
  · obtain ⟨ct, lc, h⟩ := shown_honest (Streams.matrices Aggregate.Flat.Ring.source T) (sized hk h0 hs _ _) hsig (hp rfl).1
    exact serves_of cells_inj cells_width (by decide) digestSystem.finite digestSystem.inhabited digestSystem.rel
      digestSystem.verify digestSystem.extract h (shown_noDraw _ _) T _ _ (shown_code c list sm m s e hk hn h0 hs T (hp rfl) lc)

end Refine.Flat.Witness
