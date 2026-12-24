import Sylvanite.Spec.Math.Nizk.Natural
import Sylvanite.Spec.Lemmas.Math.Privacy.Close
/-! Completeness of the compiled proof system under every hash function, and a bound on the verifier's queries. -/
namespace Sylvanite.Nizk
open Merkle
variable {St Wit Coins Msg Part Leaf X D : Type} (P : Iop St Wit Coins Msg Part Leaf X)

theorem Iop.transcript_concat (st w c) (xs : List X) (x : X) :
    P.transcript st w c (xs ++ [x]) = P.transcript st w c xs ++ [P.msg st w c (xs ++ [x])] := by
  simp only [Iop.transcript, List.length_append, List.length_singleton, List.range_succ,
    List.map_append, List.map_cons, List.map_nil]
  congr 1
  · exact List.map_congr_left fun i hi => by
      rw [List.take_append_of_le_length (by simpa using List.mem_range.1 hi)]
  · rw [List.take_of_length_le (by simp)]

@[simp] theorem Iop.length_transcript (st w c) (xs : List X) :
    (P.transcript st w c xs).length = xs.length := by simp [Iop.transcript]

/-- What the prover's rounds return: the honest transcript, every test passed, and a chain that
the verifier replays. -/
theorem Iop.rounds_some (O : Oracle Id St Msg Leaf D X) {st w c r h xs h' ms' xs'}
    (hok : ∀ i < xs.length,
      P.ok st ((P.transcript st w c xs).take (i + 1)) (xs.take (i + 1)) = true)
    (e : (P.rounds O st w c r h (P.transcript st w c xs) xs).run = some (h', ms', xs')) :
    ms' = P.transcript st w c xs' ∧ xs'.length = xs.length + r ∧
      (∀ i < xs'.length, P.ok st (ms'.take (i + 1)) (xs'.take (i + 1)) = true) ∧
      ∃ t, ms' = P.transcript st w c xs ++ t ∧ (Iop.replay O h xs t).run = (h', xs') := by
  induction r generalizing h xs with
  | zero =>
    obtain ⟨rfl, rfl, rfl⟩ : h = h' ∧ P.transcript st w c xs = ms' ∧ xs = xs' := by
      simpa [Iop.rounds] using e
    exact ⟨rfl, rfl, hok, [], by simp, rfl⟩
  | succ r ih =>
    simp only [Iop.rounds, Id.run_bind] at e
    split at e
    · rename_i hk
      rw [Id.run_bind, ← P.transcript_concat] at e
      obtain ⟨h1, h2, h3, t, h4, h5⟩ := ih (fun i hi => by
        rcases Nat.lt_or_ge i xs.length with hi' | hi'
        · rw [P.transcript_concat, List.take_append_of_le_length (by simpa using hi'),
            List.take_append_of_le_length hi']
          exact hok i hi'
        · rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega),
            P.transcript_concat]
          exact hk) e
      refine ⟨h1, by simp at h2; omega, h3, _ :: t, by rw [h4, P.transcript_concat]; simp, h5⟩
    · cases e

theorem Iop.findNonce_some (O : Oracle Id St Msg Leaf D X) {h r s nonce x}
    (e : (P.findNonce O h r s).run = some (nonce, x)) :
    x = (O.xof (.query h nonce)).run ∧ P.grind x = true ∧ nonce < s + r := by
  induction r generalizing s with
  | zero => cases e
  | succ r ih =>
    simp only [Iop.findNonce, Id.run_bind] at e
    split at e
    · rename_i hg
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact ⟨rfl, hg, by omega⟩
    · have := ih e
      exact ⟨this.1, this.2.1, by omega⟩

theorem mapM_id {α β : Type} (f : α → Id β) (l : List α) :
    (l.mapM f).run = l.map fun a => (f a).run := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, Id.run_bind, Id.run_bind, ih]; rfl

variable [Inhabited D] [DecidableEq D] {Rel : St → Wit → Prop}

/-- If the IOP is complete and opens ascending positions, then for every hash function the verifier accepts every
proof that the honest prover outputs on a valid witness. -/
theorem Iop.verify_prove (hc : P.Complete Rel)
    (hpos : ∀ x S, P.pos x = some S → S ≠ [] ∧ S.Pairwise (· < ·) ∧ ∀ i ∈ S, i < 2 ^ P.logN)
    (O : Oracle Id St Msg Leaf D X) {st w c π} (hw : Rel st w)
    (e : (P.prove O st w c).run = some π) : (P.verify O st π).run = true := by
  simp only [Iop.prove, Id.run_bind] at e
  split at e
  · cases e
  rename_i h ms xs hr
  rw [Id.run_bind] at e
  split at e
  · cases e
  rename_i nonce x hn
  split at e
  · cases e
  rename_i S hS
  obtain rfl := Option.some.inj e
  obtain ⟨h1, h2, h3, t, h4, h5⟩ := P.rounds_some O (xs := []) (by simp) hr
  obtain ⟨hx, hg, -⟩ := P.findNonce_some O hn
  obtain rfl : t = ms := by simpa [Iop.transcript] using h4.symm
  have hlen : xs.length = P.n := by simpa using h2
  obtain ⟨hf, hd⟩ := hc st w c xs hw hlen (by rw [← h1, ← hlen]; exact h3)
  obtain ⟨p1, p2, p3⟩ := hpos x S hS
  simp only [Iop.verify, Id.run_bind, h5, ← hx, hS, mapM_id, Id.run_pure]
  have hop : (S.zip (S.map fun i => P.part (P.leaf st w c i))).map (fun ip =>
      (ip.1, (O.hash (.leaf (2 ^ P.logN + ip.1) (P.derive st t xs ip.1 ip.2))).run)) =
      S.map fun i => (i, (P.hashLeaves O (P.leaf st w c)).run.getD i default) := by
    rw [show S.zip (S.map fun i => P.part (P.leaf st w c i)) =
      S.map fun i => (i, P.part (P.leaf st w c i)) by simpa using List.zip_map' (f := id) (l := S),
      List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have := p3 i hi
    simp [Iop.hashLeaves, h1, hd i this, this]
  rw [hop]
  have hrt := root_complete (fun i a b => (O.hash (.node i a b)).run) P.logN
    (fun i => (P.hashLeaves O (P.leaf st w c)).run.getD i default) p1 p2 p3
  simp only [Bool.and_eq_true, decide_eq_true_eq, Iop.check, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨by rw [h1]; simpa using hlen, by simp⟩, hg⟩, hrt⟩, fun i hi => h3 i (by omega), ?_⟩
  rw [h1]; exact hf

/-- The same for programs run on a fixed function, with the prover's coins drawn from any law. -/
theorem Iop.eval_verify_prove (hc : P.Complete Rel)
    (hpos : ∀ x S, P.pos x = some S → S ≠ [] ∧ S.Pairwise (· < ·) ∧ ∀ i ∈ S, i < 2 ^ P.logN)
    (H : ∀ q, Ans St Msg Leaf D X q) (p : PMF Coins) {st w π} (hw : Rel st w)
    (e : some π ∈ ((Comp.coin p >>= P.prove romOracle st w).eval H).support) :
    π.msgs.length = P.n ∧ (P.verify romOracle st π).eval H = PMF.pure true := by
  rw [eval_bind] at e
  obtain ⟨c, -, e⟩ := (PMF.mem_support_bind_iff ..).1 e
  rw [eval_prove] at e
  have hv := P.verify_prove hc hpos _ hw ((PMF.mem_support_pure_iff ..).1 e).symm
  refine ⟨?_, by rw [eval_verify, hv]⟩
  simp only [Iop.verify, Id.run_bind] at hv
  split at hv
  · cases hv
  · simp only [Id.run_bind, Id.run_pure, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1.1.1.1

omit [Inhabited D] in
/-- A verifier that first checks the number of messages makes a number of queries that the parameters bound. -/
theorem qbound_verify_guard {l : ℕ} (hl : ∀ x S, P.pos x = some S → S.length ≤ l) (st)
    (π : Proof Msg Part D) :
    (if π.msgs.length = P.n then P.verify (romOracle (D := D)) st π else pure false).QBound
      (2 * P.n + l * (P.logN + 1) + 3) := by
  split
  · rename_i h; exact h ▸ qbound_verify P hl st π
  · exact .pure ..

variable [Nonempty X]
omit [Nonempty X] in
theorem PosOk.opens [Fintype X] [Nonempty X] {grind : X → Bool} {pos logN l g}
    (h : PosOk grind pos logN l g) (hl : 0 < l) (x S) (e : pos x = some S) :
    S ≠ [] ∧ S.Pairwise (· < ·) ∧ ∀ i ∈ S, i < 2 ^ logN :=
  ⟨by rintro rfl; have := (h.shape x _ e).1; simp at this; omega, (h.shape x S e).2⟩

end Sylvanite.Nizk
