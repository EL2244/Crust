import Rime.Estimates.Repair.Proof.KeyGeneration.ShellPlainBase
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellPlainCert
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell.Pl
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {r w : ℕ}
  {S : Kept T} {t : Right T}
theorem sig_at (hC : Corr g C' ld r S t) (n : ℕ) : (S.1.1.signers[n]? = none ∧ t.1.signers[n]? = none) ∨
    ∃ x y, S.1.1.signers[n]? = some x ∧ t.1.signers[n]? = some y ∧ Signs g C' r S t n x y := by
  by_cases k : n < S.1.1.signers.length
  · have k' : n < t.1.signers.length := hC.signers.1 ▸ k
    exact .inr ⟨_, _, List.getElem?_eq_getElem k, List.getElem?_eq_getElem k',
      hC.signers.2 n _ _ (List.getElem?_eq_getElem k) (List.getElem?_eq_getElem k')⟩
  · have k' : ¬ n < t.1.signers.length := hC.signers.1 ▸ k
    exact .inl ⟨List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)⟩
theorem run_gid (hC : Corr g C' ld r S t) {n x gid i} (s : Signs g C' r S t n x (.inr (gid, i))) :
    ∃ R ∈ t.1.run, ∀ j, Honest j → ∃ V P b, R.sealed j = some (x.1.gid, V, P, b) := by
  obtain ⟨a1, -, -, -, ⟨R, hR, hn, -⟩, -⟩ := s
  obtain ⟨_, _, _, y⟩ := hC.run R hR
  have k := y.named; rw [if_pos hn] at k
  obtain ⟨gid', V, P, k1, k2, -⟩ := k
  have e : x.1.gid = gid' := by rw [Option.some.inj (a1.symm.trans k2)]
  exact ⟨R, hR, fun j hj => by obtain ⟨b, e'⟩ := k1 j hj; rw [e]; exact ⟨V, P, b, e'⟩⟩
theorem dead_of_gid (hI : Inv g S) (hC : Corr g C' ld r S t) {R gid} (hR : R ∈ t.1.run)
    (s : ∀ j, Honest j → ∃ V P b, R.sealed j = some (gid, V, P, b)) (l : Later g r S fun _ _ gid' => gid ≠ gid') : Dead g r S := by
  intro F e hF c
  have k := run_lt hI hC hR
  obtain ⟨-, ms, gid', c'⟩ := fine_cert c k
  obtain ⟨_, _, _, y⟩ := hC.run R hR
  exact l F ms gid e hF c k (cert_of y e hF c k c' s) rfl
theorem gid_apart (hI : Inv g S) (hC : Corr g C' ld r S t) (d : ¬ Dead g r S) {n n' x x' y gid i}
    (s : Signs g C' r S t n x (.inl y)) (s' : Signs g C' r S t n' x' (.inr (gid, i))) : x.1.gid ≠ x'.1.gid := fun e => by
  obtain ⟨R, hR, a⟩ := run_gid hC s'
  exact d (dead_of_gid hI hC hR a (e ▸ s.2.2))
theorem xor_self' (a : Key) : xor a a = 0 := by funext i; apply Fin.ext; simp [xor]
theorem spared_eq (f : Fit T C' ld w) (hI : Inv g S) (hC : Corr g C' ld r S t) (d : ¬ Dead g r S) (n : ℕ) (o : Option ℕ) (q : Party G) :
    S.1.1.spared (¬ Honest q) n o q = spared t.1 n o q := by
  rcases sig_at hC n with ⟨h1, h2⟩ | ⟨x, y, h1, h2, s⟩
  · simp [State.spared, spared, h1, h2]
  rcases y with y | ⟨gid, i⟩
  · obtain rfl : x = y := s.1
    cases o with
    | none => by_cases hq : Honest q <;> simp [State.spared, spared, h1, h2, hq]
    | some n' =>
      rcases sig_at hC n' with ⟨k1, k2⟩ | ⟨x', y', k1, k2, s'⟩
      · simp [State.spared, spared, h1, h2, k1, k2]
      rcases y' with y' | ⟨gid', i'⟩
      · obtain ⟨rfl, -, -⟩ := s'
        simp [State.spared, spared, h1, h2, k1, k2]
      · have := gid_apart hI hC d s s'
        simp [State.spared, spared, h1, h2, k1, k2, Ne.symm this]
  · obtain ⟨a1, a2, a3, a4, ⟨R, hR, -, a5, a6⟩, -⟩ := id s
    cases o with
    | none =>
      by_cases hq : Honest q
      · simp [State.spared, spared, h1, h2, hq]
      · simp only [State.spared, spared, h1, h2, hq, Option.bind_some, if_true, if_false, not_false_eq_true, Option.mem_def.1 hR,
          Option.map_some, Option.pure_def, Option.bind_eq_bind]
        rw [a4]; congr 1
        refine List.map_congr_left fun C hC' => a6 C fun c => ?_
        have := (List.mem_filter.1 hC').2; simp at this
        exact this (cover_sub f c (of_not_not hq))
    | some n' =>
      rcases sig_at hC n' with ⟨k1, k2⟩ | ⟨x', y', k1, k2, s'⟩
      · simp [State.spared, spared, h1, h2, k1, k2]
      rcases y' with y' | ⟨gid', i'⟩
      · have := gid_apart hI hC d s' s
        simp [State.spared, spared, h1, h2, k1, k2, this]
      · obtain ⟨b1, b2, b3, b4, ⟨R', hR', -, b5, -⟩, -⟩ := s'
        obtain rfl : R' = R := Option.mem_unique hR' hR
        have g1 : x'.1 = x.1 := Option.some.inj (b1.symm.trans a1)
        by_cases ei : i' = i
        · subst ei
          have g2 : gid' = gid := by rw [← b2, ← a2, g1]
          subst g2
          have se (C) : x'.2.seed C = x.2.seed C := (b5.2.2.2.1 C).trans (a5.2.2.2.1 C).symm
          simp only [State.spared, spared, h1, h2, k1, k2, Option.bind_some, g1, a4, b4, and_self, if_true, Option.pure_def,
            Option.bind_eq_bind]
          congr 1; exact List.map_congr_left fun C _ => by rw [se, xor_self']
        · have ne : x'.2.i ≠ x.2.i := by rw [a4, b4]; exact ei
          simp [State.spared, spared, h1, h2, k1, k2, ne, ei]
theorem left_spare (h : S.1.2.forged = none) (n : ℕ) (o : Option ℕ) (q : Party G) :
    fixed g (left (.spare n o q) S) = PMF.pure (S.1.1.spared (¬ Honest q) n o q, S) := by
  simp only [left, Call.isOra, Bool.false_eq_true, if_false, serve, h, Option.isSome_none, or_self]
  rfl
theorem right_spare (n : ℕ) (o : Option ℕ) (q : Party G) :
    fixed g (right C' ld r (.spare n o q) t) = PMF.pure (spared t.1 n o q, t) := rfl
theorem spare : Steps fun x _ _ => x matches .spare .. := by
  intro G T C' ld w g r x S t f _ hx hI hC F F' hF
  rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨n, o, q⟩ | _ <;> try cases hx
  rw [left_spare hC.fresh, right_spare, avg_pure, avg_pure]
  by_cases d : Dead g r S
  · exact hF _ _ hI (.inl d)
  · exact hF _ _ hI (.inr (.inr ⟨spared_eq f hI hC d n o q, hC⟩))
end Rime.Estimates.Repair.Still.Keygen.Shell.Pl
