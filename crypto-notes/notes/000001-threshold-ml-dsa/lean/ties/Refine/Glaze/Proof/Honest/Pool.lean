import Refine.Glaze.Proof.Honest.Reply
import Refine.Glaze.Proof.Check
import Refine.Glaze.Statement.Honest
/-! # The rounds of the pool -/
noncomputable section
namespace Refine.Glaze.Honest
open Rust Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (read intProduct)

variable {O : Outside} {Γ : Setting} {ρ : Ranges} {S : Session}

/-- Round n gave the replies f and left the pools P. -/
def Did (S : Session) (n : ℕ) (f : ℕ → Bytes) (P : ℕ → Pool) : Prop :=
  ∀ i ∈ S.set, S.result n i = .ok (f i) ∧ (S.state (n + 1) i).pool = some (P i)
theorem Did.out {n f P} (h : Did S n f P) {i} (hi : i ∈ S.set) : S.out n i = f i := by simp [Session.out, (h i hi).1, Except.toOption]
theorem Did.all {n f P} (h : Did S n f P) : S.all n = S.set.map f := List.map_congr_left fun _ hi => h.out hi
theorem Did.replied {n f P} (h : Did S n f P) : S.Replied n := fun i hi => ⟨_, (h i hi).1⟩
theorem on_pool {σ σ' : Signer} {f r p} (hp : σ.pool = some p) (h : σ.onPool f = some (r, σ')) :
    ∃ p', f p = some (r, p') ∧ σ'.pool = some p' := by
  rcases onPool_cases h with ⟨-, e, -⟩ | ⟨_, p', e, a, rfl⟩ <;> rw [hp] at e <;> cases e
  exact ⟨p', a, rfl⟩
theorem on_ok {σ σ' : Signer} {f : Pool → Except Abort (Bytes × Pool)} {r p x p'} (hp : σ.pool = some p)
    (h : σ.onPool (fun p => Run.keep p (f p)) = some (r, σ')) (e : f p = .ok (x, p')) : r = .ok x ∧ σ'.pool = some p' := by
  obtain ⟨_, a, b⟩ := on_pool hp h
  rw [e, keep_ok] at a
  cases a
  exact ⟨rfl, b⟩

/-- The pool that Pool1 made at member i. -/
structure Fresh (O : Outside) (Γ : Setting) (ρ : Ranges) (S : Session) (i : ℕ) (p : Pool) : Prop where
  id : p.id = S.id
  set : p.set = S.set
  place : p.place = S.set.idxOf i
  blocks : p.blocks = S.blocks
  coins : p.coins = (S.coins i).shares
  count : p.coins.length = S.blocks * Γ.perBlock
  link : p.link = .started
  state : p.state = .replicate S.blocks .fresh
  fixed : ∀ k < S.blocks * Γ.perBlock, ρ.fixed p.fixed[k]!
  made : MadeBy O Γ (S.key i) p
  wide : ∀ leaves, leaves.length = p.coins.length → (∀ k < p.coins.length, ∃ c j v s, leaves[k]! = O.leafDigest c j v s) →
    ∀ x ∈ p.digests ++ leaves, x.length = 64

theorem Fresh.root_wide {i p} (h : Fresh O Γ ρ S i p) : (root p.tree).length = 64 := by
  obtain ⟨leaves, l, e, a⟩ := h.made.leaves
  exact e ▸ Honest.root_wide _ _ (h.wide leaves l fun k hk => let ⟨_, _, b⟩ := a k hk; ⟨_, _, _, _, b⟩)

theorem round0 (D : S.Prepared O Γ ρ) (h : S.Played O Γ 0) {i} (hi : i ∈ S.set) : S.Excused O Γ 0 i ∨ ∃ p, Fresh O Γ ρ S i p ∧
    S.result 0 i = .ok (root p.tree ++ p.tossCommit ++ p.checkCommit) ∧ (S.state 1 i).pool = some p := by
  have h := h i hi
  obtain ⟨shares, hc, hl⟩ := D.coins i hi
  obtain ⟨k1, k2, k3, k4⟩ := D.keys i hi
  obtain ⟨s1, -, s3, s4, s5, -⟩ := D.sizes
  have a := admit_eq (O := S.outside O i) (κ := S.key i) (s := S.state 0 i) s1 D.set.1 D.set.2.1 D.set.2.2.1 D.set.2.2.2 s4 k2 k3 k4
    (k1.symm ▸ hi) (by rw [(D.held i hi).1, hc, k1]) hl (Nat.mul_ne_zero (by omega) (by omega)) (D.held i hi).2
  simp only [Session.call, Signer.step, Signer.start, a] at h
  rcases keep_split h with ⟨e, r, g⟩ | ⟨x, r, g⟩
  · simp only [err_bind, err_pure, and_false, exists_false, or_false] at g
    obtain ⟨rfl, g'⟩ := make_err g hl
    refine .inl ⟨r, .inl ⟨rfl, ?_⟩⟩
    rw [hl, k1] at g'
    unfold Session.Unlisted
    rw [hc]
    exact g'
  · obtain ⟨p, g', e⟩ := run_bind.1 g
    obtain ⟨rfl, e'⟩ := Prod.mk.inj (run_pure.1 e)
    obtain ⟨a1, a2, a3, a4, a5, ⟨j, a6⟩, -, -, -, -, -, a7, -, a8⟩ := make_ok g'
    have m := made_by g'
    have d := draws_all (P := ρ.fixed) ((D.shaped i hi).fix _) a6
    refine .inr ⟨p, ⟨a1, a2, by rw [a3, k1], a4, by rw [a5, hc], by rw [a5, hl], a7, a8, fun k hk => ?_,
      ⟨m.toss, m.check, m.digests, m.salts, m.leaves⟩, fun leaves l a x hx => ?_⟩, r, by rw [← e']⟩
    · rw [getElem!_pos p.fixed k (by have := d.1; dsimp only at this; omega)]
      exact d.2 _ (List.getElem_mem _)
    · rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      · obtain ⟨c, s, y, e⟩ := m.digests.2 k (m.digests.1 ▸ hk)
        rw [getElem!_pos p.digests k hk] at e
        exact D.wide.1 c s y _ (by rw [show O.blockCommit c s y = _ from e]; rfl)
      · obtain ⟨c, j, v, s, e⟩ := a k (l ▸ hk)
        rw [← getElem!_pos leaves k hk, e]
        exact D.wide.2 ..

section
variable (O Γ S) (p0 : ℕ → Pool)
/-- The pool of member i after Pool2, at the link l. -/
def linked (l : Link) (i : ℕ) : Pool :=
  { p0 i with roots := S.set.map fun i => root (p0 i).tree, tossCommits := S.set.map fun i => (p0 i).tossCommit
              checkCommits := S.set.map fun i => (p0 i).checkCommit, link := l }
def seedT : Bytes := digest O.H "glaze/toss" (Γ.tr :: Γ.tag.toList ++ [S.id] ++ (List.range S.set.length).flatMap fun l =>
  [two S.set[l]!, (S.set.map fun i => root (p0 i).tree)[l]!, (S.set.map fun i => (p0 i).tossCommit)[l]!,
    (S.set.map fun i => (p0 i).tossSecret)[l]!])
def lam : Four := (linkChallenge O.H (seedT O Γ S p0)).getD 0
def shares (i : ℕ) : List Four := (S.coins i).shares.map (·.link (lam O Γ S p0))
def toss : Toss := ⟨seedT O Γ S p0, lam O Γ S p0,
  (List.range (S.blocks * Γ.perBlock)).map fun k => (S.set.map fun i => (shares O Γ S p0 i)[k]!).sum⟩
def seedC : Bytes := digest O.H "glaze/check" ([S.id, seedT O Γ S p0] ++ (List.range S.set.length).flatMap fun l =>
  [two S.set[l]!, (S.set.map fun i => (p0 i).checkCommit)[l]!, (S.set.map fun i => (p0 i).checkSecret)[l]!])
def view : Bytes := digest O.H "glaze/check-view" [seedT O Γ S p0, seedC O Γ S p0, putFours (toss O Γ S p0).links]
def pad (i : ℕ) : Option F3 := checkPad O.H (S.key i).pairs i S.set S.id (view O Γ S p0)
def share (i : ℕ) : F3 := checkShare (S.coins i).shares (lam O Γ S p0) (toss O Γ S p0).links
  ((coefficients O.H (seedC O Γ S p0) (toss O Γ S p0).links.length).getD []) + (pad O Γ S p0 i).getD 0
def salt (i : ℕ) : Bytes := read (stream O.H "glaze/check-salt" [S.seed 4 i, S.id, two i]) 0 32
def com (i : ℕ) : Bytes := checkCommit O.H S.id i (share O Γ S p0 i) (salt O S i)
def ready (i : ℕ) : Pool := { linked S p0 .ready i with toss := some (toss O Γ S p0) }
end

variable {p0 : ℕ → Pool} (F : ∀ i ∈ S.set, Fresh O Γ ρ S i (p0 i)) (hk : ∀ i ∈ S.set, (S.key i).id = i)
include F

theorem round1 (a : Did S 0 (fun i => root (p0 i).tree ++ (p0 i).tossCommit ++ (p0 i).checkCommit) p0) (h : S.Played O Γ 1) :
    Did S 1 (fun i => (p0 i).tossSecret) (linked S p0 .echoed) := fun i hi =>
  on_ok (f := fun p => p.echo _) (a i hi).2 (h i hi) (by
    rw [a.all]
    exact echo_eq _ _ _ (F i hi).set (F i hi).link (fun j hj => ⟨(F j hj).root_wide, by rw [(F j hj).made.toss.2, digest_length],
      by rw [(F j hj).made.check.2, digest_length]⟩) hi (F i hi).place ⟨rfl, rfl, rfl⟩)
include hk
theorem round2 (a : Did S 1 (fun i => (p0 i).tossSecret) (linked S p0 .echoed)) (h : S.Played O Γ 2) :
    Did S 2 (fun i => putFours (shares O Γ S p0 i)) fun i =>
      linked S p0 (.tossed ⟨seedT O Γ S p0, lam O Γ S p0, shares O Γ S p0 i⟩) i := fun i hi => by
  obtain ⟨p', g, e⟩ := on_pool (a i hi).2 (h i hi)
  have s := secrets_eq (O := S.outside O i) (p := linked S p0 .echoed i) "glaze/toss-commit" (fun i => (p0 i).tossSecret) (F i hi).set
    fun j hj => (F j hj).made.toss.1
  have c : (S.set.map fun j => digest (S.outside O i).H "glaze/toss-commit" [(linked S p0 .echoed i).id, two j, (p0 j).tossSecret]) =
      (linked S p0 .echoed i).tossCommits := List.map_congr_left fun j hj => by
    rw [(F j hj).made.toss.2, hk j hj, (F j hj).id]; exact congrArg (fun z => digest _ _ [z, _, _]) (F i hi).id
  rw [c] at s
  have t : (linked S p0 .echoed i).tossed (S.outside O i) Γ (S.all 1).flatten = (do
      let lambda ← (linkChallenge O.H (seedT O Γ S p0) : Option _)
      pure (putFours ((S.coins i).shares.map (·.link lambda)),
        linked S p0 (.tossed ⟨seedT O Γ S p0, lambda, (S.coins i).shares.map (·.link lambda)⟩) i)) := by
    rw [a.all, Pool.tossed, s]
    simp only [lift_bind, linked, seedT, (F i hi).id, (F i hi).set, (F i hi).coins]
    rfl
  rw [t] at g
  rcases keep_split g with ⟨_, -, g⟩ | ⟨_, r, g⟩
  · simp only [err_bind, err_option, err_pure, and_false, exists_false, or_false] at g
  · obtain ⟨l, g', z⟩ := run_bind.1 g
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (run_pure.1 z)
    obtain rfl : lam O Γ S p0 = l := by rw [lam, run_option.1 g']; rfl
    exact ⟨r, e⟩
omit hk in
theorem round3 (a : Did S 2 (fun i => putFours (shares O Γ S p0 i)) fun i =>
      linked S p0 (.tossed ⟨seedT O Γ S p0, lam O Γ S p0, shares O Γ S p0 i⟩) i) (h : S.Played O Γ 3) :
    Did S 3 (fun i => (p0 i).checkSecret) (linked S p0 (.opened (toss O Γ S p0))) := fun i hi =>
  have n j (hj : j ∈ S.set) : (shares O Γ S p0 j).length = S.blocks * Γ.perBlock := by
    rw [shares, List.length_map, ← (F j hj).coins, (F j hj).count]
  on_ok (f := fun p => p.openLinks _) (a i hi).2 (h i hi) (by
    rw [a.all, sumLinks_eq _ _ n]
    exact openLinks_eq (t := ⟨_, _, shares O Γ S p0 i⟩) rfl (by simp [n i hi]))
theorem round4 (a : Did S 3 (fun i => (p0 i).checkSecret) (linked S p0 (.opened (toss O Γ S p0)))) (h : S.Played O Γ 4) :
    Did S 4 (com O Γ S p0) (fun i => linked S p0 (.committed (toss O Γ S p0) (share O Γ S p0 i) (salt O S i) (com O Γ S p0 i)) i) ∧
      ∀ i ∈ S.set, (pad O Γ S p0 i).isSome := by
  refine (forall₂_and.1 fun i hi => ?_)
  obtain ⟨p', g, e⟩ := on_pool (a i hi).2 (h i hi)
  have s := secrets_eq (O := S.outside O i) (p := linked S p0 (.opened (toss O Γ S p0)) i) "glaze/check-toss-commit"
    (fun i => (p0 i).checkSecret) (F i hi).set fun j hj => (F j hj).made.check.1
  have c : (S.set.map fun j => digest (S.outside O i).H "glaze/check-toss-commit"
      [(linked S p0 (.opened (toss O Γ S p0)) i).id, two j, (p0 j).checkSecret]) =
      (linked S p0 (.opened (toss O Γ S p0)) i).checkCommits := List.map_congr_left fun j hj => by
    rw [(F j hj).made.check.2, hk j hj, (F j hj).id]; exact congrArg (fun z => digest _ _ [z, _, _]) (F i hi).id
  rw [c] at s
  have t : (linked S p0 (.opened (toss O Γ S p0)) i).check (S.outside O i) (S.key i) (S.all 3).flatten (S.seed 4 i) = (do
      let rho ← (coefficients O.H (seedC O Γ S p0) (toss O Γ S p0).links.length : Option _)
      let x ← (pad O Γ S p0 i : Option _)
      let y := checkShare (S.coins i).shares (lam O Γ S p0) (toss O Γ S p0).links rho + x
      pure (checkCommit O.H S.id i y (salt O S i),
        linked S p0 (.committed (toss O Γ S p0) y (salt O S i) (checkCommit O.H S.id i y (salt O S i))) i)) := by
    rw [a.all, Pool.check, s]
    simp only [lift_bind, linked, seedC, pad, view, salt, (F i hi).id, (F i hi).set, (F i hi).coins, hk i hi]
    rfl
  rw [t] at g
  rcases keep_split g with ⟨_, -, g⟩ | ⟨_, r, g⟩
  · simp only [err_bind, err_option, err_pure, and_false, exists_false, or_false] at g
  · obtain ⟨l, g1, z⟩ := run_bind.1 g
    obtain ⟨x, g', z'⟩ := run_bind.1 z
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (run_pure.1 z')
    simp only [com, share, run_option.1 g1, run_option.1 g', Option.getD_some, Option.isSome_some]
    exact ⟨⟨r, e⟩, trivial⟩
omit hk in
theorem round5 (a : Did S 4 (com O Γ S p0) fun i =>
      linked S p0 (.committed (toss O Γ S p0) (share O Γ S p0 i) (salt O S i) (com O Γ S p0 i)) i) (h : S.Played O Γ 5) :
    Did S 5 (fun i => putF3 (share O Γ S p0 i) ++ salt O S i) (linked S p0 (.settling (toss O Γ S p0) (S.set.map (com O Γ S p0)))) :=
  fun i hi => on_ok (f := fun p => p.settle _) (a i hi).2 (h i hi) (by
    rw [a.all]
    exact settle_eq _ (F i hi).set hi (F i hi).place rfl fun _ _ => digest_length ..)
omit hk in
/-- Pool7 passes just if the shares sum to zero. -/
theorem round6 (a : Did S 5 (fun i => putF3 (share O Γ S p0 i) ++ salt O S i)
      (linked S p0 (.settling (toss O Γ S p0) (S.set.map (com O Γ S p0))))) (h : S.Played O Γ 6) {i} (hi : i ∈ S.set) :
    if (S.set.map (share O Γ S p0)).sum = 0 then S.result 6 i = .ok [] ∧ (S.state 7 i).pool = some (ready O Γ S p0 i)
    else S.result 6 i = .error .nobody := by
  have h := h i hi
  have o := opened_eq (O := S.outside O i) (p := linked S p0 (.settling (toss O Γ S p0) (S.set.map (com O Γ S p0))) i)
    (t := toss O Γ S p0) (share O Γ S p0) (salt O S) (F i hi).set (fun _ _ => read_length ..)
    (by rw [show (linked S p0 _ i).id = S.id from (F i hi).id]; rfl)
  simp only [Session.call, Signer.step, Signer.ready, (a i hi).2, a.all, o, Option.some.injEq] at h
  split <;> rename_i z <;> simp only [z, if_true, if_false, Prod.mk.injEq] at h
  · exact ⟨h.1.symm, by rw [← h.2]; rfl⟩
  · exact h.1.symm
omit hk in
theorem sum_zero (D : S.Dealt O Γ ρ) (hp : ∀ i ∈ S.set, (pad O Γ S p0 i).isSome) : (S.set.map (share O Γ S p0)).sum = 0 := by
  have hn : S.set.Nodup := D.set.2.2.1.imp ne_of_lt
  have n j (hj : j ∈ S.set) : (S.coins j).shares.length = S.blocks * Γ.perBlock := by rw [← (F j hj).coins, (F j hj).count]
  choose! Δ hΔ using D.macs
  have := macCheck O.H S.set S.set.toFinset (fun i => (S.key i).pairs) (fun i => (S.coins i).shares) _ _ _ Δ S.id (view O Γ S p0)
    (lam O Γ S p0) (toss O Γ S p0).links ((coefficients O.H (seedC O Γ S p0) (toss O Γ S p0).links.length).getD [])
    (fun i => (pad O Γ S p0 i).getD 0) hn subset_rfl D.pairs n hΔ fun i hi => by
      obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (hp i (List.mem_toFinset.1 hi))
      rw [e]; exact e
  simp only [Finset.sdiff_self, Finset.sum_empty, Finset.sum_const_zero, add_zero, sub_zero] at this
  rw [← List.sum_toFinset _ hn]
  refine this.trans (Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun j _ => ?_)
  have hk := Finset.mem_range.1 hk
  have : (toss O Γ S p0).links[k]! j = (∑ i ∈ S.set.toFinset, (S.coins i).shares[k]!.mu) j +
      lam O Γ S p0 j * ∑ i ∈ S.set.toFinset, (S.coins i).shares[k]!.e := by
    simp only [toss, getElem!_pos, List.length_map, List.length_range, hk, List.getElem_map, List.getElem_range]
    rw [← List.sum_toFinset _ hn, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := n i (List.mem_toFinset.1 hi)
    simp [shares, getElem!_pos, this, hk, Coin.link]
  rw [this, sub_self, zero_smul, mul_zero]

end Refine.Glaze.Honest
