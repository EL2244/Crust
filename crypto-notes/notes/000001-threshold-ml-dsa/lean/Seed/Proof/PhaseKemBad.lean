import Seed.Proof.PhaseKemFalse
/-! # The calls that the game of Seed.Statement.Phase refuses are rare -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct α : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
  [Fintype F] [Fintype V] [Fintype Col] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I]
  [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]
  (kem : Kem Sd Cn EK DK Ct K)
def Refused (y : Drawn w Sd Cn) (σ : Scene F w.τ) : KCall w.toCore → Prop
  | .peek (.dealt r i s) => s = y.1.1 r.1 i ∧ ¬ (RW kem y).Read σ r.1 i
  | .hashStream r _ i j κ => r.2 j = some ((RW kem y).key r.1 j) ∧ ¬ (RW kem y).Read σ r.1 i ∧
      ¬ (RW kem y).Read σ r.1 j ∧ (kem.encaps ((RW kem y).key r.1 j) (y.1.2.2 (r, i, y.1.1 r.1 i, j))).2 = κ
  | .act (.round j x) => Allowed σ j ∧ (RW kem y).Deals σ j x ∧ ∃ i ∉ σ.exposed, j ≠ i ∧
      (rn σ j x).2 i = some ((RW kem y).key (rn σ j x).1 i) ∧ Fails kem
          (y.1.2.1 ((rn σ j x).1, i, y.1.1 (rn σ j x).1 i))
        (y.1.2.2 (rn σ j x, j, y.1.1 (rn σ j x).1 j, i))
  | _ => False
def Bad (y : Drawn w Sd Cn) (xs : List (KCall w.toCore)) : Prop := ∃ u ys, u :: ys <:+ xs ∧ Refused kem y
    ((RW kem y).after ys) u

variable {kem} {W : World w Sd Cn} {c : Link F f} {u : KCall w.toCore} {xs ys : List (KCall w.toCore)} {y : Drawn w Sd Cn} {N : ℕ}
  {γ : ℝ}
theorem live_of (h1 : ∀ u ys, u :: ys <:+ xs → ¬ Guess W (W.after ys) u) (h2 : c.2.1 ∉ (W.after xs).exposed)
    (h3 : c.2.2 ∉ (W.after xs).exposed)
    (h4 : ∀ n : Name F f, n.1 = c.1 → ∀ s, (c.2.1, .name n, .reveal s) ∉ (W.after xs).log) : Live c W xs :=
  fun u ys a => ⟨h1 u ys a, fun _ _ => ⟨fun b => h2 ((later_after a).exposed b), fun b => h3
      ((later_after a).exposed b)⟩,
    fun x e b d => by
      subst e
      exact ((logs_reveal b).later (later_after a)).elim h2 (h4 _ d _)⟩
theorem link_mem {σ : Scene F w.τ} (ht : Sane W σ) {r : w.τ.Run} {i j} (h : Sent σ r i) (hj : (r.2 j).isSome)
    (ne : i ≠ j) :
    (r.1.1, i, j) ∈ links w.toCore := by
  obtain ⟨d, h⟩ := h
  obtain ⟨r', e, a⟩ := ht.deal _ _ _ h
  cases e
  obtain ⟨n, e, -, b⟩ := ht.join _ _ _ (ht.named _ _ _ h r.1 rfl)
  cases e
  exact mem_filter.2 ⟨mem_univ _, b, (ht.author _ _ _ h).1, (a _ _ (Option.isSome_iff_exists.1 hj).choose_spec).1, ne⟩
theorem bad_cases (h : Bad kem y xs) : (∃ c ∈ links w.toCore, Hit kem c y xs) ∨
    (∃ u ys, u :: ys <:+ xs ∧ Guess (RW kem y) ((RW kem y).after ys) u) ∨ ∃ u ys, u :: ys <:+ xs ∧ Stray kem y ys u :=
        by
  obtain ⟨u, ys, h1, h2⟩ := h
  by_cases hg : ∃ u ys, u :: ys <:+ xs ∧ Guess (RW kem y) ((RW kem y).after ys) u
  · exact .inr (.inl hg)
  have ng : ∀ v zs, v :: zs <:+ u :: ys → ¬ Guess (RW kem y) ((RW kem y).after zs) v :=
    fun v zs a b => hg ⟨v, zs, a.trans h1, b⟩
  have ht := tidy_after (W := RW kem y) (xs := ys)
  have ht' := tidy_after (W := RW kem y) (xs := u :: ys)
  rcases u with (_ | _ | ⟨j, x⟩ | _) | (⟨r, i, s⟩ | _ | _ | _ | _) | ⟨r, b, i, j, κ⟩ | _ <;> try exact h2.elim
  · obtain ⟨a1, a2, i, a3, ne, a4, a5⟩ := h2
    have md := logs_deal ht a1 (.inl a2)
    have ex := exposed_step (W := RW kem y) (σ := (RW kem y).after ys) (u := .act (.round j x)) nofun
    refine .inl ⟨_, link_mem ht' md (by rw [a4]; rfl) ne, _, h1, live_of ng ?_ ?_ fun n e s d => ?_, _, rfl, md,
      by rw [a4]; rfl, .inl a5⟩
    · exact ex ▸ fun d => a1.2.1 (ht.exposed.2 d)
    · exact ex ▸ a3
    · rcases new_reveal d with d | ⟨x', e1, e2, -⟩
      · rcases (ht.mem j).place _ _ d n rfl with p | p
        · exact p.ne e
        · cases a2.1.symm.trans (p.2.2 rfl)
      · cases e1
        obtain ⟨m, -, e3⟩ := round_deals (x := fil _ x) a2
        cases congrArg (Option.map fun o => o.1.last) (e3.symm.trans
          (round_reveals (q := (RW kem y).plan (.act (.round j x))) (e := envOf w y.1.1 j) e2.2))
  · exact absurd ⟨(r.1, i), by rw [h2.1]; rfl, h2.2⟩ (ng _ _ List.suffix_rfl)
  obtain ⟨a1, a2, a3, a4⟩ := h2
  by_cases md : i ≠ j ∧ Sent ((RW kem y).after ys) r i
  · obtain ⟨ne, d, hd⟩ := md
    obtain ⟨r', e, a5⟩ := ht.deal _ _ _ hd
    cases e
    have jn := (a5 _ _ a1).2.resolve_left fun b => a3 (.inl b)
    have shut : ∀ p t b, (p, t, b) ∈ ((RW kem y).after ys).log → ctxName t = some r.1 →
        ¬ (RW kem y).Read ((RW kem y).after ys) r.1 p → ∀ n : Name F f, n.1 = r.1.1 → ∀ s,
        (p, .name n, .reveal s) ∉ ((RW kem y).after ys).log := fun p t b h1 h2 h3 n e s h4 =>
      h3 (ht.one_name h4 h1 rfl h2 e ▸ ht.read (.inr h4))
    refine .inl ⟨(r.1.1, i, j), link_mem ht ⟨d, hd⟩ (by rw [a1]; rfl) ne, _, h1, live_of ng (fun b => a2 (.inl b))
      (fun b => a3 (.inl b)) (shut _ _ _ hd rfl a2), r, rfl, ⟨d, hd⟩, by rw [a1]; rfl,
      .inr ⟨_, _, rfl, fun ⟨p, hp, b⟩ => ?_, congrArg some a4.symm⟩⟩
    rcases mem_insert.1 hp with rfl | hp
    · exact b.elim (fun b => a2 (.inl b)) fun ⟨X, s, b⟩ => shut _ _ _ hd rfl a2 (_, X) rfl s b
    · cases mem_singleton.1 hp
      exact b.elim (fun b => a3 (.inl b)) fun ⟨X, s, b⟩ => shut _ _ _ jn rfl a3 (_, X) rfl s b
  · refine .inr (.inr ⟨_, _, h1, r, b, i, j, κ, _, rfl, a1, ⟨a2, not_and.1 md, fun e => ?_⟩, a4⟩)
    obtain ⟨s, t, rfl⟩ := List.append_of_mem e
    have := List.suffix_append s (KCall.peek (.coins (r, i, y.1.1 r.1 i, j)) :: t)
    exact ng _ t (this.trans (List.suffix_cons _ _)) ⟨(r.1, i), rfl, fun b =>
      a2 (b.later (later_after ((List.suffix_cons _ _).trans this)))⟩
variable (kem) in
/-- The added terms, with each advantage taken with its sign. -/
def signedSum (N q n : ℕ) (γ : ℝ) (𝒜 : KAdversary w.toCore Sd Cn α) : ℝ :=
  ∑ c ∈ links w.toCore, (kem.cca (toCca kem c 𝒜) true - kem.cca (toCca kem c 𝒜) false + kem.fails +
    2 * (q + 2 * (N + 1) ^ 2 * n) / Fintype.card K) + 2 * q / Fintype.card Bs + q * γ
theorem bad_signed {B η} (hw : w.Ok N B η) (hγ : Spread kem γ) (𝒜 : KAdversary w.toCore Sd Cn α) (q n : ℕ)
    (hq : 𝒜.Calls (fun _ => true) q) (hn : 𝒜.Calls roundCall n) :
    (Tree.prob (krep kem) 𝒜 fun _ => Bad kem).toReal ≤ signedSum kem N q n γ 𝒜 := by
  refine (Tree.toReal_mono' _ _ fun _ _ _ => bad_cases).trans ((Tree.toReal_or' _ _ _ _).trans ?_)
  rw [signedSum, add_assoc]
  refine add_le_add ?_ ((Tree.toReal_or' _ _ _ _).trans (add_le_add (guess_le 𝒜 q hq) (stray_le hw hγ 𝒜 q hq)))
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => Tree.prob_ne_top _ _ _)
    (Tree.prob_exists_le (krep kem) 𝒜 (links w.toCore) fun c _ => Hit kem c)).trans ?_
  rw [ENNReal.toReal_sum fun _ _ => Tree.prob_ne_top _ _ _]
  exact sum_le_sum fun c _ => link_le hw.sizes.2.1 𝒜 q n hq hn
theorem bad_le {B η} (hw : w.Ok N B η) (hγ : Spread kem γ) (𝒜 : KAdversary w.toCore Sd Cn α) (q n : ℕ)
    (hq : 𝒜.Calls (fun _ => true) q) (hn : 𝒜.Calls roundCall n) :
    (Tree.prob (krep kem) 𝒜 fun _ => Bad kem).toReal ≤ added kem N q n γ 𝒜 :=
  (bad_signed hw hγ 𝒜 q n hq hn).trans (by
    unfold signedSum added
    gcongr
    exact le_abs_self _)
end Seed.Phase.Real
