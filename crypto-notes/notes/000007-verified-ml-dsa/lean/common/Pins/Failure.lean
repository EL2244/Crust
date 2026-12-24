import Complete.PermStmt
import Leaky.Shows
import OnProgram.VerifyMath
/-! Each failure counts in the games of completeness. -/
namespace MlDsa.Pins
open Skel Skel.Dist Signer Classical
open Problems (bytesOf unifT)

attribute [local irreducible] Fips.verify in
theorem lost_of (O) (M : Octets) (w : World) : let pk g := (w.keys.getD g ([], [])).1
    let bad g m σ := Params.signs m ∧ ¬ Gives O (Fips.verify (pk g) m σ) (some true)
    (w.fault ∨ (∃ k ∈ w.keys, k.1 = []) ∨ (∃ g m σ, (g, false, m, σ) ∈ w.log ∧ bad g m σ) ∨ ∃ g μ σ, (g, true, μ, σ) ∈ w.log ∧
      (μ.length = 64 ∧ σ = [] ∨ Gives O (do hash .shake256 ((← hash .shake256 (pk g) 64) ++ M.nat) 64) μ ∧ bad g M.nat σ)) →
    Gives O (lost M w) true := by
  intro pk bad h
  let f := fun ((g, ext, m, σ) : Nat × Bool × Bytes × Bytes) =>
    let M' := if ext then M.nat else m
    ext && m.length == 64 && σ == [] || (!ext || m == Lang.stream O .shake256 (Lang.stream O .shake256 (pk g) 64 ++ M.nat) 64) && Params.signs M' &&
      PPf.verifyO O (pk g) M' σ != some true
  have a : Gives O (lost M w) (w.fault || w.keys.any (·.1 == []) || (w.log.map f).or) := Gives.bind (x := w.log.map f) (Orc.gives_mapM _ fun _ _ =>
    (Lang.hash_gives ..).bind ((Lang.hash_gives ..).bind ((PPf.gives_verify ..).bind rfl))) (by exact rfl)
  have v : ∀ g m σ, bad g m σ → Params.signs m = true ∧ PPf.verifyO O (pk g) m σ ≠ some true := fun g m σ b =>
    ⟨b.1, fun e => b.2 (e ▸ PPf.gives_verify O ..)⟩
  refine (show _ = true from ?_) ▸ a
  simp only [Bool.or_eq_true, List.any_eq_true, List.or, List.mem_map, beq_iff_eq]
  rcases h with h | h | ⟨g, m, σ, i, b⟩ | ⟨g, μ, σ, i, b | ⟨e, b⟩⟩
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr ⟨_, ⟨_, i, rfl⟩, by simp [f, v _ _ _ b]⟩
  · exact .inr ⟨_, ⟨_, i, rfl⟩, by simp [f, b.1, b.2]⟩
  · have := e.unique ((Lang.hash_gives ..).bind (Lang.hash_gives ..))
    exact .inr ⟨_, ⟨_, i, rfl⟩, by simp [f, v _ _ _ b, ← this]⟩
theorem empty_of (w : World) (h : w.fault ∨ (∃ k ∈ w.keys, k.1 = []) ∨
    ∃ g ext m, (g, ext, m, []) ∈ w.log ∧ if ext then m.length = 64 else Params.signs m) : empty w := by
  simp only [empty, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
  rcases h with h | h | ⟨g, ext, m, i, b⟩
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr ⟨_, i, by cases ext <;> simpa using b⟩
attribute [local irreducible] Fips.verify Fips.keyGen Fips.sign Fips.signMu PPf.keyO PPf.verifyO PPf.signMuO Lang.stream MlDsa.hash in
theorem trial_of (O) (A : Bytes × Bytes → Bytes × Seed) : ((trial fun k => .ret (A k)).run (fixed O) ()).Pr (·.1) =
    (unifT Seed).Pr fun ξ => ¬ ∃ k, Gives O (Fips.keyGen (bytesOf ξ)) (some k) ∧ (Params.signs (A k).1 →
      ∃ σ, Gives O (Fips.sign k.2 (A k).1 (bytesOf (A k).2)) (some σ) ∧ Gives O (Fips.verify k.1 (A k).1 σ) (some true)) := by
  rw [trial, Prog.run, Dist.Pr, E_bind]
  refine E_congr _ fun ξ => Gives.E_run (x := decide _) ?_ () _
  have a := PPf.gives_keyGen O (bytesOf ξ)
  refine a.bind ?_
  cases e : PPf.keyO O (bytesOf ξ) with
  | none => exact decide_eq_true fun ⟨_, h, _⟩ => nomatch (e ▸ a).unique h
  | some k =>
    rw [e] at a
    have r : ∀ p : Bytes × Bytes → Prop, (∃ k', Gives O (Fips.keyGen (bytesOf ξ)) (some k') ∧ p k') ↔ p k :=
      fun p => ⟨fun ⟨_, h, z⟩ => Option.some.inj (a.unique h) ▸ z, fun z => ⟨k, a, z⟩⟩
    simp only [r]
    simp only [Orc.bind_eq, Orc.ret_bind]
    cases s : Params.signs (A k).1
    · simp; rfl
    obtain ⟨v, -, b, -⟩ := (View.shown O).2 false false (A k).1 k.2 (bytesOf (A k).2)
    rw [if_neg (by decide)] at b
    rw [if_neg (by decide)]
    refine b.bind ?_
    cases v with
    | none => exact decide_eq_true fun h => have ⟨_, h, _⟩ := h rfl; nomatch b.unique h
    | some σ =>
      have c := PPf.gives_verify O k.1 (A k).1 σ
      refine c.bind ?_
      show _ = _
      rw [Bool.eq_iff_iff, decide_eq_true_iff, bne_iff_ne]
      exact ⟨fun h z => h fun _ => ⟨σ, b, z ▸ c⟩, fun h z => have ⟨_, x, y⟩ := z rfl; h (c.unique (Option.some.inj (b.unique x) ▸ y))⟩
end MlDsa.Pins
