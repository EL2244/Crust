import MoulinTables.Proof.Engine.Opened.StepMemory
import MoulinTables.Proof.Engine.Opened.StepFed

/-! # The first draws of the layer, in each order -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Opened.Step
open Finset Function Classical Common Common.Prog SeedEngine SeedEngine.Setting SeedEngine.Specified
open Setup.Setting (Serves)
open MoulinCores.Run.Enters (passing)

section General
variable {Q Z α β γ δ ε ζ η : Type} {R : Q → Type} {V : Z → Type}
theorem map_aside (ν : (z : Z) → PMF (V z)) (f : α → β) (x : Prog (Q ⊕ Z) (Two R V) α) : f <$> aside ν x = aside ν (f <$> x) := by
  simp only [aside, serve_map, Functor.map_map]
theorem aside_sample (ν : (z : Z) → PMF (V z)) (l : PMF α) (f : α → Prog (Q ⊕ Z) (Two R V) β) :
    aside ν (sample l >>= f) = sample l >>= fun a => aside ν (f a) := rfl
theorem aside_aside_sample {Z' : Type} {V' : Z' → Type} (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (l : PMF α)
    (f : α → Prog ((Q ⊕ Z) ⊕ Z') (Two (Two R V) V') β) : aside ν (aside ν' (sample l >>= f)) = sample l >>= fun a => aside ν (aside ν' (f a)) := rfl
/-- At most 25 holders have at most `2^23` sets of one size. -/
theorem sets_le {n : ℕ} (h : n ≤ 25) (f : ℕ) : Fintype.card (Sets (Fin n) f) ≤ 2 ^ 23 := by
  have : Fintype.card (Sets (Fin n) f) = n.choose f := by simpa using Fintype.card_finset_len (α := Fin n) f
  exact this.trans_le (((Nat.choose_le_choose f h).trans (Nat.choose_le_middle f 25)).trans (by decide))
theorem law_sample (E : Env Q R) (l : PMF α) (f : α → Prog Q R β) : E.law (sample l >>= f) = l.bind fun a => E.law (f a) := by
  simp only [Env.law, lawWith_sample_seq, PMF.map_bind]
  exact PMF.bind_comm ..
theorem perm (a : PMF α) (b : PMF β) (c : PMF γ) (d : PMF δ) (e : δ → PMF ε) (M : δ → ε → β → α → γ → PMF ζ) :
    (a.bind fun k => b.bind fun v => c.bind fun u => d.bind fun x => (e x).bind fun w => M x w v k u) =
      d.bind fun x => (e x).bind fun w => b.bind fun v => a.bind fun k => c.bind fun u => M x w v k u := by
  have t (f : δ → ε → PMF ζ) : (d.bind fun x => (e x).bind (f x)) = (d.bind fun x => (e x).map (x, ·)).bind fun y => f y.1 y.2 := by
    simp only [PMF.bind_bind, PMF.bind_map, comp_def]
  simp only [t]
  generalize (d.bind fun x => (e x).map (x, ·)) = j
  rw [PMF.bind_comm a b]
  simp only [PMF.bind_comm c j, PMF.bind_comm a j, PMF.bind_comm b j]
end General

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} {τ ρ : Type}
/-- Uniform streams with a uniform part put in are uniform. -/
theorem put_unif [Fintype ρ] [Nonempty ρ] (put : G.Table → ρ → G.Dg → G.Sets → G.Stream) (get : (G.Dg → G.Sets → G.Stream) → ρ)
    (get_put : ∀ k r, get (put k r) = r) (put_get : ∀ k, put k (get k.src) = k.src) (put_put : ∀ k k' r r', k'.src = put k r → put k' r' = put k r') :
    ((unif G.Table).bind fun k => (unif ρ).map (put k)) = unif (G.Dg → G.Sets → G.Stream) := by
  let e : G.Table × ρ ≃ G.Table × ρ := ⟨fun x => ({ x.1 with src := put x.1 x.2 }, get x.1.src), fun x => ({ x.1 with src := put x.1 x.2 }, get x.1.src),
    fun x => by simp only [get_put, put_put x.1 { x.1 with src := put x.1 x.2 } x.2 _ rfl, put_get],
    fun x => by simp only [get_put, put_put x.1 { x.1 with src := put x.1 x.2 } x.2 _ rfl, put_get]⟩
  let e' : G.Table × (G.Dg → G.Sets → G.Stream) ≃ G.Table × (G.Dg → G.Sets → G.Stream) :=
    ⟨fun x => ({ x.1 with src := x.2 }, x.1.src), fun x => ({ x.1 with src := x.2 }, x.1.src), fun _ => rfl, fun _ => rfl⟩
  refine ext_mean fun φ => ?_
  have a := mean_unif_equiv e fun x => φ x.1.src
  have b := mean_unif_equiv e' fun x => φ x.2
  rw [mean_unif_prod, mean_unif_prod] at a b
  simp only [mean_const, e, e', Equiv.coe_fn_mk] at a b
  rw [mean_bind]
  simp only [mean_map]
  exact a.trans b
variable {B : Type} {RB : B → Type} (T : Serves G S.short P) (X : G.Profile) (I : Intake G) (M : G.Program → G.Matching)
  (opens : B → Option (P.Id × P.H × P.Terms)) {Z : P.Simulator B RB}
theorem first_holds (m : Memory G τ) {u} (hu : u ∈ (first S Z).support) {h : τ} (n : ¬ m.fixed h) : m.Holds h (u.2.2.1, u.2.2.2, fun _ => none) := by
  obtain ⟨_, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
  obtain ⟨_, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
  obtain ⟨_, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu
  exact ⟨nofun, ⟨iff_of_false n nofun, fun _ a => absurd rfl a⟩, nofun⟩
variable {T X I M opens} in
theorem late_same {A A' : Caller S P B RB Prop} (e : A.Same A') : late X M (opened T X I M opens Z A) = late X M (opened T X I M opens Z A') := by
  simp only [late, opened_eq]
  exact congrArg (fun x : PMF Prop => (x True).toReal) (congrArg _ (funext fun k =>
    ((Prog.Same.right _ fun u => (e.serve _ _).map _).via _).env_law _))
/-- The late world, with the first draws in front and entries handed in at the call. -/
theorem late_passing [Subsingleton (G.Read → G.Entry)] (y₀ : G.Read → G.Entry) (A : Caller S P B RB Prop) : late X M (opened T X I M opens Z A) =
    (((unif (G.Dg → G.Sets → G.Stream)).bind fun k => (first S Z).bind fun u => (func X M).law ((Prod.fst <$> A.serve
      (fun c s => (lay T X I M opens Z u.1 u.2.1 c s).via (plain k)) (u.2.2.1, u.2.2.2, fun _ => none)).via (passing y₀))) True).toReal := by
  simp only [late, opened_eq, via_bind, via_sample, law_sample, law_passing X M I T opens _ _ y₀]

end MoulinTables.Opened.Step
