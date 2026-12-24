import Rime.Mldsa87.Proof.HashBytes.HalfSeed
import Rime.Mldsa87.Proof.KeyGeneration.ShellEufSeed
import Rime.Mldsa87.Proof.KeyGeneration.ShellInvStep
import Rime.Mldsa87.Proof.KeyGeneration.ShellText
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Whole.Halving
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.Keygen.Shell
variable {G : Setting} {T : Signer G} {α : Type}
def seen : Final T := fun f s => (fun g => decide (g.isSome ∧ Half f.recoveryData.publicValues.rho)) <$> Whole.found f s
def marked : Final T := fun f s => (fun g => decide (Marked s ∨ g.isSome ∧ Half f.recoveryData.publicValues.rho)) <$> Whole.found f s
def dawn (T : Signer G) : X T ((Party G → Option G.W.identity.VK) × State T) := do
  let seed ← sample (unif (Party G → Key))
  let xi ← each G.n fun i => if Honest i then (H (T := T) (.identity (seed i))).run else pure none
  let vk := fun i => (xi i).map fun x => (G.W.identity.gen x).1
  pure (vk, ⟨seed, vk, none, [], [], [], fun _ => T.empty, []⟩)
theorem plain_on (c : Final T) : plain c = Game.on Ora.law (dawn T) Mldsa87.answer c := rfl
theorem fixed_second {Z Z₀ : Type} {V : Z → Type} {V₀ : Z₀ → Type} (g : (z : Z₀ ⊕ Z) → Two V₀ V z) (p : Prog Z V α) :
    fixed g (second p) = fixed (fun z => g (.inr z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
def kept : (x : Call T) → x.Reply → Option (RecoveryData G) → Option (RecoveryData G)
  | .recover _ r, b, o => if b.1 ∧ Half r.publicValues.rho then o.or (some r) else o
  | _, _, o => o
theorem nest_rec (x : Call T) (o : Option (RecoveryData G)) (t : State T) :
    Law.nest (toRec T).host (Hop.under Nothing Mldsa87.answer) x (o, t) = (fun r => (r.1, kept x r.1 o, r.2)) <$> second (Mldsa87.answer x t) := by
  cases x <;> exact LawfulMonad.bind_assoc (m := Prog _ _) (second (Mldsa87.answer _ t)) _ _
theorem fixed_found (g : (z : Ora T) → z.Ans) (f : Forgery G) (s : State T) : fixed g (Whole.found f s) =
    .pure (s.description.bind fun p => if Checks g p f.recoveryData then some (groupOf g p f.recoveryData) else none) := by
  unfold Whole.found
  cases s.description with
  | none => rfl
  | some p => exact (fixed_eval g (plain_noDraw (pl_check ..))).trans (congrArg _ (eval_check ..))
def Holding (g : (z : Ora T) → z.Ans) (s : State T) (o : Option (RecoveryData G)) : Prop :=
  (Marked s → o.isSome) ∧ ∀ r ∈ o, Half r.publicValues.rho ∧ ∃ p ∈ s.description, Checks g p r
theorem holding (g : (z : Ora T) → z.Ans) (x : Call T) {s : State T} {o} (h : Holding g s o) :
    ∀ y ∈ (fixed g (Mldsa87.answer x s)).support, Holding g y.2 (kept x y.1 o) := by
  by_cases c : ∃ i r, x = .recover i r
  · obtain ⟨i, r, rfl⟩ := c
    have no : Holding g s (kept (T := T) (.recover i r) (false, []) o) := by simpa [kept] using h
    simp only [Mldsa87.answer]
    split
    · rename_i p hp
      split_ifs
      · rw [fixed_bind, fixed_eval g (plain_noDraw (pl_recover ..)), PMF.pure_bind, eval_recover, fixed_map]
        intro y hy; obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; clear hy
        split_ifs with k
        · generalize e : ((Hop.eval g (unbox (T := T) (s.seed i) (gidOf g p r.view r.publicValues) (number i) (r.certifications i).1).run).bind fun y =>
            (Hop.eval g (load (T := T) r.publicValues i (keys y)).run).map (groupOf g p r, ·)) = u
          cases u with
          | none => simpa [Holding, Marked, kept] using h
          | some a =>
            have ea : a.1.rho = r.publicValues.rho := by
              obtain ⟨y, -, e⟩ := Option.bind_eq_some_iff.1 e
              obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 e; rfl
            by_cases hf : Half r.publicValues.rho
            · simp only [kept, Option.isSome_some, hf, and_self, if_true]
              refine ⟨fun _ => by cases o <;> rfl, fun r' e' => ?_⟩
              cases o with
              | none => cases e'; exact ⟨hf, p, hp, k⟩
              | some r'' => cases e'; exact h.2 _ rfl
            · simp only [kept, hf, and_false, if_false]
              refine ⟨fun ⟨b, hb, m⟩ => h.1 ?_, h.2⟩
              rcases List.mem_append.1 hb with hb | hb
              · exact ⟨b, hb, m⟩
              · obtain rfl := List.mem_singleton.1 hb; exact (hf (ea ▸ m)).elim
        · simpa [Holding, Marked, kept] using h
      · intro y hy; obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact no
    · intro y hy; obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact no
  have k (b) : kept x b o = o := by cases x <;> first | rfl | exact (c ⟨_, _, rfl⟩).elim
  have l : Leaves (fun r => r.2.signers = s.signers ∧ ∀ p ∈ s.description, r.2.description = some p) (Mldsa87.answer x s) := by
    cases x
    case recover => exact (c ⟨_, _, rfl⟩).elim
    case name p =>
      show (_ : State T).signers = _ ∧ _
      split_ifs with e
      · exact ⟨rfl, fun p hp => by rw [e.1] at hp; cases hp⟩
      · exact ⟨rfl, fun _ h => h⟩
    all_goals simp only [Mldsa87.answer]
    all_goals repeat' split
    all_goals first
      | exact leaves_map _ fun _ => ⟨rfl, fun _ h => h⟩ | exact ⟨rfl, fun _ h => h⟩
      | exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => ⟨rfl, fun _ h => h⟩
  intro y hy
  obtain ⟨a, b⟩ := leaves_fixed g l y hy
  rw [k]
  exact ⟨fun m => h.1 (by unfold Marked at m ⊢; rwa [a] at m), fun r e => let ⟨u, p, hp, v⟩ := h.2 r e; ⟨u, p, b p hp, v⟩⟩
theorem avg_mapped {Z β : Type} {V : Z → Type} (g : (z : Z) → V z) (f : α → β) (p : Prog Z V α) (F : β → ENNReal) :
    avg (fixed g (f <$> p)) F = avg (fixed g p) fun y => F (f y) := by rw [fixed_map, avg_map]; rfl
theorem handed (tl : Tools) (hc : ∀ x, Countable (T.A x)) (B : Mldsa87.Attacker T) :
    (halved T).chance B ≤ (plain seen).chance ((toRec T).run B) := by
  have := countable_below hc
  have : ∀ z : Empty ⊕ Ora T, Countable (Two Nothing Ora.Ans z) := fun | .inl e => e.elim | .inr z => this (.inl z)
  rw [show halved T = plain marked from rfl, plain_on, plain_on, comp_on, ← on_via (ν := Ora.law) (ν' := laws (toRec T).ν Ora.law)
    (V' := Two Nothing Ora.Ans) (fun z => call (Sum.inr z)) fun p => tl.tables.1 _ _ _ _ (Two Nothing Ora.Ans) Ora.law (laws (toRec T).ν Ora.law) Sum.inr (fun _ v => v) p
      Sum.inr_injective fun _ => PMF.map_id _]
  refine on_le _ (fun g s t => s = t.2 ∧ Holding (fun z => g (.inr z)) s t.1) (fun g F F' h => ?_) (fun g x s t F F' e h => ?_)
    (fun g f s t e => ?_) B
  · show avg (fixed g (second (dawn T))) F ≤
      avg (fixed g ((fun y : _ × State T => (y.1, (none : Option (RecoveryData G)), y.2)) <$> second (dawn T))) F'
    refine le_of_le_of_eq ?_ (avg_mapped ..).symm
    rw [fixed_second]
    refine avg_le_avg fun y hy => h y.1 y.2 (none, y.2) ⟨rfl, ?_⟩
    have l : Leaves (fun y => y.2.signers = []) (dawn T) := leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => rfl
    exact ⟨fun ⟨a, ha, _⟩ => (by rw [leaves_fixed _ l y hy] at ha; cases ha), fun _ e => by cases e⟩
  · obtain ⟨o, t⟩ := t; obtain ⟨rfl, e⟩ := e
    refine le_of_le_of_eq ?_ ((congrArg (fun p => avg (fixed g p) F') (nest_rec x o s)).trans (avg_mapped ..)).symm
    show avg (fixed g (second _)) F ≤ _
    rw [fixed_second]
    exact avg_le_avg fun y hy => h y.1 y.2 (kept x y.1 o, y.2) ⟨rfl, holding _ x e y hy⟩
  · obtain ⟨o, t⟩ := t; obtain ⟨rfl, e⟩ := e
    show fixed g (second (marked f s)) true ≤ fixed g (second (seen { f with recoveryData := o.getD f.recoveryData } s)) true
    simp only [fixed_second, marked, seen, fixed_map, fixed_found, PMF.pure_map, PMF.pure_apply]
    cases o with
    | none =>
      have : ¬ Marked s := fun m => by cases e.1 m
      simp [this]
    | some r =>
      obtain ⟨u, p, hp, k⟩ := e.2 r rfl
      have hp : s.description = some p := hp
      simp only [Option.getD_some, hp, Option.bind_some, if_pos k, u, Option.isSome_some, and_self, decide_true, if_true]
      split_ifs <;> simp
end Rime.Mldsa87.Whole.Halving
