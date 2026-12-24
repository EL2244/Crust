import Rime.Estimates.Repair.Proof.HashBytes.CleanKeep
import Rime.Estimates.Repair.Proof.HashBytes.HalfSeed
import Rime.Estimates.Repair.Proof.HashBytes.Plan
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellEufSeed
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvStep
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Whole.Halving
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Still.Keygen.Shell (Checks groupOf eval_check eval_recover eval_need eval_test pl_check pl_test pl_recover plain_noDraw leaves_fixed countable_below)
open Rime.Estimates.Repair.Moves.Seed.AnyEnd (End ended)
variable {G : Setting} {T : Signer G} {α β : Type}
theorem fixed_second {Z Z₀ : Type} {V : Z → Type} {V₀ : Z₀ → Type} (g : (z : Z₀ ⊕ Z) → Two V₀ V z) (p : Prog Z V α) :
    fixed g (second p) = fixed (fun z => g (.inr z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
theorem avg_mapped {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (f : α → β) (p : Prog Z V α) (F : β → ENNReal) :
    avg (fixed g (f <$> p)) F = avg (fixed g p) fun y => F (f y) := by rw [fixed_map, avg_map]; rfl
def checked (f : Forgery G) (o : Option (Description G)) : X T (Option (Group G)) := o.elim (pure none) fun p => (check p f.recoveryData).run
def seen : End T := fun f o => (fun g => decide (g.isSome ∧ Half f.recoveryData.publicValues.rho)) <$> checked f o
def marked (f : Forgery G) (s : State T) : X T Bool :=
  (fun g => decide (Marked s ∨ g.isSome ∧ Half f.recoveryData.publicValues.rho)) <$> checked f s.description
variable (g : (z : Ora T) → z.Ans)
theorem fixed_checked (f : Forgery G) (o : Option (Description G)) : fixed g (checked (T := T) f o) =
    .pure (o.bind fun p => if Checks g p f.recoveryData then some (groupOf g p f.recoveryData) else none) := by
  cases o with
  | none => rfl
  | some p => exact (fixed_eval g (plain_noDraw (pl_check ..))).trans (congrArg _ (eval_check ..))
theorem fixed_then {p : Y T α} (h : NoDraw p.run) (f : α → Y T β) :
    fixed g (p >>= f).run = (Hop.eval g p.run).elim (.pure none) fun a => fixed g (f a).run := by
  refine (fixed_bind (g := g) p.run _).trans ?_
  rw [fixed_eval g h, PMF.pure_bind]; cases Hop.eval g p.run <;> rfl
theorem after_check {o : Option (Description G)} {c : Prop} {r : RecoveryData G} {k : Description G → Group G → Y T β} {P : β → Prop}
    (h : ∀ p, Yields P (k p (groupOf g p r))) :
    ∀ y ∈ (fixed g (need o >>= fun p => test c >>= fun _ => check p r >>= k p : Y T β).run).support,
      ∀ b ∈ y, P b ∧ ∃ p ∈ o, Checks g p r := by
  intro y hy b hb
  have no (h : y ∈ (PMF.pure none).support) : False := by cases (PMF.mem_support_pure_iff ..).1 h; cases hb
  rw [fixed_then g (p := need o) trivial, eval_need] at hy
  cases o with
  | none => exact (no hy).elim
  | some p =>
  rw [Option.elim_some, fixed_then g (plain_noDraw (pl_test c)), eval_test] at hy
  split_ifs at hy
  · rw [Option.elim_some, fixed_then g (plain_noDraw (pl_check ..)), eval_check] at hy
    split_ifs at hy with u
    · exact ⟨leaves_fixed g (h p) y hy b hb, p, rfl, u⟩
    · exact (no hy).elim
  · exact (no hy).elim
def Moved (x : Call T) (s : State T) (y : x.Reply × State T) : Prop :=
  (∀ p ∈ s.description, y.2.description = some p) ∧ (∀ r ∈ accepted x y.1, ∃ p ∈ s.description, Checks g p r) ∧
  ∀ a ∈ y.2.signers, a ∈ s.signers ∨ ∃ r ∈ accepted x y.1, a.1.rho = r.publicValues.rho
variable [M : Caps]
theorem moved (x : Call T) (s : State T) : ∀ y ∈ (fixed g (Repair.answer x s)).support, Moved g x s y := by
  have no (b : x.Reply) (e : accepted x b = none) : Moved g x s (b, s) :=
    ⟨fun _ h => h, fun _ h => (by rw [e] at h; cases h), fun _ => .inl⟩
  have calm (h : ∀ b, accepted x b = none) (l : Leaves (fun r => r.2.signers = s.signers ∧ ∀ p ∈ s.description, r.2.description = some p)
      (Repair.answer x s)) : ∀ y ∈ (fixed g (Repair.answer x s)).support, Moved g x s y := fun y hy =>
    let ⟨a, b⟩ := leaves_fixed g l y hy
    ⟨b, fun _ k => (by rw [h] at k; cases k), fun _ m => .inl (a ▸ m)⟩
  have k : s.signers = s.signers ∧ ∀ p ∈ s.description, s.description = some p := ⟨rfl, fun _ h => h⟩
  cases x with
  | recover i r =>
    rw [Repair.answer.eq_def]; dsimp only
    split
    · rename_i p hp
      split_ifs
      · rw [fixed_bind, fixed_eval g (plain_noDraw (pl_recover ..)), PMF.pure_bind, fixed_map]
        intro y hy; obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; clear hy
        have u : ∀ a ∈ Hop.eval g (recover (T := T) p (s.seed i) i r).run, Checks g p r ∧ a.1.rho = r.publicValues.rho := by
          rw [eval_recover]; intro a e; split_ifs at e with u
          · obtain ⟨y, -, e⟩ := Option.bind_eq_some_iff.1 e
            obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨u, rfl⟩
          · cases e
        revert u b; generalize Hop.eval g (recover (T := T) p (s.seed i) i r).run = o; intro b u
        cases o with
        | none => exact ⟨fun _ h => h, fun _ h => (by cases h), fun _ m => .inl (by simpa using m)⟩
        | some a =>
          exact ⟨fun _ h => h, fun _ h => (by cases h; exact ⟨p, hp, (u a rfl).1⟩), fun _ m =>
            (List.mem_append.1 m).imp id fun m => ⟨r, rfl, by cases List.mem_singleton.1 m; exact (u a rfl).2⟩⟩
      · intro y hy; cases (PMF.mem_support_pure_iff ..).1 hy; exact no _ rfl
    · intro y hy; cases (PMF.mem_support_pure_iff ..).1 hy; exact no _ rfl
  | publish n r q =>
    rw [Repair.answer.eq_def]; dsimp only; rw [fixed_map]
    intro y hy; obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; clear hy
    cases o with
    | none => exact no _ rfl
    | some b =>
      obtain ⟨u, v⟩ := after_check g (P := fun b => b.2.signers = s.signers ∧ ∀ p ∈ s.description, b.2.description = some p)
        (fun _ => yields_then fun _ => yields_then fun _ => yields_pure (by exact k)) _ ho b rfl
      exact ⟨u.2, fun _ h => (by cases h; exact v), fun _ m => .inl (u.1 ▸ m)⟩
  | take n r q l =>
    rw [Repair.answer.eq_def]; dsimp only; rw [fixed_map]
    intro y hy; obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; clear hy
    cases o with
    | none => exact no _ rfl
    | some b =>
      obtain ⟨u, v⟩ := after_check g (P := fun b => b.2.signers = s.signers ∧ ∀ p ∈ s.description, b.2.description = some p)
        (fun _ => yields_then fun _ => yields_then fun _ => yields_then fun _ => yields_then fun _ => yields_then fun _ => by
          split
          · exact yields_lift fun _ => k
          · exact yields_pure k) _ ho b rfl
      exact ⟨u.2, fun _ h => (by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact v), fun _ m => .inl (u.1 ▸ m)⟩
  | reload n r q c =>
    rw [Repair.answer.eq_def]; dsimp only; simp only [reopen, LawfulMonad.bind_assoc, pure_bind]; rw [fixed_map]
    intro y hy; obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; clear hy
    cases o with
    | none => exact no _ rfl
    | some b =>
      obtain ⟨u, v⟩ := after_check g (P := fun b : (Bool × Bytes) × State T => b.2.description = s.description ∧
          ∀ a ∈ b.2.signers, a ∈ s.signers ∨ b.1.1 ∧ a.1.rho = r.publicValues.rho)
        (fun _ => yields_then fun _ => yields_then fun _ => yields_lift fun a => ⟨rfl, fun _ m => (List.mem_append.1 m).imp id fun m => by
          cases a with
          | none => cases m
          | some a => cases List.mem_singleton.1 m; exact ⟨rfl, rfl⟩⟩) _ ho b rfl
      refine ⟨fun _ h => u.1.trans h, fun _ h => ?_, fun a m => (u.2 a m).imp id fun e => ⟨r, if_pos e.1, e.2⟩⟩
      simp only [accepted] at h; split_ifs at h
      · cases h; exact v
      · cases h
  | name p =>
    refine calm (fun _ => rfl) ?_
    show (_ : State T).signers = _ ∧ _
    split_ifs with e
    · exact ⟨rfl, fun p hp => by rw [e.1] at hp; cases hp⟩
    · exact k
  | _ =>
    refine calm (fun _ => rfl) ?_
    rw [Repair.answer.eq_def]; dsimp only
    repeat' first
      | exact k | exact leaves_map _ fun _ => k | exact leaves_after fun _ => leaves_map _ fun _ => k | apply leaves_if | split
omit M in
def kept (x : Call T) (b : x.Reply) (o : Option (RecoveryData G)) : Option (RecoveryData G) :=
  ((accepted x b).filter (Half ·.publicValues.rho)).elim o fun r => o.or (some r)
def Holding (s : State T) (o : Option (RecoveryData G)) : Prop :=
  (Marked s → o.isSome) ∧ ∀ r ∈ o, Half r.publicValues.rho ∧ ∃ p ∈ s.description, Checks g p r
theorem holding (x : Call T) {s : State T} {o} (h : Holding g s o) :
    ∀ y ∈ (fixed g (Repair.answer x s)).support, Holding g y.2 (kept x y.1 o) := fun y hy => by
  obtain ⟨a, b, c⟩ := moved g x s y hy
  have old : ∀ r ∈ o, Half r.publicValues.rho ∧ ∃ p ∈ y.2.description, Checks g p r := fun r e =>
    let ⟨u, p, hp, v⟩ := h.2 r e; ⟨u, p, a p hp, v⟩
  unfold kept
  cases e : (accepted x y.1).filter (Half ·.publicValues.rho) with
  | none =>
    refine ⟨fun ⟨z, hz, m⟩ => h.1 ((c z hz).elim (fun k => ⟨z, k, m⟩) fun ⟨r, hr, k⟩ => ?_), old⟩
    rw [Option.mem_def.1 hr] at e; simp [← k, m] at e
  | some r =>
    obtain ⟨hr, u⟩ := Option.filter_eq_some_iff.1 e
    refine ⟨fun _ => by cases o <;> rfl, fun r' e' => ?_⟩
    cases o with
    | none => cases e'; obtain ⟨p, hp, k⟩ := b r hr; exact ⟨of_decide_eq_true u, p, a p hp, k⟩
    | some r'' => cases e'; exact old _ rfl
omit g
theorem nest_rec (x : Call T) (o : Option (RecoveryData G)) (t : State T) : Law.nest (toRec T).host (Hop.under Nothing Repair.answer) x (o, t) =
    (fun r => (r.1, kept x r.1 o, r.2)) <$> second (Repair.answer x t) :=
  LawfulMonad.bind_assoc (m := Prog _ _) (second (Repair.answer _ t)) _ _
def dawn (T : Signer G) : X T ((Party G → Option G.W.identity.VK) × State T) := do
  let seed ← sample (unif (Party G → Key)); let more ← sample (unif (Fin M.devices → Key))
  let xi ← each G.n fun i => if Honest i then (H (T := T) (.identity (seed i))).run else pure none
  let vk := fun i => (xi i).map fun x => (G.W.identity.gen x).1
  pure (vk, ⟨seed, vk, none, [], [], [], fun _ => T.empty, [], fun k => if h : k < M.devices then more ⟨k, h⟩ else 0, [], [], [], [], 0⟩)
theorem handed (tl : Tools) (hc : ∀ x, Countable (T.A x)) (B : Repair.Attacker T) :
    (halved T).chance B ≤ (ended seen).chance ((toRec T).run B) := by
  have := countable_below hc
  have : ∀ z : Empty ⊕ Ora T, Countable (Two Nothing Ora.Ans z) := fun | .inl e => e.elim | .inr z => this (.inl z)
  rw [show halved T = Game.on Ora.law (dawn T) Repair.answer marked from rfl,
    show ended seen = Game.on Ora.law (dawn T) Repair.answer fun f s => seen f s.description from rfl, comp_on,
    ← on_via (ν := Ora.law) (ν' := laws (toRec T).ν Ora.law) (V' := Two Nothing Ora.Ans) (fun z => call (Sum.inr z)) fun p =>
      tl.tables.1 _ _ _ _ (Two Nothing Ora.Ans) Ora.law (laws (toRec T).ν Ora.law) Sum.inr (fun _ v => v) p
        Sum.inr_injective fun _ => PMF.map_id _]
  refine on_le _ (fun g s t => s = t.2 ∧ Holding (fun z => g (.inr z)) s t.1) (fun g F F' h => ?_) (fun g x s t F F' e h => ?_)
    (fun g f s t e => ?_) B
  · show avg (fixed g (second (dawn T))) F ≤
      avg (fixed g ((fun y : _ × State T => (y.1, (none : Option (RecoveryData G)), y.2)) <$> second (dawn T))) F'
    refine le_of_le_of_eq ?_ (avg_mapped ..).symm
    rw [fixed_second]
    refine avg_le_avg fun y hy => h y.1 y.2 (none, y.2) ⟨rfl, ?_⟩
    have l : Leaves (fun y => y.2.signers = []) (dawn T) := leaves_after fun _ => leaves_after fun _ => leaves_after fun _ => rfl
    exact ⟨fun ⟨a, ha, _⟩ => (by rw [leaves_fixed _ l y hy] at ha; cases ha), fun _ e => by cases e⟩
  · obtain ⟨o, t⟩ := t; obtain ⟨rfl, e⟩ := e
    refine le_of_le_of_eq ?_ ((congrArg (fun p => avg (fixed g p) F') (nest_rec x o s)).trans (avg_mapped ..)).symm
    show avg (fixed g (second _)) F ≤ _
    rw [fixed_second]
    exact avg_le_avg fun y hy => h y.1 y.2 (kept x y.1 o, y.2) ⟨rfl, holding _ x e y hy⟩
  · obtain ⟨o, t⟩ := t; obtain ⟨rfl, e⟩ := e
    show fixed g (second (marked f s)) true ≤ fixed g (second (seen { f with recoveryData := o.getD f.recoveryData } s.description)) true
    simp only [fixed_second, marked, seen, fixed_map, fixed_checked, PMF.pure_map, PMF.pure_apply]
    cases o with
    | none =>
      have : ¬ Marked s := fun m => by cases e.1 m
      simp [this]
    | some r =>
      obtain ⟨u, p, hp, k⟩ := e.2 r rfl
      have hp : s.description = some p := hp
      simp only [Option.getD_some, hp, Option.bind_some, if_pos k, u, Option.isSome_some, and_self, decide_true, if_true]
      split_ifs <;> simp
end Rime.Estimates.Repair.Whole.Halving
