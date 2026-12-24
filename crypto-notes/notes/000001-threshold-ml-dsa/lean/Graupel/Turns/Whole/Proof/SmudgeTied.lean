import Graupel.Proof.UpMoreLaw
import Graupel.Proof.UpMoreTied
import Graupel.Turns.Whole.Proof.SmudgeAsk
import Graupel.Turns.Whole.Proof.SmudgeSign
/-! The state of the layer toSign and of the signer with tokens, read off the state of the sums. -/
noncomputable section
namespace Graupel.Proof.Two.Up.Tokens.Held
open Classical Finset Function Common
open Graupel.Proof.Sign (Top Caps Name Open staged)
open Graupel.Proof.Sign.Tokens (Entry shown)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Sums (armed heldOf opened add_modq)
open Graupel.Turns (Token lockLength)
open Graupel.Turns.Whole (drop ownPlaces)
variable {Y : Type} {E : Engine} {C : Caps} {S : Setup E} (R : Rosters S) (κ : Keys E)

/-- The least party of B, or 0. -/
def first (B : Finset Party) : Party := B.min.getD 0
theorem first_least {B : Finset Party} (h : B.Nonempty) : IsLeast (B : Set Party) (first B) := by
  rw [first, ← coe_min' h]; exact isLeast_min' B h
/-- The tokens, with 0 for the least party of B. -/
def blank {T : ℕ} (B : Finset Party) (tk : Party → Token T) : Party → Token T := update tk (first B) 0
theorem shut_apart {P B : Finset Party} (h : B.Nonempty) (sub : B ⊆ P) (tk : Party → Token #P) (f) : shut P B tk f =
    shown (lockLength #P) (fun π : Fin (lockLength #P) => f π + (16 * ownPlaces P (first B) (tk (first B)) π : ℕ)) +
      ∑ j ∈ B.erase (first B), carried P j (blank B tk j) := by
  have m : first B ∈ B := (first_least h).1
  rw [shut, ← add_sum_erase _ _ m, ← add_assoc]
  refine congrArg₂ (· + ·) (funext fun π => ?_) (sum_congr rfl fun j hj => by rw [blank, update_of_ne (ne_of_mem_erase hj)])
  simp only [Pi.add_apply, Proof.Up.spread, shown, and_self, carried]
  split_ifs with c
  · rfl
  · rw [own_past (sub m) _ (not_lt.1 c), mul_zero, Nat.cast_zero, add_zero]
theorem rest_le {η : ℕ} (h : η ≤ 128) : restDeviation (NoiseDraw.deviation .place) η ≤ 49 := by
  refine Real.sqrt_le_iff.2 ⟨by norm_num, (sub_le_self _ (sq_nonneg _)).trans ?_⟩
  exact (mul_le_mul (pow_le_pow_left₀ (Proof.Up.Sums.dev_pos _).le (Round.dev_range .place).2 2) (Nat.cast_le.2 h) (Nat.cast_nonneg _)
    (sq_nonneg _)).trans (by norm_num [Round.most])
theorem tries_ext {t t' : Tries Y} (a : t.blocks = t'.blocks) (b : t.used = t'.used) (c : t.stage = t'.stage) (d : t.mus = t'.mus)
    (e : t.crew = t'.crew) (f : t.tested = t'.tested) (g : t.cleared = t'.cleared) : t = t' := by
  cases t; cases t'; simp_all

def lowKept (h : Kept (With S (Vec 5 Fq))) : Kept (With S (Option (Fin P4))) :=
  ⟨h.x, h.α, h.name, h.c, blank (h.x.set \ R.bad h.y.2.1) h.tk, some (armed κ h.α h.x.k h.c).v, h.y.2⟩
def lowStage : Stage (With S (Vec 5 Fq)) → Stage (With S (Option (Fin P4)))
  | .new => .new | .picked h => .picked (lowKept R κ h) | .told h => .told (lowKept R κ h) | .locked h => .locked (lowKept R κ h)
  | .over => .over
def lowCrew (c : Crew) : Crew := ⟨c.set, c.hon, blank c.hon c.tk⟩
variable (zs : Name → Vec 5 Fq)
def lowTries (t : Tries (With S (Vec 5 Fq))) : Tries (With S (Option (Fin P4))) :=
  ⟨t.blocks, t.used, fun τ => lowStage R κ (t.stage τ), t.mus, fun τ => (t.crew τ).map lowCrew, t.tested,
    fun τ => (t.cleared τ).map fun _ => zs τ⟩
def lowered (s : State S (Vec 5 Fq)) : State S (Option (Fin P4)) := ⟨s.e, s.fixed, s.lists, lowTries R κ zs s.t⟩
def entry (l : List (Name × Party)) (τ : Name) (c : Crew) : Entry (Vec 5 Fq) :=
  ⟨c.set, first c.hon, c.tk (first c.hon), decide ((τ, first c.hon) ∈ l), zs τ⟩
def entries (t : Tries Y) : Entries := fun τ => (t.crew τ).map (entry zs t.tested τ)
/-- The response of the attempt. -/
def response (h : Kept (With S (Vec 5 Fq))) : Vec 5 Fq := h.y.1 + modq (scale h.c κ.k.s.1)
def Armed (w : Lock.Stage (Vec 5 Fq)) (h : Kept (With S (Vec 5 Fq))) : Prop :=
  ∃ j, w = .ready h.name { armed κ h.α h.x.k h.c with pick := j } (response κ h)
structure Linked (t : Tries (With S (Vec 5 Fq))) (u : Sign.Tries E.Block) : Prop where
  blocks : u.blocks = t.blocks.map (E.generate (E.key κ.x))
  used : u.used = t.used
  mus : u.mus = t.mus
  new : ∀ τ, t.stage τ = .new → u.stage τ = .new ∧ t.crew τ = none ∧ t.cleared τ = none ∧ ∀ j, (τ, j) ∉ t.tested
  held : ∀ τ h, t.stage τ = .picked h ∨ t.stage τ = .told h → Armed κ (u.stage τ) h
  kept : ∀ τ h, Holds (t.stage τ) h → t.crew τ = some ⟨h.x.set, h.x.set \ R.bad h.y.2.1, h.tk⟩ ∧ zs τ = response κ h
variable {R κ zs} {t : Tries (With S (Vec 5 Fq))} {u : Sign.Tries E.Block} {τ : Name} {g : (z : Sign.Top) → z.Ans E} {T : Table E}

theorem low_set (v) : (lowTries R κ zs t).set τ (lowStage R κ v) = lowTries R κ zs (t.set τ v) :=
  tries_ext rfl rfl (comp_update (lowStage R κ) t.stage τ v).symm rfl rfl rfl rfl
theorem low_ready {S' x b} : Ready C S' T x (lowTries R κ zs t) b ↔ Ready C S' T x t b := by
  have : (lowTries R κ zs t).stage x.τ = .new ↔ t.stage x.τ = .new := by
    show lowStage R κ _ = _ ↔ _; cases t.stage x.τ <;> simp [lowStage]
  unfold Ready; rw [this]; rfl
theorem low_picked {h} (e : (lowTries R κ zs t).stage τ = .picked h) : ∃ h, t.stage τ = .picked h := by
  change lowStage R κ _ = _ at e; cases n : t.stage τ <;> simp [lowStage, n] at e ⊢
theorem low_told {h} (e : (lowTries R κ zs t).stage τ = .told h) : ∃ h, t.stage τ = .told h := by
  change lowStage R κ _ = _ at e; cases n : t.stage τ <;> simp [lowStage, n] at e ⊢
theorem low_tests {j e} (r : t.Tests τ j e) : (lowTries R κ zs t).Tests τ j (lowCrew e) := ⟨congrArg (Option.map _) r.1, r.2⟩
theorem tests_low {j e} (r : (lowTries R κ zs t).Tests τ j e) : ∃ e, t.Tests τ j e := by
  obtain ⟨e, a, rfl⟩ := Option.map_eq_some_iff.1 r.1
  exact ⟨e, a, r.2⟩
theorem low_responds {k z} (r : t.Responds τ k z) : (lowTries R κ zs t).Responds τ (lowKept R κ k) (zs τ) :=
  ⟨r.1.imp (congrArg (lowStage R κ)) (.imp (congrArg (lowStage R κ)) (congrArg (lowStage R κ))), congrArg (Option.map _) r.2⟩
theorem responds_low {k z} (r : (lowTries R κ zs t).Responds τ k z) : ∃ k z, t.Responds τ k z := by
  obtain ⟨z, a, -⟩ := Option.map_eq_some_iff.1 r.2
  have e := r.1
  change lowStage R κ _ = _ ∨ lowStage R κ _ = _ ∨ lowStage R κ _ = _ at e
  cases n : t.stage τ <;> simp only [lowStage, n, reduceCtorEq, or_self] at e
  exacts [⟨_, z, .inl n, a⟩, ⟨_, z, .inr (.inl n), a⟩, ⟨_, z, .inr (.inr n), a⟩]
theorem low_clear (j z) : (lowTries R κ zs t).clear τ j (Option.map (fun _ => zs τ) z) = lowTries R κ zs (t.clear τ j z) :=
  tries_ext rfl rfl rfl rfl rfl rfl (funext fun a => by
    by_cases c : a = τ <;> simp [c, lowTries, Up.Tokens.Tries.clear])
theorem entries_clear {e} (r : t.crew τ = some e) (z) : update (entries zs t) τ (some { entry zs t.tested τ e with tested := true }) =
    entries zs (t.clear τ (first e.hon) z) := funext fun a => by
  by_cases c : a = τ
  · simp [c, entries, entry, Up.Tokens.Tries.clear, r]
  · rw [update_of_ne c]
    exact congrArg (Option.map · _) (funext fun e => by simp [entry, Up.Tokens.Tries.clear, c])
theorem entries_mark {e j} (r : t.crew τ = some e) (n : j ≠ first e.hon) : entries zs (t.mark τ j) = entries zs t := funext fun a => by
  by_cases c : a = τ
  · simp [c, entries, entry, Up.Tokens.Tries.mark, r, n.symm]
  · exact congrArg (Option.map · _) (funext fun e => by simp [entry, Up.Tokens.Tries.mark, c])

theorem Linked.start : Linked R κ zs .start Sign.Tries.start :=
  ⟨rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl, nofun⟩, fun _ _ e => by simp [Up.Tokens.Tries.start] at e,
    fun _ _ e => by simp [Up.Tokens.Tries.start, Holds] at e⟩
theorem Linked.ready (h : Linked R κ zs t u) {S' x b} (r : Ready C S' T x t b) (d w v n) :
    Sign.Ready C ⟨x.τ, x.no, x.k, x.m, d, w, v, x.uo, x.sh, n⟩ u (E.generate (E.key κ.x) b) :=
  ⟨by rw [h.blocks, List.getElem?_map, r.1]; rfl, (h.new _ r.2.1).1, h.used ▸ r.2.2.1, h.used ▸ r.2.2.2.1⟩
theorem Linked.put (h : Linked R κ zs t u) {zs'} {t' : Tries (With S (Vec 5 Fq))} {u' : Sign.Tries E.Block} (τ)
    (blocks : u'.blocks = t'.blocks.map (E.generate (E.key κ.x))) (used : u'.used = t'.used) (mus : u'.mus = t'.mus)
    (off : ∀ a ≠ τ, t'.stage a = t.stage a ∧ u'.stage a = u.stage a ∧ t'.crew a = t.crew a ∧ t'.cleared a = t.cleared a ∧ zs' a = zs a ∧
      ∀ j, (a, j) ∈ t'.tested → (a, j) ∈ t.tested) (old : t'.stage τ ≠ .new)
    (held : ∀ h, t'.stage τ = .picked h ∨ t'.stage τ = .told h → Armed κ (u'.stage τ) h)
    (kept : ∀ h, Holds (t'.stage τ) h → t'.crew τ = some ⟨h.x.set, h.x.set \ R.bad h.y.2.1, h.tk⟩ ∧ zs' τ = response κ h) :
    Linked R κ zs' t' u' := by
  refine ⟨blocks, used, mus, fun a => ?_, fun a => ?_, fun a => ?_⟩ <;> by_cases c : a = τ <;>
    first | (subst c; first | exact (absurd · old) | exact held | exact kept) | obtain ⟨o1, o2, o3, o4, o5, o6⟩ := off a c
  · rw [o1, o2, o3, o4]
    exact fun e => let ⟨p1, p2, p3, p4⟩ := h.new a e; ⟨p1, p2, p3, fun j m => p4 j (o6 j m)⟩
  · rw [o1, o2]; exact h.held a
  · rw [o1, o3, o5]; exact h.kept a
theorem Linked.set (h : Linked R κ zs t u) {v w} (old : v ≠ .new) (held : ∀ k, v = .picked k ∨ v = .told k → Armed κ w k)
    (kept : ∀ k, Holds v k → Holds (t.stage τ) k) : Linked R κ zs (t.set τ v) { u with stage := update u.stage τ w } :=
  h.put τ h.blocks h.used h.mus (fun a c => ⟨update_of_ne c .., update_of_ne c .., rfl, rfl, rfl, fun _ => id⟩)
    (by simpa [Up.Tokens.Tries.set] using old) (by simpa only [Up.Tokens.Tries.set, update_self] using held)
    fun k e => h.kept τ k (kept k (by simpa only [Up.Tokens.Tries.set, update_self] using e))
theorem Linked.keep (h : Linked R κ zs t u) {v} (old : v ≠ .new) (held : ∀ k, v = .picked k ∨ v = .told k → Armed κ (u.stage τ) k)
    (kept : ∀ k, Holds v k → Holds (t.stage τ) k) : Linked R κ zs (t.set τ v) u := by
  simpa only [update_eq_self] using h.set old held kept
theorem Linked.clear (h : Linked R κ zs t u) {e} (r : t.crew τ = some e) (j z) : Linked R κ zs (t.clear τ j z) u :=
  h.put τ h.blocks h.used h.mus (fun a c => ⟨rfl, rfl, rfl, update_of_ne c .., rfl, by simp [Up.Tokens.Tries.clear, c]⟩)
    (fun n => nomatch r.symm.trans (h.new τ n).2.1) (h.held τ) (h.kept τ)
theorem Linked.mark (h : Linked R κ zs t u) {e} (r : t.crew τ = some e) (j) : Linked R κ zs (t.mark τ j) u :=
  h.put τ h.blocks h.used h.mus (fun a c => ⟨rfl, rfl, rfl, rfl, rfl, by simp [Up.Tokens.Tries.mark, c]⟩)
    (fun n => nomatch r.symm.trans (h.new τ n).2.1) (h.held τ) (h.kept τ)
theorem rounded_eq (x : Open) (w) : x.rounded w = widen x.drop (roundCoarse x.drop (w + x.uo) + x.sh) := by
  unfold Sign.Open.rounded
  split
  · next h e =>
    rw [e]
    funext i
    simp only [widen, roundCoarse, pow_zero, one_smul, Pi.add_apply, Nat.sub_zero, ZMod.natCast_zmod_val]
  · rfl
theorem held_cases (pk : κ.k.pk = T.pk) (x : Moment) (b d w v) (y : Pair) :
    let h := heldOf g κ.k ⟨x.τ, x.no, x.k, x.m, d, w, v, x.uo, x.sh, drop #x.set⟩ (E.generate (E.key κ.x) b) y
    let o := x.pick g T (Common.image T.A y)
    o = none ∧ h = none ∨ ∃ p j, o = some p ∧
      h = some (p.1, { armed κ b x.k p.2 with pick := j }, modq y.1 + modq (scale p.2 κ.k.s.1)) := by
  simp only [heldOf, Up.Tokens.Moment.pick, pk, rounded_eq]
  cases x.m with
  | none => exact .inl ⟨rfl, rfl⟩
  | some m =>
    simp only [Option.bind_some, Proof.Up.steerOf, Sign.keepOf, Sign.armOf, show T.pk.A = T.A from rfl, Up.Tokens.Moment.rounded]
    cases firstGood _ with
    | none => exact .inl ⟨rfl, rfl⟩
    | some j =>
      refine .inr ⟨_, j, rfl, ?_⟩
      simp only [Option.map_some, armed, add_modq]
theorem Linked.after (h : Linked R κ zs t u) (pk : κ.k.pk = T.pk) {x : Moment} (new : t.stage x.τ = .new) (b d w v) (y : Pair) (r off tk) :
    let o : Open := ⟨x.τ, x.no, x.k, x.m, d, w, v, x.uo, x.sh, drop #x.set⟩; let k := heldOf g κ.k o (E.generate (E.key κ.x) b) y
    let t' := t.after g (R.at r) T x b (Common.image T.A y, modq y.1, r, off) tk
    let z := (k.map (·.2.2)).getD 0; let B := x.set \ R.bad r
    (lowTries R κ zs t).after g (R.at r) T x b (Common.image T.A y, k.map (·.2.1.v), r, off) (blank B tk) =
      lowTries R κ (update zs x.τ z) t' ∧
    update (entries zs t) x.τ (some ⟨x.set, first B, tk (first B), false, z⟩) = entries (update zs x.τ z) t' ∧
    Linked R κ (update zs x.τ z) t' (opened g u κ.k.pk o k) := by
  intro o k t' z B
  obtain ⟨-, -, clear, fresh⟩ := h.new _ new
  have mus : (opened g u κ.k.pk o k).mus = t'.mus := by simp only [opened, t', Up.Tokens.Tries.after, h.mus, pk, o]
  have cases := held_cases (g := g) pk x b d w v y
  refine ⟨tries_ext rfl rfl ?_ rfl (comp_update (Option.map lowCrew) t.crew x.τ (some ⟨x.set, B, tk⟩)).symm rfl (funext fun a => ?_),
    funext fun a => ?_, h.put x.τ h.blocks (congrArg (_ :: ·) h.used) mus
      (fun a c => ⟨update_of_ne c .., update_of_ne c .., update_of_ne c .., rfl, update_of_ne c .., fun _ => id⟩) ?_ ?_ ?_⟩
  · refine Eq.trans (congrArg (update _ x.τ) ?_) (comp_update (lowStage R κ) t.stage x.τ _).symm
    rcases cases with ⟨e, e'⟩ | ⟨p, j, e, e'⟩ <;> simp only [e, k, o, e'] <;> rfl
  · by_cases c : a = x.τ
    · simp [c, lowTries, t', Up.Tokens.Tries.after, clear]
    · simp [c, lowTries, t', Up.Tokens.Tries.after]
  · by_cases c : a = x.τ
    · simp [c, entries, entry, t', Up.Tokens.Tries.after, fresh, B]
    · simp only [update_of_ne c, entries, t', Up.Tokens.Tries.after]
      exact congrArg (Option.map · _) (funext fun e => by simp only [entry, update_of_ne c])
  all_goals rcases cases with ⟨e, e'⟩ | ⟨p, j, e, e'⟩ <;> simp only [t', Up.Tokens.Tries.after, update_self, e, Holds, Option.elim] <;>
    try simp only [ne_eq, reduceCtorEq, not_false_eq_true, or_self, false_imp_iff, implies_true]
  · intro k' n
    obtain rfl : ⟨x, b, p.1, p.2, tk, modq y.1, r, off⟩ = k' := by simpa using n
    exact ⟨j, (update_self ..).trans (congrArg staged e')⟩
  · intro k' n
    obtain rfl : ⟨x, b, p.1, p.2, tk, modq y.1, r, off⟩ = k' := by simpa using n
    exact ⟨rfl, congrArg (fun k : Option Sign.Held => (k.map (·.2.2)).getD 0) e'⟩
end Graupel.Proof.Two.Up.Tokens.Held
