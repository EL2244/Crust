import MoulinUnaided.Proof.Shared.QuOneLow
import MoulinUnaided.Proof.Shared.QuRosterWit
import MoulinUnaided.Proof.Whole.Channels.LateRowMid
import MoulinUnaided.Proof.Whole.Flat.OneWitTop
import MoulinUnaided.Proof.Whole.Flat.Spare
import MoulinUnaided.Witness.WholePremises
open Moulin.Proof MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Whole.Committees MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Pairwise.KemCode MoulinUnaided.Whole.Pairwise.OnHosts.KemCode MoulinUnaided.Whole.Parts.Layouts MoulinUnaided.Whole.Setting
noncomputable section
namespace MoulinUnaided.Whole.Real.BothHops
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws MoulinUnaided.Whole.Draws.Quit
open Moulin.Engine
open Shared.Gauss.Core (leaves_any)
open Common.Hop (leaves_bind leaves_true)
open Moulin.Proof.Joint (via_leaves)
open Moulin.Proof.Late.Quit (top)
open MoulinUnaided.Whole.Parts.Quit (Loses loses_bound plant_le verdict_init leaked_init)
open MoulinUnaided.Whole.Parts.Quit.Keeping
open MoulinUnaided.Whole.Committees (idle_of)
open MoulinUnaided.Whole.Committees.Quit (atop_last)
open MoulinUnaided.Whole.Committees.Register.Quit (Fresh digests_last)
open MoulinUnaided.Whole.Setting.Quit (rest_of)
open MoulinUnaided.Whole.Marking (rank)
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode (closed upon cell hosts)
open MoulinUnaided.Whole.Pairwise.KemCode (read)
open Moulin.Proof.Box (X)
set_option exponentiation.threshold 600
attribute [local irreducible] crs Engine.Shared.trapdoors LatticeCommit.comKeys layoutOf placing
variable {G : Box.Setup} {α : Type} {l : Places} {k : Kit G} {last : α → State G → X Bool} {a : α}
  {idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)} {name : (ℕ → ℕ) → α → α}
theorem taken_quits : taken (l := l) (k := k) (last := last) (fun _ => .ret a) = fun _ => .ret a := rfl
theorem keys_quits : (toKeys l k last).run (fun _ => .ret a) = fun _ => .ret a := rfl
def Mute (c : Low l k last ⊕ Pairwise.OnHosts.Public k.N) : Prop := free l k last c ∨ c.isRight
def Muted : ExpandA.Ask (Whole l k last) → Prop | .x _ => True | .send c _ => Mute c
theorem site_only (z) : Only Muted (fun _ => True) (asks l k last (.inr z)) := by
  rcases z with _ | _
  exacts [⟨.inl rfl, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩]
theorem mat_host (x t) (h : Muted x) : Only (Quit.beside Mute) (fun _ => True) ((toMat l k last).host x t) := by
  rcases x with _ | _
  exacts [⟨.inl rfl, fun _ => ⟨trivial, fun _ => trivial⟩⟩, ⟨h, fun _ => trivial⟩]
section
attribute [local irreducible] Layer.run
theorem keyless_only (i) : Only Mute (· = a) (keyless (l := l) (k := k) (last := last) (fun _ => .ret a) i) := by
  have x (i) : Only Muted (· = a) ((ahead l k last).run (fun _ => .ret a) i) := by
    rw [ahead_run, taken_quits, keys_quits, asks_run]
    exact Only.bind (P := fun _ => True) (fun _ => (Only.of_leaves (leaves_true _)).via fun z _ => site_only z)
      fun _ _ => ⟨.inr rfl, fun _ => rfl⟩
  exact run_kept (toMat l k last) x (Inv := fun _ => True) (fun x t h _ => mat_host x t h) i trivial fun _ _ e _ => e
abbrev search (l : Places) (k : Kit G) (last : α → State G → X Bool) :=
  OnKeys.atop (family l k last).B k.A (ProtocolLayer.telling G) k.nb (family l k last).route (family l k last).Λ (fun _ => []) fun p (_ : α) t =>
    pure (decide ((k.A p).Collides ((k.A p).found ((List.finRange (0 + 1)).flatMap fun x => (t.lines x).1.1.hashed (k.A p) (family l k last).B))))
variable (hl : ∀ a s, Law.Calls (fun _ => true) (last a s) (1024 + Parts.Layouts.tally s))
include hl
theorem search_host (c) (t : (told l k last).σ) (h : Mute c) :
    Leaves (·.2.2 = t.2) ((told l k last).host c t) := by
  rcases h with h | h
  · obtain ⟨f, u, -⟩ := Late.Owed.profile (owing hl) c t h
    exact (congrArg _ u).mpr (Hop.leaves_map _ fun _ => rfl)
  · rcases c with _ | _
    · cases h
    · rfl
theorem chains_zero :
    chains (l := l) (k := k) (last := last) (fun _ => .ret a) = 0 := by
  refine odds_zero (run_kept (ok' := fun _ => True) (search l k last) keyless_only
    (Inv := (·.2 = ⟨[], ∅, fun x => ((.empty, fun _ => []), (family l k last).Λ.init x)⟩)) (fun c t h e => top (e ▸ search_host hl c t h)) () rfl
    fun _ t _ h => ?_).leaves
  show decide ((k.A _).Collides ((k.A _).found ((List.finRange (0 + 1)).flatMap fun x => (t.2.lines x).1.1.hashed _ _))) = false
  rw [h, List.flatMap_eq_nil_iff.2 fun _ _ => by simp [Book.hashed, DigestLayer.Book.empty]]
  simp [Codes.found, Codes.Collides]
end
variable (h0 : Leaves (· = false) (last a .init))
include h0
theorem sole_last_false (x) : Leaves (· = false) ((family l k last).Λ.last x a ((family l k last).Λ.init x)) :=
  leaves_bind (Chain.leaves_served (P := (· = false)) (leaves_bind
    (via_leaves ((loses_bound h0 true).2 _ rfl) _) fun _ e => by subst e; rfl) _ _) fun _ e => e
theorem code_last (t) (e : Fresh (k := k.base) (Φ := family l k last) t) : Leaves (· = false) ((closed (code l k last)).last a t) :=
  via_leaves (via_leaves (via_leaves (digests_last (k := k.base) (Φ := family l k last) (sole_last_false h0) t e) _) _) _
theorem upon_only {Q' : Type} {R' : Q' → Type} {level ora} : Only (fun _ => False) (· = false)
    ((upon (R' := R') k.K (code l k last) k.nb (through k.base) (seen l k last) level
      (fun _ : Unit => hosts k.K (Pairwise.KemCode.read (Pairwise.OnHosts.KemCode.cell (code l k last)))) ora).run (fun _ => .ret a) ()) := by
  refine run_none (upon (R' := R') k.K (code l k last) k.nb (through k.base) (seen l k last) level _ ora)
    (A := fun _ => .ret a) (P := (· = a)) (fun _ => rfl)
    (Inv := fun t => Fresh (k := k.base) (Φ := family l k last) t.2.2.2.1 ∧ t.2.2.2.2.lost = false) () ?_ fun _ t e h => ?_
  · exact Only.bind (P := fun _ => True) (fun _ => (Only.of_leaves (leaves_true _)).via fun
      | .inl _, _ | .inr _, _ => ⟨trivial, fun _ => trivial⟩) fun _ _ => ⟨rfl, rfl⟩
  · exact e ▸ atop_last (Λ := closed (code l k last)) (code_last h0 _ h.1) h.2
theorem kem_false (c i) : Leaves (· = false) (forKem (l := l) (k := k) (last := last) (fun _ => .ret a) c i) := by
  refine (run_none (ok' := fun _ => True) (toKem k.K (code l k last) k.nb (through k.base)
    (seen l k last) c) (A := fun _ => .ret a) (P := (· = a)) (fun _ => rfl)
    (Inv := fun t => Fresh (k := k.base) (Φ := family l k last) t.2.2.2.1 ∧ t.2.2.2.2.lost = false) i (top (via_leaves ?_ _))
    fun _ t e h => top (via_leaves ?_ _)).leaves
  · exact leaves_any _ fun _ => ⟨rfl, rfl⟩
  · exact e ▸ (atop_last (ok := fun _ => True) (Λ := closed (code l k last)) (code_last h0 _ h.1) h.2).leaves
attribute [local irreducible] Layer.run Game.chance
variable (pass : Lines.Passing) (hl : ∀ a s, Law.Calls (fun _ => true) (last a s) (1024 + Parts.Layouts.tally s))
  (h1 : Leaves (· = false) (last (name (rank []) a) .init)) (z : Parts.Sizes.Sized G k) (m : Mild k)
include pass hl h1 z m
theorem priced_le : priced (l := l) (k := k) (last := last) idle name (fun _ => .ret a) ≤ (l.val + 1) * (1 / 2 ^ 79) := by
  have t : Only (fun _ => False) (· = false) (forTable (l := l) (k := k) (last := last) (fun _ => .ret a) ()) := by
    rw [forTable, taken_quits]; exact upon_only h0
  have p : Only (fun _ => False) (· = false) (forPair (l := l) (k := k) (last := last) (fun _ => .ret a) ()) := by
    rw [forPair, taken_quits]; exact upon_only h0
  have c (j) : k.K.cca (forKem (l := l) (k := k) (last := last) (fun _ => .ret a) j) = 0 := by
    rw [Kem.cca, chance_zero (k.K.game true) (kem_false h0 j) fun _ => rfl,
      chance_zero (k.K.game false) (kem_false h0 j) fun _ => rfl, sub_self, abs_zero]
  obtain ⟨t1, t2⟩ := Quit.silent k.A k.f t
  obtain ⟨p1, p2⟩ := Quit.silent k.A k.f p
  have e (x) : named (l := l) (k := k) (last := last) idle name (fun _ => .ret a) x ≤ 1 / 2 ^ 80 :=
    ((congrArg₂ (· + ·) (plant_eq (still_bound _ _) (Wit.lined_only pass x) (loses_bound h1 false) _ _)
      (engine_zero (k := Quit.lined ⟨0, fun _ => but x, fun _ _ => none⟩ k 0) (still_bound _ _)
        (Wit.lined_only pass x) (loses_bound h1 false))).trans (add_zero _)).trans_le (plant_le z.2.2.2.2.1)
  have f := sum_le_card_nsmul (Lines.lines l) _ _ fun x _ => e x
  have g := rest_of (N := k.N) (n := 0) m.1 m.2.1 m.2.2.1 m.2.2.2 ENNReal.toReal_nonneg ENNReal.toReal_nonneg z.2.2.2.2.2.1
  have n0 : (0 : ℝ) ≤ l.val * (1 / 2 ^ 80) := by positivity
  rw [card_lines, nsmul_eq_mul] at f
  rw [Nat.cast_zero, zero_add, one_mul, one_mul] at g
  rw [priced, links, t1, t2, p1, p2, chains_zero hl, sum_eq_zero fun j _ => c j]
  push_cast at f
  linarith
attribute [local irreducible] priced
theorem quits {e : ℝ} (he : e ≤ 1 / 2 ^ 111) {R T} (hR : R (fun _ => .ret a) T) (hT : ∀ x, T x ≤ 1 / 2 ^ 100) :
    Quits l k last idle name e R T := by
  refine idle_of a hR ?_
  have n0 : (0 : ℝ) ≤ l.val + 1 := by positivity
  have u := mul_le_mul_of_nonneg_left he n0
  have v := sum_le_card_nsmul (Lines.lines l) _ _ fun x _ => hT x
  have w := priced_le (l := l) (idle := idle) h0 pass hl h1 z m
  rw [card_lines, nsmul_eq_mul] at v
  push_cast at v
  linarith
omit h0 hl h1 z m in
theorem met_of : Met := fun G l k idle _ _ _ z m => by
  intro S
  have p := (Joint.part_small z.1).2
  exact ⟨quits (verdict_init _) pass (Late.verdict_calls _) (verdict_init _) z m (by positivity)
      ⟨fun _ => 0, fun x _ r _ => Wit.solved_zero pass Late.last_calls rfl x r, rfl⟩ fun _ => p,
    quits (verdict_init _) pass (Late.verdict_calls _) (verdict_init _) z m le_rfl
      ⟨fun _ => 0, fun x _ r _ => Wit.solved_zero pass Late.last_calls rfl x r, rfl⟩ fun _ => p,
    quits leaked_init pass Late.leaked_calls leaked_init z m (by positivity) ⟨fun _ => 0, fun x _ r _ =>
      (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (Wit.solved_zero pass Late.leak_calls rfl x r), rfl⟩ fun _ => p⟩
omit h0 pass hl h1 z m in
theorem roomy : Roomy := by
  obtain ⟨G, k, ok, hk, c, m, f, o, u, v, g⟩ := Setting.roomy
  obtain ⟨w, hw⟩ : ∃ w, k.width = w + 1 := ⟨1567, f.2.2.2.2.2.2.2.2⟩
  have read := Wit.read_trio (w := k.width) (a := List.replicate k.width 0) (b := List.replicate k.width 1)
    (x := List.replicate k.width 2) (by simp) (by simp) (by simp) (by rw [hw]; simp [List.replicate_succ])
  obtain ⟨idle, hi⟩ := spare G k.base ok hk.1.1
    ((Nat.zero_le _).trans_lt (hk.1.1.2.2.2.1 _ (Option.isSome_iff_exists.2 ⟨_, read⟩)))
  exact ⟨G, k, idle, ok, hk, hi, ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2, u, v⟩, m, f, o, g⟩
end MoulinUnaided.Whole.Real.BothHops
