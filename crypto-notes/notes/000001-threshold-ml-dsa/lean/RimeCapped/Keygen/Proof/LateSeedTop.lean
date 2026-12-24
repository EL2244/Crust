import RimeCapped.Keygen.Proof.LateLevel
import RimeCapped.Keygen.Proof.LateSeed
import RimeCapped.Keygen.Proof.Plan
open Common.Hop
noncomputable section
namespace RimeCapped.Keygen.Hops.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type} (C' : PieceSet G) (ld : Party G)
variable (g : Table (Below T) Key Unit (fun _ : Dig => Key)) (s : Box' T)
theorem walk_call {Z τ : Type} {V : Z → Type} (st : (z : Z) → τ → V z × τ) (z : Z) (t : τ) : walk st (call z) t = .pure (st z t) := rfl
theorem calm_all (x : Op T) (hx : ¬ x.isOra) :
    Calm (fun z => Side (locSeed C') z ∨ Own (locSeed C') z) (fun _ => True) (act C' ld 8 s x) := by
  cases x with
  | pub => exact absurd rfl hx
  | tries => exact calm_eval C' ld s
  | _ => exact calm_rest C' ld s (fun z h => .inl (side_calm C' h)) _ Bool.false_ne_true
theorem twin_tries : Twin (pull (locSeed C') g) (early (locSeed C') g) (act C' ld 7 s .tries) (act C' ld 8 s .tries) := by
  have u : ∀ z, Side (locSeed C') z → pull (locSeed C') g z = early (locSeed C') g z :=
    fun z h => (early_pull _ g (side_not_own _ h)).symm
  simp only [act, seedOf, Nat.reduceLeDiff, ↓reduceIte]
  refine twin_must fun _ => twin_pass (calm_starOf s ld) u fun m hm => twin_got fun x _ => ?_
  suffices k : pull (locSeed C') g (.inl (.h (.pieceKey (pull (locSeed C') g (.inr .hidden)) x.2.2.1 C'))) =
      early (locSeed C') g (.inr (.pieceKey x.2.2.1)) by
    show fixed _ (OptionT.run (triesOf C' (pull (locSeed C') g (.inl (.h (.pieceKey (pull (locSeed C') g
      (.inr .hidden)) x.2.2.1 C')))) _ _ _ _ >>= _)) =
      fixed _ (OptionT.run (triesOf C' (early (locSeed C') g (.inr (.pieceKey x.2.2.1))) _ _ _ _ >>= _))
    rw [k]
    exact twin_bind (twin_calm (calm_triesOf (fun z h _ => side_calm C' h) C' ..) u) fun _ => rfl
  unfold pull; rw [show locSeed C' (.inl (.h (.pieceKey _ _ C'))) = _ from if_pos rfl]
  rfl
theorem twin_all (x : Op T) (hx : ¬ x.isOra) :
    Twin (pull (locSeed C') g) (early (locSeed C') g) (act C' ld 7 s x) (act C' ld 8 s x) := by
  cases x with
  | pub => exact absurd rfl hx
  | tries => exact twin_tries C' ld g s
  | _ =>
    rw [act_78 C' ld s _ (by exact Bool.false_ne_true)]
    exact twin_calm (calm_rest C' ld s (fun z h => side_calm C' h) _ Bool.false_ne_true) fun z h => (early_pull _ g (side_not_own _ h)).symm
theorem tame_pub (z : Ora T) : Tame (fun z => Side (locSeed C') z ∨ isBase (locSeed C') z) (fun _ => True) (answer C' ld 8 (.pub z) s) :=
  tame_bind (tame_mono (tame_plain (plain_ask C' ld s z)) (fun z h => by simpa using h) fun _ h => h) fun _ _ => trivial
theorem early_seed (x : Op T) : fixed (pull (locSeed C') g) (answer C' ld 7 x s) = fixed (early (locSeed C') g) (answer C' ld 8 x s) := by
  by_cases hx : x.isOra
  · obtain ⟨z, rfl⟩ : ∃ z, x = .pub z := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
    rw [show answer C' ld 7 (.pub z) s = answer C' ld 8 (.pub z) s from congrArg ((·, s) <$> ·) (ask_78 C' ld s z)]
    refine tame_fixed (tame_pub C' ld s z) fun z h => (early_pull _ g (h.elim (side_not_own _) fun h => ?_)).symm
    unfold Own; unfold isBase at h; generalize (locSeed C' z).1 = y at h ⊢; rcases y with _ | _ | _ | _ <;> simp_all
  · have e := twin_refused s (p := fun s => act C' ld 7 s x) (q := fun s => act C' ld 8 s x) (twin_all C' ld g s x hx)
    cases x <;> first | exact e | exact absurd rfl hx
theorem tame_message (x : Op T) (hx : ¬ x.isOra) :
    Tame (fun z => Side (locSeed C') z ∨ Own (locSeed C') z) (fun _ => True) (answer C' ld 8 x s) := by
  have t := tame_refused s (p := fun s => act C' ld 8 s x) (P := fun _ => True) (calm_all C' ld s x hx) trivial trivial
  cases x <;> first | exact t | exact absurd rfl hx
theorem late_seed (x : Op T) :
    walk (late (locSeed C') g) (answer C' ld 8 x s) [] = (fixed (pull (locSeed C') g) (answer C' ld 8 x s)).map (·, []) := by
  by_cases hx : x.isOra
  · obtain ⟨z, rfl⟩ : ∃ z, x = .pub z := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
    refine walk_tame (tame_pub C' ld s z) fun z h => h.elim (fun h => late_pull _ g (.inl h) _) fun h => ?_
    unfold late pull; unfold isBase at h; generalize locSeed C' z = y at h ⊢; rcases y with ⟨_ | _ | _ | _, m⟩ <;> simp_all [lateAt]
  · exact walk_tame (tame_message C' ld s x hx) fun z h => late_pull _ g h _
instance : Nonempty (Box' T) := ⟨⟨0, 0, 0, none, [], fun _ => none, [], none, [], none, fun _ => none, none, none, fun _ _ => none, [], [],
  none, none, none, none, none, fun _ => none, [], [], [], none, fun _ => T.empty, false, false⟩⟩
theorem hop_seed (tl : Tools) (c : Win T) [∀ x, Countable (T.A x)] (B : Hops.Caller T) (v : Gains) (M n : ℕ) (hv : v.Bounds Op.isOra B)
    (hB : Sends Op.isOra B M) : Hop v n ((boxed C' ld 7 T c).chance B) ((boxed C' ld 8 T c).chance B) 1 1 256 := by
  have hf := fun (P : Unit × Box' T → Prop) h => tame_mono (tame_first (ok := Side (locSeed (T := T) C')) C' ld c) (fun _ h => h) (P' := P) h
  have hl := fun a s => tame_last (ok := Side (locSeed (T := T) C')) C' ld s (fun y => side_calm C' rfl) c a
  have a := le_early (ha := answer C' ld 7) (hm := answer C' ld 8) tl (fair_seed C') (fun _ => True) (hf _ fun _ _ => trivial) hl
    (fun g x s _ => ⟨early_seed C' ld g s x, fun _ _ => trivial⟩) B
  have b := tabled_le (hb := answer C' ld 8) (hm := answer C' ld 8) tl (fair_seed C') (fun _ s t s' => s = s' ∧ t = [])
    (fun _ => False) (fun _ => False) (fun _ => hf _ fun _ _ => ⟨rfl, rfl⟩) hl (fun _ _ _ _ h => h.1)
    (fun _ _ _ _ h => h.elim) (fun _ _ h => h.elim) (fun _ _ _ h => h.elim) (fun _ _ h => h.elim)
    (fun g x s t F F' r u _ _ => by
      rw [r.2, late_seed, avg_map]; exact avg_le_avg fun y _ => u _ _ _ ⟨rfl, rfl⟩) B
  have k := near (loc := locSeed C') (ν := laws Ora.law Cell.law) (νY := fun _ => unif _) (hm := answer C' ld 8) tl Op.isOra 0 M n (by simp)
    (hf _ fun _ _ => trivial) hl (fun x s hx => by
      cases x <;> first | exact ⟨_, rfl, plain_ask C' ld s _⟩ | cases hx)
    (fun x s hx => tame_calls (tame_mono (tame_message C' ld s x hx) (fun z h => h.elim (side_not_base _) fun h => by
      unfold Own at h; unfold isBase; generalize (locSeed C' z).1 = y at h ⊢; rcases y with _ | _ | _ | _ <;> simp_all) fun _ h => h) 0) B v hv hB
  rw [boxed_on, boxed_on]
  simp only [Fintype.card_unit, Fintype.card_fin, Fintype.card_fun, show ((256 ^ 32 : ℕ) : ℝ) = 2 ^ 256 by norm_num] at k
  unfold Hop Near at *
  exact (Real.sqrt_le_sqrt a).trans (k.trans (by gcongr))
end RimeCapped.Keygen.Hops.Shown
