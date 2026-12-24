import Rime.Estimates.Repair.Proof.KeyGeneration.LateSeedTwin
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G)
def midSeed (x : Op T) (s : Box' T) : Low T (x.Reply × Box' T) := if x.isOra then answer C' ld 7 x s else answer C' ld 8 x s
theorem deal_ok (m : ℕ) (y : Deal G) : M.Side (locSeed (T := T) C') (.inr (.deal m y)) ∨ M.Named (locSeed (T := T) C') (.inr (.deal m y)) := by
  cases y with
  | seed C =>
    by_cases h : m < G.W.qRun ∧ C ∈ cover C'
    · right; unfold M.Named; rw [show locSeed (T := T) C' (.inr (.deal m (.seed C))) = _ from dif_pos h]
    · left; unfold M.Side; rw [show locSeed (T := T) C' (.inr (.deal m (.seed C))) = _ from dif_neg h]
  | _ => left; rfl
theorem calm_dealOp {ok : Ora T ⊕ Cell G → Prop} (s : Box' T) (m : ℕ) (y : Deal G) (hok : ∀ m', ok (.inr (.deal m' y))) :
    Calm ok (fun r => r.2.made = s.made) (act C' ld 8 s (.deal m y)) := by
  have a : ∀ s : Box' T, Calm ok (fun _ => True) (dealOf 8 s m y) :=
    fun s => calm_seq (calm_discard (calm_true (calm_got _))) fun _ => calm_up (tame_cell (hok m))
  cases y with
  | seed C =>
    simp only [act]
    refine calm_seq (calm_true (calm_must _)) fun _ => ?_
    split <;> split
    all_goals first
      | exact calm_bind (P := fun r : Box' T => r.made = s.made) (calm_map (a _) fun _ => (by first | rfl | (split <;> rfl))) fun s' hs' => calm_map (a _) fun _ => hs'
      | exact calm_bind (P := fun r : Box' T => r.made = s.made) (calm_pure (by first | rfl | (split <;> rfl))) fun s' hs' => calm_map (a _) fun _ => hs'
      | exact calm_map (a _) fun _ => (by first | rfl | (split <;> rfl))
  | _ =>
    simp only [act]
    refine calm_seq (calm_true (calm_must _)) fun _ => ?_
    first
      | exact calm_bind (P := fun r : Box' T => r.made = s.made) (calm_pure (by first | rfl | (split <;> rfl))) fun s' hs' => calm_map (a _) fun _ => hs'
      | exact calm_map (a _) fun _ => (by first | rfl | (split <;> rfl))
theorem calm_deal_keep {ok : Ora T ⊕ Cell G → Prop} (s : Box' T) (m : ℕ) (y : Deal G) (hok : ∀ m', ok (.inr (.deal m' y)))
    (hy : ¬ ∃ C, y = .seed C ∧ C ∈ cover C') :
    Calm ok (fun r => r.2.made = s.made ∧ r.2.shown = s.shown) (act C' ld 8 s (.deal m y)) := by
  have a : ∀ s : Box' T, Calm ok (fun _ => True) (dealOf 8 s m y) :=
    fun s => calm_seq (calm_discard (calm_true (calm_got _))) fun _ => calm_up (tame_cell (hok m))
  cases y with
  | seed C =>
    have hC : C ∉ cover C' := fun h => hy ⟨C, rfl, h⟩
    have hl : ¬ Late C' (.seed C) := hC
    simp only [act, if_neg hl]
    refine calm_seq (calm_true (calm_must _)) fun _ => ?_
    rw [if_neg fun u => hC u.1]
    first
      | exact calm_bind (P := fun r : Box' T => r.made = s.made ∧ r.shown = s.shown) (calm_pure ⟨rfl, rfl⟩) fun s' hs' => calm_map (a _) fun _ => hs'
      | exact calm_map (a _) fun _ => ⟨rfl, rfl⟩
  | _ =>
    simp only [act]
    refine calm_seq (calm_true (calm_must _)) fun _ => ?_
    first
      | exact calm_bind (P := fun r : Box' T => r.made = s.made ∧ r.shown = s.shown) (calm_pure (by first | exact ⟨rfl, rfl⟩ | (split <;> exact ⟨rfl, rfl⟩))) fun s' hs' => calm_map (a _) fun _ => hs'
      | exact calm_map (a _) fun _ => (by first | exact ⟨rfl, rfl⟩ | (split <;> exact ⟨rfl, rfl⟩))
variable (g : M.Table (Below T) Key (Hd C') (Stem.Ans (G := G))) (s : Box' T)

theorem twin_all (hs : Made s) (x : Op T) (hx : ¬ x.isOra) :
    Twin (p7 C' g) (e8 C' g) (act C' ld 7 s x) (act C' ld 8 s x) := by
  by_cases h : HidOp x
  · exact twin_hid C' ld g s hs x h
  rw [act_78 C' ld s x (by cases x <;> first | exact absurd rfl hx | exact absurd rfl h | exact Bool.false_ne_true)]
  have u : ∀ z, (M.Side (locSeed C') z ∨ M.Named (locSeed C') z) → p7 C' g z = e8 C' g z :=
    fun z hz => (M.early_pull Stem.places (hpos C') (locSeed C') g (hz.elim .inl fun h => .inr (.inr h))).symm
  have hk : ∀ z, seedy z = false → imagy z = false → M.Side (locSeed (T := T) C') z ∨ M.Named (locSeed C') z :=
    fun z h _ => .inl (side_calm C' h)
  by_cases p : Plain x
  · exact twin_calm (calm_plain hk C' ld s x p) u
  by_cases e : EyeOp x
  · exact twin_calm (calm_eye C' ld s (fun z h => .inl (side_calm C' h)) x e) u
  cases x with
  | deal m y => exact twin_calm (calm_dealOp C' ld s m y fun m' => deal_ok C' m' y) u
  | _ => first | exact absurd rfl hx | exact absurd rfl h | exact absurd rfl p | exact absurd rfl e
theorem calm_all (x : Op T) (hx : ¬ x.isOra) : Calm (fun _ => True) (fun r => Made s → Made r.2) (act C' ld 8 s x) := by
  have hk : ∀ z : Ora T ⊕ Cell G, seedy z = false → imagy z = false → True := fun _ _ _ => trivial
  have w : ∀ r : Box' T, r.made = s.made → Made s → Made r := fun r h hs m hm => hs m (by rw [← h]; exact hm)
  by_cases p : Plain x
  · exact tame_mono (calm_plain hk C' ld s x p) (fun _ h => h) fun o h a e => (h a e).2.2.2
  by_cases h : HidOp x
  · exact tame_mono (calm_hid hk C' ld s (calm_hidAt hk C' s fun _ _ => trivial) x h) (fun _ h => h) fun o h a e => (h a e).2.2.2
  by_cases e : EyeOp x
  · exact tame_mono (calm_eye C' ld s (fun _ _ => trivial) x e) (fun _ h => h) fun o h a e' => w _ (h a e').1
  cases x with
  | deal m y => exact tame_mono (calm_dealOp C' ld s m y fun _ => trivial) (fun _ h => h) fun o h a e => w _ (h a e)
  | _ => first | exact absurd rfl hx | exact absurd rfl h | exact absurd rfl p | exact absurd rfl e
theorem tame_ask7 (z : Ora T) : Tame (fun z => M.Side (locSeed (T := T) C') z ∨ M.Bare (locSeed C') z) (fun _ => True) (ask ld 7 s z) := by
  have b : ∀ z : Ora T, seedy (T := T) (.inl z) = false →
      Tame (fun z => M.Side (locSeed (T := T) C') z ∨ M.Bare (locSeed C') z) (fun _ => True) (base z) :=
    fun z h => tame_base (.inl (side_calm C' h))
  have c : ∀ x : Cell G, seedy (T := T) (.inr x) = false →
      Tame (fun z => M.Side (locSeed (T := T) C') z ∨ M.Bare (locSeed C') z) (fun _ => True) (cell (T := T) x) :=
    fun x h => tame_cell (.inl (side_calm C' h))
  rcases z with x | _ | _ | _
  · cases x <;> simp only [ask, read, readHid, Stem.plain, readImage, Nat.reduceLeDiff, ↓reduceIte, false_and] <;>
      repeat' first | exact b _ rfl | exact c _ rfl | split
    all_goals exact tame_base (.inr ⟨_, _, rfl, by simp⟩)
  · simp only [ask, Nat.reduceLeDiff, ↓reduceIte, false_and]; exact b _ rfl
  · exact b _ rfl
  · exact b _ rfl
theorem early_seed (x : Op T) (hs : Made s) :
    fixed (p7 C' g) (answer C' ld 7 x s) = fixed (e8 C' g) (midSeed C' ld x s) ∧
    ∀ r ∈ (fixed (p7 C' g) (answer C' ld 7 x s)).support, Made r.2 := by
  by_cases hx : x.isOra
  · obtain ⟨z, rfl⟩ : ∃ z, x = .pub z := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
    have t : Tame (fun z => M.Side (locSeed (T := T) C') z ∨ M.Bare (locSeed C') z) (fun r => Made r.2) (answer C' ld 7 (.pub z) s) :=
      tame_bind (tame_ask7 C' ld s z) fun _ _ => hs
    refine ⟨?_, tame_support t _⟩
    unfold midSeed; rw [if_pos hx]
    exact tame_fixed t fun z h => (M.early_pull Stem.places (hpos C') (locSeed C') g (h.elim .inl fun h => .inr (.inl h))).symm
  · have e := twin_refused s (p := fun s => act C' ld 7 s x) (q := fun s => act C' ld 8 s x) (twin_all C' ld g s hs x hx)
    have t := tame_refused s (p := fun s => act C' ld 8 s x) (P := fun r => Made s → Made r) (calm_all C' ld s x hx) id id
    have t' := fun r hr => tame_support t (e8 C' g) r hr hs
    rw [← e] at t'
    unfold midSeed; rw [if_neg hx]
    cases x <;> first | exact ⟨e, t'⟩ | exact absurd rfl hx

end Rime.Estimates.Repair.Still.Keygen.Shown
