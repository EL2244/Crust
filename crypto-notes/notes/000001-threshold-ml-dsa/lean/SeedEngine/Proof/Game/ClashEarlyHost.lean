import SeedEngine.Proof.Game.Front
import SeedEngine.Proof.Game.ClashTools
import SeedEngine.Proof.Game.ClashEarlyFree
/-! The helper over a tape that forgets the marked streams, and new pieces for the coins that are not yet revealed. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

/-! ## A tape that forgets the streams -/

/-- The tape that marks fixed streams. -/
def blind (X : G.Profile) : (c : Low G) → Tape G → PMF (Low.Ans c × Tape G)
  | .mark _, s => tape X (.mark (Classical.arbitrary _)) s
  | c, s => tape X c s

/-- The state with fixed streams in the mark. -/
def Tape.blur (s : Tape G) : Tape G := { s with marked := s.marked.map fun _ => Classical.arbitrary _ }

theorem tape_blur (c : Low G) (s : Tape G) : (tape X c s).map (fun r => (r.1, r.2.blur)) = blind X c s.blur := by
  cases c with
  | hash z =>
    simp only [blind, tape, PMF.map_comp]
    cases z <;> rfl
  | salt => simp only [blind, tape, PMF.map_comp]; rfl
  | mark t =>
    simp only [blind, tape, PMF.pure_map]
    rcases s with ⟨_, _, _, _ | _, _⟩ <;> simp [Tape.blur]
  | seen z => simp only [blind, tape, PMF.pure_map]; rfl

/-- The host over this tape. -/
def blindInner (X : G.Profile) (M : G.Program → G.Matching) :
    (c : Ext G) → Vault G × Tape G → PMF (Ext.Ans c × Vault G × Tape G) := under (blind X) (vault X M true)

theorem inner_blur (c : Ext G) (s : Vault G × Tape G) :
    (inner X M true c s).map (fun r => (r.1, (r.2.1, r.2.2.blur))) = blindInner X M c (s.1, s.2.blur) := by
  simp only [inner, blindInner, under, ← lawWith_abs Tape.blur tape_blur, PMF.map_comp]
  rfl

theorem mean_blur {α : Type} (p : Plays G α) (V : Vault G) (φ : Vault G × Tape G → ℝ≥0∞) (hφ : ∀ V T, φ (V, Tape.blur T) = φ (V, T)) :
    mean (lawWith (inner X M true) p (V, Tape.first)) (fun r => φ r.2) =
      mean (lawWith (blindInner X M) p (V, Tape.first)) fun r => φ r.2 := by
  have := lawWith_abs (fun s : Vault G × Tape G => (s.1, s.2.blur)) (inner_blur (X := X) (M := M)) p (V, Tape.first)
  rw [show ((V, Tape.first) : Vault G × Tape G) = (V, Tape.first.blur) from rfl]
  conv_rhs => rw [← this, mean_map]
  exact congrArg _ (funext fun r => (hφ _ _).symm)

/-! ## New pieces -/

variable (G) in
/-- A piece for each coin of each name. -/
abbrev Pieces := G.Dg → Bool → G.K.Λ

/-- The hidden streams with the pieces `c` at the coins that are not in the log. -/
def repiece (c : Pieces G) (log : G.Dg → (y : G.Spot) → Option (G.Seen × (ℕ → G.K.Λ) × Spot.V G y)) (side : G.Dg → G.Side) :
    G.Dg → G.Side := fun rid => { side rid with coin := fun b => if log rid (.coin b) = none then c rid b else (side rid).coin b }

theorem repiece_repiece (c c' : Pieces G) (log side) : repiece c' log (repiece c log side) = repiece c' log side := by
  funext rid
  simp only [repiece]
  congr 1; funext b; split_ifs <;> rfl

/-- The state with these pieces. -/
def Vault.renew (c : Pieces G) (V : Vault G) : Vault G := { V with side := repiece c V.log V.side }

theorem fair_renew (c : Pieces G) (V : Vault G) (x : Ext G) : Fair M (V.renew c) x = Fair M V x := by
  unfold Fair; split <;> rfl

/-- The call reveals this coin. -/
def Shows (x : Ext G) (rid : G.Dg) (b : Bool) : Prop := ∃ S v z ask, x = .inr (.reveal rid S v z ask) ∧ .coin b ∈ S

/-- The pieces of `c` at the coins that the call reveals, and those of `c'` elsewhere. -/
def mix (x : Ext G) (c c' : Pieces G) : Pieces G := fun rid b => if Shows x rid b then c rid b else c' rid b

theorem shows_reveal {rid rid' S v z ask b} : Shows (.inr (.reveal rid S v z ask) : Ext G) rid' b ↔ rid' = rid ∧ .coin b ∈ S :=
  ⟨fun ⟨_, _, _, _, e, h⟩ => by cases e; exact ⟨rfl, h⟩, fun ⟨e, h⟩ => ⟨_, _, _, _, by rw [e], h⟩⟩

theorem mix_other {x : Ext G} (h : ∀ rid S v z ask, x ≠ .inr (.reveal rid S v z ask)) (c c' : Pieces G) : mix x c c' = c' := by
  funext rid b
  exact if_neg fun ⟨_, _, _, _, e, _⟩ => h _ _ _ _ _ e

/-- The values that the helper reveals. -/
def told (V : Vault G) (rid : G.Dg) (S : Finset G.Spot) (v : G.Seen) (z : ℕ → G.K.Λ) : G.Msg := fun y =>
  match V.F.records rid with
  | some B => if h : y ∈ S ∧ ∃ j x, B.priv j = some x then actual B.req.prog (V.world rid B) (privs B h.2) v z y else 0
  | none => 0

theorem blind_reveal (V : Vault G) (T : Tape G) (rid S v z ask) :
    blindInner X M (.inr (.reveal rid S v z ask)) (V, T) = .pure (told V rid S v z,
      { V.shown rid S v z ask (told V rid S v z) fun b => T.tab (.coin rid b (told V rid S v z (.coin b))) ≠ none with
        foul := V.foul ∨ ¬ Fair M V (.inr (.reveal rid S v z ask)) }, T) := by
  simp only [blindInner, under, vault, vault₀, reveals, if_true, pure_bind, lawWith_map, lawWith_call_seq, blind, tape,
    PMF.pure_bind, lawWith_pure, PMF.pure_map]
  rw [show (fun b => T.tab (.coin rid b (told V rid S v z (.coin b))) ≠ none) = fun b => if b then
    T.tab (.coin rid true (told V rid S v z (.coin true))) ≠ none else T.tab (.coin rid false (told V rid S v z (.coin false))) ≠ none
    from funext fun b => by cases b <;> rfl]
  rfl

theorem world_renew (c : Pieces G) (V : Vault G) (rid : G.Dg) (B : G.Record) : (V.renew c).world rid B =
    recoin (V.world rid B) fun U => (((V.renew c).world rid B).side U).coin := by
  simp only [Vault.world, recoin, Vault.streams]
  congr 1; funext U
  simp only [pick, Vault.renew]
  split_ifs
  · rfl
  · cases V.kside <;> rfl

theorem coin_renew {c c' : Pieces G} (V : Vault G) {rid : G.Dg} (B : G.Record) {b : Bool} (h : c rid b = c' rid b) (U : G.Sets) :
    (((V.renew c).world rid B).side U).coin b = (((V.renew c').world rid B).side U).coin b := by
  simp only [Vault.world, Vault.streams, pick, Vault.renew]
  split_ifs
  · simp only [repiece, h]
  · cases V.kside
    · simp only [Option.getD_none, repiece, h]
    · rfl

theorem told_mix (V : Vault G) (rid S v z ask) (c c' : Pieces G) :
    told (V.renew (mix (.inr (.reveal rid S v z ask)) c c')) rid S v z = told (V.renew c) rid S v z := by
  funext y
  simp only [told]
  show (match V.F.records rid with | some B => _ | none => _) = match V.F.records rid with | some B => _ | none => _
  split
  · split_ifs with h
    · rw [world_renew, world_renew c]
      refine actual_recoin _ _ _ _ _ _ _ _ fun b e U => coin_renew V _ ?_ U
      exact if_pos (shows_reveal.2 ⟨rfl, e ▸ h.1⟩)
    · rfl
  · rfl

theorem shown_log_none {V : Vault G} {rid S v z ask m hit rid' y} :
    (V.shown rid S v z ask m hit).log rid' y = none ↔ V.log rid' y = none ∧ ¬ (rid' = rid ∧ y ∈ S) := by
  simp only [Vault.shown]
  by_cases e : rid' = rid
  · subst e
    by_cases h : y ∈ S <;> simp [h]
  · simp [update_of_ne e, e]

theorem repiece_shown (V : Vault G) (rid S v z ask m hit) (c c' : Pieces G) :
    repiece (mix (.inr (.reveal rid S v z ask)) c c') V.log V.side =
      repiece c' (V.shown rid S v z ask m hit).log (repiece c V.log V.side) := by
  funext rid'
  simp only [repiece]
  congr 1; funext b
  have e := shown_log_none (V := V) (rid := rid) (S := S) (v := v) (z := z) (ask := ask) (m := m) (hit := hit) (rid' := rid')
    (y := .coin b)
  simp only [mix, shows_reveal]
  by_cases h : V.log rid' (.coin b) = none <;> by_cases h' : rid' = rid ∧ Spot.coin b ∈ S
  · rw [if_pos h, if_pos h', if_neg fun i => (e.1 i).2 h', if_pos h]
  · rw [if_pos h, if_neg h', if_pos (e.2 ⟨h, h'⟩)]
  · rw [if_neg h, if_neg fun i => h (e.1 i).1, if_neg h]
  · rw [if_neg h, if_neg fun i => h (e.1 i).1, if_neg h]

theorem shown_renew (V : Vault G) (rid S v z ask m hit) (c c' : Pieces G) (f : Prop) :
    { (V.renew (mix (.inr (.reveal rid S v z ask)) c c')).shown rid S v z ask m hit with foul := f } =
      Vault.renew c' { (V.renew c).shown rid S v z ask m hit with foul := f } := by
  have := repiece_shown V rid S v z ask m hit c c'
  simp only [Vault.renew, Vault.shown] at this ⊢
  rw [this]

theorem vault_renew {x : Ext G} (h : ∀ rid S v z ask, x ≠ .inr (.reveal rid S v z ask)) (V : Vault G) (T : Tape G)
    (c c' : Pieces G) : blindInner X M x (V.renew c', T) =
      (blindInner X M x (V.renew c, T)).map fun r => (r.1, (r.2.1.renew c', r.2.2)) := by
  simp only [blindInner, under, vault, fair_renew, lawWith_map, PMF.map_comp]
  rcases x with (x | x) | x
  · cases x with
    | draw i =>
      simp only [vault₀]
      show PMF.map _ (lawWith _ (if i ∉ G.corrupt ∧ V.F.known.isSome then _ else _) _) =
        PMF.map _ (lawWith _ (if i ∉ G.corrupt ∧ V.F.known.isSome then _ else _) _)
      split_ifs
      · simp only [lawWith_map, PMF.map_comp, comp_def, Vault.renew, repiece_repiece]
      · simp only [lawWith_pure, PMF.pure_map, comp_def, Vault.renew, repiece_repiece]
    | _ => simp only [vault₀, lawWith_map, PMF.map_comp, comp_def, Vault.renew, repiece_repiece]
  · simp only [vault₀, lawWith_map, PMF.map_comp, comp_def, Vault.renew, repiece_repiece]
  · cases x with
    | sides k => simp only [vault₀, lawWith_map, lawWith_call, blind, PMF.map_comp, comp_def, Vault.renew, repiece_repiece]
    | reveal => exact absurd rfl (h _ _ _ _ _)
    | world rid test =>
      simp only [vault₀, lawWith_map, PMF.map_comp, comp_def, Vault.renew, repiece_repiece]
      rfl

theorem blind_mix (x : Ext G) (V : Vault G) (T : Tape G) (c c' : Pieces G) : blindInner X M x (V.renew (mix x c c'), T) =
    (blindInner X M x (V.renew c, T)).map fun r => (r.1, (r.2.1.renew c', r.2.2)) := by
  by_cases h : ∃ rid S v z ask, x = .inr (.reveal rid S v z ask)
  · obtain ⟨rid, S, v, z, ask, rfl⟩ := h
    rw [blind_reveal, blind_reveal, PMF.pure_map, told_mix, fair_renew, fair_renew, shown_renew]
    rfl
  · have h' : ∀ rid S v z ask, x ≠ .inr (.reveal rid S v z ask) := fun _ _ _ _ _ e => h ⟨_, _, _, _, _, e⟩
    rw [mix_other h', vault_renew h' V T c c']

theorem blind_fresh (x : Ext G) (s : Vault G × Tape G) (F : Ext.Ans x × Vault G × Tape G → ℝ≥0∞) :
    mean (unif (Pieces G)) (fun c => mean (blindInner X M x (s.1.renew c, s.2)) F) = mean (unif (Pieces G)) fun c =>
      mean (blindInner X M x (s.1.renew c, s.2)) fun r => mean (unif (Pieces G)) fun c' => F (r.1, (r.2.1.renew c', r.2.2)) := by
  rw [← mean_exchange (fun u : Pieces G × Pieces G => (mix x u.1 u.2, mix x u.2 u.1)) (fun u => by
    ext rid b <;> simp only [mix] <;> split_ifs <;> rfl)]
  refine congrArg _ (funext fun c => ?_)
  rw [mean_comm]
  simp only [blind_mix, mean_map]

end SeedEngine.Proof.Game
