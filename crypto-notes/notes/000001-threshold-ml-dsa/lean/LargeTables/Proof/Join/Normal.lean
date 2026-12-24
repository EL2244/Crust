import LargeTables.Proof.Join.Normal.Relay

/-! # The game on messages with the second translator, on one family of oracles -/
noncomputable section
namespace LargeTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open MoulinTables.Run.Normal (join keeps_inl keeps_inr mean_aside accepts_via)
open MoulinTables (Shares Item)
open LargeTables.Wire (Stock)
open scoped ENNReal
namespace Normal
variable {p : Profile} {F : Frame p} {α : Type} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) (key : KeyOnly.Key)

/-- The host of the game on messages. -/
def gameCode : (x : Bytes ⊕ Wire.Turn F.rings) → Stock F.rings →
    Wire.With F.rings Bytes (fun _ => Out) (Two (fun _ => Out) Wire.Turn.Reply x × Stock F.rings)
  | .inl z, s => (·, s) <$> Wire.hashed z
  | .inr x, s => Wire.turn C N C' ν key x s
/-- The laws of the translator's own oracles. -/
def ownLaw : (z : F.setting.Hash ⊕ F.Table ⊕ Wire.Table F.rings) → PMF (Two (Hash.Ans F.setting) (Two (Table.Val (F := F)) (Wire.Table.Val (R := F.rings))) z)
  | .inl z => Hash.law _ z | .inr (.inl z) => z.law | .inr (.inr z) => z.law
theorem split_table (T : Tab (Two (Hash.Ans F.setting) (Two (Table.Val (F := F)) (Wire.Table.Val (R := F.rings))))) : ∃ a c e, T = join a (join c e) :=
  ⟨fun z => T (.inl z), fun z => T (.inr (.inl z)), fun z => T (.inr (.inr z)), funext fun z => by rcases z with z | z | z <;> rfl⟩
def J' (T : Tab (Two (Hash.Ans F.setting) (Two (Table.Val (F := F)) (Wire.Table.Val (R := F.rings))))) (b : Tab fun _ : Bytes => Out)
    (d : Tab (Wire.Table.Val (R := F.rings))) : Tab (ZV F) := J (fun z => T (.inl z)) b (fun z => T (.inr (.inl z))) d fun z => T (.inr (.inr z))
theorem wire_abs (x : F.Relay α) (w) (T b d) :
    (lawWith (Common.under (Common.under (Common.under (ro fun _ => unif Out) (keeps Wire.Table.law)) (gameCode C C' N ν key)) (keeps ownLaw)) x
      (T, w, d, b)).map (fun r => (r.1, r.2.2.1, J' r.2.1 r.2.2.2.2 r.2.2.2.1)) = lawWith (Common.under (ro law) (relayCode C C' N ν key)) x (w, J' T b d) := by
  refine lawWith_abs (fun s : _ × _ × _ × _ => (s.2.1, J' s.1 s.2.2.2 s.2.2.1)) (fun z s => ?_) x (T, w, d, b)
  obtain ⟨T, v, d, b⟩ := s
  obtain ⟨a, c, e, rfl⟩ := split_table T
  have j (a c e b d) : J' (F := F) (join a (join c e)) b d = J a b c d e := rfl
  rcases z with (z | z) | z | z | z
  · rw [keeps_inl, Common.under, gameCode, lawWith_map, Wire.hashed, lawWith_call, keeps_inl]
    simp only [Common.under, relayCode, lawWith_map, j, roHash, PMF.map_comp]; rfl
  · rw [keeps_inl, Common.under, gameCode]
    conv_rhs => rw [Common.under, relayCode, wiredO, j]; erw [withP]
    simp only [PMF.map_comp]; rfl
  · rw [keeps_inr, ro_inl]
    simp only [Common.under, relayCode, lawWith_map, j, primed, lawWith_call, PMF.map_comp]; rfl
  · rw [keeps_inr, ro_inr, ro_inl]
    simp only [Common.under, relayCode, lawWith_map, j, roKeys, PMF.map_comp]; rfl
  · rw [keeps_inr, ro_inr, ro_inr]
    simp only [Common.under, relayCode, lawWith_map, j, roSpare, PMF.map_comp]; rfl
theorem game_eq (A : Wire.Player F.rings (Bytes × Sig)) : Wire.game C N C' ν (beside (pure ())) (fun _ => A) = (do
    let y ← sample (beside (pure ()))
    let r ← aside Wire.Table.law (A.serve (gameCode C C' N ν y.1) {})
    pure ((← accepts call 55 y.1.pub.pk r.1.1 r.1.2) ∧ r.2.desk.book.key ≠ none ∧ r.1.1 ∉ r.2.desk.book.signed)) := by
  rw [Wire.game]
  refine congrArg _ (funext fun ⟨key, w⟩ => ?_)
  dsimp only
  congr 3
  funext x s; rcases x with x | x <;> rfl
/-- The first call shows the key. -/
theorem first_call {τ : Type} (g : (z : Z F) → τ → PMF (ZV F z × τ)) (t : τ) :
    ∃ w, lawWith g (wiredO C C' N ν key .key {}) t = .pure ((shownKey key, w), t) := by
  refine ⟨{ desk := { book := { key := shownKey key, keyed := True } } }, ?_⟩
  simp only [wiredO, Wire.turn, Wire.Stock.asks, Book.step, if_false, serve_map, vault, serve_call, Vault.answer, via_map, via_sample, lawWith_map,
    lawWith_sample, pure, PMF.pure_map]
  rfl

theorem right_normal (dealer : Bool) (P : F.Runner) :
    Pr (Wire.game C N C' ν (beside (pure ())) fun _ => toWire C C' N X dealer P) = (Over.odds (gameR C C' N X ν dealer P)).toReal := by
  rw [game_eq, odds_eq, gameR, Common.Pr, law_eq_lazy, ← mean_ind_true, MoulinCores.Blur.lazy_ro, mean_map, mean_lawWith_sample_seq, mean_lawWith_sample_seq]
  refine congrArg _ ?_
  rw [beside]
  simp only [bind, pure, mean_bind, mean_pure]
  refine congrArg _ (funext fun key => ?_)
  refine (mean_lawWith_seq _ _ _ _ _).trans ?_
  rw [mean_aside, mean_lawWith_serve, toWire, mean_lawWith_map]
  refine (mean_aside ownLaw _ _ _ _).trans ?_
  let φ (r : ((Bytes × Sig) × F.Home × F.setting.Func) × Stock F.rings × Tab (ZV F)) : ℝ≥0∞ :=
    mean (lawWith (ro law) (winsR key r.1.1 r.2.1) r.2.2) fun y => ind y.1
  refine Eq.trans (congrArg _ (funext fun r => ?_)) (((mean_map _ _ φ).symm.trans (congrArg (mean · φ) (wire_abs C C' N ν key _ _ _ _ _))).trans ?_)
  · obtain ⟨⟨⟨msg, σ'⟩, s⟩, T, W, d, b⟩ := r
    simp only [φ, winsR]
    rw [accepts_via onHash, mean_lawWith_seq, J', hashedP, mean_map]
    simp only [mean_lawWith_pure]
    exact (mean_lawWith_seq _ _ _ _ _).trans (by simp only [← Prog.pure_eq, mean_lawWith_pure])
  have none : J' (F := F) (fun _ => none) (fun _ => none) (fun _ => none) = fun _ => none := J_none
  rw [none]
  refine (mean_lawWith_serve (ro law) (relayCode C C' N ν key) _ _ _ fun r => φ (r.1.1, r.1.2, r.2)).symm.trans ?_
  refine Eq.trans ?_ (mean_lawWith_seq _ _ _ _ _).symm
  obtain ⟨w, hw⟩ := first_call (F := F) C C' N ν key (ro law) fun _ => Option.none
  rw [serve_seq, runR, mean_lawWith_seq, mean_lawWith_seq, wiredAll, mean_lawWith_seq]
  erw [wired_serve]
  rw [hw, mean_pure, mean_pure, wiredAll, mean_lawWith_pure, whole_eq, serve_serve_pair, mean_lawWith_map]
  congr 2
  congr 1; funext x s
  rcases x with z | x
  · simp only [serve_map, serve_call, relayCode, hostOf, Functor.map_map]
  · erw [relayed_serve]; simp only [hostOf, Functor.map_map]; exact id_map _
end Normal

theorem normal : Normal := fun _ _ X C C' N ν dealer =>
  ⟨fun P => ⟨Normal.left_normal C C' N X ν dealer P, Normal.right_normal C C' N X ν dealer P⟩, fun _ P E => Normal.left_event C C' N X ν dealer P E⟩

end LargeTables.Run
