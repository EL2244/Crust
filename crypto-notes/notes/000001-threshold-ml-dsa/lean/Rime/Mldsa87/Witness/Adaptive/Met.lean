import Rime.Mldsa87.Proof.Adaptive.Top
import Rime.Mldsa87.Statement.AdaptiveLifts
import Rime.Mldsa87.Witness.Adaptive.Seize
import Rime.Mldsa87.Witness.Game
import Rime.Proof.Game.LiftTree
open Common.Hop Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Model.Adaptive
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Adaptive
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen Rime.Tool
open scoped ENNReal

/-- The count qH in the win loses nothing for an adversary that makes at most qH oracle calls. -/
def Uncut : Prop := ∀ (ρ : Row) (W : World ρ.n) (Φ : Face (signer ρ W)) x c (k : Model.Counts) least weak (A : Adaptive.Player Φ (Output ρ W)),
  (∀ vk, Law.Calls Sum.isLeft (A vk) k.qH) → Adaptive.chance Φ x c k least weak A ≤ Adaptive.printed Φ x c k least weak A
/-- At each row of liveRows, for each set C of fewer than T parties and each party h outside it, a world meets the
premises of the adaptive bounds, and an adversary within their hypotheses wins with a probability above 0. It corrupts
the world's set C at the start and then runs a static adversary (seize), so no witness here corrupts a party later.
The claim asks for no honest step before the win, and an adversary with no oracle call meets the caps, so it shows
that the premises agree and no more. -/
def Met : Prop := (∃ y : Choice, y.Ok) ∧ ∀ ρ ∈ liveRows, (∃ x : Tests, x.Ok ρ) ∧
  ∀ (C : Finset (Fin ρ.n)) (h : Fin ρ.n), #C < ρ.t → h ∉ C → ∃ (W : World ρ.n) (k : Model.Counts), W.C = C ∧ W.h = h ∧ k.Under W ∧
    (∃ w : Encoding.Wire (setting ρ W), Wired w) ∧
    (∀ least weak, ∃ (C' : ∀ cs, PieceSet (setting ρ (recast W cs))) (ld : Guess ρ → Fin ρ.n),
      ∀ cs ∈ pairs W ρ.t least weak, Bound.Fit (C' cs) (ld cs)) ∧
    Faces fun Φ : Face (signer ρ W) => ∀ x least weak, ∃ (F : Adaptive.Foe Φ) (N : ℕ), F.Caps Sum.isLeft 1 1 1 0 ∧ (∃ B, F.shadow = seize B) ∧
      Sends Sum.isLeft F.shadow N ∧ (∀ i, Law.Calls Sum.isLeft (F.shadow i) 1) ∧
      (Pos (Gains.counted 1) ∧ (Gains.counted 1).Bounds Sum.isLeft F.shadow) ∧
      0 < Adaptive.chance Φ x ρ.t k least weak F.shadow ∧ 0 < Adaptive.printed Φ x ρ.t k least weak F.shadow

namespace Meeting
section
variable {Q α σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {fin : α × ℕ → σ → ℝ≥0∞} {p : Q → Bool} {N : ℕ}
theorem val_uncut (same : ∀ a n s, n ≤ N → fin (a, 0) s ≤ fin (a, n) s) (A : Prog Q R α) : ∀ m n s, Law.Calls p A m → n + m ≤ N →
    Hop.val h fin ((·, 0) <$> A) s ≤ Hop.val h fin (A.serve (fun y n => (·, n + (p y).toNat) <$> call y) n) s := by
  induction A with
  | ret a => exact fun m n s _ e => (val_ret h fin _ s).le.trans ((same a n s (by omega)).trans (val_ret h fin _ s).ge)
  | draw l k ih =>
    exact fun m n s c e => (val_draw h fin l _ s).le.trans ((avg_le_avg fun b hb => ih b m n s (c b hb) e).trans (val_draw h fin l _ s).ge)
  | ask x k ih =>
    intro m n s c e
    have := c.1
    exact (val_ask h fin x _ s).le.trans ((avg_le_avg fun r _ => ih r.1 _ (n + (p x).toNat) r.2 (c.2 r.1) (by omega)).trans (val_ask h fin x _ s).ge)
end
variable {ρ : Row} {W : World ρ.n} {Φ : Face (signer ρ W)} {α : Type}
theorem take_calls (l : List (Fin ρ.n)) : Law.Calls Sum.isLeft (takeAll (Φ := Φ) l) 0 ∧
    Law.Calls (!Sum.isLeft ·) (takeAll (Φ := Φ) l) l.length := by
  induction l with
  | nil => exact ⟨trivial, trivial⟩
  | cons j l ih => exact ⟨⟨le_rfl, fun _ => ih.1⟩, ⟨Nat.succ_pos _, fun _ => ih.2⟩⟩
theorem seize_calls {B : Model.Player Φ α} {q} (c : ∀ i, Law.Calls Sum.isLeft (B i) q) (i) : Law.Calls Sum.isLeft (seize B i) q :=
  calls_le (take_calls _).1 (fun _ => calls_via (k := 1) (c _) fun y => by cases y <;> exact ⟨le_rfl, fun _ => trivial⟩) (by omega)
theorem seize_sends {B : Model.Player Φ α} {N} (c : Sends Sum.isLeft B N) : Sends Sum.isLeft (seize B) (W.C.toList.length + N) := fun _ =>
  calls_le (take_calls _).2 (fun _ => calls_via (k := 1) (c _) fun y => by cases y <;> exact ⟨le_rfl, fun _ => trivial⟩) (by omega)
theorem seize_foe (F : QuantumAdversary Φ) {q d h} (c : F.Caps Sum.isLeft 1 q d h) :
    ∃ F' : Adaptive.Foe Φ, F'.shadow = seize F.shadow ∧ F'.Caps Sum.isLeft 1 q d h := by
  let g : (y : Φ.O ⊕ Move ρ W) → Unit → Prog (Φ.O ⊕ Adaptive.Act ρ W) (Adaptive.Replies Φ) (Model.Replies Φ y × Unit) := fun y s => (·, s) <$> pass y
  have ora : ∀ y s, Sum.isLeft y → ∃ z, ∃ m : Adaptive.Replies Φ z → Model.Replies Φ y, Sum.isLeft z ∧ g y s = .ask z fun r => .ret (m r, s) := by
    rintro (o | y) s u
    exacts [⟨.inl o, id, rfl, rfl⟩, by cases u]
  refine ⟨⟨F.S, F.start, fun vk => _root_.Quantum.after (takeAll W.C.toList) fun _ =>
    Model.Hosted.tree g (fun a _ => .ret a) (F.tree fun j => if j ∈ W.C then none else vk j) ()⟩, funext fun vk => ?_, c.1, fun vk => ?_⟩
  · refine (Model.Hosted.after_shadow ..).trans (congrArg _ (funext fun _ => (Model.Hosted.tree_shadow ..).trans ?_))
    rw [Model.Hosted.serve_unit, map_bind']
    exact bind_pure _
  · refine Model.Hosted.after_caps (take_calls _).1 fun _ => Model.Hosted.tree_caps g (fun a _ => .ret a) ora ?_ (fun _ _ => trivial)
      (fun f s u => Model.Hosted.plain_kept g ora f s 1 u) _ _ _ _ _ (c.2 _)
    rintro (o | y) s u
    exacts [(u rfl).elim, ⟨le_rfl, fun _ => trivial⟩]
end Meeting
open Rime.Mldsa87.MaskedForm.Witness.Adaptive.Meeting

theorem uncut : Uncut := fun ρ W Φ x c k least weak A hA => by
  let Γ : Game (Model.Keys ρ W) (Adaptive.Replies Φ) (Output ρ W × ℕ) := Game.on Φ.ν (opening.via Φ.text) (Adaptive.host Φ x) fun f s =>
    (· && decide (f.2 ≤ k.qH)) <$> (Adaptive.final c k least weak f.1 s).via Φ.text
  have e : Adaptive.chance Φ x c k least weak A = Γ.chance fun vk => (·, 0) <$> A vk := by
    unfold Adaptive.chance Adaptive.game Γ
    rw [chance_on, chance_on]
    simp only [play, Adaptive.serve_map, bind_map_left, Nat.zero_le, decide_true, Bool.and_true, id_map']
  have fin (a : Output ρ W) (n : ℕ) (s : Adaptive.State ρ W × Tab Φ.V) : Γ.fin (a, n) s =
      avg (lazy Φ.ν ((Adaptive.final c k least weak a s.1).via Φ.text) s.2) fun b => indB (b && decide (n ≤ k.qH)) := by
    simp only [Game.fin, Γ, Game.on, raise_lower]
    rw [lazy_map, map_true]
  show _ ≤ Γ.chance _
  rw [e, ← ENNReal.ofReal_le_ofReal_iff (chance_nonneg _ _), valued, valued]
  refine avg_le_avg fun y _ => val_uncut (p := Sum.isLeft) (N := k.qH) ?_ (A y.1.1) k.qH 0 _ (hA _) (by omega)
  intro a n (s : Adaptive.State ρ W × Tab Φ.V) l
  exact (fin a 0 s).le.trans (le_of_eq_of_le (by simp [l]) (fin a n s).ge)
theorem met : Met := by
  obtain ⟨hy, hx, -, hE⟩ := claims.2.2.2
  refine ⟨hy, fun ρ hρ => ⟨hx ρ hρ, fun C h hc hh => ?_⟩⟩
  obtain ⟨W, hC, hW, -, -, ⟨C', ld, f⟩, hU, hw, hF⟩ := hE ρ hρ C h hc hh
  have one (Φ : Face (signer ρ W)) (st : Φ.Steady) (H : ∀ x least weak, ∃ (F : QuantumAdversary Φ) (N : ℕ), F.Caps Sum.isLeft 1 1 1 0 ∧
      Sends Sum.isLeft F.shadow N ∧ (∀ i, Law.Calls Sum.isLeft (F.shadow i) 1) ∧ (Pos (Gains.counted 1) ∧ (Gains.counted 1).Bounds Sum.isLeft F.shadow) ∧
      0 < Model.chance x Φ (counts ρ) least weak F.shadow ∧ 0 < Model.printed x Φ (counts ρ) least weak F.shadow)
      (x least weak) : ∃ (F : Adaptive.Foe Φ) (N : ℕ), F.Caps Sum.isLeft 1 1 1 0 ∧ (∃ B, F.shadow = seize B) ∧ Sends Sum.isLeft F.shadow N ∧
      (∀ i, Law.Calls Sum.isLeft (F.shadow i) 1) ∧ (Pos (Gains.counted 1) ∧ (Gains.counted 1).Bounds Sum.isLeft F.shadow) ∧
      0 < Adaptive.chance Φ x ρ.t (counts ρ) least weak F.shadow ∧ 0 < Adaptive.printed Φ x ρ.t (counts ρ) least weak F.shadow := by
    obtain ⟨F, N, caps, n, q, p, pos, -⟩ := H x least weak
    obtain ⟨F', e, caps'⟩ := seize_foe F caps
    have q' := seize_calls q
    have pos' := pos.trans_le (stronger ρ W _ x ρ.t _ least weak _ st (hC ▸ hc))
    refine ⟨F', W.C.toList.length + N, caps', ⟨_, e⟩, ?_⟩
    rw [e]
    exact ⟨seize_sends n, q', ⟨p.1, (Pass.meets _ _ _ _ _).1 _ 1 q'⟩, pos', pos'.trans_le (uncut ρ W Φ x _ _ least weak _ q')⟩
  have st := steadies ρ W
  exact ⟨W, _, hC, hW, hU, hw, fitting ρ (live_cases ρ hρ).2.1 W f.sound f.small, one _ st.1 hF.1, fun w k whole =>
    one _ (st.2 w k whole) (hF.2 w k whole)⟩
theorem nonempty : Uncut ∧ Met := ⟨uncut, met⟩
end Rime.Mldsa87.MaskedForm.Witness.Adaptive
