import Rime.Estimates.Repair.Proof.HashBytes.Game
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellEufForge
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell.Told
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {w : ℕ} {C' : PieceSet G} {ld : Party G}
def told (x : Call T) (s : Now T) : Full T (x.Reply × Now T) := (Whole.toEufOpen T).host x s
theorem told_spare (n : ℕ) (o : Option ℕ) (q : Party G) (s : Now T) : told (.spare n o q) s = pure (s.1.spared True n o q, s) := rfl
theorem told_cases (x : Call T) : (∃ n o q, x = .spare n o q) ∨ (∀ s, told x s = serve x s) ∧ ∀ n o q, x ≠ .spare n o q := by
  cases x <;> first | exact .inl ⟨_, _, _, rfl⟩ | exact .inr ⟨fun _ => rfl, fun _ _ _ e => nomatch e⟩
theorem cnt_told (fit : Fit T C' ld w) (x : Call T) (s : Now T) : Cnt (told x s) (work G w) 1 := by
  obtain ⟨n, o, q, rfl⟩ | ⟨e, -⟩ := told_cases x
  · exact cnt_pure _
  · exact e s ▸ cnt_serve fit x s
theorem told_holds (x : HonestParty G → Key) (c : Call T) (s : Now T) (L) (h : Holds x s L) :
    Leaves (fun r => Holds x r.1.2 r.2) ((told c s).serve (track x) L) := by
  obtain ⟨n, o, q, rfl⟩ | ⟨e, -⟩ := told_cases c
  · exact h
  · exact e s ▸ serve_holds x c s L h
def whole (A : Attacker T) (y : (Party G → Option G.W.identity.VK) × Now T) : Full T (Option (Forged G)) :=
  (A y.1).serve told y.2 >>= fun r => low (found r.1 r.2)
theorem whole_host (fit : Fit T C' ld w) (A : Attacker T) (y) : Law.Calls hostCell (whole A y) 0 := by
  have (p : Prog (Call T) Call.Reply (Forgery G)) (s : Now T) : Law.Calls hostCell (p.serve told s) 0 := by
    induction p generalizing s with
    | ret a => trivial
    | draw q k ih => exact fun b _ => ih b s
    | ask x k ih => exact calls_add (m := 0) (cnt_told fit x s).2 fun r => ih r.1 r.2
  exact calls_add (m := 0) (this ..) fun r => (cnt_found ..).2
theorem whole_wins (x : HonestParty G → Key) (A : Attacker T) :
    Leaves (fun r => ∀ f ∈ r.1, Wins x f r.2) ((whole A (begin fun i => (G.W.identity.gen (x i)).1)).serve (track x) []) := by
  have run (p : Prog (Call T) Call.Reply (Forgery G)) (s : Now T) (L) (h : Holds x s L) :
      Leaves (fun r => Holds x r.1.2 r.2) ((p.serve told s).serve (track x) L) := by
    induction p generalizing s L with
    | ret a => exact h
    | draw q k ih => exact fun b => ih b s L h
    | ask c k ih => exact (serve_then ..) ▸ leaves_bind (told_holds x c s L h) fun r t => ih r.1.1 r.1.2 r.2 t
  rw [whole, serve_then]
  refine leaves_bind (run _ _ _ ⟨fun i => dif_pos i.2, by simp, by simp [begin]⟩) fun r t => ?_
  rw [low_track, found]
  cases e : r.1.2.2.forged with
  | none => exact leaves_bind (leaves_map (P := fun o => ∀ f ∈ o, Wins x f r.2) _ fun _ _ e => spot_wins t e) fun _ t => t
  | some f => exact fun _ e' => by cases e'; exact t.2.2 f e
def spotting (T : Signer G) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  Game.on (law T) (opening T) (fun x s => (told x s).via signer) fun f s => (·.isSome) <$> found f s
theorem spotting_le (fit : Fit T C' ld w) (A : Attacker T) :
    (spotting T).chance A ≤ (forging (HonestParty G) G.W.identity).chance ((Whole.toEufOpen T).run A) := by
  have := countable_below fit.count
  rw [spotting, forging, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have e : play (opening T) (fun x s => (told x s).via signer) (fun f s => (·.isSome) <$> found f s) A =
      opening T >>= fun y => ((·.isSome) <$> whole A y).via signer := by
    simp only [play, whole, Hop.via_bind, Hop.via_serve, low_signer, map_eq_pure_bind, LawfulMonad.bind_assoc, Hop.via_pure]
  rw [e, ← Moment.fill_all (ν := law T) (e := fun i : HonestParty G => .inr (.seed i .host)) (T := fun _ => none)
    (fun a b h => Subtype.ext (by simpa using h)) (fun _ => rfl) (fun _ => rfl) preset (fun x i => dif_pos i.2) fun x z h => ?_]
  · rw [play, map_eq_pure_bind, LawfulMonad.bind_assoc, bind_true, lazy_sample, bind_true]
    refine avg_unif (α := HonestParty G → Key) _ _ _ _ fun x => ?_
    rw [lazy_opening]
    refine (off_host x _ (calls_add (m := 0) (whole_host fit A _) fun _ => calls_pure _) _ (fun _ => none) (fun i => dif_pos i.2) fun z h => ?_).trans ?_
    · unfold preset; split
      · cases h
      · rfl
    refine le_trans ?_ (congrArg (· true) (lazy_forging x (whole A (begin fun i => (G.W.identity.gen (x i)).1)) _ (fun _ => none) [])).ge
    rw [← map_eq_pure_bind, Hop.via_map, ← track_keyed x _ [], Functor.map_map]
    refine lazy_le' _ _ _ fun g => ?_
    rw [fixed_map, fixed_bind, map_true, bind_true]
    refine avg_le_avg fun r hr => ?_
    have := leaves_fixed g (whole_wins x A) r hr
    rcases r with ⟨_ | f, L⟩
    · simp [indB]
    · simp [indB, fixed_pure, (this f rfl).1, (this f rfl).2]
  · unfold preset; split
    · split_ifs with c
      · exact (h ⟨_, c⟩ rfl).elim
      · rfl
    · rfl
end Rime.Estimates.Repair.Still.Keygen.Shell.Told
