import LargeRobust.Statement.Steps
import OutsideTables.Witness.Wins

/-! # The game with burns and votes can be won and lost

A forger with no bound on its work asks for the key, finds a short key for t and signs the empty message. It wins exactly as often as the key passes its test. A forger
whose output sets all hints never wins, whatever it did before. -/
noncomputable section
namespace LargeRobust.Witness
open Common Common.KeyOnly Function Classical
open MoulinCores.Wire.Witness.Wins (rob)
open MoulinTables (KeyTest)
open MoulinTables.Witness (shownKey pr_zero)
open OutsideTables.Witness (pr_game heavy heavy_refused)
variable {p : LargeTables.Profile} {W : Wires p} {α : Type} (C C' : Finset p.Party) (Q : ℕ)

def thief : Adversary W (Bytes × Sig) := call (R := Two (fun _ => Out) fun x : Call W => x.Reply × Book W) (.inr .key) >>= fun r =>
  (rob r.1).via fun z => call (R := Two (fun _ => Out) fun x : Call W => x.Reply × Book W) (.inl z)
/-- **The game can be won,** exactly as often as a stock key passes the key test. -/
theorem winnable : Pr (game C C' Q (thief (W := W))) = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal ∧ 0.66 ≤ Pr (game C C' Q (thief (W := W))) := by
  refine pr_game (Prog.Same.right _ fun key => ?_)
  have a (c : P (Bytes × Sig)) (B : Book W) : (c.via fun z => call (R := Two (fun _ => Out) fun x : Call W => x.Reply × Book W) (.inl z)).serve (σ := Book W)
      (fun | .inl x, B => (·, B) <$> hash x | .inr x, B => (fun r => (r, r.2)) <$> Book.step C C' Q x B) B = (·, B) <$> c.via hash := by
    rw [serve_via, ← serve_still]
    exact congrArg (fun g => Prog.serve g c B) (funext₂ fun z B => serve_call ..)
  have b (c : P (Bytes × Sig)) (V : Vault W) : (c.via hash).serve (keeper key) V = (·, V) <$> c := by
    rw [serve_via]
    conv_rhs => rw [← via_self c, ← serve_still]
    exact congrArg (fun g => Prog.serve g c V) (funext₂ fun z V => serve_call ..)
  have e : ((around C C' Q (thief (W := W))).serve (keeper key) {}).Same
      ((fun r => ((r, ({ key := shownKey key, keyed := True } : Book W)), ({} : Vault W))) <$> rob (shownKey key)) := by
    have k : Book.step C C' Q .key {} = (fun k => (k, ({ key := k, keyed := True } : Book W))) <$> vault .key := by
      rw [Book.step, if_neg not_false]
    have t : around C C' Q (thief (W := W)) = vault .key >>= fun r => (·, ({ key := r, keyed := True } : Book W)) <$> (rob r).via hash := by
      rw [around, thief, serve_seq, serve_call]
      refine (congrArg (fun c => ((fun r => (r, r.2)) <$> c) >>= _) k).trans ?_
      rw [Functor.map_map, bind_map_left]
      exact congrArg _ (funext fun r => a _ _)
    rw [t, serve_seq, vault, serve_call]
    refine (Prog.Same.left (.of_eq (congrArg sample (PMF.pure_map ..))) _).trans ((Prog.Same.sample_pure _ _).trans (.of_eq ?_))
    rw [serve_map, b, Functor.map_map]; rfl
  exact (e.left _).trans (.of_eq (by rw [bind_map_left]; rfl))
/-- **It can be lost.** -/
theorem losable (A : Adversary W α) (msg : Bytes) : Pr (game C C' Q ((fun _ => (msg, heavy)) <$> A)) = 0 := pr_zero fun H a ha => by
  obtain ⟨key, -, ha⟩ := (Threshold.Witness.mem_support_fixed_bind H).1 ha
  obtain ⟨r, hr, ha⟩ := (Threshold.Witness.mem_support_fixed_bind H).1 ha
  rw [around, serve_map, serve_map, Threshold.Witness.fixed_map, PMF.mem_support_map_iff] at hr
  obtain ⟨y, -, rfl⟩ := hr
  exact heavy_refused H _ _ a ha

end LargeRobust.Witness
