import RangeKeys.Proof.TightPlan
import RangeKeys.Proof.Top
import RangeKeys.Proof.Counts
/-! # `toMany` as a layer: gains and output -/
noncomputable section
namespace RangeKeys.Tight
open Common Common.Hop ShortLived RangeKeys.Lists Classical Finset Function
variable {G : Setting} (E : Fin G.f ↪ Party G) {α : Type}

abbrev Ranked (G : Setting) := List (Fin G.U) × Shown G
/-- The frame with a last step that does nothing. -/
def manyFrame := around (R' := Many.Move.Reply) Own.law pure hashed (([], fun _ => none) : Ranked G) (meets E)
  fun _ _ _ _ => (pure () : Above G Unit)
/-- The last step, which names a signer. -/
def naming (a : Rho × Mat) (f : RangeKeys.Forgery G) (s : RangeKeys.State G) (o : List (Fin G.U)) :
    Above G (ℕ × Bytes × List Sig) := do
  let mu ← digest hashed f.pk f.msg
  pure (o.findIdx (Short a f mu s ·), f.msg, f.sigs)
def manyLayer : Layer ((Rho × Mat) × Keys G) (RangeKeys.Move.Reply (G := G)) (RangeKeys.Forgery G) (Rho × Mat)
    (Many.Move.Reply (X := Pad G.b) (Off := Mat × Pad G.b)) (ℕ × Bytes × List Sig) :=
  ⟨(manyFrame E).σ, Own G, Own.Ans, Own.law, (manyFrame E).first, (manyFrame E).host,
    fun f u => naming u.1.1 f u.2.1 u.2.2.1⟩
theorem toMany_eq (𝒜 : RangeKeys.Adversary G) : toMany E 𝒜 = (manyLayer E).run 𝒜 := by
  funext a
  unfold toMany Layer.run
  congr 1
  refine Eq.trans ?_ (Law.bind_assoc (each G.N fun _ => G.Γ.keygen.via hashed) _ _).symm
  refine congrArg (Prog.bind _) (funext fun k => ?_)
  refine Eq.trans ?_ (congrArg (· >>= fun r : RangeKeys.Forgery G × ((Rho × Mat) × Pairs G) × RangeKeys.State G × Ranked G =>
      naming r.2.1.1 r.1 r.2.2.1 r.2.2.2.1)
    (Reshare.serve_const (fun c : (Rho × Mat) × Pairs G => Law.nest (RangeKeys.host c.1) (meetAll hashed (meets E) c.1.2 c.2))
      (𝒜 (a, fun j => (k j).1)) (a, k) (.empty, ([], fun _ => none)))).symm
  refine Eq.trans (congrArg (fun h => Prog.serve h ((𝒜 (a, fun j => (k j).1)).serve (RangeKeys.host a) .empty) (([], fun _ => none) : Ranked G) >>=
      fun r => naming a r.1.1 r.1.2 r.2.1) (show _ = meetAll hashed (meets E) a.2 k from ?_)) ?_
  · funext x K; rcases x with y | y <;> rfl
  rw [serve_serve_pair, bind_map_left, bind_map_left]
  rfl
theorem toMany_leaves {𝒜 : RangeKeys.Adversary G} {m : ℕ} (h : ∀ i, Leaves (·.sigs.length ≤ m) (𝒜 i)) (a) :
    Leaves (·.2.2.length ≤ m) (toMany E 𝒜 a) :=
  RangeKeys.leaves_bind (leaves_serve (P := (·.2.2.length ≤ m)) (leaves_any _ fun _ => RangeKeys.leaves_bind
    (leaves_serve (leaves_serve (h _) _ _) _ _) fun _ h => leaves_any _ fun _ => by exact h) _ _) fun _ h => by exact h
theorem weigh_at {k n j : ℕ} {f : RangeKeys.Lower G α} (h : Weigh ShortLived.Move.isHash k f n) :
    Weigh Many.Move.isHash k (f.via (atSigner j)) n := by
  induction f generalizing n with
  | ret b => trivial
  | draw p g ih => exact h
  | ask y g ih =>
    rcases y with m | z
    · cases m with
      | hash x => exact ⟨rfl, h.2.1, fun r => ih r (h.2.2 r)⟩
      | _ => cases h.1
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_at {n j : ℕ} {f : RangeKeys.Lower G α} (h : f.Calls (onBelow ShortLived.Move.isHash) n) :
    (f.via (atSigner j)).Calls (onBelow Many.Move.isHash) n := by
  induction f generalizing n with
  | ret b => trivial
  | draw p g ih => exact fun b => ih b (h b)
  | ask y g ih =>
    rcases y with m | z
    · cases m <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem many_profile : (manyLayer E).Profile RangeKeys.Move.isHash Many.Move.isHash (max · 2) := by
  show (manyFrame E).Profile RangeKeys.Move.isHash Many.Move.isHash (max · 2)
  refine Count.around_profile _ _ _ _ _ _
    (fun _ x _ => ⟨hashed x, rfl, fun k => weigh_below rfl (le_max_left ..)⟩) fun _ e op K => ?_
  obtain ⟨f, e1, e2⟩ := Count.answerG_reads e op K.2
  refine ⟨f.via (atSigner 0), ?_, fun k => weigh_at (e2 k)⟩
  show (fun r => (r.1, K.1, r.2)) <$> (answerG e op K.2).via (atSigner 0) = _
  rw [e1, Common.via_map, Functor.map_map]
theorem meets_calls (A : Mat) (y : Need G) (K : Ranked G) :
    (meets E A y K).Calls (onBelow Many.Move.isHash) (Count.loud y).toNat := by
  unfold meets; split
  · exact .map (calls_at (Count.simulated_calls A _ y K.2))
  · rename_i κ _
    have tail (o : List (Fin G.U)) : ((fun r => (r.1, o, r.2)) <$> (simulated E A (some κ) y K.2).via (atSigner (o.idxOf κ))).Calls
        (onBelow Many.Move.isHash) (Count.loud y).toNat := .map (calls_at (Count.simulated_calls A _ y K.2))
    exact .ite (tail _) (.bind_le (.map (.call_zero rfl 0)) tail (Nat.zero_add _).le)
variable {E}
theorem many_own {w : ℕ} (hG : G.Fit E w) {𝒜 : RangeKeys.Adversary G} {n : ℕ} (m : ℕ) (hA : Sends RangeKeys.Move.isHash 𝒜 n) :
    (manyLayer E).Own RangeKeys.Move.isHash (onBelow Many.Move.isHash) 𝒜 (G.extra w n m) := by
  have hh (x) : (hashed x : Above G Out).Calls (onBelow Many.Move.isHash) 1 := .call_one _
  have onH {β : Type} {p : P β} (hp : p.Calls (fun _ => true) w) : (p.via hashed : Above G β).Calls (onBelow Many.Move.isHash) w :=
    (Prog.Calls.via (k := 1) (fun x => hh x) hp).mono (by omega)
  have spend {β : Type} {p : Above G β} {k : ℕ} (hp : p.Calls (onBelow Many.Move.isHash) k) :
      Law.Spends (onBelow Many.Move.isHash) p k fun _ _ => True := spends_of hp.law (RangeKeys.leaves_true p)
  have hN : w ≤ G.N * w := Nat.le_mul_of_pos_left _ hG.size.1
  refine (Hop.owns _ _ _ _ _ _ _ _ (manyLayer E) _ _ 𝒜 n hA).1 (fun _ => True) _ ⟨fun i => spend ?_, ?_, ?_⟩
  · exact .bind_le (a := 0) (.pure _ 0) (fun _ => .bind (.each fun _ => onH hG.calls.1) fun _ => .pure _ 0) (by omega)
  · rintro (x | ⟨e, op⟩ | ⟨κ, l, x⟩ | ⟨i, y⟩) ⟨k, s, u⟩ hx -
    · exact absurd rfl hx
    · exact absurd rfl hx
    · refine spend (.map (.map ?_))
      simp only [RangeKeys.host, serve_ite, serve_via, serve_call]
      exact .ite (.pure _ _) ((Prog.Calls.serve (k := 1) (fun y u => (meets_calls E _ y u).mono (by simp))
        (Count.act_calls ..) u).mono (by omega))
    · refine spend (.map (.map ?_))
      simp only [RangeKeys.host, serve_ite, serve_map, serve_call]
      exact .ite (.map (.map ((onH (hG.calls.2.1 _ _)).mono (by omega)))) (.pure _ _)
  · exact fun f u _ => (Prog.Calls.bind_le (b := 0) (Prog.Calls.digest (k := 1) hh _ _) (fun _ => .pure _ 0) (by omega)).law
theorem manyCounts : ManyCounts := fun G E w hG 𝒜 n m v hA hv => by
  refine ⟨?_, toMany_leaves E hA.2⟩
  rw [toMany_eq]
  exact rulesPass _ _ _ _ _ _ _ _ _ _ _ _ (many_profile E) (frame_nonempty G (([], fun _ => none) : Ranked G)) 𝒜 v _
    (many_own hG m hA.1) hv
end RangeKeys.Tight
