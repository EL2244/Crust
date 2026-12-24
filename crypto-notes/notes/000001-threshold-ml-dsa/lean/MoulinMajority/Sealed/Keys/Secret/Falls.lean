import MoulinMajority.Sealed.Keys.Proof.Secret
import MoulinMajority.Sealed.Keys.Secret.Control
import MoulinMajority.Sealed.Keys.Witness.Main
import MoulinMajority.Sealed.Witness.Signs
/-! # The game on secrets can be won -/
noncomputable section
namespace MoulinMajority.Sealed.Keys
open Classical Finset Common Common.Threshold Common.Hop Moulin.Proof
variable {G : Setup} {W : Wire G} {α : Type}

theorem full (o : (z : Oracle G) → Oracle.Ans G z) (z) : o z ∈ (Oracle.law G z).support := by
  rcases z with (z | x) | x
  · cases z <;> exact PMF.mem_support_uniformOfFintype _
  · cases x with
    | keyed _ u => cases u <;> exact PMF.mem_support_uniformOfFintype _
    | _ => exact PMF.mem_support_uniformOfFintype _
  · cases x <;> exact PMF.mem_support_uniformOfFintype _
/-- A right guess after a path has a chance above 0. -/
theorem exposed {o} {p : Net W α} {a : Guess G} {y} (my : y ∈ (fixed o ((model W).play G.corrupt fun _ => p)).support) (b : Budget y.2.log)
    (cap : Capped y.2.log) (f : fixed o (found a y.2) = .pure True) : 0 < exposure W fun _ => (fun _ => a) <$> p := by
  rw [exposure, Model.adv, MoulinMajority.Threshold.pr_lazy]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Moulin.Base.Four.Wit.Walk.Walk.lazy (full o) (MoulinMajority.Witness.walk_of_mem_fixed o _ ?_) _ nofun))
    (PMF.apply_ne_top _ _)
  rw [fixed_map, Model.game, fixed_bind]
  refine (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_bind_iff ..).2 ⟨(a, y.2), ?_, ?_⟩, by simp⟩
  · rw [Model.play, fixed_bind] at my ⊢
    obtain ⟨z, mz, my⟩ := (PMF.mem_support_bind_iff ..).1 my
    refine (PMF.mem_support_bind_iff ..).2 ⟨z, mz, ?_⟩
    dsimp only at my ⊢
    rw [Common.serve_map, fixed_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨y, my, rfl⟩
  · dsimp only
    rw [fixed_bind, f, PMF.pure_bind]
    exact (PMF.mem_support_pure_iff ..).2 (eq_true ⟨trivial, b, cap⟩).symm
theorem steady_play (hG : G.Ok) {o} {A : Threshold.Adversary (layered W) α} {y} (my : y ∈ (fixed o ((model W).play G.corrupt A)).support) : Steady y.2 := by
  have all (p : Prog (Threshold.Move (layered W)) Threshold.Move.Reply α) (c) (h : Steady c) : Pay (fun _ => 0) (p.serve (model W).answer c) 0 fun y => Steady y.2 := by
    induction p generalizing c with
    | ret a => exact h
    | draw q k ih => exact fun b _ => ih b c h
    | ask x k ih => exact Pay.bind (n := 0) (m := 0) (steady_step hG x h) fun r u => ih r.1 r.2 u
  have e : (model W).play G.corrupt A = start' W >>= fun z => (A z.1).serve (model W).answer z.2 := by
    simp only [Model.play, start', bind_map_left]
  exact (Pay.bind (n := 0) (m := 0) steady_start fun z h => all (A z.1) z.2 h).support o y (e ▸ my)
open MoulinMajority.Witness MoulinMajority.Witness.More Seen in
theorem keyFalls : KeyFalls := by
  obtain ⟨key, xs, w, s, cy, W, dec, T, N, -, t0, -, -, -, -, hW, made⟩ := made_key
  have run (o) (like : Akin (table fineTable T 0) o) : ∃ y ∈ (fixed o ((model W).play (trio 1).corrupt fun _ => making W dec N)).support,
      Budget y.2.log ∧ Capped y.2.log ∧ (∀ i, ((y.2.state i).2.records.lookup key).isSome) ∧ fixed o (found (.key key 0) y.2) = .pure True := by
    obtain ⟨c, a, rc, ring, made, at', look⟩ := made 0 o like
    have every : mk0.parties = univ := trio_on_zero
    let j₀ : Party (trio 1) := ⟨0, by decide⟩
    have ran' (t rid) (v : Ran c.log t rid) : t = mk0 ∧ rid = 0 := let ⟨_, _, _, _, _, _, m, e⟩ := v; (at'.marks _ _ _ _ _ m).2 _ e
    refine ⟨_, play_mem rfl _, ?_⟩
    rw [made]
    refine ⟨fun t rid v => ?_, ⟨(Set.ncard_le_ncard (t := {0}) fun rid v => ?_).trans (by rw [Set.ncard_singleton]; rfl),
      (Set.ncard_le_ncard (t := ∅) fun rid v => ?_).trans (by rw [Set.ncard_empty]; exact Nat.zero_le _)⟩, fun i => by rw [(at'.state i).2.1, look]; rfl, ?_⟩
    · obtain ⟨rfl, rfl⟩ := ran' t rid v
      exact ⟨j₀, mem_union_left _ (every ▸ mem_univ _), at'.clear.clean _, (at'.line _).1⟩
    · obtain ⟨_, v⟩ := v; exact (ran' _ _ v).2
    · obtain ⟨_, _, _, v⟩ := v; exact nomatch (ran' _ _ v).1
    refine congrArg PMF.pure (eq_true ⟨at'.stored j₀ _ (Seen.lookup_mem (look j₀)), ⟨?_, ?_⟩, ?_⟩)
    · simp [size]
    · simp [size]
    · rw [t0, show o (.inl (.inl (Box.Ora.a key.rho))) = (0 : Mat) from like _ trivial]; funext k; simp [Common.image, Mat.app, modq, ringMul]
  obtain ⟨y, my, b, cap, -, f⟩ := run _ fun _ _ => rfl
  exact ⟨trio 1, W, dec, table fineTable T 0, N, key, trio_ok 1, rfl, rfl, trio_on_zero, hW, exposed my b cap f, run⟩
theorem sharesFall : SharesFall := by
  obtain ⟨G, W, dec, o, N, key, key', rid, c, c', ok, none, u, n₀, n₁, h₀, h₁, same, c0, run⟩ := hands
  refine ⟨G, W, dec, o, N, key, key', rid, c, c', ?_⟩
  intro old new right
  refine ⟨ok, none, u, n₀, n₁, h₀, h₁, same, c0, (fun (P Q : Prop) (a : Q → P) (b : Q) => And.intro (a b) b) _ _ (fun h a r => ?_) fun o' like => ?_⟩
  · obtain ⟨_, my, b, cap, -, f, -⟩ := h o fun _ _ => rfl
    exact exposed my b cap (f a r)
  obtain ⟨y, my, b, cap, -, -, was, is⟩ := run o' like
  have clean (i) : ¬ y.2.log.Corrupt i := fun v => by have := (steady_play ok my).1 i v; rw [none] at this; cases this
  have both' {i k v} (r : Record G) (m : r ∈ (y.2.state i).2.records) (e : (r.1, r.2.1) = (k, v)) (a) (g : a ∈ guesses i k v) : fixed o' (found a y.2) = .pure True := by
    cases e
    simp only [guesses, List.mem_cons, List.not_mem_nil, or_false] at g
    rcases g with rfl | rfl
    exacts [congrArg PMF.pure (eq_true ⟨clean i, r, m, rfl, rfl⟩), congrArg PMF.pure (eq_true ⟨clean i, r, m, rfl, fun _ => rfl⟩)]
  refine ⟨y, my, b, cap, fun i m => ⟨(was i m).1, (was i m).2.1⟩, ?_, fun i m => ⟨fun x n => ?_, fun x n => ?_⟩⟩
  · rintro a (⟨i, m, g⟩ | ⟨i, m, g⟩)
    · obtain ⟨κ, e⟩ := (was i m).2.2
      exact both' _ (Seen.lookup_mem e) rfl a g
    · obtain ⟨r, mr⟩ := List.exists_mem_of_ne_nil _ (is i m).2.2.2.1
      exact both' r mr ((is i m).2.2.2.2 r mr) a g
  · refine congrArg PMF.pure (eq_false fun ⟨_, r, mr, _, e⟩ => n ?_)
    rw [e, show r.2.1 = new i from congrArg Prod.snd ((is i m).2.2.2.2 r mr)]; exact .head _
  · refine congrArg PMF.pure (eq_false fun ⟨_, r, mr, _, e⟩ => n ?_)
    rw [funext e, show r.2.1 = new i from congrArg Prod.snd ((is i m).2.2.2.2 r mr)]; exact .tail _ (.head _)
end MoulinMajority.Sealed.Keys
