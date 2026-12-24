import Rime.Proof.Identity.Game.ShakeForgeGames
open Common.Hop Rime.Shake Rime.Shake.Identity Rime.Shake.Identity.Forging
noncomputable section
namespace Rime
namespace Model
namespace Shake
namespace Ident
namespace Forging
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Tool Rime.Shake.Forge
open scoped ENNReal
variable {ρ : Row} {σ α β VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
variable (C : Whole.Coding (Tm W₀ lab σ)) (S : Rime.Shake.Coded C.L VK σ) (use : Bool) (i : HonestParty (Gm W₀ lab σ))
def _root_.Rime.Shake.Identity.Forging.fHostF : (c : Hash ⊕ Rime.Signed × Key) → Key × VK × List Rime.Signed → Code C.L (Signs C.L σ c × Key × VK × List Rime.Signed)
  | .inl z, s => (·, s) <$> call z
  | .inr (y, _), s => if 256 ≤ y.1.length then pure (none, s) else
      (fun o => (o, s.1, s.2.1, y :: s.2.2)) <$> do S.sign s.1 y.1 y.2 (← sample (unif Key))
theorem _root_.Rime.Shake.Identity.Forging.asking_eq : Identity.asking S = .on (lawU C.L) (fFirst C S) (fHostF C S) fun a s => verdictF C S s.2.1 s.2.2 a := by
  unfold Identity.asking; congr 1
def _root_.Rime.Shake.Identity.Forging.gHostF : (c : (Hash ⊕ Move ρ (marked W₀ lab σ)) ⊕ Want ρ.n) → Forge.Held C use →
    Solving C (Rime.Shake.Mid ρ (marked W₀ lab σ) σ C.L c × Forge.Held C use)
  | .inl (.inl z), s => .ask (.inl (.inl z)) fun r => .ret (r, s)
  | .inl (.inr y), s => (fun r => (r.1, s.1, r.2)) <$> ((chain C use).host (.inr y) s.2).via (routed C use (runOf C use y s.2))
  | .inr (j, y, rnd), s => if j = i.1 then .ask (.inl (.inr (y, rnd))) fun r => .ret (r, s)
      else if j ∈ W₀.C ∨ 256 ≤ y.1.length then .ret (none, s) else
        (·, s) <$> Rime.Shake.asked C (do S.sign (s.1 j) y.1 y.2 (← sample (unif Key)))
theorem _root_.Rime.Shake.Identity.Forging.forger_host : (Rime.Shake.Identity.forger C S use i).host = gHostF C S use i := by
  funext c s; rcases c with (z | y) | ⟨j, y, r⟩ <;> rfl
variable {C S} {κ : Key → VK}
theorem _root_.Rime.Shake.Identity.Forging.fixed_routed (g) {τ : Type} (h : (c : Hash ⊕ Rime.Signed × Key) → τ → Code C.L (Signs C.L σ c × τ))
    (one : ∀ z t, h (.inl z) t = (·, t) <$> call z) (t : τ) (m : ℕ)
    (p : Prog _ (Two (Signing (marks lab σ) (HonestParty (Gm W₀ lab σ))) (chain C use).V) α) :
    fixed g ((p.via (routed C use m)).serve (Hop.under _ h) t) = (fixed (table C g) (grounded C use (p.via (before C use m)))).map (·, t) := by
  rw [via_routed]; exact fixed_route use g h one t _
theorem _root_.Rime.Shake.Identity.Forging.first_rightF {g} (hκ : ∀ x, Forge.Ends (At fun z => table C g (.inl z)) (S.key x) (· = κ x)) (x : Key) (F) :
    avg (fixed g (((Rime.Shake.Identity.forger C S use i).first (κ x)).serve (Hop.under _ (fHostF C S)) (x, κ x, []))) F =
      avg (unif (Fin ρ.n → Key)) fun xi => F (((Shell.begin (T := Tm W₀ lab σ) fun j => κ (update xi i.1 x j.1)).1,
        xi, begun C use fun j => κ (update xi i.1 x j.1)), x, κ x, []) := by
  refine (Hyb.avg_bind' ..).trans (congrArg _ (funext fun xi => ?_))
  refine (congrArg (avg · _) ((congrArg _ (Law.serve_bind (p := Rime.Shake.asked C _) ..)).trans (fixed_bind ..))).trans ?_
  rw [fixed_asked g _ (fun _ _ => rfl), fixed_hashes, Forge.each_pure (v := fun j => if j = i.1 ∨ j ∈ W₀.C then κ x else κ (xi j))
    fun j => by split_ifs; exacts [rfl, hκ _], PMF.pure_map, PMF.pure_bind]
  have : (fun j : HonestParty (Gm W₀ lab σ) => if j.1 = i.1 ∨ j.1 ∈ W₀.C then κ x else κ (xi j.1)) = fun j => κ (update xi i.1 x j.1) :=
    funext fun j => by
      by_cases c : j.1 = i.1
      · rw [if_pos (.inl c), c, update_self]
      · rw [if_neg (not_or.2 ⟨c, j.2⟩), update_of_ne c]
  exact (avg_pure ..).trans (congrArg (fun v => F (((Shell.begin (T := Tm W₀ lab σ) v).1, xi, begun C use v), x, κ x, [])) this)
theorem _root_.Rime.Shake.Identity.Forging.first_tiedF (plain : ∀ x, Drawless (S.key x)) (g) (F F') (e : ∀ y s t, Forge.Tied C use i s t → F (y, s) ≤ F' (y, t)) :
    avg (fixed g ((lFirst C S use i).via (turning C))) F ≤ avg (fixed g (second (fFirst C S) >>= fun y =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((Rime.Shake.Identity.forger C S use i).first y.1).serve (Hop.under _ (fHostF C S)) y.2)) F' := by
  choose κ hκ using fun x => Drawless.ends (fun z => table C g (.inl z)) (plain x)
  have start : fixed g (second (fFirst C S)) = (unif Key).map fun x => (κ x, x, κ x, []) := by
    rw [fixed_second, fixed_hashes, ← PMF.bind_pure_comp]
    exact congrArg _ (funext fun x => (fixed_bind _ (S.key x) _).trans (by rw [(hκ x).pure_eq, PMF.pure_bind]; rfl))
  rw [fixed_turning, first_left use i hκ, fixed_bind, start, Hyb.avg_bind', Hyb.avg_map, ← Hyb.avg_update i.1]
  refine Hyb.avg_mono _ fun x => ?_
  rw [fixed_map, Hyb.avg_map, first_rightF use i hκ]
  exact Hyb.avg_mono _ fun xi => e _ _ _ ⟨rfl, rfl, congrArg (fun v => (κ v, [])) (update_self ..)⟩
theorem _root_.Rime.Shake.Identity.Forging.step_tiedF (g) (c s t) (F F') (r : Forge.Tied C use i s t) (e : ∀ y s t, Forge.Tied C use i s t → F (y, s) ≤ F' (y, t)) :
    avg (fixed g ((lHostF C S use i c s).via (turning C))) F ≤
      avg (fixed g (Law.nest (gHostF C S use i) (Hop.under (Keygen.Below (Tm W₀ lab σ)) (fHostF C S)) c t)) F' := by
  rw [fixed_turning, lHostF, Law.nest, fixed_map, fixed_map, Hyb.avg_map, Hyb.avg_map]
  obtain ⟨⟨xi, k⟩, vk, l⟩ := s
  obtain ⟨⟨xi', k'⟩, x, vk', l'⟩ := t
  obtain ⟨h1, h2, h3⟩ := r
  dsimp only at h1 h2 h3
  cases h3; subst h1 h2
  rcases c with (z | y) | ⟨j, y, rnd⟩
  · refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
    exact e _ _ _ ⟨rfl, rfl, rfl⟩
  · refine le_of_le_of_eq ?_ (avg_served (fixed_routed use g _ (fun _ _ => rfl) _ _ _) _ _).symm
    rw [pHostF, fixed_map, Hyb.avg_map, moving_eq]
    exact Hyb.avg_mono _ fun r => e _ _ _ ⟨rfl, rfl, rfl⟩
  · rw [pHostF, gHostF, fixed_map, Hyb.avg_map]
    by_cases c : j = i.1
    · subst c
      rw [if_pos rfl]
      refine le_of_le_of_eq ?_ (congrArg (avg · _) (fixed_bind g (second (fHostF C S (.inr (y, rnd)) (x, vk, l))) _)).symm
      rw [fixed_second, fixed_hashes, fHostF, want]
      by_cases d : 256 ≤ y.1.length
      · rw [if_pos (.inr ⟨rfl, d⟩), if_pos d, fixed_pure, fixed_pure, avg_pure, PMF.pure_bind]
        refine le_of_le_of_eq ?_ (avg_pure ..).symm
        exact e _ _ _ ⟨rfl, rfl, by simp [noteF, not_lt.2 d]⟩
      · rw [if_neg (fun u => u.elim (fun v => i.2 v) fun v => d v.2), if_neg d, fixed_hashes, fixed_map, Hyb.avg_bind', Hyb.avg_map]
        dsimp only
        rw [update_self]
        refine Hyb.avg_mono _ fun o => le_of_le_of_eq ?_ (avg_pure ..).symm
        exact e _ _ _ ⟨rfl, rfl, by simp [noteF, not_le.1 d]⟩
    · rw [if_neg c, want]
      by_cases d : j ∈ W₀.C ∨ 256 ≤ y.1.length
      · rw [if_pos (d.imp_right fun u => ⟨rfl, u⟩), if_pos d]
        refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
        exact e _ _ _ ⟨rfl, rfl, by simp only [noteF, c, false_and, if_false]⟩
      · rw [if_neg (fun u => d (u.imp_right fun v => v.2)), if_neg d]
        refine le_of_le_of_eq ?_ (avg_served (fixed_asked g _ (fun _ _ => rfl) _ _) _ _).symm
        dsimp only
        rw [update_of_ne c]
        exact Hyb.avg_mono _ fun r => e _ _ _ ⟨rfl, rfl, by simp only [noteF, c, false_and, if_false]⟩
theorem _root_.Rime.Shake.Identity.Forging.last_tiedF (g) (f s t) (r : Forge.Tied C use i s t) : fixed g ((lLastF C S use i f s).via (turning C)) true ≤
    fixed g (((Rime.Shake.Identity.forger C S use i).last f t.1).serve (Hop.under _ (fHostF C S)) t.2 >>= fun r =>
      second (verdictF C S r.2.2.1 r.2.2.2 r.1)) true := by
  obtain ⟨h1, h2, h3⟩ := r
  rw [fixed_turning, lLastF, fixed_bind, fixed_bind, h2, h3, bind_true, bind_true]
  refine le_of_le_of_eq ?_ (avg_served (fixed_route use g _ (fun _ _ => rfl) _ _) _ _).symm
  exact Hyb.avg_mono _ fun o => by rw [fixed_second]; rfl
theorem _root_.Rime.Shake.Identity.Forging.listed_leF (plain : ∀ x, Drawless (S.key x)) (Y) :
    (Game.on (groundLaw C) (lFirst C S use i) (lHostF C S use i) (lLastF C S use i)).chance Y ≤
      (Identity.asking S).chance ((Rime.Shake.Identity.forger C S use i).run Y) := by
  have : ∀ z, Countable (TurnedAns C z) := fun | .inl z => below_countable z | .inr z => hash_countable _ z
  rw [Identity.Forging.asking_eq, comp_on, Identity.Forging.forger_host, ← on_via (ν' := laws (laws Ora.law Cell.law) (lawU C.L)) (turning C) fun p =>
    tools.tables.1 _ _ _ _ _ _ _ Sum.swap (turnBack C) p Sum.swap_leftInverse.injective fun z => by cases z <;> exact PMF.map_id _]
  exact on_le _ (fun _ => Forge.Tied C use i) (first_tiedF use i plain) (fun g c s t F F' => step_tiedF use i g c s t F F')
    (last_tiedF use i) Y
end Forging
open Rime.Shake.Identity.Forging in
theorem _root_.Rime.Shake.Identity.forges_le : Identity.Plan.Forges := fun _ _ _ _ _ _ _ S _ _ ok use i A =>
  (probe_leF _ S use i _).trans ((marker_leF ok.plain.2.2 A).trans (listed_leF use i ok.plain.1 _))
end Ident
end Shake
end Model
end Rime
