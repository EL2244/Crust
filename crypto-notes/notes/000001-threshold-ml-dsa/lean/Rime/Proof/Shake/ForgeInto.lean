import Rime.Proof.Shake.ForgeGames
import Rime.Proof.Tools.All
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake.Forge
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Tool
open scoped ENNReal
variable {ρ : Row} {σ α β VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
variable (C : Whole.Coding (Tm W₀ lab σ)) (S : Coded C.L VK σ) (use : Bool) (i : HonestParty (Gm W₀ lab σ))
def fFirst : Code C.L (VK × Key × VK × List Rime.Signed) := do
  let xi ← sample (unif Key); let vk ← S.key xi; pure (vk, xi, vk, [])
def fHost : (c : Hash ⊕ Rime.Signed × Key) → Key × VK × List Rime.Signed → Code C.L (Signs C.L σ c × Key × VK × List Rime.Signed)
  | .inl z, s => (·, s) <$> call z
  | .inr (y, rnd), s => (fun o => (o, s.1, s.2.1, if o.isSome then y :: s.2.2 else s.2.2)) <$> S.sign s.1 y.1 y.2 rnd
theorem forging_eq : forging S = .on (lawU C.L) (fFirst C S) (fHost C S) fun a s => verdict C S s.2.1 s.2.2 a := by
  unfold forging; congr 1
def turning (z : Ground) : Prog Turned (TurnedAns C) (GroundAns C z) := turnBack C z <$> call z.swap
theorem fixed_turning (g) (p : Prog Ground (GroundAns C) α) : fixed g (p.via (turning C)) = fixed (table C g) p :=
  Sim.fixed_via (fun _ => rfl) p
theorem fixed_hashes (g) (p : Code C.L α) : fixed g (hashes C p) = fixed (fun z => g (.inl z)) p := Sim.fixed_via (fun _ => rfl) p
theorem each_pure {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α}
    (h : ∀ j, Ends (At g) (f j) (· = v j)) : fixed g (each n f) = .pure v :=
  ((Ends.each h).mono fun _ e => funext e).pure_eq
def begun (vk : HonestParty (Gm W₀ lab σ) → VK) : (chain C use).σ :=
  (⟨0, fun _ => none, fun _ => none, fun _ => none⟩, (), (), none, (Shell.begin (T := Tm W₀ lab σ) vk).2)
def gHost : (c : (Hash ⊕ Model.Move ρ (marked W₀ lab σ)) ⊕ Want ρ.n) → Held C use →
    Solving C (Mid ρ (marked W₀ lab σ) σ C.L c × Held C use)
  | .inl (.inl z), s => .ask (.inl (.inl z)) fun r => .ret (r, s)
  | .inl (.inr y), s => (fun r => (r.1, s.1, r.2)) <$> ((chain C use).host (.inr y) s.2).via (route C use)
  | .inr (j, y, rnd), s => if j = i.1 then .ask (.inl (.inr (y, rnd))) fun r => .ret (r, s)
      else if j ∈ W₀.C then .ret (none, s) else (·, s) <$> asked C (S.sign (s.1 j) y.1 y.2 rnd)
theorem forger_host : (forger C S use i).host = gHost C S use i := by
  funext c s; rcases c with (z | y) | ⟨j, y, r⟩ <;> rfl
def Tied (s : Listed C use) (t : Held C use × Key × VK × List Rime.Signed) : Prop :=
  s.1.1 = update t.1.1 i.1 t.2.1 ∧ s.1.2 = t.1.2 ∧ s.2 = t.2.2
variable {C S} {κ : Key → VK}
theorem first_left {g} (hκ : ∀ x, Ends (At fun z => g (.inl z)) (S.key x) (· = κ x)) (F) :
    avg (fixed g (lFirst C S use i)) F = avg (unif (Fin ρ.n → Key)) fun xi =>
      F ((Shell.begin (T := Tm W₀ lab σ) fun j => κ (xi j.1)).1, (xi, begun C use fun j => κ (xi j.1)), κ (xi i.1), []) := by
  rw [lFirst, fixed_map, Hyb.avg_map]
  refine (Hyb.avg_bind' ..).trans (congrArg _ (funext fun xi => ?_))
  refine (congrArg (avg · _) (fixed_bind _ (hashes C _) _)).trans ?_
  rw [fixed_hashes, each_pure (v := fun j => if j ∈ W₀.C then lab 0 else κ (xi j)) fun j => by split_ifs; exacts [rfl, hκ _],
    PMF.pure_bind]
  have : (fun j : HonestParty (Gm W₀ lab σ) => if j.1 ∈ W₀.C then lab 0 else κ (xi j.1)) = fun j => κ (xi j.1) :=
    funext fun j => if_neg j.2
  rw [this, Swing.chain_first]
  refine (avg_pure ..).trans ?_
  exact congrArg (fun v => F (_, _, Option.getD v _, _)) (dif_pos i.2)
theorem first_right {g} (hκ : ∀ x, Ends (At fun z => table C g (.inl z)) (S.key x) (· = κ x)) (x : Key) (F) :
    avg (fixed g (((forger C S use i).first (κ x)).serve (Hop.under _ (fHost C S)) (x, κ x, []))) F =
      avg (unif (Fin ρ.n → Key)) fun xi => F (((Shell.begin (T := Tm W₀ lab σ) fun j => κ (update xi i.1 x j.1)).1,
        xi, begun C use fun j => κ (update xi i.1 x j.1)), x, κ x, []) := by
  refine (Hyb.avg_bind' ..).trans (congrArg _ (funext fun xi => ?_))
  refine (congrArg (avg · _) ((congrArg _ (Law.serve_bind (p := asked C _) ..)).trans (fixed_bind ..))).trans ?_
  rw [fixed_asked g _ (fun _ _ => rfl), fixed_hashes, each_pure (v := fun j => if j = i.1 ∨ j ∈ W₀.C then κ x else κ (xi j))
    fun j => by split_ifs; exacts [rfl, hκ _], PMF.pure_map, PMF.pure_bind]
  have : (fun j : HonestParty (Gm W₀ lab σ) => if j.1 = i.1 ∨ j.1 ∈ W₀.C then κ x else κ (xi j.1)) = fun j => κ (update xi i.1 x j.1) :=
    funext fun j => by
      by_cases c : j.1 = i.1
      · rw [if_pos (.inl c), c, update_self]
      · rw [if_neg (not_or.2 ⟨c, j.2⟩), update_of_ne c]
  exact (avg_pure ..).trans (congrArg (fun v => F (((Shell.begin (T := Tm W₀ lab σ) v).1, xi, begun C use v), x, κ x, [])) this)
theorem first_tied (plain : ∀ x, Drawless (S.key x)) (g) (F F') (e : ∀ y s t, Tied C use i s t → F (y, s) ≤ F' (y, t)) :
    avg (fixed g ((lFirst C S use i).via (turning C))) F ≤ avg (fixed g (second (fFirst C S) >>= fun y =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((forger C S use i).first y.1).serve (Hop.under _ (fHost C S)) y.2)) F' := by
  choose κ hκ using fun x => Drawless.ends (fun z => table C g (.inl z)) (plain x)
  have start : fixed g (second (fFirst C S)) = (unif Key).map fun x => (κ x, x, κ x, []) := by
    rw [fixed_second, fixed_hashes, ← PMF.bind_pure_comp]
    exact congrArg _ (funext fun x => (fixed_bind _ (S.key x) _).trans (by rw [(hκ x).pure_eq, PMF.pure_bind]; rfl))
  rw [fixed_turning, first_left use i hκ, fixed_bind, start, Hyb.avg_bind', Hyb.avg_map, ← Hyb.avg_update i.1]
  refine Hyb.avg_mono _ fun x => ?_
  rw [fixed_map, Hyb.avg_map, first_right use i hκ]
  exact Hyb.avg_mono _ fun xi => e _ _ _ ⟨rfl, rfl, congrArg (fun v => (κ v, [])) (update_self ..)⟩
theorem avg_served {Q Z τ : Type} {R : Q → Type} {V : Z → Type} {g : (z : Z) → V z} {h : (x : Q) → τ → Prog Z V (R x × τ)}
    {p : Prog Q R α} {t : τ} {q : PMF α} (e : fixed g (p.serve h t) = q.map (·, t)) (f : α → β) (F : β × τ → ℝ≥0∞) :
    avg (fixed g ((f <$> p).serve h t)) F = avg q fun a => F (f a, t) := by
  refine (congrArg (avg · _) ((congrArg _ (Law.serve_bind (p := p) ..)).trans (fixed_bind ..))).trans ?_
  rw [e, Hyb.avg_bind', Hyb.avg_map]
  exact congrArg _ (funext fun a => avg_pure ..)
theorem step_tied (g) (c s t) (F F') (r : Tied C use i s t) (e : ∀ y s t, Tied C use i s t → F (y, s) ≤ F' (y, t)) :
    avg (fixed g ((lHost C S use i c s).via (turning C))) F ≤
      avg (fixed g (Law.nest (gHost C S use i) (Hop.under (Keygen.Below (Tm W₀ lab σ)) (fHost C S)) c t)) F' := by
  rw [fixed_turning, lHost, Law.nest, fixed_map, fixed_map, Hyb.avg_map, Hyb.avg_map]
  obtain ⟨⟨xi, k⟩, vk, l⟩ := s
  obtain ⟨⟨xi', k'⟩, x, vk', l'⟩ := t
  obtain ⟨h1, h2, h3⟩ := r
  dsimp only at h1 h2 h3
  cases h3; subst h1 h2
  rcases c with (z | y) | ⟨j, y, rnd⟩
  · refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
    exact e _ _ _ ⟨rfl, rfl, rfl⟩
  · refine le_of_le_of_eq ?_ (avg_served (fixed_route use g _ (fun _ _ => rfl) _ _) _ _).symm
    rw [pHost, fixed_map, Hyb.avg_map]
    exact Hyb.avg_mono _ fun r => e _ _ _ ⟨rfl, rfl, rfl⟩
  · rw [pHost, gHost, fixed_map, Hyb.avg_map]
    by_cases c : j = i.1
    · subst c
      rw [if_pos rfl, if_neg i.2]
      refine le_of_le_of_eq ?_ (congrArg (avg · _) (fixed_bind g (second (fHost C S (.inr (y, rnd)) (x, vk, l))) _)).symm
      rw [fixed_second, fixed_hashes, fixed_hashes, fHost, fixed_map, Hyb.avg_bind', Hyb.avg_map]
      dsimp only
      rw [update_self]
      refine Hyb.avg_mono _ fun o => le_of_le_of_eq ?_ (avg_pure ..).symm
      exact e _ _ _ ⟨rfl, rfl, by simp [note]⟩
    · rw [if_neg c]
      by_cases d : j ∈ W₀.C
      · rw [if_pos d, if_pos d]
        refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
        exact e _ _ _ ⟨rfl, rfl, by simp [note]⟩
      · rw [if_neg d, if_neg d]
        refine le_of_le_of_eq ?_ (avg_served (fixed_asked g _ (fun _ _ => rfl) _ _) _ _).symm
        dsimp only
        rw [update_of_ne c]
        exact Hyb.avg_mono _ fun r => e _ _ _ ⟨rfl, rfl, by simp [note, c]⟩
theorem last_tied (g) (f s t) (r : Tied C use i s t) : fixed g ((lLast C S use i f s).via (turning C)) true ≤
    fixed g (((forger C S use i).last f t.1).serve (Hop.under _ (fHost C S)) t.2 >>= fun r =>
      second (verdict C S r.2.2.1 r.2.2.2 r.1)) true := by
  obtain ⟨h1, h2, h3⟩ := r
  rw [fixed_turning, lLast, fixed_bind, fixed_bind, h2, h3, bind_true, bind_true]
  refine le_of_le_of_eq ?_ (avg_served (fixed_route use g _ (fun _ _ => rfl) _ _) _ _).symm
  exact Hyb.avg_mono _ fun o => by rw [fixed_second]; rfl
theorem listed_le (plain : ∀ x, Drawless (S.key x)) (Y) :
    (Game.on (groundLaw C) (lFirst C S use i) (lHost C S use i) (lLast C S use i)).chance Y ≤
      (forging S).chance ((forger C S use i).run Y) := by
  have : ∀ z, Countable (TurnedAns C z) := fun | .inl z => below_countable z | .inr z => hash_countable _ z
  rw [forging_eq, comp_on, forger_host, ← on_via (ν' := laws (laws Ora.law Cell.law) (lawU C.L)) (turning C) fun p =>
    tools.tables.1 _ _ _ _ _ _ _ Sum.swap (turnBack C) p Sum.swap_leftInverse.injective fun z => by cases z <;> exact PMF.map_id _]
  exact on_le _ (fun _ => Tied C use i) (first_tied use i plain) (fun g c s t F F' => step_tied use i g c s t F F')
    (last_tied use i) Y
end Rime.Shake.Forge
