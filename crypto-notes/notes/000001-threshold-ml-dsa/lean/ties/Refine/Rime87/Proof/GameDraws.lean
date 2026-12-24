import Refine.Rime87.Proof.Eval
import Common.Hops.Proof.Eval
import Common.OracleGames.Proof.WholeTop
/-! # Each step of the model draws at most once, so its law is the image of one uniform draw under value -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Common Common.Hop
variable {Z Q α β δ ι : Type} {V : Z → Type} {R : Q → Type} [Fintype δ] [Nonempty δ]

/-- On each path the program draws at most once, and then from the uniform law on δ. -/
def Once (δ : Type) [Fintype δ] [Nonempty δ] : Prog Z V α → Prop
  | .ret _ => True | .ask _ k => ∀ r, Once δ (k r)
  | .draw (β := β) p k => (∃ h : δ = β, p = h ▸ unif δ) ∧ ∀ b, NoDraw (k b)
theorem still_law {γ : Type} (g : (z : Z) → V z) (v : γ) : ∀ p : Prog Z V α, NoDraw p → fixed g p = .pure (value g v p)
  | .ret _, _ => rfl
  | .ask z k, h => still_law g v (k (g z)) (h _)
theorem once_law (g : (z : Z) → V z) : ∀ p : Prog Z V α, Once δ p → fixed g p = (unif δ).map fun v => value g v p
  | .ret a, _ => (PMF.map_const _ a).symm
  | .ask z k, h => once_law g (k (g z)) (h _)
  | .draw p k, ⟨⟨e, hp⟩, h⟩ => by
    subst e; subst hp
    show (unif δ).bind _ = (unif δ).bind _
    congr 1; funext v
    rw [still_law g v (k v) (h v)]; simp [value, Function.comp]
theorem still_elim {o : Option ι} {a : Prog Z V α} {f : ι → Prog Z V α} (ha : NoDraw a) (hf : ∀ x, NoDraw (f x)) :
    NoDraw (o.elim a f) := by cases o; exacts [ha, hf _]
theorem still_ite {c : Prop} [Decidable c] {a b : Prog Z V α} (ha : NoDraw a) (hb : NoDraw b) : NoDraw (if c then a else b) := by
  split; exacts [ha, hb]
theorem once_of_still {p : Prog Z V α} (hp : NoDraw p) : Once δ p := by
  induction p with
  | ret a => trivial
  | draw => exact hp.elim
  | ask z f ih => exact fun r => ih r (hp r)
theorem once_sample : Once δ (sample (unif δ) : Prog Z V δ) := ⟨⟨rfl, rfl⟩, fun _ => trivial⟩
theorem once_late {p : Prog Z V α} {k : α → Prog Z V β} (hp : NoDraw p) (hk : ∀ a, Once δ (k a)) : Once δ (p >>= k) := by
  induction p with
  | ret a => exact hk a
  | draw => exact hp.elim
  | ask z f ih => exact fun r => ih r (hp r)
theorem once_early {p : Prog Z V α} {k : α → Prog Z V β} (hp : Once δ p) (hk : ∀ a, NoDraw (k a)) : Once δ (p >>= k) := by
  induction p with
  | ret a => exact once_of_still (hk a)
  | draw => exact ⟨hp.1, fun b => noDraw_bind (hp.2 b) hk⟩
  | ask z f ih => exact fun r => ih r (hp r)
theorem once_map {p : Prog Z V α} {f : α → β} (hp : Once δ p) : Once δ (f <$> p) := once_early hp fun _ => trivial
theorem once_via {τ : (x : Q) → Prog Z V (R x)} (hτ : ∀ x, NoDraw (τ x)) {p : Prog Q R α} (hp : Once δ p) : Once δ (p.via τ) := by
  induction p with
  | ret a => trivial
  | draw => exact ⟨hp.1, fun b => noDraw_via (hp.2 b) hτ⟩
  | ask z f ih => exact once_late (hτ z) fun r => ih r (hp r)

/-! ## Steps that may fail -/
structure Calm (y : OptionT (Prog Z V) α) : Prop where still : NoDraw y.run
theorem calm_pure (a : α) : Calm (pure a : OptionT (Prog Z V) α) := ⟨trivial⟩
theorem calm_failure : Calm (failure : OptionT (Prog Z V) α) := ⟨trivial⟩
theorem calm_bind {y : OptionT (Prog Z V) α} {k : α → OptionT (Prog Z V) β} (hy : Calm y) (hk : ∀ a, Calm (k a)) :
    Calm (y >>= k) := ⟨noDraw_bind hy.still fun | none => trivial | some a => (hk a).still⟩
theorem calm_map {y : OptionT (Prog Z V) α} {f : α → β} (hy : Calm y) : Calm (f <$> y) :=
  ⟨noDraw_bind hy.still fun | none => trivial | some _ => trivial⟩
theorem calm_discard {y : OptionT (Prog Z V) α} (hy : Calm y) : Calm (discard y) := calm_map hy
theorem calm_elim {o : Option ι} {a : OptionT (Prog Z V) α} {f : ι → OptionT (Prog Z V) α} (ha : Calm a) (hf : ∀ x, Calm (f x)) :
    Calm (o.elim a f) := by cases o; exacts [ha, hf _]
theorem calm_mapM {f : ι → OptionT (Prog Z V) α} (h : ∀ i, Calm (f i)) (l : List ι) : Calm (l.mapM f) :=
  ⟨noDraw_optionMapM fun i => (h i).still⟩
section
variable {G : Setting} {T : Signer G}
theorem calm_H (x : Point G) : Calm (H (T := T) x) := ⟨fun _ => trivial⟩
theorem calm_expand (rho : Key) : Calm (expandA (T := T) rho) := ⟨fun _ => trivial⟩
theorem calm_test (p : Prop) : Calm (test (T := T) p) := by unfold test; split <;> exact ⟨trivial⟩
theorem calm_need (o : Option α) : Calm (need (T := T) o) := ⟨trivial⟩
theorem calm_all {f : ι → Y T Unit} (h : ∀ i, Calm (f i)) (l : List ι) : Calm (all l f) :=
  ⟨noDraw_optionForM fun i => (h i).still⟩
theorem calm_tries (key : Key) (sid : Dig) (C : PieceSet G) : ∀ l, Calm (pieceTries (T := T) key sid C l)
  | [] => calm_failure
  | r :: l => by
    unfold pieceTries
    refine calm_bind (calm_H _) fun _ => calm_bind (calm_need _) fun _ => ?_
    split; exacts [calm_pure _, calm_tries key sid C l]
theorem calm_piece (seed : Key) (sid : Dig) (C : PieceSet G) : Calm (piece (T := T) seed sid C) :=
  calm_bind (calm_H _) fun _ => calm_tries ..
theorem calm_keyId (K : Key) (sid : Dig) (i j : Party G) : Calm (keyId (T := T) K sid i j) := calm_bind (calm_H _) fun _ => calm_pure _
theorem calm_load (P : Public G) (i : Party G) (secret : List Key) : Calm (load (T := T) P i secret) := by
  unfold load
  repeat' with_reducible first
    | exact calm_pure _ | exact calm_H _ | exact calm_test _ | exact calm_expand _ | exact calm_keyId .. | exact calm_piece ..
    | apply calm_bind | apply calm_all | apply calm_mapM | intro _ | split
theorem calm_check (p : Description G) (r : RecoveryData G) : Calm (check (T := T) p r) := by
  unfold check
  repeat' with_reducible first
    | exact calm_pure _ | exact calm_H _ | exact calm_test _ | exact calm_expand _ | apply calm_bind | apply calm_all | intro _
theorem calm_unbox (seed : Key) (gid : Dig) (i : ℕ) (b : Box) : Calm (unbox (T := T) seed gid i b) := by
  unfold unbox
  repeat' with_reducible first | exact calm_pure _ | exact calm_H _ | exact calm_test _ | apply calm_bind | intro _
theorem calm_recover (p : Description G) (seed : Key) (i : Party G) (r : RecoveryData G) : Calm (recover (T := T) p seed i r) :=
  calm_bind (calm_check ..) fun _ => calm_bind (calm_unbox ..) fun _ => calm_bind (calm_load ..) fun _ => calm_pure _
theorem calm_deal (rs : Dig) (i j : Party G) : Calm (dealSeeds (T := T) rs i j) :=
  calm_mapM (fun C => calm_H (.dealDraw rs (.seed C))) _
theorem calm_view (D : Dig) (k : ℕ) (es : Party G → Entry G) : Calm (view (T := T) D k es) :=
  calm_bind (calm_mapM (fun j => calm_H (.entry (es j))) _) fun _ => calm_H _
end
section
variable {hash : Bytes → Prog Q R Out} (h : ∀ y, NoDraw (hash y))
include h
theorem still_digest (k : PK) (msg : Bytes) : NoDraw (digest hash k msg) :=
  noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => trivial
theorem still_steer (A t hidden mu W) : NoDraw (steer hash A t hidden mu W) :=
  noDraw_bind (noDraw_each fun _ => noDraw_map _ (h _)) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_map _ (h _)) fun _ => trivial
theorem still_recompute (k : PK) (msg : Bytes) (s : Sig) : NoDraw (recompute hash k msg s) :=
  noDraw_bind (still_digest h _ _) fun _ => noDraw_bind (h _) fun _ => trivial
theorem still_pointOf (k : PK) (msg y : Bytes) : NoDraw (pointOf hash k msg y) :=
  still_elim trivial fun _ => noDraw_bind (noDraw_bind (still_recompute h _ _ _) fun _ => noDraw_bind (h _) fun _ => trivial) fun _ =>
    noDraw_bind (still_recompute h _ _ _) fun _ => trivial
end
variable {ρ : Row} {W : World ρ.n}
attribute [local irreducible] keyCheck accept
theorem calm_sign (seed : Key) (c : String) (m : Dig) (rnd : Key) : Calm (Model.identitySign (ρ := ρ) (W := W) seed c m rnd) :=
  calm_bind (calm_H _) fun _ => calm_need _
theorem calm_round (x p seed i a r) : Calm (Model.round (ρ := ρ) (W := W) x p seed i a r) := by
  unfold Model.round
  repeat' with_reducible first
    | exact calm_pure _ | exact calm_failure | exact calm_H _ | exact calm_test _ | exact calm_expand _ | exact calm_keyId ..
    | exact calm_piece .. | exact calm_view .. | exact calm_deal .. | exact calm_sign .. | exact calm_unbox ..
    | exact calm_load .. | apply calm_bind | apply calm_all | apply calm_mapM | apply calm_elim | apply calm_discard
    | apply calm_map | intro _ | split
theorem once_round1 (p seed i) : Once Key (Model.round1 (ρ := ρ) (W := W) p seed i).run := by
  refine fun _ => ⟨⟨rfl, rfl⟩, fun _ => ?_⟩
  refine Calm.still (calm_bind (calm_H _) fun _ => ?_)
  repeat' with_reducible first
    | exact calm_pure _ | exact calm_H _ | exact calm_deal .. | apply calm_bind | apply calm_mapM | intro _
section
open Masked
variable (g : Group (setting ρ W)) (a : Share (setting ρ W))
theorem still_values (u salt) : NoDraw (values g a u salt) := by
  unfold values Masked.H Masked.own
  repeat' with_reducible first
    | exact noDraw_pure _ | exact noDraw_call _ | apply noDraw_bind | apply noDraw_each | apply noDraw_map | intro _
theorem still_share (S v X k c) : NoDraw (share a S v X k c) :=
  have masks (lab) : NoDraw (masks a S lab) :=
    noDraw_bind (noDraw_each fun _ => still_ite (noDraw_map _ (noDraw_call _)) trivial) fun _ => trivial
  noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ =>
    still_ite (noDraw_bind (noDraw_call _) fun _ => noDraw_bind (masks _) fun _ => trivial) trivial
theorem once_offer : Once Seed (Masked.offer (ρ := ρ) (W := W)) := once_early once_sample fun _ => noDraw_call _
theorem once_session (y st) : Once Seed (Model.session g a y st) := by
  have picks (c p) : NoDraw (Masked.picks g (Masked.fips (ρ := ρ) (W := W)) c p) :=
    noDraw_each fun _ => still_steer (fun _ => noDraw_call _) _ _ _ _ _
  have mu (k m) : NoDraw (digest (Masked.fips (ρ := ρ) (W := W)) k m) := still_digest (fun _ => noDraw_call _) _ _
  cases y <;> simp only [Model.session]
  · exact once_early once_offer fun _ => trivial
  · split
    · refine once_late (still_values _ _ _ _) fun _ => ?_
      split; exacts [once_early once_offer fun _ => trivial, trivial]
    · trivial
  all_goals
    refine once_of_still ?_
    simp only [Masked.H]
    repeat' with_reducible first
      | exact noDraw_pure _ | exact noDraw_call _ | exact still_share _ _ _ _ _ _
      | exact picks _ _ | exact mu _ _ | intro _ | apply still_ite | apply noDraw_bind | apply noDraw_each | apply still_elim | split
end
theorem still_final (k least weak f s) : NoDraw (Model.final (ρ := ρ) (W := W) k least weak f s) :=
  still_elim trivial fun _ => noDraw_bind (calm_check ..).still fun _ => still_elim trivial fun _ =>
    noDraw_bind (still_pointOf (fun _ => noDraw_call _) _ _ _) fun _ => trivial

/-! ## Two hosts that move together -/
/-- If each call has one draw under which both hosts give the same reply and keep Rel, the verdicts have one law. -/
theorem lawWith_together {σ σ' γ : Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → σ' → PMF (R x × σ')}
    (Rel : σ → σ' → Prop) (v : α × σ → γ) (v' : α × σ' → γ) (hv : ∀ a s s', Rel s s' → v (a, s) = v' (a, s'))
    (step : ∀ x s s', Rel s s' → ∃ (τ : Type) (μ : PMF τ) (F : τ → R x × σ) (F' : τ → R x × σ'), h x s = μ.map F ∧
      h' x s' = μ.map F' ∧ ∀ t, (F t).1 = (F' t).1 ∧ Rel (F t).2 (F' t).2) :
    ∀ (p : Prog Q R α) s s', Rel s s' → (lawWith h p s).map v = (lawWith h' p s').map v'
  | .ret a, s, s', r => by simp only [lawWith, PMF.pure_map, hv a s s' r]
  | .draw p k, s, s', r => by
    simp only [lawWith, PMF.map_bind]; congr 1; funext b; exact lawWith_together Rel v v' hv step (k b) s s' r
  | .ask x k, s, s', r => by
    obtain ⟨τ, μ, F, F', e, e', hF⟩ := step x s s' r
    simp only [lawWith, PMF.map_bind, e, e', PMF.bind_map]; congr 1; funext t
    simp only [Function.comp]; rw [← (hF t).1]; exact lawWith_together Rel v v' hv step (k _) _ _ (hF t).2
end Rime.Mldsa87.MaskedForm.Tie
