import Rime.BoundSessions.Proof.Game.Sessions.MoveBase
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Model.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Masked
variable {ρ : Row} {W : World ρ.n} (h : Fin ρ.n)

section
variable {Q Q' α β γ : Type} {R : Q → Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x)) (hash : Bytes → Prog Q R Out)
theorem via_digest (k : PK) (m : Bytes) : (digest hash k m).via r = digest (fun y => (hash y).via r) k m := by
  simp only [digest, Hop.via_bind, Hop.via_pure]
theorem via_recompute (k : PK) (m : Bytes) (s : Sig) : (recompute hash k m s).via r = recompute (fun y => (hash y).via r) k m s := by
  simp only [recompute, Hop.via_bind, Hop.via_pure, via_digest]
theorem via_verify (k : PK) (m : Bytes) (s : Sig) : (verify hash k m s).via r = verify (fun y => (hash y).via r) k m s := by
  simp only [verify, Hop.via_bind, Hop.via_pure, via_recompute]
theorem via_pointOf (k : PK) (m y : Bytes) : (pointOf hash k m y).via r = pointOf (fun y => (hash y).via r) k m y := by
  simp only [pointOf, via_elim, Hop.via_bind, Hop.via_pure, via_recompute, via_verify]
theorem via_steer (A t n mu V) : (steer hash A t n mu V).via r = steer (fun y => (hash y).via r) A t n mu V := by
  simp only [steer, Hop.via_bind, Hop.via_pure, via_each, Hop.via_map]
theorem pm_bind (f : α → β) (p : Prog Q R γ) (k : γ → Prog Q R α) : f <$> (p >>= k) = p >>= fun a => f <$> k a :=
  _root_.map_bind ..
theorem pm_pure (f : α → β) (a : α) : f <$> (pure a : Prog Q R α) = pure (f a) := rfl
theorem pm_ite (f : α → β) (c : Prop) [Decidable c] (p q : Prog Q R α) :
    f <$> (if c then p else q) = if c then f <$> p else f <$> q := by split <;> rfl
end

def ask : (x : Ask (setting ρ W) (Masked.Point ρ W)) → Z ρ (counting W h) (x.Reply Masked.Point.Ans)
  | .h x => .ask (.h (mvTag h x)) fun a => .ret (backTag h x a)
  | .f y => .ask (.f y) .ret | .own u => .ask (.own u) .ret | .pair j u => .ask (.pair j u) .ret
variable (g : Group (setting ρ W)) (a : Share (setting ρ W))
def mvSalt (z : Masked.Stamp ρ W × Seed) : Masked.Stamp ρ (counting W h) × Seed := (⟨z.1.salt, z.1.S, z.1.hds⟩, z.2)
theorem values_ask (u : Dig) (salt : Masked.Stamp ρ W × Seed) :
    (values g a u salt).via (ask h) = values (mvGroup h g) (mvShare h a) u (mvSalt h salt) := by
  simp only [values, Hop.via_bind, Hop.via_pure, via_each, Hop.via_map]; rfl
theorem masks_ask (S : SignerSet (setting ρ W)) (l : Dig) : (masks a S l).via (ask h) = masks (mvShare h a) S l := by
  simp only [masks, Hop.via_bind, Hop.via_pure, via_each, Hop.via_map, via_ite]; rfl
theorem share_ask (S : SignerSet (setting ρ W)) (v lb k c) : (share a S v lb k c).via (ask h) = share (mvShare h a) S v lb k c := by
  simp only [share, Hop.via_bind, Hop.via_pure, via_ite, masks_ask]; rfl
theorem tags_ask (i S c lab) :
    (Masked.tags (W := W) (Masked.pair (W := W)) i S c lab).via (ask h) = Masked.tags (W := counting W h) Masked.pair i S c lab := by
  unfold Masked.tags
  rw [via_each]
  congr 1; funext j
  rw [via_ite]
  split_ifs
  · simp only [Masked.tag, Hop.via_bind, via_ite, Hop.via_map, Hop.via_pure]; rfl
  · rfl
theorem picks_ask (c : Session ρ W) (pad) :
    (picks g (fips (W := W)) c pad).via (ask h) = picks (mvGroup h g) (fips (W := counting W h)) (mvContent h c) pad := by
  simp only [picks, via_each, via_steer]; rfl
def backRep : (y : Req ρ W) → (moveReq h y).Rep → y.Rep
  | .offer, r | .commit .., r | .reveal .., r | .sign .., r => r
theorem update_map {ι α β : Type} [DecidableEq ι] (f : α → β) (s : ι → Option α) (u : ι) (v : Option α) :
    (fun j => (update s u v j).map f) = update (fun j => (s j).map f) u (v.map f) := by
  funext j; by_cases e : j = u <;> simp [update, e]
theorem session_ask (y : Req ρ W) (s : Store ρ W) :
    (fun r => (r.1.map (backRep h y), r.2)) <$> session (mvGroup h g) (mvShare h a) (moveReq h y) (mvStore h s) =
    (fun r => (r.1, mvStore h r.2.1, r.2.2.map (mvNote h))) <$> (session g a y s).via (ask h) := by
  obtain ⟨o, c, r⟩ := s
  cases y with
  | offer => rfl
  | commit u salt S hds =>
    simp only [session, Masked.step, moveReq, mvStore, free, via_ite, Hop.via_bind, Hop.via_pure, values_ask, pm_bind, pm_pure, pm_ite]
    rfl
  | reveal u S cms sum ctx msg =>
    simp only [session, Masked.step, moveReq, mvStore]
    cases c u with
    | none => rfl
    | some v =>
      simp only [via_ite, Hop.via_bind, Hop.via_pure, via_digest, tags_ask, pm_bind, pm_pure, pm_ite, update_map]
      rfl
  | sign u sd t =>
    simp only [session, Masked.step, moveReq, mvStore]
    cases r u with
    | none => rfl
    | some v =>
      simp only [Option.map_some, via_ite, Hop.via_bind, Hop.via_pure, via_each, via_elim, picks_ask, share_ask, tags_ask, pm_bind, pm_pure,
        pm_ite, update_map]
      rfl
end Rime.BoundSessions.Model.Moves
