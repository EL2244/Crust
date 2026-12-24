import Rime.BoundSessions.Witness.Base.SureSess
import Rime.BoundSessions.Witness.Sessions.SureStep
import Rime.BoundSessions.Witness.SureCtl
open Common Shared.Games.Lifted.OneH.Live
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model
export Rime.Model (setting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Honest

end Rime.BoundSessions.Model.Honest
namespace Rime.BoundSessions.Model.Honest.Meet
export Rime.Witness.Honest.Meet (ev_mu' ev_pick' muAt nd_steer pickAt sure sure_bind)
end Rime.BoundSessions.Model.Honest.Meet
namespace Rime.BoundSessions.Model.Honest.Meet

end Rime.BoundSessions.Model.Honest.Meet
noncomputable section
namespace Rime.BoundSessions.Model.Honest.Meet
open Classical Finset Function Common Rime.BoundSessions.Masked
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_iff path_bind_iff path_via_iff path_each_iff)
open Rime.Live.Sign
open Rime.Witness.Honest.Meet (sure sure_bind nd_steer muAt pickAt ev_mu' ev_pick')
open Rime.BoundSessions.Model.Honest.Meet (masksAt)
attribute [local irreducible] keyCheck gaussianSample cells choose admissible accept
variable {ρ : Row} {W : World ρ.n} (τ : (z : Ora (signer ρ W)) → z.Ans) (g : Group (setting ρ W)) (a : Held (setting ρ W))
theorem path_hand {α : Type} {q : Z ρ W α} {o} : Lifted.OneH.Live.Path τ (q.via (a.answer (T := signer ρ W))) o ↔ Lifted.OneH.Live.Path (hand τ a) q o :=
  path_via_iff fun z _ => by cases z <;> exact Iff.rfl
def vals (hd : Dig) (salt : Stamp ρ W × Seed) : Values ρ := ev (hand τ a) (values g a.toShare hd salt)
theorem vals_cm (hd salt) : τ (.s (.commit g.gid a.i (vals τ g a hd salt).sd)) = ((vals τ g a hd salt).commit, (vals τ g a hd salt).pad) := by
  have : ∃ x₁ x₂ x₃, vals τ g a hd salt = ⟨x₁, x₂, x₃, Prod.fst (τ (.s (.commit g.gid a.i x₃))), Prod.snd (τ (.s (.commit g.gid a.i x₃)))⟩ := by
    simp only [vals, values, ev_bind, ev_pure]; exact ⟨_, _, _, rfl⟩
  obtain ⟨_, _, _, e⟩ := this; rw [e]
variable {τ g a} {s : Store ρ W}
theorem offer_path {o} (h : Lifted.OneH.Live.Path (hand τ a) (session g a.toShare .offer s) o) : ∃ hd, o.1 = some hd ∧ o.2.1.offered hd := by
  simp only [session, Masked.step] at h
  rw [if_pos (show free.offer = true from rfl)] at h
  obtain ⟨hd, -, rfl⟩ := path_bind_iff.1 h
  exact ⟨hd, rfl, update_self ..⟩
theorem commit_path {hd salt S hds o} (e : s.offered hd) (m : a.i ∈ S.1) (p : hds a.i = hd)
    (h : Lifted.OneH.Live.Path (hand τ a) (session g a.toShare (.commit hd salt S hds) s) o) : o.2.2 = [.commit] ∨ ∃ z, let v := vals τ g a hd z
    (∃ hd', o.1 = some (v.commit, fun k => (cellOf (Common.image g.A ((v.nonce k).getD 0))).wrap + v.pad k, hd')) ∧
      o.2.1.committed hd = some (v, S, hds) := by
  simp only [session, Masked.step] at h
  rw [if_pos ⟨⟨e, m, p⟩, rfl, rfl⟩] at h
  obtain ⟨r, -, h⟩ := path_bind_iff.1 h
  replace h := (sure_bind (nd_values g _ hd _)).1 h
  split at h
  · replace h := (sure_bind (by exact nd_call _)).1 h
    cases h
    exact .inr ⟨_, ⟨_, rfl⟩, update_self ..⟩
  · cases h; exact .inl rfl
def content (τ : (z : Ora (signer ρ W)) → z.Ans) (g : Group (setting ρ W)) (S : SignerSet (setting ρ W)) (cms : Fin ρ.n → Dig) (sum : Wraps ρ)
    (hds : Fin ρ.n → Dig) (m : Bytes) : Session ρ W :=
  let mu := muAt (fun y => τ (.f y)) g.pk m; ⟨S, mu, τ (.s (.session g.gid mu S (cms ·) sum (hds ·))), cms, sum, hds⟩
theorem reveal_path {hd v S hds cms sum ctx msg o} (e : s.committed hd = some (v, S, hds)) (m : a.i ∈ S.1) (l : List.length ctx < 256)
    (c : cms a.i = v.commit) (h : Lifted.OneH.Live.Path (hand τ a) (session g a.toShare (.reveal hd S cms sum ctx msg) s) o) :
    let x := content τ g S cms sum hds (format ctx msg)
    (∃ t, o.1 = some (gated v.sd fun j => if j ∈ S.1.erase a.i then (W.prf (a.pairKeys j) 4 (number (G := setting ρ W) j) x.ssid).cut 0 80 else 0, t) ∧
      ∀ j ∈ S.1.erase a.i, t j = (W.prf (a.pairKeys j) 4 (number a.i) x.ssid).cut 0 80) ∧
      o.2.1.revealed hd = some (v, x) ∧ o.2.2 = [.bind S x.ssid (format ctx msg)] := by
  simp only [session, Masked.step, e] at h
  rw [if_pos ⟨trivial, m, l⟩, if_pos c, sure_bind (nd_digest (hash := fips) (fun _ => nd_call _) _ _),
    ev_mu' (φ := fun y => τ (.f y)) fun _ => rfl] at h
  replace h := (sure_bind (by exact nd_call _)).1 h
  rw [if_pos (show free.bind _ = true from rfl)] at h
  replace h := (sure_bind (nd_pairs _ _ _ _)).1 ((sure_bind (nd_pairs _ _ _ _)).1 h)
  cases h
  exact ⟨⟨_, congrArg (fun t' => some (gated v.sd t', _)) (ev_all τ a S _ _), fun j hj => ev_tags τ a S _ _ j hj⟩, update_self .., rfl⟩
theorem nd_share (S v X k c) : NoDraw (share a.toShare S v X k c) :=
  nd_bind (nd_call _) fun _ => nd_bind (nd_call _) fun _ => nd_ite _ (nd_bind (nd_call _) fun _ => nd_bind (nd_bind
    (nd_each _ _ fun _ => nd_ite _ (nd_map _ (nd_call _)) trivial) fun _ => trivial) fun _ => trivial) trivial
theorem ev_share {S v X k c z} (h : ev (hand τ a) (share a.toShare S v X k c) = some z) : z = modq ((v.nonce k).getD 0).1 +
    scale c ((ρ.L : Fq)⁻¹ • modq (shareOf a.E a.i S).1) + masksAt a S (τ (.s (.mask X k))) := by
  have m (lab) : ev (hand τ a) (masks a.toShare S lab) = masksAt a S lab := by
    have (j : Fin ρ.n) : ev (hand τ a) (if j ∈ S.1.erase a.i then maskOf <$> call (Ask.pair j (.mask (pairNumber a.i j) lab)) else pure 0) =
        if j ∈ S.1.erase a.i then maskOf (W.prf.use (a.pairKeys j) (.mask (pairNumber a.i j) lab)) else 0 := by split <;> rfl
    simp only [masks, ev_bind, ev_each, this, ev_pure, masksAt]
  simp only [share, ev_bind] at h
  split at h
  · simp only [ev_bind, ev_pure, m] at h; exact (Option.some.inj h).symm
  · cases h
theorem sign_path {hd v c sd tg o} {pad : Fin ρ.n → Wraps ρ} {pk : Fin ρ.K → Option Pick} (e : s.revealed hd = some (v, c))
    (t : ∀ j ∈ c.S.1, τ (.s (.commit g.gid j (sd j))) = (c.commits j, pad j))
    (tags : ∀ j ∈ c.S.1.erase a.i, tg j = (W.prf (a.pairKeys j) 4 (number (G := setting ρ W) j) c.ssid).cut 0 32)
    (p : ∀ k, pickAt (fun y => τ (.f y)) g.A g.key ρ.hidden c.mu (openSum ρ.t (c.sum k - ∑ j ∈ c.S.1, pad j k)) = pk k) (n : ∃ k, (pk k).isSome)
    (h : Lifted.OneH.Live.Path (hand τ a) (session g a.toShare (.sign hd sd tg) s) o) :
    let X : Dig := τ (.s (.challenges c.ssid fun k => (pk k).elim (List.replicate 48 0) (·.ctilde)))
    ∃ z pts, o.1 = some z ∧ o.2.2 = [.answer c.ssid pts] ∧ ∀ k w, z k = some w → ∃ y ∈ pk k, (k.val, y.point) ∈ pts ∧
      w = modq ((v.nonce k).getD 0).1 + scale y.c ((ρ.L : Fq)⁻¹ • modq (shareOf a.E a.i c.S).1) + masksAt a c.S (τ (.s (.mask X k))) := by
  intro X
  have e₁ : ev (hand τ a) (each ρ.n fun j => if j ∈ c.S.1 then Masked.H (.commit g.gid j (sd j)) else pure (c.commits j, 0)) =
      fun j => (c.commits j, if j ∈ c.S.1 then pad j else 0) := by
    rw [ev_each]; funext j; split
    · next m => exact t j m
    · rfl
  have e₂ : ev (hand τ a) (picks g fips c (∑ j, if j ∈ c.S.1 then pad j else 0)) = pk := by
    rw [sum_ite_mem, univ_inter, picks, ev_each]; funext k
    rw [ev_pick' (φ := fun y => τ (.f y)) fun _ => rfl, ← p, Finset.sum_apply]
  simp only [session, Masked.step, e] at h
  replace h := (sure_bind (by exact nd_each _ _ fun _ => nd_ite _ (nd_call _) trivial)).1 h
  erw [e₁] at h
  rw [if_pos (by exact fun _ => rfl)] at h
  replace h := (sure_bind (nd_pairs _ _ _ _)).1 h
  rw [if_pos fun j hj => (tags j hj).trans ((congrArg (B.take 32) (ev_tags τ a c.S _ _ j hj)).trans (take_cut _)).symm] at h
  replace h := (sure_bind (by exact nd_each _ _ fun _ => nd_steer (fun _ => nd_call _) _ _ _ _ _)).1 h
  erw [e₂] at h
  rw [if_pos n] at h
  replace h := (sure_bind (by exact nd_each _ _ fun k => by cases pk k; exacts [trivial, nd_share _ _ _ _ _])).1
    ((sure_bind (by exact nd_call _)).1 h)
  cases h
  refine ⟨_, _, rfl, rfl, fun k w q => ?_⟩
  have q' := q
  rw [ev_each] at q'; beta_reduce at q'
  cases r : pk k with
  | none => rw [r] at q'; cases q'
  | some y =>
    rw [r] at q'
    exact ⟨y, rfl, List.mem_filterMap.2 ⟨k, List.mem_finRange _, by rw [q, r]; rfl⟩, ev_share q'⟩
end Rime.BoundSessions.Model.Honest.Meet
