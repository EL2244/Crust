import Rime.Mldsa87.Masked.Proof.Figures.Defs
import Rime.Mldsa87.Masked.Witness.Live.Mask
import Rime.Mldsa87.Model.Game
import Rime.Proof.Core.Wit.Base
open Rime.Mldsa87.MaskedForm.Model Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Honest.Meet
open Classical Finset Function Common Rime.Mldsa87.MaskedForm.Masked
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_iff path_bind_iff path_via_iff path_each_iff)
open Rime.Live.Sign (ev ev_bind ev_call ev_each ev_ite ev_map ev_mem ev_pure ev_sample fixed_noDraw fixed_via mem_bind mem_each mem_ev mem_unif nd_bind nd_call nd_each nd_ite nd_map nd_pure all_bind all_pure)
open Rime.Mldsa87.Live.Sign (Handler)
open Rime.Mldsa87.MaskedForm.Live.Sign (nd_digest)
attribute [local irreducible] keyCheck gaussianSample cells choose admissible accept
section
variable {Z α β : Type} {V : Z → Type} {g : (z : Z) → V z}
theorem sure {q : Prog Z V α} (h : NoDraw q) {a} : Lifted.OneH.Live.Path g q a ↔ a = ev g q := by
  rw [path_iff, fixed_noDraw g h, PMF.mem_support_pure_iff]
theorem sure_bind {q : Prog Z V α} (h : NoDraw q) {f : α → Prog Z V β} {b} : Lifted.OneH.Live.Path g (q >>= f) b ↔ Lifted.OneH.Live.Path g (f (ev g q)) b := by
  simp only [path_bind_iff, sure h, exists_eq_left]
theorem nd_steer {H : Bytes → Prog Z V Out} (h : ∀ y, NoDraw (H y)) (A t n mu w) : NoDraw (steer H A t n mu w) :=
  nd_bind (nd_each _ _ fun _ => nd_map _ (h _)) fun _ => nd_bind (nd_each _ _ fun _ => nd_map _ (h _)) fun _ => trivial
def muAt (φ : Bytes → Out) (k : PK) (m : Bytes) : Bytes := take 64 (φ (take 64 (φ k.encode) ++ m))
def pickAt (φ : Bytes → Out) (A : Mat) (t : Vec 8 Fq) (n : ℕ) (mu : Bytes) (w : Vec 8 Fq) : Option Pick :=
  ev (V := fun _ => Out) φ (steer (fun y => call y) A t n mu w)
theorem ev_mu' {H : Bytes → Prog Z V Out} {φ} (h : ∀ y, ev g (H y) = φ y) (k m) : ev g (digest H k m) = muAt φ k m := by
  simp only [digest, ev_bind, ev_pure, h, muAt]
theorem ev_pick' {H : Bytes → Prog Z V Out} {φ} (h : ∀ y, ev g (H y) = φ y) (A t n mu w) : ev g (steer H A t n mu w) = pickAt φ A t n mu w := by
  simp only [pickAt, steer, ev_bind, ev_each, ev_map, ev_pure, h, ev_call]
end
variable {ρ : Row} {W : World ρ.n} (τ : (z : Ora (Model.signer ρ W)) → z.Ans) (g : Group (Model.setting ρ W)) (a : Held (Model.setting ρ W))
def hand : Handler (Model.signer ρ W) | .h x => τ (.s x) | .f y => τ (.f y) | .own u => W.prf.use a.rootKey u | .pair j u => W.prf.use (a.pairKeys j) u
theorem path_hand {α : Type} {q : Z ρ W α} {o} : Lifted.OneH.Live.Path τ (q.via (a.answer (T := Model.signer ρ W))) o ↔ Lifted.OneH.Live.Path (hand τ a) q o :=
  path_via_iff fun z _ => by cases z <;> exact Iff.rfl
def vals (hd : Dig) (salt : Key) : Values ρ := ev (hand τ a) (values g a.toShare hd salt)
theorem vals_cm (hd salt) : τ (.s (.commit g.gid a.i (vals τ g a hd salt).sd)) = ((vals τ g a hd salt).commit, (vals τ g a hd salt).pad) := by
  have : ∃ x₁ x₂ x₃, vals τ g a hd salt = ⟨x₁, x₂, x₃, Prod.fst (τ (.s (.commit g.gid a.i x₃))), Prod.snd (τ (.s (.commit g.gid a.i x₃)))⟩ := by
    simp only [vals, values, ev_bind, ev_pure]; exact ⟨_, _, _, rfl⟩
  obtain ⟨_, _, _, e⟩ := this; rw [e]
variable {τ g a} {s : Store ρ W}
theorem offer_path {o} (h : Lifted.OneH.Live.Path (hand τ a) (session g a.toShare .offer s) o) : ∃ hd, o.1 = some hd ∧ o.2.1.offered hd := by
  obtain ⟨hd, -, rfl⟩ := path_bind_iff.1 h
  exact ⟨hd, rfl, update_self ..⟩
theorem commit_path {hd salt o} (e : s.offered hd) (n : ∀ k, ((vals τ g a hd salt).nonce k).isSome)
    (h : Lifted.OneH.Live.Path (hand τ a) (session g a.toShare (.commit hd salt) s) o) : let v := vals τ g a hd salt
    (∃ hd', o.1 = some (v.commit, fun k => (cellOf (image g.A ((v.nonce k).getD 0))).wrap + v.pad k, hd')) ∧ o.2.1.committed hd = some v := by
  rw [session, if_pos e] at h
  replace h := (sure_bind (Live.Sign.M.nd_values g _ hd salt)).1 h
  erw [if_pos n] at h
  obtain ⟨hd', -, rfl⟩ := path_bind_iff.1 h
  exact ⟨⟨hd', rfl⟩, update_self ..⟩
def content (τ : (z : Ora (Model.signer ρ W)) → z.Ans) (g : Group (Model.setting ρ W)) (S : SignerSet (Model.setting ρ W)) (cms : Fin ρ.n → Dig) (sum : Wraps ρ) (m : Bytes) :
    Session ρ W := let mu := muAt (fun y => τ (.f y)) g.pk m; ⟨S, mu, τ (.s (.session g.gid mu S (cms ·) sum)), cms, sum⟩
theorem reveal_path {hd v S cms sum ctx msg o} (e : s.committed hd = some v) (m : a.i ∈ S.1) (l : List.length ctx < 256) (c : cms a.i = v.commit)
    (h : Lifted.OneH.Live.Path (hand τ a) (session g a.toShare (.reveal hd S cms sum ctx msg) s) o) : let x := content τ g S cms sum (format ctx msg)
    o.1 = some v.sd ∧ o.2.1.revealed hd = some (v, x) ∧ o.2.2 = [.bind S x.ssid (format ctx msg)] := by
  simp only [session, e] at h
  rw [if_pos ⟨m, l⟩, if_pos c, sure_bind (nd_digest (H := fips) (fun _ => nd_call _) _ _), ev_mu' (φ := fun y => τ (.f y)) fun _ => rfl] at h
  cases h
  exact ⟨rfl, update_self .., rfl⟩
def masksAt (a : Held (Model.setting ρ W)) (S : SignerSet (Model.setting ρ W)) (lab : Dig) : Vec 7 Fq := ∑ j, if a.i < j then
  (if j ∈ S.1.erase a.i then maskOf (W.prf.use (a.pairKeys j) (.mask (pairNumber a.i j) lab)) else 0) else
  -(if j ∈ S.1.erase a.i then maskOf (W.prf.use (a.pairKeys j) (.mask (pairNumber a.i j) lab)) else 0)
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
theorem sign_path {hd v c sd o} {pad : Fin ρ.n → Wraps ρ} {pk : Fin ρ.K → Option Pick} (e : s.revealed hd = some (v, c))
    (t : ∀ j ∈ c.S.1, τ (.s (.commit g.gid j (sd j))) = (c.commits j, pad j))
    (p : ∀ k, pickAt (fun y => τ (.f y)) g.A g.key ρ.hidden c.mu (openSum ρ.t (c.sum k - ∑ j ∈ c.S.1, pad j k)) = pk k) (n : ∃ k, (pk k).isSome)
    (h : Lifted.OneH.Live.Path (hand τ a) (session g a.toShare (.sign hd sd) s) o) :
    let X : Dig := τ (.s (.challenges c.ssid fun k => (pk k).elim (List.replicate 64 0) (·.ctilde)))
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
  simp only [session, e] at h
  replace h := (sure_bind (by exact nd_each _ _ fun _ => nd_ite _ (nd_call _) trivial)).1 h
  erw [e₁] at h
  rw [if_pos (by exact fun _ => rfl)] at h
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
end Rime.Mldsa87.MaskedForm.Witness.Honest.Meet
