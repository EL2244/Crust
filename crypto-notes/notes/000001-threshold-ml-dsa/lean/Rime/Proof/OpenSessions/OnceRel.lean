import Common.Hops.Proof.LawVia
import Common.Tools.Prog
import Rime.Proof.OpenSessions.Game
import Shared.Games.Base.MeanRime
open Common Common.Hop
noncomputable section
namespace Rime.Sess
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {Q Q' α β ι : Type} {R : Q → Type} {R' : Q' → Type}
def offerWith (m : Sim ℓ W R) (g : Group (setting ℓ W)) (a : Share (setting ℓ W)) (s : Index ℓ → Seed × Seed) : M ℓ W R (Off ℓ) := do
  let no ← number (2 * (ℓ.K + 4))
  let cell ← each (M := M ℓ W R) _ fun k : Index ℓ => do
    pure (← m.close (.ns g.gid a.i k) (s k).1 (no + 2 * k), ← m.close (.cs g.gid a.i k) (s k).2 (no + 2 * k + 1))
  pure ⟨no, cell, ← look m (.handle (digests cell))⟩
theorem offer_eq (m : Sim ℓ W R) (g a) : offer m g a = m.seeds g.gid a.i >>= offerWith m g a := rfl
def commitWith (m : Sim ℓ W R) (C' : PieceSet (setting ℓ W)) (g : Group (setting ℓ W)) (a : Share (setting ℓ W)) (o : Off ℓ)
    (S : Set ℓ W) (mask : Index ℓ → Key × Dig) (c : Coins) : M ℓ W R (Option (Tok ℓ W)) :=
  let pair := fun k => xorPair (o.cell k).1.2 (mask k); let x := fun k => nonceOf (W := W) (placeOf ℓ a.i S.1) (pair k)
  let dv := gaussianSample (2 ^ 32 - 16, 1) (2 ^ 28, 1) c.1
  if (∀ k, (x k).isSome) ∧ dv.isSome then do
    let no ← number 1
    let v ← if Hidden C' a.i S then m.close (.cm g.gid a.i S) c.2.1 no else look m (.cm g.gid a.i S c.2.1)
    let hv := fun k => encodeHigh (Common.image g.A ((x k).getD 0))
    pure (some ⟨o, S, mask, pair, fun k => (x k).getD 0, hv, dv.getD 0, c.2.2.1, c.2.2.2, c.2.1, no, v.1, fun k => (hv k).wrap + v.2 k, 0⟩)
  else pure none
theorem commit_eq (m : Sim ℓ W R) (C' g a o salt S) : commit m C' g a o salt S =
    look m (.tau g.gid a.i o.u salt S) >>= fun tau => each (M := M ℓ W R) _ (fun k => ask m (.nonce tau k)) >>= fun mask =>
      up (m.coins a.i tau) >>= commitWith m C' g a o S mask := rfl
structure Closed (m : Sim ℓ W R) (m' : Sim ℓ W R') (Rl : {α : Type} → M ℓ W R α → M ℓ W R' α → Prop) : Prop where
  pure : ∀ {α : Type} (a : α), Rl (pure a) (pure a)
  bind : ∀ {α β : Type} {p : M ℓ W R α} {p'} {f : α → M ℓ W R β} {f'}, Rl p p' → (∀ a, Rl (f a) (f' a)) → Rl (p >>= f) (p' >>= f')
  look : ∀ x, Rl (look m x) (look m' x)
  ask : ∀ x, Rl (ask m x) (ask m' x)
  mu : ∀ k msg, Rl (muOf m.f k msg) (muOf m'.f k msg)
  number : ∀ n, Rl (number n) (number n)
  close : ∀ st x n, Rl (m.close st x n) (m'.close st x n)
  «show» : ∀ st n v, Rl (m.show st n v) (m'.show st n v)
  renew : ∀ g i k c, Rl (m.renew g i k c) (m'.renew g i k c)
  results : ∀ g a k c pad U, Rl (up (m.results g a k c pad U)) (up (m'.results g a k c pad U))
  eager : ∀ (g : Group (setting ℓ W)) a k c pad U, Rl (up (eager m.f g a k c pad U)) (up (eager m'.f g a k c pad U))
namespace Closed
variable {m : Sim ℓ W R} {m' : Sim ℓ W R'} {Rl : {α : Type} → M ℓ W R α → M ℓ W R' α → Prop} (h : Closed m m' Rl)
theorem ite (_ : Closed m m' Rl) {c : Prop} [Decidable c] {p q : M ℓ W R α} {p' q'} (hp : c → Rl p p') (hq : ¬ c → Rl q q') :
    Rl (if c then p else q) (if c then p' else q') := by split <;> [exact hp ‹_›; exact hq ‹_›]
include h
theorem map {p : M ℓ W R α} {p'} (f : α → β) (hp : Rl p p') : Rl (f <$> p) (f <$> p') := h.bind hp fun a => h.pure (f a)
theorem each {n : ℕ} {f : Fin n → M ℓ W R α} {f'} (hf : ∀ i, Rl (f i) (f' i)) :
    Rl (Common.each (M := M ℓ W R) n f) (Common.each (M := M ℓ W R') n f') := by
  induction n with
  | zero => exact h.pure _
  | succ n ih => exact h.bind (hf 0) fun _ => h.bind (ih fun i => hf i.succ) fun _ => h.pure _
theorem mapM {l : List ι} {f : ι → M ℓ W R α} {f'} (hf : ∀ i, Rl (f i) (f' i)) : Rl (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => exact h.pure _
  | cons a l ih => rw [List.mapM_cons, List.mapM_cons]; exact h.bind (hf a) fun _ => h.bind ih fun _ => h.pure _
theorem offerWith (g a s) : Rl (Sess.offerWith m g a s) (Sess.offerWith m' g a s) :=
  h.bind (h.number _) fun _ => h.bind (h.each fun _ => h.bind (h.close ..) fun _ => h.bind (h.close ..) fun _ => h.pure _)
    fun _ => h.bind (h.look _) fun _ => h.pure _
theorem commitWith (C' g a o S mask c) : Rl (Sess.commitWith m C' g a o S mask c) (Sess.commitWith m' C' g a o S mask c) :=
  h.ite (fun _ => h.bind (h.number _) fun _ => h.ite (fun _ => h.bind (h.close ..) fun _ => h.pure _)
    fun _ => h.bind (h.look _) fun _ => h.pure _)
    fun _ => h.pure _
theorem offer (g a) (hs : Rl (m.seeds g.gid a.i) (m'.seeds g.gid a.i)) : Rl (Sess.offer m g a) (Sess.offer m' g a) :=
  h.bind hs fun _ => h.offerWith ..
theorem commit (C' g a o salt S) (hc : ∀ tau, Rl (up (m.coins a.i tau)) (up (m'.coins a.i tau))) :
    Rl (Sess.commit m C' g a o salt S) (Sess.commit m' C' g a o salt S) :=
  h.bind (h.look _) fun _ => h.bind (h.each fun _ => h.ask _) fun _ => h.bind (hc _) fun _ => h.commitWith ..
theorem shows (C' g a k pick) : Rl (Sess.shows m C' g a k pick) (Sess.shows m' C' g a k pick) :=
  h.ite (fun _ => h.bind (h.show ..) fun _ => h.bind (h.mapM fun _ => h.show ..) fun _ => h.pure _)
    fun _ => h.bind (h.pure _) fun _ => h.bind (h.mapM fun _ => h.show ..) fun _ => h.pure _
theorem outcomes (g a k c fl r) : Rl (Sess.outcomes m g a k c fl r) (Sess.outcomes m' g a k c fl r) := by
  refine h.each fun j => ?_
  dsimp only
  rcases r j with _ | ⟨p, z | U | _⟩
  · exact h.pure _
  · exact h.pure _
  · exact h.map _ (h.show ..)
  · exact h.pure _
theorem reveal (C' g a room u pick cms sealed ctx M' s)
    (hs : ∀ msg rnd, Rl (up (m.sign a.i a.ks msg rnd)) (up (m'.sign a.i a.ks msg rnd))) :
    Rl (Sess.step m C' g a room (.reveal u pick cms sealed ctx M') s) (Sess.step m' C' g a room (.reveal u pick cms sealed ctx M') s) := by
  obtain ⟨o, _ | ⟨k, _ | c⟩⟩ := s
  · exact h.pure _
  · refine h.ite (fun _ => h.ite (fun _ => h.bind (h.mu ..) fun mu => h.bind (h.look _) fun ct => h.ite (fun _ =>
      h.bind (hs ..) fun sig => ?_) fun _ => h.pure _) fun _ => h.pure _) fun _ => h.pure _
    rcases sig with _ | sig
    · exact h.pure _
    · refine h.ite (fun _ => h.bind (h.renew ..) fun k => ?_) fun _ => h.bind (h.pure _) fun k => ?_ <;> rcases k with _ | k
      · exact h.pure _
      · exact h.bind (h.shows ..) fun _ => h.pure _
      · exact h.pure _
      · exact h.bind (h.shows ..) fun _ => h.pure _
  · exact h.pure _
theorem sign (C' g a room u sd sig s)
    (hp : ∀ y, Rl (modify fun K : Kept ℓ W => { K with passed := y :: K.passed }) (modify fun K : Kept ℓ W => { K with passed := y :: K.passed })) :
    Rl (Sess.step m C' g a room (.sign u sd sig) s) (Sess.step m' C' g a room (.sign u sd sig) s) := by
  obtain ⟨o, _ | ⟨k, _ | c⟩⟩ := s
  · exact h.pure _
  · exact h.pure _
  · refine h.ite (fun _ => h.bind (h.each fun _ => h.ite (fun _ => h.look _) fun _ => h.pure _) fun o => h.ite (fun _ =>
      h.bind (hp _) fun _ => h.bind (h.each fun _ => h.ask _) fun fl => h.bind ?_ fun r =>
        h.ite (fun _ => h.bind (h.outcomes ..) fun _ => h.pure _) fun _ => h.pure _) fun _ => h.pure _) fun _ => h.pure _
    by_cases c : Hidden C' a.i k.S
    · rw [if_pos c, if_pos c]; exact h.results ..
    · rw [if_neg c, if_neg c]; exact h.eager ..
theorem step (C' g a room x s) (hs : Rl (m.seeds g.gid a.i) (m'.seeds g.gid a.i))
    (hc : ∀ tau, Rl (up (m.coins a.i tau)) (up (m'.coins a.i tau)))
    (hg : ∀ msg rnd, Rl (up (m.sign a.i a.ks msg rnd)) (up (m'.sign a.i a.ks msg rnd)))
    (hp : ∀ y, Rl (modify fun K : Kept ℓ W => { K with passed := y :: K.passed }) (modify fun K : Kept ℓ W => { K with passed := y :: K.passed })) :
    Rl (Sess.step m C' g a room x s) (Sess.step m' C' g a room x s) := by
  cases x with
  | offer => exact h.ite (fun _ => h.bind (h.offer _ _ hs) fun _ => h.pure _) fun _ => h.pure _
  | commit u salt S =>
    obtain ⟨_ | o, k⟩ := s
    · exact h.pure _
    · refine h.ite (fun _ => h.bind (h.commit _ _ _ _ _ _ hc) fun k => ?_) fun _ => h.pure _
      rcases k with _ | k
      · exact h.pure _
      · exact h.bind (h.offer _ _ hs) fun _ => h.pure _
  | reveal => exact h.reveal (hs := hg) ..
  | sign => exact h.sign (hp := hp) ..
end Closed

theorem via_each {n : ℕ} (r : (x : Q) → Prog Q' R' (R x)) (f : Fin n → Prog Q R α) :
    (each n f).via r = each n fun i => (f i).via r := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, Hop.via_bind, ih, Hop.via_pure]
theorem via_call (r : (x : Q) → Prog Q' R' (R x)) (x : Q) : (call x).via r = r x := bind_pure (r x)
variable (f : Bytes → Prog Q R Out)
theorem steer_via (A t hd mu w) : steer f A t hd mu w = (steer call A t hd mu w : P _).via f := by
  simp only [steer, Hop.via_bind, via_each, Hop.via_map, Hop.via_pure, via_call]
theorem eager_via (g : Group (setting ℓ W)) (a k c pad U) : eager f g a k c pad U = (eager call g a k c pad U : P _).via f := by
  simp only [eager, resultsOf, picks, Hop.via_map, via_each, ← steer_via]
theorem pointOf_via (k msg y) : pointOf f k msg y = (pointOf call k msg y : P _).via f := by
  unfold pointOf
  cases Strong.sigDecode y with
  | none => rfl
  | some s => simp only [Option.elim, verify, recompute, digest, Hop.via_bind, Hop.via_pure, via_call]
theorem verdict_via {G : Setting} (T : Signer G) (c k l ctx M' y y') :
    verdict T c f k l ctx M' y y' = (verdict T c call k l ctx M' y y' : P _).via f := by
  simp only [verdict, Hop.via_bind, Hop.via_pure, ← pointOf_via]
end Rime.Sess
