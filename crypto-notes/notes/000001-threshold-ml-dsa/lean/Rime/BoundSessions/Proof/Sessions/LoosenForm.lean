import Rime.BoundSessions.Proof.Sessions.LoosenRel
import Rime.Proof.Bound.Fit
open Common Common.Hop Rime.BoundSessions.Masked
noncomputable section
namespace Rime.BoundSessions.Loosen
open Classical Finset Shared.Games Common Rime.Tool
open Function (update)
open Rime.BoundSessions.Masked (Z fips own pair values picks masks share tags)
open Rime.Masked (Values Wraps)
variable {ρ : Row} {W : World ρ.n}

structure Still {Z α : Type} {V : Z → Type} (p : Prog Z V α) : Prop where (out : NoDraw p)
section
variable {Q α β : Type} {V : Q → Type}
theorem still_pure (a : α) : Still (pure a : Prog Q V α) := ⟨noDraw_pure a⟩
theorem still_call (z : Q) : Still (call z : Prog Q V _) := ⟨noDraw_call z⟩
theorem still_bind {p : Prog Q V α} {f : α → Prog Q V β} (h : Still p) (h' : ∀ a, Still (f a)) : Still (p >>= f) :=
  ⟨noDraw_bind h.out fun a => (h' a).out⟩
theorem still_map {p : Prog Q V α} (f : α → β) (h : Still p) : Still (f <$> p) := ⟨noDraw_map f h.out⟩
theorem still_each {n : ℕ} {f : Fin n → Prog Q V α} (h : ∀ i, Still (f i)) : Still (each n f) :=
  ⟨noDraw_each fun i => (h i).out⟩
theorem still_ite {c : Prop} {d : Decidable c} {p q : Prog Q V α} (hp : Still p) (hq : Still q) :
    Still (@ite _ c d p q) := by cases d <;> assumption
theorem still_elim {o : Option β} {p : Prog Q V α} {q : β → Prog Q V α} (hp : Still p)
    (hq : ∀ b, Still (q b)) : Still (o.elim p q) := by cases o; exacts [hp, hq _]
theorem still_tag {F : (u : Use) → Prog Q V u.Ans} (h : ∀ u, Still (F u)) (c lab) : Still (Masked.tag F c lab) := by
  refine still_bind (h _) fun _ => ?_
  split_ifs
  exacts [still_map _ (h _), still_map _ (h _), still_pure _]
theorem still_tags {F : Fin ρ.n → (u : Use) → Prog Q V u.Ans} (h : ∀ j u, Still (F j u)) (i S c lab) :
    Still (tags (W := W) F i S c lab) := still_each fun _ => still_ite (still_tag (h _) _ _) (still_pure _)
theorem fixed_like {c : Q → Bool} {τ τ' : (x : Q) → V x} (h : ∀ x, c x = false → τ x = τ' x) {p : Prog Q V α}
    (hp : Law.Calls c p 0) : fixed τ p = fixed τ' p := by
  induction p with
  | ret a => rfl
  | draw q k ih =>
    refine PMF.ext fun a => ?_
    show (q.bind _) a = (q.bind _) a
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun b => ?_
    by_cases e : q b = 0
    · rw [e, zero_mul, zero_mul]
    · exact congrArg (fun r : PMF α => q b * r a) (ih b (hp b ((PMF.mem_support_iff q b).2 e)))
  | ask x k ih =>
    have e : c x = false := by have := hp.1; cases hc : c x; rfl; rw [hc] at this; cases this
    show fixed τ (k (τ x)) = fixed τ' (k (τ' x))
    rw [← h x e]
    exact ih _ (Law.calls_mono (hp.2 _) (Nat.sub_le _ _))
end
variable (γ : Group (Gs ρ W)) (a : Share (Gs ρ W))
theorem still_H (x : Masked.Point ρ W) : Still (Masked.H x) := still_call _
theorem still_own (u : Use) : Still (own u : Z ρ W _) := still_call _
theorem still_fips (y : Bytes) : Still (fips y : Z ρ W _) := still_call _
theorem still_pair (j u) : Still (pair j u : Z ρ W _) := still_call _
theorem still_values (u salt) : Still (values γ a u salt) :=
  still_bind (still_H _) fun _ => still_bind (still_each fun _ => still_bind (still_H _) fun _ => still_map _ (still_own _))
    fun _ => still_bind (still_own _) fun _ => still_bind (still_H _) fun _ => still_pure _
theorem still_digest (k msg) : Still (digest (fips : _ → Z ρ W _) k msg) :=
  still_bind (still_fips _) fun _ => still_bind (still_fips _) fun _ => still_pure _
theorem still_picks (c pad) : Still (picks γ (fips : _ → Z ρ W _) c pad) :=
  still_each fun _ => still_bind (still_each fun _ => still_map _ (still_fips _)) fun _ =>
    still_bind (still_each fun _ => still_map _ (still_fips _)) fun _ => still_pure _
theorem still_masks (S lab) : Still (masks a S lab) :=
  still_bind (still_each fun _ => still_ite (still_map _ (still_call _)) (still_pure _)) fun _ => still_pure _
theorem still_share (S v X k c) : Still (share a S v X k c) :=
  still_bind (still_H _) fun _ => still_bind (still_own _) fun _ => still_ite
    (still_bind (still_H _) fun _ => still_bind (still_masks ..) fun _ => still_pure _) (still_pure _)
theorem still_shares (S v lb) (pk : Fin ρ.K → Option Pick) :
    Still (each ρ.K fun k => (pk k).elim (pure none) fun y => share a S v lb k y.c) :=
  still_each fun k => still_elim (still_pure _) fun y => still_share a S v lb k y.c
theorem still_opened (c : Session ρ W) (sd : Fin ρ.n → Seed) : Still (each ρ.n fun j =>
    if j ∈ c.S.1 then Masked.H (.commit γ.gid j (sd j)) else (pure (c.commits j, 0) : Z ρ W _)) :=
  still_each fun _ => still_ite (still_H _) (still_pure _)

def isTag : Ask (Gs ρ W) (Masked.Point ρ W) → Bool | .pair _ u => tagUse u | _ => false
open Rime.Bound (none_bind none_each none_map none_call none_elim none_steer none_digest) in
theorem untagged (room x l) : Law.Calls isTag (Share.Masked.step γ a room x l) 0 := by
  have vs (u s) : Law.Calls isTag (values γ a u s) 0 :=
    none_bind (none_call rfl) fun _ => none_bind (none_each fun _ => none_bind (none_call rfl) fun _ => none_map (none_call rfl))
      fun _ => none_bind (none_call rfl) fun _ => none_bind (none_call rfl) fun _ => trivial
  have sh (S v X k ch) : Law.Calls isTag (share a S v X k ch) 0 := by
    unfold share
    refine none_bind (none_call rfl) fun _ => none_bind (none_call rfl) fun u => ?_
    generalize accept _ _ _ _ _ _ _ = b
    cases b
    · trivial
    · exact none_bind (none_call rfl) fun _ => none_bind (none_bind (none_each fun _ =>
        calls_ite (none_map (none_call rfl)) trivial) fun _ => trivial) fun _ => trivial
  cases x with
  | offer =>
    rw [Share.Masked.step]
    exact calls_ite (none_bind (none_bind (calls_sample _) fun _ => none_call rfl) fun _ => trivial) trivial
  | commit u salt =>
    rw [Share.Masked.step]
    exact calls_ite (none_bind (calls_sample _) fun _ => none_bind (none_call rfl) fun _ => none_bind (vs ..) fun _ =>
      calls_ite trivial trivial) trivial
  | reveal u S cms sealed hds ctx M =>
    rw [Share.Masked.step]; split
    · exact calls_ite (none_bind (vs ..) fun _ => calls_ite (none_bind (none_digest (fun _ => none_call rfl) _ _) fun _ =>
        none_bind (none_call rfl) fun _ => trivial) trivial) trivial
    · trivial
  | sign u sd =>
    rw [Share.Masked.step]; split
    · exact calls_ite (none_bind (none_each fun _ => calls_ite (none_call rfl) trivial) fun _ => calls_ite
        (none_bind (none_each fun _ => none_steer (fun _ => none_call rfl) _ _ _ _ _) fun _ => calls_ite
          (none_bind (none_call rfl) fun _ => none_bind (vs ..) fun _ => none_bind
            (none_each fun _ => none_elim trivial fun _ => sh ..) fun _ => trivial) trivial) trivial) trivial
    · trivial

def signing (v : Values ρ) (c : Session ρ W) (sd : Fin ρ.n → Seed) :
    Z ρ W (Option (Fin ρ.K → Option (Vec 5 Fq)) × List (Note (Gs ρ W))) := do
  let o ← each ρ.n fun j => if j ∈ c.S.1 then Masked.H (.commit γ.gid j (sd j)) else pure (c.commits j, 0)
  if ∀ j, (o j).1 = c.commits j then do
    let pk ← picks γ fips c (∑ j, (o j).2)
    if ∃ k, (pk k).isSome then do
      let lb ← Masked.H (.challenges c.ssid fun k => (pk k).elim (List.replicate 48 0) (·.ctilde))
      let z ← each ρ.K fun k => (pk k).elim (pure none) fun y => share a c.S v lb k y.c
      pure (some z, [.answer c.ssid ((List.finRange ρ.K).filterMap fun k => (z k).bind fun _ => (pk k).map (k, ·.point))])
    else pure (none, [])
  else pure (none, [])
variable (τ : Answers ρ W)
def tagsAt (i : Fin ρ.n) (S : SignerSet (Gs ρ W)) (c : Fin ρ.n → ℕ) (lab : Dig) : Fin ρ.n → B 80 := eval τ (tags pair i S c lab)
theorem upper_sign (room) {s : Masked.Link ρ W} {u v c} (h : s.revealed u = some (v, c)) (sd t) :
    fixed τ (Masked.step γ a room (.sign u sd t) s) = .pure (
      let y := if ∀ j ∈ c.S.1.erase a.i, t j = (tagsAt τ a.i c.S (number (G := Gs ρ W)) c.ssid j).take 32 then eval τ (signing γ a v c sd)
        else (none, [])
      (y.1, { s with revealed := update s.revealed u none }, y.2)) := by
  simp only [Masked.step, h, signing, tagsAt]
  rw [fixed_eval]
  · simp only [eval_bind, apply_ite (eval τ), eval_pure]
    split_ifs <;> rfl
  · exact Still.out <| still_bind (still_opened γ c sd) fun _ => still_ite (still_bind (still_tags (still_pair (W := W)) ..) fun _ =>
      still_ite (still_bind (still_picks γ _ _) fun _ => still_ite (still_bind (still_H _) fun _ =>
        still_bind (still_shares a _ _ _ _) fun _ => still_pure _) (still_pure _)) (still_pure _)) (still_pure _)
theorem lower_sign (room) {l : Share.Masked.Link ρ W} {u z c} (h : l.other = some ((u, z), some c)) (sd) :
    fixed τ (Share.Masked.step γ a room (.sign u sd) l) = .pure ((eval τ (signing γ a (eval τ (values γ a u z)) c sd)).1,
      { l with other := none }, (eval τ (signing γ a (eval τ (values γ a u z)) c sd)).2) := by
  simp only [Share.Masked.step, h, signing, if_true]
  rw [fixed_eval]
  · simp only [eval_bind, apply_ite (eval τ), eval_pure]
    split_ifs <;> rfl
  · exact Still.out <| still_bind (still_opened γ c sd) fun _ => still_ite (still_bind (still_picks γ _ _) fun _ => still_ite
      (still_bind (still_H _) fun _ => still_bind (still_values γ a _ _) fun _ => still_bind (still_shares a _ _ _ _) fun _ =>
        still_pure _) (still_pure _)) (still_pure _)
theorem upper_sign_none (room) {s : Masked.Link ρ W} {u} (h : s.revealed u = none) (sd t) :
    fixed τ (Masked.step γ a room (.sign u sd t) s) = .pure (none, s, []) := by simp only [Masked.step, h]; rfl

def content (S : SignerSet (Gs ρ W)) (cms : Fin ρ.n → Dig) (sum : Wraps ρ) (hds : Fin ρ.n → Dig) (ctx msg : Bytes) : Session ρ W :=
  let mu := eval τ (digest fips γ.pk (format ctx msg)); ⟨S, mu, τ (.h (.session γ.gid mu S (cms ·) sum (hds ·))), cms, sum, hds⟩
theorem upper_reveal (room) {s : Masked.Link ρ W} {u v S' hds} (h : s.committed u = some (v, S', hds)) (S cms sum ctx msg) :
    fixed τ (Masked.step γ a room (.reveal u S cms sum ctx msg) s) = .pure (let c := content γ τ S cms sum hds ctx msg
      if S' = S ∧ a.i ∈ S.1 ∧ ctx.length < 256 then if cms a.i = v.commit ∧ room.bind c.ssid then
        (some (Masked.gated v.sd (tagsAt τ a.i S (number (G := Gs ρ W)) c.ssid), tagsAt τ a.i S (fun _ => number a.i) c.ssid),
          { s with committed := update s.committed u none, revealed := update s.revealed u (some (v, c)) },
          [.bind S c.ssid (format ctx msg)])
      else (none, { s with committed := update s.committed u none }, []) else (none, s, [])) := by
  simp only [Masked.step, h]
  by_cases c1 : S' = S ∧ a.i ∈ S.1 ∧ ctx.length < 256
  · rw [if_pos c1, if_pos c1, fixed_eval τ (still_ite (still_bind (still_digest ..) fun _ => still_bind (still_H _) fun _ =>
      still_ite (still_bind (still_tags (still_pair (W := W)) ..) fun _ => still_bind (still_tags (still_pair (W := W)) ..) fun _ =>
        still_pure _) (still_pure _)) (still_pure _)).out]
    simp only [eval_bind, apply_ite (eval τ), eval_pure, ite_and]; rfl
  · rw [if_neg c1, if_neg c1]; rfl
theorem lower_reveal (room) {l : Share.Masked.Link ρ W} {u z} (h : l.other = some ((u, z), none)) (S cms sum hds ctx msg)
    (c1 : a.i ∈ S.1 ∧ ctx.length < 256) :
    fixed τ (Share.Masked.step γ a room (.reveal u S cms sum hds ctx msg) l) = .pure (
      let c := content γ τ S cms sum hds ctx msg; let v := eval τ (values γ a u z)
      if cms a.i = v.commit ∧ room.bind c.ssid then
        (some v.sd, { l with other := some ((u, z), some c) }, [.bind S c.ssid (format ctx msg)])
      else (none, { l with other := none }, [])) := by
  simp only [Share.Masked.step, h, true_and]
  rw [if_pos c1, fixed_eval τ (still_bind (still_values ..) fun _ => still_ite (still_bind (still_digest ..)
    fun _ => still_bind (still_H _) fun _ => still_pure _) (still_pure _)).out]
  simp only [eval_bind, apply_ite (eval τ), eval_pure, ite_and]; rfl
theorem upper_reveal_none (room) {s : Masked.Link ρ W} {u} (h : s.committed u = none) (S cms sum ctx msg) :
    fixed τ (Masked.step γ a room (.reveal u S cms sum ctx msg) s) = .pure (none, s, []) := by simp only [Masked.step, h]; rfl

theorem upper_offer (room) (s : Masked.Link ρ W) : fixed τ (Masked.step γ a room .offer s) = if room.offer then
    (unif Seed).map fun r => (some (τ (.h (.handle r))), { s with offered := update s.offered (τ (.h (.handle r))) true }, [.offer])
    else .pure (none, s, []) := by
  simp only [Masked.step]
  split_ifs <;> rfl
theorem lower_offer (room) (l : Share.Masked.Link ρ W) : fixed τ (Share.Masked.step γ a room .offer l) = if room.offer then
    (unif Seed).map fun r => (some (τ (.h (.handle r))), { l with offer := some (τ (.h (.handle r))) }, [.offer])
    else .pure (none, l, []) := by
  simp only [Share.Masked.step]
  split_ifs <;> rfl
def padded (v : Values ρ) : Wraps ρ := fun k => (cellOf (Common.image γ.A ((v.nonce k).getD 0))).wrap + v.pad k
theorem upper_commit (room) {s : Masked.Link ρ W} {u S} {hds : Fin ρ.n → Dig} (h : s.offered u ∧ a.i ∈ S.1 ∧ hds a.i = u) (salt) :
    fixed τ (Masked.step γ a room (.commit u salt S hds) s) = if room.offer ∧ room.commit then (unif Seed).map fun r =>
      let v := eval τ (values γ a u (⟨salt, S, (hds ·)⟩, r)); let u' := τ (.h (.handle r))
      if ∀ k, (v.nonce k).isSome then (some (v.commit, padded γ v, u'),
        { s with offered := update (update s.offered u false) u' true, committed := update s.committed u (some (v, S, hds)) },
        [.offer, .commit])
      else (none, { s with offered := update s.offered u false }, [.commit])
    else .pure (none, s, []) := by
  simp only [Masked.step, h, true_and]
  split_ifs
  · refine (fixed_bind τ (sample (unif Seed)) _).trans ((congrArg (PMF.bind · _) (PMF.bind_pure _)).trans (congrArg _ (funext fun r => ?_)))
    rw [fixed_eval τ (still_bind (still_values ..) fun _ => still_ite (still_bind (still_H _) fun _ => still_pure _) (still_pure _)).out]
    simp only [eval_bind, apply_ite (eval τ), eval_pure]; rfl
  · rfl
theorem upper_commit_none (room) {s : Masked.Link ρ W} {u S} {hds : Fin ρ.n → Dig} (h : ¬ (s.offered u ∧ a.i ∈ S.1 ∧ hds a.i = u))
    (salt) : fixed τ (Masked.step γ a room (.commit u salt S hds) s) = .pure (none, s, []) := by
  simp only [Masked.step]; rw [if_neg fun e => h e.1]; rfl
theorem lower_commit (room) (l : Share.Masked.Link ρ W) (u salt) :
    fixed τ (Share.Masked.step γ a room (.commit u salt) l) = if room.offer ∧ room.commit then (unif Seed).map fun r =>
      let v := eval τ (values γ a u (salt, r)); let u' := τ (.h (.handle r))
      if ∀ k, (v.nonce k).isSome then (some (v.commit, padded γ v, u'), ⟨some u', some ((u, salt, r), none)⟩, [.offer, .commit])
      else (none, { l with offer := none }, [.commit])
    else .pure (none, l, []) := by
  simp only [Share.Masked.step]
  split_ifs
  · refine (fixed_bind τ (sample (unif Seed)) _).trans ((congrArg (PMF.bind · _) (PMF.bind_pure _)).trans (congrArg _ (funext fun r => ?_)))
    rw [fixed_eval τ (still_bind (still_H _) fun _ => still_bind (still_values ..) fun _ => still_ite (still_pure _) (still_pure _)).out]
    simp only [eval_bind, apply_ite (eval τ), eval_pure]; rfl
  · rfl
end Rime.BoundSessions.Loosen
