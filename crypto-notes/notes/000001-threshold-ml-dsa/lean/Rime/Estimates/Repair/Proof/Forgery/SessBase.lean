import Rime.Estimates.Repair.Model.Forgery
import Rime.Proof.Game.SessKeep
open Common Common.Hop Rime.Estimates.Masked Rime.Model
noncomputable section
namespace Rime.Estimates.Repair.Model.Sess
open Classical Finset Shared.Games Shared.GamesRime Common
open Rime.Estimates.Masked
open Function (update)
open scoped ENNReal
export Rime.Model.Sess (fixed_via Still still_pure still_call still_bind still_map still_each still_ite still_elim mean_bind mean_pure mean_map avg_dead)
variable {ρ : Row} {W : World ρ.n}

abbrev Answers (ρ : Row) (W : World ρ.n) := (x : Ask (setting ρ W) (Masked.Point ρ W)) → Ask.Reply Masked.Point.Ans x
theorem still_answer (a : Held (setting ρ W)) (x) : NoDraw (a.answer (T := signer ρ W) x) := by
  cases x <;> first | exact noDraw_call _ | exact noDraw_pure _

variable (g : Group (setting ρ W)) (a : Share (setting ρ W))
theorem still_H (x : Masked.Point ρ W) : Still (Masked.H x) := still_call _
theorem still_own (u : Use) : Still (own u : Z ρ W _) := still_call _
theorem still_fips (y : Bytes) : Still (fips y : Z ρ W _) := still_call _
theorem still_values (u salt) : Still (values g a u salt) :=
  still_bind (still_H _) fun _ => still_bind (still_each fun _ => still_bind (still_H _) fun _ => still_map _ (still_own _))
    fun _ => still_bind (still_own _) fun _ => still_bind (still_H _) fun _ => still_pure _
theorem still_digest (k msg) : Still (digest (fips : _ → Z ρ W _) k msg) :=
  still_bind (still_fips _) fun _ => still_bind (still_fips _) fun _ => still_pure _
theorem still_picks (c : Session ρ W) (pad) : Still (picks g.toGroup (fips : _ → Z ρ W _) c pad) :=
  still_each fun _ => still_bind (still_each fun _ => still_map _ (still_fips _)) fun _ =>
    still_bind (still_each fun _ => still_map _ (still_fips _)) fun _ => still_pure _
theorem still_masks (S lab) : Still (masks a S lab) :=
  still_bind (still_each fun _ => still_ite (still_map _ (still_call _)) (still_pure _)) fun _ => still_pure _
theorem still_share (S v X k c) : Still (share a S v X k c) :=
  still_bind (still_H _) fun _ => still_bind (still_masks ..) fun _ => still_pure _
theorem still_flag (R v X k c) : Still (flag (W := W) R v X k c) :=
  still_bind (still_H _) fun _ => still_bind (still_own _) fun _ => still_pure _
theorem still_noise (sid : Dig) (i) : Still (noise (.estimate sid) id i : Z ρ W _) :=
  still_bind (still_call _) fun _ => still_each fun _ => still_ite (still_call _) (still_ite (still_call _) (still_pure _))
theorem still_flags (R v lb) (pk : Fin ρ.K → Option Pick) :
    Still (each ρ.K fun k => (pk k).elim (pure false) fun y => flag (W := W) R v lb k y.c) :=
  still_each fun k => still_elim (still_pure _) fun y => still_flag R v lb k y.c
theorem still_opened (c : Session ρ W) (sd : Fin ρ.n → Seed) : Still (each ρ.n fun j =>
    if j ∈ c.S.1 then Masked.H (.commit g.gid j (sd j)) else (pure (c.commits j, 0) : Z ρ W _)) :=
  still_each fun _ => still_ite (still_H _) (still_pure _)

def responses (v : Values ρ) (f : Flagged ρ W) (want : Fin ρ.K → Bool) : Z ρ W (Fin ρ.K → Option (Vec 5 Fq)) :=
  each ρ.K fun k => ((f.c k).filter fun _ => want k).elim (pure none) fun c => some <$> share a f.S v f.X k c
theorem still_responses (v f want) : Still (responses a v f want) :=
  still_each fun _ => still_elim (still_pure _) fun _ => still_map _ (still_share ..)
variable (γ : Answers ρ W)
theorem upper_answer {s : Store ρ W} {hd v f} (h : s.flagged hd = some (v, f)) (want) :
    fixed γ (session g a (.answer hd want) s) = .pure (if #{k | want k} ≤ 4 then some (eval γ (responses a v f want)) else none,
      { s with flagged := update s.flagged hd none }, []) := by
  simp only [session, h]
  split_ifs
  · exact (fixed_eval γ (still_bind (still_responses a v f want) fun _ => still_pure _).out).trans (by rw [eval_bind]; rfl)
  · rfl
theorem lower_answer (room) {l : Link ρ W} {hd salt f} (h : l.other = some ((hd, salt), .flagged f)) (want) :
    fixed γ (Masked.step g a room (.answer hd want) l) = .pure (if #{k | want k} ≤ 4 then
      (some (eval γ (responses a (eval γ (values g a hd salt)) f want)), { l with other := none }, []) else (none, l, [])) := by
  simp only [Masked.step, h, true_and]
  split_ifs
  · exact (fixed_eval γ (still_bind (still_values g a hd salt) fun v => still_bind (still_responses a v f want) fun _ =>
      still_pure _).out).trans (by rw [eval_bind, eval_bind]; rfl)
  · rfl
theorem upper_answer_none {s : Store ρ W} {hd} (h : s.flagged hd = none) (want) :
    fixed γ (session g a (.answer hd want) s) = .pure (none, s, []) := by simp only [session, h]; rfl

def signing (v : Values ρ) (c : Session ρ W) (sd : Fin ρ.n → Seed) :
    Z ρ W (Option ((Fin ρ.K → Bool) × Flagged ρ W × List (Note (setting ρ W)))) := do
  let o ← each ρ.n fun j => if j ∈ c.S.1 then Masked.H (.commit g.gid j (sd j)) else pure (c.commits j, 0)
  if ∀ j, (o j).1 = c.commits j then do
    let pk ← picks g fips c (∑ j, (o j).2)
    if ∃ k, (pk k).isSome then do
      let lb ← Masked.H (.challenges c.ssid fun k => (pk k).elim (List.replicate 48 0) (·.ctilde))
      let R := rest a.i a.E (← noise (.estimate g.sid) id a.i) c.S
      let b ← each ρ.K fun k => (pk k).elim (pure false) fun y => flag R v lb k y.c
      let q (k : Fin ρ.K) := (pk k).filter fun _ => b k
      pure (some (b, ⟨c.S, lb, fun k => (q k).map (·.c)⟩,
        [.answer c.ssid ((List.finRange ρ.K).filterMap fun k => (q k).map (k, ·.point))]))
    else pure none
  else pure none
theorem upper_sign {s : Store ρ W} {hd v c} (h : s.revealed hd = some (v, c)) (sd) : fixed γ (session g a (.sign hd sd) s) =
    .pure ((eval γ (signing g a v c sd)).elim (none, { s with revealed := update s.revealed hd none }, []) fun y =>
      (some y.1, { s with revealed := update s.revealed hd none, flagged := update s.flagged hd (some (v, y.2.1)) }, y.2.2)) := by
  simp only [session, h, signing]
  rw [fixed_eval]
  · simp only [eval_bind, apply_ite (eval γ), eval_pure]
    split_ifs <;> rfl
  · exact Sess.Still.out <| still_bind (still_opened g c sd) fun _ => still_ite (still_bind (still_picks g _ _) fun _ => still_ite
      (still_bind (still_H _) fun _ => still_bind (still_noise _ _) fun _ => still_bind (still_flags _ _ _ _) fun _ =>
        still_pure _) (still_pure _)) (still_pure _)
theorem lower_sign (room) {l : Link ρ W} {hd salt c} (h : l.other = some ((hd, salt), .revealed c)) (sd) :
    fixed γ (Masked.step g a room (.sign hd sd) l) =
    .pure ((eval γ (signing g a (eval γ (values g a hd salt)) c sd)).elim (none, { l with other := none }, []) fun y =>
      (some y.1, { l with other := some ((hd, salt), .flagged y.2.1) }, y.2.2)) := by
  simp only [Masked.step, h, signing, if_true]
  rw [fixed_eval]
  · simp only [eval_bind, apply_ite (eval γ), eval_pure]
    split_ifs <;> rfl
  · exact Sess.Still.out <| still_bind (still_opened g c sd) fun _ => still_ite (still_bind (still_picks g _ _) fun _ => still_ite
      (still_bind (still_H _) fun _ => still_bind (still_values g a _ _) fun _ => still_bind (still_noise _ _) fun _ =>
        still_bind (still_flags _ _ _ _) fun _ => still_pure _) (still_pure _)) (still_pure _)
theorem upper_sign_none {s : Store ρ W} {hd} (h : s.revealed hd = none) (sd) :
    fixed γ (session g a (.sign hd sd) s) = .pure (none, s, []) := by simp only [session, h]; rfl

def content (S : SignerSet (setting ρ W)) (cms : Fin ρ.n → Dig) (sum : Wraps ρ) (ctx msg : Bytes) : Session ρ W :=
  let mu := eval γ (digest fips g.pk (format ctx msg)); ⟨S, mu, γ (.h (.session g.gid mu S (cms ·) sum)), cms, sum⟩
theorem upper_reveal {s : Store ρ W} {hd v} (h : s.committed hd = some v) (S cms sum ctx msg) :
    fixed γ (session g a (.reveal hd S cms sum ctx msg) s) = .pure (let c := content g γ S cms sum ctx msg
      if (a.i ∈ S.1 ∧ ctx.length < 256) ∧ cms a.i = v.commit then
        (some v.sd, { s with committed := update s.committed hd none, revealed := update s.revealed hd (some (v, c)) },
          [.bind S c.ssid (format ctx msg)])
      else (none, { s with committed := update s.committed hd none }, [])) := by
  simp only [session, h]
  split_ifs
  · rw [fixed_eval γ (still_bind (still_digest ..) fun _ => still_bind (still_H _) fun _ => still_pure _).out]
    simp only [eval_bind]; rfl
  · rfl
theorem lower_reveal (room) {l : Link ρ W} {hd salt} (h : l.other = some ((hd, salt), .committed)) (S cms sum ctx msg) :
    fixed γ (Masked.step g a room (.reveal hd S cms sum ctx msg) l) = .pure (
      let c := content g γ S cms sum ctx msg; let v := eval γ (values g a hd salt)
      if a.i ∈ S.1 ∧ ctx.length < 256 then if cms a.i = v.commit ∧ room.bind c.ssid then
        (some v.sd, { l with other := some ((hd, salt), .revealed c) }, [.bind S c.ssid (format ctx msg)])
      else (none, { l with other := none }, []) else (none, l, [])) := by
  simp only [Masked.step, h, true_and]
  by_cases c1 : a.i ∈ S.1 ∧ ctx.length < 256
  · rw [if_pos c1, if_pos c1, fixed_eval γ (still_bind (still_values ..) fun _ => still_ite (still_bind (still_digest ..)
      fun _ => still_bind (still_H _) fun _ => still_pure _) (still_pure _)).out]
    simp only [eval_bind, apply_ite (eval γ), eval_pure, ite_and]; rfl
  · rw [if_neg c1, if_neg c1]; rfl
theorem upper_reveal_none {s : Store ρ W} {hd} (h : s.committed hd = none) (S cms sum ctx msg) :
    fixed γ (session g a (.reveal hd S cms sum ctx msg) s) = .pure (none, s, []) := by simp only [session, h]; rfl

def handle : PMF Dig := (unif Seed).map fun r => γ (.h (.handle r))
theorem fixed_offer {α : Type} (f : Dig → α) : fixed γ (Masked.offer >>= fun u => (pure (f u) : Z ρ W α)) = (handle γ).map f := by
  rw [handle, PMF.map_comp]; rfl
theorem upper_offer (s : Store ρ W) : fixed γ (session g a .offer s) =
    (handle γ).map fun hd => (some hd, { s with offered := update s.offered hd true }, [.offer]) := fixed_offer γ _
theorem lower_offer (room) (l : Link ρ W) : fixed γ (Masked.step g a room .offer l) = if room.offer then
    (handle γ).map fun hd => (some hd, { l with offer := hd }, [.offer]) else .pure (none, l, []) := by
  simp only [Masked.step]
  split_ifs
  exacts [fixed_offer γ _, rfl]
def wraps (v : Values ρ) : Wraps ρ := fun k => (encodeHigh (Common.image g.A ((v.nonce k).getD 0))).wrap + v.pad k
theorem upper_commit {s : Store ρ W} {hd} (h : s.offered hd) (salt) : fixed γ (session g a (.commit hd salt) s) =
    let v := eval γ (values g a hd salt)
    if ∀ k, (v.nonce k).isSome then (handle γ).map fun hd' => (some (v.commit, wraps g v, hd'),
      { s with offered := update (update s.offered hd false) hd' true, committed := update s.committed hd v }, [.offer, .commit])
    else .pure (none, { s with offered := update s.offered hd false }, [.commit]) := by
  simp only [session, if_pos h]
  rw [fixed_bind, fixed_eval γ (still_values ..).out, PMF.pure_bind]
  split_ifs
  exacts [fixed_offer γ _, rfl]
theorem upper_commit_none {s : Store ρ W} {hd} (h : ¬ s.offered hd) (salt) :
    fixed γ (session g a (.commit hd salt) s) = .pure (none, s, []) := by simp only [session, if_neg h]; rfl
theorem lower_commit {room : Room} {l : Link ρ W} {hd} (h : l.offer = some hd ∧ room.offer ∧ room.commit) (salt) :
    fixed γ (Masked.step g a room (.commit hd salt) l) = let v := eval γ (values g a hd salt)
    if ∀ k, (v.nonce k).isSome then (handle γ).map fun u =>
      (some (v.commit, wraps g v, u), ⟨u, some ((hd, salt), .committed)⟩, [.offer, .commit])
    else .pure (none, { l with offer := none }, [.commit]) := by
  simp only [Masked.step, if_pos h]
  rw [fixed_bind, fixed_eval γ (still_values ..).out, PMF.pure_bind]
  split_ifs
  exacts [fixed_offer γ _, rfl]
end Rime.Estimates.Repair.Model.Sess
