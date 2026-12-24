import Common.Hops.Proof.LawVia
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.Mldsa87.Model.Game
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
open Common.Hop Rime.Mldsa87.MaskedForm.Masked
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Sess
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Masked
open Function (update)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n}

abbrev Answers (ρ : Row) (W : World ρ.n) := (x : Ask (setting ρ W) (Masked.Point ρ W)) → Ask.Reply Masked.Point.Ans x

theorem fixed_via {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z) → V z) {r : (z : Z') → Prog Z V (V' z)}
    (hr : ∀ z, NoDraw (r z)) (p : Prog Z' V' α) : fixed g (p.via r) = fixed (fun z => eval g (r z)) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact (fixed_bind g (r z) _).trans (by rw [fixed_eval g (hr z), PMF.pure_bind]; exact ih _)
theorem still_answer (a : Held (setting ρ W)) (x) : NoDraw (a.answer (T := signer ρ W) x) := by
  cases x <;> first | exact noDraw_call _ | exact noDraw_pure _

structure Still {Z α : Type} {V : Z → Type} (p : Prog Z V α) : Prop where (out : NoDraw p)
section
variable {Z α β : Type} {V : Z → Type}
theorem still_pure (a : α) : Still (pure a : Prog Z V α) := ⟨noDraw_pure a⟩
theorem still_call (z : Z) : Still (call z : Prog Z V _) := ⟨noDraw_call z⟩
theorem still_bind {p : Prog Z V α} {f : α → Prog Z V β} (h : Still p) (h' : ∀ a, Still (f a)) : Still (p >>= f) :=
  ⟨noDraw_bind h.out fun a => (h' a).out⟩
theorem still_map {p : Prog Z V α} (f : α → β) (h : Still p) : Still (f <$> p) := ⟨noDraw_map f h.out⟩
theorem still_each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Still (f i)) : Still (each n f) :=
  ⟨noDraw_each fun i => (h i).out⟩
theorem still_ite {c : Prop} {d : Decidable c} {p q : Prog Z V α} (hp : Still p) (hq : Still q) :
    Still (@ite _ c d p q) := by cases d <;> assumption
theorem still_elim {o : Option β} {p : Prog Z V α} {q : β → Prog Z V α} (hp : Still p)
    (hq : ∀ b, Still (q b)) : Still (o.elim p q) := by cases o; exacts [hp, hq _]
end
variable (g : Group (setting ρ W)) (a : Share (setting ρ W))
theorem still_H (x : Masked.Point ρ W) : Still (Masked.H x) := still_call _
theorem still_own (u : Use) : Still (own u : Z ρ W _) := still_call _
theorem still_fips (y : Bytes) : Still (fips y : Z ρ W _) := still_call _
theorem still_values (u salt) : Still (values g a u salt) :=
  still_bind (still_H _) fun _ => still_bind (still_each fun _ => still_bind (still_H _) fun _ => still_map _ (still_own _))
    fun _ => still_bind (still_own _) fun _ => still_bind (still_H _) fun _ => still_pure _
theorem still_digest (k msg) : Still (digest (fips : _ → Z ρ W _) k msg) :=
  still_bind (still_fips _) fun _ => still_bind (still_fips _) fun _ => still_pure _
theorem still_picks (c pad) : Still (picks g (fips : _ → Z ρ W _) c pad) :=
  still_each fun _ => still_bind (still_each fun _ => still_map _ (still_fips _)) fun _ =>
    still_bind (still_each fun _ => still_map _ (still_fips _)) fun _ => still_pure _
theorem still_masks (S lab) : Still (masks a S lab) :=
  still_bind (still_each fun _ => still_ite (still_map _ (still_call _)) (still_pure _)) fun _ => still_pure _
theorem still_share (S v X k c) : Still (share a S v X k c) :=
  still_bind (still_H _) fun _ => still_bind (still_own _) fun _ => still_ite
    (still_bind (still_H _) fun _ => still_bind (still_masks ..) fun _ => still_pure _) (still_pure _)

def signing (v : Values ρ) (c : Session ρ W) (sd : Fin ρ.n → Seed) :
    Z ρ W (Option (Fin ρ.K → Option (Vec 7 Fq)) × List (Note (setting ρ W))) := do
  let o ← each ρ.n fun j => if j ∈ c.S.1 then Masked.H (.commit g.gid j (sd j)) else pure (c.commits j, 0)
  if ∀ j, (o j).1 = c.commits j then do
    let pk ← picks g fips c (∑ j, (o j).2)
    if ∃ k, (pk k).isSome then do
      let lb ← Masked.H (.challenges c.ssid fun k => (pk k).elim (List.replicate 64 0) (·.ctilde))
      let z ← each ρ.K fun k => (pk k).elim (pure none) fun y => share a c.S v lb k y.c
      pure (some z, [.answer c.ssid ((List.finRange ρ.K).filterMap fun k => (z k).bind fun _ => (pk k).map (k, ·.point))])
    else pure (none, [])
  else pure (none, [])
theorem still_shares (S v lb) (pk : Fin ρ.K → Option Pick) :
    Still (each ρ.K fun k => (pk k).elim (pure none) fun y => share a S v lb k y.c) :=
  still_each fun k => still_elim (still_pure _) fun y => still_share a S v lb k y.c
theorem still_opened (c : Session ρ W) (sd : Fin ρ.n → Seed) : Still (each ρ.n fun j =>
    if j ∈ c.S.1 then Masked.H (.commit g.gid j (sd j)) else (pure (c.commits j, 0) : Z ρ W _)) :=
  still_each fun _ => still_ite (still_H _) (still_pure _)

variable (γ : Answers ρ W)
theorem upper_sign {s : Store ρ W} {hd v c} (h : s.revealed hd = some (v, c)) (sd) : fixed γ (session g a (.sign hd sd) s) =
    .pure ((eval γ (signing g a v c sd)).1, { s with revealed := update s.revealed hd none }, (eval γ (signing g a v c sd)).2) := by
  simp only [session, h, signing]
  rw [fixed_eval]
  · simp only [eval_bind, apply_ite (eval γ), eval_pure]
    split_ifs <;> rfl
  · exact Still.out <| still_bind (still_opened g c sd) fun _ => still_ite (still_bind (still_picks g _ _) fun _ => still_ite
      (still_bind (still_H _) fun _ => still_bind (still_shares a _ _ _ _) fun _ => still_pure _) (still_pure _)) (still_pure _)
theorem lower_sign (room) {l : Link ρ W} {hd salt c} (h : l.other = some ((hd, salt), some c)) (sd) :
    fixed γ (Masked.step g a room (.sign hd sd) l) = .pure ((eval γ (signing g a (eval γ (values g a hd salt)) c sd)).1,
      { l with other := none }, (eval γ (signing g a (eval γ (values g a hd salt)) c sd)).2) := by
  simp only [Masked.step, h, signing, if_true]
  rw [fixed_eval]
  · simp only [eval_bind, apply_ite (eval γ), eval_pure]
    split_ifs <;> rfl
  · exact Still.out <| still_bind (still_opened g c sd) fun _ => still_ite (still_bind (still_picks g _ _) fun _ => still_ite
      (still_bind (still_H _) fun _ => still_bind (still_values g a _ _) fun _ => still_bind (still_shares a _ _ _ _) fun _ =>
        still_pure _) (still_pure _)) (still_pure _)
theorem upper_sign_none {s : Store ρ W} {hd} (h : s.revealed hd = none) (sd) :
    fixed γ (session g a (.sign hd sd) s) = .pure (none, s, []) := by simp only [session, h]; rfl
theorem lower_sign_none (room) {l : Link ρ W} {hd} (h : ∀ salt c, l.other ≠ some ((hd, salt), some c)) (sd) :
    fixed γ (Masked.step g a room (.sign hd sd) l) = .pure (none, l, []) := by
  simp only [Masked.step]
  split
  · rename_i k c e
    rw [if_neg (by rintro rfl; exact h _ _ e)]; rfl
  · rfl

def content (S : SignerSet (setting ρ W)) (cms : Fin ρ.n → Dig) (sum : Wraps ρ) (ctx msg : Bytes) : Session ρ W :=
  let mu := eval γ (digest fips g.pk (format ctx msg)); ⟨S, mu, γ (.h (.session g.gid mu S (cms ·) sum)), cms, sum⟩
theorem upper_reveal {s : Store ρ W} {hd v} (h : s.committed hd = some v) (S cms sum ctx msg) :
    fixed γ (session g a (.reveal hd S cms sum ctx msg) s) = .pure (let c := content g γ S cms sum ctx msg
      if a.i ∈ S.1 ∧ ctx.length < 256 then if cms a.i = v.commit then
        (some v.sd, { s with committed := update s.committed hd none, revealed := update s.revealed hd (some (v, c)) },
          [.bind S c.ssid (format ctx msg)])
      else (none, { s with committed := update s.committed hd none }, []) else (none, s, [])) := by
  simp only [session, h]
  split_ifs
  · rw [fixed_eval γ (still_bind (still_digest ..) fun _ => still_bind (still_H _) fun _ => still_pure _).out]
    simp only [eval_bind]; rfl
  all_goals rfl
theorem lower_reveal (room) {l : Link ρ W} {hd salt} (h : l.other = some ((hd, salt), none)) (S cms sum ctx msg) :
    fixed γ (Masked.step g a room (.reveal hd S cms sum ctx msg) l) = .pure (
      let c := content g γ S cms sum ctx msg; let v := eval γ (values g a hd salt)
      if a.i ∈ S.1 ∧ ctx.length < 256 then if cms a.i = v.commit ∧ room.bind c.ssid then
        (some v.sd, { l with other := some ((hd, salt), some c) }, [.bind S c.ssid (format ctx msg)])
      else (none, { l with other := none }, []) else (none, l, [])) := by
  simp only [Masked.step, h, true_and]
  by_cases c1 : a.i ∈ S.1 ∧ ctx.length < 256
  · rw [if_pos c1, if_pos c1, fixed_eval γ (still_bind (still_values ..) fun _ => still_ite (still_bind (still_digest ..)
      fun _ => still_bind (still_H _) fun _ => still_pure _) (still_pure _)).out]
    simp only [eval_bind, apply_ite (eval γ), eval_pure, ite_and]; rfl
  · rw [if_neg c1, if_neg c1]; rfl
theorem upper_reveal_none {s : Store ρ W} {hd} (h : s.committed hd = none) (S cms sum ctx msg) :
    fixed γ (session g a (.reveal hd S cms sum ctx msg) s) = .pure (none, s, []) := by simp only [session, h]; rfl
theorem lower_reveal_none (room) {l : Link ρ W} {hd} (h : ∀ salt, l.other ≠ some ((hd, salt), none)) (S cms sum ctx msg) :
    fixed γ (Masked.step g a room (.reveal hd S cms sum ctx msg) l) = .pure (none, l, []) := by
  simp only [Masked.step]
  split
  · rename_i k e
    rw [if_neg (by rintro ⟨rfl, -⟩; exact h _ e)]; rfl
  · rfl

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
def wraps (v : Values ρ) : Wraps ρ := fun k => (cellOf (image g.A ((v.nonce k).getD 0))).wrap + v.pad k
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
    if ∀ k, (v.nonce k).isSome then (handle γ).map fun u => (some (v.commit, wraps g v, u), ⟨u, some ((hd, salt), none)⟩, [.offer, .commit])
    else .pure (none, { l with offer := none }, [.commit]) := by
  simp only [Masked.step, if_pos h]
  rw [fixed_bind, fixed_eval γ (still_values ..).out, PMF.pure_bind]
  split_ifs
  exacts [fixed_offer γ _, rfl]
end Rime.Mldsa87.MaskedForm.Model.Sess
