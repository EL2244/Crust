import Rime.Estimates.Repair.Model.Signing
import Rime.Estimates.Witness.Live.SignMask
open Common
noncomputable section
namespace Rime.Estimates.Repair.Live.Sign.M
open Rime.Estimates.Live Rime.Estimates.Live.Sign Rime.Estimates.Live.Sign.M
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_bind fixed_pure fixed_map fixed_sample)
open Rime.Live (fine)
open Rime.Live.Sign (ev ev_bind ev_pure ev_each ev_map ev_call mem_bind mem_ev mem_unif free ev_steer)
open Rime.Estimates.Masked
open Rime.Estimates.Repair.Masked (step signer)
attribute [local irreducible] keyCheck gaussianSample steer cells choose admissible accept
variable {ρ : Row} {W : World ρ.n}
export Rime.Estimates.Live.Sign.M (Handler)
variable (v : Handler ρ W) (g : Group (setting ρ W)) (a : Share (setting ρ W))
export Rime.Estimates.Live.Sign.M (Calm val offer_mem)
def restOf (S : SignerSet (setting ρ W)) : Pair := rest a.i a.E (ev v (noise (Point.estimate g.sid) id a.i)) S
theorem offers (o o' f) : (some (v (.h (.handle f))), ⟨some (v (.h (.handle f))), o⟩, [.offer]) ∈
    (fixed v (step g a free .offer ⟨o', o⟩)).support := mem_bind (offer_mem v f) (mem_ev rfl)
export Rime.Estimates.Live.Sign.M (val_nonce val_cm)
theorem commits (c : Calm v) (u salt o f) : let x := val v g a u salt
    (some (x.commit, fun k => (encodeHigh (Common.image g.A ((x.nonce k).getD 0))).wrap + x.pad k, v (.h (.handle f))),
      ⟨some (v (.h (.handle f))), some ((u, salt), .committed)⟩, [.offer, .commit]) ∈
    (fixed v (step g a free (.commit u salt) ⟨some u, o⟩)).support := by
  simp only [step, free, and_self, if_true]
  refine mem_bind (mem_ev (x := val v g a u salt) rfl) ?_
  rw [if_pos fun j => by rw [val_nonce v g a c]; rfl]; exact mem_bind (offer_mem v f) (mem_ev rfl)
export Rime.Estimates.Live.Sign.M (content)
theorem reveals (u salt o S cms sealed M) (hi : a.i ∈ S.1) (hm : cms a.i = (val v g a u salt).commit) :
    let c := content v g S cms sealed M
    (some (val v g a u salt).sd, ⟨o, some ((u, salt), .revealed c)⟩, [.bind S c.ssid (format [] M)]) ∈
      (fixed v (step g a free (.reveal u S cms sealed [] M) ⟨o, some ((u, salt), .committed)⟩)).support := by
  refine mem_ev ?_
  simp only [step]
  unfold val at hm
  rw [if_pos ⟨trivial, hi, by decide⟩, ev_bind, if_pos hm, ev_bind, ev_bind, ev_pure, if_pos (by rfl)]; rfl
export Rime.Estimates.Live.Sign.M (pads ev_pads picked picked_fine)
theorem signs (h : Calm v) (hρ : Coins ρ) (hK : 0 < ρ.K) (u salt) (c : Session ρ W) (sd o)
    (h₁ : ∀ j, (pads v g c sd j).1 = c.commits j) (h₂ : keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (restOf v g a c.S) = true) :
    ∃ X pts, (some fun _ => true, ⟨o, some ((u, salt), .flagged ⟨c.S, X, fun _ => some (sampleInBall fine)⟩)⟩, [.answer c.ssid pts]) ∈
      (fixed v (step g a free (.sign u sd) ⟨o, some ((u, salt), .revealed c)⟩)).support := by
  let X : Dig := ev v (Masked.H (.challenges c.ssid fun m => (picked v g c sd m).elim (List.replicate 48 0) (·.ctilde)))
  have f : ev v (each ρ.K fun m => (picked v g c sd m).elim (pure false) fun x =>
      flag (restOf v g a c.S) (val v g a u salt) X m x.c) = fun _ => true := by
    rw [ev_each]; funext m
    obtain ⟨x, e⟩ := picked_fine v g h c sd m
    simp only [e, Option.elim, flag, ev_bind, ev_pure, own, ev_call, h.coins, val_nonce v g a h, Option.getD_some]
    exact accept_rest hρ _ _ h₂
  have q : (fun m => ((picked v g c sd m).filter fun _ => true).map (·.c)) = fun _ => some (sampleInBall fine) := by
    funext m; obtain ⟨x, e⟩ := picked_fine v g h c sd m; simp only [e, Option.filter, if_true, Option.map_some]
  refine ⟨X, (List.finRange ρ.K).filterMap fun m => ((picked v g c sd m).filter fun _ => true).map (m, ·.point), ?_⟩
  · simp only [step, if_true]
    refine mem_bind (mem_ev (ev_pads ..)) ?_
    rw [if_pos h₁]
    refine mem_bind (mem_ev (x := picked v g c sd) rfl) ?_
    rw [if_pos ⟨⟨0, hK⟩, by obtain ⟨x, e⟩ := picked_fine v g h c sd ⟨0, hK⟩; rw [e]; rfl⟩]
    refine mem_bind (mem_ev (x := X) rfl) (mem_bind (mem_ev (x := val v g a u salt) rfl) (mem_bind (mem_ev rfl)
      (mem_bind (mem_ev f) (mem_ev ?_))))
    rw [ev_pure, q]
theorem answers (u salt o S X c) (m : Fin ρ.K) : ∃ z, (some z, ⟨o, none⟩, []) ∈ (fixed v (step g a free (.answer u fun k => decide (k = m))
    ⟨o, some ((u, salt), .flagged ⟨S, X, fun _ => some c⟩)⟩)).support ∧ (z m).isSome := by
  refine ⟨ev v (each ρ.K fun k => ((some c).filter fun _ => decide (k = m)).elim (pure none) fun c =>
    some <$> share a S (val v g a u salt) X k c), ?_, ?_⟩
  · simp only [step]
    rw [if_pos ⟨trivial, (card_le_card (t := {m}) fun k hk => by simpa using hk).trans (by simp)⟩]
    exact mem_bind (mem_ev rfl) (mem_bind (mem_ev rfl) (mem_ev rfl))
  · simp [ev_each, Option.filter]
export Rime.Estimates.Live.Sign.M (Moves Held)
theorem session (v : Fin ρ.n → Handler ρ W) (sess : (x : Masked.Point ρ W) → x.Ans) (a : Fin ρ.n → Share (setting ρ W))
    (ms : List (Fin ρ.n)) (n : ms.Nodup) (S : SignerSet (setting ρ W)) (hρ : Coins ρ) (m : Fin ρ.K) (hs : ∀ i x, v i (.h x) = sess x)
    (c : ∀ i ∈ ms, (a i).i = i ∧ i ∈ S.1 ∧ Calm (v i) ∧ keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (restOf (v i) g (a i) S) = true) :
    ∃ l L, Runs (fun i x k => fixed (v i) (step g (a i) free x k)) (fun _ => ⟨none, none⟩) l L ∧ (∀ y ∈ l, y.i ∈ ms) ∧
      l.length = 5 * ms.length ∧ Held l ms S m := by
  let st : Steps _ _ _ Req.Rep := fun i x k => fixed (v i) (step g (a i) free x k)
  let u (i) : Dig := v i (.h (.handle 0))
  let sd (i) : Seed := (val (v i) g (a i) (u i) 0).sd
  let cms (i) : Dig := (sess (.commit g.gid i (sd i))).1
  let sw (i) : Wraps ρ := fun k => (encodeHigh (Common.image g.A (((val (v i) g (a i) (u i) 0).nonce k).getD 0))).wrap +
    (val (v i) g (a i) (u i) 0).pad k
  have cm (i) (hi : i ∈ ms) : cms i = (val (v i) g (a i) (u i) 0).commit := by rw [val_cm, hs, (c i hi).1]
  let x (i) := content (v i) g S cms (∑ j ∈ S.1, sw j) []
  obtain ⟨L₁, r₁, e₁, -⟩ := Runs.phase (st := st) ms n (fun _ => ⟨none, none⟩) _ (fun _ => .offer) _ _
    fun i _ => ⟨offers (v i) g (a i) none none 0, by simp⟩
  obtain ⟨L₂, r₂, e₂, -⟩ := Runs.phase (st := st) ms n L₁ _ (fun i => .commit (u i) 0) _ _
    fun i hi => ⟨e₁ i hi ▸ commits (v i) g (a i) (c i hi).2.2.1 (u i) 0 none 0, by simp⟩
  obtain ⟨L₃, r₃, e₃, -⟩ := Runs.phase (st := st) ms n L₂ _ (fun i => .reveal (u i) S cms (∑ j ∈ S.1, sw j) [] []) _ _
    fun i hi => ⟨e₂ i hi ▸ reveals (v i) g (a i) (u i) 0 _ S cms (∑ j ∈ S.1, sw j) [] ((c i hi).1.symm ▸ (c i hi).2.1)
      (by rw [val_cm, hs, (c i hi).1]), by simp⟩
  have s (i) (hi : i ∈ ms) := signs (v i) g (a i) (c i hi).2.2.1 hρ m.pos (u i) 0 (x i) sd (some (u i))
    (fun j => by simp only [pads]; split <;> simp only [hs, x, content, cms]) (c i hi).2.2.2
  choose! X pts s using s
  obtain ⟨L₄, r₄, e₄, -⟩ := Runs.phase (st := st) ms n L₃ _ (fun i => .sign (u i) sd) (fun _ => some fun _ => true) _
    fun i hi => ⟨e₃ i hi ▸ s i hi, by simp⟩
  choose z t t' using fun i => answers (v i) g (a i) (u i) 0 (some (u i)) S (X i) (sampleInBall fine) m
  obtain ⟨L₅, r₅, -, -⟩ := Runs.phase (st := st) ms n L₄ _ (fun i => .answer (u i) fun k => decide (k = m)) (fun i => some (z i)) _
    fun i hi => ⟨e₄ i hi ▸ t i, by simp⟩
  refine ⟨_, L₅, r₁.append (r₂.append (r₃.append (r₄.append r₅))), fun y hy => ?_, by simp; omega, sw, cms, sd, [], [], fun i hi =>
    ⟨u i, 0, fun _ => true, fun k => decide (k = m), z i, ?_, ?_, ?_, rfl, ?_, t' i⟩⟩
  · simp only [List.mem_append, List.mem_map] at hy
    rcases hy with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> exact hi
  · rw [cm i hi]; exact ⟨_, _, List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨i, hi, rfl⟩))⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨i, hi, rfl⟩)))⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.2 ⟨i, hi, rfl⟩))))⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.2 ⟨i, hi, rfl⟩))))⟩
end Rime.Estimates.Repair.Live.Sign.M
