import Rime.Estimates.Proof.RestMask
import Rime.Estimates.Witness.Live.SignBase
open Common Rime.Estimates.Rest.Masked
noncomputable section
namespace Rime.Estimates.Live.Sign.R
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_bind fixed_pure fixed_map fixed_sample)
open Rime.Live (fine)
open Rime.Live.Sign (ev ev_bind ev_pure ev_each ev_map ev_call mem_bind mem_ev mem_unif free ev_steer)
open Rime.Estimates.Rest.Masked
open Rime.Estimates.Masked (setting)
attribute [local irreducible] keyCheck gaussianSample steer cells choose admissible accept
variable {ρ : Row} {W : World ρ.n}
abbrev Handler (ρ : Row) (W : World ρ.n) := (x : Ask (setting ρ W) (Rest.Masked.Point ρ W)) → x.Reply Rest.Masked.Point.Ans
variable (v : Handler ρ W) (g : Group (setting ρ W)) (a : Rest.Share (setting ρ W))
structure Calm (v : Handler ρ W) : Prop where
  fips : ∀ y, v (.f y) = fine
  nonce : ∀ lab, gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (v (.own (.nonce lab))) = some 0
  coins : ∀ lab, v (.own (.coins lab)) = 0
def val (u : Dig) (salt : Key) : Values ρ := ev v (values g a u salt)
theorem offer_mem (f : Seed) : v (.h (.handle f)) ∈ (fixed v (Rest.Masked.offer (ρ := ρ) (W := W))).support :=
  mem_bind (by rw [fixed_sample]; exact mem_unif f) (mem_ev rfl)
theorem offers (o o' f) : (some (v (.h (.handle f))), ⟨some (v (.h (.handle f))), o⟩, [.offer]) ∈
    (fixed v (step g a free .offer ⟨o', o⟩)).support := mem_bind (offer_mem v f) (mem_ev rfl)
theorem val_nonce (c : Calm v) (u salt j) : (val v g a u salt).nonce j = some 0 := by
  simp only [val, values, ev_bind, ev_pure, ev_each, ev_map, own, ev_call]; exact c.nonce _
theorem val_cm (u salt) : (val v g a u salt).commit = (v (.h (.commit g.gid a.i (val v g a u salt).sd))).1 := by
  have e : ∃ sd, (val v g a u salt).sd = sd ∧ (val v g a u salt).commit = (v (.h (.commit g.gid a.i sd))).1 := by
    simp only [val, values, ev_bind, ev_pure]; exact ⟨_, rfl, rfl⟩
  obtain ⟨sd, e, e'⟩ := e; rw [e, e']
theorem commits (c : Calm v) (u salt o f) : let x := val v g a u salt
    (some (x.commit, fun k => (encodeHigh (Common.image g.A ((x.nonce k).getD 0))).wrap + x.pad k, v (.h (.handle f))),
      ⟨some (v (.h (.handle f))), some ((u, salt), none)⟩, [.offer, .commit]) ∈
    (fixed v (step g a free (.commit u salt) ⟨some u, o⟩)).support := by
  simp only [step, free, and_self, if_true]
  refine mem_bind (mem_ev (x := val v g a u salt) rfl) ?_
  rw [if_pos fun j => by rw [val_nonce v g a c]; rfl]; exact mem_bind (offer_mem v f) (mem_ev rfl)
def content (S : SignerSet (setting ρ W)) (cms : Fin ρ.n → Dig) (sealed : Wraps ρ) (M : Bytes) : Session ρ W :=
  let mu := ev v (digest Rest.Masked.fips g.pk (format [] M)); ⟨S, mu, v (.h (.session g.gid mu S (cms ·) sealed)), cms, sealed⟩
theorem reveals (u salt o S cms sealed M) (hi : a.i ∈ S.1) (hm : cms a.i = (val v g a u salt).commit) :
    let c := content v g S cms sealed M
    (some (val v g a u salt).sd, ⟨o, some ((u, salt), some c)⟩, [.bind S c.ssid (format [] M)]) ∈
      (fixed v (step g a free (.reveal u S cms sealed [] M) ⟨o, some ((u, salt), none)⟩)).support := by
  refine mem_ev ?_
  simp only [step]
  unfold val at hm
  rw [if_pos ⟨trivial, hi, by decide⟩, ev_bind, if_pos hm, ev_bind, ev_bind, ev_pure, if_pos (by rfl)]; rfl
def pads (c : Session ρ W) (sd : Fin ρ.n → Seed) (j : Fin ρ.n) : Dig × Wraps ρ :=
  if j ∈ c.S.1 then v (.h (.commit g.gid j (sd j))) else (c.commits j, 0)
theorem ev_pads (c : Session ρ W) (sd : Fin ρ.n → Seed) : ev v (each ρ.n fun j =>
    if j ∈ c.S.1 then Rest.Masked.H (.commit g.gid j (sd j)) else pure (c.commits j, 0)) = pads v g c sd := by
  rw [ev_each]; funext j; simp only [pads]; split <;> rfl
def picked (c : Session ρ W) (sd : Fin ρ.n → Seed) : Fin ρ.K → Option Pick :=
  ev v (picks g Rest.Masked.fips c (∑ j, (pads v g c sd j).2))
theorem picked_fine (h : Calm v) (c sd m) : ∃ x, picked v g c sd m = some ⟨x, take 48 fine, sampleInBall fine⟩ := by
  simp only [picked, picks, ev_each]; exact ev_steer v Rest.Masked.fips h.fips ..
theorem signs (h : Calm v) (hρ : Coins ρ) (m : Fin ρ.K) (u salt) (c : Session ρ W) (sd o)
    (h₁ : ∀ j, (pads v g c sd j).1 = c.commits j) (h₂ : keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (Rest.shareOf a.E a.i c.S) = true) :
    ∃ z pts, (some z, ⟨o, none⟩, [.answer c.ssid pts]) ∈
      (fixed v (step g a free (.sign u sd) ⟨o, some ((u, salt), some c)⟩)).support ∧ (z m).isSome := by
  let X : Dig := ev v (Rest.Masked.H (.challenges c.ssid fun m => (picked v g c sd m).elim (List.replicate 48 0) (·.ctilde)))
  let z := ev v (each ρ.K fun m => (picked v g c sd m).elim (pure none) fun x => share a c.S (val v g a u salt) X m x.c)
  obtain ⟨x, e⟩ := picked_fine v g h c sd m
  refine ⟨z, (List.finRange ρ.K).filterMap fun m => (z m).bind fun _ => (picked v g c sd m).map (m, ·.point), ?_, ?_⟩
  · simp only [step, if_true]
    refine mem_bind (mem_ev (ev_pads ..)) ?_
    rw [if_pos h₁]
    refine mem_bind (mem_ev (x := picked v g c sd) rfl) ?_
    rw [if_pos ⟨m, by rw [e]; rfl⟩]
    exact mem_bind (mem_ev (x := X) rfl) (mem_bind (mem_ev (x := val v g a u salt) rfl) (mem_bind (mem_ev (x := z) rfl) (mem_ev rfl)))
  · have k (lab) : (fun j : Fin 64 => v (.own (.coins lab)) (.ofNat _ j)) = 0 := by rw [h.coins]; rfl
    simp only [z, ev_each, e, Option.elim, share, ev_bind, own, ev_call, k, val_nonce v g a h, Option.getD_some,
      accept_rest hρ _ _ h₂, if_true, ev_pure, Option.isSome_some]
abbrev Moves (ρ : Row) (W : World ρ.n) := List (Move (Fin ρ.n) (Note (setting ρ W)) (Req.Rep (ρ := ρ) (W := W)))
def Held (l : Moves ρ W) (ms : List (Fin ρ.n)) (S : SignerSet (setting ρ W)) (m : Fin ρ.K) : Prop :=
  ∃ sw : Fin ρ.n → Wraps ρ, ∃ cms sd ctx M, ∀ i ∈ ms, ∃ u salt o, (∃ u' n, ⟨i, .commit u salt, some (cms i, sw i, u'), n⟩ ∈ l) ∧
    (∃ n, ⟨i, .reveal u S cms (∑ j ∈ S.1, sw j) ctx M, some (sd i), n⟩ ∈ l) ∧ (∃ n, ⟨i, .sign u sd, some o, n⟩ ∈ l) ∧ (o m).isSome
theorem session (v : Fin ρ.n → Handler ρ W) (sess : (x : Rest.Masked.Point ρ W) → x.Ans) (a : Fin ρ.n → Rest.Share (setting ρ W))
    (ms : List (Fin ρ.n)) (n : ms.Nodup) (S : SignerSet (setting ρ W)) (hρ : Coins ρ) (m : Fin ρ.K) (hs : ∀ i x, v i (.h x) = sess x)
    (c : ∀ i ∈ ms, (a i).i = i ∧ i ∈ S.1 ∧ Calm (v i) ∧ keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (Rest.shareOf (a i).E (a i).i S) = true) :
    ∃ l L, Runs (fun i x k => fixed (v i) (step g (a i) free x k)) (fun _ => ⟨none, none⟩) l L ∧ (∀ y ∈ l, y.i ∈ ms) ∧
      l.length = 4 * ms.length ∧ Held l ms S m := by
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
  have s (i) (hi : i ∈ ms) := signs (v i) g (a i) (c i hi).2.2.1 hρ m (u i) 0 (x i) sd (some (u i))
    (fun j => by simp only [pads]; split <;> simp only [hs, x, content, cms]) (c i hi).2.2.2
  choose! z pts s using s
  obtain ⟨L₄, r₄, -, -⟩ := Runs.phase (st := st) ms n L₃ _ (fun i => .sign (u i) sd) (fun i => some (z i)) _
    fun i hi => ⟨e₃ i hi ▸ (s i hi).1, by simp⟩
  refine ⟨_, L₄, r₁.append (r₂.append (r₃.append r₄)), fun y hy => ?_, by simp; omega, sw, cms, sd, [], [], fun i hi =>
    ⟨u i, 0, z i, ?_, ?_, ?_, (s i hi).2⟩⟩
  · simp only [List.mem_append, List.mem_map] at hy
    rcases hy with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> exact hi
  · rw [cm i hi]; exact ⟨_, _, List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨i, hi, rfl⟩))⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨i, hi, rfl⟩)))⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.2 ⟨i, hi, rfl⟩)))⟩
end Rime.Estimates.Live.Sign.R
