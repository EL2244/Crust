import Rime.Estimates.Model.Signing
import Rime.Estimates.Witness.Live.SignBase
noncomputable section
namespace Rime.Estimates.Live.Sign.M
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_bind fixed_pure fixed_map fixed_sample)
open Rime.Live (fine)
open Rime.Live.Sign (ev ev_bind ev_pure ev_each ev_map ev_call mem_bind mem_ev mem_unif free ev_steer)
open Rime.Estimates.Masked
attribute [local irreducible] keyCheck gaussianSample steer cells choose admissible accept
variable {ρ : Row} {W : World ρ.n}
abbrev Handler (ρ : Row) (W : World ρ.n) := (x : Ask (setting ρ W) (Masked.Point ρ W)) → x.Reply Masked.Point.Ans
variable (v : Handler ρ W) (g : Group (setting ρ W)) (a : Share (setting ρ W))
structure Calm (v : Handler ρ W) : Prop where
  fips : ∀ y, v (.f y) = fine
  nonce : ∀ lab, gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (v (.own (.nonce lab))) = some 0
  coins : ∀ lab, v (.own (.coins lab)) = 0
def val (u : Dig) (salt : Key) : Values ρ := ev v (values g a u salt)
theorem offer_mem (f : Seed) : v (.h (.handle f)) ∈ (fixed v (Masked.offer (ρ := ρ) (W := W))).support :=
  mem_bind (by rw [fixed_sample]; exact mem_unif f) (mem_ev rfl)
theorem val_nonce (c : Calm v) (u salt j) : (val v g a u salt).nonce j = some 0 := by
  simp only [val, values, ev_bind, ev_pure, ev_each, ev_map, own, ev_call]; exact c.nonce _
theorem val_cm (u salt) : (val v g a u salt).commit = (v (.h (.commit g.gid a.i (val v g a u salt).sd))).1 := by
  have e : ∃ sd, (val v g a u salt).sd = sd ∧ (val v g a u salt).commit = (v (.h (.commit g.gid a.i sd))).1 := by
    simp only [val, values, ev_bind, ev_pure]; exact ⟨_, rfl, rfl⟩
  obtain ⟨sd, e, e'⟩ := e; rw [e, e']
def content (S : SignerSet (setting ρ W)) (cms : Fin ρ.n → Dig) (sealed : Wraps ρ) (M : Bytes) : Session ρ W :=
  let mu := ev v (digest Masked.fips g.pk (format [] M)); ⟨S, mu, v (.h (.session g.gid mu S (cms ·) sealed)), cms, sealed⟩
def pads (c : Session ρ W) (sd : Fin ρ.n → Seed) (j : Fin ρ.n) : Dig × Wraps ρ :=
  if j ∈ c.S.1 then v (.h (.commit g.gid j (sd j))) else (c.commits j, 0)
theorem ev_pads (c : Session ρ W) (sd : Fin ρ.n → Seed) : ev v (each ρ.n fun j =>
    if j ∈ c.S.1 then Masked.H (.commit g.gid j (sd j)) else pure (c.commits j, 0)) = pads v g c sd := by
  rw [ev_each]; funext j; simp only [pads]; split <;> rfl
def picked (c : Session ρ W) (sd : Fin ρ.n → Seed) : Fin ρ.K → Option Pick := ev v (picks g Masked.fips c (∑ j, (pads v g c sd j).2))
theorem picked_fine (h : Calm v) (c sd m) : ∃ x, picked v g c sd m = some ⟨x, take 48 fine, sampleInBall fine⟩ := by
  simp only [picked, picks, ev_each]; exact ev_steer v Masked.fips h.fips ..
abbrev Moves (ρ : Row) (W : World ρ.n) := List (Move (Fin ρ.n) (Note (setting ρ W)) (Req.Rep (ρ := ρ) (W := W)))
def Held (l : Moves ρ W) (ms : List (Fin ρ.n)) (S : SignerSet (setting ρ W)) (m : Fin ρ.K) : Prop :=
  ∃ sw : Fin ρ.n → Masked.Wraps ρ, ∃ cms sd ctx M, ∀ i ∈ ms, ∃ u salt f want z, (∃ u' n, ⟨i, .commit u salt, some (cms i, sw i, u'), n⟩ ∈ l) ∧
    (∃ n, ⟨i, .reveal u S cms (∑ j ∈ S.1, sw j) ctx M, some (sd i), n⟩ ∈ l) ∧ (∃ n, ⟨i, .sign u sd, some f, n⟩ ∈ l) ∧ f m = true ∧
    (∃ n, ⟨i, .answer u want, some z, n⟩ ∈ l) ∧ (z m).isSome
end Rime.Estimates.Live.Sign.M
