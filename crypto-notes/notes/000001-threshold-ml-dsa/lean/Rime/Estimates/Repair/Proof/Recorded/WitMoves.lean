import Rime.Estimates.Proof.Recorded.WitMoves
import Rime.Estimates.Repair.Witness.Live.SignWhole
open Common Rime.Estimates.Live.Sign.M
noncomputable section
namespace Rime.Estimates.Repair.Recorded
open Rime.Estimates.Recorded
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_map)
open Rime.Live (Goes fine)
open Rime.Live.Sign (ev ev_bind ev_pure ev_each ev_call mem_bind mem_ev free fixed_via ev_digest)
open Rime.Estimates.Masked
open Rime.Estimates.Repair.Masked (step signer)
open Rime.Estimates.Live.Sign (Coins accept_rest Runs Steps Move)
open Rime.Estimates.Repair.Live.Sign Rime.Estimates.Repair.Live.Sign.M
attribute [local irreducible] keyCheck gaussianSample steer cells choose admissible accept fine Masked.ready Masked.rest
variable {ρ : Row} {W : World ρ.n}
theorem signs_points (v : Handler ρ W) (g : Group (setting ρ W)) (a : Share (setting ρ W)) (h : Calm v) (hρ : Coins ρ)
    (hK : 0 < ρ.K) (u salt) (c : Session ρ W) (sd o) (h₁ : ∀ j, (pads v g c sd j).1 = c.commits j)
    (h₂ : keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (restOf v g a c.S) = true) :
    ∃ k pts, (some fun _ => true, k, [.answer c.ssid pts]) ∈
      (fixed v (step g a free (.sign u sd) ⟨o, some ((u, salt), .revealed c)⟩)).support ∧ ∀ m : Fin ρ.K, ∃ x, (m.val, x) ∈ pts := by
  let X : Dig := ev v (Masked.H (.challenges c.ssid fun m => (picked v g c sd m).elim (List.replicate 48 0) (·.ctilde)))
  have f : ev v (each ρ.K fun m => (picked v g c sd m).elim (pure false) fun x =>
      flag (restOf v g a c.S) (M.val v g a u salt) X m x.c) = fun _ => true := by
    rw [ev_each]; funext m
    obtain ⟨x, e⟩ := picked_fine v g h c sd m
    simp only [e, Option.elim, flag, ev_bind, ev_pure, own, ev_call, h.coins, val_nonce v g a h, Option.getD_some]
    exact accept_rest hρ _ _ h₂
  refine ⟨⟨o, some ((u, salt), .flagged ⟨c.S, X, fun m => ((picked v g c sd m).filter fun _ => true).map (·.c)⟩)⟩,
    (List.finRange ρ.K).filterMap fun m => ((picked v g c sd m).filter fun _ => true).map (m, ·.point), ?_, fun m => ?_⟩
  · simp only [step, if_true]
    refine mem_bind (mem_ev (ev_pads ..)) ?_
    rw [if_pos h₁]
    refine mem_bind (mem_ev (x := picked v g c sd) rfl) ?_
    rw [if_pos ⟨⟨0, hK⟩, by obtain ⟨x, e⟩ := picked_fine v g h c sd ⟨0, hK⟩; rw [e]; rfl⟩]
    exact mem_bind (mem_ev (x := X) rfl) (mem_bind (mem_ev (x := M.val v g a u salt) rfl) (mem_bind (mem_ev rfl)
      (mem_bind (mem_ev f) (mem_ev (ev_pure ..)))))
  · obtain ⟨x, e⟩ := picked_fine v g h c sd m
    exact ⟨x, List.mem_filterMap.2 ⟨m, List.mem_finRange m, by rw [e]; rfl⟩⟩
export Rime.Estimates.Recorded (Short short_of)
theorem short (g : Group (setting ρ W)) (v : Fin ρ.n → Handler ρ W) (sess : (x : Masked.Point ρ W) → x.Ans)
    (a : Fin ρ.n → Share (setting ρ W)) (ms : List (Fin ρ.n)) (n : ms.Nodup) (S : SignerSet (setting ρ W)) (hρ : Coins ρ)
    (hK : 0 < ρ.K) (hs : ∀ i x, v i (.h x) = sess x)
    (c : ∀ i ∈ ms, (a i).i = i ∧ i ∈ S.1 ∧ Calm (v i) ∧ keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (restOf (v i) g (a i) S) = true)
    {j} (hj : j ∈ ms) : ∃ l L u sd cms sealed ct pts k,
      Runs (fun i x k => fixed (v i) (step g (a i) free x k)) (fun _ => ⟨none, none⟩) l L ∧ Short l ms S j u sd cms sealed ct pts ∧
      (some fun _ => true, k, [.answer ct (pts j)]) ∈ (fixed (v j) (step g (a j) free (.sign (u j) sd) (L j))).support := by
  let st : Steps _ _ _ Req.Rep := fun i x k => fixed (v i) (step g (a i) free x k)
  let u (i) : Dig := v i (.h (.handle 0))
  let sd (i) : Seed := (M.val (v i) g (a i) (u i) 0).sd
  let cms (i) : Dig := (sess (.commit g.gid i (sd i))).1
  let sw (i) : Wraps ρ := fun k => (encodeHigh (Common.image g.A (((M.val (v i) g (a i) (u i) 0).nonce k).getD 0))).wrap +
    (M.val (v i) g (a i) (u i) 0).pad k
  let x (i) := content (v i) g S cms (∑ j ∈ S.1, sw j) []
  let ct : Dig := sess (.session g.gid (take 64 fine) S (cms ·) (∑ j ∈ S.1, sw j))
  have same (i) (hi : i ∈ ms) : (x i).ssid = ct := (hs i _).trans (congrArg (fun mu => (sess (.session g.gid mu S (cms ·) (∑ j ∈ S.1, sw j)) : Dig))
    (ev_digest (v i) Masked.fips (c i hi).2.2.1.fips g.pk (format [] [])))
  obtain ⟨L₁, r₁, e₁, -⟩ := Live.Sign.Runs.phase (st := st) ms n (fun _ => ⟨none, none⟩) _ (fun _ => .offer) _ _
    fun i _ => ⟨offers (v i) g (a i) none none 0, by simp⟩
  obtain ⟨L₂, r₂, e₂, -⟩ := Live.Sign.Runs.phase (st := st) ms n L₁ _ (fun i => .commit (u i) 0) _ _
    fun i hi => ⟨e₁ i hi ▸ commits (v i) g (a i) (c i hi).2.2.1 (u i) 0 none 0, by simp⟩
  obtain ⟨L₃, r₃, e₃, -⟩ := Live.Sign.Runs.phase (st := st) ms n L₂ _ (fun i => .reveal (u i) S cms (∑ j ∈ S.1, sw j) [] [])
    (fun i => some (sd i)) (fun _ => [.bind S ct (format [] [])])
    fun i hi => ⟨by
      rw [e₂ i hi, ← same i hi]
      exact reveals (v i) g (a i) (u i) 0 _ S cms (∑ j ∈ S.1, sw j) [] ((c i hi).1.symm ▸ (c i hi).2.1)
        (by rw [val_cm, hs, (c i hi).1]), by simp⟩
  have s (i) (hi : i ∈ ms) := signs_points (v i) g (a i) (c i hi).2.2.1 hρ hK (u i) 0 (x i) sd (some (u i))
    (fun j => by simp only [M.pads]; split <;> simp only [hs, x, content, cms]) (c i hi).2.2.2
  have : Nonempty (Link ρ W) := ⟨⟨none, none⟩⟩
  choose! k pts s t using s
  have sub {i} (hi : i ∈ ms.erase j) : i ≠ j ∧ i ∈ ms := n.mem_erase_iff.1 hi
  obtain ⟨L₄, r₄, -, e₄⟩ := Live.Sign.Runs.phase (st := st) (ms.erase j) (n.erase j) L₃ k (fun i => .sign (u i) sd)
    (fun _ => some fun _ => true) (fun i => [.answer ct (pts i)])
    fun i hi => ⟨by rw [e₃ i (sub hi).2, ← same i (sub hi).2]; exact s i (sub hi).2, by simp⟩
  exact ⟨_, L₄, u, sd, cms, ∑ j ∈ S.1, sw j, ct, pts, k j, r₁.append (r₂.append (r₃.append r₄)), short_of n _ _ t,
    by rw [e₄ j n.not_mem_erase, e₃ j hj, ← same j hj]; exact s j hj⟩
variable [Caps]
theorem goes_logged (tb : (z : Ora (Masked.signer ρ W)) → z.Ans) (w : Live.Sign.Wide W) {g : Group (setting ρ W)}
    (a : Fin ρ.n → Held (setting ρ W)) (ix : Fin ρ.n → ℕ) (ok : Fin ρ.n → Prop) (inj : ∀ i j, ok i → ok j → ix i = ix j → i = j) {L l L'}
    (h : Runs (fun i x k => fixed (handOf tb (a i)) (step g (a i).toShare free x k)) L l L') (hi : ∀ m ∈ l, ok m.i)
    (s : State (Masked.signer ρ W)) (hs : ∀ i, ok i → s.signers[ix i]? = some (g, a i)) (hl : ∀ i, ok i → s.links (ix i, 0) = L i)
    (hn : s.log.length + 2 * l.length < 99) : ∃ s', Goes tb answer s (l.map (request ix)) s' ∧ s'.description = s.description ∧
      ∀ e, e ∈ s'.log ↔ e ∈ s.log ∨ ∃ m ∈ l, ∃ n ∈ m.n, e = (g.gid, (a m.i).i, n) := by
  induction h generalizing s with
  | nil L => exact ⟨s, .nil _, rfl, by simp⟩
  | @cons L L' l i x r k n p h₂ _ ih =>
    have oi := hi _ List.mem_cons_self
    rw [List.length_cons] at hn
    obtain ⟨s', go, e, log⟩ := ih (fun m hm => hi m (List.mem_cons_of_mem _ hm))
      { s with links := update s.links (ix i, 0) k, log := n.map (g.gid, (a i).i, ·) ++ s.log } hs (fun j hj => by
        by_cases e : j = i
        · simp [e]
        · have : ix j ≠ ix i := fun t => e (inj j i hj oi t)
          simp [e, this, hl j hj]) (by simp only [List.length_append, List.length_map]; omega)
    refine ⟨s', .cons ?_ go, e, fun e => ?_⟩
    · have e := Live.Sign.Wide.room (G := setting ρ W) w s.log g.gid (by omega)
      dsimp only; rw [answer.eq_def]
      simp only [hs i oi, hl i oi, e, fixed_map, fixed_via tb (handOf_answer tb (a i))]
      exact (PMF.mem_support_map_iff _ _ _).2 ⟨(r, k, n), p, rfl⟩
    · simp only [log, List.mem_append, List.mem_map, List.mem_cons, exists_eq_or_imp, eq_comm (a := e)]
      exact or_assoc.trans or_left_comm
end Rime.Estimates.Repair.Recorded
