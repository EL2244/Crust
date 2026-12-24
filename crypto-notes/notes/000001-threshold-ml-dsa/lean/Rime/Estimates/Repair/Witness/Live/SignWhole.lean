import Rime.Estimates.Repair.Witness.Live.SignAll
import Rime.Estimates.Repair.Witness.Live.Spec
noncomputable section
namespace Rime.Estimates.Repair.Live.Sign
open Rime.Estimates.Live Rime.Estimates.Live.Sign
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_map)
open Rime.Live (Goes onGame fine)
open Rime.Live.Sign (free fixed_via goes_lower)
open Rime.Estimates.Masked (setting)
attribute [local irreducible] keyCheck gaussianSample accept fine Masked.ready Masked.rest
variable {ρ : Row} {W : World ρ.n} (tb : (z : Ora (Masked.signer ρ W)) → z.Ans)
def handOf (a : Held (setting ρ W)) : M.Handler ρ W
  | .h x => tb (.s x) | .f y => tb (.f y) | .own u => W.prf.use a.rootKey u | .pair j u => W.prf.use (a.pairKeys j) u
theorem handOf_answer (a : Held (setting ρ W)) (x) : fixed tb (a.answer (T := Masked.signer ρ W) x) = PMF.pure (handOf tb a x) := by
  rcases x with x | y | u | ⟨j, u⟩ <;> rfl
theorem noise_handOf (a : Held (setting ρ W)) (lab i) : Rime.Live.Sign.ev (handOf tb a) (noise (Masked.Point.estimate lab) id i) =
    fun j => W.prf.use (if j = i then a.rootKey else a.pairKeys j) (.dither (tb (.s (.estimate lab)))) := by
  rw [ev_noise]; funext j; split <;> rfl
def request (ix : Fin ρ.n → ℕ) (m : Move (Fin ρ.n) (Note (setting ρ W)) (Masked.Req.Rep (ρ := ρ) (W := W))) :
    (x : Call (Masked.signer ρ W)) × x.Reply := ⟨.request (ix m.i) 0 m.x, m.r⟩
variable [Caps]
theorem goes_requests (w : Live.Sign.Wide W) {g : Group (setting ρ W)} (a : Fin ρ.n → Held (setting ρ W))
    (ix : Fin ρ.n → ℕ) (ok : Fin ρ.n → Prop) (inj : ∀ i j, ok i → ok j → ix i = ix j → i = j) {l L}
    (h : Runs (fun i x k => fixed (handOf tb (a i)) (Masked.step g (a i).toShare free x k)) (fun _ => ⟨none, none⟩) l L)
    (hi : ∀ m ∈ l, ok m.i) (s : State (Masked.signer ρ W)) (hs : ∀ i, ok i → s.signers[ix i]? = some (g, a i))
    (hl : ∀ k, s.links k = ⟨none, none⟩) (hn : s.log.length + 2 * l.length < 99) :
    ∃ s', Goes tb answer s (l.map (request ix)) s' ∧ s'.signers = s.signers ∧ s'.homes = s.homes := by
  refine Exists.imp (fun s (e : ∃ _ : ℕ, _ ∧ _) => e.elim fun _ a => ⟨a.1, a.2.2.2.2.1, a.2.2.2.2.2⟩) <|
    h.goes (tb := tb) (h := answer) (s := s) (request ix) ok (fun s' L m => (∀ i, ok i → s'.signers[ix i]? = some (g, a i)) ∧
      (∀ i, ok i → s'.links (ix i, 0) = L i) ∧ s'.log.length ≤ m ∧ s'.signers = s.signers ∧ s'.homes = s.homes) ?_ hi
      ⟨hs, fun _ _ => hl _, le_rfl, rfl, rfl⟩ hn
  rintro s' L m i x r k n ⟨a₁, a₂, a₃, a₄, a₅⟩ hm hi p hn
  refine ⟨{ s' with links := update s'.links (ix i, 0) k, log := n.map (g.gid, (a i).i, ·) ++ s'.log }, ?_, a₁, fun j hj => ?_,
    by simp only [List.length_append, List.length_map]; omega, a₄, a₅⟩
  · have e := Wide.room (G := setting ρ W) w s'.log g.gid (by omega)
    simp only [request]; rw [answer.eq_def]
    simp only [a₁ i hi, a₂ i hi, e, fixed_map, fixed_via tb (handOf_answer tb (a i))]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨(r, k, n), p, rfl⟩
  · by_cases e : j = i
    · simp [e]
    · have : ix j ≠ ix i := fun t => e (inj j i hj hi t)
      simp [e, this, a₂ j hj]
omit [Caps] in
theorem started_requests (pre : Play (Call.Reply (T := Masked.signer ρ W))) (ix l) :
    Live.started (pre ++ List.map (request ix) l) = Live.started pre := by
  have e : Live.started (List.map (request ix) l) = [] := List.filterMap_eq_nil_iff.2 fun c hc => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc; rfl
  exact (List.filterMap_append.trans (congrArg (Live.started pre ++ ·) e)).trans (List.append_nil _)
omit [Caps] in
theorem made_requests (pre : Play (Call.Reply (T := Masked.signer ρ W))) (ix l) :
    Live.made (pre ++ List.map (request ix) l) = Live.made pre := by
  have e : Live.made (List.map (request ix) l) = [] := List.filterMap_eq_nil_iff.2 fun c hc => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc; rfl
  exact (List.filterMap_append.trans (congrArg (Live.made pre ++ ·) e)).trans (List.append_nil _)
theorem session_run (h : Rowed ρ) (_htb : ∀ z, tb z ∈ (Ora.law z).support) (hf : ∀ y, tb (.f y) = fine)
    {pre : Play (Call.Reply (T := Masked.signer ρ W))} {s : State (Masked.signer ρ W)}
    (hl : ∀ k, s.links k = ⟨none, none⟩) (log : s.log = []) (g : Group (setting ρ W)) (S : SignerSet (setting ρ W))
    (ix : Fin ρ.n → ℕ) (hm : ∃ i ∈ S.1, Honest i)
    (hs : ∀ i ∈ S.1, Honest i → ∃ a : Held (setting ρ W), s.signers[ix i]? = some (g, a) ∧ (Live.made pre)[ix i]? = some i ∧
      a.i = i ∧ Serves W a.rootKey ∧
      Masked.ready i a.E (fun j => W.prf.use (if j = i then a.rootKey else a.pairKeys j) (.dither (tb (.s (.estimate g.sid))))) = true) :
    ∃ l s', Goes tb answer s l s' ∧ s'.signers = s.signers ∧ s'.homes = s.homes ∧ Live.made (pre ++ l) = Live.made pre ∧
      Live.started (pre ++ l) = Live.started pre ∧ Live.SessionOf (pre ++ l) S ix := by
  obtain ⟨i₀, m₀, h₀⟩ := hm
  have : Nonempty (Held (setting ρ W)) := let ⟨a, _⟩ := hs i₀ m₀ h₀; ⟨a⟩
  have hs' : ∀ i, i ∈ S.1 ∧ i ∉ W.C → ∃ a : Held (setting ρ W), s.signers[ix i]? = some (g, a) ∧ (Live.made pre)[ix i]? = some i ∧
      a.i = i ∧ Serves W a.rootKey ∧
      Masked.ready i a.E (fun j => W.prf.use (if j = i then a.rootKey else a.pairKeys j) (.dither (tb (.s (.estimate g.sid))))) = true :=
    fun i hi => hs i hi.1 hi.2
  choose! a h₁ h₂ h₃ h₄ h₅ using hs'
  obtain ⟨l, L, r, hm, hn, sw, cms, sd, ctx, M, q⟩ := M.session g (fun i => handOf tb (a i)) (fun x => tb (.s x))
    (fun i => (a i).toShare) (members S) (members_nodup S) S h.coins ⟨0, h.pos⟩ (fun _ _ => rfl) fun i hi => by
      have hi' := mem_members.1 hi
      refine ⟨h₃ i hi', hi'.1, ⟨hf, (h₄ i hi').nonce, (h₄ i hi').coins⟩, ?_⟩
      rw [M.restOf, noise_handOf, h₃ i hi']; exact ready_rest (h₅ i hi') hi'.1
  obtain ⟨s', go', e₁, e₂⟩ := goes_requests tb (h₄ _ ⟨m₀, h₀⟩).wide a ix (fun i => i ∈ S.1 ∧ i ∉ W.C)
    (fun i j hi hj e => Option.some.inj ((h₂ i hi).symm.trans (by rw [e]; exact h₂ j hj))) r
    (fun m t => mem_members.1 (hm m t)) s h₁ hl
    (by have := members_length S; have := h.small; rw [log, List.length_nil]; omega)
  refine ⟨_, s', go', e₁, e₂, made_requests pre ix l, started_requests pre ix l, sw, cms, sd, ctx, M, ⟨0, h.pos⟩,
    fun j b c => ?_⟩
  obtain ⟨u, salt, f, want, z, ⟨_, _, q₁⟩, ⟨_, q₂⟩, ⟨_, q₃⟩, a', ⟨_, q₄⟩, b'⟩ := q j (mem_members.2 ⟨b, c⟩)
  have e {x} (t : x ∈ l) : request ix x ∈ pre ++ l.map (request ix) := List.mem_append_right _ (List.mem_map_of_mem t)
  exact ⟨0, u, salt, f, want, z, by rw [made_requests]; exact h₂ j ⟨b, c⟩, ⟨_, e q₁⟩, e q₂, e q₃, a', e q₄, b'⟩
end Rime.Estimates.Repair.Live.Sign
