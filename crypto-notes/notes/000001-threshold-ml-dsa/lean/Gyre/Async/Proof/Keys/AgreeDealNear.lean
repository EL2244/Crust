import Gyre.Async.Proof.Signing.AgreeDealNear
import Gyre.Async.Statement.Game.Simulator
open Gyre.Async.Output Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical

section Params
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {u : Public}
theorem params_near {τ τ' : Place (V L) → V L} {υ υ' : MulCall (V L) → V L} {π π' : PadName L → V L}
    (h : ∀ s i n H, τ' (.deal s i n H) = τ (.deal s i n H))
    {circ circ' : Circ Fq (V L) ℕ} (hr : circ'.rows = circ.rows) (strm strm') :
    Near (p.params u τ υ π circ strm) (p.params u τ' υ' π' circ' strm') := by
  cases circ'
  simp only at hr
  subst hr
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · funext s i prev N ro
    simp only [Setup.params, Ctx.withBoxPOn, Ctx.withBoxP, Setup.bare, h]
  · funext s i prev N ro
    simp only [Setup.params, Ctx.withBoxPOn, Ctx.withBoxP, Setup.bare, h]
  · funext s i prev N ro
    simp only [Setup.params, Ctx.withBoxPOn, Whole.dealMasked, Whole.dealW, Plan.boxP, h]
    rfl
  · funext s i prev N ro ms e
    simp only [Setup.params, Ctx.withBoxPOn, Whole.dealForms, Whole.dealW, Plan.boxP, h]
    rfl
theorem params_masked_on {τ : Place (V L) → V L} {υ : MulCall (V L) → V L} {π : PadName L → V L}
    (circ : Circ Fq (V L) ℕ) (strm) {s i prev N ro} {x y : Val → V L}
    (hxy : ∀ v ∈ (p.params u τ υ π circ strm).layout s prev, x v = y v) :
    (p.params u τ υ π circ strm).masked s i prev N ro x = (p.params u τ υ π circ strm).masked s i prev N ro y :=
  coord_masked _ _ _ (fun hp => (if_pos hp).ge) hxy
theorem own_pad (τ τ' : Place (V L) → V L) (υ : MulCall (V L) → V L) (π : PadName L → V L)
    (circ circ' : Circ Fq (V L) ℕ) : (p.own u τ τ' υ π circ).pad = (p.own u τ τ' υ π circ').pad := rfl
end Params

section Read
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c c' : Ctx K A P} {σ : State P A}
theorem reach_from (h : c.Reachable .none σ) : c.From .none σ := by
  induction h with
  | refl => exact .refl ⟨rfl, rfl, fun _ h => nomatch h⟩
  | tail _ k ih => exact .tail ih k
theorem joined_length (hR : c.From .none σ) {x : Proc P A} (hx : x ∈ σ.procs) {s j sh} (hj : .joined s j sh ∈ x.mem) :
    sh.length = s.chunks := by
  obtain ⟨_, _, _, _, _, h0, hsh⟩ := (Basic.loc_reachF c σ hR x hx).1 _ hj
  unfold Sid.chunks
  cases ho : s.out with
  | none => rw [h0 ho]; rfl
  | some o => exact (Output.sharePass_spec c (hsh o ho).2.2.1).1
theorem read_moved (hG : c.Good) (hB : c.BitsOk) (hR : c.Reachable .none σ) (hN : c.NoLuck σ) {o : Out P A}
    (ho : σ.Had (.holds o)) {j : ℕ} {p : P} (hp : o.body.committee.party j = some p) (hc : c.cor p = false) {Γ : ℕ → A × A}
    (h1 : ∀ r v, σ.SignedBy p (.ack o.sid r v) → o.sid.party' j = some p → ∀ k < o.sid.chunks',
      c'.pad p o.sid j r k = c.pad p o.sid j r k - Γ k)
    (h2 : ∀ acks, σ.Had (.held (.fix o.sid acks)) → acks.lookup j = none → Γ = 0) :
    ∃ sh, c.readShare p o j = some sh ∧ c.sharePass .none o j sh = true ∧
      c'.readShare p o j = some (sh.mapIdx fun k y => y + Γ k) := by
  obtain ⟨hJ, hro, hkey, -, x, hx, -, -, -, acks, cs, rho, pb, hfix, -, -, e⟩ := Top.heldShown c hG σ hR o ho
  obtain ⟨-, -, ys, -, -, sh, ⟨-, hpass⟩, hread⟩ := Top.outputsTrue c hG σ hR hN hB o ho
  have hp' : o.sid.party' j = some p := by rw [Sid.party', ← hro]; exact hp
  have hj := Output.party'_mem hp'
  have hr := hread j p hp hc
  have hs := hpass j hj
  refine ⟨_, hr, hs, ?_⟩
  have hlen : (sh j).length = o.sid.chunks' := by
    have hg := openOk_keygen (Top.joinedOk c hG σ hR _ hJ).2.2.1
    rw [(Output.sharePass_spec c hs).1, Body.chunks, Sid.chunks']
    by_cases h : o.sid.src = []
    · rw [if_neg (fun k => hkey.1 k h), if_pos (hg.2 h)]
    · rw [if_pos (hkey.2 h), if_neg (mt hg.1 h)]
  obtain ⟨hlt, hget⟩ := positions'_get hj
  have hslot : ∃ z, o.body.slots[j - 1]? = some (match acks.lookup j with
      | some y => .encrypted y.1 y.2 | none => .shown z) := by
    rw [e]
    simp only [Ctx.mkOut, List.getElem?_map, List.getElem?_eq_getElem hlt, hget, Option.map_some]
    exact ⟨_, rfl⟩
  obtain ⟨z, hz⟩ := hslot
  rw [Ctx.readShare, hz, Option.map_some] at hr ⊢
  cases hl : acks.lookup j with
  | none =>
    simp only [hl, Option.some.injEq] at hr ⊢
    rw [h2 acks ⟨x, hx, hfix⟩ hl, hr]
    exact List.ext_getElem (by simp) fun k _ _ => by simp
  | some y =>
    simp only [hl, Option.some.injEq] at hr ⊢
    obtain ⟨q, hq, hsig⟩ := (Output.held_log (Output.inv_reach c hR) ⟨x, hx, hfix⟩).2.2.2.2 _ (Output.mem_of_lookup hl)
    obtain rfl : q = p := Option.some.inj (hq.symm.trans hp')
    have hpad := h1 _ _ (hsig.resolve_left (by simp [hc])) hp'
    rw [← hr] at hlen ⊢
    refine List.ext_getElem (by simp [Ctx.decryptShare]) fun k k1 _ => ?_
    have hk : k < o.sid.chunks' := by simpa [Ctx.decryptShare, ← hlen] using k1
    simp only [Ctx.decryptShare, List.getElem_map, List.getElem_zipIdx, List.getElem_mapIdx, zero_add, hpad k hk]
    abel
end Read
end Gyre.Async.Coupling
