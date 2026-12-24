import Adaptive.JLast
import Adaptive.LkRed
import Moulin.LkEnd
/-! From refinement to the statement on the encrypted shares of the response, under adaptive corruption. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {E : Env} {pad : Orc.Pad} {Ω : Pt → Big} {w w' : World Lang.Store}
  {x : Shade} {h0 : ∀ d, (x.W0 d).Fit} {z : ZA K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {u : Lim} {v : Nat} {Z : Size}

attribute [local irreducible] tab encRespText zShare in
theorem encResps_two {W : Num → Com} {hW : ∀ d, (W d).Fit} {β : Num → List Nat} {κ gk s t} (hR : Refines code room Rep) (hE : envLaw.Supp E)
    (hp : Orc.goodPads.Supp pad) (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u)
    (cor : ∀ (d : Num) (i : Fin 128), κ d.val i = decide (i.val ∈ β d)) {t'} (f : REncResp ((setup W hW).recor κ gk) t') (o : List Try)
    (ho : ∀ y ∈ o, ∀ Q, w.procs[y.1]? = some Q → ∀ P ∈ t.procs, P.p = party Q.who → P ∈ t'.procs) (r ns p g) :
    EncResps (rebad W β) (o.filterMap (triedOf (oracleOf Ω E pad) code .free (fun g x => tab 85 (encRespPt g x)) w)) r ns p g := by
  generalize hl : o.filterMap _ = l
  have k : ∀ y ∈ l, y.2.1.2.2.2.1 = g → y.2.1.2.1.nat = [p, g, 1] ++ encP y.2.1.2.2.2.2 → ∀ z ∈ y.2.2.1, z.1 ≠ [] →
      ∃ P rid v, Sits W (setup W hW) Ω b t' y.1 P rid ∧ z.1 = List.zipWith (· ^^^ ·) (encRespText v) y.2.2.2 ∧ ∃ Z ∈ t'.procs, ∃ φ ∈ Z.phases,
        Z.dead = false ∧ Z.cs ≠ none ∧ Z.hd = P.hd ∧ Z.rid = some rid ∧ Z.i = P.i ∧ phNo φ.I = p ∧ φ.r = 3 ∧ g < 2 * (nonces φ.I).length ∧
          v = zShare Z.out Z.share.sec ((nonces φ.I).getD (g / 2) 0) (φ.picks.getD g 0) := fun y m a1 a2 z a3 a4 => by
    obtain ⟨x, m1, m2⟩ := List.mem_filterMap.1 (hl ▸ m)
    obtain ⟨hQ, rfl, hon, -, c1, c2 | ⟨P, j, -, -, c3, c4⟩⟩ := tried hR hE hp h (.inr rfl) m2
    · rw [c2] at a3; cases List.mem_singleton.1 a3; exact absurd rfl a4
    rw [c4 (free_file ..), a2] at a3
    cases List.mem_singleton.1 a3
    obtain ⟨s1, s2, s3, s4, s5, φ, s6, s7, s8, s9, s10⟩ := free_says c3.inv rfl a4
    obtain ⟨rid, r3⟩ := Option.isSome_iff_exists.1 s4
    obtain ⟨k1, k2, k3, k4, -⟩ := st_after_keeps (o := opsOf Ω E) y.1.calls P c3.started.inv
    obtain ⟨rp, r1, r2⟩ := c3.box
    obtain ⟨e1, e2, e3, e4, -, e6, e7, -, -, -, -, -, e13, e14, e15, -, -, -, -, e20, -⟩ := r2.same
    have mp := ho _ m1 _ hQ rp (List.mem_of_getElem? r1) (e1.trans (k1.trans c3.started.who.1))
    refine ⟨P, rid, _, ⟨hon, c3.started, k2 ▸ s3, ⟨c3.said.1, c3.rid rid r3⟩, rp, mp, e2.trans k2, e3.trans k3⟩, s10.trans ?_, rp, mp, φ,
      e20 ▸ s6, e13.trans s1, e14 ▸ s2, e2.trans k2, e7.trans r3, e4.trans k4, s7, s8, s9, by rw [e15, e6]⟩
    rw [c1, a1, encResp_stream (tied Ω hE hp) s5]
  by_cases ex : ∃ y ∈ l, y.1.In W y.1.who r ns ∧ y.2.1.2.2.2.1 = g ∧ y.2.1.2.1.nat = [p, g, 1] ++ encP y.2.1.2.2.2.2 ∧ ∃ z ∈ y.2.2.1, z.1 ≠ []
  case neg => exact ⟨fun _ _ => 0, fun _ => 0, fun _ => Fit.const .., fun y m a1 a2 a3 z a4 a5 => absurd ⟨y, m, a1, a2, a3, z, a4, a5⟩ ex⟩
  obtain ⟨y₀, m₀, i₀, t₀, u₀, z₀, x₀, n₀⟩ := ex
  obtain ⟨P₀, rid₀, -, h₀, -⟩ := k y₀ m₀ t₀ u₀ z₀ x₀ n₀
  obtain ⟨fam, x, o1, o2⟩ := f.2 P₀.hd rid₀ p g
  have g1 : (((setup W hW).recor κ gk).par P₀.hd).f = (rebad W β r.2.1).f := (h₀.good i₀).1
  refine ⟨fam, x, fun t => g1 ▸ (o1 t).subset (h₀.good_two i₀ cor), fun y m i a1 a2 z a3 a4 => ?_⟩
  obtain ⟨P, rid, v, q, e, Z, z1, φ, z2, z3, z4, z5, z6⟩ := k y m a1 a2 z a3 a4
  obtain ⟨eh, rfl⟩ := q.same h.good f.1 h₀ i i₀
  obtain ⟨c1, c2⟩ := o2 P.i v ⟨Z, z1, φ, z2, z3, z4, z5.trans eh, z6⟩
  obtain ⟨c3, c4⟩ := (q.good i).2.2.2 (eh ▸ (List.mem_filter.1 c1).1)
  exact ⟨c3, by rw [e, c2, c4]⟩
theorem RelA.encResps (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) (h : RelA code Rep E pad Ω w x h0 z b gs fs u v)
    (f : REncResp z.U (AS.muted z.U z.s)) (o : List Try) (r ns p g) : EncResps x.W ((State.stand (x.W, w, ()) (·.1) o).filterMap
      (triedOf (oracleOf Ω E pad) code .free (fun g x => tab 85 (encRespPt g x)) w)) r ns p g := by
  have ho : ∀ y ∈ State.stand (x.W, w, ()) (·.1) o, ∀ Q, w.procs[y.1]? = some Q → ∀ P ∈ z.s.procs, P.p = party Q.who → P ∈ (AS.muted z.U z.s).procs :=
    fun y m Q e P a c => mem_muted a (c ▸ h.partySlots.standing h.kept (mem_stand m e))
  generalize State.stand _ _ o = o at ho
  generalize AS.muted z.U z.s = t' at f ho
  obtain ⟨c, gk, e⟩ := h.partySlots.typ
  have a := h.partySlots.cor
  rw [e] at a f
  rw [h.kept.like]
  exact encResps_two hR hE hp h.rel a f o ho r ns p g
theorem Adaptive.lockedA_of (hR : Refines code room Rep) (hB : Blind Rep) (hN : StmtCountA K) (hS : StmtStoreA K) (hL : AS.StmtEncResp K) :
    LockedA code (Adaptive.reduceL code room) := fun W A Z ν γ h => by
  have hK : ∀ e s x, Budget (fun _ => 1) ((codeMachine code).exec e s x) (2 ^ 31) := fun e s x =>
    let ⟨_, h1, h2⟩ := hR.cost_le e; (Lang.events_budget _ _ h2).mono h1
  have hq := h.2.2.1; have hn := h.2.2.2.1
  rw [stepA_eq]
  refine below_of hS h.2.1 hn (fin := AS.rlockA) (fun _ _ _ _ => trivial) (joined_last hR hB hN h (fun _ _ _ _ _ => ⟨beside_true, trivial⟩) _
    ((late_budget (over1 fun _ _ _ _ => ()) code _ A hR.cost_le h.2.2.2.2.1 h.2.2.2.2.2.1 _).bind (m := (2 ^ 31 + 85) * 128) fun r => budget_map
      ((tries_budget _ _ hK (fun _ _ => by simp only [tab, List.length_map, List.length_range]; exact Nat.le_refl _) _).mono
        (Nat.mul_le_mul_left _ (Nat.le_trans (List.length_filter_le ..) (List.length_take_le ..)))) _) (by omega) _ (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => ⟨trivial, trivial, trivial, trivial⟩) fun E pad Ω o w t x h0 z b gs fs u v hE hp r _ _ _ => ?_)
    (checks_eq Z ν ▸ hL codec _ _ _ _ _ ν (by omega) (setsOf h.1) _ _)
  refine Rat.le_trans (le_of_eq' (gives_under (gives_onto (gives_askE Ω E pad) ((tries_gives _ code _ _ _).map _)) ind))
    (ind_le_of (E_nonneg _ fun _ => Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)) fun c => ?_)
  obtain ⟨nb, ρ, ns, p, g, c⟩ := (c.resolve_left (by show ¬ w.flag = true; rw [r.rel.flag]; nofun)).resolve_left fun ⟨y, m, z⟩ =>
    let ⟨_, _, m2⟩ := List.mem_filterMap.1 m; (tried hR hE hp r.rel (.inr rfl) m2).2.2.2.1 z
  exact endA_one rfl fun k => ⟨borneA (r.borne k nb), fun f => c (r.encResps hR hE hp f o ρ ns p g)⟩
end Threshold.Moulin
