import Signer.WrapRun
import Signer.Early
/-! The signer on fresh masks is the reduction over real attempts. -/
namespace MlDsa.Signer.Sd
open Skel Skel.Q Skel.Dist Classical Spec
open Problems (Y Env Key Rho Mat bytesOf rhoBytes tOf sigW1 solOf)
open Quant (via_via pvia_bind)
open Cover (Rets)
variable (E : Env) (pad : Orc.Pad) (ρ : Rho) (s : Nat → Int) {G : Reg XQ Y}

theorem octets_lt (x : Octets) : ∀ b ∈ x.nat, b < 256 := fun b hb => by
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hb
  exact a.isLt
theorem chunk_msg {x : Octets} (h : x.nat.length = 64) : bytesOf (Orc.chunk x.nat 0) = x.nat := by
  rw [Orc.bytesOf_chunk (Nat.le_of_eq h.symm) (octets_lt x), List.take_of_length_le (Nat.le_of_eq h)]
theorem loop_le (h : XQ → Y) (A : Mat) (chal) (r : Req) (stops : View → Bool) : ∀ (n κ : Nat) (m : MSt Nm Unit) (l : List (Req × View))
    (g : List View × MSt Nm Unit → Rat) (g' : List View × List (Req × View) → Rat), (∀ a, 0 ≤ g' a) →
    (∀ vs m', g (vs, m') ≤ g' (vs, (vs.map fun v => (r, v)).reverse ++ l)) →
    pv h g ((upTo stops (fun _ => upPass A chal s r) n κ).via (svc preU mskU) m) ≤
      pv h g' ((upTo stops (fun _ => askR r) n κ).via (realStep A chal s) l)
  | 0, _, m, l, g, g', _, hg => hg [] m
  | n + 1, κ, m, l, g, g', h0, hg => by
    obtain ⟨u, cur, j⟩ := m
    have z : (0 : Rat) ≤ pv h g' ((upTo stops (fun _ => askR r) (n + 1) κ).via (realStep A chal s) l) := pv_nonneg h h0 _
    cases cur with
    | none => exact z
    | some b =>
      by_cases c : j < 7168
      · simp only [upTo, upPass, askR, Prog.bind, Prog.via, svc, realStep, if_pos c, mskU, Prog.map, pv, upH]
        refine E_mono _ fun y => ?_
        split
        · exact hg [_] _
        · have := loop_le h A chal r stops n (κ + 7) ⟨u, some b, j + 7⟩ ((r, realView A chal s r y
            (h (hpt (r.μ ++ high (commitment A r y))))) :: l)
            (fun a => g (realView A chal s r y (h (hpt (r.μ ++ high (commitment A r y)))) :: a.1, a.2))
            (fun a => g' (realView A chal s r y (h (hpt (r.μ ++ high (commitment A r y)))) :: a.1, a.2)) (fun _ => h0 _)
            fun vs m' => by
              have := hg (realView A chal s r y (h (hpt (r.μ ++ high (commitment A r y)))) :: vs) m'
              rwa [List.map_cons, List.reverse_cons, List.append_assoc] at this
          rw [pvia_bind, pvia_bind, pv_bind, pv_bind]
          exact this
      · simp only [upTo, upPass, Prog.bind, Prog.via, svc, if_neg c]
        exact z

attribute [local irreducible] upTo
noncomputable def combW (z : Both) (q : Cmd) : Orc (Ans × Both) :=
  ((wrap E pad (keyAt E ρ s) z.1 q).via (realStep (E.xa ρ) E.chal s) z.2).map fun a => (a.1.1, (a.1.2, a.2))
/-- make on given streams. -/
noncomputable def makeW (ss : List Bytes) (z : Both) : Orc (Ans × Both) :=
  let shown : List Ev := .reveal (rhoBytes ρ) :: ss.map fun s => .reveal (pattern s)
  if Short (ss.map Fips.halves) then .ret (.seen (shown ++ [.reply [] []]), ({ z.1 with made := true }, z.2)) else
  .ask (hpt (keyAt E ρ s).pk) fun tr => .ret (.seen (shown ++ [.reveal ((keyAt E ρ s).pk.drop 32), .reply (keyAt E ρ s).pk []]),
    ({ z.1 with made := true, tr := some tr }, z.2))
noncomputable def combX (ss : List Bytes) (z : Both) : Cmd → Orc (Ans × Both)
  | .make => if z.1.made then .ret (.seen [], z) else makeW E ρ s ss z
  | q => combW E pad ρ s z q
theorem ev_real (h : XQ → Y) (strong : Bool) (A : AdvQ G) (v : (reg G).V) :
    ev (R := reg G) h ind (realGame E (E.xa ρ) s strong (lowered E pad (keyAt E ρ s) A)) v =
      ev (R := reg G) h (judged E ρ s h strong) ((land E pad A).via (combW E pad ρ s) (fun _ => []) ({}, [])) v := by
  have e := via_via (wrap E pad (keyAt E ρ s)) (fun _ => []) (realStep (E.xa ρ) E.chal s) (fun _ => []) (land E pad A) {} []
  unfold realGame lowered
  rw [ev_bind_ofProg, QP.via_bind]
  simp only [QP.via_ofProg]
  rw [ev_bind_ofProg]
  refine Eq.trans ?_ (congrArg (fun U => ev h _ U v) e).symm
  rw [ev_map₀]
  refine congrArg (fun g => ev h g _ v) (funext fun r => ?_)
  unfold claim judged
  dsimp only
  generalize r.1.1.1 = a
  generalize r.1.2.tr = b
  generalize sigW1 E (keyAt E ρ s) r.1.1.2.2.nat = c
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;> rfl
theorem rets_via {Q A Q' A' α τ : Type} {p : α → Prop} {T : Prog Q A α} (hT : Rets p T) (f : τ → Q → Prog Q' A' (A × τ)) (t : τ) :
    Rets (fun r => p r.1) (T.via f t) := by
  induction T generalizing t with
  | ret x => exact hT
  | ask q k ih => exact Cover.rets_bind _ fun r => ih _ (hT _) _
  | coin d k ih => exact fun b hb => ih b (hT b hb) t
theorem wrap_made (k : Key) (t : Top) (g quick ext msg rnd) :
    Rets (fun r => r.2.made = t.made) (wrap E pad k t (.sign g quick ext msg rnd)) := by
  simp only [wrap]
  split
  · split
    · rfl
    · exact Cover.rets_bind _ fun _ => Cover.rets_map _ fun _ => rfl
  · rfl
theorem early_streams (h : XQ → Y) (g : Forgery × Both → Rat) (T : QP (reg G) Cmd Ans Forgery) (v : (reg G).V) :
    (iid (Orc.octets 512) 15).E (fun ss => ev (R := reg G) h g (T.via (combX E pad ρ s ss) (fun _ => []) ({}, [])) v) =
      ev (R := reg G) h g (T.via (combW E pad ρ s) (fun _ => []) ({}, [])) v := by
  refine early (places_unit (Orc.iid_mass (Orc.octets_mass _) _)) h (combX E pad ρ s) (combW E pad ρ s)
    (fun z _ => z.1.made = true) (fun _ _ => True) (fun _ => 0) (fun _ _ _ _ _ => trivial) (fun z q m _ => ?_) g T (budget_none T) trivial v
  cases q with
  | xof p =>
    refine .inl ⟨combW E pad ρ s z (.xof p), ?_, fun _ _ => rfl, fun _ => rfl⟩
    exact (rets_via (p := fun r => r.2 = z.1) (Cover.rets_map _ fun _ => rfl) _ _).map fun a e => ⟨trivial, fun _ c => e ▸ c⟩
  | sign g quick ext msg rnd =>
    refine .inl ⟨combW E pad ρ s z (.sign g quick ext msg rnd), ?_, fun _ _ => rfl, fun _ => rfl⟩
    exact (rets_via (wrap_made E pad _ z.1 g quick ext msg rnd) _ _).map fun a e => ⟨trivial, fun _ c => e.trans c⟩
  | again g => exact .inl ⟨combW E pad ρ s z (.again g), fun b => b.elim, fun _ _ => rfl, fun _ => rfl⟩
  | expose g => exact .inl ⟨combW E pad ρ s z (.expose g), fun b => b.elim, fun _ _ => rfl, fun _ => rfl⟩
  | make =>
    by_cases c : z.1.made = true
    · refine .inl ⟨.ret (.seen [], z), ⟨trivial, fun _ c => c⟩, fun _ _ => by simp only [combX, if_pos c], fun _ => ?_⟩
      simp only [combW, wrap, if_pos c]; rfl
    · refine .inr ⟨(), fun ss => makeW E ρ s ss z, trivial, c, fun ss => ?_, fun _ _ => by simp only [combX, if_neg c], fun g => ?_⟩
      · unfold makeW
        dsimp only
        split
        · exact ⟨⟨trivial, fun _ _ => rfl⟩, rfl⟩
        · exact fun _ => ⟨⟨trivial, fun _ _ => rfl⟩, rfl⟩
      · simp only [combW, wrap, if_neg c, Prog.via, Prog.map, Prog.bind, pv]
        refine E_congr _ fun ss => ?_
        unfold makeW
        dsimp only
        split <;> rfl
theorem step_ideal (h : XQ → Y) (ss : List Bytes) (z : Both × MSt Nm Unit) (q : Cmd) (g : Ans × (Both × MSt Nm Unit) → Rat)
    (g' : Ans × Both → Rat) (h0 : ∀ r, 0 ≤ g' r) (hg : ∀ a t m, g (a, (t, m)) ≤ g' (a, t)) :
    pv h g (comb E pad ρ s preU mskU (ss.map pattern) (Short (ss.map Fips.halves)) (h (hpt (keyAt E ρ s).pk)) z q) ≤
      pv h g' (combX E pad ρ s ss z.1 q) := by
  obtain ⟨⟨t, l⟩, m⟩ := z
  cases q with
  | xof p =>
    simp only [comb, combX, combW, sgn, wrap]
    cases Orc.known E pad p <;> exact hg ..
  | again g => exact Rat.le_refl (a := 0)
  | expose g => exact Rat.le_refl (a := 0)
  | make =>
    simp only [comb, combX, sgn, makeW, List.map_map]
    split
    · exact hg ..
    · split <;> exact hg ..
  | sign g₀ quick ext msg rnd =>
    rcases g₀ with _ | g₀ <;> rcases et : t.tr with _ | tr <;> simp only [comb, combX, combW, sgn, wrap, et]
    · exact hg ..
    · by_cases c : ext = true ∧ msg.nat.length ≠ 64 ∨ ¬ ext = true ∧ msg.nat = []
      · rw [if_pos c, if_pos c]; exact hg ..
      · rw [if_neg c, if_neg c, pv_map₀, pv_map₀, pvia_bind, pvia_bind, pv_bind, pv_bind, ← et]
        have key : ∀ μ : Y, pv h (fun a => g (a.1.1, (a.1.2, a.2))) ((match t.memo.lookup (rnd, bytesOf μ) with
            | some l' => Prog.ret (told E ρ s quick l', ({ t with memo := ((rnd, bytesOf μ), l') :: t.memo }, l))
            | none => .ask (.begin (rnd, μ)) fun _ => (upTo (fun v => (passOf E (keyAt E ρ s) v).stops)
              (fun _ => upPass (E.xa ρ) E.chal s { μ := bytesOf μ }) 1024 0).map fun l' =>
                (told E ρ s quick l', ({ t with memo := ((rnd, bytesOf μ), l') :: t.memo },
                  (l'.map fun v => ({ μ := bytesOf μ }, v)).reverse ++ l)) : Up (Ans × Both)).via (svc preU mskU) m) ≤
            pv h (fun a => g' (a.1.1, (a.1.2, a.2))) ((((t.memo.lookup (rnd, bytesOf μ)).elim (upTo (fun v => (passOf E (keyAt E ρ s) v).stops)
              (fun _ => askR { μ := bytesOf μ }) 1024 0) .ret).map fun l' => (told E ρ s quick l',
                ({ t with memo := ((rnd, bytesOf μ), l') :: t.memo } : Top))).via (realStep (E.xa ρ) E.chal s) l) := fun μ => by
          cases t.memo.lookup (rnd, bytesOf μ) with
          | some l' => exact hg ..
          | none =>
            by_cases u : (rnd, μ) ∈ m.used
            · simp only [Prog.via, svc, if_pos u]
              exact pv_nonneg h (fun _ => h0 _) _
            · simp only [Prog.via, svc, if_neg u, preU, Prog.map, Prog.bind, Option.elim]
              rw [pvia_bind, pvia_bind, pv_bind, pv_bind]
              exact loop_le s h _ _ _ _ 1024 0 _ l _ _ (fun _ => h0 _) fun vs m' => hg ..
        cases ext with
        | false => exact key (h (hpt (bytesOf tr ++ msg.nat)))
        | true =>
          have e := chunk_msg (Classical.not_not.1 fun x => c (.inl ⟨rfl, x⟩))
          have := key (Orc.chunk msg.nat 0)
          simp only [if_true, Prog.via, pv]
          conv => rhs; rw [← e]
          exact this
    · exact hg ..
    · exact hg ..
/-- The patterns are drawn at the start or in make. -/
theorem ideal_le (h : XQ → Y) (strong : Bool) (A : AdvQ G) (v : (reg G).V) :
    (iid (Orc.octets 512) 15).E (fun ss => ev (R := reg G) h ind
      (served preU mskU (signer E pad ρ s strong A (ss.map pattern) (Short (ss.map Fips.halves)))) v) ≤
      ev (R := reg G) h ind (realGame E (E.xa ρ) s strong (lowered E pad (keyAt E ρ s) A)) v := by
  rw [ev_real, ← early_streams]
  refine E_mono _ fun ss => ?_
  rw [ev_served]
  refine Quant.ev_via_le h h (fun z t => t = z.1) (fun _ _ _ => rfl) (fun z t q g g' k h0 hg => ?_)
    (judged_nonneg E ρ s h strong) (fun a z t k => ?_) _ rfl v
  · subst k; exact step_ideal E pad ρ s h ss z q g g' h0 fun a t m => hg a (t, m) t rfl
  · subst k; exact Rat.le_refl
end MlDsa.Signer.Sd
