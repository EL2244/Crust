import Leaky.Mid
import Signer.WrapIdeal
/-! The signer over the service for masks: its value on a fixed table, its budgets, and fresh masks. -/
namespace MlDsa.Signer.Leaky.S
open Skel Skel.Q Skel.Dist Classical Spec Sd
open Problems (Y Env Key Rho Mat bytesOf rhoBytes tOf sigW1 solOf)
open Quant (via_via pvia_bind)
open Cover (Rets)
variable (E : Env) (pad : Orc.Pad) (ρ : Rho) (s : Nat → Int)

noncomputable def told (_ : Bool) (l : List View) : Ans := .seen ((events (l.map (loudOf E (keyAt E ρ s)))).map outside)
/-- pats: the patterns of ExpandS; short: a stream ran out. -/
noncomputable def sgn (pats : List (List Nat)) (short : Prop) (tr : Y) (t : Both) : Cmd → Up (Ans × Both)
  | .xof p => ((Orc.known E pad p).elim (upH p) .ret).map fun y => (.y y, t)
  | .make => if t.1.made then .ret (.seen [], t) else
    let shown : List Ev := .reveal (rhoBytes ρ) :: pats.map .reveal
    if short then .ret (.seen (.reveal [] :: shown ++ [.reply [] []]), ({ t.1 with made := true }, t.2)) else
    .ret (.seen (.reveal (low (keyAt E ρ s)) :: shown ++ [.reveal ((keyAt E ρ s).pk.drop 32), .reply (keyAt E ρ s).pk []]),
      ({ t.1 with made := true, tr := some tr }, t.2))
  | .sign g quick ext msg rnd => match g, t.1.tr with
    | 0, some tr =>
      if ext ∧ msg.nat.length ≠ 64 ∨ ¬ ext ∧ msg.nat = [] then .ret (.seen [.reply [] []], t) else
      (if ext then .ret (Orc.chunk msg.nat 0) else upH (hpt (bytesOf tr ++ msg.nat))).bind fun μ =>
        match t.1.memo.lookup (rnd, bytesOf μ) with
        | some l => .ret (told E ρ s quick l, ({ t.1 with memo := ((rnd, bytesOf μ), l) :: t.1.memo }, t.2))
        | none => .ask (.begin (rnd, μ)) fun _ =>
          (upTo (fun v => (passOf E (keyAt E ρ s) v).stops) (fun _ => upPass (E.xa ρ) E.chal s { μ := bytesOf μ }) 1024 0).map fun l =>
            (told E ρ s quick l, ({ t.1 with memo := ((rnd, bytesOf μ), l) :: t.1.memo },
              (l.map fun v => ({ μ := bytesOf μ }, v)).reverse ++ t.2))
    | _, _ => .ret (.seen [], t)
  | .again _ | .expose _ => Prog.fail
variable {G : Reg XQ Y}
noncomputable def signer (strong : Bool) (A : AdvQ G) (pats : List (List Nat)) (short : Prop) : QP (reg G) (MQ Nm) MA Bool :=
  (QP.ofProg (upH (hpt (keyAt E ρ s).pk))).bind fun tr =>
    ((land E pad A).via (sgn E pad ρ s pats short tr) (fun _ => []) ({}, [])).bind fun r => .ofProg (judge E ρ s strong r)
section
variable {β : Type} (pre : Nat → Nm → Orc β) (msk : β → Nat → Orc (Nat → Int))
noncomputable def comb (pats : List (List Nat)) (short : Prop) (tr : Y) (z : Both × MSt Nm β) (q : Cmd) : Orc (Ans × (Both × MSt Nm β)) :=
  ((sgn E pad ρ s pats short tr z.1 q).via (svc pre msk) z.2).map fun a => (a.1.1, (a.1.2, a.2))
theorem ev_served (h : XQ → Y) (strong : Bool) (A : AdvQ G) (pats : List (List Nat)) (short : Prop) (v : (reg G).V) :
    ev (R := reg G) h ind (served pre msk (signer E pad ρ s strong A pats short)) v =
      ev (R := reg G) h (fun a => judged E ρ s h strong (a.1, a.2.1)) ((land E pad A).via
        (comb E pad ρ s pre msk pats short (h (hpt (keyAt E ρ s).pk))) (fun _ => []) (({}, []), ⟨[], none, 0⟩)) v := by
  have e := via_via (sgn E pad ρ s pats short (h (hpt (keyAt E ρ s).pk))) (fun _ => []) (svc pre msk) (fun _ => [])
    (land E pad A) ({}, []) ⟨[], none, 0⟩
  unfold served signer
  rw [ev_map₀, QP.via_bind, QP.via_ofProg, ev_ofProg_bind, upH_via]
  show ev h _ (QP.via _ _ (QP.bind _ _) _) v = _
  rw [QP.via_bind]
  simp only [QP.via_ofProg]
  rw [ev_bind_ofProg]
  refine Eq.trans ?_ (congrArg (fun U => ev h _ U v) e).symm
  rw [ev_map₀]
  exact congrArg (fun g => ev h g _ v) (funext fun r => pv_judge ..)
/-- Without a key there is no win. -/
theorem short_nil (h : XQ → Y) (strong : Bool) (A : AdvQ G) (pats : List (List Nat)) (v : (reg G).V) :
    ev (R := reg G) h ind (served pre msk (signer E pad ρ s strong A pats True)) v ≤ 0 := by
  rw [ev_served]
  refine Rat.le_trans (Quant.ev_via_le (f' := comb E pad ρ s pre msk pats True (h (hpt (keyAt E ρ s).pk))) (u' := fun _ => [])
    (g' := fun _ => 0) h h (fun t t' => t' = t ∧ t.1.1.tr = none)
    (fun _ _ _ => rfl) (fun t t' q g g' k _ hg => ?_) (fun _ => Rat.le_refl) (fun a t t' k => ?_) _ ⟨rfl, rfl⟩ v)
    (le_of_eq' (ev_nil ..))
  · obtain ⟨rfl, k⟩ := k
    refine Quant.pv_rets (p := fun r => r.2.1.1.tr = none) ?_ h g g' fun b hb => hg b.1 b.2 b.2 ⟨rfl, hb⟩
    unfold comb
    cases q with
    | xof p =>
      simp only [sgn]
      cases Orc.known E pad p with
      | none => exact fun _ => k
      | some y => exact k
    | make =>
      simp only [sgn]
      split
      · exact k
      · exact k
    | sign g quick ext msg rnd =>
      simp only [sgn, k]
      exact k
    | again g => exact fun b => b.elim
    | expose g => exact fun b => b.elim
  · unfold judged
    simp only [k.2]
    split
    · next c _ => cases c
    · exact Rat.le_refl
/-- a, b, d: the costs of a query, of the start of a call and of a mask. -/
theorem budget_sgn {c : MQ Nm → Nat} {a b d : Nat} (ha : ∀ p, c (.xof p) = a) (hb : ∀ p, c (.begin p) = b) (hd : c .next = d)
    (pats short tr) (t : Both) (q : Cmd) :
    (sgn E pad ρ s pats short tr t q).Budget c (a * q.isXof + (a + b + (d + a) * 1024) * q.isSign) := by
  have H : ∀ p, (upH p).Budget c a := fun p => ha p ▸ budget_upH p
  cases q with
  | xof p =>
    refine Orc.budget_map ?_ _
    cases Orc.known E pad p with
    | none => exact (H p).mono (by simp [Cmd.isXof, Cmd.isSign])
    | some y => trivial
  | make =>
    simp only [sgn]
    split
    · trivial
    · split <;> trivial
  | sign g quick ext msg rnd =>
    simp only [sgn]
    split
    · split
      · trivial
      · refine (Prog.Budget.bind (n := a) (m := b + (d + a) * 1024) ?_ fun μ => ?_).mono (by simp [Cmd.isXof, Cmd.isSign]; omega)
        · split
          · trivial
          · exact H _
        · split
          · trivial
          · refine ⟨by rw [hb]; omega, fun _ => Orc.budget_map ((budget_upTo (b := d + a) _ (fun _ => ?_) 1024 0).mono
              (by rw [hb]; omega)) _⟩
            refine ⟨by rw [hd]; omega, fun y => ?_⟩
            cases y with
            | inl y => exact Sd.budget_fail _ _
            | inr y => exact Orc.budget_map ((H _).mono (by rw [hd]; omega)) _
    · trivial
  | again g => exact Sd.budget_fail _ _
  | expose g => exact Sd.budget_fail _ _
theorem budget_signer {c : MQ Nm → Nat} {a b d cq q n : Nat} (ha : ∀ p, c (.xof p) = a) (hb : ∀ p, c (.begin p) = b) (hd : c .next = d)
    (strong : Bool) {A : AdvQ G} (hA : A.Budget (fun q => a * q.isXof + (a + b + (d + a) * 1024) * q.isSign) cq n) (pats short) :
    (signer E pad ρ s strong A pats short).Budget c cq (n + 3 * a) := by
  have H : ∀ p, (upH p).Budget c a := fun p => ha p ▸ budget_upH p
  refine ((QP.Budget.ofProg (H _)).bind fun tr => (QP.Budget.via _ (budget_sgn E pad ρ s ha hb hd pats short tr)
    (land_budget E pad hA) _).bind (m := a + a) fun r => QP.Budget.ofProg ?_).mono (by omega)
  unfold judge
  split
  · exact (H _).bind fun μ => Orc.budget_map (H _) _
  · exact Sd.budget_fail _ _
end

attribute [local irreducible] upTo
noncomputable def combW (z : Both) (q : Cmd) : Orc (Ans × Both) :=
  ((wrap E pad (keyAt E ρ s) z.1 q).via (realStep (E.xa ρ) E.chal s) z.2).map fun a => (a.1.1, (a.1.2, a.2))
/-- make on given streams. -/
noncomputable def makeW (ss : List Bytes) (z : Both) : Orc (Ans × Both) :=
  let shown : List Ev := .reveal (rhoBytes ρ) :: ss.map fun s => .reveal (pattern s)
  if Short (ss.map Fips.halves) then .ret (.seen (.reveal [] :: shown ++ [.reply [] []]), ({ z.1 with made := true }, z.2)) else
  .ask (hpt (keyAt E ρ s).pk) fun tr => .ret
    (.seen (.reveal (low (keyAt E ρ s)) :: shown ++ [.reveal ((keyAt E ρ s).pk.drop 32), .reply (keyAt E ρ s).pk []]),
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
end MlDsa.Signer.Leaky.S
