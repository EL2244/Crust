import Frm.SelShare
import Frm.PreAlgFill
namespace Frm.Pre.Lms
open Skel Skel.Prog Skel.Dist Comp Classical
variable {h p w : Nat} {V In HX HY Pt β : Type} (L : Lms h p w V In HX HY)

abbrev SQ (In HX : Type) := HX ⊕ (Nat × In)
abbrev SR (h p : Nat) (V HY : Type) := HY ⊕ Option (LSig h p V)
/-- H, and the signer with a fresh randomizer on a leaf that the adversary names. It records leaves and messages. -/
noncomputable def signer (x : Fin (2 ^ h) → Fin p → V) (s : List Nat × List In) : SQ In HX → Prog HX HY (SR h p V HY × (List Nat × List In))
  | .inl q => (call q).map fun y => (.inl y, s)
  | .inr (j, m) => if j < 2 ^ h ∧ j ∉ s.1 then .coin L.rand fun α => (L.sign x j α m).map fun σ => (.inr (some σ), (j :: s.1, m :: s.2))
      else .ret (.inr none, s)
/-- **Unforgeability of the stateful scheme** under a verifier: each leaf signs once, in an order that the adversary chooses. -/
noncomputable def euf (ver : Ver h p V In HX HY) (uY : List HY) (B : V → Prog (SQ In HX) (SR h p V HY) (In × LSig h p V)) : Rat :=
  L.seeds.E fun x => ((((B (L.root x)).via (L.signer x) ([], [])).bind fun r =>
    if r.1.1 ∈ r.2.2 then .ret false else ver (L.root x) r.1.1 r.1.2).out ⟨Table HX HY, .pure [], lazy uY⟩).Pr id

abbrev Out (h p w : Nat) (V : Type) := (Pl h p w → V) × Option (Pl h p w → V)
def pp (j : Nat) : V := if j < 2 ^ h then L.num j else L.v0
/-- Spread a signature over the places of the table, with one call of H. -/
def answer {τ : Type} (pk : V) (j : Nat) (m : In) (σ : LSig h p V) (t : τ) : Prog (SQ In HX) (SR h p V HY) (GA V (Out h p w V) HY × τ) :=
  .ask (.inl (L.pt pk (L.pp j) σ.α m)) fun a => match a with
    | .inl y => .ret (.inr (.inr (some (L.spread y σ))), t)
    | _ => Prog.fail
/-- Pre is answered with the index, and Fin with one call of the signer. A number beyond the tree reads nothing of the key. -/
noncomputable def impl (pk : V) (t : List Nat × List Nat) :
    GQ In HX → Prog (SQ In HX) (SR h p V HY) (GA V (Out h p w V) HY × (List Nat × List Nat))
  | .inl q => .ask (.inl q) fun a => match a with | .inl y => .ret (.inl y, t) | _ => Prog.fail
  | .inr (.inl j) => .ret (if j ∉ t.1 then (.inr (.inl (some (L.pp j))), (j :: t.1, t.2)) else (.inr (.inl none), t))
  | .inr (.inr (j, m)) => if j ∈ t.1 ∧ j ∉ t.2 then
      (if j < 2 ^ h then .ask (.inr (j, m)) fun a => match a with
          | .inr (some σ) => L.answer pk j m σ (t.1, j :: t.2)
          | _ => Prog.fail
        else .coin L.rand fun α => L.answer pk j m ⟨j, α, fun _ => L.v0, fun _ => L.v0⟩ (t.1, j :: t.2))
      else .ret (.inr (.inr none), t)
noncomputable def toEuf (B : SPb Pt V V → Prog (GQ In HX) (GA V (Out h p w V) HY) (In × LSig h p V)) (pk : V) :
    Prog (SQ In HX) (SR h p V HY) (In × LSig h p V) := ((B (.inl pk)).via (L.impl pk) ([], [])).map Prod.fst

section proof
variable (x : Fin (2 ^ h) → Fin p → V) (uY : List HY)
noncomputable def slotOf (j : Nat) (α : V) : V × (Pl h p w → V) := (L.pp j, withRand (L.sel.leaf j (L.key x)) α)
noncomputable def slots (al : Nat → Option V) : Nat → Option (V × (Pl h p w → V)) := fun j => (al j).map (L.slotOf x j)
theorem slots_put (al j α) : put (L.slots x al) j (some (L.slotOf x j α)) = L.slots x (put al j (some α)) := funext fun i => by
  by_cases e : i = j <;> simp [slots, put, e]
theorem pre_eq (j : Nat) : (L.sel.two Pt).pre ((L.sel.two Pt).leaf j (L.key x)) = L.rand.map (L.slotOf x j) := by
  show L.rand.map (fun α => (L.sel.leaf j (L.key x) .idx, withRand (L.sel.leaf j (L.key x)) α)) = _
  refine congrArg (fun f => L.rand.map f) (funext fun α => Prod.ext ?_ rfl)
  by_cases e : j < 2 ^ h <;> simp [slotOf, pp, Sel.two, sel, e, table]
def sigOf (j : Nat) (α : V) (y : HY) : LSig h p V := if j < 2 ^ h then L.sig x j α y else ⟨j, α, fun _ => L.v0, fun _ => L.v0⟩
theorem fin_eq (j : Nat) (α : V) (m : In) : (L.sel.two Pt).fin (L.key x) (L.slotOf x j α).1 (L.slotOf x j α).2 m =
    .ask (L.pt (L.root x) (L.pp j) α m) fun y => .ret (L.spread y (L.sigOf x j α y)) := by
  by_cases e : j < 2 ^ h
  · simp only [slotOf, pp, sigOf, e, if_true, show L.sel.leaf j (L.key x) = L.table (sk (L.key x)) j from if_pos e]
    exact (L.fin_sign (L.key x) e m).2 α
  · simp only [slotOf, sigOf, e, if_false, show L.sel.leaf j (L.key x) = fun _ => L.v0 from if_neg e]
    refine congrArg (Prog.ask _) (funext fun y => congrArg Prog.ret (Prod.ext (funext fun q => ?_) (congrArg some (funext fun q => ?_))))
    · cases q <;> rfl
    · cases q <;> simp [Sel.proj, withRand, sel]
noncomputable def up : Step ((List Nat × List In) × Table HX HY) (SQ In HX) (SR h p V HY) := wrap (L.signer x) (lazy uY)
theorem up_hash (s τ q G) : (L.up x uY (s, τ) (.inl q)).E G = (lazy uY τ q).E fun r => G (.inl r.1, (s, r.2)) := by
  simp only [up, E_wrap, signer, E_run_map, E_call]
theorem E_answer {τ' : Type} (pk j m σ) (t : τ') (s τ G) : ((L.answer pk j m σ t).run (L.up x uY) (s, τ)).E G =
    (lazy uY τ (L.pt pk (L.pp j) σ.α m)).E fun r => G ((.inr (.inr (some (L.spread r.1 σ))), t), (s, r.2)) := by
  simp only [answer, E_ask, up_hash, E_ret]
structure Rel (b : Nat → Option V) (u dr us : List Nat) (sg : List In) (s : List Nat × List In) : Prop where
  nd : u.Nodup
  dr : ∀ j, j ∈ dr ↔ j ∈ us ∨ j ∈ u
  b : ∀ j, b j ≠ none ↔ j ∈ us
  u : ∀ j ∈ u, j ∉ us
  us : s.1 ⊆ us
  sg : s.2 ⊆ sg
theorem defer (g : β → List In → Table HX HY → Rat) (g0 : ∀ a l τ, 0 ≤ g a l τ) (g1 : ∀ a l l' τ, l' ⊆ l → g a l τ ≤ g a l' τ)
    (T : Prog (GQ In HX) (GA V (Out h p w V) HY) β) : ∀ b u dr us sg s τ, Rel b u dr us sg s →
    ((fillS L.rand b u).E fun al => (T.run (lo (L.sel.two Pt) uY (L.key x)) ((L.slots x al, us, sg), τ)).E
      fun r => g r.1 r.2.1.2.2 r.2.2) ≤
    (T.run (wrap (L.impl (L.root x)) (L.up x uY)) ((dr, us), (s, τ))).E fun r => g r.1 r.2.2.1.2 r.2.2.2 := by
  induction T with
  | ret a => intro b u dr us sg s τ R; simp only [E_ret]; exact E_le_const _ (g0 ..) fun _ _ => g1 _ _ _ _ R.sg
  | coin d k ih => intro b u dr us sg s τ R; simp only [E_coin]; rw [E_comm]; exact E_mono _ fun z => ih z _ _ _ _ _ _ _ R
  | ask q k ih =>
    intro b u dr us sg s τ R
    simp only [E_ask, E_wrap]
    have sl : ∀ j, j ∉ u → ∀ al, (fillS L.rand b u).Supp al → L.slots x al j = (b j).map (L.slotOf x j) := fun j c al a => by
      rw [slots, fill_off _ c a]
    rcases q with q | j | ⟨j, m⟩
    · simp only [lo_hash, impl, E_ask, up_hash, E_ret]; rw [E_comm]; exact E_mono _ fun r => ih _ _ _ _ _ _ _ _ R
    · simp only [impl, E_ret]
      by_cases c : j ∈ dr
      · rw [if_neg (fun z => z c)]
        refine Rat.le_trans (E_mono_supp fun al a => le_of_eq' ?_) (ih (.inr (.inl none)) _ _ _ _ _ _ _ R)
        have : L.slots x al j ≠ none := by
          by_cases cu : j ∈ u
          · intro z
            have := eq_zero_of_E_le_zero (fillS L.rand b u) (f := fun al => ind (decide (al j = none))) (fun _ => ind_nonneg _)
              (by rw [fill_pull _ _ cu]; exact E_le_const _ Rat.le_refl fun _ _ => E_le_const _ Rat.le_refl fun _ _ => by simp [put]) al a
            simp [slots] at z; simp [z] at this
          · rw [sl j cu al a]; simpa using (R.b j).2 (((R.dr j).1 c).resolve_right cu)
        simp only [lo, E_wrap, oracles, if_neg this, E_ret]
      · have cu : j ∉ u := fun z => c ((R.dr j).2 (.inr z))
        have cs : j ∉ us := fun z => c ((R.dr j).2 (.inl z))
        rw [if_pos c]
        refine Rat.le_trans (E_mono_supp fun al a => le_of_eq' ?_) (Rat.le_trans (le_of_eq' (E_fill_cons _ b j u _).symm)
          (ih (.inr (.inl (some (L.pp j)))) b (j :: u) (j :: dr) us sg s τ ⟨List.nodup_cons.2 ⟨cu, R.nd⟩, fun i => by
            simp only [List.mem_cons, R.dr]; grind, R.b, fun i hi => (List.mem_cons.1 hi).elim (· ▸ cs) (R.u i), R.us, R.sg⟩))
        rw [lo_pre _ _ _ _ _ _ j (by
          show L.slots x al j = none; rw [sl j cu al a, not_not.1 (mt (R.b j).1 cs)]; rfl), pre_eq, E_map]
        exact E_congr _ fun α => by rw [← slots_put]; rfl
    · simp only [impl]
      by_cases cu : j ∈ u
      · have cs := R.u j cu
        have R' : ∀ α s', s'.1 ⊆ j :: us → s'.2 ⊆ m :: sg → Rel (put b j (some α)) (u.erase j) dr (j :: us) (m :: sg) s' :=
          fun α s' a1 a2 => ⟨R.nd.erase j, fun i => by
            simp only [List.mem_cons, R.dr, R.nd.mem_erase_iff]; by_cases e : i = j <;> simp [e, cu], fun i => by
            by_cases e : i = j <;> simp [put, e, ← R.b], fun i hi => by
            have := R.nd.mem_erase_iff.1 hi; simp [this.1, R.u i this.2], a1, a2⟩
        have key : ∀ α s', s'.1 ⊆ j :: us → s'.2 ⊆ m :: sg →
            ((fillS L.rand b (u.erase j)).E fun al => (lo (L.sel.two Pt) uY (L.key x) ((L.slots x (put al j (some α)), us, sg), τ)
              (.inr (.inr (j, m)))).E fun r => ((k r.1).run (lo (L.sel.two Pt) uY (L.key x)) r.2).E fun r => g r.1 r.2.1.2.2 r.2.2) ≤
            (lazy uY τ (L.pt (L.root x) (L.pp j) α m)).E fun r => ((k (.inr (.inr (some (L.spread r.1 (L.sigOf x j α r.1)))))).run
              (wrap (L.impl (L.root x)) (L.up x uY)) ((dr, j :: us), (s', r.2))).E fun r => g r.1 r.2.2.1.2 r.2.2.2 := fun α s' a1 a2 => by
          rw [E_congr _ fun al => lo_fin (L.sel.two Pt) uY (L.key x) (L.slots x (put al j (some α)), us, sg) τ _ j m
            (z := L.slotOf x j α) (by simp [slots, put]) cs]
          simp only [fin_eq, E_ask, E_ret]
          rw [E_comm]
          refine E_mono _ fun r => Rat.le_trans (le_of_eq' ?_) (ih _ _ _ _ _ _ _ r.2 (R' α s' a1 a2))
          rw [fill_put L.rand b (some α) (R.nd.not_mem_erase (a := j))]
        rw [fill_pull _ _ cu, E_comm, if_pos ⟨(R.dr j).2 (.inr cu), cs⟩]
        by_cases e : j < 2 ^ h
        · simp only [e, if_true, E_ask, up, E_wrap, signer, true_and, if_pos (mt (R.us (a := j)) cs), E_coin, E_run_map, sign, E_ret]
          refine E_mono _ fun α => Rat.le_trans (key α (j :: s.1, m :: s.2) (List.cons_subset_cons _ R.us)
            (List.cons_subset_cons _ R.sg)) (le_of_eq' ?_)
          rw [show L.pp j = L.num j from if_pos e]
          refine E_congr_supp fun r hr => ?_
          refine Eq.trans ?_ (L.E_answer x uY _ _ _ _ _ _ _ _).symm
          rw [E_lazy_some (y := r.1) (by rw [show L.pp j = L.num j from if_pos e]; exact (Run.lazy_ext hr).1), sigOf, if_pos e]
          rfl
        · simp only [e, if_false, E_coin, E_answer]
          refine E_mono _ fun α => Rat.le_trans (key α s (List.subset_cons_of_subset _ R.us) (List.subset_cons_of_subset _ R.sg))
            (le_of_eq' ?_)
          simp only [sigOf, e, if_false]
      · rw [if_neg fun z => cu (((R.dr j).1 z.1).resolve_left z.2), E_ret]
        refine Rat.le_trans (E_mono_supp fun al a => le_of_eq' ?_) (ih (.inr (.inr none)) _ _ _ _ _ _ _ R)
        simp only [lo, E_wrap, oracles, sl j cu al a]
        cases y : b j with
        | none => simp only [Option.map, E_ret]
        | some α => simp only [Option.map, if_neg (not_not.2 ((R.b j).1 (by simp [y]))), E_ret]
end proof

/-- **For LMS and XMSS the game with presignatures is bounded by the game of the stateful scheme**: the index is known in advance, and the
randomizer may be drawn at signing. The verifier is arbitrary. -/
theorem pre_le_euf (ver : Ver h p V In HX HY) (uY : List HY)
    (B : SPb Pt V V → Prog (GQ In HX) (GA V (Out h p w V) HY) (In × LSig h p V)) :
    preEuf (L.sel.two Pt) (vf ver) uY B ≤ L.euf ver uY (L.toEuf B) := by
  rw [preEuf_eq]
  refine Rat.le_trans (le_of_eq' (E_map L.key L.seeds _)) (E_mono _ fun x => ?_)
  let g : In × LSig h p V → List In → Table HX HY → Rat := fun a l τ =>
    ((if a.1 ∈ l then Prog.ret false else ver (L.root x) a.1 a.2).run (lazy uY) τ).E fun z => ind z.1
  have d := L.defer (Pt := Pt) x uY g (fun _ _ _ => E_nonneg _ fun _ => ind_nonneg _) (fun a l l' τ e => by
    by_cases c : a.1 ∈ l
    · simp only [g, c, if_true, E_ret, ind_false]; exact E_nonneg _ fun _ => ind_nonneg _
    · simp only [g, c, mt (e (a := a.1)) c, if_false]; exact Rat.le_refl) (B (.inl (L.root x))) (fun _ => none) [] [] [] [] ([], []) []
    ⟨List.nodup_nil, by simp, by simp, by simp, by simp, by simp⟩
  rw [fillS, E_pure] at d
  refine Rat.le_trans d (le_of_eq' (Eq.symm ?_))
  refine (E_out _ _ _).trans ((E_pure _ _).trans ((E_run_bind _ _ _ _ _).trans ?_))
  refine (E_run_via (L.signer x) (lazy uY) _ _ _ fun r => g r.1 r.2.1.2 r.2.2).trans ?_
  refine (E_run_map _ _ _ _ _).trans ?_
  exact E_run_via (L.impl (L.root x)) (L.up x uY) _ _ _ fun r => g r.1 r.2.2.1.2 r.2.2.2

/-- **Whatever realizes the ideal execution of LMS with error δ is forged with probability at most δ plus the success of an explicit
adversary against the stateful scheme.** -/
theorem bound (ver : Ver h p V In HX HY) {A C : Type} {δ : Rat} (P : Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ [])
    {R : Res (SH Pt In HX) (SB (SPb Pt V V) HY) A C} {σ}
    (e : Realizes δ R σ (ideal (L.sel.prg Pt) P (fun _ => L.v0) uY (L.sel.src Pt n))) (T) :
    forge P true (vf ver) R T ≤ L.euf ver uY (L.toEuf (toPre ((σ.comp (simPre (L.sel.prg Pt) P mkS n selSim)).absorb T))) + δ :=
  Rat.le_trans (sel_bound L.sel P n hY (vf ver) e T) (Rat.add_le_add_right.2 (L.pre_le_euf ver uY _))
open Frm.Arr in
/-- **Threshold LMS and XMSS on a dealer of uniform Shamir sharings**: in each valid configuration of depth two without conditional
release, a forgery is a forgery against the stateful scheme under the same verifier. -/
theorem dealt (ver : Ver h p V In HX HY) {K : Type} [Lean.Grind.CommRing K] [Mod K V] {a : Arr} (hv : a.valid = true) (ho : a.cls.once = true)
    (hf : a.form ≠ .gated) (hd : a.cls.depthOne = false) (W : World a) (n : Nat) (h0 : L.v0 = 0)
    (E : Env a K (Pl h p w → V) (Pl h p w → V)) {uY : List HY} (hY : uY ≠ []) {u : List (Pl h p w → V)} (hn : u.Nodup)
    (hm : ∀ x, x ∈ u) (hV : ∀ lam n, a.eng = .macs lam n → Mac.Indep (E.keys lam) lam) (T) :
    let s := Dl.onDealer W E (L.sel.src _ n) (Dl.preBorn (L.sel.two (Fin a.N)) mkS n) (L.sel.prg (Fin a.N)) uY u (fun e => (hf e).elim)
      fun e => (hf e).elim
    forge (target a W) true (vf ver) s.R T ≤
      L.euf ver uY (L.toEuf (toPre ((s.σ.comp (simPre (L.sel.prg _) (target a W) mkS n selSim)).absorb T))) + (err a E 0 + 0) :=
  Rat.le_trans (pre_bound _ _ uY (sel_dealt L.sel hv ho hf hd W n h0 E hY hn hm hV) (vf ver) T) (Rat.add_le_add_right.2 (L.pre_le_euf ver uY _))
end Frm.Pre.Lms
