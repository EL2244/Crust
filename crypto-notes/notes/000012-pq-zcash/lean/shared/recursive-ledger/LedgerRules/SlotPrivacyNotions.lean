import LedgerRules.PlainRunFormsFacts
import LedgerRules.SlotNameTable
import LedgerRules.StaticPrivacy
import LedgerRules.PublicCorrespond
import LedgerRules.RerunOrderFree
import LedgerRules.SlotFrameUnique
import LedgerRules.QuadSlotPrivacy
import LedgerRules.CountPerCoalition
/-! Any history slot that meets PLaw: Admit, the static half, Oblivious and the four notions; instance hQuad. -/
namespace LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Criterion.TwoOrders List
abbrev Ords := (Term → Term → Bool) → Prop
/-- Oblivious and PrivOn, for plays whose orders lie in ok -/
def ObliviousO (D : Design) (ok : Ords) : Prop := ∀ accts roles (p q : Play D accts roles), ok p.lt → ok q.lt →
  p.good .fresh noDisk = true → p.act = q.act → p.seen 1 = q.seen 1 →
  OEq p.lt q.lt (p.seen 1) (q.seen 1) → p.x = q.x ∧ p.w.view.map (·.wire Term.lt) = q.w.view.map (·.wire Term.lt)
def PrivOnO (D : Design) (ok : Ords) (mde : Mode) (P : List Ev → Bool) (L : Leak) : Prop := ∀ accts roles (p q : Play D accts roles),
  ok p.lt → ok q.lt → p.good mde P = true → q.good mde P = true → LeakEq (L roles p.x) (L roles q.x) →
  (OEq p.lt q.lt (p.seen 1) (q.seen 1) → ∃ q' : Play D accts roles, ok q'.lt ∧ q'.act = q.act ∧ q'.good mde P = true ∧
    LeakEq (L roles p.x) (L roles q'.x) ∧ OEq p.lt q'.lt (p.seen 0) (q'.seen 0)) ∧
  ∀ m0 m1, (m0.input.words ++ m1.input.words).all Term.wf = true → m0.formed (symEnv accts roles p.lt) p.w = true →
    m1.formed (symEnv accts roles q.lt) q.w = true → OEq p.lt q.lt (p.seen 0 [m0.input]) (q.seen 0 [m1.input]) →
    (step (symEnv accts roles p.lt) p.w m0).isSome = (step (symEnv accts roles q.lt) q.w m1).isSome
def FrO {D accts roles} (ok : Ords) (mde : Mode) (P : List Ev → Bool) (L : Leak) (p q : Play D accts roles) (d : Doc Term) : Prop :=
  ∃ r : Play D accts roles, ok r.lt ∧ r.act = q.act ∧ r.good mde P = true ∧ L roles r.x = L roles q.x ∧
    OEq p.lt r.lt (p.seen 0) (r.seen 0) ∧ r.seen 0 = d
def CountO (D : Design) (ok : Ords) (mde : Mode) (P : List Ev → Bool) (L : Leak) : Prop := ∀ accts roles (p q : Play D accts roles), ok p.lt → ok q.lt →
  p.good mde P = true → q.good mde P = true → LeakEq (L roles p.x) (L roles q.x) → OEq p.lt q.lt (p.seen 1) (q.seen 1) →
  ∃ f : Doc Term → Doc Term, (∀ d, FrO ok mde P L p p d → FrO ok mde P L p q (f d)) ∧
    ∀ d e, FrO ok mde P L p p d → FrO ok mde P L p p e → f d = f e → d = e
section
variable (D : Design) (ok : Ords) (mde : Mode) (P : List Ev → Bool) (L : Leak) (accts : List Acct) (roles : List Role)
/-- one coalition at a time -/
def PrivAtO : Prop := ∀ (p q : Play D accts roles),
  ok p.lt → ok q.lt → p.good mde P = true → q.good mde P = true → LeakEq (L roles p.x) (L roles q.x) →
  (OEq p.lt q.lt (p.seen 1) (q.seen 1) → ∃ q' : Play D accts roles, ok q'.lt ∧ q'.act = q.act ∧ q'.good mde P = true ∧
    LeakEq (L roles p.x) (L roles q'.x) ∧ OEq p.lt q'.lt (p.seen 0) (q'.seen 0)) ∧
  ∀ m0 m1, (m0.input.words ++ m1.input.words).all Term.wf = true → m0.formed (symEnv accts roles p.lt) p.w = true →
    m1.formed (symEnv accts roles q.lt) q.w = true → OEq p.lt q.lt (p.seen 0 [m0.input]) (q.seen 0 [m1.input]) →
    (step (symEnv accts roles p.lt) p.w m0).isSome = (step (symEnv accts roles q.lt) q.w m1).isSome
def CountAtO : Prop := ∀ (p q : Play D accts roles), ok p.lt → ok q.lt →
  p.good mde P = true → q.good mde P = true → LeakEq (L roles p.x) (L roles q.x) → OEq p.lt q.lt (p.seen 1) (q.seen 1) →
  ∃ f : Doc Term → Doc Term, (∀ d, FrO ok mde P L p p d → FrO ok mde P L p q (f d)) ∧
    ∀ d e, FrO ok mde P L p p d → FrO ok mde P L p p e → f d = f e → d = e
def PrivXO : Prop := ∀ (p q : Play D accts roles), ok p.lt → ok q.lt → p.good mde P = true → q.good mde P = true → LeakEq (L roles p.x) (L roles q.x) →
  OEq p.lt q.lt (p.seen 1) (q.seen 1) → ∃ q' : Play D accts roles, ok q'.lt ∧ q'.act = q.act ∧ q'.good mde P = true ∧ q'.x = q.x ∧ OEq p.lt q'.lt (p.seen 0) (q'.seen 0)
end
/-- the class is kept when an order is carried along a matching -/
def Keeps (ok : Ords) : Prop := ∀ lt S, BiU S → ok lt → ok (pull lt (back S))
variable {D : Design} {ok : Ords} {mde : Mode} {A : List Ev → Bool} {L : Leak}
theorem privOnO_all : PrivOnO D (fun _ => True) mde A L ↔ PrivOn D mde A L :=
  ⟨fun h a r p q x y l => ⟨fun e => let ⟨q', _, z⟩ := (h a r p q trivial trivial x y l).1 e; ⟨q', z⟩, (h a r p q trivial trivial x y l).2⟩,
   fun h a r p q _ _ x y l => ⟨fun e => let ⟨q', z⟩ := (h a r p q x y l).1 e; ⟨q', trivial, z⟩, (h a r p q x y l).2⟩⟩
theorem privXO_of [Keys D] {accts roles} (k : Keeps ok) (r : RerunO D ok) (s : StaticAt D mde A L accts roles) (nd : ∀ x, A x = true → noDisk x = true) :
    PrivXO D ok mde A L accts roles := by
  intro p q kp kq gp gq l e
  have g : ∀ {p : Play D accts roles}, p.good mde A = true → (fair mde p.w && !taped p.w && p.named) = true ∧ A p.x = true := Bool.and_eq_true_iff.1
  obtain ⟨S, u, z, last⟩ := s p q gp gq l e
  have o := pull_ord2 (lt := p.lt) u; have t := pull_ord p.ord (back S); have kl := k _ S u kp
  generalize pull p.lt (back S) = lt at o t kl
  have ag : ∀ a b, Der (· ∈ (q.seen 1).words) a → Der (· ∈ (q.seen 1).words) b → lt a b = q.lt a b := fun a b x y => by
    have m : ∀ a, a ∈ (q.seen 1).words → Lf (C2 (flip (Z (p.seen 1) (q.seen 1)))) a :=
      fun a m => let ⟨b, _, k⟩ := (oeq_pr e).flip.left a m; ⟨b, .base k⟩
    obtain ⟨a', x⟩ := x.lift m; obtain ⟨b', y⟩ := y.lift m
    rw [← (oeq_iff.1 e).2.2 _ _ _ _ x.flip y.flip]
    exact (o _ _ _ _ (x.flip.mono fun a b => z (a, b)) (y.flip.mono fun a b => z (a, b))).symm
  obtain ⟨q', e1, e2, e3, e4, e5, -, e6⟩ := r accts roles q lt (nd _ (g gq).2) t kq kl fun a b x y => ag a b (der_of_known x) (der_of_known y)
  refine ⟨q', e1 ▸ kl, e2, (good_eq e3 (e5 _) e4).trans gq, e3, e1 ▸ oeq_of u o ?_⟩
  · have old : PR (C2 S) (p.seen 1) (q.seen 1) := pr_iff.2 ⟨e.1, z⟩
    simp only [Play.seen, e4, e1, List.drop_zero, e6 lt t] at old ag ⊢
    generalize p.w.view = v at old last; generalize q.w.view = v0 at old last ag
    cases old with | cons i old =>
    refine .cons i ?_
    cases v <;> cases v0 <;> cases last
    · exact .nil
    · next d v d0 v0 hd _ =>
      have := wire_congr (d := .list v0) fun a x b y => ag a b
        (.base (List.mem_append_right _ (by rw [← Criterion.wire_list]; exact mem_wire.2 x)))
        (.base (List.mem_append_right _ (by rw [← Criterion.wire_list]; exact mem_wire.2 y)))
      rw [Criterion.wire_list, Criterion.wire_list] at this
      exact .cons (wire_pr t o hd) (this ▸ old)
theorem PrivXO.at {accts roles} (h : PrivXO D ok mde A L accts roles) (a : Admit D) (nd : ∀ x, A x = true → noDisk x = true) : PrivAtO D ok mde A L accts roles :=
  fun p q kp kq g g' l => ⟨fun e => let ⟨r, x0, x1, x2, x3, x4⟩ := h p q kp kq g g' l e; ⟨r, x0, x1, x2, x3 ▸ l, x4⟩,
    a accts roles p q (nd _ (good_fair g).2.2.2) (nd _ (good_fair g').2.2.2)⟩
theorem obliviousO_of (wi : ∀ lt, Wire (D Term (symOps lt))) (r : RerunO D ok) : ObliviousO D ok := fun accts roles p q kp kq gd a s e => by
  have up : ∀ x, Term.known (p.seen 1).words x = true → C2 (Z (p.seen 1) (q.seen 1)) x x := fun x k =>
    Cl.mono (fun a b ⟨m, z⟩ => by
      subst z; rw [← s]; obtain ⟨i, u⟩ := getElem?_of_mem m; exact .base (mem_of_getElem? ((getElem?_zip_eq_some (z := (a, a))).2 ⟨u, u⟩))) (der_of_known k)
  obtain ⟨⟨_, _, ms, w, ok⟩, rfl, b1, b2, b3, _, _, b4⟩ := r accts roles p q.lt (Bool.and_eq_true_iff.1 gd).2 q.ord kp kq
    fun x y u v => ((oeq_iff.1 e).2.2 _ _ _ _ (up x u) (up y v)).symm
  have n : p.ms.map Move.input = q.ms.map Move.input := by simpa using TwoOrders.list_inj (Doc.cons.inj s).1
  have b := b1.trans a
  obtain rfl : w = q.w := run_det (wi _) ms.reverse q.ms.reverse (by rw [reverse_reverse]; exact ok) (by rw [reverse_reverse]; exact q.ok)
    (by have := congrArg (reverse ·.1) b; simpa [Play.act, Play.x] using this) (by rw [map_reverse, map_reverse]; exact congrArg (reverse ·.2) b)
    (by rw [map_reverse, map_reverse]; exact congrArg reverse (b3.trans n))
  exact ⟨b2.symm, (b4 Term.lt ⟨Term.slt_irrefl, Term.slt_trans, fun a b => by
    cases u : Term.lt a b <;> cases v : Term.lt b a <;> simp; exact Term.slt_total a b u v⟩).symm⟩
theorem countAtO_of {accts roles} (u : ∀ p r : Play D accts roles, ok p.lt → ok r.lt → p.good mde A = true → r.act = p.act →
    OEq p.lt r.lt (p.seen 0) (r.seen 0) → r.seen 0 = p.seen 0) (h : PrivXO D ok mde A L accts roles) : CountAtO D ok mde A L accts roles :=
  fun p q kp kq g g' l e => by
  obtain ⟨r, x0, x1, x2, x3, x4⟩ := h p q kp kq g g' l e
  refine ⟨fun _ => r.seen 0, fun _ _ => ⟨r, x0, x1, x2, congrArg _ x3, x4, rfl⟩, ?_⟩
  rintro _ _ ⟨a, a0, a1, _, _, a3, rfl⟩ ⟨b, b0, b1, _, _, b3, rfl⟩ _
  rw [u p a kp a0 g a1 a3, u p b kp b0 g b1 b3]
section
variable {P : Par} {Hs : Hist} {Ok : OrdC} (hP : P.Ok) (hv : P.vt = .empty) (l : PLaw P Hs Ok)
include hv l
theorem admit_H : Admit (designH P Hs) := @PlanWorlds.admit_K _ _ l.weak hv
include hP
theorem rerun_H : RerunO (designH P Hs) fun lt => Ok (symOps lt) := by
  have e : emp P = P := by cases P; cases hv; rfl
  exact e ▸ TwoOrders.OrderedCore.rerun_emp (P := P) (e.symm ▸ hP) (e.symm ▸ l)
theorem oblivious_H : ObliviousO (designH P Hs) fun lt => Ok (symOps lt) := obliviousO_of (fun _ => core_wire _ P _ _ _ l.doc) (rerun_H hP hv l)
theorem parts_H (ow : P.own = false) : PlanWorlds.Parts P Hs :=
  have := l.weak
  ⟨fun _ _ _ g r => let ⟨F, S, M⟩ := PlanWorlds.forms_K hP ow g; ⟨F, PlanWorlds.table_design (Bool.and_eq_true_iff.1 g).2 r hP (hv ▸ rfl) l F S M⟩,
    fun _ _ p q g g' => PlanWorlds.pub_K hP.on hv p q (plain_disk (Bool.and_eq_true_iff.1 g).2) (plain_disk (Bool.and_eq_true_iff.1 g').2)⟩
/-- wide runs (law_wide) on any slot -/
theorem wide_H (ow : P.own = false) (k : Keeps fun lt => Ok (symOps lt)) {B : List Ev → Bool} {L : Leak} {a C}
    (m : ∀ x, B x = true → inPlain x = true ∧ rigid C x.reverse = true) (e : ∀ x, B x = true → L C x = shapeM C x) :
    PrivAtO (designH P Hs) (fun lt => Ok (symOps lt)) .fresh B L a C ∧ CountAtO (designH P Hs) (fun lt => Ok (symOps lt)) .fresh B L a C :=
  have h := privXO_of k (rerun_H hP hv l) ((PlanWorlds.static_wide (parts_H hP hv l ow) m).congr e) fun x h => plain_disk (m x h).1
  ⟨h.at (admit_H hv l) fun x h => plain_disk (m x h).1, countAtO_of (fun p r kp kr g => PlanWorlds.RigidPlain.unique_K hP hv l ow (rerun_H hP hv l) p r kp kr (wide_good m g).1 (wide_good m g).2) h⟩
end
/-- orders under which 0 is least and all-ones greatest, as on bytes -/
def ends : Ords := fun lt => Ends (symOps lt)
theorem ends_eq : (fun lt => EndsFree (symOps lt)) = ends := funext fun _ => propext ⟨(·.1), fun e => ⟨e, fun _ _ _ => nofun⟩⟩
theorem keeps_ends : Keeps ends := fun lt S u e x => by
  have b : ∀ k, back S (.num k) = .num k := fun k => back_eq u (.num k)
  have n : ∀ k, x ≠ .num k → back S x ≠ .num k := fun k a q => by
    unfold back at q; split at q
    · next h => exact a ((u _ _ _ _ h.choose_spec (.num k)).1 q)
    · exact a q
  exact ⟨fun a => Bool.or_eq_true_iff.2 (.inl (by erw [b]; exact (e _).1 (n _ a))), fun a => Bool.or_eq_true_iff.2 (.inl (by erw [b]; exact (e _).2 (n _ a)))⟩
/-- The built history slot (hQuad, hash not split), the device: Admit under every order, Oblivious under orders with ends; wide runs are in wideQuad -/
theorem privQuad {P two d m R} (h : P.QuadOk two false d m R) : Admit (designQuad P two false d m R) ∧ ObliviousO (designQuad P two false d m R) ends :=
  have l := hQuad_plaw h.ok h.start
  ⟨admit_H h.live.vt l, ends_eq ▸ oblivious_H h.ok h.live.vt l⟩
theorem wideQuad {P two d m R} (h : P.QuadOk two false d m R) (ow : P.own = false) {B : List Ev → Bool} {L : Leak} {a C}
    (s : ∀ x, B x = true → inPlain x = true ∧ rigid C x.reverse = true) (e : ∀ x, B x = true → L C x = shapeM C x) :
    PrivAtO (designQuad P two false d m R) ends .fresh B L a C ∧ CountAtO (designQuad P two false d m R) ends .fresh B L a C :=
  ends_eq ▸ wide_H h.ok h.live.vt (hQuad_plaw h.ok h.start) ow (ends_eq ▸ keeps_ends) s e
theorem quadOk_U {R} (two : Bool) : ({ (if two then Par.stdTwo else Par.stdLag) with own := false } : Par).QuadOk two false 13 8 R := by
  cases two <;> exact ⟨by constructor <;> first | (intro _; rfl) | decide, ⟨rfl, by decide, by decide, by decide⟩, by simp only [hQuad]; decide, by decide⟩
end LedgerRules.PassiveSlot
#print axioms LedgerRules.PassiveSlot.privQuad
#print axioms LedgerRules.PassiveSlot.wideQuad
