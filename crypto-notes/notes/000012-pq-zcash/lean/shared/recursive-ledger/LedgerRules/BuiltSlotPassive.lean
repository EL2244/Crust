import LedgerRules.UniformMatching
import LedgerRules.PassiveAnchorsLemmas
import LedgerRules.SlotTallyVerdict
import LedgerRules.ParameterFloors
import LedgerRules.ExactTwins
/-! The built history slot on passive runs: PrivOn and Count under the design's leak and under L0 with the anchor's block, for orders with ends. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Criterion.PlanWorlds
open LedgerRules.PassiveSlot LedgerRules.ChainCircuits LedgerRules.BuiltQuadSlot LedgerRules.Criterion.PlanWorlds.PackKeyWords LedgerRules.Priv.TallyMatch List
open LedgerRules.Criterion.PaymentKeys hiding OW PkO inp_rel pkO_K
open LedgerRules.Criterion.TwoOrders hiding alt_eq blind2_K fineCell_K
open LedgerRules.Priv.DeliverySim hiding Fol Same Dials pasF tally_gives_verdict verdict_pub
open LedgerRules.Priv.DeliverySim.QuadFileSlot
section
variable {W : Type} [DecidableEq W] {o : Ops W} {l : W → W → Bool} {P : Par} {two : Bool} {d m : Nat} {fs fs' : Nat → List W}
  (ho : Gap.Ord o.lt) (hl : Gap.Ord l) (k : EndsFree (reO o l)) (p : ∀ w, fs w ~ fs' w)
include ho hl k p
theorem runQuad_lo {ka b j} : ∀ n go rs, runQuad o P two false d m fs ka b j go n = some rs →
    ∃ rs', runQuad (reO o l) P two false d m fs' ka b j go n = some rs' ∧ rs'.length = rs.length := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro go rs e
    cases n with
    | zero => rw [runQuad] at e ⊢; exact ⟨_, e, rfl⟩
    | succ w =>
      rw [runQuad] at e ⊢
      split at e
      · rw [ite_eq_left ‹_›]; exact ⟨_, e, rfl⟩
      · rw [ite_eq_right ‹_›]; simp only at e ⊢
        split at e
        · next q =>
          obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 e
          obtain ⟨t', ht', u⟩ := ih _ (Nat.lt_succ_of_le (nxt_le w)) _ t ht
          have out := seqQuad_excl o ho (sortW_sorted o ho _) q.1 q.2
          rw [ite_eq_left (by exact seqQuad_find (reO o l) hl ((k.1 _).2 (k.2 _ _ _)) _ _ (fun m => out ((sortW_perm o _).mem_iff.2
            ((p w).mem_iff.2 ((sortW_perm _ _).mem_iff.1 m)))) ((k.1 _).1 (k.2 _ _ _))), ht']
          exact ⟨_, rfl, by simp [u]⟩
        · cases e
theorem poolQuad_lo {n} : ∀ ys rs, poolQuad o P two false d m fs n ys = some rs →
    ∃ rs', poolQuad (reO o l) P two false d m fs' n ys = some rs' ∧ rs'.length = rs.length
  | [], _, e => ⟨_, e, rfl⟩
  | y :: ys, rs, e => by
    simp only [poolQuad, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e ⊢
    obtain ⟨a, ha, t, ht, rfl⟩ := e
    obtain ⟨t', ht', u⟩ := poolQuad_lo ys t ht
    split at ha
    · obtain ⟨a', ha', w⟩ := runQuad_lo ho hl k p _ _ _ ha
      exact ⟨_, ⟨a', (ite_eq_left ‹_›).trans ha', t', ht', rfl⟩, by simp [u, w]⟩
    · exact ⟨_, ⟨a, (ite_eq_right ‹_›).trans ha, t', ht', rfl⟩, by simp [u]⟩
end
theorem bloQuad {P two d m R} : TwoOrders.OrderedCore.BLo P (hQuad P two false d m R) EndsFree := fun ho hl k vs vs' ps rows p _ e => by
  simp only [hQuad, buildQuad, Option.bind_eq_some_iff, p.len] at e ⊢
  obtain ⟨rs, a, e⟩ := e
  obtain ⟨rs', a', u⟩ := poolQuad_lo ho hl k (set_perm p) _ _ a
  split at e <;> cases e
  exact ⟨_, rs', a', ite_eq_left (by omega)⟩
theorem verd_at {W} [DecidableEq W] {c : Core W} {E : Env W} {g} {A : Prop} (h : ∀ ms u m v e, (A ∨ onces g v.ev = true) → run E (World.start c) ms = some u → step E u m = some v → v.ev = e :: u.ev →
    fair .any u = true → pasv u.ev = true → noTwin (CoreLeakView.run g u.ev.reverse) = true → ((∃ a t op vs, m = .agg a t op vs) ∨ ∃ t vs, m = .mine t vs) →
    Vd g (CoreLeakView.run g u.ev.reverse) e) : VerdAt c E (fun y r => clsA g y r ∧ (A ∨ onces g (r :: y) = true)) fun y r => (kindE r == 8 || kindE r == 12) && verdict g y.reverse r == some (some true) :=
  fun ms u m v e r s a fr ⟨⟨n1, n2, n3, n4⟩, n5⟩ => by
  obtain ⟨e', _, a', _, k⟩ := step_said s; cases a.symm.trans a'
  have h := h ms u m v e (n5.imp_right fun n => by rw [a, onces, ← once_req]; exact n) r s a fr n1 (n2 _ (suffix_refl _)); have k := k.kind
  cases e with
  | agg a0 b d e f c =>
    have : verdict g u.ev.reverse (.agg a0 b d e f c) = _ := h (by cases m <;> cases k; exact .inl ⟨_, _, _, _, rfl⟩) c rfl
    show c = (verdict g u.ev.reverse (.agg a0 b d e f false) == _)
    cases c; rw [this]; rfl; rw [← show _ = verdict g u.ev.reverse (.agg a0 b d e f false) from n4]; erw [this]; rfl
  | block a0 b d e f hon c =>
    cases hon; cases n3
    have z : verdict g u.ev.reverse (.block a0 b d e f true c) = verdict g u.ev.reverse (.block 0 b 0 e [] true c) := by
      simp only [verdict, CoreLeakView.lowerEv, CoreLeakView.put?, ite_true]; split <;> split <;> rfl
    have : verdict g u.ev.reverse (.block 0 b 0 e [] true c) = _ := z.symm.trans (h (by cases m <;> cases k; exact .inr ⟨_, _, rfl⟩) c rfl)
    show c = (verdict g u.ev.reverse (.block 0 b 0 e [] true false) == _)
    cases c; rw [this]; rfl; rw [← show _ = verdict g u.ev.reverse (.block 0 b 0 e [] true false) from n4]; erw [this]; rfl
  | absorb _ _ _ b => cases b <;> rfl
  | _ => rfl
variable [Dm] {P : Par} {two : Bool} {R : Nat} {g : CoreLeakView.Dial} (h : P.QuadOk two false Dm.d Dm.m R) (D : DialOk g P)
  (dl : ∀ lt, StrictTotal lt → ends lt → Dials g lt P two R) {mde : Mode}
abbrev Wn {accts roles} (p : KP P (hx P two R) accts roles) : World (QuadFileSlot.cD p.lt P two R) := p.w
include h D dl
theorem lawQuad {B : List Ev → Bool} {L : Leak} (m : ∀ x, B x = true → inPas g x = true) (hp : ∀ x, B x = true → P.pend = false ∨ onces g x.reverse = true)
    (hk : ∀ C x y, B x = true → B y = true → x.length = y.length → LeakEq (L C x) (L C y) → HK g C x y) :
    (PrivOnO (designQuad P two false Dm.d Dm.m R) ends mde B L ∧ CountO (designQuad P two false Dm.d Dm.m R) ends mde B L) ∧
    WholeO (designQuad P two false Dm.d Dm.m R) ends mde B L := by
  have l := hQuad_plaw h.ok h.start
  have k : PkO P (hx P two R) := pkO_K (by rw [h.live.vt]; rfl)
  have oQ : ∀ {lt}, ends lt → EndsFree (symOps lt) := fun e => ⟨e, fun _ _ _ => nofun⟩
  have gd : ∀ {accts roles} {p : KP P (hx P two R) accts roles}, p.good mde B = true → fair mde p.w = true ∧ B p.x = true ∧ inPas g p.x = true := fun e => by
    simp only [Play.good, Bool.and_eq_true] at e; exact ⟨e.1.1.1, e.2, m _ e.2⟩
  have on : ∀ {accts roles} {p : KP P (hx P two R) accts roles}, p.good mde B = true → P.pend = false ∨ onces g p.w.ev = true := fun e => by
    have := hp _ (gd e).2.1; rwa [Play.x, reverse_reverse] at this
  have tw := fun {accts roles} (p : KP P (hx P two R) accts roles) kp (e : p.good mde B = true) => twin_H h.ok h.live.vt l bloQuad
    (fun lt t kl => verd_at (c := QuadFileSlot.cD lt P two R) (A := P.pend = false) fun _ _ _ _ _ => verdict_pub D (dl lt t kl.1)) p (oQ kp)
    (fun z y s => let k := inA_of (gd e).2.2 z y s; ⟨k.1, k.2.1, k.2.2, (on e).imp_right fun b => by rw [onces, once_req]; exact onces_suf s b⟩) (fairAny (gd e).1)
  have fo : ∀ {accts roles} (p : KP P (hx P two R) accts roles), ends p.lt ∧ p.good mde B = true → Fol accts roles g (Wn p) := fun p ⟨kp, e⟩ => by
    have c := (gd e).2.2; simp only [inPas, Bool.and_eq_true] at c
    exact (tally_gives_verdict D (dl _ p.ord kp) (on e) p.ok (by simpa only [pasv, Play.x, List.all_reverse] using c.1.1.1) (gd e).1 c.1.2).fol
  have nk : ∀ {accts roles} (p : KP P (hx P two R) accts roles), p.good mde B = true → p.w.hkeys = [] := fun p e =>
    (k _ _ p (inPas_cls (gd e).2.2).1 (inPas_cls (gd e).2.2).2).1
  suffices z : PasParts P (hx P two R) ends mde B L fun r p => QuadFileSlot.Same (Wn r) (Wn p) from
    ⟨z.uniform.law keeps_ends (admit_H h.live.vt l) fun x e => calm_disk (inPas_cls (m x e)).1, z.whole keeps_ends⟩
  refine ⟨k, fun x e => inPas_cls (m x e), fun _ _ p r kp kr e a => ?_,
    fun _ _ p kp e lt t kl => (tw p kp e).2 (fun j x u => (((k _ _ p (inPas_cls (gd e).2.2).1 (inPas_cls (gd e).2.2).2).2.2 j).2 x u).2) lt t (oQ kl),
    fun _ _ p q a b e n => ?_⟩
  · have t := (tw p kp e).1 r (oQ kr) a
    exact ⟨t.1, good_nm e t.1 (t.2.1 _), t.2.2.1, t.2.2.2⟩
  · obtain ⟨S, u, s⟩ := pasF D (fo p a) (fo q b) ⟨(nk p a.2).trans (nk q b.2).symm, by rw [nk p a.2]; exact nofun⟩
      (hk _ _ _ (gd a.2).2.1 (gd b.2).2.1 ((lens (p := p)).1.trans (n.trans (lens (p := q)).1.symm)) e)
    refine ⟨S, u, (lr_all2 (s _ _ _ _ (fo p a) (fo q b) rfl rfl (fun _ y e => ⟨y, e, rfl, rfl, rfl, rfl⟩) fun _ y e => ⟨y, e, rfl, rfl, rfl, rfl⟩).1).mono
      fun _ _ _ _ d => d.mono fun _ _ _ => Or.imp_right fun ⟨_, _, e, _⟩ => ?_, fun r r' c c' x x' m m' o =>
      lr_all2 ((s _ _ _ _ (fo r c) (fo r' c') (List.reverse_inj.1 x) (List.reverse_inj.1 x') m m').2 r.ord r'.ord o).2⟩
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e
    cases e; exact ⟨_, rfl⟩
end LedgerRules.Criterion.PlanWorlds
namespace LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Priv.DeliverySim LedgerRules.Priv.TallyMatch
/-- The slot hQuad with the tag unsplit (cv = false), on passive runs (the device), orders with ends. AccountVoids/TableOwnPrivacy treats the split tag of hB, on honest runs. R read rows stand for the dial K (reads pooled a cell) in the design's leak. Any class inside inPas
    (pend on: inPool), any leak that fixes the design's leak's matching -/
theorem passiveQuad {P two d m R} (h : P.QuadOk two false d m R) [fl : Flo P (hQuad P two false d m R)] (mde) {B : List Ev → Bool} {L : Leak} (s : ∀ x, B x = true → inPas (dialOf P two R) x = true)
    (hp : ∀ x, B x = true → P.pend = false ∨ onces (dialOf P two R) x.reverse = true)
    (hk : ∀ C x y, B x = true → B y = true → x.length = y.length → LeakEq (L C x) (L C y) → HK (dialOf P two R) C x y) :
    let D := designQuad P two false d m R; (PrivOnO D ends mde B L ∧ CountO D ends mde B L) ∧ WholeO D ends mde B L := by
  let _ : BuiltQuadSlot.Dm := ⟨d, m⟩
  have D := dial_ok (two := two) h.ok h.live.vt R
  have dl : ∀ lt, StrictTotal lt → ends lt → QuadFileSlot.Dials (dialOf P two R) lt P two R := fun lt t e => by
    have := (hQuad_start h.start).1; have := h.live.win; have : _ ∧ Ends (symOps lt) := ⟨h.start, e⟩
    constructor <;> first | assumption | exact fl.life | repeat' constructor
  exact PlanWorlds.lawQuad h D dl s hp hk
end LedgerRules.PassiveSlot
#print axioms LedgerRules.PassiveSlot.passiveQuad
