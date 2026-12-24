import Potluck.Single.RealTreePre
import Potluck.Single.Defer
/-! The real signer against the distinguisher for the seed tree in its real world. -/
namespace Faest.Single
open Prog hiding pure bind
open Ctx
variable {C : Ctx}
namespace RealTree

/-! ## The grinding answers are sampled with the presignature -/

def earlyPre (k : C.Key) (pk : PK C.P) (s : MidSt C) : Prog Sig.empty ((C.Pub × Token C) × MidSt C) :=
  (C.sampleUntil (2 ^ 32)).bind fun ans => midRun ((C.freshPresig k pk).bind fun p => .pure (p.pub, tokenOf p ans)) s

def earlyH (k : C.Key) (pk : PK C.P) : Handler (SignerSig C (Token C)) Sig.empty (MidSt C)
  | .ro q, s => midRun (ask (S := C.O) q) s
  | .pre, s => earlyPre k pk s
  | .fin t mu, s => .pure (midFin t mu s)

theorem earlyPre_eq (k : C.Key) (pk s f) : (earlyPre k pk s).expect f =
    (midRun ((C.freshPresig k pk).bind fun p => .pure (p.pub, p)) s).expect fun r =>
      (draw r.1.2).expect fun t => f ((r.1.1, t), r.2) := by
  simp only [earlyPre, draw, expect_bind, expect_midRun, wp_bind, wp_pure, expect_pure, wp_expect_comm]

theorem late_eq_early (k : C.Key) (pk strong) (A : C.PreForger) (s f) :
    ((play C C.Presig strong A pk).simulate (lateH k pk) s).expect f =
      ((play C (Token C) strong A pk).simulate (earlyH k pk) s).expect f :=
  defer (h := lateH k pk) (h' := earlyH k pk) draw (fun _ _ _ => rfl) (earlyPre_eq k pk)
    (fun p mu s f => expect_bind (draw p) (fun t => .pure (midFin t mu s)) f) strong A pk s f

/-! ## The hidden gate labels are not hashed -/

def Hidden (k : C.Key) (ms : List C.Masks) (q : Query) : Prop := ∃ m ∈ ms, HidM k m q

def Flagged (k : C.Key) (s : SimSt C) : Prop :=
  s.1.bad = true ∨ collide C s.2 = true ∨ ∃ q ∈ s.1.log, Hidden k s.2 q

def Agree (k : C.Key) (s : MidSt C) (t : SimSt C × Cache C.P.M) : Prop :=
  ¬ s.2 ∧ C.RelC (Hidden k t.1.2) s.1 t.1.1 t.2

theorem hidden_cons (k : C.Key) (m ms) : Hidden k (m :: ms) = fun q => Hidden k ms q ∨ HidM k m q := by
  funext q
  simp only [Hidden, List.mem_cons, exists_eq_or_imp]
  exact propext or_comm

theorem Flagged.frame {k : C.Key} {st st' : C.St} {ms} (h : Flagged k (st, ms)) (hf : C.Frame st st') :
    Flagged k (st', ms) :=
  h.imp (hf.2.2.2.1.trans ·) (.imp id fun ⟨q, hq, hd⟩ => ⟨q, hf.2.2.2.2 q hq, hd⟩)

theorem Flagged.cons {k : C.Key} {st : C.St} {ms} (h : Flagged k (st, ms)) (m) : Flagged k (st, m :: ms) :=
  h.imp id (.imp (fun h => Bool.or_eq_true_iff.2 (.inr h))
    fun ⟨q, hq, m', hm, hd⟩ => ⟨q, hq, m', List.mem_cons_of_mem _ hm, hd⟩)

theorem clash_of_hidM (hP : ParamsOK C.P) {k : C.Key} {m m' q} (h : HidM k m q) (h' : HidM k m' q) :
    m.clash C m' = true := by
  obtain ⟨e, he, l1, rfl⟩ := h
  obtain ⟨e', he', l2, h1⟩ := h'
  have hn := hP.nmult_lt
  obtain ⟨h2, rfl, h4⟩ := h5Input_inj (by omega) (by omega) (Query.mk.inj h1).2
  simp only [Masks.clash, Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
  refine ⟨h2, (_, _), List.mem_of_getElem (i := e) (h := by simp; omega) List.getElem_zip, ?_⟩
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l1, List.getElem?_eq_getElem l2] using h4

theorem lookup_table (t : Token C) (mu : C.Mu) (q : Query) : (table t mu).lookup q = (entries t mu).lookup q := by
  unfold table
  split
  · refine lookup_reverse ?_ q
    unfold KeysNodup entries
    rw [List.map_map, List.Nodup, List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij e
    simp only [List.length_zipIdx] at hi hj
    simp only [Function.comp, List.getElem_zipIdx, Nat.zero_add] at e
    have := gq'_inj (by omega) (by omega) e
    omega
  · rfl

def treeRO (q : Query) (s : SimSt C) : Prog C.O (C.Ans × SimSt C) :=
  (C.logged (ask (S := C.O)) q s.1).bind fun r => .pure (r.1, r.2, s.2)

def treeTok (k : C.Key) (pk : PK C.P) (s : SimSt C) : Prog C.O ((C.Pub × Token C) × SimSt C) :=
  (C.sampleUntil (2 ^ 32)).bind fun ans => (treePre k pk (openingOf C ans) s.1).bind fun r =>
    .pure ((r.1.1.pub, r.1.1, ans), r.2, r.1.2 :: s.2)

def treeH (k : C.Key) (pk : PK C.P) : Handler (SignerSig C (Token C)) C.O (SimSt C)
  | .ro q, s => treeRO q s
  | .pre, s => treeTok k pk s
  | .fin t mu, s => .pure ((t.1.a, sigOf C t mu), program C t mu s.1, s.2)

theorem treeH_eq (k : C.Key) (pk) :
    simSigner C (ask (S := C.O)) (fun lbl δ => C.treeReal (.tree lbl δ)) (treeDraft C k pk) pk = treeH k pk := by
  funext q s
  cases q with
  | ro q => rfl
  | pre => simp only [treeH, treeTok, treePre, treeStep, bind_assoc']; rfl
  | fin t mu => rfl

/-- One step of the simulation. -/
def Step {α : Type} (k : C.Key) (p : Prog Sig.empty (α × MidSt C)) (p' : Prog C.O (α × SimSt C)) (g : Cache C.P.M) : Prop :=
  SimLe (fun x y => x.1 = y.1.1 ∧ Agree k x.2 (y.1.2, y.2)) (fun y => Flagged k y.1.2) p (Faest.run p' g)

theorem step_ro {k : C.Key} {s t g} (h : Agree k s (t, g)) (q : Query) :
    Step k (midRun (ask (S := C.O) q) s) (treeRO q t) g := by
  unfold Step midRun treeRO
  rw [brun_bind, ← runL_ask]
  exact (simLe_logged h.2 _).bind (fun x y hy => SimLe.pure ⟨hy.1, h.1, hy.2.1⟩) fun y hy => Or.inr (.inr hy)

theorem step_pre (hC : C.OK) {k : C.Key} (pk) {s t g} (h : Agree k s (t, g)) :
    Step k (earlyPre k pk s) (treeTok k pk t) g := by
  intro f₁ f₂ b₁ b₂ hR hB
  change _ ≤ wp _ g f₂
  simp only [earlyPre, treeTok, expect_bind, expect_midRun, wp_bind, wp_pure, wp_sampleUntil]
  refine expect_mono _ fun ans => simLe_treePre hC k pk (openingOf C ans) h.2 _ _ (fun _ => b₁ _) (fun _ => b₂ _) ?_ ?_
  · rintro x y ⟨e, hr⟩
    refine hR _ _ ⟨by rw [e]; rfl, h.1, ?_⟩
    show C.RelC (Hidden k (y.1.1.2 :: t.2)) _ _ _
    rw [hidden_cons]; exact hr
  · rintro y (hy | ⟨q, ⟨m, hm, h1⟩, h2⟩)
    · refine hB _ (.inr (.inr ?_))
      show ∃ q ∈ y.1.2.log, Hidden k (y.1.1.2 :: t.2) q
      rw [hidden_cons]; exact hy
    · exact hB _ (.inr (.inl (Bool.or_eq_true_iff.2 (.inl
        (List.any_eq_true.2 ⟨m, hm, clash_of_hidM hC.params h2 h1⟩)))))

theorem step_fin {k : C.Key} {s t g} (h : Agree k s (t, g)) (u : Token C) (mu : C.Mu) :
    Step k (.pure (midFin u mu s)) (.pure ((u.1.a, sigOf C u mu), program C u mu t.1, t.2)) g := by
  by_cases hu : Used u.1.pub.ch2 u.1.a s.1
  · obtain ⟨q, h1, h2, h3⟩ := hu
    refine SimLe.of_bad _ (Or.inl ?_)
    show (program C u mu t.1).bad = true
    simp only [program, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact .inr ⟨q, defined_of_lookup h.2 (.inr (.inr h1)) h3, h1, h2⟩
  · refine SimLe.pure ⟨rfl, fun o => Or.elim o h.1 hu, fun q hq => ?_, h.2.hdTag, fun q a hq => ?_, h.2.logged⟩
    · show (table u mu ++ s.1).lookup q = ((entries u mu ++ t.1.prog).lookup q).or (g.lookup q)
      rw [List.lookup_append, List.lookup_append, lookup_table, h.2.view q hq, Option.or_assoc]
    · have hq : (entries u mu ++ t.1.prog).lookup q = some a := hq
      rw [List.lookup_append] at hq
      cases he : (entries u mu).lookup q with
      | none => rw [he] at hq; exact h.2.progTag q a hq
      | some b =>
        obtain ⟨_, _, e⟩ := List.mem_map.1 (mem_of_lookup he)
        rw [← (Prod.mk.inj e).1]; exact .inr (.inr rfl)

theorem flagged_ro {k : C.Key} {t} (h : Flagged k t) (q g) :
    All (fun y => Flagged k y.1.2) (Faest.run (treeRO q t) g) := by
  unfold treeRO
  rw [brun_bind, ← runL_ask]
  exact (frame_ask q t.1 g).bind fun y hy => Flagged.frame (ms := t.2) h hy

theorem flagged_pre {k : C.Key} {t} (h : Flagged k t) (pk g) :
    All (fun y => Flagged k y.1.2) (Faest.run (treeTok k pk t) g) := by
  unfold treeTok
  rw [all_run_bind]
  refine all_of_forall (fun r => ?_) _
  rw [brun_bind]
  exact (frame_treePre k pk (openingOf C r.1) t.1 r.2).bind fun y hy => (Flagged.frame (ms := t.2) h hy).cons _

theorem simLe_early (hC : C.OK) (k : C.Key) (pk) {α : Type} (X : Prog (SignerSig C (Token C)) α) :
    SimLe (fun x y => x.1 = y.1 ∧ Agree k x.2 y.2) (fun y => Flagged k y.2.1)
      (X.simulate (earlyH k pk) ([], False)) (X.simulate (comp (treeH k pk) lazyRO) (({}, []), [])) := by
  refine SimLe.simulate (R := Agree k) (bad := fun t => Flagged k t.1) ?_ ?_ X ?_
  · rintro q ⟨t, g⟩ h
    refine (all_comp (treeH k pk) q t g _).2 ?_
    cases q with
    | ro q => exact flagged_ro h q g
    | pre => exact flagged_pre h pk g
    | fin u mu => exact Or.imp (fun h => Bool.or_eq_true_iff.2 (.inl h)) id h
  · rintro q s ⟨t, g⟩ h - f₁ f₂ b₁ b₂ hR hB
    have : Step k (earlyH k pk q s) (treeH k pk q t) g := by
      cases q with
      | ro q => exact step_ro h q
      | pre => exact step_pre hC pk h
      | fin u mu => exact step_fin h u mu
    rw [expect_comp]
    exact this f₁ _ b₁ (fun _ => b₂ _) (fun x y hy => hR _ _ hy) fun y hy => hB _ hy
  · exact ⟨id, fun _ _ => rfl, fun _ ⟨_, h, _⟩ => (nomatch h), fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

theorem mem_gateKeys (hP : ParamsOK C.P) {k : C.Key} {s : SimSt C} (h : ∃ q ∈ s.1.log, Hidden k s.2 q) :
    k ∈ C.candidates (gateQueries C s) s.2 := by
  obtain ⟨q, hq, m, hm, e, he, -, rfl⟩ := h
  have := mem_candidates_H5 (log := gateQueries C s) (Nat.lt_trans he hP.nmult_lt) hm (List.mem_filter.2 ⟨hq, rfl⟩)
  rwa [xor3] at this

end RealTree
open RealTree

theorem realPlay_le (hC : C.OK) (strong) (A : C.PreForger) (k pk) (W : Outcome C → Prop) :
    wp (realPlay C strong A k pk) [] (fun r => ind (W r.1)) ≤
      wp (treePlay C C.treeReal strong A k pk) [] fun r => ind (W r.1.1 ∨ r.1.2.1.bad = true ∨
        collide C r.1.2.2 = true ∨ k ∈ C.candidates (gateQueries C r.1.2) r.1.2.2) := by
  refine Rat.le_trans (real_le_late k pk _ W) ?_
  rw [late_eq_early, treePlay, treeH_eq, wp_simulate]
  exact (simLe_early hC k pk _).ind_le (fun x y h w => .inl (h.1 ▸ w.resolve_right h.2.1))
    fun y h => .inr (Or.imp id (Or.imp id (mem_gateKeys hC.params)) h)

end Faest.Single
