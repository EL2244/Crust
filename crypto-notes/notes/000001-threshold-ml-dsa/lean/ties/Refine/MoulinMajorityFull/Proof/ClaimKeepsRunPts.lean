import Refine.MoulinMajorityFull.Proof.ClaimKeepsRunWire
import Refine.MoulinMajorityFull.Proof.JoinPointsRun
open Common.Hop Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {Q : Type} {R : Q → Type} {α σ : Type}

def augT (ans : (q : Q) → σ → Feed → (R q × σ × Feed) × List Point) : (q : Q) → σ × List Point → Feed →
    R q × (σ × List Point) × Feed :=
  fun q st f => let r := ans q st.1 f; (r.1.1, (r.1.2.1, st.2 ++ r.2), r.1.2.2)
theorem runCT_aug (ch : Pick) (ans : (q : Q) → σ → Feed → (R q × σ × Feed) × List Point) (p : Prog Q R α) (s : σ)
    (acc : List Point) (f : Feed) :
    runC ch (augT ans) p (s, acc) f = let y := runCT ch ans p s f; (y.1.1, (y.1.2.1, acc ++ y.2), y.1.2.2) := by
  induction p generalizing s acc f with
  | ret a => simp [runC, runCT]
  | ask q k ih => simp only [runC, runCT, augT]; rw [ih]; simp [List.append_assoc]
  | draw p k ih => simp only [runC, runCT]; rw [ih]
theorem runPT_aug (ch : Pick) (ans : (q : Q) → σ → Feed → (R q × σ × Feed) × List Point) (p : Prog Q R α) (s : σ)
    (acc : List Point) (f : Feed) :
    runP ch (augT ans) p (s, acc) f = let y := runPT ch ans p s f; (y.1.1, (y.1.2.1, acc ++ y.2), y.1.2.2) := by
  induction p generalizing s acc f with
  | ret a => simp [runP, runPT]
  | ask q k ih => simp only [runP, runPT, augT]; rw [ih]; simp [List.append_assoc]
  | @draw γ p k ih =>
    simp only [runP, runPT]
    split_ifs with h
    · rcases f with ⟨_ | ⟨x, u⟩, i⟩
      · exact ih _ _ _ _
      · exact ih _ _ _ _
    · exact ih _ _ _ _

theorem runCT_keepsU (ch : Pick) (ans : (q : Q) → σ → Feed → (R q × σ × Feed) × List Point)
    (hans : ∀ q s (u : List Sixty') n, ans q s ⟨u, n⟩ = (((ans q s ⟨[], n⟩).1.1, (ans q s ⟨[], n⟩).1.2.1,
      ⟨u, (ans q s ⟨[], n⟩).1.2.2.i⟩), (ans q s ⟨[], n⟩).2)) (p : Prog Q R α) (s : σ) (u : List Sixty') (n : ℕ) :
    runCT ch ans p s ⟨u, n⟩ = (((runCT ch ans p s ⟨[], n⟩).1.1, (runCT ch ans p s ⟨[], n⟩).1.2.1,
      ⟨u, (runCT ch ans p s ⟨[], n⟩).1.2.2.i⟩), (runCT ch ans p s ⟨[], n⟩).2) := by
  induction p generalizing s n with
  | ret a => rfl
  | ask q k ih =>
    have h0 := hans q s [] n
    have h1 := hans q s u n
    simp only [runCT]
    rw [h1]
    generalize ans q s ⟨[], n⟩ = r at h0 ⊢
    obtain ⟨⟨a, s1, fu, fi⟩, pts⟩ := r
    simp only [Prod.mk.injEq, Feed.mk.injEq] at h0
    obtain ⟨⟨-, -, rfl, -⟩, -⟩ := h0
    simp only
    rw [ih a s1 fi]
  | draw p k ih => simp only [runCT]; exact ih _ _ _

def ptAnsP {Z : Type} {V : Z → Type} (ans : (z : Z) → V z) : (z : Z) → List Z → Feed → V z × List Z × Feed :=
  fun z acc f => (ans z, acc ++ [z], f)
theorem runI_runCP {Z : Type} {V : Z → Type} (ans : (z : Z) → V z) (ch : Chooser) (p : Prog Z V α) (acc : List Z)
    (u : List Sixty') (i : ℕ) :
    runC (Packed ch) (ptAnsP ans) p acc ⟨u, i⟩ = ((runI ans ch p i).1, acc ++ (runI ans ch p i).2.2, ⟨u, (runI ans ch p i).2.1⟩) := by
  induction p generalizing acc i with
  | ret a => simp [runC, runI]
  | ask z k ih => simp only [runC, runI, ptAnsP]; rw [ih]; simp [List.append_assoc]
  | draw p k ih => simp only [runC, runI]; rw [ih]

section
variable {G : Setup} {β : Type}
abbrev topAnsP (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (ch : Chooser) :
    (q : Empty ⊕ (onBytesFed k last).Z) → List Point → Feed → Two Nothing (onBytesFed k last).V q × List Point × Feed :=
  viaAns (Packed ch) (viaAns (Packed ch) (ptAnsP X.pt) (toPointB k last)) raiseFn
abbrev srAnsP (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (ch : Chooser) :
    (y : Empty ⊕ ((safeFed k).comp (kemGame k)).Z) → List Point → Feed →
      Two Nothing ((safeFed k).comp (kemGame k)).V y × List Point × Feed :=
  reRight (V₀ := (above k last).V) (topAnsP k last X ch)
theorem keepsU_ptAnsP {Z : Type} {V : Z → Type} (ans : (z : Z) → V z) : KeepsU (ptAnsP ans) := fun _ _ _ _ => rfl
theorem keepsU_topAnsP (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (ch : Chooser) :
    KeepsU (topAnsP k last X ch) := by
  intro q s u n
  exact runC_keepsU (Packed ch) _ (fun q' s' u' n' => runC_keepsU (Packed ch) (ptAnsP X.pt) (keepsU_ptAnsP _) (toPointB k last q') s' u' n')
    (raiseFn q) s u n

theorem sr_levelP (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (ch : Chooser)
    (sec : SecretCall G) (sr : ((safeFed k).comp (kemGame k)).σ) (acc : List Point) (f : Feed) :
    let r := runC (Packed ch) (topAnsP k last X ch) (right (V₀ := (above k last).V) (((safeFed k).comp (kemGame k)).host sec sr)) acc f
    let r' := safeAtT k X (Packed ch) sec (sr.1.1, sr.2) ⟨sr.1.2, f.i⟩
    r.1.1 = r'.1.1 ∧ r.1.2 = ((r'.1.2.1.1, r'.1.2.2.u), r'.1.2.1.2) ∧ r.2.1 = acc ++ r'.2 ∧ r.2.2 = ⟨f.u, r'.1.2.2.i⟩ := by
  intro r r'
  have e1 := runC_right (Packed ch) (topAnsP k last X ch) (((safeFed k).comp (kemGame k)).host sec sr) acc f
  have e2 : ((safeFed k).comp (kemGame k)).host sec sr = (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((safeFed k).host sec sr.1).serve ((kemGame k).inner (safeFed k).V) sr.2 := rfl
  erw [e2, runC_map, runC_serve'] at e1
  have e3 : (safeFed k).host sec sr.1 = (fun r => (r.1.1, r.1.2, r.2)) <$> popFeed Sixty (sr.1.1.answer k true sec) sr.1.2 := rfl
  erw [e3, runC_map] at e1
  have hA0 : KeepsU (srAnsP k last X ch) := keepsU_reRight _ (keepsU_topAnsP k last X ch)
  have hS := serveAns_keepsU (Packed ch) (srAnsP k last X ch) hA0 ((kemGame k).inner (safeFed k).V)
  obtain ⟨p1, p2, p3, p4, p5⟩ := runC_popFeed (Packed ch) _ hS (sr.1.1.answer k true sec) (safe_uniform k _ _) sr.1.2 (sr.2, acc) f.u f.i
  obtain ⟨h1, h2, h3⟩ := runP_sim' (Packed ch) (serveAns (Packed ch) (srAnsP k last X ch) ((kemGame k).inner (safeFed k).V))
    (augT (safeAnsT k X (Packed ch))) id (by
      rintro (z | g) st f'
      · have e5 := runC_right (Packed ch) (srAnsP k last X ch) ((kemGame k).host z st.1) st.2 f'
        erw [ring_host_runC] at e5
        have e6 : (kemGame k).inner (safeFed k).V (.inl z) st.1 = right ((kemGame k).host z st.1) := rfl
        show (serveAns (Packed ch) (srAnsP k last X ch) ((kemGame k).inner (safeFed k).V) (.inl z) st f').1 = _ ∧ _
        simp only [serveAns]
        rw [e6]
        refine ⟨congrArg (fun A => A.1.1) e5, ?_, congrArg (fun A => A.2.2) e5⟩
        show (_, _) = (_, st.2 ++ [])
        rw [List.append_nil]
        exact Prod.ext (congrArg (fun A => A.1.2) e5) (congrArg (fun A => A.2.1) e5)
      · exact ⟨rfl, rfl, rfl⟩) (sr.1.1.answer k true sec) (sr.2, acc) ⟨sr.1.2, f.i⟩
  have hP := runPT_aug (Packed ch) (safeAnsT k X (Packed ch)) (sr.1.1.answer k true sec) sr.2 acc ⟨sr.1.2, f.i⟩
  have e1' : r = _ := e1
  rw [e1']
  refine ⟨(congrArg Prod.fst p1).trans ((congrArg Prod.fst h1).trans (congrArg (fun z => z.1.1) hP)), ?_, ?_, ?_⟩
  · exact Prod.ext (Prod.ext ((congrArg Prod.snd p1).trans ((congrArg Prod.snd h1).trans (congrArg (fun z => z.1.2) hP)))
      (p2.trans ((congrArg Feed.u h3).trans (congrArg (fun z => z.2.2.u) hP))))
      ((congrArg Prod.fst p3).trans ((congrArg Prod.fst h2).trans (congrArg (fun z => z.2.1.1) hP)))
  · exact (congrArg Prod.snd p3).trans ((congrArg Prod.snd h2).trans (congrArg (fun z => z.2.1.2) hP))
  · exact congrArg₂ Feed.mk p5 ((p4.trans ((congrArg Feed.i h3).trans (congrArg (fun z => z.2.2.i) hP))).trans rfl)

abbrev aboveAnsP (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (ch : Chooser) :=
  serveAns (Packed ch) (topAnsP k last X ch) (((safeFed k).comp (kemGame k)).inner (above k last).V)
abbrev wireAnsP (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (ch : Chooser) :=
  serveAns (Packed ch) (aboveAnsP k last X ch)
    (((vault (G := G) false (Party G → Bytes) (LayerOutput G β)).comp (core last)).inner (wire k (LayerOutput G β)).V)
theorem keepsU_aboveAnsP (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (ch : Chooser) :
    KeepsU (aboveAnsP k last X ch) := serveAns_keepsU _ _ (keepsU_topAnsP k last X ch) _

theorem sec_callP (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (ch : Chooser) (sec : SecretCall G)
    (w : GameState G) (sr : ((safeFed k).comp (kemGame k)).σ) (acc : List Point) (f : Feed) :
    let a := serveAns (Packed ch) (reRight (aboveAnsP k last X ch))
      ((core last).inner (vault (G := G) false (Party G → Bytes) (LayerOutput G β)).V) (.inl (.inr sec)) (w, (sr, acc)) f
    let b := safeAtT k X (Packed ch) sec (sr.1.1, sr.2) ⟨sr.1.2, f.i⟩
    a.1 = b.1.1 ∧ a.2.1 = (w, (((b.1.2.1.1, b.1.2.2.u), b.1.2.1.2), acc ++ b.2)) ∧ a.2.2 = ⟨f.u, b.1.2.2.i⟩ := by
  intro a b
  obtain ⟨h1, h2, h3, h4⟩ := sr_levelP k last X ch sec sr acc f
  exact ⟨h1, Prod.ext rfl (Prod.ext h2 h3), h4⟩

theorem core_callP (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (ch : Chooser) (bare : StepCall G)
    (w : GameState G) (s : ((safeFed k).comp (kemGame k)).σ × List Point) (f : Feed) :
    let a := serveAns (Packed ch) (reRight (aboveAnsP k last X ch))
      ((core last).inner (vault (G := G) false (Party G → Bytes) (LayerOutput G β)).V) (.inl (.inl bare)) (w, s) f
    let b := coreAtT X (Packed ch) bare w f
    a.1 = b.1.1 ∧ a.2.1 = (b.1.2.1, (s.1, s.2 ++ b.2)) ∧ a.2.2 = b.1.2.2 := by
  intro a b
  have e1 := runC_right (Packed ch) (reRight (aboveAnsP k last X ch)) ((core last).host (.inl bare) w) s f
  have e2 : (core last).host (.inl bare) w = (bare.answer w).via fun y => Prog.ask (Sum.inr y) Prog.ret := rfl
  erw [e2, runC_via] at e1
  have hc := runCT_aug (Packed ch) (fun (q : Ora) (_ : Unit) (f : Feed) => ((X.ora q, (), f), [(.inl q : Point)]))
    (bare.answer w) () s.2 f
  obtain ⟨g1, g2, g3⟩ := runC_sim' (Packed ch)
    (augT (fun (q : Ora) (_ : Unit) (f : Feed) => ((X.ora q, (), f), [(.inl q : Point)])))
    (fun z s f => runC (Packed ch) (reRight (reRight (aboveAnsP k last X ch))) (Prog.ask (Sum.inr z) Prog.ret) s f)
    (fun u => (s.1, u.2)) (fun z _ f' => ⟨rfl, rfl, rfl⟩) (bare.answer w) ((), s.2) f
  refine ⟨(congrArg (fun A => A.1.1) e1).trans ((congrArg Prod.fst g1).symm.trans (congrArg (fun z => z.1.1) hc)),
    Prod.ext ((congrArg (fun A => A.1.2) e1).trans ((congrArg Prod.snd g1).symm.trans (congrArg (fun z => z.1.2) hc)))
      ((congrArg (fun A => A.2.1) e1).trans (g2.symm.trans (congrArg (fun z => (s.1, z.2.1.2)) hc))),
    (congrArg (fun A => A.2.2) e1).trans (g3.symm.trans (congrArg (fun z => z.2.2) hc))⟩

theorem coreAtT_u (X : Tables) (ch : Pick) (bare : StepCall G) (w : GameState G) (u : List Sixty') (n : ℕ) :
    coreAtT X ch bare w ⟨u, n⟩ = (((coreAtT X ch bare w ⟨[], n⟩).1.1, (coreAtT X ch bare w ⟨[], n⟩).1.2.1,
      ⟨u, (coreAtT X ch bare w ⟨[], n⟩).1.2.2.i⟩), (coreAtT X ch bare w ⟨[], n⟩).2) := by
  simp only [coreAtT]
  rw [runCT_keepsU ch _ (fun _ _ _ _ => rfl)]

theorem vault_levelP (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (ch : Chooser) (y : Vault G)
    (vc : ((vault (G := G) false (Party G → Bytes) (LayerOutput G β)).comp (core last)).σ) (sr : ((safeFed k).comp (kemGame k)).σ)
    (acc : List Point) (f : Feed) :
    let r := wireAnsP k last X ch (.inl y) (vc, (sr, acc)) f
    let r' := vaultAtT k X (Packed ch) y (vc.2, sr.1.1, sr.2) ⟨sr.1.2, f.i⟩
    r.1 = r'.1.1 ∧ r.2.1 = (((), r'.1.2.1.1), (((r'.1.2.1.2.1, r'.1.2.2.u), r'.1.2.1.2.2), acc ++ r'.2)) ∧
      r.2.2 = ⟨f.u, r'.1.2.2.i⟩ := by
  intro r r'
  have e1 := runC_right (Packed ch) (aboveAnsP k last X ch)
    (((vault (G := G) false (Party G → Bytes) (LayerOutput G β)).comp (core last)).host y vc) (sr, acc) f
  have e2 : ((vault (G := G) false (Party G → Bytes) (LayerOutput G β)).comp (core last)).host y vc = (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((vault (G := G) false (Party G → Bytes) (LayerOutput G β)).host y vc.1).serve
        ((core last).inner (vault (G := G) false (Party G → Bytes) (LayerOutput G β)).V) vc.2 := rfl
  erw [e2, runC_map, runC_serve'] at e1
  have e3 : (vault (G := G) false (Party G → Bytes) (LayerOutput G β)).host y vc.1 =
      (·, ()) <$> (y.answer false).via fun yy => Prog.ask (Sum.inl yy) Prog.ret := rfl
  erw [e3, runC_map, runC_via] at e1
  have hk : KeepsU (fun (q : StepCall G ⊕ SecretCall G) (s : GameState G × ((safeFed k).comp (kemGame k)).σ × List Point) (f : Feed) =>
      runC (Packed ch) (serveAns (Packed ch) (reRight (aboveAnsP k last X ch))
        ((core last).inner (vault (G := G) false (Party G → Bytes) (LayerOutput G β)).V)) (Prog.ask (Sum.inl q) Prog.ret) s f) :=
    fun q s u n => serveAns_keepsU (Packed ch) _ (keepsU_reRight _ (keepsU_aboveAnsP k last X ch))
      ((core last).inner (vault (G := G) false (Party G → Bytes) (LayerOutput G β)).V) (.inl q) s u n
  have hu := runC_keepsU (Packed ch) _ hk (Vault.answer false y) (vc.2, sr, acc) f.u f.i
  obtain ⟨s1, s2⟩ := runC_sim (Packed ch)
    (fun (q : StepCall G ⊕ SecretCall G) (s : GameState G × ((safeFed k).comp (kemGame k)).σ × List Point) (f : Feed) =>
      runC (Packed ch) (serveAns (Packed ch) (reRight (aboveAnsP k last X ch))
        ((core last).inner (vault (G := G) false (Party G → Bytes) (LayerOutput G β)).V)) (Prog.ask (Sum.inl q) Prog.ret) s f)
    (augT (vaultAnsT k X (Packed ch)))
    (fun st fd => (((st.1, st.2.1.1.1, st.2.1.2), st.2.2), ⟨st.2.1.1.2, fd.i⟩)) (by
      rintro (bare | sec) ⟨w', sr', acc'⟩ fd
      · obtain ⟨c1, c2, c3⟩ := core_callP k last X ch bare w' (sr', acc') fd
        have ha : runC (Packed ch) (serveAns (Packed ch) (reRight (aboveAnsP k last X ch))
            ((core last).inner (vault (G := G) false (Party G → Bytes) (LayerOutput G β)).V))
            (Prog.ask (Sum.inl (Sum.inl bare)) Prog.ret) (w', sr', acc') fd =
            ((coreAtT X (Packed ch) bare w' fd).1.1, ((coreAtT X (Packed ch) bare w' fd).1.2.1, (sr', acc' ++ (coreAtT X (Packed ch) bare w' fd).2)),
              (coreAtT X (Packed ch) bare w' fd).1.2.2) := Prod.ext c1 (Prod.ext c2 c3)
        have hb : coreAtT X (Packed ch) bare w' fd = _ := coreAtT_u X (Packed ch) bare w' fd.u fd.i
        have hw := coreAtT_u X (Packed ch) bare w' sr'.1.2 fd.i
        have g1 : (coreAtT X (Packed ch) bare w' fd).1.1 = (coreAtT X (Packed ch) bare w' ⟨sr'.1.2, fd.i⟩).1.1 := by rw [hb, hw]
        have g2 : ((((coreAtT X (Packed ch) bare w' fd).1.2.1, sr'.1.1, sr'.2), acc' ++ (coreAtT X (Packed ch) bare w' fd).2),
            (⟨sr'.1.2, (coreAtT X (Packed ch) bare w' fd).1.2.2.i⟩ : Feed)) =
            ((((coreAtT X (Packed ch) bare w' ⟨sr'.1.2, fd.i⟩).1.2.1, sr'.1.1, sr'.2), acc' ++ (coreAtT X (Packed ch) bare w' ⟨sr'.1.2, fd.i⟩).2),
              (coreAtT X (Packed ch) bare w' ⟨sr'.1.2, fd.i⟩).1.2.2) := by rw [hb, hw]
        exact ⟨(congrArg Prod.fst ha).trans g1,
          (congrArg (fun z => (((z.2.1.1, z.2.1.2.1.1.1, z.2.1.2.1.2), z.2.1.2.2), (⟨z.2.1.2.1.1.2, z.2.2.i⟩ : Feed))) ha).trans g2⟩
      · obtain ⟨c1, c2, c3⟩ := sec_callP k last X ch sec w' sr' acc' fd
        have ha : runC (Packed ch) (serveAns (Packed ch) (reRight (aboveAnsP k last X ch))
            ((core last).inner (vault (G := G) false (Party G → Bytes) (LayerOutput G β)).V))
            (Prog.ask (Sum.inl (Sum.inr sec)) Prog.ret) (w', sr', acc') fd = (_, _, _) := Prod.ext c1 (Prod.ext c2 c3)
        exact ⟨congrArg Prod.fst ha,
          congrArg (fun z => (((z.2.1.1, z.2.1.2.1.1.1, z.2.1.2.1.2), z.2.1.2.2), (⟨z.2.1.2.1.1.2, z.2.2.i⟩ : Feed))) ha⟩)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (Vault.answer false y) (vc.2, sr, acc) f
  have hV := runCT_aug (Packed ch) (vaultAnsT k X (Packed ch)) (Vault.answer false y) (vc.2, sr.1.1, sr.2) acc ⟨sr.1.2, f.i⟩
  have s2' := s2.trans (congrArg Prod.snd hV)
  refine ⟨(congrArg (fun z => z.1.1) e1).trans (s1.trans (congrArg Prod.fst hV)), (congrArg (fun z => (z.1.2, z.2.1)) e1).trans ?_,
    (congrArg (fun z => z.2.2) e1).trans (congrArg₂ Feed.mk (congrArg (fun z => z.2.2.u) hu) ((congrArg (fun z => z.2.i) s2').trans rfl))⟩
  exact Prod.ext (Prod.ext rfl (congrArg (fun z => z.1.1.1) s2')) (Prod.ext (Prod.ext (Prod.ext (congrArg (fun z => z.1.1.2.1) s2')
    (congrArg (fun z => z.2.u) s2')) (congrArg (fun z => z.1.1.2.2) s2')) (congrArg (fun z => z.1.2) s2'))

theorem lowerBy_pts (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (ch : Chooser) (x : ByteMove G)
    (b : Lower k last) (i : ℕ) :
    (lowerBy k last X ch x b i).2 = (wireAtT k X (Packed ch) x b.1.1 (b.1.2.2, b.2.1.1, b.2.2) ⟨b.2.1.2, i⟩).2 := by
  have e0 : (lowerBy k last X ch x b i).2 =
      (runI X.pt ch ((raise ((onBytesFed k last).host x b)).via (toPointB k last)) i).2.2 := by
    show (fedBy Sixty X.pt ch _ [] i).2.2 = _
    rw [fedBy_nil_runI]
  have e1 := runI_runCP X.pt ch ((raise ((onBytesFed k last).host x b)).via (toPointB k last)) [] [] i
  have e1s := congrArg (fun z => z.2.1) e1
  simp only [List.nil_append] at e1s
  rw [e0, ← e1s]
  rw [runC_via', raise_via, runC_via']
  have eC : (onBytesFed k last).host x b = (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((above k last).host x b.1).serve (((safeFed k).comp (kemGame k)).inner (above k last).V) b.2 := rfl
  rw [eC]
  erw [runC_map, runC_serve']
  have eD : (above k last).host x b.1 = (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((wire k (LayerOutput G β)).host x b.1.1).serve
        (((vault (G := G) false (Party G → Bytes) (LayerOutput G β)).comp (core last)).inner (wire k (LayerOutput G β)).V) b.1.2 := rfl
  erw [eD, runC_map, runC_serve']
  have eE : (wire k (LayerOutput G β)).host x b.1.1 = (Wires.answer k x b.1.1).via fun y => Prog.ask (Sum.inl y) Prog.ret := rfl
  erw [eE, runC_via']
  obtain ⟨s1, s2⟩ := runC_sim (Packed ch)
    (viaAns (Packed ch) (wireAnsP k last X ch) fun y => Prog.ask (Sum.inl y) Prog.ret)
    (augT (vaultAtT k X (Packed ch)))
    (fun st fd => (((st.1.2, st.2.1.1.1, st.2.1.2), st.2.2), ⟨st.2.1.1.2, fd.i⟩)) (by
      rintro q ⟨vc', sr', acc'⟩ fd
      obtain ⟨v1, v2, v3⟩ := vault_levelP k last X ch q vc' sr' acc' fd
      refine ⟨v1, ?_⟩
      have vf : (⟨(wireAnsP k last X ch (.inl q) (vc', sr', acc') fd).2.1.2.1.1.2,
          (wireAnsP k last X ch (.inl q) (vc', sr', acc') fd).2.2.i⟩ : Feed) =
          (vaultAtT k X (Packed ch) q (vc'.2, sr'.1.1, sr'.2) ⟨sr'.1.2, fd.i⟩).1.2.2 :=
        congrArg₂ Feed.mk (congrArg (fun z => z.2.1.1.2) v2) ((congrArg Feed.i v3).trans rfl)
      exact congrArg₂ Prod.mk (congrArg (fun z => ((z.1.2, z.2.1.1.1, z.2.1.2), z.2.2)) v2) vf)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (Wires.answer k x b.1.1) (b.1.2, b.2, []) ⟨[], i⟩
  have hV := runCT_aug (Packed ch) (vaultAtT k X (Packed ch)) (Wires.answer k x b.1.1) (b.1.2.2, b.2.1.1, b.2.2) [] ⟨b.2.1.2, i⟩
  have s3 := (congrArg (fun z => z.1.2) s2).trans (congrArg (fun z => z.2.1.2) hV)
  simp only [List.nil_append] at s3
  exact s3
end
end Refine.MoulinMajorityFull
