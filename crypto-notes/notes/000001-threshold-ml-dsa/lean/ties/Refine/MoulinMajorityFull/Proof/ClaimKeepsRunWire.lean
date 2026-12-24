import Refine.MoulinMajorityFull.Proof.ClaimKeepsRunBase
import Refine.MoulinMajorityFull.Proof.ClaimKeepsRunEval
open Common.Hop Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {β : Type}

def lowerBy (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (ch : Chooser) (x : ByteMove G)
    (b : Lower k last) (i : ℕ) : (x.Reply × Lower k last) × List Point :=
  let y := fedBy Sixty X.pt ch ((raise ((onBytesFed k last).host x b)).via (toPointB k last)) [] i
  (y.1, y.2.2)

theorem lowerAct_by (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (x : ByteMove G)
    (b : Lower k last) (l : List Point) (r : x.Reply) (b' : Lower k last) (l' : List Point)
    (h : LowerAct k last X x (b, l) r (b', l')) :
    ∃ ch : Chooser, Chooses ch ∧ ∃ pts, lowerBy k last X ch x b 0 = ((r, b'), pts) ∧ l' = l ++ pts := by
  obtain ⟨pts, hm, hl⟩ := h
  have hm' := hm
  rw [tracedAt_eq Sixty] at hm'
  obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff _ _ _).mp hm'
  obtain ⟨ch, hc, e2⟩ := fedDist_support Sixty _ _ [] 0 y hy
  refine ⟨ch, hc, pts, ?_, hl⟩
  unfold lowerBy
  rw [← e2]
  exact e

abbrev ptAns (X : Tables) : (z : Point) → Unit → Feed → z.Ans × Unit × Feed := ptAnsOf X.pt
abbrev topAns (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (ch : Chooser) :
    (q : Empty ⊕ (onBytesFed k last).Z) → Unit → Feed → Two Nothing (onBytesFed k last).V q × Unit × Feed :=
  viaAns (Packed ch) (viaAns (Packed ch) (ptAns X) (toPointB k last)) raiseFn

theorem ring_runC {Q₁ Q₂ σ₁ σ₂ : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} (k : Kit G) (ch : Pick)
    (a₁ : (q : Q₁) → σ₁ → Feed → R₁ q × σ₁ × Feed) (a₂ : (q : Q₂) → σ₂ → Feed → R₂ q × σ₂ × Feed)
    (x : KemCall G) (rg : KemState G) (s₁ : σ₁) (s₂ : σ₂) (f : Feed) :
    let y₁ := runC ch a₁ (KemCall.answer (Q := Q₁) (R := R₁) k false (fun _ => true) x rg) s₁ f
    let y₂ := runC ch a₂ (KemCall.answer (Q := Q₂) (R := R₂) k false (fun _ => true) x rg) s₂ f
    y₁.1 = y₂.1 ∧ y₁.2.1 = s₁ ∧ y₂.2.1 = s₂ ∧ y₁.2.2 = y₂.2.2 := by
  cases x with
  | enc h =>
    simp only [KemCall.answer]
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  | dec h ct => exact ⟨rfl, rfl, rfl, rfl⟩

theorem runC_lower {Z : Type} {V : Z → Type} {σ₁ α : Type} (ch : Pick)
    (a : (q : Empty ⊕ Z) → σ₁ → Feed → Two Nothing V q × σ₁ × Feed) (p : Prog Z V α) (s : σ₁) (f : Feed) :
    runC ch a (lower p) s f = runC ch (fun z s f => a (.inr z) s f) p s f := by
  induction p generalizing s f with
  | ret a => rfl
  | draw p k ih => exact ih _ _ _
  | ask z k ih => exact ih _ _ _

theorem ring_host_runC {σ₁ : Type} (k : Kit G) (ch : Pick)
    (a : (q : Empty ⊕ (kemGame k).Z) → σ₁ → Feed → Two Nothing (kemGame k).V q × σ₁ × Feed) (z : KemCall G) (s : KemState G)
    (st : σ₁) (f : Feed) :
    runC ch a ((kemGame k).host z s) st f = (((ringAt k ch z s f).1, (ringAt k ch z s f).2.1), st, (ringAt k ch z s f).2.2) := by
  show runC ch a (lower (KemCall.answer k false (fun _ => true) z s)) st f = _
  rw [runC_lower]
  obtain ⟨e1, e2, -, e4⟩ := ring_runC k ch (fun z s f => a (.inr z) s f)
    (fun e => e.elim : (q : Empty) → Unit → Feed → Nothing q × Unit × Feed) z s st () f
  exact Prod.ext e1 (Prod.ext e2 e4)

abbrev srAns (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (ch : Chooser) :
    (y : Empty ⊕ ((safeFed k).comp (kemGame k)).Z) → Unit → Feed → Two Nothing ((safeFed k).comp (kemGame k)).V y × Unit × Feed :=
  reRight (V₀ := (above k last).V) (topAns k last X ch)

theorem sr_level (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (ch : Chooser)
    (hsafe : ∀ (s : Safe G) (y : SecretCall G), SixtyUniform (s.answer k true y)) (sec : SecretCall G)
    (sr : ((safeFed k).comp (kemGame k)).σ) (f : Feed) :
    let r := runC (Packed ch) (topAns k last X ch) (right (V₀ := (above k last).V) (((safeFed k).comp (kemGame k)).host sec sr)) () f
    let r' := safeAt k X (Packed ch) sec (sr.1.1, sr.2) ⟨sr.1.2, f.i⟩
    r.1.1 = r'.1 ∧ r.1.2 = ((r'.2.1.1, r'.2.2.u), r'.2.1.2) ∧ r.2.2 = ⟨f.u, r'.2.2.i⟩ := by
  intro r r'
  have e1 := runC_right (Packed ch) (topAns k last X ch) (((safeFed k).comp (kemGame k)).host sec sr) () f
  have e2 : ((safeFed k).comp (kemGame k)).host sec sr = (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((safeFed k).host sec sr.1).serve ((kemGame k).inner (safeFed k).V) sr.2 := rfl
  erw [e2, runC_map, runC_serve'] at e1
  have e3 : (safeFed k).host sec sr.1 = (fun r => (r.1.1, r.1.2, r.2)) <$> popFeed Sixty (sr.1.1.answer k true sec) sr.1.2 := rfl
  erw [e3, runC_map] at e1
  have hA0 : KeepsU (srAns k last X ch) := by
    rintro (e | (g | e)) s u n
    · exact e.elim
    · rfl
    · exact e.elim
  have hS := serveAns_keepsU (Packed ch) (srAns k last X ch) hA0 ((kemGame k).inner (safeFed k).V)
  obtain ⟨p1, p2, p3, p4, p5⟩ := runC_popFeed (Packed ch) _ hS (sr.1.1.answer k true sec) (hsafe _ _) sr.1.2 (sr.2, ()) f.u f.i
  have hsim := runP_sim' (Packed ch) (serveAns (Packed ch) (srAns k last X ch)
      ((kemGame k).inner (safeFed k).V))
    (fun (q : KemCall G ⊕ Fun) (r : KemState G) (f : Feed) => match q with
      | .inl z => let w := ringAt k (Packed ch) z r f; ((w.1 : Two KemCall.Reply Fun.Ans (.inl z)), w.2.1, w.2.2)
      | .inr g => ((X.fn g : Two KemCall.Reply Fun.Ans (.inr g)), r, f))
    Prod.fst ?_ (sr.1.1.answer k true sec) (sr.2, ()) ⟨sr.1.2, f.i⟩
  · obtain ⟨h1, h2, h3⟩ := hsim
    have e1' : r = _ := e1
    rw [e1']
    refine ⟨(congrArg Prod.fst p1).trans (congrArg Prod.fst h1), Prod.ext (Prod.ext ((congrArg Prod.snd p1).trans
      (congrArg Prod.snd h1)) (p2.trans (congrArg Feed.u h3))) ((congrArg Prod.fst p3).trans h2),
      congrArg₂ Feed.mk p5 (p4.trans (congrArg Feed.i h3))⟩
  · rintro (z | g) st f'
    · have e5 := runC_right (Packed ch) (srAns k last X ch) ((kemGame k).host z st.1) st.2 f'
      erw [ring_host_runC] at e5
      show (serveAns (Packed ch) (srAns k last X ch) ((kemGame k).inner (safeFed k).V) (.inl z) st f').1 = _ ∧ _
      simp only [serveAns]
      have e6 : (kemGame k).inner (safeFed k).V (.inl z) st.1 = right ((kemGame k).host z st.1) := rfl
      rw [e6]
      exact ⟨congrArg (fun A => A.1.1) e5, congrArg (fun A => A.1.2) e5, congrArg (fun A => A.2.2) e5⟩
    · exact ⟨rfl, rfl, rfl⟩

abbrev aboveAns (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (ch : Chooser) :=
  serveAns (Packed ch) (topAns k last X ch) (((safeFed k).comp (kemGame k)).inner (above k last).V)
abbrev wireAns (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (ch : Chooser) :=
  serveAns (Packed ch) (aboveAns k last X ch)
    (((vault (G := G) false (Party G → Bytes) (LayerOutput G β)).comp (core last)).inner (wire k (LayerOutput G β)).V)

theorem keepsU_topAns (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (ch : Chooser) :
    KeepsU (topAns k last X ch) := by
  intro q s u n
  exact runC_keepsU (Packed ch) _ (fun q' s' u' n' => runC_keepsU (Packed ch) (ptAns X) (fun _ _ _ _ => rfl) (toPointB k last q') s' u' n')
    (raiseFn q) s u n
theorem keepsU_reRight {G' Z₀ Z σ : Type} {RG : G' → Type} {V₀ : Z₀ → Type} {V : Z → Type}
    (ans : (y : G' ⊕ Z₀ ⊕ Z) → σ → Feed → Two RG (Two V₀ V) y × σ × Feed) (h : KeepsU ans) : KeepsU (reRight ans) := by
  rintro (g | z) s u n
  · exact h _ _ _ _
  · exact h _ _ _ _
theorem keepsU_aboveAns (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (ch : Chooser) :
    KeepsU (aboveAns k last X ch) := serveAns_keepsU _ _ (keepsU_topAns k last X ch) _
theorem coreAt_u (X : Tables) (ch : Pick) (bare : StepCall G) (w : GameState G) (u : List Sixty') (n : ℕ) :
    coreAt X ch bare w ⟨u, n⟩ = ((coreAt X ch bare w ⟨[], n⟩).1, (coreAt X ch bare w ⟨[], n⟩).2.1,
      ⟨u, (coreAt X ch bare w ⟨[], n⟩).2.2.i⟩) := by
  simp only [coreAt]
  rw [runC_keepsU ch _ (fun _ _ _ _ => rfl)]

theorem sec_call (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (ch : Chooser)
    (hsafe : ∀ (s : Safe G) (y : SecretCall G), SixtyUniform (s.answer k true y)) (sec : SecretCall G) (w : GameState G)
    (sr : ((safeFed k).comp (kemGame k)).σ) (f : Feed) :
    let a := serveAns (Packed ch) (reRight (aboveAns k last X ch))
      ((core last).inner (vault (G := G) false (Party G → Bytes) (LayerOutput G β)).V) (.inl (.inr sec)) (w, (sr, ())) f
    let b := safeAt k X (Packed ch) sec (sr.1.1, sr.2) ⟨sr.1.2, f.i⟩
    a.1 = b.1 ∧ a.2.1 = (w, (((b.2.1.1, b.2.2.u), b.2.1.2), ())) ∧ a.2.2 = ⟨f.u, b.2.2.i⟩ := by
  intro a b
  obtain ⟨h1, h2, h3⟩ := sr_level k last X ch hsafe sec sr f
  exact ⟨h1, Prod.ext rfl (Prod.ext h2 rfl), h3⟩
theorem core_call (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (ch : Chooser) (bare : StepCall G)
    (w : GameState G) (s : ((safeFed k).comp (kemGame k)).σ × Unit) (f : Feed) :
    let a := serveAns (Packed ch) (reRight (aboveAns k last X ch))
      ((core last).inner (vault (G := G) false (Party G → Bytes) (LayerOutput G β)).V) (.inl (.inl bare)) (w, s) f
    let b := coreAt X (Packed ch) bare w f
    a.1 = b.1 ∧ a.2.1 = (b.2.1, s) ∧ a.2.2 = b.2.2 := by
  intro a b
  have e1 := runC_right (Packed ch) (reRight (aboveAns k last X ch))
    ((core last).host (.inl bare) w) s f
  have e2 : (core last).host (.inl bare) w = (bare.answer w).via fun y => Prog.ask (Sum.inr y) Prog.ret := rfl
  erw [e2, runC_via] at e1
  obtain ⟨g1, g2, g3⟩ := runC_sim' (Packed ch) (fun (q : Ora) (_ : Unit) (f : Feed) => (X.ora q, (), f))
    (fun z s f => runC (Packed ch) (reRight (reRight (aboveAns k last X ch))) (Prog.ask (Sum.inr z) Prog.ret) s f)
    (fun _ => s) (fun z _ f' => ⟨rfl, rfl, rfl⟩) (bare.answer w) () f
  exact ⟨(congrArg (fun A => A.1.1) e1).trans (congrArg Prod.fst g1.symm),
    Prod.ext ((congrArg (fun A => A.1.2) e1).trans (congrArg Prod.snd g1.symm)) ((congrArg (fun A => A.2.1) e1).trans g2.symm),
    (congrArg (fun A => A.2.2) e1).trans g3.symm⟩

theorem vault_level (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (ch : Chooser)
    (hsafe : ∀ (s : Safe G) (y : SecretCall G), SixtyUniform (s.answer k true y)) (y : Vault G)
    (vc : ((vault (G := G) false (Party G → Bytes) (LayerOutput G β)).comp (core last)).σ) (sr : ((safeFed k).comp (kemGame k)).σ)
    (f : Feed) :
    let r := wireAns k last X ch (.inl y) (vc, (sr, ())) f
    let r' := vaultAt k X (Packed ch) y (vc.2, sr.1.1, sr.2) ⟨sr.1.2, f.i⟩
    r.1 = r'.1 ∧ r.2.1 = (((), r'.2.1.1), (((r'.2.1.2.1, r'.2.2.u), r'.2.1.2.2), ())) ∧ r.2.2 = ⟨f.u, r'.2.2.i⟩ := by
  intro r r'
  have e1 := runC_right (Packed ch) (aboveAns k last X ch)
    (((vault (G := G) false (Party G → Bytes) (LayerOutput G β)).comp (core last)).host y vc) (sr, ()) f
  have e2 : ((vault (G := G) false (Party G → Bytes) (LayerOutput G β)).comp (core last)).host y vc = (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((vault (G := G) false (Party G → Bytes) (LayerOutput G β)).host y vc.1).serve
        ((core last).inner (vault (G := G) false (Party G → Bytes) (LayerOutput G β)).V) vc.2 := rfl
  erw [e2, runC_map, runC_serve'] at e1
  have e3 : (vault (G := G) false (Party G → Bytes) (LayerOutput G β)).host y vc.1 =
      (·, ()) <$> (y.answer false).via fun yy => Prog.ask (Sum.inl yy) Prog.ret := rfl
  erw [e3, runC_map, runC_via] at e1
  have hk : KeepsU (fun (q : StepCall G ⊕ SecretCall G) (s : GameState G × ((safeFed k).comp (kemGame k)).σ × Unit) (f : Feed) =>
      runC (Packed ch) (serveAns (Packed ch) (reRight (aboveAns k last X ch))
        ((core last).inner (vault (G := G) false (Party G → Bytes) (LayerOutput G β)).V)) (Prog.ask (Sum.inl q) Prog.ret) s f) :=
    fun q s u n => serveAns_keepsU (Packed ch) _ (keepsU_reRight _ (keepsU_aboveAns k last X ch))
      ((core last).inner (vault (G := G) false (Party G → Bytes) (LayerOutput G β)).V) (.inl q) s u n
  have hu := runC_keepsU (Packed ch) _ hk (Vault.answer false y) (vc.2, sr, ()) f.u f.i
  obtain ⟨s1, s2⟩ := runC_sim (Packed ch)
    (fun (q : StepCall G ⊕ SecretCall G) (s : GameState G × ((safeFed k).comp (kemGame k)).σ × Unit) (f : Feed) =>
      runC (Packed ch) (serveAns (Packed ch) (reRight (aboveAns k last X ch))
        ((core last).inner (vault (G := G) false (Party G → Bytes) (LayerOutput G β)).V)) (Prog.ask (Sum.inl q) Prog.ret) s f)
    (fun (q : StepCall G ⊕ SecretCall G) (b : GameState G × Safe G × KemState G) (f : Feed) => match q with
      | .inl y => let w := coreAt X (Packed ch) y b.1 f; ((w.1 : Beneath G (.inl y)), (w.2.1, b.2), w.2.2)
      | .inr y => let w := safeAt k X (Packed ch) y b.2 f; ((w.1 : Beneath G (.inr y)), (b.1, w.2.1), w.2.2))
    (fun st fd => ((st.1, st.2.1.1.1, st.2.1.2), ⟨st.2.1.1.2, fd.i⟩)) (by
      rintro (bare | sec) st fd
      · obtain ⟨c1, c2, c3⟩ := core_call k last X ch bare st.1 st.2 fd
        have ha : runC (Packed ch) (serveAns (Packed ch) (reRight (aboveAns k last X ch))
            ((core last).inner (vault (G := G) false (Party G → Bytes) (LayerOutput G β)).V))
            (Prog.ask (Sum.inl (Sum.inl bare)) Prog.ret) st fd =
            ((coreAt X (Packed ch) bare st.1 fd).1, ((coreAt X (Packed ch) bare st.1 fd).2.1, st.2), (coreAt X (Packed ch) bare st.1 fd).2.2) :=
          Prod.ext c1 (Prod.ext c2 c3)
        have hb : coreAt X (Packed ch) bare st.1 fd = _ := coreAt_u X (Packed ch) bare st.1 fd.u fd.i
        have hw := coreAt_u X (Packed ch) bare st.1 st.2.1.1.2 fd.i
        have g2 : ((coreAt X (Packed ch) bare st.1 fd).2.1, st.2.1.1.1, st.2.1.2) = ((coreAt X (Packed ch) bare st.1
            ⟨st.2.1.1.2, fd.i⟩).2.1, st.2.1.1.1, st.2.1.2) ∧ (⟨st.2.1.1.2, (coreAt X (Packed ch) bare st.1 fd).2.2.i⟩ : Feed) =
            (coreAt X (Packed ch) bare st.1 ⟨st.2.1.1.2, fd.i⟩).2.2 := by
          rw [hb, hw]; exact ⟨rfl, rfl⟩
        exact ⟨(congrArg Prod.fst ha).trans ((congrArg Prod.fst hb).trans (congrArg Prod.fst hw).symm),
          (congrArg (fun z => ((z.2.1.1, z.2.1.2.1.1.1, z.2.1.2.1.2), (⟨z.2.1.2.1.1.2, z.2.2.i⟩ : Feed))) ha).trans
            (Prod.ext g2.1 g2.2)⟩
      · obtain ⟨c1, c2, c3⟩ := sec_call k last X ch hsafe sec st.1 st.2.1 fd
        have ha : runC (Packed ch) (serveAns (Packed ch) (reRight (aboveAns k last X ch))
            ((core last).inner (vault (G := G) false (Party G → Bytes) (LayerOutput G β)).V))
            (Prog.ask (Sum.inl (Sum.inr sec)) Prog.ret) st fd = (_, _, _) := Prod.ext c1 (Prod.ext c2 c3)
        exact ⟨congrArg Prod.fst ha,
          congrArg (fun z => ((z.2.1.1, z.2.1.2.1.1.1, z.2.1.2.1.2), (⟨z.2.1.2.1.1.2, z.2.2.i⟩ : Feed))) ha⟩) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (Vault.answer false y) (vc.2, sr, ()) f
  refine ⟨(congrArg (fun z => z.1.1) e1).trans s1, (congrArg (fun z => (z.1.2, z.2.1)) e1).trans ?_,
    (congrArg (fun z => z.2.2) e1).trans (congrArg₂ Feed.mk (congrArg (fun z => z.2.2.u) hu) (congrArg (fun z => z.2.i) s2))⟩
  exact Prod.ext (Prod.ext rfl (congrArg (fun z => z.1.1) s2)) (Prod.ext (Prod.ext (Prod.ext (congrArg (fun z => z.1.2.1) s2)
    (congrArg (fun z => z.2.u) s2)) (congrArg (fun z => z.1.2.2) s2)) rfl)

theorem lowerBy_wireAt (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (ch : Chooser)
    (hsafe : ∀ (s : Safe G) (y : SecretCall G), SixtyUniform (s.answer k true y)) (x : ByteMove G) (b : Lower k last) (i : ℕ) :
    let y := lowerBy k last X ch x b i
    let z := wireAt k X (fun n _ p => ch n p) x b.1.1 (b.1.2.2, b.2.1.1, b.2.2) ⟨b.2.1.2, i⟩
    y.1.1 = z.1 ∧ y.1.2 = ((z.2.1.1, ((), z.2.1.2.1)), ((z.2.1.2.2.1, z.2.2.u), z.2.1.2.2.2)) := by
  intro y z
  have e0 : y.1 = (runI X.pt ch ((raise ((onBytesFed k last).host x b)).via (toPointB k last)) i).1 := by
    show (fedBy Sixty X.pt ch _ [] i).1 = _
    rw [fedBy_nil_runI]
  obtain ⟨e1, -, -⟩ := runI_runC X.pt ch ((raise ((onBytesFed k last).host x b)).via (toPointB k last)) [] i
  rw [e1] at e0
  rw [runC_via', raise_via, runC_via'] at e0
  have eC : (onBytesFed k last).host x b = (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((above k last).host x b.1).serve (((safeFed k).comp (kemGame k)).inner (above k last).V) b.2 := rfl
  rw [eC] at e0
  erw [runC_map, runC_serve'] at e0
  have eD : (above k last).host x b.1 = (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((wire k (LayerOutput G β)).host x b.1.1).serve
        (((vault (G := G) false (Party G → Bytes) (LayerOutput G β)).comp (core last)).inner (wire k (LayerOutput G β)).V) b.1.2 := rfl
  erw [eD, runC_map, runC_serve'] at e0
  have eE : (wire k (LayerOutput G β)).host x b.1.1 = (Wires.answer k x b.1.1).via fun y => Prog.ask (Sum.inl y) Prog.ret := rfl
  erw [eE, runC_via'] at e0
  obtain ⟨s1, s2⟩ := runC_sim (Packed ch)
    (viaAns (Packed ch) (wireAns k last X ch) fun y => Prog.ask (Sum.inl y) Prog.ret)
    (vaultAt k X (Packed ch))
    (fun st fd => ((st.1.2, st.2.1.1.1, st.2.1.2), ⟨st.2.1.1.2, fd.i⟩)) (by
      rintro q ⟨vc', sr', ⟨⟩⟩ fd
      obtain ⟨v1, v2, v3⟩ := vault_level k last X ch hsafe q vc' sr' fd
      have vf : (⟨(wireAns k last X ch (.inl q) (vc', sr', ()) fd).2.1.2.1.1.2,
          (wireAns k last X ch (.inl q) (vc', sr', ()) fd).2.2.i⟩ : Feed) =
          (vaultAt k X (Packed ch) q (vc'.2, sr'.1.1, sr'.2) ⟨sr'.1.2, fd.i⟩).2.2 :=
        congrArg₂ Feed.mk (congrArg (fun z => z.2.1.1.2) v2) ((congrArg Feed.i v3).trans rfl)
      exact ⟨v1, congrArg₂ Prod.mk (congrArg (fun z => (z.1.2, z.2.1.1.1, z.2.1.2)) v2) vf⟩) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (Wires.answer k x b.1.1) (b.1.2, b.2, ()) ⟨[], i⟩
  have q1 := congrArg (fun z => z.1) e0
  have q2 := congrArg Prod.fst s1
  refine ⟨q1.trans q2, ?_⟩
  refine (congrArg (fun z => z.2) e0).trans ?_
  exact Prod.ext (Prod.ext (congrArg Prod.snd s1) (congrArg (fun z : (GameState G × Safe G × KemState G) × Feed => ((), z.1.1)) s2))
    (Prod.ext (Prod.ext (congrArg (fun z => z.1.2.1) s2) (congrArg (fun z => z.2.u) s2)) (congrArg (fun z => z.1.2.2) s2))

set_option maxRecDepth 8000 in
theorem wire_reply_closed (k : Kit G) (ws : Wires G) (c : ℕ) (cm pr : Bytes)
    (hc : ∀ l, ws.links[c]? = some l → l.isOpen = false) :
    Wires.answer k (.reply c cm pr) ws = Prog.ret (none, ws) := by
  cases h : ws.links[c]? with
  | none =>
    have ho : True := trivial
    simp [Wires.answer, MoulinMajority.act, h, Link.reply, need', ho, bind, OptionT.bind, OptionT.mk, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, OptionT.lift, failure, OptionT.fail, pure, OptionT.pure, StateT.pure, OptionT.run, StateT.run, Prog.bind]
  | some l =>
    have ho := hc l h
    simp [Wires.answer, MoulinMajority.act, h, Link.reply, need', ho, bind, OptionT.bind, OptionT.mk, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, OptionT.lift, failure, OptionT.fail, pure, OptionT.pure, StateT.pure, OptionT.run, StateT.run, Prog.bind]
set_option maxRecDepth 8000 in
theorem wire_stop_closed (k : Kit G) (ws : Wires G) (c : ℕ) (hc : ∀ l, ws.links[c]? = some l → l.isOpen = false) :
    Wires.answer k (.abort c) ws = Prog.ret (none, ws) := by
  cases h : ws.links[c]? with
  | none =>
    have ho : True := trivial
    simp [Wires.answer, MoulinMajority.act, h, Link.reply, need', ho, bind, OptionT.bind, OptionT.mk, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, OptionT.lift, failure, OptionT.fail, pure, OptionT.pure, StateT.pure, OptionT.run, StateT.run, Prog.bind]
  | some l =>
    have ho := hc l h
    simp [Wires.answer, MoulinMajority.act, h, Link.reply, need', ho, bind, OptionT.bind, OptionT.mk, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, OptionT.lift, failure, OptionT.fail, pure, OptionT.pure, StateT.pure, OptionT.run, StateT.run, Prog.bind]
theorem lowerAct_ret (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (x : ByteMove G)
    (b : Lower k last) (r0 : x.Reply) (hw : Wires.answer k x b.1.1 = Prog.ret (r0, b.1.1)) (l : List Point) (r : x.Reply)
    (b' : Lower k last) (l' : List Point) (h : LowerAct k last X x (b, l) r (b', l')) : r = r0 ∧ b' = b ∧ l' = l := by
  obtain ⟨pts, hm, hl⟩ := h
  have eE : (wire k (LayerOutput G β)).host x b.1.1 = Prog.ret (r0, b.1.1) := by
    have e : (wire k (LayerOutput G β)).host x b.1.1 = (Wires.answer k x b.1.1).via fun y => Prog.ask (Sum.inl y) Prog.ret := rfl
    rw [e, hw]; rfl
  have eD : (above k last).host x b.1 = Prog.ret (r0, b.1) := by
    show (fun r => (r.1.1, r.1.2, r.2)) <$> ((wire k (LayerOutput G β)).host x b.1.1).serve
      (((vault (G := G) false (Party G → Bytes) (LayerOutput G β)).comp (core last)).inner (wire k (LayerOutput G β)).V) b.1.2 = _
    rw [eE]; rfl
  have eC : (onBytesFed k last).host x b = Prog.ret (r0, b) := by
    show (fun r => (r.1.1, r.1.2, r.2)) <$> ((above k last).host x b.1).serve
      (((safeFed k).comp (kemGame k)).inner (above k last).V) b.2 = _
    rw [eD]; rfl
  have eP : (raise ((onBytesFed k last).host x b)).via (toPointB k last) = Prog.ret (r0, b) := by
    rw [eC]; rfl
  rw [eP] at hm
  simp only [tracedAt, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm
  exact ⟨rfl, rfl, by simpa using hl⟩
theorem lowerAct_reply_closed (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (c : ℕ)
    (cm pr : Bytes) (b : Lower k last) (hc : ∀ l, b.1.1.links[c]? = some l → l.isOpen = false) (l : List Point)
    (r : Option Bytes) (b' : Lower k last) (l' : List Point) (h : LowerAct k last X (.reply c cm pr) (b, l) r (b', l')) :
    r = none ∧ b' = b ∧ l' = l :=
  lowerAct_ret k last X (.reply c cm pr) b (none : Option Bytes) (wire_reply_closed k b.1.1 c cm pr hc) l r b' l' h
theorem lowerAct_stop_closed (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (c : ℕ)
    (b : Lower k last) (hc : ∀ l, b.1.1.links[c]? = some l → l.isOpen = false) (l : List Point)
    (r : Option Bytes) (b' : Lower k last) (l' : List Point) (h : LowerAct k last X (.abort c) (b, l) r (b', l')) :
    r = none ∧ b' = b ∧ l' = l :=
  lowerAct_ret k last X (.abort c) b (none : Option Bytes) (wire_stop_closed k b.1.1 c hc) l r b' l' h

section
variable {Q : Type} {R : Q → Type} {α γ : Type}
theorem su_bind (p : Prog Q R α) (f : α → Prog Q R γ) (hp : SixtyUniform p) (hf : ∀ a, SixtyUniform (f a)) :
    SixtyUniform (p.bind f) := by
  induction p with
  | ret a => exact hf a
  | ask q k ih => exact fun r => ih r (hp r)
  | draw p k ih => exact ⟨hp.1, fun b => ih b (hp.2 b)⟩
theorem su_bind' (p : Prog Q R α) (f : α → Prog Q R γ) (hp : SixtyUniform p) (hf : ∀ a, SixtyUniform (f a)) :
    SixtyUniform (p >>= f) := su_bind p f hp hf
theorem su_map (g : α → γ) (p : Prog Q R α) (hp : SixtyUniform p) : SixtyUniform (g <$> p) :=
  su_bind p _ hp fun _ => trivial
theorem su_fresh : SixtyUniform (fresh 64 : Prog Q R Bytes) := ⟨fun h => by cases h; exact HEq.rfl, fun _ => trivial⟩
theorem su_each (n : ℕ) (f : Fin n → Prog Q R α) (hf : ∀ i, SixtyUniform (f i)) : SixtyUniform (each n f) := by
  induction n with
  | zero => exact trivial
  | succ n ih => exact su_bind' _ _ (hf 0) fun a => su_bind' _ _ (ih _ fun i => hf i.succ) fun v => trivial
end

theorem su_source (k : Kit G) (s : Safe G) : SixtyUniform (s.source true) := by
  simp only [Safe.source, if_true]
  exact su_bind' _ _ su_fresh fun a => su_bind' _ _ (fun _ => trivial) fun u => trivial
theorem su_next (k : Kit G) (s : Safe G) (n : ℕ) : SixtyUniform (s.next true n) := by
  simp only [Safe.next, if_true]
  refine su_map _ _ ?_
  split_ifs
  · exact su_source k s
  · exact trivial
theorem safe_uniform (k : Kit G) (s : Safe G) (y : SecretCall G) : SixtyUniform (s.answer k true y) := by
  cases y <;> simp only [Safe.answer]
  case ask => exact fun _ => trivial
  case hash => exact fun _ => trivial
  case hedge => exact trivial
  case source => exact su_map _ _ (su_source k s)
  case nonce => exact su_next k s 64
  case seed => exact su_map _ _ (su_next k s 64)
  case enc h =>
    refine su_bind' _ _ (su_next k s 32) fun x => su_bind' _ _ ?_ fun o => ?_
    · cases h with
      | inl h => exact fun _ => trivial
      | inr _ => exact trivial
    · cases o <;> exact trivial
  case pair => exact su_bind' _ _ (fun _ => trivial) (fun _ => su_bind' _ _ (fun _ => trivial) (fun _ => su_bind' _ _ (fun _ => trivial) (fun _ => trivial)))
  case outside => exact su_bind' _ _ (fun _ => trivial) fun _ => su_map _ _ (fun _ => trivial)
  case run => exact su_map _ _ (fun _ => trivial)
  case tag => exact su_map _ _ (fun _ => trivial)
  case check => exact su_map _ _ (fun _ => trivial)
  case commitHash => exact su_map _ _ (fun _ => trivial)
  case onlinePad => exact su_map _ _ (fun _ => trivial)
  case draws x =>
    cases x.input with
    | none => exact trivial
    | some y => exact su_map _ _ (fun _ => trivial)
  case dither => exact su_map _ _ (su_each 8 _ fun _ => fun _ => trivial)
  case wideMask => exact su_bind' _ _ (su_source k s) (fun s' => su_bind' _ _ (su_next k s' 64) (fun _ => su_map _ _ (su_each 4 _ fun _ => fun _ => trivial)))
  case disclose => exact trivial
  case refused n x =>
    rcases x with x | ⟨y, h⟩
    · dsimp only
      cases x.input with
      | none => exact trivial
      | some y => exact su_map _ _ (fun _ => trivial)
    · dsimp only
      exact su_map _ _ (fun _ => trivial)
theorem lowerBy_wireAt' (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (ch : Chooser)
    (x : ByteMove G) (b : Lower k last) (i : ℕ) :
    let y := lowerBy k last X ch x b i
    let z := wireAt k X (fun n _ p => ch n p) x b.1.1 (b.1.2.2, b.2.1.1, b.2.2) ⟨b.2.1.2, i⟩
    y.1.1 = z.1 ∧ y.1.2 = ((z.2.1.1, ((), z.2.1.2.1)), ((z.2.1.2.2.1, z.2.2.u), z.2.1.2.2.2)) :=
  lowerBy_wireAt k last X ch (fun s y => safe_uniform k s y) x b i
end Refine.MoulinMajorityFull
