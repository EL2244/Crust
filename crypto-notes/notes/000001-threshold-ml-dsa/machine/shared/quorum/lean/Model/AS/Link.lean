import Model.AS.Walk
import Model.AS.Stmt
import Model.SKC.Marks
import Model.AX.Lost
import Model.AR.Twin
import Model.AR.Frame
import Model.AR.FaceX
import Model.AR.IdC
/-! What lasts on the real side when parties are corrupted. -/
namespace E2E.AS
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SK E2E.AR E2E.AX
open E2E.SKC (Desc From Named AllStored hr_supp)
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {rid th : Y}

theorem tab_of {q y} (h : Hs x q y) : N.Tab x.1 q y := let ⟨v, a, e⟩ := h; ⟨v, N.look_mem a, e⟩
theorem desc_chain {U hd cs} (h : Chain x U rid hd cs th) : Desc x.1 rid th := by
  induction h with
  | first _ a _ _ e => exact .view (.first (tab_of a)) (tab_of e)
  | view _ _ e ih => exact .view ih (tab_of e)
theorem desc_chainB {U hd cs} (h : ChainB x U rid hd cs th) : Desc x.1 rid th := let ⟨_, _, _, _, k⟩ := h; desc_chain k
theorem from_core (H : RInv c s x σ z) {P u ρ} (co : Core c s x P u ρ) : (∃ nl, N.Tab x.1 (.rid P.hd P.name nl) ρ.rid) ∧ Desc x.1 ρ.rid P.th := by
  have sy := H.inv.toInv0.says co
  obtain ⟨_, _, ns, t, a, _, _, f, _, e⟩ := sy.rid
  refine ⟨⟨_, tab_of a⟩, ?_⟩
  by_cases n : csOf P = []
  · exact e n ▸ .first (tab_of f)
  · have := sy.chain n
    split at this
    · exact desc_chainB this
    · exact desc_chain this
structure Link (U : Setup) (s : RWorld K) (b : ISt K) : Prop where
  inv : N.Inv b
  tag : ∀ hd rid i n th, .tagged hd rid i n th ∈ s.log → From b hd rid th
  disk : ∀ p, ∀ d ∈ s.disk p, ∃ hd rid i n nl, .tagged hd rid i n d.name ∈ s.log ∧ .wrote hd p d.key ∈ s.log ∧
    N.Tab b (.rid hd d.old nl) rid ∧ (U.par hd).Ok ∧ (hd.kind = .keygen → d.old = none)
theorem Link.step {U : Setup} {t : RWorld K} {b : ISt K} (L : Link U t b) (m : More U c.U) (af : N.Aft b x.1) (nw : Wk.New (¬ Cor c.U ·) t s)
    (lg : t.log ⊆ s.log) (H : RInv c s x σ z) : Link c.U s x.1 := by
  have tag : ∀ hd rid i n th, .tagged hd rid i n th ∈ s.log → From x.1 hd rid th := fun hd rid i n th m => by
    rcases nw.1 _ _ _ _ _ m with o | ⟨P, hP, rfl, a, rfl, dd, e⟩
    · obtain ⟨⟨_, _, u⟩, v⟩ := L.tag _ _ _ _ _ o
      exact ⟨⟨_, _, af.tab _ _ u⟩, v.aft af⟩
    · have pi := H.procs P hP dd.2
      obtain ⟨P₀, u, ρ, co, rfl, _, _, eq⟩ := pi.live rid a dd.1
        (e.elim (fun g => Bool.eq_false_iff.2 fun w => g (pi.dead_t w)) id)
      have f := from_core H co
      rcases eq with rfl | ⟨⟨_, _, _, _, _, _, ch, e⟩, _⟩
      · exact ⟨⟨_, f.1⟩, f.2⟩
      · exact ⟨by rw [e]; exact ⟨_, f.1⟩, desc_chainB ch⟩
  refine ⟨af.inv, tag, fun p d a => ?_⟩
  rcases nw.2 p d a with o | ⟨o, hd, rid, i, n, u, v⟩
  · obtain ⟨hd, rid, i, n, nl, a1, a2, a3, a4, a5⟩ := L.disk p d o
    exact ⟨hd, rid, i, n, nl, lg a1, lg a2, af.tab _ _ a3, m.ok a4, a5⟩
  · obtain ⟨P, ρ, _, co, -, -, -, -, a5, a6, -⟩ := (H.inv.disk p d a).resolve_left fun g => o g.1
    obtain ⟨⟨nl, f⟩, g⟩ := from_core H co
    obtain ⟨rfl, rfl⟩ := (tag _ _ _ _ _ u).inj af.inv ⟨⟨_, _, f⟩, a5 ▸ g⟩
    refine ⟨_, _, i, n, nl, u, v, a6 ▸ f, co.static.ok, fun k => ?_⟩
    have ad := co.static.admit.2.2.2
    rw [k] at ad
    exact a6 ▸ ad.2.2.2.1

theorem kx_aft {b : ISt K} {q r} (a : N.Aft b x.1) (h : (c.kx K x q).Supp r) : N.Aft b r.2.1 := by
  obtain ⟨u, hu, rfl⟩ := supp_map h
  have go : ∀ {τ : Type} {st : Step τ (KemQ K.toKem) (KemA K.toKem)} {t} {T : RO.KP K (BA K × ISt K)} {f : _ → AK.KX K} {p : _ → Prop},
      ((T.run st t).map fun r => (AK.BAX.a r.1.1, r.1.2, f r)).Supp u → N.AllS (fun r => N.Aft b r.2 ∧ p r) T → N.Aft b u.2.1 := fun g k => by
    obtain ⟨v, g, e⟩ := supp_map g
    rw [e]; exact (N.all_supp k g).1
  have no : ¬ (Dist.zero).Supp u := fun ⟨_, a, _⟩ => nomatch a
  show N.Aft b u.2.1
  simp only [AK.boxX] at hu
  split at hu
  · split at hu
    · exact (no hu).elim
    · exact go hu (N.E.early_all c.cd a _)
  · exact go hu (N.E.early_all c.cd a _)
  · exact go (p := fun _ => True) hu ⟨a.same, trivial⟩
  · exact go (p := fun _ => True) hu ⟨a.same, trivial⟩
  · exact go (p := fun _ => True) hu ⟨a.same, trivial⟩
  · exact go (p := fun _ => True) hu (N.expose_all a _ fun _ e => ⟨e, trivial⟩)
  · split at hu
    · exact (no hu).elim
    · split at hu <;> exact go (p := fun _ => True) hu ⟨a.same, trivial⟩
  · rw [supp_pure hu]; exact a
  · unfold withKey at hu
    split at hu
    · rw [supp_pure hu]; exact a
    · split at hu
      · exact (no hu).elim
      · obtain ⟨_, _, hu⟩ := supp_bind hu; rw [supp_pure hu]; exact a
  · rw [supp_pure hu]; exact a
theorem sa_aft {α : Type} {T : AK.AP K α} {r} (i : N.Inv x.1) (h : (T.run (c.sa K) x).Supp r) : N.Aft x.1 r.2.1 :=
  (hr_supp (N.Hr.of_all (I := fun y : SB K => N.Aft x.1 y.1) (fun y q u a hu => by
    obtain ⟨v, hv, rfl⟩ := supp_map hu
    exact (hr_supp (N.Hr.of_all (I := fun y : SB K => N.Aft x.1 y.1) (fun _ _ _ => kx_aft) (All.triv _) a) hv).2) (All.triv _) (.refl i)) h).2

end E2E.AS
