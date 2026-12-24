import Refine.GyreHelpedBatch.Proof.Circuit.Voids
import Refine.GyreHelpedBatch.Proof.EngineBase
import Refine.GyreHelped.Proof.HandOff
/-! # From the circuit through a helper to a sender -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)
open Aeneas.Std.WP

theorem sizes_eq (κ B : ℕ) : sizes κ B = ⟨B * 98416, B * (if κ = 1 then 20532 else 36456), B * 99952⟩ := by
  rw [sizes, Circuit.length_freshList, Circuit.length_keptList, Circuit.shows_eq]; split_ifs <;> rfl
theorem counts_eq (κ B : ℕ) : (sizes κ B).randoms = B * Circuit.size κ ∧ (sizes κ B).covers = B * Circuit.shows κ ∧
    ((sizes κ B).randoms + (sizes κ B).covers ≤ 2 ^ 24 ↔ B ≤ if κ = 1 then 70 else 61) := by
  have e1 : Circuit.size κ = 98416 + if κ = 1 then 20532 else 36456 := by
    rw [Circuit.size, Circuit.length_freshList, Circuit.length_keptList]
  have e2 : Circuit.shows κ = (if κ = 1 then 20532 else 36456) + 99952 := by rw [Circuit.shows_eq]; split_ifs <;> rfl
  rw [sizes_eq, e1, e2]
  refine ⟨(Nat.mul_add ..).symm, (Nat.mul_add ..).symm, ?_⟩
  simp only [Sizes.randoms, Sizes.covers]; split_ifs <;> omega
theorem asInGame_holds : AsInGame := ⟨fun _ _ => rfl, counts_eq, fun p L expandA ω x V j ns hx hn => by
  intro τ
  rw [(counts_eq _ _).1, (counts_eq _ _).2.1, Proc.signPlan, hx, hn]
  rfl⟩

theorem asVec_spec [Wide] {α : Type} (l : List α) (h : l.length < 2 ^ 32) : asVec l ⦃ v => v.val = l ⦄ := by
  have := Wide.max
  rw [asVec, dif_pos (by omega)]; exact (spec_ok _).2 (by simp)
theorem ready_unique {k : ℕ} {x} {g g' : Ready k} (h : IsReady x g) (h' : IsReady x g') : g = g' := by
  have e {n : ℕ} {l} {u v : Fin n → Fq} (a : Holds l (ofFn u)) (b : Holds l (ofFn v)) : u = v := List.ofFn_injective (a.right_unique b)
  have lane : g.lane = g'.lane := funext fun s => by
    refine Prod.ext (congrFun (List.ofFn_injective (h.void.symm.trans h'.void)) s) ?_
    have l := h.d.length_eq
    rw [List.length_finRange] at l
    have a := List.Forall₂.get h.d (i := s) (by omega) (by simp)
    have b := List.Forall₂.get h'.d (i := s) (by omega) (by simp)
    simp only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk, Fin.eta] at a b
    exact e a b
  obtain ⟨_, _, _, _, _⟩ := g
  obtain ⟨_, _, _, _, _⟩ := g'
  cases e h.xi h'.xi; cases e h.x' h'.x'; cases e h.e h'.e; cases e h.m h'.m; cases lane; rfl
theorem readies_unique {k : ℕ} : ∀ {l} {G G' : List (Ready k)}, List.Forall₂ IsReady l G → List.Forall₂ IsReady l G' → G = G'
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons a b, .cons a' b' => by rw [ready_unique a a', readies_unique b b']
theorem not_ready {k : ℕ} {r} (h : NoPoints r) (g : Ready k) : ¬ IsReady r g := fun c => by
  have := c.xi.length
  rw [(List.cons.inj h.1).1, List.length_ofFn] at this
  exact absurd this (by decide)
/-- The first call on each group gives its outputs and sets its flag. -/
theorem all_ready {κ : ℕ} {kid : Bytes} : ∀ {l : List circuit.Attempts} {o : List (Circuit.Out κ Fq)}, List.Forall₂ (GivesOut kid) l o →
    l.mapM circuit.Attempts.ready ⦃ z => List.Forall₂ IsReady (z.map (·.1)) (o.map readyOf) ∧ (∀ r ∈ z.map (·.1), bytes r.kid.val = kid) ∧
      ∀ a ∈ z.map (·.2), a.handed = true ⦄
  | _, _, .nil => (spec_ok _).2 ⟨.nil, by simp, by simp⟩
  | a :: _, _, .cons h t => by
    obtain ⟨⟨r, a'⟩, e, hr, hk, -⟩ := spec_imp_exists h
    have live : ¬ (a.handed = true ∨ a.round.val < 13) := fun c => by
      have := (once_holds a).2.1 c
      rw [e, spec_ok] at this
      exact not_ready this.1 _ hr
    obtain ⟨rfl, -⟩ := (once_holds a).2.2.1 r a' (by simpa using (not_or.1 live).1) (by omega) e
    rw [List.mapM_cons, e, bind_tc_ok]
    exact spec_bind (all_ready t) fun z ⟨h1, h2, h3⟩ => (spec_ok _).2 ⟨.cons hr h1, by simpa using ⟨hk, by simpa using h2⟩, by simpa using h3⟩
/-- A later call gives no point. -/
theorem none_ready : ∀ {l : List circuit.Attempts}, (∀ a ∈ l, a.handed = true) →
    l.mapM circuit.Attempts.ready ⦃ z => z.length = l.length ∧ ∀ r ∈ z.map (·.1), NoPoints r ⦄
  | [], _ => (spec_ok _).2 ⟨rfl, by simp⟩
  | a :: l, h => by
    rw [List.mapM_cons]
    refine spec_bind ((once_holds a).2.1 (.inl (h a List.mem_cons_self))) fun ⟨r, a'⟩ c => ?_
    exact spec_bind (none_ready fun b hb => h b (List.mem_cons_of_mem _ hb)) fun z ⟨h1, h2⟩ =>
      (spec_ok _).2 ⟨by simp [h1], by simpa using ⟨c.1, by simpa using h2⟩⟩

theorem hands_of (hP : Prepares) (hF : Follows) (hG : Guards) : Hands := by
  intro W X O hX P p hp geo hg k y hk B task seed hB w
  obtain ⟨k1, k2, -⟩ := hg.valid.bounds
  have lp : geo.to_points.val.length = P.m := by simpa using hg.toPoints.length_eq
  have me : k.me.val < geo.to_points.val.length := by rw [lp, hk.me]; exact y.me.2
  have hv : IsView P.k ⟨geo.to_points.val[k.me.val]⟩ (helperPt y.me) := by
    have := List.Forall₂.get hg.toPoints me (by simpa using lp ▸ me)
    simpa [IsView, hk.me] using this
  obtain ⟨a, ea, ha⟩ := spec_imp_exists (hP W P p hp P.k _ _ k1 k2 hv)
  obtain ⟨parts, ep, hparts⟩ := spec_imp_exists (asVec_spec (List.replicate B a) (by simpa using hB))
  obtain ⟨m, em, hm⟩ := spec_imp_exists (ha.2 B parts hB hparts)
  obtain ⟨R, h0, hR⟩ := hF W X O hX geo _ hg groupsOf _ w m hm k.me k.peers p.kid task seed hk.me hk.peer hp.kid rfl rfl
  refine ⟨R, ?_, fun x z h => ⟨(hR x z h).2, ?_⟩⟩
  · obtain ⟨row, er, hr⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec geo.to_points k.me me)
    simp only [makeHelper, er, hr, shows.View.of, bind_tc_ok, ea, ep, em]
    exact h0
  have t := (hR x z h).1
  have st := ((spec_ok _).1 t.step).1
  have lend (x : engine.Helper Groups) := spec_imp_exists (hG W groupsOf x).1
  obtain ⟨⟨lent, back⟩, el, hl⟩ := lend x
  unfold makeSender
  rw [el, bind_tc_ok]
  by_cases ps : x.step = .Passed
  swap
  · obtain ⟨rfl, -⟩ : lent = none ∧ _ := (if_neg ps).mp hl
    exact (spec_ok _).2 fun c => ps (st.2 c)
  obtain ⟨rfl, hb⟩ : lent = some x.program ∧ _ := (if_pos ps).mp hl
  obtain ⟨r, -, hr⟩ := spec_imp_exists t.program
  obtain _ | q := r
  · exact absurd (st.1 ps) hr
  obtain ⟨sz, rfl, o, node, out⟩ := hr
  have nB : x.program.parts.val.length = B := by simpa using out.length_eq
  have send := (sends O P p hX.toPlays hp).1 k y
  refine spec_bind (all_ready out) fun l ⟨h1, h2, h3⟩ => ?_
  have ll : l.length = B := by simpa using h1.length_eq
  refine spec_bind (asVec_spec _ (by simpa [ll] using hB)) fun parts' hp' => spec_bind (asVec_spec _ (by simpa [ll] using hB)) fun gs hgs => ?_
  simp only [engine.Helper.impl.kid, engine.Helper.impl.rid, engine.Helper.impl.shape, bind_tc_ok]
  have kd : bytes x.kid.val = P.kid := (If.of t.kid).out rfl
  refine spec_bind (send x.kid x.rid x.shape gs hk) fun s hs => (spec_ok _).2 ?_
  obtain _ | s := s
  · refine absurd ⟨⟨⟨kd, (If.of t.shape).out rfl⟩, fun g hg => ?_⟩, _, hgs ▸ h1⟩ hs
    exact Aeneas.Std.Array.ext _ _ (bytes_injective ((h2 g (hgs ▸ hg)).trans kd.symm))
  obtain ⟨-, G, hG', -, hs⟩ := hs
  obtain rfl := readies_unique (hgs ▸ h1) hG'
  refine ⟨sz, ⟨o, node, ?_⟩, ?_⟩
  · rw [← show bytes x.rid.val = z.rid from (If.of (t.names (.inr sz)).1).out rfl]
    simpa only [List.map_ofFn, Function.comp_def] using hs
  rw [hb]
  generalize hx : ({ x with program := _ } : engine.Helper Groups) = x'
  have ps' : x'.step = .Passed := hx ▸ ps
  have pp : x'.program.parts = parts' := hx ▸ rfl
  obtain ⟨⟨lent, back⟩, el, hl⟩ := lend x'
  obtain ⟨rfl, -⟩ : lent = some x'.program ∧ _ := (if_pos ps').mp hl
  show (_ : Result _) ⦃ _ ⦄
  rw [el, bind_tc_ok]
  refine spec_bind (none_ready (l := x'.program.parts.val) (by rw [pp, hp']; exact h3)) fun l' ⟨g1, g2⟩ => ?_
  have ll' : l'.length = B := by rw [g1, pp, hp', List.length_map, ll]
  refine spec_bind (asVec_spec _ (by simpa [ll'] using hB)) fun _ _ => spec_bind (asVec_spec _ (by simpa [ll'] using hB)) fun gs hgs => ?_
  refine spec_bind (send x'.kid x'.rid x'.shape gs hk) fun s hs => (spec_ok _).2 fun nz => ?_
  obtain _ | s := s
  · rfl
  obtain ⟨-, G, hG', -⟩ := hs
  rw [hgs] at hG'
  obtain ⟨r, l'', rfl⟩ := List.exists_cons_of_ne_nil (l := l') (by rintro rfl; exact nz ll'.symm)
  obtain ⟨g, _, hg, -⟩ := List.forall₂_cons_left_iff.1 hG'
  exact absurd hg (not_ready (g2 _ List.mem_cons_self) g)
end Refine.GyreHelpedBatch.Attempt
