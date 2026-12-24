import Gyre.Async.Proof.Keys.TrueCom
import Gyre.Async.Proof.Keys.TrueSign
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω' : Ω I} {n : ℕ}
variable {σ σf : State ℕ (V L)} {ms msf : List (Sd L × ℕ × ℕ)} {Δ : Shift L} {m : Rec L} {g : ISt}

theorem rho_vals (h : OnRun E ω ω' σ σf msf Δ) {s pub} (hP : (E.c ω).Prescribed .none σ s .rho pub) :
    (E.c ω).stepVals .none s pub .rho ((E.c ω).truePt s 0) = lifted (List.ofFn (ω'.β (Game.origin s)).ω) := by
  simp only [Ctx.stepVals, Ctx.reshareVals]
  rw [Output.presc_wires hP, blank_true h (Chain.blank_of (Or.inl rfl) hP) (Output.presc_held hP), omegaOn_eq _ (E.circ ω)]
theorem pub_vals (h : OnRun E ω ω' σ σf msf Δ) {s pub} (hP : (E.c ω).Prescribed .none σ s .pub pub) :
    (E.c ω).stepVals .none s pub .pub ((E.c ω).truePt s 0) = lifted (List.ofFn (keyOf E ω' (Game.origin s)).t) := by
  have hb := Chain.blank_of (Or.inr rfl) hP
  simp only [Ctx.stepVals, Ctx.reshareVals, show Faults.none Flag.rhoNotAlone = false from rfl, Bool.false_eq_true, if_false]
  rw [Output.presc_wires hP, (Chain.rho_read h.hyps.good hb hP).2, blank_true h hb (Output.presc_held hP),
    tee_key _ (E.circ ω)]
  rfl
theorem keysIn_true (h : OnRun E ω ω' σ σf msf Δ) {y} (hy : y ∈ E.p.keysIn E.u (E.c ω) σ) :
    ∃ s pub, σ.Had (.used s .rho 1 pub) ∧ y.1 = keyOf E ω' (Game.origin s) ∧
      ∀ s' j n, σ.Had (.held (.msg s' j n)) → σ.Joined s' → Game.origin s' = Game.origin s → E.p.enc n ∈ y.2 := by
  obtain ⟨⟨s, st, pub⟩, hu, e⟩ := List.mem_filterMap.1 hy
  cases st <;> try cases e
  obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 hu
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 hm
  obtain ⟨run, rfl⟩ : ∃ run, y = .used s .pub run pub := by
    cases y <;> cases e
    exact ⟨_, rfl⟩
  have hP := (Chain.run_one h.prescribed rfl ⟨x, hx, hy⟩).2
  have hb := Chain.blank_of (Or.inr rfl) hP
  obtain ⟨h1, h2⟩ := Chain.rho_read h.hyps.good hb hP
  obtain ⟨pr, hr⟩ := Chain.used_of_opened h.now.reach h.prescribed (st := .rho) rfl
    ⟨x, hx, (Top.afterHold _ h.hyps.good σ h.now.reach x hx _ _ _ _ hy).2.2.2.2.2 _ h1⟩
  have hk : E.u.key (E.p.omegaOf (valsAt pub.vals .rho)) (fun i =>
      (E.p.scalars ((E.c ω).stepVals .none s pub .pub ((E.c ω).truePt s 0))).getD i 0) = keyOf E ω' (Game.origin s) := by
    rw [pub_vals h hP, scalars_lifted, getD_ofFn, h2, blank_true h hb (Output.presc_held hP), omegaOf_eq _ (E.circ ω)]
    rfl
  refine ⟨s, pr, hr, hk, fun s' j n ⟨x', hx', hm'⟩ hs' e => List.mem_flatMap.2 ⟨x', hx', List.mem_filterMap.2 ⟨_, hm', ?_⟩⟩⟩
  have hsg : s'.hd.kind = .sign := (Basic.held_ok _ h.now.reach hx' hm').1
  simp only [hk, (keyAt_true h hs' ((h.hyps.joinedOk s' hs').2.2.2.2 hsg)).1, e, and_self, if_true]
theorem wants (h : OnRun E ω ω' σ σf msf Δ) (hf : Follows E ω ω' σ ms m g) {s st run pub} (hu : σ.Had (.used s st run pub)) :
    E.Wants ω m s pub st := by
  intro hst
  have fin {l : List Fq} (e : (E.c ω).stepVals .none s pub st ((E.c ω).truePt s 0) = lifted l) (u hu) :
      ((E.c ω).stepVals .none s pub st ((E.c ω).truePt s 0))[u]'hu = algebraMap Fq _ (l.getD u 0) := by
    rw [List.getElem_of_eq e hu]
    rw [e] at hu
    simp only [lifted, List.length_map] at hu
    simp only [lifted, List.getElem_map, List.getD_eq_getElem _ _ hu]
  rcases hst with hs | rfl | rfl
  · exact wants_sign h hf hu hs (Or.inl hs)
  · obtain ⟨rfl, hP⟩ := Chain.run_one h.prescribed rfl hu
    rw [Rec.opened, (hf.known _ ((hf.keys.2.2 _).2 ⟨s, pub, hu, rfl⟩)).1]
    exact fin (rho_vals h hP)
  · obtain ⟨rfl, hP⟩ := Chain.run_one h.prescribed rfl hu
    obtain ⟨x, hx, hy⟩ := hu
    obtain ⟨pr, hr⟩ := Chain.used_of_opened h.now.reach h.prescribed (st := .rho) rfl
      ⟨x, hx, (Top.afterHold _ h.hyps.good σ h.now.reach x hx _ _ _ _ hy).2.2.2.2.2 _
        (Chain.rho_read h.hyps.good (Chain.blank_of (Or.inr rfl) hP) hP).1⟩
    rw [Rec.opened, (hf.known _ ((hf.keys.2.2 _).2 ⟨s, pr, hr, rfl⟩)).2]
    exact fin (pub_vals h hP)
theorem ready_true (h : OnRun E ω ω' σ σf msf Δ) {s r pub} (hu : σ.Had (.used s (.w r) 1 pub)) :
    r < 64 ∧ ∃ rd, (preOf ω'.H (keyOf E ω' (Game.origin s)) (ω'.t (Game.origin s) (attemptNo s r))).2.1 = .ret (some rd) :=
  ready_sign h hu
theorem commit_true (h : OnRun E ω ω' σ σf msf Δ) {s j k pub} (hu : σ.Had (.used s .coms 1 pub))
    (hk : (j, k) ∈ E.p.kept s pub) (hn : msf[n]? = some (s, j, k)) :
    let c := E.c ω; let η := c.shapeOn .none s pub; let y := E.new ω Δ s pub.deal; let l := E.p.lagOut s pub j
    let w := (plain E ω' (.commit (Game.origin s) k l fun i =>
      E.p.sc (nth ((c.newChunk s η pub.vals y k j).1 - l • c.newVal s η pub.vals y k) i)) { g with count := n }).1
    (vec fun i : Fin 256 => nth w i, vec fun i : Fin 1280 => nth w (256 + i)) =
      c.com (c.newChunk s η pub.vals (E.now ω s pub.deal) k j) :=
  (halves_com _ _ _).trans (commit_eq h hu hk hn).symm
end Gyre.Async.Coupling
