import Faest.Proof.SufDefs
import Faest.Proof.ProbSim
/-! The relation between the two simulators, and oracle queries. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable {C : Ctx}

/-- Left: the simulator that programs only `H₂³`. Right: the simulator of the EUF proof. -/
structure HopRel (s' : St C) (c' : Cache C.P.M) (s : St C) (c : Cache C.P.M) : Prop where
  recs : s'.recs = s.recs
  log : s.log ⊆ s'.log
  view : ∀ q, (s'.prog ++ c').lookup q = (s.prog ++ c).lookup q
  sub : ∀ q, s.prog.lookup q = none → s'.prog.lookup q = none
  clog : ∀ e ∈ c, e.1 ∈ s.log

abbrev HopRR {α : Type} (x y : (α × St C) × Cache C.P.M) : Prop :=
  x.1.1 = y.1.1 ∧ HopRel x.1.2 x.2 y.1.2 y.2
abbrev HopBad {α : Type} (y : (α × St C) × Cache C.P.M) : Prop := y.1.2.bad = true

theorem run_bind' {m α β} (p : Prog (RO m) α) (g : α → Prog (RO m) β) (c) :
    Faest.run (p.bind g) c = (Faest.run p c).bind fun r => Faest.run (g r.1) r.2 :=
  simulate_bind _ _ _ _

theorem all_run_of_all {m α} {P : α → Prop} {p : Prog (RO m) α} (h : All P p) (c) :
    All (fun r => P r.1) (Faest.run p c) := h.simulate _ _

theorem hop_simulate {S : Sig} {h' h : Handler S C.O (St C)}
    (hbad : ∀ q s, s.bad = true → All (fun r => r.2.bad = true) (h q s))
    (hstep : ∀ q s' c' s c, HopRel s' c' s c →
      SimLe HopRR HopBad (Faest.run (h' q s') c') (Faest.run (h q s) c))
    {α : Type} (A : Prog S α) {s' c' s c} (hR : HopRel s' c' s c) :
    SimLe HopRR HopBad (Faest.run (A.simulate h' s') c') (Faest.run (A.simulate h s) c) := by
  induction A generalizing s' c' s c with
  | pure a => exact SimLe.pure ⟨rfl, hR⟩
  | unif n k ih =>
    intro f₁ f₂ h1 h2 hr hb
    simp only [simulate_unif, Faest.run, expect_unif]
    exact avg_mono fun i => ih i hR f₁ f₂ h1 h2 hr hb
  | query q k ih =>
    rw [simulate_query, simulate_query, run_bind', run_bind']
    refine (hstep q s' c' s c hR).bind (fun x y hxy => ?_) fun y hy => ?_
    · rw [hxy.1]; exact ih _ hxy.2
    · exact all_run_of_all (P := fun r : α × St C => r.2.bad = true)
        (all_simulate (I := fun s : St C => s.bad = true) hbad _ hy) _

theorem logged_bad {S : Sig} (ro : Query → Prog S C.Ans) (b : Bool) (q) (s : St C) (h : s.bad = b) :
    All (fun r => r.2.bad = b) (C.logged ro q s) := by
  unfold logged; split
  · exact h
  · exact all_bind.2 (all_of_forall (fun _ => h) _)

theorem run_bad {S : Sig} (ro : Query → Prog S C.Ans) {α} (p : Prog C.O α) (b : Bool) (s : St C)
    (h : s.bad = b) : All (fun r => r.2.bad = b) (C.run ro p s) :=
  all_simulate (S := C.O) (I := fun s : St C => s.bad = b) (logged_bad ro b) p h

theorem run_logged_none {q : Query} {s : St C} (h : s.prog.lookup q = none) (c) :
    Faest.run (C.logged (ask (S := C.O)) q s) c =
      (lazyRO q c).bind fun r => .pure ((r.1, { s with log := q :: s.log }), r.2) := by
  unfold logged; rw [h]
  show Faest.run ((ask (S := C.O) q).bind _) c = _
  rw [run_bind', run_ask]; rfl

theorem run_logged_some {q : Query} {s : St C} {a} (h : s.prog.lookup q = some a) (c) :
    Faest.run (C.logged (ask (S := C.O)) q s) c = .pure ((a, s), c) := by
  unfold logged; rw [h]; rfl

theorem hop_logged (q : Query) (s' c' s c) (hR : HopRel (C := C) s' c' s c) :
    SimLe HopRR HopBad (Faest.run (C.logged (ask (S := C.O)) q s') c')
      (Faest.run (C.logged (ask (S := C.O)) q s) c) := by
  have hv := hR.view q
  simp only [List.lookup_append] at hv
  cases e : s.prog.lookup q with
  | some a =>
    rw [run_logged_some e]
    cases e' : s'.prog.lookup q with
    | some a' =>
      rw [run_logged_some e']
      rw [e, e'] at hv
      exact SimLe.pure ⟨by simpa using hv, hR⟩
    | none =>
      rw [e, e'] at hv
      rw [run_logged_none e', lazyRO_hit (by simpa using hv)]
      exact SimLe.pure ⟨rfl, hR.recs, fun _ h => List.mem_cons_of_mem _ (hR.log h), hR.view, hR.sub,
        hR.clog⟩
  | none =>
    have e' := hR.sub q e
    rw [e, e'] at hv
    simp only [Option.none_or] at hv
    rw [run_logged_none e, run_logged_none e']
    have hl : q :: s.log ⊆ q :: s'.log := List.cons_subset_cons _ hR.log
    cases ec : c.lookup q with
    | some a =>
      rw [lazyRO_hit ec, lazyRO_hit (hv.trans ec)]
      exact SimLe.pure ⟨rfl, hR.recs, hl, hR.view, hR.sub,
        fun x hx => List.mem_cons_of_mem _ (hR.clog x hx)⟩
    | none =>
      rw [lazyRO_miss ec, lazyRO_miss (hv.trans ec)]
      intro f₁ f₂ _ _ hr _
      simp only [bind_assoc', pure_bind', expect_bind, expect_bits, expect_pure]
      refine avg_mono fun a => hr _ _ ⟨rfl, hR.recs, hl, fun q' => ?_, hR.sub, fun x hx => ?_⟩
      · by_cases hq : q' = q
        · subst hq; simp [List.lookup_append, e, e']
        · have := hR.view q'
          simp only [List.lookup_append, lookup_cons_ne hq] at this ⊢
          exact this
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hR.clog x hx)

theorem hop_run {α : Type} (p : Prog C.O α) {s' c' s c} (hR : HopRel (C := C) s' c' s c) :
    SimLe HopRR HopBad (Faest.run (C.run (ask (S := C.O)) p s') c')
      (Faest.run (C.run (ask (S := C.O)) p s) c) :=
  hop_simulate (S := C.O) (fun q s h => logged_bad _ true q s h) hop_logged p hR

/-! ### Lifting -/
section
variable {S S' : Sig} (g : (q : S.Q) → Prog S' (S.R q))
theorem logged_lift_h (ro : Query → Prog S C.Ans) (q : Query) (st : St C) :
    (C.logged ro q st).lift g = C.logged (fun q => (ro q).lift g) q st := by
  unfold logged; split <;> simp
theorem run_lift_h {α : Type} (ro : Query → Prog S C.Ans) (p : Prog C.O α) (st : St C) :
    (C.run ro p st).lift g = C.run (fun q => (ro q).lift g) p st := by
  unfold run; rw [lift_simulate]; congr 1; funext q s; exact logged_lift_h g ro q s
theorem sampleUntil_lift_h (n : Nat) : (C.sampleUntil (S := S) n).lift g = C.sampleUntil n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sampleUntil, lift_bind, lift_bits]
    congr 1; funext a; split <;> simp [ih]
end

theorem sprRO_lift : (fun q => (C.sprRO q).lift C.sprAnswer) = ask (S := C.O) := by
  funext q; unfold sprRO; rw [lift_ask]; rfl

theorem wp_sampleUntil_h (n : Nat) (c : Cache C.P.M) (f) :
    wp (C.sampleUntil (S := C.O) n) c f =
      (C.sampleUntil (S := Sig.empty) n).expect fun l => f (l, c) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [sampleUntil, wp_bind, wp_bits, expect_bind, expect_bits]
    refine avg_congr fun a => ?_
    split
    · rfl
    · simp only [wp_bind, expect_bind, ih]; rfl

end Ctx
end Faest
