import Sylvanite.Proof.Math.Passwords.YardOff.SealedKit
import Sylvanite.Proof.Math.Passwords.YardOff.HallLin
import Sylvanite.Proof.Math.Passwords.Sealed.Alike
import Sylvanite.Proof.Math.Passwords.LiveLin
/-! The raid behind `quiet` with counts, in the world between and in the ideal world. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc Privacy Harden Web
open Sylvanite.Comp hiding pure
variable {Leak O G G' α β γ ι : Type} {RG : G → Type} {RG' : G' → Type} {M : Model Bytes H} {W : World Bytes H O}
  (hard : Stretch → Bytes → Bytes → Bytes) (S : Scheme Bytes H Leak) (X : Simulator M W Leak) (ver : Bool)

theorem mid_under {Φ : β → γ → Prop} {p : Hon ℕ Tagged ℕ β} {p'} (h : Bis Φ p p') (x) :
    Bis (fun o o' => Φ o.1.1 o'.1.1 ∧ o.1.2 = o'.1.2 ∧ o.2 = o'.2) ((p.sim tally 0).sim (midCall hard S X ver false) x)
      ((p'.sim tally 0).sim (midCall hard S X ver false) x) :=
  (bis_under (bis_tally₂ h 0) _ x).mono fun _ _ y => ⟨y.1.1, y.1.2, y.2⟩

theorem Lasting.over {g : Game G RG ι} {P : g.σ ℕ Tagged ℕ → Prop} (tk : ∀ n s, P s → P (g.tick n s))
    (keep : ∀ q s, P s → Bis (fun o _ => P o.2) (g.step q s) (g.step q s)) (p : Acts G RG ℕ Tagged ℕ α) {s} (h : P s.2.1) :
    Lasting (fun o => P o.2.2.1) (p.sim (midCnt hard S X ver g) s) := by
  refine Lasting.sim (P := fun s : ℕ × g.σ ℕ Tagged ℕ × Mid X => P s.2.1) ?_ p h
  rintro (q | c | _) s h <;> refine .map ?_
  · exact .map (.of_bis ((mid_under hard S X ver (keep q _ h) _).mono fun _ _ y => y.1))
  · exact .map fun _ _ _ => by dsimp only; split; exacts [h, tk _ _ h]
  · exact .of_bis (c' := pure ()) (.pure h)

/-- One program over two games. -/
theorem Upto.over {g : Game G RG ι} {g' : Game G RG β} {Φ : g.σ ℕ Tagged ℕ → g'.σ ℕ Tagged ℕ → Prop} 
    {B : g.σ ℕ Tagged ℕ → Prop} {B' : g'.σ ℕ Tagged ℕ → Prop}
    (tk : ∀ n s t, Φ s t → Φ (g.tick n s) (g'.tick n t)) (tb : ∀ n s, B s → B (g.tick n s)) (tb' : ∀ n s, B' s → B' (g'.tick n s))
    (keep : ∀ q s, B s → Bis (fun o _ => B o.2) (g.step q s) (g.step q s))
    (keep' : ∀ q s, B' s → Bis (fun o _ => B' o.2) (g'.step q s) (g'.step q s))
    (step : ∀ q s t, Φ s t → Bis (fun o o' => B o.2 ∨ B' o'.2 ∨ o.1 = o'.1 ∧ Φ o.2 o'.2) (g.step q s) (g'.step q t))
    (p : Acts G RG ℕ Tagged ℕ α) {s t} (h : Φ s t) (n x) :
    Upto (fun o => B o.2.2.1) (fun o => B' o.2.2.1) (fun o o' => o.1 = o'.1 ∧ o.2.1 = o'.2.1 ∧ o.2.2.2 = o'.2.2.2 ∧ Φ o.2.2.1 o'.2.2.1)
      (p.sim (midCnt hard S X ver g) (n, s, x)) (p.sim (midCnt hard S X ver g') (n, t, x)) := by
  refine Upto.sim (fun (a : ℕ × g.σ ℕ Tagged ℕ × Mid X) (b : ℕ × g'.σ ℕ Tagged ℕ × Mid X) => a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ Φ a.2.1 b.2.1)
    (B ·.2.1) (B' ·.2.1) (fun a s h => ?_) (fun a s h => ?_) ?_ p ⟨rfl, rfl, h⟩
  · simpa only [sim_ask] using Lasting.over hard S X ver tb keep (Comp.ask a) h
  · simpa only [sim_ask] using Lasting.over hard S X ver tb' keep' (Comp.ask a) h
  rintro (q | c | _) ⟨n, s, x⟩ ⟨_, t, _⟩ ⟨rfl, rfl, h⟩ - - <;> refine .map ?_
  · refine .map (.of_bis ((mid_under hard S X ver (step q s t h) x).mono ?_))
    rintro _ _ ⟨y | y | y, z, w⟩
    exacts [.inl y, .inr (.inl y), .inr (.inr ⟨Prod.ext y.1 z, rfl, w, y.2⟩)]
  · refine .of_bis (Bis.both _ fun _ => .inr (.inr ⟨rfl, rfl, rfl, ?_⟩))
    dsimp only; split; exacts [h, tk _ _ _ h]
  · exact .of_bis (.pure (.inr (.inr ⟨rfl, rfl, rfl, h⟩)))

/-! ### A call that shows a bit of the layer -/

def Cast.telling (C : Cast G RG G' RG') (f : ∀ {K St SK}, C.ω K St SK → Bool) : Cast G RG (G' ⊕ Unit) (SumR RG' fun _ => Bool) where
  ω := C.ω
  init := C.init
  step | .inl q, w => C.step q w | .inr _, w => pure (f w, w)

def andTell (A : Adv M Leak G' RG' α) : Adv M Leak (G' ⊕ Unit) (SumR RG' fun _ => Bool) (α × Bool) := do
  let a ← A.subst (R' := Adv.R M Leak (SumR RG' fun _ : Unit => Bool)) fun
    | .inl q => Comp.ask (R := Adv.R M Leak (SumR RG' fun _ : Unit => Bool)) (.inl q)
    | .inr (.inl q) => Comp.ask (R := Adv.R M Leak (SumR RG' fun _ : Unit => Bool)) (.inr (.inl (.inl q)))
    | .inr (.inr u) => Comp.ask (R := Adv.R M Leak (SumR RG' fun _ : Unit => Bool)) (.inr (.inr u))
  (a, ·) <$> Comp.ask (R := Adv.R M Leak (SumR RG' fun _ : Unit => Bool)) (.inr (.inl (.inr ())))

theorem andTell_cost {v : M.E ⊕ Bytes → ℕ} {y : G' → ℕ} {A : Adv M Leak G' RG' α} {n}
    (h : A.Cost (Sum.elim v (Sum.elim y fun _ => 0)) n) :
    (andTell A).Cost (Sum.elim v (Sum.elim (Sum.elim y fun _ => 0) fun _ => 0)) n :=
  (Cost.subst (by rintro (q | q | q) <;> exact Cost.ask _) h).bind (m := 0) fun _ => (Cost.ask _).map _

theorem telling_pr (C : Cast G RG G' RG') (f : ∀ {K St SK}, C.ω K St SK → Bool) (soft fee) (g : Game G RG β) (t)
    (z : ∀ s : g.σ ℕ Tagged ℕ, g.tick 0 s = s) (A : Adv M Leak G' RG' α) (E : α × Bool → g.σ ℕ Tagged ℕ → Prop) :
    (C.telling f).midPr hard S X ver (Sum.elim soft fun _ => false) (Sum.elim fee fun _ => 0) g t (andTell A) (fun a _ s => E a s) =
      C.midPr hard S X ver soft fee g t A fun a w s => E (a, f w) s := by
  have e : (C.telling f).midRun hard S X ver (Sum.elim soft fun _ => false) (Sum.elim fee fun _ => 0) g t (andTell A) =
      (fun o => ((o.1, f o.2.1), o.2)) <$> C.midRun hard S X ver soft fee g t A := by
    simp only [Cast.midRun, andTell, sim_bind, sim_subst, map_eq_pure_bind]
    congr 1
    · congr 1; funext q s; rcases q with _ | _ | _ <;> exact sim_ask ..
    · funext ⟨a, w, s, x⟩
      erw [sim_ask, midStep_call]
      simp only [Sum.elim_inr, Bool.false_eq_true, if_false, z]
      rfl
  rw [Cast.midPr, e]
  erw [run_map', Privacy.Pr_map]; rfl

def Cast.Costs.telling {K St SK} {C : Cast G RG G' RG'} {a x y} (c : C.Costs a x y K St SK) (f) :
    (C.telling f).Costs a x (Sum.elim y fun _ => 0) K St SK :=
  ⟨c.I, c.init, by rintro (q | _) w h; exacts [c.step q w h, h]⟩

def Cast.Fair.telling {C : Cast G RG G' RG'} {soft fee mild} (c : C.Fair soft fee mild) (f) :
    (C.telling f).Fair (Sum.elim soft fun _ => false) (Sum.elim fee fun _ => 0) mild :=
  ⟨c.I, c.init, by rintro (q | _) w h; exacts [c.owns q w h, h], by rintro (q | _) w h; exacts [c.fins q w h, trivial]⟩

/-! ### The raid behind `quiet` -/

/-- As `quiet`, but loads always pass. -/
def lull : Front Raid.Op Raid.Op.Ans Loud Loud.Ans where
  ω := Bool
  init := false
  step
    | .call (.load p r), w => (·, w) <$> Comp.ask (R := Raid.Op.Ans) (.load p r)
    | q, w => quiet.step q w

theorem lull_bounds {A : Adv M Leak _ _ ι} {b} (hb : Loud.weights.Bounds A b) : Raid.Op.weights.Bounds (lull.full A) b := by
  have h : Raid.Op.weights.Bounds (Prod.fst <$> lull.full A) b := by
    refine (Front.bounds (F := lull) ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩ hb).1
    rintro (q | y | ⟨c, a, y⟩) (_ | _)
    · cases q <;> exact ⟨(Cost.ask _).map _, (Cost.ask _).map _, (Cost.ask _).map _, (Cost.ask _).map _⟩
    · cases q <;> first | exact ⟨.pure .., .pure .., .pure .., .pure ..⟩ |
        exact ⟨(Cost.ask _).map _, (Cost.ask _).map _, (Cost.ask _).map _, (Cost.ask _).map _⟩
    all_goals first | exact ⟨.pure .., .pure .., .pure .., .pure ..⟩ |
      exact ⟨(Cost.ask _).map _, (Cost.ask _).map _, (Cost.ask _).map _, (Cost.ask _).map _⟩
  exact ⟨cost_unmap h.hash, cost_unmap h.keys, cost_unmap h.thefts, cost_unmap h.own, cost_unmap h.calls, h.pos⟩

variable [Raid.Channel] (shape : Bytes → Option Shape) (rates : Rate × Rate)
  (win : ∀ {K St SK}, ι × Bool → Raid.Site K St SK → Prop)

noncomputable def lullStep {K St SK} (b : Bool) : ∀ q : Loud, Bool × Raid.Site K St SK → Hon K St SK (q.Ans × Bool × Raid.Site K St SK)
  | .call (.load p r), s => Prod.map id (s.1, ·) <$> Raid.Site.step shape rates b (.load p r) s.2
  | q, s => calmStep shape rates b q s

noncomputable def calmOff (b : Bool) : Game Loud Loud.Ans ι :=
  { calm shape rates @win b with step := lullStep shape rates b, tick := fun n s => (s.1, s.2.ticked n) }

theorem through_lull {K St SK} (b q) (s : Bool × Raid.Site K St SK) :
    ((Raid.raid shape rates b @win).through lull).step q s = lullStep shape rates b q s := by
  rcases q with q | _ | _
  · cases q
    case load => simp only [Game.through, lull, lullStep]; erw [sim_map, sim_ask, Functor.map_map]
    all_goals exact calm_step shape rates @win b _ s
  all_goals exact calm_step shape rates @win b _ s

theorem lull_open {K St SK} (b q) (s : Raid.Site K St SK) : lullStep shape rates b q (false, s) = calmStep shape rates b q (false, s) := by
  rcases q with q | _ | _
  · cases q <;> rfl
  all_goals rfl

theorem lull_frozen {K St SK} (b q) (s : Bool × Raid.Site K St SK) (h : s.1 = true) :
    Bis (fun o _ => o.2.1 = true) (lullStep shape rates b q s) (lullStep shape rates b q s) := by
  rcases q with q | _ | _
  · cases q
    case load => exact Bis.both _ fun _ => h
    all_goals exact calm_frozen shape rates (fun (_ : Unit × Bool) _ => True) b _ s h
  all_goals exact calm_frozen shape rates (fun (_ : Unit × Bool) _ => True) b _ s h

theorem calmOff_linear (b) (l : (Raid.raid shape rates b @win).Linear) : (calmOff shape rates @win b).Linear := fun K St SK => by
  obtain ⟨R, h⟩ := l.by' K St SK
  have t := h.through lull
  refine ⟨_, t.init, fun q s s' T x => ?_, t.tick, fun a s s' T x => ?_⟩
  · have := t.step q s s' T x
    erw [through_lull, through_lull] at this
    exact this
  · exact (h.judge (a, s.1) _ _ T x.2).trans (by rw [x.1]; rfl)

noncomputable def calmOff_junk (b) : (calmOff shape rates @win b).Junk junkLoud where
  J _ := True
  init := trivial
  step _ _ _ := (SP.of_cost (Cost.zero _)).mono_weight fun q => by rcases q with _ | _ | _ | (_ | _ | _ | _ | _ | _) <;> rfl
  tick _ _ _ := trivial
  zero s _ := Prod.ext rfl s.2.ticked_zero
  idle s _ := .load _ _ (by
    have e : ∀ s : Bool × Raid.Site ℕ Tagged ℕ, (s.1, { s.2 with keys := s.2.keys ++ [] }) = s := fun s => by simp
    exact (congrArg (fun x => Idle s true (Comp.pure (false, x))) (e s)).mpr (.done _))

theorem calmOff_hybrid (b) (A : Adv M Leak Loud Loud.Ans ι) :
    hybrid hard S X ver (calmOff shape rates @win b) A = hybrid hard S X ver (Raid.raid shape rates b @win) (lull.full A) := by
  simp only [hybrid, hybProg]
  congr 1
  change _ <$> A.sim _ ((false, ({} : Raid.Site ℕ ℕ ℕ)), _) = _ <$> (lull.full A).sim _ (({} : Raid.Site ℕ ℕ ℕ), _)
  rw [Front.full]
  refine (congrArg _ (sim_layer _ (hybStep hard S X ver (Raid.raid shape rates b @win)) (hybStep hard S X ver (calmOff shape rates @win b))
    (fun w s => ((w, s.1), s.2)) ?_ A false (({} : Raid.Site ℕ ℕ ℕ), _))).trans (Functor.map_map ..)
  rintro (q | q | q) w ⟨s, x⟩
  · erw [sim_map, sim_ask]
    simp only [hybStep, Functor.map_map]; rfl
  · erw [hyb_front]
    simp only [hybStep, Functor.map_map]
    rw [show (calmOff shape rates @win b).step q (w, s) = _ from (through_lull shape rates @win b q (w, s)).symm]
    erw [sim_map, Functor.map_map]; rfl
  · rfl

/-- `Alike.till` in the world between. -/
theorem Alike.upto {Φ : α → β → Prop} {c : Acts Loud Loud.Ans ℕ Tagged ℕ α} {c'} (h : Alike Φ c c') (s u) :
    Lift (fun o o' => (o.1.2.2.1.1 = true ∧ o'.1.2.2.1.1 = true) ∨ Φ o.1.1 o'.1.1 ∧ o.1.2 = o'.1.2 ∧ o.2 = o'.2) 0
      ((c.sim (midCnt hard S X ver (calmOff shape rates @win false)) s).run W.M.step u)
      ((c'.sim (midCnt hard S X ver (calmOff shape rates @win false)) s).run W.M.step u) := by
  induction h generalizing s u with
  | pure h => exact Lift.pure (.inr ⟨h, rfl, rfl⟩)
  | sample p _ ih => exact Lift.bind_same _ fun x e => ih x e _ _
  | query q _ ih =>
    rw [sim_query, sim_query, run_bind, run_bind]
    refine Lift.bind_same _ fun o e => ih _ ?_ _ _
    rcases q with q | c | ⟨_, _⟩
    · trivial
    · simp only [midCnt, midAct, Functor.map_map, run_map, PMF.mem_support_map_iff] at e
      obtain ⟨x, e, rfl⟩ := e
      exact SP.run (fit := fun _ _ => True) (midCall_fit true c _) (fun _ _ _ _ => trivial) _ x e
    · trivial
  | @swap k k' _ ih =>
    have r {ε} (k : Bytes → Acts Loud Loud.Ans ℕ Tagged ℕ ε) (s u) :
        ((Comp.query (Act.own (.rand 32)) k).sim (midCnt hard S X ver (calmOff shape rates @win false)) s).run W.M.step u =
          (bytes 32).bind fun x => ((k x).sim (midCnt hard S X ver (calmOff shape rates @win false)) s).run W.M.step u := rfl
    simp only [r]
    rw [PMF.bind_comm]
    exact Lift.bind_same _ fun y e => Lift.bind_same _ fun x e' => ih x y (length_bytes e') (length_bytes e) _ _
  | @enrol c a x y _ _ e _ ih =>
    have : midCnt hard S X ver (calmOff shape rates @win false) (.game (.call (.enrol c a x y))) s =
        midCnt hard S X ver (calmOff shape rates @win false) (.game (.call (.enrol c a x x))) s := by
      have := calm_enrol shape rates false c a e s.2.1
      simp only [midCnt, midAct]
      exact congrArg (fun p => _ <$> _ <$> (Comp.sim tally p 0).sim (midCall hard S X ver false) s.2.2) this
    rw [sim_query, sim_query, run_bind, run_bind, this]
    exact Lift.bind_same _ fun o _ => ih _ _ _
  | look x y _ ih =>
    have := ih s u
    obtain ⟨n, ⟨_ | _, t⟩, x⟩ := s <;> exact this
  | @stop k k' =>
    have f {ε} (p : Acts Loud Loud.Ans ℕ Tagged ℕ ε) := Lasting.over hard S X ver (g := calmOff shape rates @win false)
      (P := fun s : Bool × _ => s.1 = true) (fun _ _ => id) (lull_frozen shape rates false) p (s := (s.1, (true, s.2.1.2), s.2.2)) rfl u
    exact Lift.of_forall fun o ho o' ho' => .inl ⟨f (k (zeros, 0)) o (by obtain ⟨n, ⟨_ | _, t⟩, x⟩ := s <;> exact ho),
      f (k' (zeros, 0)) o' (by obtain ⟨n, ⟨_ | _, t⟩, x⟩ := s <;> exact ho')⟩

end Sylvanite.Pw
