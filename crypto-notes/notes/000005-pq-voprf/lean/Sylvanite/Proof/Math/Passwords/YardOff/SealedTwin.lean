import Sylvanite.Proof.Math.Passwords.YardOff.SealedLin
import Sylvanite.Proof.Math.Passwords.YardOff.Slip
import Sylvanite.Proof.Math.Passwords.Sealed.Twin
/-! Secrecy of data keys on the whole web server with offline search. -/
open ENNReal
namespace Sylvanite.Pw.Yard
open Final Final.Model Final.Uc Harden Web Privacy
open Sylvanite.Comp hiding pure
variable [Raid.Channel] {α ι Leak O : Type} {M : Model Bytes H} {W : World Bytes H O} {hard : Stretch → Bytes → Bytes → Bytes}
  {S : Scheme Bytes H Leak} {X : Uc.Simulator M W Leak} {ver : Bool}
  {shape : Bytes → Option Shape} {rates : Rate × Rate} {tenant : Bytes} {tested : Bytes → Bool}

omit [Raid.Channel] in
theorem Agree.fair_iff {K St SK} {b u : Raid.Site K St SK} (h : Agree b u) {off g g' p} : b.Fair off g g' p ↔ u.Fair off g g' p := by
  have e := h.share
  have e₁ : b.secrets = u.secrets := by rw [← e]; rfl
  have e₂ : b.asked = u.asked := by rw [← e]; rfl
  have e₃ : b.corrupt = u.corrupt := by rw [← e]; rfl
  simp only [Raid.Site.Fair, Raid.Site.guesses, Raid.Site.online, e₁, e₂, e₃, h.mine, h.exposed, h.lost, h.tried, h.pw]

def veilEchoes (hs : ∀ k, ∀ s ∈ shape k, s.resp < 2 ^ 20) (real) (win : ∀ {K St SK}, α → State K St SK → Prop) :
    (veiling shape tenant tested real false).Echoes (kept shape rates tenant tested real @win)
      (hallOff shape rates fun (_ : α) _ => True) ℕ Tagged ℕ where
  R s w t := s.2 = w.2 ∧ Rel tenant s.1 w.1 t
  init := let ⟨_, _, a, b, c⟩ := (echoes (rates := rates) (tenant := tenant) (K := ℕ) (St := Tagged) (SK := ℕ)
      (win := fun (_ : α) _ => True) (win' := fun _ _ => False) hs fun _ _ _ _ _ => False.elim).init
    ⟨({}, {}), {}, rfl, rfl, rfl, by cases a; cases b; exact c⟩
  step := by
    rintro q ⟨s, v⟩ ⟨w, _⟩ t ⟨rfl, h⟩
    have e : Act.over (K := ℕ) (St := Tagged) (SK := ℕ) (hallOff shape rates fun (_ : α) _ => True) =
        Act.over (hall shape rates true fun (_ : α) _ => True) := by funext a s; cases a <;> rfl
    exact e ▸ veiled_over hs real q v h
  tick _ _ := rfl
  judge _ _ _ _ _ _ := @decide_eq_true _ (Classical.propDecidable _) trivial

variable (hard S X ver shape rates tenant tested) in
/-- For the layer over the raid: the probability that `E` holds, the veil is whole and no forgery has stopped
the raid. -/
noncomputable def calmPr (real twin b : Bool) (A : Adv M Leak Op Op.Ans α) (E : α → Raid.Site ℕ Tagged ℕ → Prop) : ℝ≥0∞ :=
  (veiling shape tenant tested real twin).midPr hard S X ver Op.soft Op.toll (calmOff shape rates (fun (_ : Unit × Bool) _ => True) b)
    (false, {}) A fun a w s => E a s.2 ∧ w.2.Whole ∧ s.1 = false

theorem keptOff_calm {ok} (hW : W.M.Pointwise ok) (hs : ∀ k, ∀ s ∈ shape k, s.resp < 2 ^ 20) (off g p real)
    (A : Adv M Leak Op Op.Ans Bool) :
    let P := hybrid hard S X ver (sealedOff shape rates tenant tested off g p real) A true
    let Q := calmPr hard S X ver shape rates tenant tested real false false A fun a s => a ∧ s.Fair off g g p
    let β := (veiling shape tenant tested real false).midPr hard S X ver Op.soft Op.toll
      (hallOff shape rates fun (_ : Bool) _ => True) {} A fun _ _ s => s.slipped
    P ≤ Q + β ∧ Q ≤ P + β := by
  intro P Q β
  let C := veiling shape tenant tested real false
  let Z := hallOff shape rates fun (_ : Bool) _ => True
  let Y := calmOff shape rates (fun (_ : Unit × Bool) _ => True) false
  have u₁ := echo_both hard S X ver (m := kept shape rates tenant tested real fun (b : Bool) s => b ∧ s.book.Fair off g g p ∧ s.first = none)
    (τ := fun m (s : State _ _ _ × Veil) => (s.1.ticked m, s.2)) (fee := Op.toll)
    (veilEchoes (rates := rates) (tenant := tenant) (tested := tested) hs real fun (b : Bool) s => b ∧ s.book.Fair off g g p ∧ s.first = none) hW
    (fun n _ _ _ h => ⟨h.1, h.2.ticked n⟩) (sealedOff_linear shape rates tenant tested off g p real)
    (hallOff_lag shape rates _ fun _ _ _ _ => id) (veilFair shape tenant tested real false) (t := {}) rfl A
  have u₂ (B : Option (Option (Raid.Site ℕ Tagged ℕ)) → Prop) (B' : Bool → Prop) (n : ¬ B none) (n' : ¬ B' false)
      (x₀ : B (some none)) (y : ∀ u, B (some (some u)) ∨ B' true) :=
    have k : ∀ q (s : Hall ℕ Tagged ℕ), B s.stop → Bis (fun o _ => B o.2.stop) (Z.step q s) (Z.step q s) := fun q s h => by
      rcases e : s.stop with _ | z
      · exact (n (e ▸ h)).elim
      · exact (Hall.stop_keeps shape rates true q s e).mono fun _ _ y => by rw [y, ← e]; exact h
    have k' : ∀ q (s : Bool × Raid.Site ℕ Tagged ℕ), B' s.1 → Bis (fun o _ => B' o.2.1) (Y.step q s) (Y.step q s) := fun q s h => by
      rcases e : s.1 with _ | _
      · exact (n' (e ▸ h)).elim
      · exact (lull_frozen shape rates false q s e).mono fun _ _ y => by rw [y, ← e]; exact h
    mid_until hard S X ver (C := C) (C' := C) (soft := Op.soft) (fee := Op.toll) (g := Z) (g' := Y)
      (fun w s w' t => w = w' ∧ t = (false, s.site) ∧ s.stop = none) (fun _ s => B s.stop) (fun _ s => B' s.1)
      (fun _ _ _ _ _ h => ⟨h.1, by rw [h.2.1]; rfl, h.2.2⟩) (fun _ _ _ => id) (fun _ _ _ => id)
      (fun q w s h => Lasting.over hard S X ver (g := Z) (P := fun s => B s.stop) (fun _ _ => id) k _ h)
      (fun q w s h => Lasting.over hard S X ver (g := Y) (P := fun s => B' s.1) (fun _ _ => id) k' _ h)
      (by
        rintro q w s _ t x ⟨rfl, h⟩
        refine (Upto.over hard S X ver (g := Z) (g' := Y) (Φ := fun s t => t = (false, s.site) ∧ s.stop = none)
          (B := fun s => B s.stop) (B' := fun s => B' s.1) (fun _ _ _ h => ⟨by rw [h.1]; rfl, h.2⟩) (fun _ _ => id) (fun _ _ => id)
          k k' ?_ _ h 0 x).mono (fun _ => id) (fun _ => id)
          fun _ _ z => .inr (.inr ⟨congrArg Prod.fst z.1, z.2.1, z.2.2.1, congrArg Prod.snd z.1, z.2.2.2⟩)
        rintro q s _ ⟨rfl, h⟩
        have := quiet_step shape rates (fun (_ : Unit) _ => True) q s h
        erw [calm_step, ← lull_open] at this
        refine this.mono ?_
        rintro _ _ (z | ⟨_, z, z', -⟩ | z)
        exacts [.inl (z ▸ x₀), (y _).imp (z ▸ ·) fun c => .inl (z' ▸ c), .inr (.inr z)])
      (t := {}) (t' := (false, {})) ⟨rfl, rfl, rfl⟩ A
  let V (a : Bool) (w : Ways ℕ Tagged × Veil) (s : Hall ℕ Tagged ℕ) := (a ∧ s.site.Fair off g g p) ∧ w.2.Whole ∧ s.stop = none
  have j (a) (s : State ℕ Tagged ℕ × Veil) : (kept shape rates tenant tested real fun (b : Bool) s =>
      b ∧ s.book.Fair off g g p ∧ s.first = none).judge a s = true ↔ (a ∧ s.1.book.Fair off g g p ∧ s.1.first = none) ∧ s.2.Whole := by
    simp only [kept, decide_eq_true_eq]
  have late {u t : Hall ℕ Tagged ℕ} (h : Late 0 u t) : u.site = t.site ∧ u.slipped = t.slipped ∧ (u.stop = none ↔ t.stop = none) ∧
      (u.stop = some none ↔ t.stop = some none) := by
    obtain ⟨_, x⟩ := h.stop
    refine ⟨h.site.trans (Raid.Site.ticked_zero _), h.slipped, by rw [x, Option.map_eq_none_iff], ?_⟩
    rw [x]; rcases t.stop with _ | _ | _ <;> simp
  constructor
  · refine ((u₁ fun a w s => V a w s ∨ s.slipped).1 ?_).trans ((Pr_or ..).trans (add_le_add
      ((u₂ (· ≠ none) (fun _ => False) (· rfl) id nofun (fun _ => .inl nofun) V _).1 ?_) le_rfl))
    · rintro a s w u t ⟨e, h⟩ l x
      obtain ⟨l₁, l₂, l₃, -⟩ := late l
      obtain ⟨⟨x, y, f⟩, z⟩ := (j ..).1 x
      exact (h.stops.imp (l₂ ▸ ·) fun c => ⟨⟨x, l₁ ▸ h.agree.fair_iff.1 y⟩, e ▸ z, l₃.1 (by rwa [f] at c)⟩).symm
    · rintro a w s _ _ t (h | h | ⟨rfl, rfl, rfl, -⟩) x
      exacts [(h x.2.2).elim, h.elim, ⟨x.1, x.2.1, rfl⟩]
  · refine ((u₂ (· = some none) (· = true) nofun nofun rfl (fun _ => .inr rfl) (fun a w s => V a w s ∨ s.stop = some none) _).2 ?_).trans
      ((Pr_mono _ (F := fun o : Bool × (Ways ℕ Tagged × Veil) × Hall ℕ Tagged ℕ × Mid X => ((V o.1 o.2.1 o.2.2.1 ∨ o.2.2.1.stop = some none) ∧ ¬ o.2.2.1.slipped) ∨ o.2.2.1.slipped)
        fun _ _ h => (em _).elim .inr fun x => .inl ⟨h, x⟩).trans ((Pr_or ..).trans (add_le_add
          ((u₁ fun a w s => (V a w s ∨ s.stop = some none) ∧ ¬ s.slipped).2 ?_) le_rfl)))
    · rintro a w s _ _ t (h | h | ⟨rfl, rfl, rfl, h⟩) x
      exacts [.inr h, (nomatch x.2.2.symm.trans h), .inl ⟨x.1, x.2.1, h⟩]
    · rintro a s w u t ⟨e, h⟩ l ⟨x, n⟩
      obtain ⟨l₁, l₂, l₃, l₄⟩ := late l
      have c := h.stops.resolve_left (l₂ ▸ n)
      rcases f : s.1.first with _ | b <;> rw [f] at c
      · have x := x.resolve_right fun y => by simp [l₃.1 c] at y
        exact (j ..).2 ⟨⟨x.1.1, h.agree.fair_iff.2 (l₁ ▸ x.1.2), f⟩, e ▸ x.2.1⟩
      · obtain ⟨_, c, -⟩ := c
        rcases x with x | x
        exacts [by simp [l₃.2 x.2.2] at c, by simp [l₄.2 x] at c]

omit [Raid.Channel] in
theorem ever_of {G RG β γ} {P : γ → Prop} {p : Acts G RG ℕ Tagged ℕ γ} (h : Bis (fun a _ => P a) p p) (g : Game G RG β) (s) :
    Lasting (P ·.1) (p.sim (midCnt hard S X ver g) s) := .of_bis ((bis_under h _ s).mono fun _ _ x => x.1)

theorem twinOff (A : Adv M Leak Op Op.Ans α) (E) : calmPr hard S X ver shape rates tenant tested false false false A E =
    calmPr hard S X ver shape rates tenant tested true true false A E := by
  let Y := calmOff shape rates (fun (_ : Unit × Bool) _ => True) false
  let B (w : Ways ℕ Tagged × Veil) (s : Bool × Raid.Site ℕ Tagged ℕ) := ¬ w.2.Whole ∨ s.1 = true
  have wh {y y' : Ways ℕ Tagged × Veil} (r : Rn y y') : y.2.Whole ↔ y'.2.Whole := by rw [r.1]; exact y'.2.whole_swap
  have grow (r t q w s) (h : ¬ w.2.Whole) : Lasting (fun o => ¬ o.1.2.2.Whole)
      (((veiling shape tenant tested r t).step q w).sim (midCnt hard S X ver Y) s) := fun u o ho =>
    mt (ever_of (veiled_grows tenant tested r t q w) Y s u o ho).whole h
  have keep (r t q w s) (h : B w s.2.1) : Lasting (fun o => B o.1.2 o.2.2.1)
      (((veiling shape tenant tested r t).step q w).sim (midCnt hard S X ver Y) s) := fun u o ho =>
    h.imp (grow r t q w s · u o ho) fun h => Lasting.over hard S X ver (g := Y) (P := fun s => s.1 = true) (fun _ _ => id)
      (lull_frozen shape rates false) _ h u o ho
  have step (q y y' s) (r : Rn y y') (u) : Lift (fun o o' => (B o.1.1.2 o.1.2.2.1 ∧ B o'.1.1.2 o'.1.2.2.1) ∨
      (o.1.1.1 = o'.1.1.1 ∧ o.1.2.1 = o'.1.2.1 ∧ o.1.2.2.2 = o'.1.2.2.2 ∧ Rn o.1.1.2 o'.1.1.2 ∧ o.1.2.2.1 = o'.1.2.2.1) ∧ o.2 = o'.2) 0
      ((((veiling shape tenant tested false false).step q y).sim (midCnt hard S X ver Y) s).run W.M.step u)
      ((((veiling shape tenant tested true true).step q y').sim (midCnt hard S X ver Y) s).run W.M.step u) := by
    by_cases x : y'.2.Whole
    swap
    · exact Lift.of_forall fun o c o' c' => .inl ⟨.inl (grow _ _ q y s (mt (wh r).1 x) u o c), .inl (grow _ _ q y' s x u o' c')⟩
    rcases twin_step (SK := ℕ) shape tenant tested q r x with z | z
    · refine (z.upto hard S X ver shape rates _ s u).mono ?_ le_rfl
      rintro _ _ (a | ⟨a | a, b⟩)
      exacts [.inl ⟨.inr a.1, .inr a.2⟩, .inl ⟨.inl a.1, .inl a.2⟩,
        .inr ⟨⟨a.1, by rw [b.1], by rw [b.1], a.2, by rw [b.1]⟩, b.2⟩]
    · exact Lift.of_forall fun o c o' c' => .inl ⟨.inl (ever_of z.1 Y s u o c), .inl (ever_of z.2 Y s u o' c')⟩
  have U := @mid_until _ _ _ _ α _ _ _ _ _ _ hard S X ver (veiling shape tenant tested false false) (veiling shape tenant tested true true)
    Op.soft Op.toll Y Y fun w s w' s' => Rn w w' ∧ s = s'
  refine le_antisymm ((U B (fun _ _ => False) (fun _ _ _ _ _ h => ⟨h.1, h.2 ▸ rfl⟩) (fun _ _ _ => id) (fun _ _ _ => id) (keep _ _)
    (fun _ _ _ => False.elim) ?_ ⟨rn_init, rfl⟩ A _ _).1 ?_) ((U (fun _ _ => False) B (fun _ _ _ _ _ h => ⟨h.1, h.2 ▸ rfl⟩)
    (fun _ _ _ => id) (fun _ _ _ => id) (fun _ _ _ => False.elim) (keep _ _) ?_ ⟨rn_init, rfl⟩ A _ _).2 ?_)
  · rintro q y s y' _ x ⟨r, rfl⟩ u
    exact (step q y y' _ r u).mono (fun _ _ z => z.imp (·.1) .inr) le_rfl
  · rintro _ _ _ _ _ _ ((z | z) | z | ⟨rfl, r, rfl⟩) c
    exacts [(z c.2.1).elim, (nomatch c.2.2.symm.trans z), z.elim, ⟨c.1, (wh r).1 c.2.1, c.2.2⟩]
  · rintro q y s y' _ x ⟨r, rfl⟩ u
    exact (step q y y' _ r u).mono (fun _ _ z => .inr (z.imp_left (·.2))) le_rfl
  · rintro _ _ _ _ _ _ (z | (z | z) | ⟨rfl, r, rfl⟩) c
    exacts [z.elim, (z c.2.1).elim, (nomatch c.2.2.symm.trans z), ⟨c.1, (wh r).2 c.2.1, c.2.2⟩]

section
variable {G σ β : Type} {RG : G → Type} (hard S X ver)

noncomputable def stepCnt (st : ∀ q, σ → Hon ℕ Tagged ℕ (RG q × σ)) (tk : ℕ → σ → σ) :
    ∀ a : Pw.Act G ℕ Tagged ℕ, ℕ × σ × Mid X → W.M.Prog (a.Ans RG × ℕ × σ × Mid X)
  | .game q, s => (fun o => ((o.1.1.1, o.1.2), s.1, o.1.1.2, o.2)) <$>
      ((st q s.2.1).sim tally 0).sim (midCall hard S X ver false) s.2.2
  | .own c, s => (fun o => (o.1, s.1 + (Pw.Act.own (G := G) c).fins, if (Pw.Act.own (G := G) c).fins = 0 then s.2.1 else tk 1 s.2.1, o.2)) <$>
      midCall hard S X ver true c s.2.2
  | .again .., s => pure (s.2.2.last, s)

omit [Raid.Channel] in
theorem midCnt_eq (g : Game G RG β) : midCnt hard S X ver g = stepCnt hard S X ver g.step g.tick := by
  funext a s
  rcases a with _ | _ | _ <;> simp only [midCnt, midAct, stepCnt, Functor.map_map] <;> rfl

def _root_.Sylvanite.Pw.Game.rejudge (g : Game G RG β) (j : ∀ {K St SK}, ι → g.σ K St SK → Bool) : Game G RG ι :=
  ⟨g.σ, g.init, g.step, g.tick, j⟩

omit [Raid.Channel] in
theorem midPr_rejudge {G' RG'} (C : Cast G RG G' RG') (soft fee) (g : Game G RG β) (j : ∀ {K St SK}, ι → g.σ K St SK → Bool) (t)
    (A : Adv M Leak G' RG' α) (E) : C.midPr hard S X ver soft fee (g.rejudge j) t A E = C.midPr hard S X ver soft fee g t A E := by
  have : midAct hard S X ver (g.rejudge j) = midAct hard S X ver g := by funext a s; rcases a with (_ | _ | _) | _ <;> rfl
  have e : C.midStep hard S X ver soft fee (g.rejudge j) = C.midStep hard S X ver soft fee g := by
    funext q s; rcases q with _ | _ | _ <;> simp only [Cast.midStep, this] <;> rfl
  simp only [Cast.midPr, Cast.midRun, e]; rfl

omit [Raid.Channel] in
theorem hybrid_rejudge (g : Game G RG β) (f : ι → β) (A : Adv M Leak G RG ι) :
    hybrid hard S X ver (g.rejudge fun a s => g.judge (f a) s) A = hybrid hard S X ver g (f <$> A) := by
  have e : hybStep hard S X ver (g.rejudge fun a s => g.judge (f a) s) = hybStep hard S X ver g := by
    funext q s; rcases q with _ | _ | _ <;> rfl
  simp only [hybrid, hybProg, map_bind, sim_map, Functor.map_map, e]; rfl
end

variable (hard S X ver shape rates) in
noncomputable abbrev lullCnt (b : Bool) :=
  stepCnt hard S X ver (lullStep (K := ℕ) (St := Tagged) (SK := ℕ) shape rates b) fun n s => (s.1, s.2.ticked n)

theorem lullCnt_eq (b) : midCnt hard S X ver (calmOff shape rates (fun (_ : Unit × Bool) _ => True) b) =
    lullCnt hard S X ver shape rates b := midCnt_eq ..

theorem lull_even (q) (e : Loud.even q) (s : Bool × Raid.Site ℕ Tagged ℕ) :
    lullStep shape rates true q s = lullStep shape rates false q s := by
  rcases q with q | _ | _
  · cases q
    case load => simp only [lullStep, Raid.Site.step]
    all_goals exact calm_even (shape := shape) (rates := rates) _ e s
  all_goals exact calm_even (shape := shape) (rates := rates) _ e s

theorem evenly_lull {γ} {p : Acts Loud Loud.Ans ℕ Tagged ℕ γ} (x : Evenly p) (b g s) :
    (steer b g p).sim (lullCnt hard S X ver shape rates true) s = p.sim (lullCnt hard S X ver shape rates false) s := by
  refine x.sim (fun c s e => ?_) s
  have off : (Comp.ask c).sim (lullCnt hard S X ver shape rates true) s = lullCnt hard S X ver shape rates false c s := by
    rw [sim_ask]
    rcases c with q | _ | _
    exacts [by simp only [stepCnt, lull_even q (e q rfl)], by simp only [stepCnt], by simp only [stepCnt]]
  cases b; · exact off
  rcases c with (q | _ | _) | _ | _
  · cases q
    case enrol c a x y =>
      cases e _ rfl
      refine (sim_ask (lullCnt hard S X ver shape rates true)
        (.game (.call (.enrol c a (if (g x).length = x.length then g x else x) x))) s).trans ?_
      simp only [stepCnt, lullStep]
      rw [calm_enrol shape rates true c a (by split <;> simp [*])]; rfl
    all_goals exact off
  all_goals exact off

theorem true_lull (q x s) : (Ways.veiled shape tenant tested true true q x).sim (lullCnt hard S X ver shape rates true) s =
    (Ways.veiled shape tenant tested true false q x).sim (lullCnt hard S X ver shape rates false) s := by
  have e {γ} (p : Acts Loud Loud.Ans ℕ Tagged ℕ γ) (x : Evenly p) (b g s) :=
    evenly_lull (hard := hard) (S := S) (X := X) (ver := ver) (shape := shape) (rates := rates) x b g s
  generalize lullCnt hard S X ver shape rates true = k, lullCnt hard S X ver shape rates false = k' at e
  have e₀ {γ} (p : Acts Loud Loud.Ans ℕ Tagged ℕ γ) (x : Evenly p) (s) : p.sim k s = p.sim k' s := by
    rw [← e p x false id s, steer_false]
  have e₁ (q w g s) := e _ (even_step (K := ℕ) (St := Tagged) (SK := ℕ) shape tenant q w) true g s
  have e₂ (q w s) := e₀ _ (even_step (K := ℕ) (St := Tagged) (SK := ℕ) shape tenant q w) s
  obtain ⟨w, v⟩ := x
  cases q
  case enrol => simp only [Ways.veiled, sim_bind, e₀ _ (.own _), e₁, steer_false, pure_def, sim_pure]
  all_goals simp only [Ways.veiled, sim_map, e₁, e₂, steer_false]

theorem trueOff (A : Adv M Leak Op Op.Ans α) (E) : calmPr hard S X ver shape rates tenant tested true false false A E =
    calmPr hard S X ver shape rates tenant tested true true true A E := by
  let Y b := calmOff shape rates (fun (_ : Unit × Bool) _ => True) b
  have := mid_until hard S X ver (C := veiling shape tenant tested true false) (C' := veiling shape tenant tested true true)
    (soft := Op.soft) (fee := Op.toll) (g := Y false) (g' := Y true) (fun w s w' s' => w = w' ∧ s = s') (fun _ _ => False)
    (fun _ _ => False) (fun _ _ _ _ _ h => ⟨h.1, h.2 ▸ rfl⟩) (fun _ _ _ => id) (fun _ _ _ => id) (fun _ _ _ => False.elim)
    (fun _ _ _ => False.elim) (by
      rintro q w s _ _ x ⟨rfl, rfl⟩
      refine .of_bis ?_
      have z := true_lull (hard := hard) (S := S) (X := X) (ver := ver) (shape := shape) (rates := rates) (tenant := tenant)
        (tested := tested) q w (0, s, x)
      rw [← lullCnt_eq, ← lullCnt_eq] at z
      refine (congrArg (Bis _ _) z).mpr ((Bis.refl _).mono fun _ _ e => e ▸ ?_)
      exact .inr (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩))
    (t := (false, {})) (t' := (false, {})) ⟨rfl, rfl⟩ A (fun a w s => E a s.2 ∧ w.2.Whole ∧ s.1 = false)
    fun a w s => E a s.2 ∧ w.2.Whole ∧ s.1 = false
  refine le_antisymm (this.1 ?_) (this.2 ?_) <;> rintro _ _ _ _ _ _ (z | z | ⟨rfl, rfl, rfl⟩) c <;> first | exact z.elim | exact c

/-! ### From the world between to the raid -/

variable (Z : Shadow hard S X ver) {ok} (hW : W.M.Pointwise ok)
include hW

omit [Raid.Channel] in
theorem told_hybrid {G G' RG RG'} (C : Cast G RG G' RG') (f : ∀ {K St SK}, C.ω K St SK → Bool) (soft fee) {g : Game G RG (α × Bool)} {t junk}
    (hi : g.init = pure t) (z : ∀ s : g.σ ℕ Tagged ℕ, g.tick 0 s = s) (l : g.Linear) (J : g.Junk junk) (A : Adv M Leak G' RG' α) :
    (C.midPr hard S X ver soft fee g t A fun a w s => g.judge (a, f w) s) = hybrid hard S Z.Y ver g
      ((C.telling f).helped hard (Sum.elim soft fun _ => false) (Sum.elim fee fun _ => 0) junk (andTell A)) true := by
  have := mid_eq_aided hard S X ver Z (C.telling f) (Sum.elim soft fun _ => false) (Sum.elim fee fun _ => 0) g id junk hW l ⟨J⟩ (andTell A)
  rw [id_map] at this
  rw [← this, Cast.mid_pr hard S X ver _ _ _ hi]
  exact (telling_pr hard S X ver C f soft fee g t z A fun a s => g.judge a s).symm

theorem calm_raid (off g p b) (A : Adv M Leak Op Op.Ans Bool) :
    (calmPr hard S X ver shape rates tenant tested true true b A fun a s => a ∧ s.Fair off g g p) =
      hybrid hard S Z.Y ver (Raid.sealed shape rates off g p b) ((fun o => o.1.1 && o.1.2 && !o.2) <$>
        lull.full (helper shape tenant tested hard true true A)) true := by
  let win {K St SK} (x : (Bool × Bool) × Bool) (s : Raid.Site K St SK) : Prop := (x.1.1 && x.1.2 && !x.2) ∧ s.Fair off g g p
  have l : (Raid.raid shape rates b @win).Linear := Raid.raid_linear shape rates _ _ fun _ _ _ _ _ => and_congr .rfl (Raid.Site.fair_map ..)
  have := told_hybrid Z hW (veiling shape tenant tested true true) (fun w => by classical exact decide w.2.Whole) Op.soft Op.toll
    (g := calmOff shape rates @win b) (t := (false, {})) rfl (fun s => Prod.ext rfl s.2.ticked_zero) (calmOff_linear shape rates _ b l)
    (calmOff_junk shape rates _ b) A
  rw [calmOff_hybrid] at this
  refine Eq.trans ?_ (this.trans ?_)
  · refine Eq.trans ?_ (midPr_rejudge hard S X ver _ _ _ (calmOff shape rates (fun (_ : Unit × Bool) _ => True) b)
      (calmOff shape rates @win b).judge _ A _).symm
    unfold calmPr
    congr 1; funext a w s
    simp only [calmOff, calm, Raid.raid, win, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
    exact propext ⟨fun x => ⟨⟨⟨x.1.1, x.2.1⟩, x.2.2⟩, x.1.2⟩, fun x => ⟨⟨x.1.1.1, x.2⟩, x.1.1.2, x.1.2⟩⟩
  · exact congrArg (· true) (hybrid_rejudge hard S Z.Y ver (Raid.sealed shape rates off g p b) _ _)

theorem slip_mid (real) (A : Adv M Leak Op Op.Ans Bool) :
    ((veiling shape tenant tested real false).midPr hard S X ver Op.soft Op.toll
      (hallOff shape rates fun (_ : Bool) _ => True) {} A fun _ _ s => s.slipped) =
      hybrid hard S Z.Y ver (hallOff shape rates fun _ s => s.slipped) (helper shape tenant tested hard real false A) true := by
  have := told_hybrid Z hW (veiling shape tenant tested real false) (fun w => by classical exact decide w.2.Whole)
    Op.soft Op.toll (g := hallOff shape rates fun (_ : Bool × Bool) s => s.slipped) (t := {}) rfl
    (fun s : Hall .. => congrArg (fun x => { s with site := x }) s.site.ticked_zero) (slipped_linear shape rates)
    (hallOff_junk shape rates _) A
  refine Eq.trans ?_ this
  refine Eq.trans ?_ (midPr_rejudge hard S X ver _ _ _ (hallOff shape rates fun (_ : Bool) _ => True)
    (hallOff shape rates fun (_ : Bool × Bool) s => s.slipped).judge _ A _).symm
  congr 1; funext a w s
  simp only [hallOff, hall, decide_eq_true_eq]

omit hW Z
variable {Γ : Played M Leak} {a c : ℕ} {o : Oprf M Leak} {X : Uc.Simulator M (World.rom Bytes H encD) Leak}

theorem sealedOff_le [Raid.Ver shape ver] (h : RomAid hard Γ S a c ver o X) (Z : Shadow hard S X ver)
    (hs : ∀ k, ∀ s ∈ shape k, s.resp < 2 ^ 20) : SealedOff shape Γ o (Raid.raidWork a c) romTwin romErr := by
  have I : Raid.Secure (fun g => hybrid hard S Z.Y ver g) shape (.free _ _) (Raid.raidWork a c) romTwin romErr true :=
    romErr_eq ▸ Raid.secure_of terms_rom twin_rom h.one (h.ideal Z).worlds
  intro r t x off g p A b T e
  have v y z := helper_bounds shape t x hard y z e.1
  have u := lull_bounds (v true true)
  have z := I.sealed r off g p ((fun o => o.1.1 && o.1.2 && !o.2) <$> lull.full (helper shape t x hard true true A)) _ T (fun _ => rfl)
    ⟨⟨u.hash.map _, u.keys.map _, u.thefts.map _, u.own.map _, u.calls.map _, u.pos⟩, trivial⟩
  simp only [Oprf.at', Oprf.free, add_zero] at z
  have k y := keptOff_calm (hard := hard) (S := S) (X := X) (ver := ver) (rates := r) (tenant := t) (tested := x) Pointwise.rom hs off g p y A
  have s y := (slip_mid (rates := r) (tenant := t) (tested := x) Z Pointwise.rom y A).trans_le
    (slip_ideal hard S ver shape r Z.Y a c h.ha h.hc (h.ideal Z).1 _ _ _ (v y false))
  have k₀ := k false
  have k₁ := k true
  dsimp only at k₀ k₁
  rw [twinOff, calm_raid Z Pointwise.rom] at k₀
  rw [trueOff, calm_raid Z Pointwise.rom] at k₁
  have cl y := h.close (sealedOff_linear shape r t x off g p y) (keptOff_covered ..) e
  dsimp only
  rw [add_assoc _ (romErr ..)]
  refine two_le (cl false) (cl true) ?_
  rw [← add_assoc, two_mul, ← add_assoc]
  have z₀ := tsub_le_iff_left.1 (le_sup_left.trans z)
  have z₁ := tsub_le_iff_left.1 (le_sup_right.trans z)
  refine sup_le (tsub_le_iff_left.2 ?_) (tsub_le_iff_left.2 ?_)
  · exact k₀.1.trans ((add_le_add (z₀.trans (add_le_add (k₁.2.trans (add_le_add le_rfl (s true))) le_rfl)) (s false)).trans_eq (by ring))
  · exact k₁.1.trans ((add_le_add (z₁.trans (add_le_add (k₀.2.trans (add_le_add le_rfl (s false))) le_rfl)) (s true)).trans_eq (by ring))

end Sylvanite.Pw.Yard
