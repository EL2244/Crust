import Sylvanite.Proof.Math.Passwords.YardOff.Defs
/-! From the raid with a look to the raid, in the ideal world and with hash queries counted. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc Harden
open Sylvanite.Comp hiding pure

section
variable {Q Q' α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type}

theorem bis_under {Q'' : Type} {R'' : Q'' → Type} {Φ : β → γ → Prop} {c : Comp Q R β} {c' : Comp Q R γ} (h : Bis Φ c c')
    (k : ∀ q, σ → Comp Q'' R'' (R q × σ)) (l) :
    Bis (fun o o' => Φ o.1 o'.1 ∧ o.2 = o'.2) (c.sim k l) (c'.sim k l) := by
  induction h generalizing l with
  | pure y => exact .pure ⟨y, rfl⟩
  | query q _ ih => exact (Bis.refl _).bind fun a _ e => e ▸ ih _ _
  | sample p _ ih => exact .sample p fun r => ih r _

/-- Two handlers that agree until the first is lost or the second is won for good. -/
theorem sim_until {N : Model Q' R'} {h : ∀ q, σ → N.Prog (R q × σ)} {h' : ∀ q, τ → N.Prog (R q × τ)}
    (Φ : σ → τ → Prop) (lost : σ → Prop) (won : τ → Prop)
    (keep : ∀ q s, lost s → Bis (fun o _ => lost o.2) (h q s) (h q s))
    (keep' : ∀ q s, won s → Bis (fun o _ => won o.2) (h' q s) (h' q s))
    (step : ∀ q s t, Φ s t → Bis (fun o o' => lost o.2 ∨ won o'.2 ∨ o.1 = o'.1 ∧ Φ o.2 o'.2) (h q s) (h' q t))
    (A : Comp Q R α) {s t} (r : Φ s t) :
    Lift (fun o o' => lost o.2 ∨ won o'.2 ∨ o.1 = o'.1 ∧ Φ o.2 o'.2) 0 (N.run (A.sim h s)) (N.run (A.sim h' t)) := by
  have keeps {σ : Type} {h : ∀ q, σ → N.Prog (R q × σ)} (P : σ → Prop)
      (keep : ∀ q s, P s → Bis (fun o _ => P o.2) (h q s) (h q s)) (q) (s : σ × N.σ) (e : P s.1) :
      ∀ o ∈ (compose h N.step q s).support, P o.2.1 := by
    intro o ho
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    exact bis_support (P := fun o => P o.2) (keep q _ e) _ _ x hx
  refine run_lift_of fun u => ?_
  rw [run_sim, run_sim]
  refine Lift.map_iff ((run_until_bad (fun x y => Φ x.1 y.1 ∧ x.2 = y.2) (lost ·.1) (won ·.1)
    (keeps lost keep) (keeps won keep') ?_ A ⟨r, rfl⟩).mono
    (fun _ _ x => x.imp_right (.imp_right fun y => ⟨y.1, y.2.1⟩)) le_rfl)
  rintro q ⟨s, u⟩ ⟨t, _⟩ ⟨r, rfl⟩ - -
  exact Lift.map_iff ((bis_lift (step q s t r) N.step u).mono
    (fun _ _ x => x.1.imp_right (.imp_right fun y => ⟨y.1, y.2, x.2⟩)) le_rfl)

theorem model_answers (N : Model Q R) (q) : Nonempty (SumR N.RE R q) :=
  let ⟨s, _⟩ := N.init.support_nonempty
  let ⟨o, _⟩ := (N.step q s).support_nonempty
  ⟨o.1⟩
end

namespace Web
variable [Raid.Channel] {α Leak O : Type} {M : Model Bytes H}

/-- As `quiet`; once the flag is set, hash queries get a fixed answer and are not asked. -/
noncomputable def hushed : ∀ q : (M.E ⊕ Bytes) ⊕ (Loud ⊕ Unit), Bool →
    Adv M Leak Raid.Op Raid.Op.Ans (Adv.R M Leak Loud.Ans q × Bool)
  | .inl q, w => if w then pure ((model_answers M q).some, w) else (·, w) <$> Comp.ask (R := Adv.R M Leak Raid.Op.Ans) (.inl q)
  | .inr (.inl q), w => (quiet.step q w).subst fun q => Comp.ask (R := Adv.R M Leak Raid.Op.Ans) (.inr (.inl q))
  | .inr (.inr u), w => (·, w) <$> Comp.ask (R := Adv.R M Leak Raid.Op.Ans) (.inr (.inr u))

noncomputable def muted (B : Adv M Leak Loud Loud.Ans α) : Adv M Leak Raid.Op Raid.Op.Ans α :=
  Prod.fst <$> B.sim hushed false

omit [Raid.Channel] in
theorem muted_cost {x : M.E ⊕ Bytes → ℕ} {v : Raid.Op → ℕ} {v' : Loud → ℕ} (h : ∀ q s, (quiet.step q s).Cost v (v' q))
    {B : Adv M Leak Loud Loud.Ans α} {n} (hB : B.Cost (Sum.elim x (Sum.elim v' fun _ => 0)) n) :
    (muted B).Cost (Sum.elim x (Sum.elim v fun _ => 0)) n := by
  refine (Cost.sim ?_ hB _).map _
  rintro (q | q | q) s
  · dsimp only [hushed]; split
    exacts [.pure .., (Cost.ask _).map _]
  · exact Cost.subst (fun _ => Cost.ask _) (h q s)
  · exact (Cost.ask _).map _

omit [Raid.Channel] in
theorem muted_bounds (B : Adv M Leak Loud Loud.Ans α) (b) (hb : Loud.weights.Bounds B b) :
    Raid.Op.weights.Bounds (muted B) b := by
  have c (f : Raid.Op → ℕ) (k) (hk : ∀ c a x y, f (.enrol c a x y) ≤ k) (q w) :
      (quiet.step q w).Cost f (match q with | .call q => f q | .look _ => 0 | .keep .. => k) := by
    rcases q with q | y | ⟨c, a, y⟩ <;> dsimp only [quiet]
    · split
      exacts [.pure .., (Cost.ask _).map _]
    · exact .pure ..
    · split
      exacts [.pure .., ((Cost.ask _).map _).mono (hk ..)]
  refine ⟨(muted_cost (x := Sum.elim M.cost fun _ => 1) (v := fun _ => 0) (v' := fun _ => 0) (fun _ _ => Cost.zero _) (hb.hash.mono_weight ?_)).mono_weight ?_,
    muted_cost (c _ 0 fun _ _ _ _ => le_rfl) hb.keys, muted_cost (c _ 0 fun _ _ _ _ => le_rfl) hb.thefts,
    muted_cost (c _ 1 fun _ _ _ _ => le_rfl) hb.own, muted_cost (c _ 1 fun _ _ _ _ => le_rfl) hb.calls, hb.pos⟩
  all_goals rintro (_ | _ | _) <;> exact le_rfl

variable (shape : Bytes → Option Shape) (rates : Rate × Rate) (hard : Stretch → Bytes → Bytes → Bytes)
  (S : Scheme Bytes H Leak) (ver : Bool) {W : World Bytes H O} (Y : Simulator M W Leak)

omit [Raid.Channel] in
theorem hyb_front {G β γ RG} (g : Game G RG β) (p : Comp G RG γ) (s) (x : HS Y) :
    (p.subst fun q => Comp.ask (R := Adv.R M Leak RG) (.inr (.inl q))).sim (hybStep hard S Y ver g) (s, x) =
      (fun o => (o.1.1, o.1.2, o.2)) <$> (p.sim g.step s).sim (hcall hard S Y ver) x := by
  rw [sim_subst, sim_sim, Functor.map_map]
  simp only [sim_ask]
  exact (id_map _).symm

variable (win : ∀ {K St SK}, α → Raid.Site K St SK → Prop)

/-- The handler of `muted B` in the raid. -/
noncomputable def behind (q) (s : Bool × Raid.Site ℕ ℕ ℕ × HS Y) :
    W.M.Prog (Adv.R M Leak Loud.Ans q × Bool × Raid.Site ℕ ℕ ℕ × HS Y) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> (hushed q s.1).sim (hybStep hard S Y ver (Raid.raid shape rates false win)) s.2

theorem behind_frozen (q) (s) (x : HS Y) {P : Raid.Site ℕ ℕ ℕ → Prop} (h : P s) :
    Bis (fun o _ => o.2.1 = true ∧ P o.2.2.1) (behind shape rates hard S ver Y win q (true, s, x))
      (behind shape rates hard S ver Y win q (true, s, x)) := by
  rcases q with q | (q | y | ⟨c, a, y⟩) | q <;> exact .pure ⟨rfl, h⟩

theorem behind_step {win' : ∀ {K St SK}, α → Hall K St SK → Prop} (q) (s : Hall ℕ ℕ ℕ) (x : HS Y) (h : s.stop = none) :
    Bis (fun o o' => o.2.1.stop = some none ∨ (∃ u, o.2.1.stop = some (some u) ∧ o'.2.1 = true ∧ Alike u o'.2.2.1) ∨
        o.1 = o'.1 ∧ o'.2 = (false, o.2.1.site, o.2.2) ∧ o.2.1.stop = none)
      (hybStep hard S Y ver (hallOff shape rates win') q (s, x)) (behind shape rates hard S ver Y win q (false, s.site, x)) := by
  rcases q with q | q | q
  · simp only [behind, hushed, Bool.false_eq_true, if_false]
    erw [sim_map, sim_ask]
    simp only [hybStep, Functor.map_map]
    exact Bis.both _ fun _ => Or.inr (.inr ⟨rfl, rfl, h⟩)
  · have e : behind shape rates hard S ver Y win (.inr (.inl q)) (false, s.site, x) =
        (fun o => (o.1.1, o.1.2.1, o.1.2.2, o.2)) <$>
          (((Raid.raid shape rates false win).still.through quiet).step q (false, s.site)).sim (hcall hard S Y ver) x := by
      simp only [behind, hushed, Game.through]
      erw [hyb_front, sim_map]
      simp only [Functor.map_map]; rfl
    rw [e]
    refine (bis_under (quiet_step shape rates win q s h) (hcall hard S Y ver) x).map ?_
    rintro o o' ⟨x | x | ⟨a, b, c⟩, y⟩
    exacts [.inl x, .inr (.inl x), .inr (.inr ⟨a, by rw [b, y]; rfl, c⟩)]
  · exact .pure (.inr (.inr ⟨rfl, rfl, h⟩))

theorem stop_stays {win' : ∀ {K St SK}, α → Hall K St SK → Prop} (q) (s : Hall ℕ ℕ ℕ × HS Y) {z} (h : s.1.stop = some z) :
    Bis (fun o _ => o.2.1.stop = some z) (hybStep hard S Y ver (hallOff shape rates win') q s)
      (hybStep hard S Y ver (hallOff shape rates win') q s) := by
  rcases q with q | q | q
  · exact Bis.both _ fun _ => h
  · exact (bis_under (Hall.stop_keeps shape rates true q s.1 h) _ _).map fun _ _ x => x.1
  · exact .pure h

theorem muted_le (win' : ∀ {K St SK}, α → Hall K St SK → Prop) (lost : Option (Option (Raid.Site ℕ ℕ ℕ)) → Prop)
    (won : Raid.Site ℕ ℕ ℕ → Prop) (l₀ : ¬ lost none) (l₁ : lost (some none))
    (l₂ : ∀ u v, Alike u v → lost (some (some u)) ∨ won v)
    (judge : ∀ a (s : Hall ℕ ℕ ℕ), win' a s → ¬ lost s.stop ∧ (s.stop = none → win a s.site)) (won_win : ∀ a s, won s → win a s)
    (B : Adv M Leak Loud Loud.Ans α) : hybrid hard S Y ver (hallOff shape rates win') B true ≤
      hybrid hard S Y ver (Raid.raid shape rates false win) (muted B) true := by
  have e : hybProg hard S Y ver (Raid.raid shape rates false win) (muted B) = (fun o => (o.1, o.2.2)) <$>
      B.sim (behind shape rates hard S ver Y win) (false, {}, [], Y.init, {}) := by
    change (muted B).sim _ (_, _) = _
    rw [muted, sim_map, sim_sim, Functor.map_map]; rfl
  rw [hybrid, hybrid, e]
  erw [Functor.map_map]
  rw [run_map', run_map', ← pr_true_eq, ← pr_true_eq, Privacy.Pr_map, Privacy.Pr_map]
  refine (Lift.pr_le (sim_until (fun (x : Hall ℕ ℕ ℕ × HS Y) y => y = (false, x.1.site, x.2) ∧ x.1.stop = none)
    (lost ·.1.stop) (fun y => y.1 = true ∧ won y.2.1) (fun q s h => ?_) ?_ ?_ B (s := ({}, [], Y.init, {})) ⟨rfl, rfl⟩) ?_).trans_eq
    (add_zero _)
  · rcases z : s.1.stop with _ | z
    · exact (l₀ (z ▸ h)).elim
    · exact (stop_stays shape rates hard S ver Y q s z).mono fun _ _ y => by rw [y, ← z]; exact h
  · rintro q ⟨_, s, x⟩ ⟨rfl, h⟩
    exact behind_frozen shape rates hard S ver Y win q s x h
  · rintro q ⟨s, x⟩ _ ⟨rfl, h⟩
    refine (behind_step shape rates hard S ver Y win q s x h).mono ?_
    rintro o o' (y | ⟨u, y, z, w⟩ | y)
    exacts [.inl (y ▸ l₁), (l₂ u _ w).imp (y ▸ ·) fun v => .inl ⟨z, v⟩, .inr (.inr y)]
  · intro a b h j
    have j := judge _ _ (@of_decide_eq_true _ (Classical.propDecidable _) j)
    refine @decide_eq_true _ (Classical.propDecidable _) ?_
    rcases h with h | h | ⟨x, y, z⟩
    · exact (j.1 h).elim
    · exact won_win _ _ h.2
    · rw [← x, y]; exact j.2 z

theorem hallOff_or (w w' : ∀ {K St SK}, α → Hall K St SK → Prop) (B : Adv M Leak Loud Loud.Ans α) :
    hybrid hard S Y ver (hallOff shape rates fun x s => w' x s ∨ w x s) B true ≤
      hybrid hard S Y ver (hallOff shape rates w) B true + hybrid hard S Y ver (hallOff shape rates w') B true := by
  have e (v : ∀ {K St SK}, α → Hall K St SK → Prop) : hybProg hard S Y ver (hallOff shape rates v) B =
      hybProg hard S Y ver (hallOff shape rates w) B := by
    unfold hybProg; congr 2; funext s; congr 1; funext q s; rcases q with _ | _ | _ <;> rfl
  simp only [hybrid, run_map', ← pr_true_eq]
  rw [e, e w']
  simp only [Pr, PMF.toOuterMeasure_map_apply]
  refine le_trans (MeasureTheory.measure_mono fun o h => ?_) (MeasureTheory.measure_union_le _ _)
  rcases (@of_decide_eq_true _ (Classical.propDecidable _) h : w' o.1 o.2.1 ∨ w o.1 o.2.1) with x | x
  exacts [.inr (@decide_eq_true _ (Classical.propDecidable _) x), .inl (@decide_eq_true _ (Classical.propDecidable _) x)]

theorem hall_ideal : HallGoal (O := O) (M := M) shape rates hard S ver := fun Y => by
  refine ⟨muted, fun _ => muted_bounds, fun off g p B => ?_, fun off g p B => ?_⟩ <;>
    refine (hallOff_or shape rates hard S ver Y _ _ B).trans (add_le_add ?_ le_rfl)
  · exact muted_le shape rates hard S ver Y _ _ (· ≠ none) (fun _ => False) (· rfl) nofun (fun _ _ _ => .inl nofun)
      (fun _ _ h => ⟨(· h.2.2), fun _ => ⟨h.1, h.2.1⟩⟩) nofun B
  · refine muted_le shape rates hard S ver Y _ _ (fun z => z ≠ none ∧ ¬ ∃ t, z = some (some t) ∧ t.forged ∧ t.Fair off g g p)
      (fun t => t.forged ∧ t.Fair off g g p) (·.1 rfl) ⟨nofun, nofun⟩ (fun u v e => ?_)
      (fun _ _ h => ⟨(·.2 h), fun z => ?_⟩) (fun _ _ => id) B
    · by_cases c : u.forged ∧ u.Fair off g g p
      · rw [e] at c; exact .inr c
      · exact .inl ⟨nofun, by rintro ⟨_, ⟨⟩, x⟩; exact c x⟩
    · obtain ⟨_, x, -⟩ := h; cases z.symm.trans x

end Web
end Sylvanite.Pw
