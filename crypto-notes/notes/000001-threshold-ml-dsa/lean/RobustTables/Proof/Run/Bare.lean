import RobustTables.Proof.Run.BareEnter

/-! # The run for `u`: while the table is clean, the simulated tools read opened values only -/
noncomputable section
namespace RobustTables.Run.Bare
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {U : Sets p.Party p.f}
  {val : Under → Under} {P : Pub Y C} {S : Priv Y C} {N : Notes Y C} {K : Stock Y} {b : Name} {j : p.Party} {u : Y.Sight} {G : Y.Ground} {A β : Type}

/-- Both tables have a collision, or the results are equal and the hidden states are related. -/
def Out (val : Under → Under) (r : (A × Pub Y C) × Priv Y C) (r' : (A × Pub Y C) × Notes Y C × Stock Y) : Prop :=
  (¬ r.1.2.Clean ∧ ¬ r'.1.2.Clean) ∨ (r.1 = r'.1 ∧ Link val r.1.2 r.2 r'.2.1 r'.2.2)
/-- One program under both kinds of answers. -/
def Both (U : Sets p.Party p.f) (val : Under → Under) (x : Code (Y := Y) (C := C) (A × Pub Y C)) (S : Priv Y C) (T : Notes Y C × Stock Y) : Prop :=
  Twin (Out val) (lawWith (valued U val) x S) (lawWith (bareOps U val) x T)
theorem both_pure {a : A × Pub Y C} (h : Link val a.2 S N K) : Both U val (pure a) S (N, K) := Twin.pure (.inr ⟨rfl, h⟩)
theorem both_sample {l : PMF β} {f : β → Code (A × Pub Y C)} {T} (h : ∀ x ∈ l.support, Both U val (f x) S T) : Both U val (sample l >>= f) S T :=
  Twin.same l h
theorem both_act {o : Op Y C} {f : o.Ans → Code (A × Pub Y C)} {T} {R : Priv Y C → Notes Y C → Stock Y → Prop}
    (c : Twin (fun r r' => r.1 = r'.1 ∧ R r.2 r'.2.1 r'.2.2) (valued U val o S) (bareOps U val o T)) (h : ∀ a S N K, R S N K → Both U val (f a) S (N, K)) :
    Both U val (act o >>= f) S T := c.bind fun r _ r' _ k => by rw [← k.1]; exact h r.1 _ _ _ k.2
theorem both_dead {x : Code (A × Pub Y C)} {T} {ch : ChainTab Y} (no : ¬ Proof.Chain.Clean ch)
    (h : ∀ {σ : Type} (ops : (o : Op Y C) → σ → PMF (o.Ans × σ)) (s : σ), ∀ r ∈ (lawWith ops x s).support, r.1.2.ch = ch) : Both U val x S T :=
  Twin.all fun r hr r' hr' => .inl ⟨fun k => no (h _ _ r hr ▸ k), fun k => no (h _ _ r' hr' ▸ k)⟩

omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem fair_step (fair : Fair u b) {y : Y.Reply} (takes : u.Takes b y) (g : Y.Dg) (c : Y.Coins) (h : ¬ ((∃ g, y = .level g) ∧ SeedEngine.Meets Y.node c.2)) :
    Fair { u with last := g, said := u.said ++ [(y, c)] } b := by
  intro i hi hl
  simp only [List.length_append, List.length_singleton] at hl
  by_cases e : i + 1 < u.said.length
  · simpa only [Sight.coin, List.getElem?_append_left e] using fair i hi e
  · have e : i + 1 = u.said.length := by omega
    have lv : ∃ g, y = .level g := by
      unfold levels at hi
      cases y with
      | first => have := takes.1; omega
      | level g => exact ⟨g, rfl⟩
      | opened => have := takes.1; omega
    simpa [Sight.coin, e] using fun k => h ⟨lv, k⟩

section
variable (fit : Fit Y C U) (hG : GoodStep Y C U) (hN : Named Y C U) (hS : Sums Y C U) (hT : Tallied Y C U) (hI : Spanned Y C U) (hM : Masked Y C U)
  (hv : ∀ v, reply (val v) = reply v)
include fit hG in
/-- A call of the chain keeps the invariant and the relation. -/
theorem chained (good : Good U val P S) (link : Link val P S N K) (F : X.Front) {z} (hz : ¬ ∃ b x, z = .name (b, x) ∧ P.offers b = none) {a}
    (ha : a ∈ (chainRo z P.ch).support) (hc : Proof.Chain.Clean a.2) :
    Good U val { P with ch := a.2 } S ∧ Link val { P with ch := a.2 } S N K := by
  refine ⟨((hG fit val).2 ⟨F, ⟨0, 0, 0⟩, .ask (.inl z)⟩ (P, S) ((some a.1, none), { P with ch := a.2 }, S) ?_).2 good hc,
    link.grow fit good (Proof.Chain.ro_extends ha) hc rfl rfl⟩
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨(((some a.1, none), { P with ch := a.2 }), S), ?_, rfl⟩
  simp only [front, steps, if_neg hz]
  exact mem_lawWith_map.2 ⟨(a, S), mem_lawWith_sample.2 ⟨ha, rfl⟩, rfl⟩

include fit hN hS hT hI hM hv in
theorem both_onward (good : Good U val P S) (hc : P.Clean) (link : Link val P S N K) (gr : P.ground b = some G) (hj : j ∈ X.crew b \ C) (hu : Reach P b u)
    (fair : Fair u b) {u₁} (run : P.runs j b = some (u₁, .talking)) (bef : Before u₁ u) (step : u.said.length = u₁.said.length + 1) :
    Both U val (onward G j b u P) S (N, K) := by
  unfold onward
  split_ifs with short
  · refine both_act (say_twin fit hN hS hM hv good hc link gr hj hu short fair fun u' ph r => ?_) fun a S N K h => both_pure (h.same rfl rfl rfl)
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (r.symm.trans run)); omega
  · have := ((good.runs _ _ _ _ run).2.2.2.2.1 rfl).1
    exact both_act (enter_twin fit hN hT hI hM hv good hc link gr hj hu (by omega) run bef step) fun a S N K h =>
      both_sample fun _ _ => both_sample fun _ _ => both_pure (h.same rfl rfl rfl)
  · exact both_pure (link.same rfl rfl rfl)

include fit hG hN hS hT hI hM hv in
theorem both_front (good : Good U val P S) (link : Link val P S N K) (c : Ask Y C) : Both U val (front c P) S (N, K) := by
  obtain ⟨F, v, x⟩ := c
  have still {A : Type} (a : A) : Both U val (pure (a, P)) S (N, K) := both_pure link
  rcases x with (z | z) | k | ⟨b, o⟩ | ⟨j, b, x⟩ | ⟨j, b, y⟩ | ⟨j, b, ρ⟩ | ⟨j, b, E⟩ <;> simp only [front, steps]
  · split_ifs with hz
    · exact still _
    · refine both_sample fun a ha => ?_
      by_cases hc : Proof.Chain.Clean a.2
      · exact both_pure (chained fit hG good link F hz ha hc).2
      · exact Twin.pure (.inl ⟨hc, hc⟩)
  · exact both_sample fun _ _ => both_pure (link.same rfl rfl rfl)
  · exact both_pure (link.fix good k)
  · split_ifs with h
    · exact both_act (R := Link val _) ((fresh_twin good link h.2.1 _).mono fun _ _ _ _ k => ⟨rfl, k⟩) fun _ _ _ _ k => both_pure k
    · exact still _
  · split
    · rename_i G gr
      split_ifs with h
      · refine both_sample fun a ha => ?_
        by_cases hc : Proof.Chain.Clean a.2
        · obtain ⟨good', link'⟩ := chained fit hG good link F (z := .name (b, x)) (fun ⟨_, _, e, n⟩ => ground_offers gr (by cases e; exact n)) ha hc
          refine both_act (say_twin (u := ⟨a.1, a.1, []⟩) fit hN hS hM hv good' hc link' gr h.1.2 ⟨x, .base (Proof.Chain.ro_holds ha)⟩ ?_
            (fun _ _ h => by simp at h) fun u' ph r => by simp [h.2.1] at r) fun _ _ _ _ k => both_pure (k.same rfl rfl rfl)
          unfold Sight.rounds; cases Y.blocks b <;> simp
        · refine both_dead hc fun ops s r hr => ?_
          obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
          obtain rfl := mem_lawWith_pure.1 hr; rfl
      · exact still _
    · exact still _
  · split
    · rename_i G u gr run
      split_ifs with h
      · refine both_sample fun a ha => ?_
        by_cases hc : Proof.Chain.Clean a.2
        · obtain ⟨good', link'⟩ := chained fit hG good link F (z := .step (u.said.length + 1) u.last y) (fun ⟨_, _, e, _⟩ => by cases e) ha hc
          split_ifs with stop
          · exact both_pure (link'.same rfl rfl rfl)
          · obtain ⟨-, -, ⟨x, r⟩, -, talk, -⟩ := good.runs _ _ _ _ run
            exact both_onward fit hN hS hT hI hM hv good' hc link' gr h.1.2 ⟨x, .step (r.mono (Proof.Chain.ro_extends ha)) (Proof.Chain.ro_holds ha)⟩
              (fair_step (talk rfl).2 h.2 _ _ stop) run ⟨rfl, List.prefix_append ..⟩ (by simp)
        · split_ifs
          · exact Twin.pure (.inl ⟨hc, hc⟩)
          · exact both_dead hc fun ops s => onward_ch ops _ _ _ _ _ s
      · exact still _
    · exact still _
  · split
    · split_ifs
      · exact both_pure (link.same rfl rfl rfl)
      · exact still _
    · exact still _
  · split
    · split_ifs
      · refine both_sample fun a _ => both_pure (link.same ?_ ?_ ?_) <;> (dsimp only [comp]; split_ifs <;> rfl)
      · exact still _
    · exact still _
end

end RobustTables.Run.Bare
namespace RobustTables.Run
open Common SeedEngine MoulinTables Bare
variable {p : Profile} {X : Firm p} (Y : X.Course) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f)

theorem bared_of (hG : GoodStep Y C U) (hN : Named Y C U) (hS : Sums Y C U) (hT : Tallied Y C U) (hI : Spanned Y C U) (hM : Masked Y C U) :
    Bared Y C U := fun fit val hv _ A F => by
  refine twin_run (Ok := fun s : Pub Y C × Priv Y C => s.1.Clean) (Ok' := fun t : Pub Y C × Notes Y C × Stock Y => t.1.Clean)
    (Rel := fun s t => s.1 = t.1 ∧ s.1.Clean ∧ Good U val s.1 s.2 ∧ Link val s.1 s.2 t.2.1 t.2.2) (fun c s r hr => ((hG fit val).2 c s r hr).1)
    (fun c t r hr k => ?_) (fun s t h => ⟨h.2.1, h.1 ▸ h.2.1⟩) (fun c s t h => ?_) A F
    ⟨rfl, fun _ _ _ _ h => (nomatch h), (hG fit val).1, fun _ _ => rfl, fun _ _ _ h => (nomatch h), fun _ _ h => absurd rfl h⟩
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact clean_of_sub (front_grows _ c _ _ y hy) k
  · obtain ⟨P, S⟩ := s; obtain ⟨P', N, K⟩ := t
    obtain ⟨rfl, -, good, link⟩ : P = P' ∧ P.Clean ∧ Good U val P S ∧ Link val P S N K := h
    refine Twin.map ((both_front fit hG hN hS hT hI hM hv good link c).mono fun r hr r' _ k => ?_)
    rcases k with k | ⟨e, k⟩
    · exact .inr k
    · by_cases hc : r.1.2.Clean
      · exact .inl ⟨congrArg Prod.fst e, congrArg Prod.snd e, hc,
          ((hG fit val).2 c (P, S) _ ((PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩)).2 good hc, k⟩
      · exact .inr ⟨hc, e ▸ hc⟩

end RobustTables.Run
