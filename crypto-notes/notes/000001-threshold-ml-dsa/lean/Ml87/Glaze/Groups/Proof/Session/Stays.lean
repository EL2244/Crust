import Ml87.Glaze.Groups.Proof.Session.Runs
-- A copy of `Ml87.Glaze.Joined.Proof.Session.Stays` for keys on small groups.
/-! # Sessions: a hit and a failed proof stay visible -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)

/-- Filled cells of the table and of `made` stay filled. -/
def Grows (s s' : Sim Γ) : Prop := (∀ z, s.table z ≠ none → s'.table z ≠ none) ∧ ∀ x, s.made x ≠ none → s'.made x ≠ none
theorem Grows.refl (s : Sim Γ) : Grows s s := ⟨fun _ h => h, fun _ h => h⟩
theorem update_ne_none {ι : Type} {_ : DecidableEq ι} {β : ι → Type} {t : (i : ι) → Option (β i)} {i i' : ι} (v : β i) (h : t i' ≠ none) :
    update t i (some v) i' ≠ none := by
  by_cases e : i' = i
  · subst e; simp
  · rwa [update_of_ne e]
theorem runs_ora {Q : Type} {R : Q → Type} {ok : Q → Prop} {s₀ s : Sim Γ} (z : Ora Γ) (h : Grows s₀ s) :
    Runs ok (fun r => Grows s₀ r.2) (Sim.ora (R := R) z s) :=
  Runs.elim (fun _ => Runs.map fun _ => ⟨fun y hy => update_ne_none _ (h.1 y hy), h.2⟩) fun _ _ => h
/-- The calls that fill or read the cell of a seed. -/
def Touch (s : Sim Γ) (y : Inner Γ) : Low U Z → Prop
  | .arm x => s.made x = none
  | .seed x => ∃ m e, y = .act x.2.2 (.open x.1 x.2.1 m e)
  | _ => True
theorem runs_cell {Q ι β : Type} {R : Q → Type} {ok : Q → Prop} (t : ι → Option β) (n : ι) {p : Prog Q R β}
    (h : Runs ok (fun _ => True) p) : Runs ok (fun _ => True) (cell t n p) :=
  Runs.elim (fun _ => Runs.map h) fun _ _ => trivial
theorem runs_poolServe {Q : Type} {R : Q → Type} {ok : Q → Prop} {tossing dealing}
    (h2 : ∀ p n, Runs (R := R) ok (fun _ => True) (tossing p n)) (h3 : ∀ p τ n, Runs ok (fun _ => True) (dealing p τ n)) (p : Pool Γ) (c x) :
    Runs ok (fun _ => True) (p.serve (M := Prog Q R) sample tossing dealing c x) := by
  rcases c with _ | i <;> cases x <;> simp only [Pool.serve]
  all_goals first
    | trivial
    | exact Runs.ite (fun _ => Runs.map (Runs.sample _)) fun _ => trivial
    | exact Runs.ite (fun _ => Runs.map (runs_cell _ _ (h2 ..))) fun _ => trivial
    | exact Runs.elim (fun _ => trivial) fun _ _ => Runs.ite (fun _ => Runs.map (runs_cell _ _ (h3 ..))) fun _ => trivial
    | exact Runs.elim (fun _ => trivial) fun _ _ => Runs.ite (fun _ => (runs_cell _ _ (h2 ..)).bind fun _ _ =>
        (runs_cell _ _ (h3 ..)).bind fun _ _ => trivial) fun _ => trivial
theorem runs_midCheck {s₀ s : Sim Γ} {y} (c x) (h : Grows s₀ s) :
    Runs (Touch U Z s₀ y) (fun r => Grows s₀ r.2) (midCheck U Z j s c x) := by
  refine Runs.elim (fun _ => h) fun p _ => Runs.map ((runs_poolServe (fun p n => ?_) (fun p _ _ => Runs.call trivial) p c x).mono
    (fun _ h => h) fun _ _ => h)
  have e (ω : Option (Party Γ.ρ → Spin Γ.R)) : Runs (R := Low.Ans) (Touch U Z s₀ y) (fun _ => True) (ω.elim (sample (spun _ Γ.R p.order.K)) pure) :=
    Runs.elim (fun _ => Runs.sample _) fun _ _ => trivial
  exact Runs.dite (fun _ => Runs.call_bind trivial e) fun _ => e none
theorem runs_midBare (o K) (y : Inner Γ) (s : Sim Γ) : Runs (Touch U Z s y) (fun r => Grows s r.2) (midBare U Z j o K y s) := by
  have r := Grows.refl s
  have table {β : Type} (p : Prog (Ora Γ) Ora.Ans β) {s' : Sim Γ} (h : Grows s s') :
      Runs (R := Low.Ans) (Touch U Z s y) (fun r => Grows s r.2) (p.serve Sim.ora s') :=
    ((Runs.all p).serve (J := Grows s) (fun z _ _ h => runs_ora z h) h).mono (fun _ h => h) fun _ h => h.2
  rcases y with x | z | ⟨c, x⟩ | ⟨i, x⟩
  · exact Runs.map ⟨trivial, fun _ => r⟩
  · exact runs_ora z r
  · exact runs_midCheck U Z j c x r
  cases x with
  | hash x => exact Runs.map ⟨trivial, fun _ => r⟩
  | ora z => exact runs_ora z r
  | join id S B =>
    exact (runs_midCheck U Z j _ _ r).bind fun u hu => Runs.ite (fun _ => (Runs.forM fun _ _ => Runs.call trivial).bind fun _ _ =>
      Runs.map (runs_midCheck U Z j _ _ hu)) fun _ => hu
  | tag id => exact Runs.map (runs_midCheck U Z j (some i) (.tag id) r)
  | link id n => exact Runs.map (runs_midCheck U Z j (some i) (.link id n) r)
  | commit id S B b =>
    have rest : Runs (R := Low.Ans) (Touch U Z s (.act i (.commit id S B b))) (fun r => Grows s r.2) (do
        let cm ← sample (Common.unif Dig)
        let (ω, s) ← midCheck U Z j s (some i) (.spin id b)
        let padded ← each B.K fun n => do
          ω.elim (pure ()) fun ω => low (.grow id (B.number b n) S B i ((ω i).at n))
          sample (Common.unif (Pad 11))
        pure ((cm, padWith 0 padded), { s with made := update s.made (id, b, i) (some (cm, padWith 0 padded)) })) := by
      refine Runs.sample_bind fun cm => (runs_midCheck U Z j _ _ r).bind fun ⟨ω, u⟩ hu => (Runs.each (P := fun _ _ => True) fun n => ?_).bind fun _ _ =>
        ⟨hu.1, fun x hx => update_ne_none _ (hu.2 x hx)⟩
      cases ω
      · exact fun _ => trivial
      · exact ⟨trivial, fun _ _ => trivial⟩
    exact Runs.ite (fun e => Runs.call_bind e fun _ => rest) fun _ => rest
  | «open» id b m e =>
    refine Runs.call_bind ⟨m, e, rfl⟩ fun sd => ?_
    split
    · split
      · split
        · refine Runs.bind (Runs.foldlM (P := Grows s) (fun t n ht => ?_) r) fun t ht => ⟨fun z hz => update_ne_none _ (ht.1 z hz), ht.2⟩
          refine Runs.bind (P := fun u : _ × Sim Γ => Grows s u.2) (Runs.elim (fun _ => ?_) fun x _ => ?_) fun u hu => ?_
          · exact ⟨trivial, fun _ => ht⟩
          · exact (table _ ht).bind fun u hu => ⟨trivial, fun _ => hu⟩
          · exact ⟨fun z hz => update_ne_none _ (hu.1 z hz), hu.2⟩
        · exact r
      · exact r
    · exact r
  | score id S B n c =>
    exact (runs_midCheck U Z j _ _ r).bind fun u hu => Runs.call_bind trivial fun v => Runs.bind
      (Runs.elim (P := fun _ => True) (fun _ => Runs.call trivial) fun _ _ => trivial) fun _ _ => hu
  | prove id n ct c x => exact (runs_midCheck U Z j _ _ r).bind fun ⟨u, t⟩ hu => by cases u <;> exact hu
  | check id x => exact runs_midCheck U Z j (some i) (.check id x) r
  | respond id S n ct lab c os ls =>
    refine (table _ r).bind fun u hu => Runs.bind (P := fun _ => True) (Runs.elim (fun _ => trivial) fun p _ => Runs.ite (fun _ => ?_) fun _ => ?_) fun _ _ => hu
    · exact ⟨trivial, fun _ => trivial⟩
    · exact fun _ => trivial

/-! ## The low layer -/
theorem failed_act {Q : Type} {R : Q → Type} (nonce coin room) (x) {p p' : (Γ.test U Z).Head} {m} {z : (Γ.test U Z).Slot} (e : p'.team = p.team ∧ p'.tossed = p.tossed)
    (h : (Γ.test U Z).FailedAtPick p m z ∧ z.images ((Γ.test U Z).watched p.team) ≠ none) (ok : p.Allows m z.toShot x) :
    Runs (R := R) (fun _ => True) (fun r => (Γ.test U Z).FailedAtPick p' m r.2 ∧ r.2.images ((Γ.test U Z).watched p'.team) ≠ none)
      (actBy U Z g d a sample nonce coin room p.team x z) := by
  simp only [Test.FailedAtPick, e.1, e.2]
  obtain ⟨⟨c, b, y, n, h2, h3, h4, h5⟩, h6⟩ := id h
  cases x with
  | last i tw msg shift => exact absurd (h2.symm.trans ok.2.2) (by simp)
  | release π => exact h
  | draw i tw =>
    have ne : (Γ.test U Z).watched p.team ≠ i := fun e => h6 (e ▸ ok.2)
    exact (Runs.all _).bind fun y' _ => ⟨⟨c, b, y, n, h2, by simp only [Test.Slot.opened]; rw [update_off ne]; exact h3, h4, h5⟩,
      by simp only [Test.Slot.opened]; rw [update_off ne]; exact h6⟩
  | score i c' =>
    have ne : (Γ.test U Z).watched p.team ≠ i := fun e => by rw [e, ok.2.1] at h4; cases h4
    have next (n') : (Γ.test U Z).FailedAtPick p m { z with scored := update z.scored i (some c'), scores := update z.scores i (some n') } :=
      ⟨c, b, y, n, h2, h3, (update_off ne).trans h4, (update_off ne).trans h5⟩
    simp only [actBy]
    split
    · exact h
    · exact fun n' => Runs.ite (fun _ => (Runs.all _).bind fun _ _ => ⟨next n', h6⟩) fun _ => ⟨next n', h6⟩
theorem failed_core {Q : Type} {R : Q → Type} (nonce coin x) {c : Core U Z} (h : FailedOpen c) :
    Runs (R := R) (fun _ => True) (fun r => FailedOpen r.2) (coreBy U Z g N d a nonce coin x c) := by
  obtain ⟨b, p, z, m, hz, h'⟩ := id h
  refine Runs.map (runs_route (P := fun x r => FailedOpen (U := U) (Z := Z) (r.2, logged U Z x r.1 c.2)) x (fun _ => h)
    (fun b' A e _ => ⟨h, fun c1 _ => (Runs.all _).mono (fun _ h => h) fun _ _ =>
      ⟨b, p, z, m, (update_off fun e' => by rw [e', c1] at hz; cases hz).trans hz, h'⟩⟩) fun b' n y _ => ⟨h, fun p' z' e _ ok _ => ?_⟩)
  by_cases e' : b = b'
  · subst e'; obtain ⟨rfl, rfl⟩ : p = p' ∧ z = z' := by simpa using hz.symm.trans e
    by_cases e' : m = n
    · subst e'
      exact (failed_act U Z g d a nonce coin _ _ (p := p) (p' := { p with released := p.released ∨ y.isRelease }) ⟨rfl, rfl⟩ h' ok).mono (fun _ h => h)
        fun r hr => ⟨b, _, _, m, update_on, by rw [update_on]; exact hr⟩
    · exact (Runs.all _).mono (fun _ h => h) fun r _ => ⟨b, _, _, m, update_on, by rw [update_off e']; exact h'⟩
  · exact (Runs.all _).mono (fun _ h => h) fun _ _ => ⟨b, p, z, m, (update_off e').trans hz, h'⟩
theorem failed_celled (x) {c : Core U Z × Track Γ} (h : FailedOpen c.1) :
    Runs (fun _ => True) (fun r => FailedOpen r.2.1) (celled U Z g N d a x c) := by
  have all {β : Type} (p : OnCells Γ β) {P : β → Prop} (h : ∀ b, P b) : Runs (fun _ => True) P p := (Runs.all p).mono (fun _ h => h) fun b _ => h b
  cases x with
  | hash x => exact h
  | core id n x =>
    exact Runs.map (((failed_core U Z g N d a _ _ x h).serve (J := fun _ => True) (fun _ _ _ _ => Runs.all _) trivial).mono
      (fun _ h => h) fun _ h => h.1)
  | list | grow | arm | seed => exact Runs.map (all _ fun _ => h)
  | deal id n J due B =>
    exact Runs.ite (fun _ => (Runs.all _).bind fun _ _ => (Runs.all _).bind fun _ _ => h) fun _ => Runs.map (all _ fun _ => h)
  | hide id n B i => exact Runs.ite (fun _ => (Runs.all _).bind fun _ _ => h) fun _ => Runs.map (all _ fun _ => h)
/-- The name of the cell on which a call of the store works. -/
def cellName : Store.Op (Name Γ) (Cell Γ) (Cell Γ) → Name Γ | .put i _ | .step i _ | .ask i _ => i
theorem now_other {x y} (st : Stock Γ) (h : cellName x ≠ y) : ∀ r ∈ (now x st).support, r.2 y = st y := by
  intro r hr
  rcases x with ⟨i, p⟩ | ⟨i, f⟩ | ⟨i, f⟩ <;> simp only [now] at hr
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact update_of_ne (Ne.symm h) ..
  all_goals cases e : st i <;> simp only [e, Option.elim] at hr
  all_goals first
    | rw [(PMF.mem_support_pure_iff ..).1 hr]
    | obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact update_of_ne (Ne.symm h) ..
theorem take_other {y : Name Γ} (x : Take Γ) (hx : match x with | .whole n _ => n ≠ y | .coin id n _ => Name.coin id n ≠ y) (t : Track Γ) :
    Runs (cellName · ≠ y) (fun r => r.2.law y = t.law y) (take x t) := by
  cases x <;> exact Runs.ite (fun _ => ⟨hx, fun _ => update_of_ne (Ne.symm hx) ..⟩) fun _ _ => rfl
theorem seed_celled (x₀ : Place Γ) (x) (hx : x ≠ .arm x₀ ∧ x ≠ .seed x₀) (c : Core U Z × Track Γ) :
    Runs (cellName · ≠ .seed x₀) (fun r => r.2.2.law (.seed x₀) = c.2.law (.seed x₀)) (celled U Z g N d a x c) := by
  cases x with
  | hash x => exact rfl
  | core id n x =>
    refine Runs.map ((Runs.serve (ok := fun x => match x with | .whole n _ => n ≠ .seed x₀ | .coin id n _ => Name.coin id n ≠ .seed x₀)
      (P := fun _ => True) (J := fun t => t.law (.seed x₀) = c.2.law (.seed x₀))
      (fun x t hx ht => (take_other x hx t).mono (fun _ h => h) fun _ h => h.trans ht) ?_ rfl).mono (fun _ h => h) fun _ h => h.2)
    have nonce (A i w) : Runs (fun x => match x with | .whole n _ => n ≠ .seed x₀ | .coin id n _ => Name.coin id n ≠ .seed x₀)
        (fun _ => True) (nonceFrom U Z d a id n A i w) := ⟨nofun, fun r => by cases r <;> first | trivial | exact fun _ => trivial⟩
    refine Runs.map (runs_route (P := fun _ _ => True) x (fun _ => trivial) (fun _ _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩)
      fun _ _ x _ => ⟨trivial, fun _ _ _ _ _ _ => ?_⟩)
    cases x with
    | release => trivial
    | draw i tw => exact (nonce ..).bind fun _ _ => trivial
    | last i tw msg shift => exact Runs.ite (fun _ => (nonce ..).bind fun _ _ => trivial) fun _ => trivial
    | score i c' =>
      simp only [actBy]
      split
      · trivial
      · exact fun _ => Runs.ite (fun _ => ⟨nofun, fun _ => trivial⟩) fun _ => trivial
  | list id n S B i | grow id n S B i w => exact ⟨nofun, fun _ => update_off (i := Name.draw id n i) (i' := .seed x₀) nofun⟩
  | arm x => have ne : Name.seed x ≠ .seed x₀ := fun e => hx.1 (by cases e; rfl); exact ⟨ne, fun _ => update_of_ne ne.symm ..⟩
  | seed x => exact Runs.map (take_other (.whole _ _) (fun e => hx.2 (by cases e; rfl)) c.2)
  | deal id n J due B => exact Runs.ite (fun _ => ⟨nofun, fun _ => ⟨nofun, fun _ => update_off (i := Name.coin id n) (i' := .seed x₀) nofun⟩⟩) fun _ _ => rfl
  | hide id n B i => exact Runs.ite (fun _ => ⟨nofun, fun _ => update_off (i := Name.coin id n) (i' := .seed x₀) nofun⟩) fun _ _ => rfl

variable (K K' : Party Γ.ρ → Party Γ.ρ → B32)
theorem late_note (m : Marks) (s s' : Sim Γ) (y : Inner Γ) (v : y.Ans) (h : m.late) : (m.note s s' y v).late := by
  rcases y with _ | _ | ⟨_, x⟩ | ⟨i, x⟩
  any_goals exact h
  all_goals cases x <;> first | exact h | exact .inl h
theorem open_reply (o) (i id b m e) (s : Sim Γ) : ∃ f, midBare U Z j o K (.act i (.open id b m e)) s = low (.seed (id, b, i)) >>= f ∧
    ∀ sd, Runs (fun _ => True) (·.1 = sd) (f sd) := by
  refine ⟨_, rfl, fun sd => ?_⟩
  split
  · split
    · split
      · exact (Runs.all _).bind fun _ _ => rfl
      · exact rfl
    · exact rfl
  · exact rfl
theorem carried_now (y : Inner Γ) (R : NowSt U Z) {c} (h : Carried U Z j K' R c) :
    ∀ r ∈ (nowHost U Z g N d a j K y R).support, Carried U Z j K' r.2 c := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hx
  have run := runs_midBare U Z j ((Γ.test U Z).seen d) K y R.1.1
  have grows := (run.law (J := fun _ => True) (fun _ _ _ _ _ _ => trivial) trivial w hw).1
  cases c with
  | coll | off => trivial
  | fail l =>
    refine fun e => ((Runs.all _).law (J := fun u => FailedOpen u.1.1) (fun x u _ hu r hr => ?_) (h e) w hw).2
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ((failed_celled U Z g N d a x hu).law (J := fun _ => True) (fun _ _ _ _ _ _ => trivial) trivial v hv).1
  | hit =>
    rcases h with h | ⟨id, b, i, sd, h1, h2, h3, h4⟩ | ⟨i, l, lab, h1, h2, h3, h4⟩
    · exact .inl (late_note _ _ _ _ _ h)
    · by_cases op : ∃ m e, y = .act i (.open id b m e)
      · obtain ⟨m, v, rfl⟩ := op
        obtain ⟨f, e, hf⟩ := open_reply U Z j K ((Γ.test U Z).seen d) i id b m v R.1.1
        rw [e] at hw
        obtain ⟨u, hu, hw⟩ := mem_lawWith_seq.1 hw
        have e1 := ((hf u.1).law (J := fun _ => True) (fun _ _ _ _ _ _ => trivial) trivial w hw).1
        have e2 : u.1 = sd := by
          rw [low, lawWith_call] at hu
          obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
          simp only [celled, take, if_pos h3, cellOp, lawWith_map, lawWith_call, now, h2, Option.elim, PMF.mem_support_map_iff] at ht
          obtain ⟨_, ⟨_, ⟨_, h5, rfl⟩, rfl⟩, rfl⟩ := ht
          rw [(PMF.mem_support_pure_iff ..).1 h5]; rfl
        exact .inl (.inr ((e1.trans e2) ▸ h4))
      · have keep := (run.law (J := fun u => u.2 (.seed (id, b, i)) = R.2.2 (.seed (id, b, i)) ∧
            u.1.2.law (.seed (id, b, i)) = R.2.1.2.law (.seed (id, b, i))) (fun x u hx hu r hr => ?_) ⟨rfl, rfl⟩ w hw).2
        · exact .inr (.inl ⟨id, b, i, sd, grows.2 _ h1, keep.1.trans h2, keep.2.trans h3,
            h4.imp (grows.1 _) fun ⟨n, h⟩ => ⟨n, grows.1 _ h⟩⟩)
        · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
          have := (seed_celled U Z g N d a (id, b, i) x ⟨fun e => h1 (by subst e; exact hx), fun e => op (by subst e; exact hx)⟩ u.1).law
            (J := fun st => st (.seed (id, b, i)) = u.2 (.seed (id, b, i))) (fun x st hx hs r hr => (now_other st hx r hr).trans hs) rfl v hv
          exact ⟨this.2.trans hu.1, this.1.trans hu.2⟩
    · exact .inr (.inr ⟨i, l, lab, h1, h2, h3, grows.1 _ h4⟩)

end Glaze.Game.Joined.Sess
