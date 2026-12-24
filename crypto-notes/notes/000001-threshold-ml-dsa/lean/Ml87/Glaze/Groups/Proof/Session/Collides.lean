import Ml87.Glaze.Groups.Proof.Session.Offs
-- A copy of `Ml87.Glaze.Joined.Proof.Session.Collides` for keys on small groups.
/-! # Sessions: collisions are rare -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Qa Qs : ℕ) (k : Public)

/-! ## The order of Commit and Reveal -/
/-- A hidden party commits once on a block, and opens after it has committed. -/
def Orderly : Inner Γ → Seen Γ → Prop
  | .act i (.commit id _ _ b), s => i ∉ U.1 ∧ s.1.2.cm (id, b, i) = none ∧ s.1.2.view (id, b, i) = none
  | .act i (.open id b ..), s => s.1.2.cm (id, b, i) ≠ none
  | _, _ => True
/-- The ledger of `i` beside the commitments and views of the watch. -/
def Staged (i : Party Γ.ρ) (l : Ledger Γ) (cm : Place Γ → Option Dig) (view : Views Γ) : Prop := ∀ id b,
  ((∀ p ∈ l.pools id, p.stage b = .fresh) → cm (id, b, i) = none ∧ view (id, b, i) = none) ∧
  ∀ p ∈ l.pools id, p.stage b = .committed → cm (id, b, i) ≠ none
theorem Staged.staged {i : Party Γ.ρ} {l cm view cm' view'} (h : Staged i l cm view) {id p} (hp : l.pools id = some p) (b st)
    (off : ∀ x, x ≠ (id, b, i) → cm' x = cm x ∧ view' x = view x) (h1 : st ≠ .fresh) (h2 : st = .committed → cm' (id, b, i) ≠ none) :
    Staged i (l.staged id p b st) cm' view' := by
  intro id' b'
  by_cases e : id' = id
  · subst e
    by_cases e' : b' = b
    · subst e'; simpa [Ledger.staged, h1] using h2
    · have := off (id', b', i) (by simp [e'])
      simpa [Ledger.staged, update_of_ne e', this, hp] using h id' b'
  · have := off (id', b', i) (by simp [e])
    simpa [Ledger.staged, update_of_ne e, this] using h id' b'
/-- The calls other than Commit and the opening of a seed. -/
def Inner.aside : Inner Γ → Prop | .act _ (.commit ..) | .act _ (.open ..) => False | _ => True
theorem aside_keeps (y : Inner Γ) (s : Seen Γ) (hy : y.aside) :
    Orderly U y s ∧ ∀ r ∈ (watchHost U k y s).support, r.2.1.2.cm = s.1.2.cm ∧ r.2.1.2.view = s.1.2.view := by
  refine ⟨?_, fun r hr => ?_⟩
  · rcases y with _ | _ | _ | ⟨i, x⟩
    any_goals trivial
    cases x <;> first | trivial | exact hy.elim
  · rw [(mem_watchHost U k hr).2]
    rcases y with _ | _ | ⟨_, x⟩ | ⟨i, x⟩
    any_goals exact ⟨rfl, rfl⟩
    all_goals cases x <;> first | exact ⟨rfl, rfl⟩ | exact hy.elim
theorem obeys_aside {α : Type} {P : α → Prop} {p : OnInner Γ α} (hp : Runs Inner.aside P p) (s : Seen Γ) :
    Obeys (watchHost U k) (Orderly U) (fun a v => P a ∧ v.1.2.cm = s.1.2.cm ∧ v.1.2.view = s.1.2.view) p s :=
  hp.obeys (J := fun v : Seen Γ => v.1.2.cm = s.1.2.cm ∧ v.1.2.view = s.1.2.view) (fun y v hy hv => ⟨(aside_keeps U k y v hy).1,
    fun r hr => let e := (aside_keeps U k y v hy).2 r hr; ⟨e.1.trans hv.1, e.2.trans hv.2⟩⟩) ⟨rfl, rfl⟩
theorem control_orderly (i) (hi : i ∉ U.1) (run x) (l : Ledger Γ) (s : Seen Γ) (h : Staged i l s.1.2.cm s.1.2.view) :
    Obeys (watchHost U k) (Orderly U) (fun r v => Staged i r.2 v.1.2.cm v.1.2.view ∧
      ∀ x : Place Γ, x.2.2 ≠ i → v.1.2.cm x = s.1.2.cm x ∧ v.1.2.view x = s.1.2.view x)
      ((control k i run x l).via fun y => call (R := Inner.Ans) (.act i y)) s := by
  have lift {α : Type} {P : α → Prop} {p : Code Γ α} (hp : Runs (fun y => (Inner.act i y).aside) P p) (s : Seen Γ) :=
    obeys_aside U k (hp.via (h := fun y => call (R := Inner.Ans) (.act i y)) fun y hy => by exact ⟨hy, fun _ => trivial⟩) s
  have easy (hp : Runs (fun y => (Inner.act i y).aside) (fun r => Staged i r.2 s.1.2.cm s.1.2.view) (control k i run x l)) :=
    (lift hp s).mono (P₂ := fun r v => Staged i r.2 v.1.2.cm v.1.2.view ∧
      ∀ x : Place Γ, x.2.2 ≠ i → v.1.2.cm x = s.1.2.cm x ∧ v.1.2.view x = s.1.2.view x)
      fun r v e => by rw [e.2.1, e.2.2]; exact ⟨e.1, fun _ _ => ⟨rfl, rfl⟩⟩
  rcases x with x | x
  · refine easy ?_
    cases x
    case sign r => refine Runs.pure ?_; split_ifs <;> exact h
    all_goals exact h
  have late (hx) := easy ((control_late k i run x hx l).mono (fun y h => by cases y <;> first | trivial | exact h.elim) fun r e => by
    rcases e with e | ⟨id, b, st, p, hp, e, h1, h2⟩ <;> rw [e]
    exacts [h, h.staged hp b st (fun _ _ => ⟨rfl, rfl⟩) h1 fun e => (h2 e).elim])
  cases x with
  | score | prove | answer => exact late (by simp [kind])
  | join id S B =>
    refine easy (Runs.ite (fun c => ⟨trivial, fun _ => Runs.ite (fun _ id' b => ?_) fun _ => h⟩) fun _ => h)
    by_cases e : id' = id
    · subst e; simpa [c.1] using h id' b
    · simpa [update_of_ne e] using h id' b
  | ready id =>
    refine easy ?_
    simp only [control]
    split
    · rename_i p hp
      refine ⟨trivial, fun t => Runs.pure ?_⟩
      split_ifs
      · intro id' b
        by_cases e : id' = id
        · subst e; simpa [hp] using h id' b
        · simpa [update_of_ne e] using h id' b
      · exact h
    · exact h
  | commit id b =>
    simp only [control]
    split
    · rename_i p hp
      split_ifs with c
      · refine ⟨⟨hi, (h id b).1 fun q hq => by cases hp.symm.trans hq; exact c.2.2⟩, fun r hr => ?_⟩
        have e := (mem_watchHost U k hr).2
        have off (x) (hx : x ≠ (id, b, i)) : r.2.1.2.cm x = s.1.2.cm x ∧ r.2.1.2.view x = s.1.2.view x := by
          rw [e]; exact ⟨update_of_ne hx .., rfl⟩
        exact ⟨h.staged hp b _ off nofun fun _ => by rw [e]; simp [Watch.note], fun x hx => off x fun e => hx (e ▸ rfl)⟩
      · exact ⟨h, fun _ _ => ⟨rfl, rfl⟩⟩
    · exact ⟨h, fun _ _ => ⟨rfl, rfl⟩⟩
  | reveal id b e =>
    simp only [control]
    split
    · rename_i p M hp _
      split_ifs with c
      · rw [via_bind]
        refine (lift (runs_hashes (fun _ => trivial) ..) s).bind fun mu s₁ h₁ => ?_
        rw [via_bind]
        refine (lift (P := fun _ => True) (by exact ⟨trivial, fun _ => trivial⟩) s₁).bind fun ct s₂ h₂ => ?_
        have cm := h₂.2.1.trans h₁.2.1
        have view := h₂.2.2.trans h₁.2.2
        refine ⟨fun e => (h id b).2 p hp c (cm ▸ e), fun r hr => ?_⟩
        have e := (mem_watchHost U k hr).2
        have off (x) (hx : x ≠ (id, b, i)) : r.2.1.2.cm x = s.1.2.cm x ∧ r.2.1.2.view x = s.1.2.view x := by
          rw [e, ← cm, ← view]; exact ⟨rfl, update_of_ne hx ..⟩
        exact ⟨h.staged hp b _ off nofun nofun, fun x hx => off x fun e => hx (e ▸ rfl)⟩
      · exact ⟨h, fun _ _ => ⟨rfl, rfl⟩⟩
    · exact ⟨h, fun _ _ => ⟨rfl, rfl⟩⟩
theorem ruling_orderly (x : Move (scheme Γ)) (t : Top Γ) (s : Seen Γ) (h : ∀ i, Staged i (t.2 i) s.1.2.cm s.1.2.view) :
    Obeys (watchHost U k) (Orderly U) (fun r v => ∀ i, Staged i (r.2.2 i) v.1.2.cm v.1.2.view) (ruling U Qa Qs k x t) s := by
  have easy (hp : Runs Inner.aside (fun r => r.2 = t) (ruling U Qa Qs k x t)) := (obeys_aside U k hp s).mono
    (P₂ := fun r v => ∀ i, Staged i (r.2.2 i) v.1.2.cm v.1.2.view) fun r v e => by rw [e.1, e.2.1, e.2.2]; exact h
  rcases x with (x | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact easy ⟨trivial, fun _ => rfl⟩
  · exact easy ⟨trivial, fun _ => rfl⟩
  · simp only [ruling]
    split_ifs with c
    · refine (control_orderly U k i c.1 run x _ s (h i)).bind fun r v e l => ?_
      by_cases e' : l = i
      · subst e'; simpa using e.1
      · intro id b
        simpa [update_of_ne e', e.2 (id, b, l) e'] using h l id b
    · exact h
  · exact h
  · exact easy (Runs.ite (fun _ => ⟨trivial, fun _ => rfl⟩) fun _ => rfl)

/-! ## The values that a new answer can meet -/
/-- The strings that the watch knows. -/
def knownSet (w : Watch Γ) : Set Dig := {v | Known w.seen w.cm v}
/-- With `n` units of cost left out of `C`: few strings, and each digest in the table is seen or secret. -/
structure Tidy (C n : ℕ) (s : Seen Γ) : Prop where
  size : (knownSet s.1.2).encard + (26 * n : ℕ) ≤ (26 * C : ℕ)
  fresh : ∀ z, ¬ Quiet (.inr z) → s.2 (.inr z) ≠ none → s.1.2.seen z ≠ none ∨ Secret U s.1.1 s.1.2.cm s.1.2.view z
theorem size_step {A A' D : Set Dig} {C n : ℕ} (h : A.encard + (26 * n : ℕ) ≤ C) (hn : 1 ≤ n) (sub : A' ⊆ A ∪ D) (hD : D.encard ≤ 26) :
    A'.encard + (26 * (n - 1) : ℕ) ≤ C := by
  refine le_trans ?_ h
  calc A'.encard + (26 * (n - 1) : ℕ) ≤ A.encard + 26 + (26 * (n - 1) : ℕ) := by
        gcongr; exact (Set.encard_le_encard sub).trans ((Set.encard_union_le ..).trans (by gcongr))
    _ = A.encard + (26 + 26 * (n - 1) : ℕ) := by rw [add_assoc]; norm_cast
    _ ≤ _ := by gcongr; omega
/-- A point with its answer holds at most 26 strings. -/
theorem holds_few (hN : Γ.ρ.N ≤ 25) (z : Ora Γ) (w : z.Ans) : {v | out z w = some v ∨ Holds z v}.encard ≤ 26 := by
  have few (f : Fin 25 → Dig) (h : ∀ v, Holds z v → ∃ l, f l = v) : {v | out z w = some v ∨ Holds z v}.encard ≤ 26 := by
    refine (Set.encard_le_encard (t := insert ((out z w).getD 0) (f '' Set.univ)) fun v hv => ?_).trans
      ((Set.encard_insert_le ..).trans (add_le_add_left ((Set.encard_image_le ..).trans (by simp)) 1 |>.trans (by norm_num : (25 : ℕ∞) + 1 ≤ 26)))
    exact hv.imp (fun e => by simp [e]) fun e => let ⟨l, e⟩ := h v e; ⟨l, trivial, e⟩
  cases z with
  | padsListed cms =>
    exact few (fun l => if h : l.val < Γ.ρ.N then (cms ⟨l, h⟩).getD 0 else 0) fun v ⟨l, e⟩ => ⟨⟨l, l.2.trans_le hN⟩, by simp [e]⟩
  | sumTree l r | bound l r => exact few (fun i => if i = 0 then l else r) fun v e => e.elim (fun e => ⟨0, e.symm⟩) fun e => ⟨1, e.symm⟩
  | content _ _ _ _ _ e => exact few (fun _ => e) fun v e => ⟨0, e.symm⟩
  | _ => exact few 0 fun _ e => e.elim
theorem known_rare {C n : ℕ} {w : Watch Γ} (h : (knownSet w).encard + (26 * n : ℕ) ≤ (26 * C : ℕ)) :
    mean (Common.unif Dig) (fun v => ind (Known w.seen w.cm v)) ≤ (26 * (C - n) : ℕ) / 2 ^ 512 := by
  rw [← card_Dig]
  refine mean_unif_set (knownSet w) _ ?_
  rw [Nat.mul_sub, ENat.coe_sub]
  exact ENat.le_sub_of_add_le_right (ENat.coe_ne_top _) h
theorem halt_coll {w : Watch Γ} {c : Option (Cause Γ)} (h : (w.halt c).stop = some .coll) : w.stop = some .coll ∨ c = some .coll := by
  rcases e : w.stop with _ | c' <;> simp_all [Watch.halt]
variable {C n : ℕ} {s : Seen Γ}
theorem tidy_ora (hN : Γ.ρ.N ≤ 25) (h : Tidy U C n s) (hn : 1 ≤ n) (z) (r) (hr : r ∈ (ro (laws Γ) (.inr z) s.2).support) :
    Tidy U C (n - 1) ((s.1.1, s.1.2.asked U s.1.1 z r.1), r.2) := by
  refine ⟨size_step h.size hn ?_ (holds_few hN z r.1), fun y hy hT => ?_⟩
  · rintro v (⟨y, a, e, e'⟩ | e)
    · by_cases c : y = z
      · subst c; obtain rfl : r.1 = a := by simpa [Watch.asked] using e
        exact .inr e'
      · exact .inl (.inl ⟨y, a, (update_off c).symm.trans e, e'⟩)
    · exact .inl (.inr e)
  · by_cases c : y = z
    · subst c; exact .inl (by simp [Watch.asked])
    · rw [(mem_ro _ hr).1] at hT
      exact (h.fresh y hy fun e => hT ((update_off fun e => c (Sum.inr.inj e)).trans e)).imp (update_ne_none _) id
theorem coll_ora (h : Tidy U C n s) (z) : mean (ro (laws Γ) (.inr z) s.2) (fun r => ind ((s.1.2.asked U s.1.1 z r.1).stop = some .coll)) ≤
    ind (s.1.2.stop = some .coll) + (26 * (C - n) : ℕ) / 2 ^ 512 := by
  have split (v) (e : (s.1.2.asked U s.1.1 z v).stop = some .coll) : s.1.2.stop = some .coll ∨
      ¬ Secret U s.1.1 s.1.2.cm s.1.2.view z ∧ s.1.2.seen z = none ∧ Clash s.1.2.seen s.1.2.cm z v :=
    (halt_coll e).imp_right fun e => by split_ifs at e with c c' <;> first | exact ⟨c, c'⟩ | cases e
  rcases e : s.2 (.inr z) with _ | v
  · rw [ro_none _ e, mean_map]
    refine (mean_mono _ fun v _ => (ind_mono fun e => (split v e).imp_right (·.2.2)).trans (ind_or_le ..)).trans ?_
    rw [mean_add, mean_const]; gcongr
    cases z with
    | cellPad | mask => simp [Clash, out]
    | _ => exact (mean_mono _ fun v _ => ind_mono fun ⟨_, e, c⟩ => by cases e; exact c).trans (known_rare h.size)
  · rw [ro_some _ e, mean_pure]
    refine (ind_mono fun c => (split v c).resolve_right fun ⟨c1, c2, c3⟩ => ?_).trans le_self_add
    exact (h.fresh z (by cases z <;> first | exact id | (obtain ⟨_, ⟨⟩, -⟩ := c3)) (by simp [e])).elim (· c2) c1
/-- Each call asks a typed oracle in the open, commits, opens a seed, or is calm and leaves the watch's tables alone. -/
theorem inner_cases (y : Inner Γ) : (∃ z, y = .ora z ∨ ∃ i, y = .act i (.ora z)) ∨ (∃ i id S B b, y = .act i (.commit id S B b)) ∨
    (∃ i id b m v, y = .act i (.open id b m v)) ∨ y.calm ∧ ∀ (w : Watch Γ) s s' v, let w' := w.note U s s' y v
      w'.seen = w.seen ∧ w'.cm = w.cm ∧ w'.view = w.view ∧ (w'.stop = some .coll → w.stop = some .coll) := by
  rcases y with _ | z | ⟨c, x⟩ | ⟨i, x⟩
  · exact .inr (.inr (.inr ⟨trivial, fun _ _ _ _ => ⟨rfl, rfl, rfl, id⟩⟩))
  · exact .inl ⟨z, .inl rfl⟩
  · refine .inr (.inr (.inr ⟨trivial, fun _ _ _ _ => ?_⟩))
    cases x
    case toss => exact ⟨rfl, rfl, rfl, fun e => (halt_coll e).resolve_right (by split_ifs <;> simp)⟩
    all_goals exact ⟨rfl, rfl, rfl, id⟩
  cases x
  case ora => exact .inl ⟨_, .inr ⟨_, rfl⟩⟩
  case commit => exact .inr (.inl ⟨_, _, _, _, _, rfl⟩)
  case «open» => exact .inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩))
  case prove =>
    exact .inr (.inr (.inr ⟨trivial, fun _ _ _ _ => ⟨rfl, rfl, rfl, fun e => (halt_coll e).resolve_right (by split_ifs <;> simp)⟩⟩))
  all_goals exact .inr (.inr (.inr ⟨trivial, fun _ _ _ _ => ⟨rfl, rfl, rfl, id⟩⟩))
theorem tidy_step (hN : Γ.ρ.N ≤ 25) (y : Inner Γ) (hn : y.cost ≤ n) (ok : Orderly U y s) (h : Tidy U C n s) :
    ∀ r ∈ (watchHost U k y s).support, Tidy U C (n - y.cost) r.2 := by
  rintro ⟨a, ⟨s', w'⟩, T'⟩ hw
  obtain ⟨hr, e⟩ := mem_watchHost U k hw
  dsimp only at hr e; clear hw; subst e
  have less : (knownSet s.1.2).encard + (26 * (n - y.cost) : ℕ) ≤ (26 * C : ℕ) := le_trans (by gcongr; omega) h.size
  rcases inner_cases U y with ⟨z, hy⟩ | ⟨i, id, S, B, b, rfl⟩ | ⟨i, id, b, m, v, rfl⟩ | ⟨calm, same⟩
  · obtain ⟨e, he⟩ := real_ora k y z hy s.1.1
    rw [he] at hr
    obtain ⟨u, hu, e'⟩ := mem_lawWith_map.1 hr
    rw [lawWith_call] at hu
    rcases hy with rfl | ⟨i, rfl⟩ <;> cases e' <;> exact tidy_ora U hN h hn z u hu
  · obtain ⟨f, e, hf⟩ := real_commit k i id S B b s.1.1
    rw [e, lawWith_sample_seq, PMF.mem_support_bind_iff] at hr
    obtain ⟨sd, -, hr⟩ := hr
    rw [lawWith_call_seq, PMF.mem_support_bind_iff] at hr
    obtain ⟨u, hu, hr⟩ := hr
    obtain ⟨⟨-, seeds⟩, table⟩ := quiet_table (hf sd u.1) u.2 _ hr
    refine ⟨size_step (D := {a.1}) h.size hn ?_ (by simp), fun z hz hT => ?_⟩
    · rintro v (e | ⟨x, e⟩)
      · exact .inl (.inl e)
      by_cases c : x = (id, b, i)
      · subst c; exact .inr (by simpa [Watch.note, eq_comm] using e)
      · exact .inl (.inr ⟨x, (update_of_ne c ..).symm.trans e⟩)
    by_cases c : z = .padCommit id i b sd
    · subst c; exact .inr ⟨ok.1, by simp [Watch.note], ok.2.2, by simpa using congrFun (seeds i) (id, b)⟩
    have old : s.2 (.inr z) ≠ none := fun e =>
      hT ((table _ hz).trans ((congrFun (mem_ro _ hu).1 _).trans ((update_off fun e => c (Sum.inr.inj e)).trans e)))
    refine (h.fresh z hz old).imp_right fun sec => ?_
    cases z with
    | padCommit id' i' b' sd' =>
      have ne : (id', b', i') ≠ (id, b, i) := fun e => sec.2.1 (e ▸ ok.2.1)
      refine ⟨sec.1, update_ne_none _ sec.2.1, sec.2.2.1, (congrFun (seeds i') _).trans ?_⟩
      split_ifs with e
      · subst e; exact (update_of_ne (fun e => ne (by cases e; rfl)) ..).trans sec.2.2.2
      · exact sec.2.2.2
    | cellPad | mask => exact (hz trivial).elim
    | _ => exact sec.elim
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (a = (s.1.1.vault i).seed (id, b) ∧ s' = s.1.1) ∧ T' = s.2 := by
      have := mem_lawWith_pure.1 hr
      simpa [update_eq_self] using this
    refine ⟨le_trans (add_le_add_left (Set.encard_le_encard ?_) _) less, fun z hz hT => ?_⟩
    · rintro x (⟨z, a, e, e'⟩ | e)
      · by_cases c : z = .padCommit id i b ((s.1.1.vault i).seed (id, b))
        · subst c; cases e'.resolve_right fun h => h; exact .inr ⟨(id, b, i), by simpa [Watch.note] using e⟩
        · exact .inl ⟨z, a, (update_off c).symm.trans e, e'⟩
      · exact .inr e
    by_cases c : z = .padCommit id i b ((s.1.1.vault i).seed (id, b))
    · subst c; exact .inl fun e => ok (by simpa [Watch.note] using e)
    refine (h.fresh z hz hT).imp (fun e e' => e ((update_off c).symm.trans e')) fun sec => ?_
    cases z with
    | padCommit id' i' b' sd' =>
      exact ⟨sec.1, sec.2.1, (update_of_ne (fun e => c (by cases e; rw [sec.2.2.2])) ..).trans sec.2.2.1, sec.2.2.2⟩
    | cellPad | mask => exact (hz trivial).elim
    | _ => exact sec.elim
  · obtain ⟨seeds, table⟩ := quiet_table (real_calm k y calm s.1.1) s.2 _ hr
    obtain ⟨e1, e2, e3, -⟩ := same s.1.2 s.1.1 s' a
    refine ⟨by simpa only [knownSet, e1, e2] using less, fun z hz hT => ?_⟩
    dsimp only; rw [e1, e2, e3]
    refine (h.fresh z hz fun e => hT ((table _ hz).trans e)).imp_right fun sec => ?_
    cases z with
    | padCommit id' i' b' sd' => exact ⟨sec.1, sec.2.1, sec.2.2.1, (congrFun (seeds i') _).trans sec.2.2.2⟩
    | cellPad | mask => exact (hz trivial).elim
    | _ => exact sec.elim
theorem coll_step (y : Inner Γ) (ok : Orderly U y s) (h : Tidy U C n s) : mean (watchHost U k y s) (fun r => ind (r.2.1.2.stop = some .coll)) ≤
    ind (s.1.2.stop = some .coll) + min y.cost 1 * ((26 * (C - n) : ℕ) / 2 ^ 512) := by
  rw [mean_watchHost]
  rcases inner_cases U y with ⟨z, hy⟩ | ⟨i, id, S, B, b, rfl⟩ | ⟨i, id, b, m, v, rfl⟩ | ⟨calm, same⟩
  · obtain ⟨e, he⟩ := real_ora k y z hy s.1.1
    rw [he, mean_lawWith_map, lawWith_call]
    rcases hy with rfl | ⟨i, rfl⟩ <;> rw [Inner.cost, min_self, Nat.cast_one, one_mul] <;> exact coll_ora U h z
  · obtain ⟨f, e, hf⟩ := real_commit k i id S B b s.1.1
    rw [e, mean_lawWith_sample_seq, Inner.cost, min_self, Nat.cast_one, one_mul]
    refine mean_le _ fun sd _ => ?_
    rw [mean_lawWith_call_seq]
    refine le_trans (mean_mono (g' := fun u => ind (s.1.2.stop = some .coll) + ind (¬ Touched s.1.2.seen id i b sd ∧
      Known s.1.2.seen s.1.2.cm u.1)) _ fun u _ => mean_le _ fun r hr => (ind_mono fun e => ?_).trans (ind_or_le ..)) ?_
    · obtain ⟨cm, seeds⟩ := (hf sd u.1).result r hr
      have seed : (r.1.2.vault i).seed (id, b) = sd := by simpa using congrFun (seeds i) (id, b)
      refine (halt_coll e).imp_right fun e => ?_
      rw [seed, cm] at e
      split_ifs at e with c c' <;> first | exact ⟨c, c'⟩ | cases e
    rw [mean_add, mean_const]; gcongr
    rcases e : s.2 (.inr (.padCommit id i b sd)) with _ | v
    · rw [ro_none _ e, mean_map]
      exact (mean_mono _ fun v _ => ind_mono (·.2)).trans (known_rare h.size)
    · refine mean_le _ fun u _ => (ind_neg fun c => ?_).le.trans zero_le
      exact (h.fresh (.padCommit id i b sd) (fun h => h) (by simp [e])).elim (fun t => c.1 (.inl t)) fun t => t.2.1 ok.2.1
  · exact mean_le _ fun r _ => le_self_add
  · exact mean_le _ fun r _ => (ind_mono (same ..).2.2.2).trans le_self_add

/-- The chances of all calls that are left add up to at most `13 (C² - (C - n)²)` over `2⁵¹²`. -/
theorem left_pays {C n c : ℕ} (hc : c ≤ n) (hn : n ≤ C) : min c 1 * (26 * (C - n)) + 13 * (n - c) * (2 * C - (n - c)) ≤ 13 * n * (2 * C - n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, show 2 * (c + m + u) - m = 2 * c + m + 2 * u by omega,
    show 2 * (c + m + u) - (c + m) = c + m + 2 * u by omega]
  nlinarith [Nat.mul_le_mul_right (26 * u) (min_le_left c 1)]

theorem collides : Collides := by
  intro Γ n U B fit cheap
  have small : Γ.ρ.N ≤ 25 := (lines_sizes _ (fit.lines.2 0)).2.2.2.1
  refine stopped_le U n B _ (by positivity) fun k d K => ?_
  refine (Obeys.potential (Ψ := fun s : Seen Γ => ind (s.1.2.stop = some .coll)) (F := fun m => (13 * m * (2 * n.calls - m) : ℕ) / 2 ^ 512)
    (Inv := Tidy U n.calls) (fun y s m hm ok h => tidy_step U k small y hm ok h) (fun y s m hm ok h => ?_)
    (Obeys.serve (I := fun t s => ∀ i, Staged i (t.2 i) s.1.2.cm s.1.2.view) (ruling_orderly U n.Qa n.Qs k) _
      fun i id b => ⟨fun _ => ⟨rfl, rfl⟩, fun _ e => by cases e⟩) (cheap k d K) ⟨by simp [knownSet, Known, watch₀], fun z _ e => (e rfl).elim⟩).trans ?_
  · have := left_pays hm (Nat.le_of_mul_le_mul_left (ENat.coe_le_coe.1 (le_add_self.trans h.size)) (by norm_num))
    refine (add_le_add_left (coll_step U k y ok h) _).trans ?_
    rw [add_assoc, ← mul_div_assoc, ← ENNReal.add_div]; gcongr; exact_mod_cast this
  rw [ind_neg (by simp only [watch₀]; split_ifs <;> simp), zero_add, show 2 * n.calls - n.calls = n.calls by omega]
  refine (ENNReal.le_ofReal_iff_toReal_le (by finiteness) (by positivity)).2 ?_
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  rw [show (512 : ℕ) = 508 + 4 from rfl, pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
  have p : (0 : ℝ) < 2 ^ 508 := by positivity
  generalize (2 : ℝ) ^ 508 = q at *
  push_cast
  nlinarith [mul_nonneg (sq_nonneg (n.calls : ℝ)) p.le]

end Glaze.Game.Joined.Sess
