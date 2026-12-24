import Refine.SeedEngine.Statement.Online
import Refine.SeedEngine.Proof.After.Claims
import Refine.SeedEngine.Proof.Run.Form
/-! # A run after the message: the steps before a message -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.After
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Proof
variable {X : seed_engine.Ext} {aes : Cipher} {k : keys.Keys} {r : run.Run} {x : Online}

/-- An inner step gives the answer and the state of the machine, or its refusal and a state whose stop is that of the machine. -/
def Closes {α β : Type} (rel : α → β → Prop) (o : core.result.Result α Abort) (r : run.Run) (a : Online.Move β) : Prop :=
  match o, a.1 with
  | .Ok u, .ok v => rel u v ∧ Drives r a.2 ∧ Settled a.2
  | .Err e, .error e' => e = e' ∧ a.2.plan.run = true ∧ run.Run.stop r ⦃ r' => Drives r' a.2.stop ⦄
  | _, _ => False

theorem settled_stop (h : x.plan.run = true) : Settled x.stop := ⟨h, nofun, nofun, nofun⟩
theorem refuses {α β : Type} {rel : α → β → Prop} (R : Drives r x) (h : x.plan.run = true) (e : Abort) :
    Closes rel (.Err e) r (.error e, x) := ⟨rfl, h, stop_spec R⟩

theorem closes_spec {α β : Type} {rel : α → β → Prop} {o : core.result.Result α Abort} {a : Online.Move β} (E : Closes rel o r a) :
    run.Run.ends r o ⦃ o' r' => Matches rel o' (Online.ends a).1 ∧ Drives r' (Online.ends a).2 ∧ Settled (Online.ends a).2 ⦄ := by
  obtain ⟨e, x⟩ := a
  unfold run.Run.ends
  cases o <;> cases e <;> simp only [Closes] at E <;> simp only [core.result.Result.is_err, bind_tc_ok, Online.ends]
  · simpa [Matches] using E
  · rw [if_pos trivial]
    step with E.2.2 as ⟨r', h⟩
    exact ⟨E.1, h, settled_stop E.2.1⟩

theorem waits (R : Drives r x) : HoldsWaiting r x.toParty :=
  have ld : x.done < x.waiting.length := R.bounds.2.trans_lt R.waiting.2.1
  ⟨R.waiting.1, ld, (R.waiting.2.2.2 _ (by rw [getElem!_pos x.waiting _ ld]; exact List.getElem_mem ld)).2⟩

theorem formStep_length {P me} (l : List ℕ) (a : Mem × List ℕ) : (l.foldl (formStep P me) a).2.length ≤ a.2.length + l.length := by
  induction l generalizing a with
  | nil => simp
  | cons u l ih =>
    refine (ih _).trans ?_
    unfold formStep; split <;> simp <;> omega

theorem form_spec (W : Words64) (h : Running x.plan) (R : Drives r x) (U : Settled x) :
    run.Run.form r ⦃ o r' => Closes Done o r' (if x.stage = .Ready then (.ok (), { x with toParty := x.form }) else (.error .Order, x)) ⦄ := by
  refine spec_mono ((core R).form W h.plain.1 R.view.2.1 (waits R)) fun ⟨o, r'⟩ g => ?_
  simp only [uncurry'] at g ⊢
  split_ifs at g ⊢
  swap
  · obtain ⟨rfl, rfl⟩ := g
    exact refuses R U.1 _
  obtain ⟨rfl, e, S, ew⟩ := g
  obtain ⟨-, h2, h0, h3⟩ := R.waiting
  have ld := (waits R).done
  have mem := h3 x.waiting[x.done]! (by rw [getElem!_pos x.waiting _ ld]; exact List.getElem_mem ld)
  have len : (x.form).waiting.length = x.waiting.length := by simp [Party.form]
  rw [e]
  refine ⟨trivial, ⟨R.fixed, R.view, S, R.coins, ⟨ew, len ▸ h2, len ▸ h0, fun l hl => ?_⟩, ⟨len ▸ R.tables.1, R.tables.2⟩,
    R.panels, R.bounds, R.unused, R.names, R.pending, R.seals⟩, U⟩
  rcases List.mem_or_eq_of_mem_set hl with d | d
  · exact h3 l d
  · exact ⟨d ▸ (formStep_length _ _).trans ((Nat.zero_add _).le.trans mem.1), fun w hw => mem.2 w ((formStep_mem _ _ (d ▸ hw)).resolve_left (by simp))⟩

theorem prepares_true (R : Drives r x) : run.Run.prepares r ⦃ b => b = true ⦄ := by
  have := me_bit R
  have e := R.fixed.2.1
  unfold run.Run.prepares
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have c := bit_one ha hb
  rw [preparers, ← R.fixed.1, ← e] at this
  simp_all [nums]

theorem no_link (R : Drives r x) : run.Run.step_link r ⦃ o r' => o = .Ok () ∧ r' = r ⦄ := by
  unfold run.Run.step_link
  step with prepares_true R as ⟨p, hp⟩
  rw [if_pos hp, R.unused.1]
  cases r.plan.link <;> simp

theorem no_batch (h : Running x.plan) (R : Drives r x) : run.Run.batch r ⦃ r' => r' = r ⦄ := by
  have c : r.plan.folds.len = 0#usize := UScalar.eq_of_val_eq (by simp [R.fixed.1, h.lengths.1])
  unfold run.Run.batch
  step with prepares_true R as ⟨p, hp⟩
  simp only [hp, if_true, bind_tc_ok, Std.uncurry_apply_pair]
  split
  swap
  · simp
  split
  · simp
  rename_i coins e
  simp only [c]
  unfold run.Run.batch_loop
  refine spec_bind (index_loop _ (fun _ y => y = (r.claims, coins)) (fun y => y = (r.claims, coins)) _ _ _ le_rfl rfl (by simp) ?_) ?_
  · rintro it it' _ e rfl
    simp [run.Run.batch_loop.body, e]
  · rintro _ rfl
    simp [← e]

/-- The fields that the steps on checks leave as they are. -/
def Keeps (y x : Online) : Prop :=
  y.plan = x.plan ∧ y.done = x.done ∧ y.me = x.me ∧ y.setup = x.setup ∧ y.lists = x.lists ∧ y.print = x.print
theorem Keeps.rfl : Keeps x x := ⟨_root_.rfl, _root_.rfl, _root_.rfl, _root_.rfl, _root_.rfl, _root_.rfl⟩
theorem Keeps.trans {a b c : Online} (h : Keeps a b) (g : Keeps b c) : Keeps a c :=
  ⟨h.1.trans g.1, h.2.1.trans g.2.1, h.2.2.1.trans g.2.2.1, h.2.2.2.1.trans g.2.2.2.1, h.2.2.2.2.1.trans g.2.2.2.2.1, h.2.2.2.2.2.trans g.2.2.2.2.2⟩
theorem Keeps.on {y : Online} (h : Keeps y x) (c : x.On k) : y.On k := by rwa [Party.On, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2]
theorem foldlM_keeps {α : Type} {f : Online → α → Halts Online} (hf : ∀ y a z, f y a = .ok z → Keeps z y) :
    ∀ (l : List α) (y z), l.foldlM f y = .ok z → Keeps z y
  | [], y, z, e => by cases halts_pure.1 e; exact .rfl
  | a :: l, y, z, e => by
    obtain ⟨u, e1, e2⟩ := halts_bind.1 e
    exact (foldlM_keeps hf l _ _ e2).trans (hf _ _ _ e1)
theorem prepare_keeps {z} (e : x.prepare = .ok z) : Keeps z x := by
  obtain ⟨y, e1, e⟩ := halts_bind.1 e
  obtain ⟨m, -, e⟩ := halts_bind.1 e
  cases halts_pure.1 e
  show Keeps y x
  refine foldlM_keeps (fun _ _ _ => foldlM_keeps (fun u i z e => ?_) _ _ _) _ _ _ e1
  unfold Online.weigh at e
  split at e
  · cases halts_pure.1 e; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  split at e
  · obtain ⟨b, -, e⟩ := draws_bind.1 (need_bind.1 e).2
    cases halts_pure.1 e; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases halts_pure.1 e; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ready_spec (W : Words64) (h : Running x.plan) (S : Serves X aes k x.plan) (R : Drives r x) (U : Settled x)
    {a} (e : x.ready = .ok a) : run.Run.prepare r ⦃ o r' => Closes Done o r' a ∧ (a.1 = .ok () → Keeps a.2 x ∧ a.2.stage = .Prepared) ⦄ := by
  unfold run.Run.prepare
  unfold Online.ready at e
  step with form_spec W h R U as ⟨o, r1, E⟩
  by_cases c : x.stage = .Ready
  swap
  · rw [if_pos c, halts_pure] at e
    rw [if_neg c] at E
    subst e
    cases o <;> simp only [Closes] at E
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    exact (spec_ok _).2 ⟨E, nofun⟩
  rw [if_neg (not_not.2 c)] at e
  rw [if_pos c] at E
  cases o <;> simp only [Closes] at E
  obtain ⟨-, R1, U1⟩ := E
  have K : Keeps { x with toParty := x.form } x := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only at e
  change (if (Online.mk x.form x.names x.pending).waiting[(Online.mk x.form x.names x.pending).done]! ≠ [] ∨
    ¬ (Online.mk x.form x.names x.pending).Complete then _ else _) = _ at e
  generalize Online.mk x.form x.names x.pending = y at e R1 U1 K
  rw [← K.1] at h S
  obtain ⟨lw, ew⟩ := (waits R1).at (core R1)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨v, hv⟩
  step as ⟨b, hb⟩
  have eb : b = true ↔ y.waiting[y.done]! = [] := by rw [hb, hv, ← ew]; simp [nats]
  split <;> rename_i d
  swap
  · rw [if_pos (.inl (eb.not.1 d)), halts_pure] at e
    subst e
    exact (spec_ok _).2 ⟨refuses R1 U1.1 _, nofun⟩
  step with no_link R1 as ⟨o, r2, e1, e2⟩
  subst e1 e2
  simp only [bind_tc_ok]
  step with (core R1).complete h.plain.1 (waits R1) R1.tables.2 (eb.1 d) as ⟨b1, hb1⟩
  split <;> rename_i d1
  swap
  · rw [if_pos (.inr (hb1.not.1 d1)), halts_pure] at e
    subst e
    exact (spec_ok _).2 ⟨refuses R1 U1.1 _, nofun⟩
  rw [if_neg (not_or.2 ⟨not_not.2 (eb.1 d), not_not.2 (hb1.1 d1)⟩)] at e
  obtain ⟨z, g, e⟩ := halts_bind.1 e
  cases halts_pure.1 e
  step with no_batch h R1 as ⟨r3, e3⟩
  subst e3
  have c0 : r3.claims.len = 0#usize := UScalar.eq_of_val_eq (by simp [R1.unused.2.2.1])
  rw [c0]
  unfold run.Run.prepare_loop
  refine spec_bind (index_loop _ (fun _ y => y = r3) (fun y => y = r3) _ _ _ le_rfl rfl (by simp) ?_) ?_
  · rintro it it' _ e rfl
    simp [run.Run.prepare_loop.body, e]
  rintro _ rfl
  step with prepare_active_spec W h S R1 g as ⟨r5, R5⟩
  have b := prepare_keeps g
  rw [show run.firm.Run.prepare_firm r5 = ok r5 by simp only [run.firm.Run.prepare_firm, R5.seals.1], bind_tc_ok, spec_ok]
  exact ⟨⟨trivial, ⟨R5.fixed, ⟨R5.view.1, rfl, R5.view.2.2⟩, R5.store, R5.coins, R5.waiting, R5.tables, R5.panels, R5.bounds, R5.unused,
    R5.names, R5.pending, R5.seals⟩, b.1 ▸ U1.1, nofun, nofun, nofun⟩, b.trans K⟩

end Refine.SeedEngine.Batch.Proof.After
