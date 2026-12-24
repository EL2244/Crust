import Refine.SeedEngineFirm.Statement.HonestJoins
import Refine.SeedEngineFirm.Proof.Honest.Hands.Forms
import Refine.SeedEngineFirm.Proof.Mirror.New
import Refine.SeedEngineFirm.Proof.Audit.Finished
import Refine.SeedEngineFirm.Proof.Pour
/-! # New mirrors, what callers give them, and filling -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Joins
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.audit (Taken)
open Common (Bytes)
variable {P : Plan} {g s : Glass} {t : Taken} {w u : ℕ} {v : Vec}

/-! ## The code can hold these mirrors -/
theorem set_fits {α : Type} (a : alloc.vec.Vec α) (i : ℕ) (d : α) : (Build.vec (a.val.set i d)).val = a.val.set i d :=
  Mirror.vec_val (by rw [List.length_set]; exact a.property)
theorem typed_holder (W : Words64) (h : Mirrored P) : ∃ M, IsMirror M (.holder P) :=
  let ⟨M, _, e⟩ := spec_imp_exists (Mirror.holder_spec W h); ⟨M, e.1⟩
theorem typed_point (h : ∃ M, IsMirror M g) (G : Givable g.plan w v) : ∃ M, IsMirror M (g.setPoint w v) :=
  let ⟨_, h⟩ := h; let ⟨_, _, _, ⟨_, hd⟩, hh⟩ := G; ⟨_, Mirror.set_point h hd (set_fits ..) hh⟩
theorem typed_show (hP : Mirrored g.plan) (sh : g.shadow = false) (h : ∃ M, IsMirror M g) (hu : u < g.plan.publics.val.length) {d}
    (hd : IsPublic (deg g.plan) (shown g.plan u) d v) : ∃ M, IsMirror M (showing g u v) := by
  obtain ⟨M, h⟩ := h
  refine ⟨_, Mirror.set_public h (d := d) ?_ (set_fits ..)⟩
  split
  · rwa [(Mirror.bent_shownLow hP hu).2]
  · rw [sh, (Mirror.bent_shownHigh hP hu).2]
    exact .inl (hd.resolve_right fun ⟨_, _, _, _, e⟩ => ‹¬ ∃ l, v = .lanes l› ⟨_, e⟩)
theorem typed_fill (a : FirmOk s.plan) (b : FirmOk g.plan) (A : Alike s.plan g.plan t) (hs : ∃ M, IsMirror M s) (hg : ∃ M, IsMirror M g) :
    ∃ M, IsMirror M (filled t s g) :=
  let ⟨_, S⟩ := hs; let ⟨M, G⟩ := hg
  have put {y} (h : Stands g.bent y (pourInto t s.mem g.mem)) : ∃ M, IsMirror M (filled t s g) := ⟨{ M with store := y }, G.plan, G.kept, h⟩
  put (pour_stands G.store S.store (Audit.alike_bent (firmMirrored_holds _ a) (firmMirrored_holds _ b) A)).2

/-! ## New mirrors and gifts -/
theorem mirrors_split : MirrorsSplit := fun W aes k x K R => by
  obtain ⟨s, S⟩ := Rows.ran_stands W K R
  have hP := firmMirrored_holds _ (Rows.ran_live R).firm
  refine ⟨⟨⟨rfl, rfl, rfl, rfl⟩, ⟨typed_holder W hP, ?_⟩, fun w => ⟨.rfl, fun t => (t rfl).elim⟩, fun w _ _ t => (t rfl).elim,
    fun u hu => ⟨rfl, fun t => (t (if_neg (by omega))).elim, fun t => ?_⟩⟩, fun g h H => ⟨fun w a b A B e => ?_, fun u hu c => ?_⟩⟩
  · obtain ⟨M, -, e⟩ := spec_imp_exists (Mirror.shadow_spec W hP s.publics.deref (u := x.mem.publics) (by simpa using S.publics))
    exact ⟨M, e.1⟩
  · have c : u < x.plan.publics.val.length ∧ (shown x.plan u).given = false := by_contra fun c => t (if_neg c)
    refine (if_pos c).trans (if_neg ?_).symm
    rintro ⟨l, e⟩
    rcases e ▸ S.publics.any hu with q | ⟨q, -⟩
    · generalize s.publics.val[u]! = d at q
      cases d <;> exact q
    · simp [IsPicks, c.2] at q
  · obtain ⟨p1, p2, -⟩ := H.plans
    refine ⟨H.plans, ⟨typed_point H.typed.1 (p1 ▸ A), typed_point H.typed.2 (p2 ▸ B)⟩, fun u => ?_, fun u hu o => ?_, H.publics⟩ <;>
      simp only [Glass.setPoint] <;> by_cases c : u = w
    · subst c
      simp only [update_self]
      exact ⟨iff_of_true A.2.2.1 B.2.2.1, fun _ _ => e⟩
    · simp only [update_of_ne c]; exact H.points u
    · exact fun _ => c ▸ e ▸ Mirror.add_there A.2.2.2.1.choose_spec B.2.2.2.1.choose_spec A.2.2.1 B.2.2.1
    · rw [update_of_ne c]; exact H.given u hu o
  · obtain ⟨p1, -, p3, -⟩ := H.plans
    refine ⟨H.plans, ⟨typed_show (p1 ▸ hP) p3 H.typed.1 (p1 ▸ hu) (p1 ▸ S.publics.any hu), H.typed.2⟩, H.points, H.given, fun a ha => ?_⟩
    obtain ⟨q1, q2, q3⟩ := H.publics a ha
    simp only [showing, Glass.setPublic, p1]
    split <;> rename_i l
    · refine ⟨q1, by rwa [update_of_ne (by omega)], ?_⟩
      by_cases e : a = u
      · subst e; rw [update_self, if_pos l]; exact fun _ => rfl
      · rwa [update_of_ne e]
    · refine ⟨q1, ?_, by rwa [update_of_ne (by omega)]⟩
      by_cases e : a = u
      · subst e; rw [update_self]; exact fun _ => rfl
      · rwa [update_of_ne (by omega)]
theorem lie_none {k : keys.Terms} {ring c A} : Lie k ring c A fun _ => .none := by
  cases ring <;> exact fun _ _ => ⟨0, by simp, fun _ _ => Polynomial.eval_zero⟩
theorem mirrors_fit : MirrorsFit := fun W P A F _ _ => by
  have hP := firmMirrored_holds _ F
  refine ⟨⟨fun _ _ => ⟨rfl, rfl, typed_holder W hP⟩, fun _ _ _ _ => ⟨rfl, fun _ => .rfl⟩, fun _ _ => lie_none⟩,
    fun g H => ⟨fun w y G L => ?_, fun u hu d v hd _ => ?_⟩⟩
  · refine ⟨fun l hl => ⟨(H.plans l hl).1, (H.plans l hl).2.1, typed_point (H.plans l hl).2.2 ((H.plans l hl).1 ▸ G l hl)⟩,
      fun l hl i hi => ⟨(H.same l hl i hi).1, fun a => ?_⟩, fun a ha => ?_⟩ <;> simp only [Glass.setPoint] <;> by_cases c : a = w
    · simp only [c, update_self]; exact iff_of_true (G l hl).2.2.1 (G i hi).2.2.1
    · simp only [update_of_ne c]; exact (H.same l hl i hi).2 a
    · simpa only [c, update_self] using L
    · simpa only [update_of_ne c] using H.fit a ha
  · refine ⟨fun l hl => ?_, fun l hl i hi => ⟨?_, (H.same l hl i hi).2⟩, H.fit⟩
    · obtain ⟨p1, p2, p3⟩ := H.plans l hl
      exact ⟨p1, p2, typed_show (p1 ▸ hP) p2 p3 (p1 ▸ hu) (p1 ▸ hd)⟩
    · simp only [showing, Glass.setPublic, (H.plans l hl).1, (H.plans i hi).1, (H.same l hl i hi).1]

/-! ## Filling -/
/-- A vector is left as it was, or comes from one pair. -/
theorem poured_cases (pairs : List (Usize × Usize)) (w : ℕ) : (∀ g src into, pouredOn g pairs src into w = into w) ∨
    ∃ a ∈ pairs, a.2.val = w ∧ ∀ (g : Prop) src into, g → pouredOn g pairs src into w = src a.1.val := by
  induction pairs using List.reverseRecOn with
  | nil => exact .inl fun _ _ _ => rfl
  | append_singleton l a ih =>
    simp only [pouredOn, List.foldl_concat]
    by_cases c : a.2.val = w
    · exact .inr ⟨a, by simp, c, fun g src into t => by rw [← c, update_self, if_pos t]⟩
    · simp only [update_of_ne (Ne.symm c)]
      exact ih.imp_right fun ⟨b, hb, e⟩ => ⟨b, by simp [hb], e⟩
theorem zero_same {r r' : Batch.Ring} {c c' : ℕ} (h : (Vec.zero r' c').Has r c) : Vec.zero r' c' = .zero r c := by
  cases r <;> cases r' <;> obtain ⟨e, rfl⟩ := h <;> first
    | (cases e; done)
    | (simp [Vec.zero, Vec.ks, Vec.qs, Vec.fs, Vec.ps, Vec.sixes, Vec.ss, Vec.ts, Vec.larges, Vec.large6s]; done)
    | (have := (Sigma.mk.inj (Vec.sized.inj e)).1; obtain rfl := UScalar.eq_of_val_eq this; simp [Vec.zero])
theorem fills_keep : FillsKeep := fun _ => by
  refine ⟨fun x y z u s g h t fx fy A _ Y X e le tu ts => ?_, fun P Q A u g t fP fQ eq K U G all => ?_⟩
  · obtain ⟨ty, rfl⟩ : AllThere t y.mem ∧ z = { x with mem := pourInto t y.mem x.mem } := by
      unfold Member.pour at e
      split at e
      swap
      · cases e
      split at e <;> cases e
      exact ⟨‹_›, rfl⟩
    obtain ⟨y1, y2, -⟩ := Y.plans
    obtain ⟨x1, x2, -⟩ := X.plans
    refine ⟨X.plans, ⟨typed_fill (y1 ▸ fy) (x1 ▸ fx) (y1 ▸ x1 ▸ A) Y.typed.1 X.typed.1, typed_fill (y2 ▸ fy) (x2 ▸ fx) (y2 ▸ x2 ▸ A) Y.typed.2 X.typed.2⟩,
      fun w => ?_, fun w hw o => ?_, fun a ha => ?_⟩ <;> simp only [filled, pourInto]
    · rcases poured_cases t.wires.val w with c | ⟨a, m, -, c⟩
      · simp only [c]; exact X.points w
      · rw [c _ _ _ tu, c _ _ _ ts, c _ _ _ ty]; exact Y.points _
    · rcases poured_cases t.wires.val w with c | ⟨a, m, -, c⟩
      · simp only [c]; exact X.given w hw o
      · rw [c _ _ _ ty]; exact fun _ => ty.1 a m
    obtain ⟨q1, q2, q3⟩ := X.publics a ha
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · rw [Rows.poured_other fun b m => by have := (A.publics b m).2.1; omega]
      exact fun c => (q2 c).trans (le.2 a (q2 c ▸ c)).symm
    all_goals rcases poured_cases t.publics.val a with c | ⟨b, m, rfl, c⟩
    · simp only [c]; exact q3
    · obtain ⟨b1, -, b3⟩ := A.publics b m
      simp only [c _ _ _ tu, c _ _ _ ty]
      intro there
      have r := (Y.publics _ b1).2.2 there
      obtain ⟨M, hM⟩ := Y.typed.1
      obtain ⟨l1, l2⟩ := Mirror.bent_shownLow (b := u.shadow) (firmMirrored_holds _ (y1 ▸ fy)) (y1 ▸ b1)
      have p := (Mirror.stands hM).publics.any l1
      rw [l2, Mirror.bent_deg, y1] at p
      split at r <;> rename_i l
      · rwa [if_pos l]
      rw [if_neg l, r]
      refine zero_same ((((b3 _ _ p).resolve_right fun ⟨_, _, _, _, e⟩ => ?_).has there).2 |> (r ▸ ·))
      rw [r] at e
      generalize (shown y.plan b.1.val).ring = ring at e
      cases ring <;> cases e
    · simp only [c]; exact q1
    · rw [c _ _ _ ts, c _ _ _ ty]; exact (Y.publics _ (A.publics b m).1).1
  · refine ⟨fun l hl => ?_, fun l hl i hi => ⟨funext fun a => ?_, fun w => ?_⟩, fun w hw => ?_⟩
    · obtain ⟨u1, -, u3⟩ := U.plans l hl
      obtain ⟨g1, g2, g3⟩ := G.plans l hl
      exact ⟨g1, g2, typed_fill (u1 ▸ fQ) (g1 ▸ fP) (u1 ▸ g1 ▸ K) u3 g3⟩
    all_goals simp only [filled, pourInto]
    · rcases poured_cases t.publics.val a with c | ⟨b, -, -, c⟩
      · simp only [c, (G.same l hl i hi).1]
      · rw [c _ _ _ (all l hl), c _ _ _ (all i hi), (U.same l hl i hi).1]
    · rcases poured_cases t.wires.val w with c | ⟨b, -, -, c⟩
      · simp only [c]; exact (G.same l hl i hi).2 w
      · rw [c _ _ _ (all l hl), c _ _ _ (all i hi)]; exact (U.same l hl i hi).2 _
    · rcases poured_cases t.wires.val w with c | ⟨b, m, rfl, c⟩
      · simp only [c]; exact G.fit w hw
      · obtain ⟨a1, ⟨-, a2, a3⟩, -⟩ := K.wires b m
        rw [a2, a3, ← eq]
        exact Hold.lie_congr (U.fit _ a1) fun l hl => c _ _ _ (all l hl)
theorem copies_fit : CopiesFit := by
  refine ⟨fun u g t a b _ => Audit.alike_bent (firmMirrored_holds _ a) (firmMirrored_holds _ b), fun d l n h => ?_⟩
  intro c room P hP t ht
  have k := (Audit.keeping h).1
  have cost : (Builder.Call.tally 0#usize 0#usize).cost d.program = 2 ^ 19 := by simp [Builder.Call.cost, Builder.Call.adds]
  have m1 : Builder.May d.program (.tally 0#usize 0#usize) := ⟨n, k.built, trivial, by omega⟩
  have m2 : Builder.May c (.old .grow) := ⟨_, .call (.tally 0#usize 0#usize) k.built trivial (by rw [cost]) (by omega), trivial, room⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  have a := (k.next m1 nofun).2
  have y := Audit.copied_next m2 ((List.forall₂_iff_get.1 a).2 i (a.length_eq ▸ hi) hi).2
  obtain rfl : (Builder.grow c).2.plan = P := by
    unfold Builder.grow at hP ⊢
    dsimp only at hP ⊢
    split_ifs at hP ⊢
    exacts [(nomatch hP), Option.some.inj hP]
  exact ⟨fun a m => (y.wires a m).2.2.2.2.2.1, fun a m => congrArg (·.given) (y.publics a m).2.2⟩

end Refine.SeedEngineFirm.Honest.Joins
