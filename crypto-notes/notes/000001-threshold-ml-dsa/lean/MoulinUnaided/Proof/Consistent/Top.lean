import MoulinUnaided.Proof.Consistent.Joint
import MoulinUnaided.Proof.Many.Last
/-! # Agreement and truth -/
noncomputable section
namespace MoulinUnaided
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open Middle Middle.OnCore
open scoped ENNReal

theorem adv_le {p : Prog Oracle Oracle.Answer Prop} {q : Prog Oracle Oracle.Answer Bool} {ε : ℝ≥0∞}
    (h : ∀ g, fixed g p True ≤ fixed g q true + ε) :
    (Env.random Oracle.law).law p True ≤ lazy Oracle.law q (fun _ => none) true + ε := by
  have flip {P : PMF Prop} : (P.map fun x => decide x) true = P True := by
    rw [PMF.map_apply]
    exact (tsum_eq_single True fun x n => if_neg fun (e : true = decide x) => n (eq_true (of_decide_eq_true e.symm))).trans (by simp)
  have z (g) : fixed g (pure false : Prog Oracle Oracle.Answer Bool) true = 0 := by show PMF.pure false true = 0; simp
  have := Hop.lazy_le Oracle.law ((fun x => decide x) <$> p) q (pure false) 1 ε fun g => by
    rw [OnCore.fix_map, flip, one_mul, z, add_zero]; exact h g
  have m : lazy Oracle.law ((fun x => decide x) <$> p) (fun _ => none) = (lazy Oracle.law p fun _ => none).map fun x => decide x := by
    rw [← Env.law_random, ← Env.law_random, Env.law_map]
  rwa [m, flip, show lazy Oracle.law (pure false : Prog Oracle Oracle.Answer Bool) (fun _ => none) = PMF.pure false from rfl, PMF.pure_apply,
    if_neg (by simp), add_zero, one_mul, ← Env.law_random] at this
theorem game_at {α : Type} (g : Table) {Q : Caps} (hQ : Q.names = 1) (C) (A : Adversary (scheme Q) α) (win : Goal (scheme Q) α) :
    fixed g ((MoulinUnaided.model Q).game C win A) True = mean Stock.key fun s =>
      mean (srv g Q (((A (Many.seen C)).via (toShadow Q)).serve (capped (shadow Q) Q).answer (start Q C s).1) (start Q C s).2) fun r =>
        fixed g (win r.1.1 (upConfig (start Q C s).1.log.Corrupt (Both.mid g (r.1.2, r.2)))) True := by
  rw [Model.game, Many.scheme_play]
  refine tsum_congr fun s => congrArg _ ?_
  dsimp only
  rw [fbind, joint hQ, PMF.bind_map]; rfl
theorem agreement : Agreement := fun Q C A hQ => by
  have := adv_le (p := (MoulinUnaided.model Q).game C (fun _ g => pure (Disagree (MoulinUnaided.model Q) g.log g.state fun _ _ => True)) A)
    (q := pure false) (ε := 0) fun g => by
      rw [game_at g hQ]
      refine le_trans (mean_le _ fun s _ => mean_le _ fun r hr => le_of_eq ?_) zero_le
      exact (PMF.pure_apply ..).trans (if_neg fun e => (whole_run hQ _ (whole_start C s) r hr).agrees (of_eq_true e.symm))
  rw [show lazy Oracle.law (pure false : Prog Oracle Oracle.Answer Bool) (fun _ => none) = PMF.pure false from rfl, PMF.pure_apply,
    if_neg (by simp), add_zero, nonpos_iff_eq_zero] at this
  rw [Model.adv, Env.Pr, this]; rfl
theorem truth : Truth := fun Q C A hQ => by
  rw [falsehood, Model.adv, Env.Pr, IdealSigner.game, Hop.chance_on, ← Core.budget_init]
  refine toReal_le_add (PMF.apply_ne_top _ _) (Core.budget_ne_top Q) (adv_le fun g => ?_)
  rw [game_at g hQ, Hop.play, Core.fix_bind, Hop.bind_true, Core.fix_map, Core.fix_sample]
  change _ ≤ mean _ _ + _
  rw [mean_map, ← mean_add_const]
  refine mean_mono _ fun s hs => le_trans ?_ ((Core.wrong_start (O := g) (toCore Q C A ()) hs).trans
    (add_le_add (Core.ideal_run g Q (toCore Q C A ()) (.init s)).ge le_rfl))
  have e : toCore Q C A () = (fun r : Forgery τ × _ => (r.1.msg, r.1.sig)) <$>
      ((A (Many.seen C)).via (toShadow Q)).serve (capped (shadow Q) Q).answer (start Q C s).1 := by
    refine congrArg (_ <$> ·) ?_
    show Prog.serve _ _ _ = _
    unfold Many.seen start; congr!
  have v (k σ) : Core.wrongValue g Q k σ = mean (srv g Q k σ) fun r => if Core.Wrong g r.2 then 1 else 0 := by rw [srv, fixed_serve]; rfl
  rw [v, e, srv_map, mean_map]
  refine mean_mono _ fun r hr => ?_
  show PMF.pure _ True ≤ _
  rw [PMF.pure_apply]
  split_ifs with a b
  exacts [le_rfl, (b ((whole_run hQ _ (whole_start C s) r hr).wrong (of_eq_true a.symm))).elim, zero_le, le_rfl]

namespace Many
variable {G : ℕ} {Q : Caps} {C : Finset ℕ} {α : Type}
/-- A goal that belongs to one of the keys costs a sum over the keys. -/
theorem by_number (E : Env Oracle Oracle.Answer) (A : Adversary (many G Q) α) {β : Type} (ask : α → Ora β)
    (win : α → β → Cfg G Q → Prop) (win' : α → β → Config (scheme Q) → Prop) (own : ℕ → α → β → Cfg G Q → Prop)
    (some : ∀ a b w, Tidy (· ∈ C) w → win a b w → ∃ g ∈ range G, own g a b w)
    (pass : ∀ g w u r a b, Tied (· ∈ C) g w u r → own g a b w → win' a b r) :
    (capped _ Q).adv E C (fun a w => (win a · w) <$> ask a) A ≤
      ∑ g ∈ range G, (MoulinUnaided.model Q).adv E C (fun a r => (win' a · r) <$> ask a) (atKey g C A) := by
  let q := ((capped _ Q).play C A).bind fun r => (r, ·) <$> ask r.1
  have e (P : α → β → Cfg G Q → Prop) : q.bind (fun b => .ret (P b.1.1 b.2 b.1.2)) = ((capped _ Q).play C A).bind fun r => (P r.1 · r.2) <$> ask r.1 := by
    simp only [q, Prog.bind_assoc, Prog.map_eq, Prog.bind_ret_left]
  have one : (((capped _ Q).play C A).bind fun r => (win r.1 · r.2) <$> ask r.1).Le
      (q.bind fun b => .ret (∃ g ∈ range G, own g b.1.1 b.2 b.1.2)) := by
    rw [e fun a b w => ∃ g ∈ range G, own g a b w]
    refine (tidy_play A).1 _ _ ?_
    rintro a _ ⟨rfl, T⟩
    exact .bind fun b => .ret (some _ _ _ T)
  refine (one.pr E).trans ((pr_le_sum E q (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) q) _
    (fun g b => own g b.1.1 b.2 b.1.2) (range G) fun _ _ => id).trans (sum_le_sum fun g m => ?_))
  rw [e (own g)]
  refine Prog.Le.pr E ((plays ⟨g, mem_range.1 m⟩ A).1 _ _ ?_)
  rintro ⟨a, w⟩ ⟨_, r⟩ ⟨rfl, u, H⟩
  exact .bind fun b => .ret (pass g w u r a b H)
variable {bad : ℕ → Prop} {g : ℕ} {w u : Cfg G Q} {r : Config (scheme Q)}
theorem Tidy.owned (T : Tidy bad w) {o} (h : (∃ x, Stores w.log w.state o x) ∨ ∃ i x, (w.state i).loaded o = some x) :
    Ours (w.shared.1.2.number o) w.shared.1 o := T.rooted o fun d => by
  rcases h with ⟨_, i, _, -, a, -⟩ | ⟨i, _, a⟩
  exacts [(nomatch (T.clean i o d).stored.symm.trans a), (nomatch (T.clean i o d).loaded.symm.trans a)]
theorem Tied.stores (H : Tied bad g w u r) {o x} (a : Ours g w.shared.1 o) : Stores w.log w.state o x → Stores r.log r.state o x :=
  fun ⟨i, y, hon, st, e⟩ => ⟨i, y, H.rcorrupt ▸ H.tidy.corrupt ▸ hon, (part_stored (H.rnear.part i o (Ours.free a))).trans st, e⟩
theorem Tied.notedIn (H : Tied bad g w u r) {k} : NotedIn w.log (Ours g w.shared.1) k → NotedIn r.log (fun _ => True) k :=
  fun ⟨i, n, c, st, ⟨o, sc, a⟩, nt⟩ => let b := (H.back i n c o st sc (Ours.free a)).2 _ nt; ⟨i, n, c, b.1, ⟨o, sc, trivial⟩, b.2⟩
theorem manyAgreement : ManyAgreement := fun G Q C A hQ => by
  refine le_antisymm ((by_number (C := C) _ A (fun _ => pure ()) (fun _ _ w => Disagree (capped _ Q) w.log w.state (Ours · w.shared.1))
    (fun _ _ r => Disagree (MoulinUnaided.model Q) r.log r.state fun _ _ => True)
    (fun g _ _ w => (∃ k k', NotedIn w.log (Ours g w.shared.1) k ∧ NotedIn w.log (Ours g w.shared.1) k' ∧ k ≠ k') ∨ ∃ o h, Ours g w.shared.1 o ∧
      Stores w.log w.state o h ∧ ((∃ h', Stores w.log w.state o h' ∧ h ≠ h') ∨ ¬ Descends (capped _ Q) w.log h)) ?_ ?_).trans_eq
    (sum_eq_zero fun g _ => agreement Q C _ hQ)) ENNReal.toReal_nonneg
  · rintro _ _ w T (⟨g, k, k', a, b⟩ | ⟨o, h, a, b⟩)
    · exact ⟨g, mem_range.2 (let ⟨_, _, _, _, ⟨_, _, x⟩, _⟩ := a; T.lt x), .inl ⟨k, k', a, b⟩⟩
    · have x := T.owned (.inl ⟨h, a⟩); exact ⟨_, mem_range.2 (T.lt x), .inr ⟨o, h, x, a, b⟩⟩
  · rintro g w u r _ _ H (⟨k, k', a, b, c⟩ | ⟨o, h, x, a, b⟩)
    · exact .inl ⟨0, k, k', H.notedIn a, H.notedIn b, c⟩
    · exact .inr ⟨o, h, H.stores x a, b.imp (fun ⟨h', c, d⟩ => ⟨h', H.stores x c, d⟩) fun c ⟨d, ⟨i, n, aux, s, t⟩, l⟩ =>
        c ⟨d, ⟨i, n, aux, H.rstarted _ _ _ s, H.rnoted _ _ _ t⟩, H.line l⟩⟩
theorem manyTruth : ManyTruth := fun G Q C A => by
  refine by_number (C := C) _ A (fun f => call (Oracle.expandA f.origin.key.1))
    (fun f M w => let s o := w.shared.1.2.key.getD (w.shared.1.2.number o) 0
      (∃ o c, Stores w.log w.state o ⟨f.origin.key, c⟩ ∧ f.origin.key.2 ≠ high (image M (s o))) ∨ Misloads w.log w.state w.shared.1.1 s)
    (fun f M r => (∃ o c, Stores r.log r.state o ⟨f.origin.key, c⟩ ∧ f.origin.key.2 ≠ high (image M r.shared.1.2)) ∨
      Misloads r.log r.state r.shared.1.1 fun _ => r.shared.1.2)
    (fun g f M w => let s := w.shared.1.2.key.getD g 0
      (∃ o c, Ours g w.shared.1 o ∧ Stores w.log w.state o ⟨f.origin.key, c⟩ ∧ f.origin.key.2 ≠ high (image M s)) ∨
      ∃ i sid x N e, Ours g w.shared.1 sid ∧ ¬ w.log.Corrupt i ∧ (w.state i).loaded sid = some x ∧ w.shared.1.1.named sid = some (x.task, N) ∧
        w.shared.1.1.drawn sid = some e ∧ let i₀ := x.task.lead w.log.Corrupt
        ((e i₀).batch + ∑ j ∈ x.task.S.erase i₀, N.batch j + N.batch none).1.1 + x.D.1 ≠ keyVec s) ?_ ?_
  · rintro f M w T (⟨o, c, a, b⟩ | ⟨i, o, x, N, e, a, b, c⟩)
    · have y := T.owned (.inl ⟨_, a⟩); exact ⟨_, mem_range.2 (T.lt y), .inl ⟨o, c, y, a, b⟩⟩
    · have y := T.owned (.inr ⟨i, x, b⟩); exact ⟨_, mem_range.2 (T.lt y), .inr ⟨i, o, x, N, e, y, a, b, c⟩⟩
  · rintro g w u r f M H (⟨o, c, y, a, b⟩ | ⟨i, o, x, N, e, y, a, b, c, d, z⟩)
    · exact .inl ⟨o, c, H.stores y a, H.rkey ▸ b⟩
    · have p := H.rnear.prep o (Ours.free y)
      have k : r.log.Corrupt = w.log.Corrupt := H.rcorrupt.trans H.tidy.corrupt.symm
      exact .inr ⟨i, o, x, N, e, k ▸ a, (part_loaded (H.rnear.part i o (Ours.free y))).trans b, p.named.trans c, p.drawn.trans d,
        by rw [k, H.rkey]; exact z⟩
end Many
end MoulinUnaided
