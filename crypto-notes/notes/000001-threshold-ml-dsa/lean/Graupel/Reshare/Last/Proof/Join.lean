import Graupel.Proof.Resharing.Main
import Graupel.Reshare.Last.Proof.Lower
open Common.Hop Graupel.Proof Graupel.Proof.Commit Graupel.Reductions
/-! # The test of the last tags: the simulation, the counts and the bound -/
noncomputable section
namespace Graupel.Reshare.Out.Late
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Reshare.Last
open Common (Tab avg avg_pure laws right)
open Common.Hop (val raise)
open Common (Nothing Layer Game via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_kept map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed leaves_then leaves_via)
open Graupel.Out (leaves_fixed leaves_mono avg_serve)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {α : Type} {F : Prims E L kem.CT} {C : Finset (Seat L)}
  {G : (z : Oracles ⊕ Spot L kem.CT) → Cells L kem.CT z} {names : L.Place → Digest}
attribute [local irreducible] rings

/-! ## One step -/
def Began (w : Log (scheme F)) (i : Seat L) (r : ℕ) : Prop := ∃ t, w.Started i r t
variable (F C G names) in
structure Paired (w : (Players F × Dues L) × Lasting L kem) (w' : Shadow L kem.CT × Players (leaking F) × Lasting L kem) : Prop where
  (box : w'.2.2 = w.2) (core : w'.2.1.core = w.1.1.core) (trace : w'.2.1.trace = w.1.1.trace) (logs : Twin w.1.1.log w'.2.1.log)
  (tidy : Tidy C w.1.1) (named : ∀ i, (w.1.1.core i).names = names)
  follows : Follows C G w'.1 w.1.1.core (Began w.1.1.log) w.1.2 w.2.2
theorem step_le {w w'} (h : Paired F C G names w w') {i r x} (ok : Allowed F w.1.1.log i r x) (Φ Φ' : _ → ℝ≥0∞)
    (le : ∀ (y y' : Moved E L kem.CT) (u : Trace E L × Lasting L kem), let z := w'.1.after F C names i r x y'.1
      let n := notes w.1.1.log.pub.1.pk y.1
      y'.2 = y.2 → z.1 = y.1 → notes w.1.1.log.pub.1.pk y'.1 = n → Kept (w.1.1.core i) r x y →
      Follows C G z.2 (update w.1.1.core i y.2) (Began (w.1.1.log.add (.step i r x y.1 n)))
        (noted F w.1.1.core w.1.2 (.step i r x) (some (y.1, n))) u.2.2 → Φ (y, u) ≤ Φ' (y', u)) :
    avg (run F C G i ((w.1.1.core i).step r x) (w.1.1.trace, w.2)) Φ ≤
      avg (run (leaking F) C G i ((w.1.1.core i).step r x) (w.1.1.trace, w.2)) Φ' := by
  have hi : i ∉ C := fun m => ok.1 ((h.tidy.corrupt i).2 m)
  have kept := step_kept (w.1.1.core i) r x
  have grow (e) (j a) : Began w.1.1.log j a → Began (w.1.1.log.add e) j a := fun ⟨t, u⟩ => ⟨t, started_add u⟩
  have alike (q : Law.Calls late ((w.1.1.core i).step r x) 0) (post : ∀ b, (∀ j a, Began w.1.1.log j a → b j a) →
      Trk F C i ((w.1.1.core i).step r x) w.2.2 fun y v' => let z := w'.1.after F C names i r x y.1
        z.1 = y.1 ∧ (∀ t, y.1 ≠ .inr (.stored t)) ∧ Follows C G z.2 (update w.1.1.core i y.2) b w.1.2 v') :
      avg (run F C G i ((w.1.1.core i).step r x) (w.1.1.trace, w.2)) Φ ≤
        avg (run (leaking F) C G i ((w.1.1.core i).step r x) (w.1.1.trace, w.2)) Φ' := by
    rw [run_leaking F C G i q]
    refine avg_le_avg fun y m => ?_
    obtain ⟨⟨a, b, c⟩, d⟩ := ((post _ (grow _)).leaves kept).support G y m
    refine le y.1 y.1 y.2 rfl a rfl d ?_
    rcases noted_cases F w.1.1.core w.1.2 i r x (some (y.1.1, notes w.1.1.log.pub.1.pk y.1.1)) with e | ⟨_, t, _, _, _, _, _, _, -, e, -⟩
    · rw [e]; exact c
    · exact (b t (congrArg Prod.fst (Option.some.inj e))).elim
  have tags (o : Role L) (P rid view) : Law.Calls late (o.tags r P rid .joined view : Steps E L kem.CT _) 0 :=
    free_whenever fun _ => free_call (by simp [late, Role.tagIn])
  rcases step_cases F C i (w.1.1.core i) r x with ⟨q, quiet⟩ | ⟨g, new, S, d, rfl, e⟩ | ⟨o, tid, n, u, caps, rfl, now, full, e⟩ |
    ⟨o, rid, view, share, list, l, rfl, now, e⟩
  · exact alike (calls_late q) fun b grow => ((quiet _).leaves kept).mono fun y v' u => h.follows.quiet grow u.2.runs u.1.1 u.1.2
  · refine alike ?_ fun b grow => ?_ <;> rw [e]
    · exact Law.calls_map.2 (calls_add (n := 0) (m := 0) (calls_sample _) fun _ => calls_add (n := 0) (m := 0) (free_call rfl) fun _ =>
        calls_add (n := 0) (m := 0) (free_call rfl) fun _ => calls_add (n := 0) (m := 0) (free_whenever fun _ => free_call rfl)
          fun _ => calls_pure _)
    · rw [h.tidy.seat]
      exact h.follows.greet grow hi (fun ⟨t, u⟩ => ok.2.2 rfl t u) (h.named i) g new S d
  · refine alike ?_ fun b grow => ?_ <;> rw [e]
    · exact Law.calls_map.2 (calls_add (n := 0) (m := 0) (free_call rfl) fun _ => calls_add (n := 0) (m := 0)
        (calls_each (n := 0) fun j => by cases caps j; exacts [calls_pure _, free_call rfl]) fun _ => Law.calls_map.2 (tags ..))
    · exact h.follows.join grow hi now full
  · let c := w.1.1.core i
    let head : Steps E L kem.CT (Digest × Digest) := digestOf (.handle view l) >>= fun handle =>
      keys (.keep r rid handle share (L.n o.q.new)) >>= fun _ =>
        (handle, ·) <$> digestOf (.group c.table.toPublished (L.t o.q.new) (L.n o.q.new) handle)
    let next (name : Digest) : Core E L := { c.put r .idle with
      held := some ⟨⟨o.me.party, L.t o.q.new, L.n o.q.new, c.table, name, share, 0⟩, fun _ => .idle, fun _ => none⟩ }
    have split : (w.1.1.core i).step r (.inr (.inr (.lists l)) : Command (types L kem.EK) ⊕ _) = head >>= fun y =>
        o.tags r o.q.New rid .stored y.1 >>= fun t => pure (.inr (.stored t), next y.2) := e.trans (by
      simp only [storing, head, then_map, map_twice]; rfl)
    have calm : Law.Calls busy head 0 := calls_add (n := 0) (m := 0) (free_call rfl) fun _ =>
      calls_add (n := 0) (m := 0) (free_call rfl) fun _ => Law.calls_map.2 (free_call rfl)
    have post : Trk F C i head w.2.2 fun y v => Still w.2.2 v ∧ y.1 = F.hash (.inr (.handle view l)) := fun _ _ u => ⟨u, rfl⟩
    rw [split, run_bind F C G i head, run_bind _ C G i head, run_leaking F C G i (calls_late calm), Hyb.avg_bind', Hyb.avg_bind']
    refine avg_le_avg ?_
    rintro ⟨⟨_, name⟩, tr, k, v₁⟩ m
    obtain ⟨still, rfl⟩ := post.support G _ m
    obtain ⟨v', ring, caps, sent, all⟩ := run_tags C G i (fun k => o.q.New k ∧ k ≠ o.me) (o.ref r)
      (fun k => o.tagIn rid .stored (F.hash (.inr (.handle view l))) k o.me) tr k v₁
    obtain ⟨_, _, _, live⟩ := h.tidy.live i r (by rw [now]; nofun)
    have both (e) := h.follows.store (names := names) (grow e) ⟨_, started_add live⟩ now still ring caps (c := next name) rfl sent
    simp only [run_bind, Role.tags]
    rw [all, all, PMF.pure_bind, PMF.pure_bind]
    refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
    refine le (_, next name) (_, next name) (tr, k, v') rfl (both (.corrupt i)).1 rfl
      ⟨rfl, rfl, fun _ z => update_of_ne z .., fun z => (z (update_self ..)).elim, fun _ _ => by rw [now]; nofun, rfl⟩ ?_
    simp only [noted, now]
    exact (both _).2

/-! ## One move, and the run -/
theorem move_le (x : Act F) (w w') (Φ Φ' : _ → ℝ≥0∞) (h : Paired F C G names w w')
    (le : ∀ r u u', Paired F C G names u u' → Φ (r, u) ≤ Φ' (r, u')) :
    avg (fixed G (acting F cell (keeping F C 1) x w)) Φ ≤
      avg (fixed G (Law.nest (telling F C names) (hosting (leaking F) cell (keeping (leaking F) C 1)) x w')) Φ' := by
  have same (r) : avg (PMF.pure (r, w)) Φ ≤ avg (PMF.pure (r, w')) Φ' := (avg_pure ..).trans_le ((le _ _ _ h).trans_eq (avg_pure ..).symm)
  rcases x with (z | ⟨i, r, x⟩ | i | ⟨_, x⟩) | ⟨i, t⟩
  · exact same _
  · have one : (call (Move.step (S := scheme (leaking F)) i r x)).serve (hosting (leaking F) cell (keeping (leaking F) C 1)) w'.2 =
        hosting (leaking F) cell (keeping (leaking F) C 1) (.step i r x) w'.2 := Proof.Text.bind_done _
    simp only [acting, Law.nest, telling, Proof.Text.serve_map, map_twice]
    erw [one]
    simp only [hosting, ← h.logs.allowed]
    split_ifs with ok
    · rw [map_twice, map_twice, fixed_map, fixed_map, avg_map, avg_map]
      unfold stepping
      rw [h.core, h.trace, h.box]
      refine step_le h ok _ _ fun y y' u e₁ e₂ e₃ kept follows => ?_
      simp only [comp, Option.elim, ← h.logs.pub, e₂, e₃]
      refine le _ _ _ ⟨rfl, by simp only [after, h.core, e₁], rfl, ?_, h.tidy.after ok kept _, fun j => ?_, follows⟩
      · simp only [after, ← h.logs.pub, e₃]
        exact h.logs.add ..
      · show (update w.1.1.core i y.2 j).names = _
        by_cases e : j = i
        · subst e; rw [update_self, kept.names]; exact h.named j
        · rw [update_of_ne e]; exact h.named j
    · rcases noted_cases F w.1.1.core w.1.2 i r x none with e | ⟨_, _, _, _, _, _, _, _, -, ⟨⟩, -⟩
      refine le_of_eq_of_le ?_ (same none)
      exact congrArg (fun u => avg (PMF.pure (none, (w.1.1, u), w.2)) Φ) e
  · exact same _
  · exact x.elim
  · simp only [acting]
    cases e : w.1.2 i with
    | none =>
      have held := h.follows.dues i
      rw [e] at held
      have no : ¬ w'.1.holds F i t := fun ⟨y, m, _⟩ => by rw [Option.mem_def.1 m] at held; exact held
      exact (same none).trans_eq (congrArg (fun b => avg (PMF.pure (b, w')) Φ') (if_neg no).symm)
    | some d =>
      simp only [Option.elim]
      rw [fixed_map]
      have verdict := Follows.check (F := F) (w := (w.1.1.trace, w.2)) h.follows e t
      unfold run at verdict
      rw [verdict, PMF.pure_map]
      have held := h.follows.dues i
      rw [e] at held
      have name : (w'.1.kept i).map (·.2.1) = some d.handle := by
        cases z : w'.1.kept i <;> rw [z] at held
        exacts [held.elim, congrArg some held.2.2.2.1]
      exact (same _).trans_eq (congrArg (fun b => avg (PMF.pure (if w'.1.holds F i t then b else none, w')) Φ') name.symm)
theorem last_le (f w w') (h : Paired F C G names w w') : fixed G (judged F (verdict F .opened (Apart F)) (f, w.1.1, w.2)) true ≤
    fixed G (judged (leaking F) (verdict (leaking F) .opened (Apart (leaking F))) (f, w'.2)) true := by
  simp only [judged, fixed_map, fixed_cell, verdict, Model.valid, then_map, map_done, fixed_bind, fixed_pure, PMF.map_bind, PMF.pure_map,
    bind_true, h.box, h.trace]
  refine avg_le_avg fun b _ => ?_
  simp only [sound, ← Bool.decide_and]
  exact pure_true fun v => ⟨⟨⟨v.1.1.1, h.logs.protects v.1.1.2⟩, h.logs.unsigned v.1.2.1, v.1.2.2⟩, v.2⟩
theorem run_le (p : Prog (Act F) (Act.Reply F) (Forgery (types L kem.EK))) (w w') (h : Paired F C G names w w') :
    fixed G (p.serve (acting F cell (keeping F C 1)) w >>= fun r => judged F (verdict F .opened (Apart F)) (r.1, r.2.1.1, r.2.2)) true ≤
      fixed G (p.serve (Law.nest (telling F C names) (hosting (leaking F) cell (keeping (leaking F) C 1))) w' >>= fun r =>
        judged (leaking F) (verdict (leaking F) .opened (Apart (leaking F))) (r.1, r.2.2)) true :=
  (fixed_run G (acting F cell (keeping F C 1)) (fun f w => judged F (verdict F .opened (Apart F)) (f, w.1.1, w.2)) p w).trans_le
    ((val_le_rel (Paired F C G names) last_le move_le p w w' h).trans_eq
      (fixed_run G (Law.nest (telling F C names) (hosting (leaking F) cell (keeping (leaking F) C 1)))
        (fun f w => judged (leaking F) (verdict (leaking F) .opened (Apart (leaking F))) (f, w.2)) p w').symm)
variable (F C) (A : Caller F (Forgery (types L kem.EK)))
theorem told : Game.chance (named F C 1 sound) (Last.caller F C A) ≤
    (Reshare.staged (leaking F) C .opened 1 (Apart (leaking F))).chance (teller F C A) := by
  refine (chance_comp ..).symm.trans_le ((named_chance F C _ 1 A).trans_le (le_of_le_of_eq ?_ (Out.named_chance (leaking F) C _ 1 _).symm))
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun G => ?_)
  simp only [staged, stage, opening, starting, map_then, then_assoc]
  rw [fixed_bind, fixed_bind, bind_true, bind_true]
  refine avg_le_avg fun k _ => ?_
  rw [fixed_bind, fixed_bind, bind_true, bind_true]
  refine avg_le_avg fun d _ => ?_
  let names (r : L.Place) := F.hash (.inr (roster k.1 r))
  let start : Shadow L kem.CT := ⟨fun _ _ => none, [], fun _ => none, []⟩
  have nest (y w) : (teller F C A y).serve (hosting (leaking F) cell (keeping (leaking F) C 1)) w >>=
      judged (leaking F) (verdict (leaking F) .opened (Apart (leaking F))) =
      (A y).serve (Law.nest (telling F C fun r => F.hash (.inr (roster y.1.2 r))) (hosting (leaking F) cell (keeping (leaking F) C 1)))
        (start, w) >>= fun r => judged (leaking F) (verdict (leaking F) .opened (Apart (leaking F))) (r.1, r.2.2) := by
    rw [Law.serve_serve, teller, Proof.Text.serve_map, map_then, map_then]
  rw [nest]
  refine run_le (names := names) _ _ _ ⟨rfl, rfl, rfl, ?_, tidy_begun .., fun _ => rfl,
    fun _ _ => trivial, fun _ => .rfl, fun _ _ _ => iff_of_false nofun nofun, nofun, fun _ => trivial⟩
  have zero {F : Prims E L kem.CT} {f : Event (scheme F) → ℕ} (h : ∀ i, f (.corrupt i) = 0) :
      ((C.toList.map (Event.corrupt (S := scheme F))).map f).sum = 0 := by simp [h]
  exact ⟨rfl, by funext i; simp [begun, Log.Corrupt], by funext i r t; simp [begun, Log.Started], by funext i r t; simp [begun, Log.Noted],
    (zero fun _ => rfl).trans (zero fun _ => rfl).symm, (zero fun _ => rfl).trans (zero fun _ => rfl).symm⟩
end Graupel.Reshare.Out.Late
