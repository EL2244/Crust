import Sylvanite.Spec.Code.Pw.Session
import Sylvanite.Proof.Impl.Pw.Strings
import Sylvanite.Proof.Impl.Pw.Exec
import Sylvanite.Gen.Pw.Session
/-! The client's side of an evaluation. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw
attribute [-simp] ExceptT.run_bind ExceptT.run_map ExceptT.run_pure ExceptT.run_throw ExceptT.run_lift
variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK α β : Type} {I : host.Host η K St SK} (H : HostSpec I)

@[step] theorem clone_spec (v : Buf) : alloc.vec.CloneVec.clone core.clone.CloneU8 v ⦃ w => w = v ⦄ := by
  unfold alloc.vec.CloneVec.clone
  obtain ⟨s', e, rfl⟩ := WP.spec_imp_exists
    (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := v.slice) (fun _ _ => rfl))
  simp [e]

theorem enrolment_spec (h : η) (kref : Str) : H.Gives (session.enrolment I h kref)
    (enrolment H.shape (sV kref)) (·.val) fun n => n.val ≤ 2 := by
  obtain ⟨o, ho, h1, -⟩ := WP.spec_imp_exists (H.shapes h kref)
  unfold HostSpec.Gives session.enrolment enrolment
  rw [ho, ← h1]
  rcases o with _ | s
  · simp [errV]
  · cases hv : s.verifiable <;> simp [shapeV, hv]

@[step] theorem claim_spec (l : alloc.vec.Vec (Option (session.Pending St))) (i : Usize) (hi : i.val < l.length) :
    session.claim l i ⦃ o l' => o = l.val[i.val]! ∧ l'.val = l.val.set i.val none ⦄ := by
  unfold session.claim
  step as ⟨o, back, h1, h2⟩
  simp [h1, h2, hi]

theorem exec_ask (a : ∀ q : Call K St SK, η → q.Ans × η) (sh k t x h) {r : Option (Bytes × St)} {h'}
    (e : (r, h') = a (.oprf (.blind k.2 t x)) h) : exec a (ask sh k t x).run h = some (match (generalizing := false) sh k.1, r with
      | none, _ => (.error .unknownKey, h)
      | some _, none => (.error .oprf, h')
      | some s, some o => (if o.1.length < 2 ^ 32 then .ok (put32 o.1, o.2, s.resp) else .error .oprf, h')) := by
  unfold ask
  rcases sh k.1 with _ | s
  · rfl
  · rw [exec_run_bind, exec_need]
    simp only [Option.elim, Option.bind_some]
    rw [exec_run_bind]
    erw [exec_call, ← e]
    rcases r with _ | o
    · rfl
    · simp; split <;> rfl

theorem ask_spec (h : η) (k) (t x : Str) (o : Buf) (ho : o.length < 2 ^ 24) :
    session.ask I h k t x o ⦃ r h' o' => ∃ e, exec H.ans (ask H.shape (namedV k) (sV t) (sV x)).run h = some (e, h') ∧
      resV pendingV r = some (e.map Prod.snd) ∧ ∀ a, e = .ok a → bV o' = bV o ++ a.1 ∧
        o'.length < o.length + 2 ^ 20 + 4 ∧ a.2.2 < 2 ^ 20 ⦄ := by
  obtain ⟨s, hs, h1, h2⟩ := WP.spec_imp_exists (H.shapes h k.kref.deref)
  obtain ⟨⟨b, h'⟩, hb, h3, h4⟩ := WP.spec_imp_exists (H.blind h k.key t x)
  unfold session.ask
  simp only [sV, deref_val] at h1
  rw [exec_ask H.ans _ (namedV k) _ _ _ h3]
  simp only [hs, namedV, bV, ← h1]
  rcases s with _ | s
  · simp [errV]
  · rcases b with _ | ⟨q, st⟩
    · simp [hb, errV, sylvanite_ct.public_slice]
    · have := h4 _ rfl
      have := h2 _ rfl
      simp only [bind_tc_ok, uncurry_apply_pair, need_some, branch_ok, hb, sylvanite_ct.public_slice]
      step with put32_spec o q.deref (by simp at *; omega) as ⟨o1, e1, e2⟩
      have hq : q.val.length < 4294967296 := by scalar_tac
      simp only [Option.map_some, Prod.map, bV, bytesV_len, show (2 : ℕ) ^ 32 = 4294967296 from rfl, hq, if_true]
      simp [pendingV, shapeV] at *
      exact ⟨by simpa [sV] using e1, by omega, by omega⟩

theorem ask_into_spec (h : η) (k) (t x : Str) (o : Buf) (all) (ho : o.length < 2 ^ 24) (hl : all.length < 8) :
    session.ask_into I h k t x o all ⦃ r h' o' all' => ∃ e,
      exec H.ans (ask H.shape (namedV k) (sV t) (sV x)).run h = some (e, h') ∧
      resV id r = some (e.map fun _ => ()) ∧ ∀ a, e = .ok a → bV o' = bV o ++ a.1 ∧
        o'.length < o.length + 2 ^ 20 + 4 ∧ ∃ p, pendingV p = a.2 ∧ p.len.val < 2 ^ 20 ∧ all'.val = all.val ++ [some p] ⦄ := by
  obtain ⟨⟨r, h', o'⟩, hr, e, h1, h2, h3⟩ := WP.spec_imp_exists (ask_spec H h k t x o ho)
  unfold session.ask_into
  rw [hr]
  rcases r with p | er
  · simp only [bind_tc_ok, uncurry_apply_pair, branch_ok]
    step as ⟨a1, ha⟩
    rcases e with _ | a <;> simp  at h2
    obtain ⟨h4, h5, h6⟩ := h3 a rfl
    exact ⟨_, h1, rfl, by rintro _ ⟨⟩; exact ⟨h4, h5, p, h2, by rw [← h2] at h6; exact h6, ha⟩⟩
  · obtain ⟨e', h4, h5⟩ := resV_err_eq h2
    rcases e with _ | a <;> simp  at h5
    simp [h1, h4, h5]

theorem sessionsV_snoc (l : List (Option (session.Pending St))) (p) :
    sessionsV (l ++ [some p]) = sessionsV l ++ [pendingV p] := by simp [sessionsV, List.reduceOption_append]

theorem ask_n_spec (h : η) (k) (t x : Str) (n : Usize) (o : Buf) (ho : o.length < 2 ^ 23) (hn : n.val ≤ 2) :
    session.ask_n I h k t x n o ⦃ r h' o' => ∃ e, exec H.ans
      ((List.replicate n.val ()).mapM fun _ => ask H.shape (namedV k) (sV t) (sV x)).run h = some (e, h') ∧
      resV (fun l => sessionsV l.val) r = some (e.map (·.map Prod.snd)) ∧
      (∀ a, e = .ok a → bV o' = bV o ++ (a.map Prod.fst).flatten ∧ o'.length < o.length + 2 ^ 22) ∧
      ∀ l, r = .Ok l → Fresh l.val ⦄ := by
  let P (m : ℕ) := (List.replicate m ()).mapM fun _ => ask (St := St) (SK := SK) H.shape (namedV k) (sV t) (sV x)
  have hP (m h) : exec H.ans (P (m + 1)).run h = (exec H.ans (ask H.shape (namedV k) (sV t) (sV x)).run h).bind
      fun r => match r.1 with
        | .ok a => (exec H.ans (P m).run r.2).map (Prod.map (Except.map (a :: ·)) id)
        | .error e => some (.error e, r.2) := by
    simp only [P, List.replicate_succ, List.mapM_cons, exec_run_bind, bind_pure_comp, exec_run_map]
    congr 1; funext ⟨r, _⟩; cases r <;> rfl
  unfold session.ask_n session.ask_n_loop
  refine WP.spec_bind (Pₘ := fun (h', o', all, st) => ∃ e, exec H.ans (P n.val).run h = some (e, h') ∧
    resV (fun _ => sessionsV all.val) st = some (e.map (·.map Prod.snd)) ∧
      (∀ a, e = .ok a → bV o' = bV o ++ (a.map Prod.fst).flatten ∧ o'.length < o.length + 2 ^ 22 ∧ Fresh all.val)) ?_ ?_
  · apply loop.spec_decr_nat (fun p => n.val - p.2.2.2.2.val)
      (fun (h', o', all, st, i) => i.val ≤ n.val ∧ match st with
        | .Ok _ => all.length = i.val ∧ o'.length ≤ o.length + i.val * (2 ^ 20 + 4) ∧ Fresh all.val ∧
          ∃ acc, bV o' = bV o ++ (acc.map Prod.fst).flatten ∧ sessionsV all.val = acc.map Prod.snd ∧
            exec H.ans (P n.val).run h =
              (exec H.ans (P (n.val - i.val)).run h').map (Prod.map (Except.map (acc ++ ·)) id)
        | .Err er => ∃ e, errV er = some e ∧ exec H.ans (P n.val).run h = some (.error e, h'))
    · rintro ⟨h', o', all, st, i⟩ ⟨hi, inv⟩
      unfold session.ask_n_loop.body
      rcases st with _ | er
      · obtain ⟨h1, h2, h3, acc, h4, h5, h6⟩ := inv
        simp only [is_ok_ok, bind_tc_ok, if_true]
        split
        · have hlt : i.val < n.val := by scalar_tac
          obtain ⟨⟨r, h'', o'', all'⟩, hr, e, g1, g2, g3⟩ :=
            WP.spec_imp_exists (ask_into_spec H h' k t x o' all (by nlinarith) (by omega))
          simp only [hr, bind_tc_ok, uncurry_apply_pair]
          step as ⟨j, hj⟩
          rw [show n.val - i.val = n.val - j.val + 1 by omega, hP, g1] at h6
          refine ⟨by omega, ?_, by omega⟩
          rcases r with _ | er
          · rcases e with _ | a <;> simp  at g2
            obtain ⟨g4, g5, p, g6, g7, g8⟩ := g3 a rfl
            refine ⟨by simp [g8, hj, ← h1], by rw [hj]; nlinarith, ⟨by simp [g8] at h1 ⊢; omega, ?_⟩, acc ++ [a],
              by simp [g4, h4], by rw [g8, sessionsV_snoc, h5, g6]; simp, ?_⟩
            · rw [g8]; intro y hy
              rcases List.mem_append.1 hy with hy | hy
              · exact h3.2 y hy
              · exact ⟨p, by simpa using hy, g7⟩
            · rw [h6]; simp only [Option.bind_some, Option.map_map]
              congr 1; funext ⟨r, _⟩; cases r <;> simp 
          · obtain ⟨e', g4, g5⟩ := resV_err_eq g2
            rcases e with _ | a <;> simp  at g5
            exact ⟨e', g4, by simp [h6, g5]⟩
        · have : n.val - i.val = 0 := by scalar_tac
          rw [this] at h6
          simp only [WP.spec_ok]
          refine ⟨.ok acc, by simp [h6, P], by simp [h5], ?_⟩
          rintro _ ⟨⟩
          exact ⟨h4, by nlinarith, h3⟩
      · obtain ⟨e, h1, h2⟩ := inv
        simp [h1, h2]
    · exact ⟨by simp, by simp, by simp, ⟨by simp, by simp⟩, [], by simp, by simp [sessionsV], by
        simp only [show (0#usize).val = 0 from rfl, Nat.sub_zero, List.nil_append]
        rcases exec H.ans (P n.val).run h with _ | ⟨_ | _, _⟩ <;> rfl⟩
  · rintro ⟨h', o', all, st⟩ ⟨e, h1, h2, h3⟩
    rcases st with _ | er
    · rcases e with _ | a <;> simp  at h2
      simp only [branch_ok, bind_tc_ok, uncurry_apply_pair, WP.spec_ok, WP.uncurry'_pair]
      exact ⟨_, h1, by simp [h2], by rintro _ ⟨⟩; exact ⟨(h3 a rfl).1, (h3 a rfl).2.1⟩,
        by rintro _ ⟨⟩; exact (h3 a rfl).2.2⟩
    · obtain ⟨e', h4, h5⟩ := resV_err_eq h2
      rcases e with _ | a <;> simp  at h5
      simp only [branch_err, residual_err, bind_tc_ok, uncurry_apply_pair, WP.spec_ok, WP.uncurry'_pair]
      exact ⟨_, h1, by simp [h4, h5], by simp, by simp⟩

theorem exec_finalize_cons (a : ∀ q : Call K St SK, η → q.Ans × η) (st n ps) (b : Bytes) (h) {r : Option Bytes} {h'}
    (e : (r, h') = a (.oprf (.finalize st (b.take n))) h) : exec a (finalize ((st, n) :: ps) b).run h =
      if n ≤ b.length then r.elim (some (.error .badServer, h')) fun y =>
        (exec a (finalize ps (b.drop n)).run h').map (Prod.map (Except.map (Prod.map (y :: ·) id)) id)
      else some (.error .badServer, h) := by
  rw [finalize, exec_run_bind, exec_check]
  by_cases hn : n ≤ b.length
  · simp only [hn, decide_true, if_true, Option.bind_some]
    rw [exec_run_bind]
    erw [exec_call, ← e]
    cases r
    · rfl
    · simp only [Option.bind_some, exec_run_bind, exec_need, Option.elim]
      rcases exec a (finalize ps (b.drop n)).run h' with _ | ⟨_ | _, _⟩ <;> rfl
  · simp [hn]

theorem finalize_spec (h : η) (l) (b : Str) (hl : Fresh l.val) :
    H.Does (session.finalize I h l b) h (finalize (sessionsV l.val) (sV b))
      (fun o => (bsV o.1.val, (sV b).drop o.2.val))
      fun o => o.2.val ≤ b.length ∧ o.1.length = l.length ∧ ∀ y ∈ o.1.val, Small y.val := by
  unfold HostSpec.Does session.finalize session.finalize_loop
  refine WP.spec_bind (Pₘ := fun (h', out, k, st) => ∃ e,
    exec H.ans (finalize (sessionsV l.val) (sV b)).run h = some (e, h') ∧
    resV (fun _ => (bsV out.val, (sV b).drop k.val)) st = some e ∧
      (st = .Ok () → k.val ≤ b.length ∧ out.length = l.length ∧ ∀ y ∈ out.val, Small y.val)) ?_ ?_
  · apply loop.spec_decr_nat (fun p => l.length - p.2.2.2.2.2.val)
      (fun (h', l', out, k, st, i) => i.val ≤ l.length ∧ match st with
        | .Ok _ => l'.length = l.length ∧ l'.val.drop i.val = l.val.drop i.val ∧ k.val ≤ b.length ∧
          out.length = i.val ∧ (∀ y ∈ out.val, Small y.val) ∧
          exec H.ans (finalize (sessionsV l.val) (sV b)).run h =
            (exec H.ans (finalize (sessionsV (l.val.drop i.val)) ((sV b).drop k.val)).run h').map
              (Prod.map (Except.map (Prod.map (bsV out.val ++ ·) id)) id)
        | .Err er => ∃ e, errV er = some e ∧
          exec H.ans (finalize (sessionsV l.val) (sV b)).run h = some (.error e, h'))
    · rintro ⟨h', l', out, k, st, i⟩ ⟨hi, inv⟩
      unfold session.finalize_loop.body
      rcases st with _ | er
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := inv
        simp only [is_ok_ok, bind_tc_ok, if_true]
        split
        · have hlt : i.val < l.val.length := by scalar_tac
          have hlt' : i.val < l'.val.length := by scalar_tac
          obtain ⟨p, hp, hlen⟩ := hl.2 _ (List.getElem_mem hlt)
          have e1 : l'.val[i.val]! = some p := by
            have := congrArg (·[0]?) h2
            simp only [List.getElem?_drop, Nat.add_zero] at this
            simp [List.getElem!_eq_getElem?_getD, this, hlt, hp]
          have e2 : sessionsV (l.val.drop i.val) = (p.state, p.len.val) :: sessionsV (l.val.drop (i.val + 1)) := by
            rw [List.drop_eq_getElem_cons hlt, hp]; rfl
          step as ⟨o, l1, ho, hl1⟩
          rw [ho, e1]
          have := hl.1
          unfold session.one
          simp only [need_some, bind_tc_ok, branch_ok, bind_assoc]
          step as ⟨m, hm⟩
          by_cases hc : p.len ≤ m
          · simp only [hc, decide_true, check_true, bind_tc_ok, branch_ok, bind_assoc]
            step as ⟨k1, hk1⟩
            step as ⟨s, hs, hs'⟩
            obtain ⟨⟨r, h''⟩, hr, g1, g2⟩ := WP.spec_imp_exists (H.finalize h' p.state s)
            have e3 : sV s = ((sV b).drop k.val).take p.len.val := by
              simp [sV, hs, List.slice, bytesV_take, bytesV_drop, hk1]
            rw [e3] at g1
            rw [e2, exec_finalize_cons _ _ _ _ _ _ g1, if_pos (by simp; scalar_tac)] at h6
            simp only [hr, bind_tc_ok, uncurry_apply_pair]
            rcases r with _ | y
            · simp only [need_none, bind_tc_ok, branch_err, residual_err, uncurry_apply_pair]
              step as ⟨j, hj⟩
              exact ⟨by scalar_tac, ⟨_, rfl, by simpa using h6⟩, by scalar_tac⟩
            · simp only [need_some, bind_tc_ok, branch_ok, bind_assoc]
              step as ⟨out1, ho1⟩
              step as ⟨j, hj⟩
              refine ⟨by scalar_tac, by simp [hl1, h1], ?_, by scalar_tac, by simp [ho1, hj, ← h4], ?_, ?_, by scalar_tac⟩
              · rw [hl1, hj, List.drop_set_of_lt (by scalar_tac), ← List.drop_drop, ← List.drop_drop, h2]
              · rw [ho1]; intro z hz
                rcases List.mem_append.1 hz with hz | hz
                · exact h5 z hz
                · rw [List.mem_singleton.1 hz]; exact g2 y rfl
              · rw [h6, hj, hk1, ho1]
                simp only [Option.map_some, Option.elim_some, Option.map_map, List.drop_drop]
                congr 1; funext ⟨r, _⟩; cases r <;> simp [Prod.map]
          · simp only [hc, decide_false, check_false, bind_tc_ok, branch_err, residual_err, uncurry_apply_pair]
            step as ⟨j, hj⟩
            rw [e2, exec_finalize_cons _ _ _ _ _ _ rfl, if_neg (by simp; scalar_tac)] at h6
            exact ⟨by scalar_tac, ⟨_, rfl, by simpa using h6⟩, by scalar_tac⟩
        · have : i.val = l.val.length := by scalar_tac
          simp only [WP.spec_ok]
          exact ⟨_, by simpa [this, sessionsV, finalize] using h6, rfl, fun _ => ⟨h3, by scalar_tac, h5⟩⟩
      · obtain ⟨e, h1, h2⟩ := inv
        simp [h1, h2]
    · refine ⟨by simp, rfl, rfl, by simp, by simp, by simp, ?_⟩
      simp only [show (0#usize).val = 0 from rfl, List.drop_zero]
      rcases exec H.ans (finalize (sessionsV l.val) (sV b)).run h with _ | ⟨_ | _, _⟩ <;> rfl
  · rintro ⟨h', out, k, st⟩ ⟨e, h1, h2, h3⟩
    rcases st with _ | er
    · simp only [branch_ok, bind_tc_ok, uncurry_apply_pair, WP.spec_ok, WP.uncurry'_pair]
      exact ⟨⟨e, h2, h1⟩, by rintro _ ⟨⟩; exact h3 rfl⟩
    · simp only [branch_err, residual_err, bind_tc_ok, uncurry_apply_pair, WP.spec_ok, WP.uncurry'_pair]
      exact ⟨⟨e, h2, h1⟩, by simp⟩

theorem all_same_spec (ys : Slice Buf) (h0 : 0 < ys.val.length) :
    session.all_same ys ⦃ r => r = decide (∀ y ∈ bsV ys.val, y = bV ys.val[0]) ⦄ := by
  unfold session.all_same session.all_same_loop
  apply loop.spec_decr_nat (fun p => ys.length - p.2.val + if p.1 then 1 else 0)
    (fun (k, i) => i.val ≤ ys.length ∧ (k = true ↔ ∀ y ∈ ys.val.take i.val, bV y = bV ys.val[0]))
  · rintro ⟨k, i⟩ ⟨hi, inv⟩
    unfold session.all_same_loop.body
    cases k
    · simp only [Bool.false_eq_true, if_false, WP.spec_ok, false_iff] at inv ⊢
      symm; rw [decide_eq_false_iff_not]
      exact fun h => inv fun y hy => h _ (List.mem_map_of_mem (List.mem_of_mem_take hy))
    · simp only [if_true, true_iff] at inv ⊢
      split
      · have hlt : i.val < ys.val.length := by scalar_tac
        step as ⟨v, hv⟩
        step as ⟨w, hw⟩
        step as ⟨k, hk⟩
        step as ⟨j, hj⟩
        refine ⟨by scalar_tac, ?_, by split <;> scalar_tac⟩
        rw [hj, List.take_succ_eq_append_getElem hlt, hk]
        simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
        simp [hv, hw, sV]
        exact fun _ => inv
      · have : i.val = ys.val.length := by scalar_tac
        simp only [WP.spec_ok]
        symm; rw [decide_eq_true_iff]
        simpa [this] using inv
  · simp

theorem agree_spec (h : η) (l) (b : Str) (hl : Fresh l.val) :
    H.Does (session.agree I h l b) h (agree (sessionsV l.val) (sV b)) bV (Small ·.val) := by
  obtain ⟨⟨r, h'⟩, hr, ⟨e, h1, h2⟩, h3⟩ := WP.spec_imp_exists (finalize_spec H h l b hl)
  unfold HostSpec.Does session.agree agree
  rw [hr, exec_run_bind, h2]
  rcases r with ⟨ys, k⟩ | er
  · cases h1
    obtain ⟨h4, -, h5⟩ := h3 _ rfl
    simp only [bind_tc_ok, uncurry_apply_pair, branch_ok]
    rcases hy : ys.val with _ | ⟨y, t⟩
    · have : ¬ ys.len > 0#usize := by scalar_tac
      simp [this, errV]
    · have : ys.len > 0#usize := by scalar_tac
      simp only [this, decide_true, check_true, bind_tc_ok, branch_ok]
      by_cases hk : k = b.len
      · simp only [hk, if_true]
        step with all_same_spec ys.deref (by simp [hy]) as ⟨c, hc⟩
        simp only [deref_val, hy, List.getElem_cons_zero] at hc
        cases c
        · have hc := of_decide_eq_false hc.symm
          have : ¬ ∀ a ∈ t, bV a = bV y := by simpa using hc
          simp [errV, this]
        · have hc := of_decide_eq_true hc.symm
          simp only [check_true, bind_tc_ok, branch_ok]
          step as ⟨v, hv⟩
          step as ⟨w, hw⟩
          have : w = y := by simp [hw, hv, hy]
          subst this
          simp at hc
          simpa [hy, eq_true hc] using h5 w (by simp [hy])
      · have : ¬ b.val.length ≤ k.val := by scalar_tac
        simp [hk, errV, this]
  · obtain ⟨e', h4, rfl⟩ := resV_err_eq h1
    simp [h4]

end Sylvanite.Impl.Pw
