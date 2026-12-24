import Refine.MoulinMajorityFull.Proof.BatchEarlyLaws
import Refine.MoulinMajorityFull.Proof.KeyRunEarlySid
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Classical Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup}

theorem learns_fn_val {X : Tables} (f : Fun) (r : Risky (.inr f)) (l : Line) :
    Learns X (fun a => a = X.call f ∧ ¬ Bad X (.inr f)) (query (.fn f)) l := by
  intro hg v l' he
  have e : exec X (query (.fn f) : Prg _).run l = (.ok (.ok (X.call f)), l) := rfl
  rw [e] at he
  have hv : X.call f = v := Except.ok.inj (Exit.ok.inj (Prod.mk.inj he).1)
  exact ⟨hv.symm, hg _ List.mem_cons_self r⟩

theorem learns_audit_if {X : Tables} (c : Prop) [Decidable c] (parts : List Bytes) (l : Line) :
    Learns X (fun a => c → a = X.call (.g (label "audit") (encode parts)) ∧ ¬ Bad X (.inr (.g (label "audit") (encode parts))))
      (if c then gAt "audit" parts else pure 0) l := by
  split_ifs with hc
  · exact (learns_fn_val _ (by dsimp only [Risky]; decide) l).mono fun a h _ => h
  · exact learns_pure fun h => (hc h).elim

theorem learns_audit_lift {X : Tables} (c : Prop) [Decidable c] (parts : List Bytes) (s : Here G) (l : Line) :
    Learns X (fun w : MoulinMajority.Stream × Here G => c → w.1 = X.call (.g (label "audit") (encode parts)) ∧
      ¬ Bad X (.inr (.g (label "audit") (encode parts))))
      ((if c then gAt "audit" parts else pure 0) >>= fun a => pure (a, s)) l :=
  (learns_audit_if c parts l).bind fun _ _ h => learns_pure h

theorem served_of_audit' {X : Tables} {y : Bytes} {T K : ℕ} (h1 : 1 ≤ T) (hT : T ≤ 32) (hK : K ≤ 32)
    (h : ¬ Bad X (.inr (.g (label "audit") y))) : Audit.Served (X.call (.g (label "audit") y)) K (T + K) 0 := by
  have hne : label "audit" ≠ label "tie" := by decide
  have hc : X.call (.g (label "audit") y) = X.fn (.g (label "audit") y) := by simp [Tables.call, hne]
  rw [hc]
  by_contra hs
  exact h ⟨hne, .inr (.inr (.inr ⟨rfl, T, K, h1, hT, hK, hs⟩))⟩
theorem served_of_audit {X : Tables} {y : Bytes} {K : ℕ} (hK : K ≤ 32) (h : ¬ Bad X (.inr (.g (label "audit") y))) :
    Audit.Served (X.call (.g (label "audit") y)) K (2 * K) 0 := by
  rcases Nat.eq_zero_or_pos K with h0 | h0
  · subst h0; trivial
  · rw [two_mul]; exact served_of_audit' h0 hK hK h

def auditStream (X : Tables) (rid word : Bytes) : MoulinMajority.Stream := X.call (.g (label "audit") (encode [rid, word]))

def AuditAt (X : Tables) (t : MoulinMajority.Task G) (rid : Bytes) (y : Landing G) : Prop :=
  ¬ Bad X (.inr (.g (label "audit") (encode [rid, y.x.word]))) ∧
    y.r.audited = (audited (auditStream X rid y.x.word) t.audits (List.range t.candidates) 0).1 ∧
    y.r.rows = rowsOf (auditStream X rid y.x.word) t

set_option maxHeartbeats 800000 in
theorem learns_takeHead_audit {X : Tables} (common private' : Bytes) (S : Here G) (l : Line) :
    Learns X (fun v => S.l.n = 2 → S.l.task.attempts ≠ 0 → AuditAt X S.l.task v.2.l.sid v.1)
      ((Here.takeHead common private').run S) l := by
  unfold Here.takeHead
  simp only [StateT.run_bind, StateT.run_get, pure_bind, lift]
  repeat' first
    | exact learns_halt _ _
    | (refine (learns_audit_lift _ _ _ _).bind fun a _ ha => ?_)
    | (exact learns_pure fun hn ht => by
        obtain ⟨e, hb⟩ := ha ⟨hn, ht⟩
        rw [e]
        exact ⟨hb, rfl, rfl⟩)
    | refine (learns_of (P := fun _ => True) fun _ => trivial).bind fun _ _ _ => ?_
    | split

theorem head3_audit {X : Tables} (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) (H : Here G)
    (hn : H.l.n = 2) (ht : H.l.task.attempts ≠ 0) (l : Line) :
    Learns X (fun v => ∀ y, v.1 = .done y → AuditAt X H.l.task v.2.l.sid y)
      ((Here.sendHead b echo lists spread step).run H) l := by
  unfold Here.sendHead
  simp only [StateT.run_bind, StateT.run_get, pure_bind, lift, StateT.run_lift, StateT.run_set]
  refine (learns_of (P := fun _ => True) fun _ => trivial).bind fun _ _ _ => ?_
  split
  · exact learns_pure fun y h => nomatch h
  · simp only [StateT.run_bind, StateT.run_lift]
    refine (learns_lift_state _ _ _).bind fun got _ hg => ?_
    split
    · exact learns_ended _ _ _
    · rw [StateT.run_map, map_eq_pure_bind]
      refine (learns_takeHead_audit _ _ _ _).bind fun w _ hw => learns_pure fun y hy => ?_
      simp only at hy
      cases hy
      rw [hg] at hw
      exact hw hn ht
end Refine.MoulinMajorityFull.Batch
