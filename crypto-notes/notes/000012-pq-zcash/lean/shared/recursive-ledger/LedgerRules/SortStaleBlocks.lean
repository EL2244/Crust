import LedgerRules.SortManyStamps
import LedgerRules.ExactTwins
/-! Stale blocks on the sorting form. inWild, inWildD (so inFree, inLed, inPend, and the active and pending theorems of the sorting form) admit
    exact twins of honest blocks of honest packs and empty siblings of anyone (twinOk, apart). -/
namespace LedgerRules.Sort
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.AllowedLeakage LedgerRules.Priv.DeliverySim LedgerRules.Priv.DeliverySim.Mine
/-- blocks on parents of one class with the same change notes (plan and fee) carry them at the same indices, as often -/
def sameIdx (s : CoreLeakView.S) : Prop := s.t.nodes.tail.Pairwise fun a b => a.sig.1 = b.sig.1 →
  sameSet (a.fs.map fun f => .cm f.chg.id) (b.fs.map fun f => .cm f.chg.id) = true →
  (a.fs.map fun f => (f.e, Nm.cm f.chg.id)).Perm (b.fs.map fun f => (f.e, .cm f.chg.id))
def Sg (s : CoreLeakView.S) : Prop := (∀ u, (s.t.pack u).1.own = []) ∧ s.t.nodes ≠ [] ∧ ∀ n ∈ s.t.nodes.tail, n.sig.2.2 = [nmL (n.fs.map (·, 0))].filter (· != [])
theorem Sg.step {g s e} (h : Sg s) (p : pasv [e] = true) (o : lone [e] = true) : Sg (CoreLeakView.lowerEv g s e) := by
  have kp : ∀ {u : CoreLeakView.S}, u.t.packs = s.t.packs → u.t.nodes = s.t.nodes → Sg u := fun a b => by unfold Sg Tab.pack; rw [a, b]; exact h
  have ad : ∀ l r n z x k, Sg (CoreLeakView.put (CoreLeakView.addPack s l r [] n) z x k) := fun l r n z x k => ⟨fun u => by
    have := h.1 u; show ((CoreLeakView.addPack s l r [] n).t.pack u).1.own = []
    simp only [CoreLeakView.addPack, Tab.pack, Priv.DeliverySim.get_snoc] at this ⊢; split; rfl; exact this, h.2⟩
  cases e with
  | prove => exact ad ..
  | agg => obtain ⟨_, q⟩ := low_agg (g := g) h.1 ..; rw [q]; exact ad ..
  | absorb _ _ _ b => cases b; cases p; exact ad ..
  | offer | deliver => cases p
  | credit => simp only [CoreLeakView.lowerEv]; split <;> exact kp rfl rfl
  | block b t ep vs fm hon ok =>
    cases hon; cases p
    obtain ⟨_, _, _, _, q, rfl, _⟩ := low_block (g := g) h.1 b t ep vs fm ok
    rw [q]; cases ok; exact kp rfl rfl
    refine ⟨h.1, by show _ ++ _ ≠ []; simp, fun n m => ?_⟩
    rcases List.mem_append.1 (List.tail_append_of_ne_nil h.2.1 ▸ m :) with m | m
    · exact h.2.2 n m
    · cases List.mem_singleton.1 m
      rcases vs with _ | ⟨u, _ | _⟩
      · rfl
      · simp [nmL, Function.comp_def]
      · simp [lone] at o
  | _ => exact kp (still_fr rfl).2.1 (still_fr rfl).1.1
/-- At one stamp an honest block, twins fail to be exact only if they carry a payment at another index.
    Empty siblings, one stamp twice and two strangers' merges of the same payments pass. -/
theorem noTwin_one (g x) (p : pasv x = true) (o : lone x = true) : noTwin (CoreLeakView.run g x) = true ↔ sameIdx (CoreLeakView.run g x) := by
  have : ∀ (y : List Ev) s, (∀ e ∈ y, e ∈ x) → Sg s → Sg (y.foldl (CoreLeakView.lowerEv g) s) := fun y => by
    induction y with
    | nil => exact fun _ _ => id
    | cons e _ ih => exact fun s m h => ih _ (fun e q => m e (.tail _ q)) (h.step
        (List.all_eq_true.2 (List.forall_mem_singleton.2 (List.all_eq_true.1 p e (m e (.head _)))))
        (List.all_eq_true.2 (List.forall_mem_singleton.2 (List.all_eq_true.1 o e (m e (.head _))))))
  have h := (this x {} (fun _ => id) ⟨fun u => by cases u <;> rfl, nofun, nofun⟩).2.2
  refine decide_eq_true_iff.trans (List.Pairwise.iff_of_mem fun {a b} u v => imp_congr_right fun _ => imp_congr_right fun _ => ?_)
  rw [h a u, h b v]
  have k : ∀ l : List Form, (l.map fun f => (f.e, Nm.cm f.chg.id)) = hds (nmL (l.map (·, 0))) := fun l => by rw [hds_nmL, List.map_map]; rfl
  have z : ∀ f (l : List Form), [nmL ((f :: l).map (·, 0))].filter (· != []) = [nmL ((f :: l).map (·, 0))] := fun _ _ => rfl
  cases a.fs <;> cases b.fs
  · exact ⟨fun _ => .nil, fun _ => rfl⟩
  · exact ⟨nofun, fun q => nomatch q.nil_eq⟩
  · exact ⟨nofun, fun q => nomatch q.eq_nil⟩
  · rw [k, k, z, z]; simp only [exact, List.length_singleton, decide_true, Bool.true_and, List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil,
      Bool.and_true, List.isPerm_iff]
variable {P : Par} {two : Bool} (d : Dials P two) (R : Nat) [Lives P two R] (mde : Mode)
include d
/-- The pool form (pend on or off): passive's class, exact twins in; a pack that is lifted holds no payment on two anchors (onces) -/
theorem pool (dc) : let g := dialOf P two R; let D := designS P two R
    All D mde (inPool g) (leakK g) ∧ All D mde (fun x => inPool g x && Priv.TallyMatch.corBase g dc x) (Priv.TallyMatch.leakC g dc) ∧
    All D mde (fun x => inPool g x && Priv.TallyMatch.corBase g dc x && Priv.TallyMatch.plain0 g dc x) (leakBaseAnd .ancBlock dc) :=
  have h := pool_K R d.ok d.vt d.lag d.win mde dc; ⟨all d R mde h.1, all d R mde h.2.1, all d R mde h.2.2⟩
end LedgerRules.Sort
#print axioms LedgerRules.Sort.noTwin_one
#print axioms LedgerRules.Sort.pool
#print axioms LedgerRules.Sort.active
#print axioms LedgerRules.Sort.pending
