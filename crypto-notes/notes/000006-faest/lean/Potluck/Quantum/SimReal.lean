import Potluck.Quantum.SimBase
import Faest.Proof.RealG1BodyA
/-! Game 2 is the tree distinguisher with the real tree: the fresh values can be drawn first. -/
namespace Faest.Quantum.Sim
open Prog hiding pure bind
open Ctx
open Single (Draft Token sigOf openingOf)
variable {C : Ctx} {d : Nat} {α : Type}

theorem ev_preSign (H : Fn C.P.M) (k pk r ivpre ans) (f : Token C → Rat) :
    ((C.preSign k pk r ivpre).ev H fun p => f (tokenOf C p ans)) =
      let iv := ivV H ivpre (lblV H pk)
      f (keyedD H k pk (lblV H pk) ivpre iv ((C.leaves (C.uhV H iv) iv (C.fullKeys iv r)).map (·.map (·.2)))
        ((C.revealed (openingOf C ans)).map fun α => (C.fullKeys iv r).getD α 0) (C.g1PreOf r iv (C.uhV H iv)), ans) := by
  simp only [preSign, bind_eq, pure_eq, ev_bind, ev_pure, sev_hash, sev_uhash, sev_hashComs, ev_pairs, ev_label]
  rfl

theorem ev_treeReal (H : Fn C.P.M) (lbl δ) (f : C.TreeOut → Rat) : Prog.ev (α := C.TreeOut) H (C.treeReal (.tree lbl δ)) f =
    avg fun ivpre => avg fun r => f (C.outOfTree δ ivpre r (ivV H ivpre lbl) (C.uhV H (ivV H ivpre lbl))) := by
  simp only [treeReal, bind_eq, pure_eq, ev_bind, ev_pure, sev_hash, sev_uhash, ev_bits]
  rfl

theorem token_real (hP : ParamsOK C.P) (H : Fn C.P.M) (k pk f) : ((treeToken C k pk).lift C.treeReal).ev H f =
    (C.freshPresig k pk).ev H fun p => (C.sampleUntil (2 ^ 32)).ev H fun ans => f (tokenOf C p ans) := by
  rw [ev_treeToken (fun _ => rfl), ev_comm H H (C.freshPresig k pk)]
  refine ev_congr' fun ans => ?_
  simp only [ev_treeReal, freshPresig, bind_eq, ev_bind, ev_bits, ev_preSign, ev_treeDraft]
  rw [avg_comm]
  refine avg_congr fun r => avg_congr fun ivpre => ?_
  simp only [show ∀ δ iv uh, (C.outOfTree δ ivpre r iv uh).ivpre = ivpre from fun _ _ _ => rfl, lvV]
  generalize ivV H ivpre (lblV H pk) = iv
  generalize C.uhV H iv = uh
  generalize openingOf C ans = δ
  have hn : (C.outOfTree δ ivpre r iv uh).nodes.take (C.revealed δ).length =
      (C.revealed δ).map fun α => (C.fullKeys iv r).getD α 0 :=
    List.take_of_length_le (by simp [outOfTree])
  have h1 : C.openedComs δ (C.outOfTree δ ivpre r iv uh).coms
      (C.leaves uh iv (C.openedKeys iv δ (C.outOfTree δ ivpre r iv uh).nodes)) =
      (C.leaves uh iv (C.fullKeys iv r)).map (·.map (·.2)) :=
    openedComs_honest uh iv hP r δ hn fun i hi => vector_ofFn_getD _ _ hi
  have h2 : C.setHid (C.streams iv (C.leaves uh iv (C.openedKeys iv δ (C.outOfTree δ ivpre r iv uh).nodes))) δ
      (C.outOfTree δ ivpre r iv uh).hid = C.streams iv (C.leaves uh iv (C.fullKeys iv r)) :=
    streams_set_honest uh iv hP r δ hn fun i hi => vector_ofFn_getD _ _ hi
  rw [h1, h2]
  rfl

section
variable (pk : PK C.P) (l r : List (Session C)) (pub : C.Pub) (a : Vector C.K 7) (H : Fn C.P.M)
  (K : α × Live C → QState d → Rat)

/-- The call finishes session `j`. -/
def Visits (j : Nat) (q : C.PreQ) (s : Live C) : Prop := ∃ msg, q = .fin j msg ∧ j < s.count ∧ j ∉ s.used

theorem oracles_other (g g') {q s} (h : ¬ Visits l.length q s) :
    oracles C pk (l ++ ⟨pub, a, g⟩ :: r) q s = oracles C pk (l ++ ⟨pub, a, g'⟩ :: r) q s := by
  cases q with
  | ro q => rfl
  | sign _ _ => rfl
  | pre => simp only [oracles, ← List.getElem?_map, List.map_append, List.map_cons]
  | fin j msg =>
    simp only [oracles]
    by_cases c : j < s.count ∧ j ∉ s.used
    · have : j ≠ l.length := fun e => h ⟨msg, e ▸ rfl, e ▸ c⟩
      have e : (l ++ ⟨pub, a, g⟩ :: r)[j]? = (l ++ ⟨pub, a, g'⟩ :: r)[j]? := by grind
      rw [e]
    · simp only [ite_eq_right c]

theorem used_keeps (ss) {j} (q) {s : Live C} (h : j ∈ s.used) : All (fun x => j ∈ x.2.used) (oracles C pk ss q s) := by
  cases q with
  | ro q => exact all_bind.2 (all_of_forall (fun _ => h) _)
  | sign _ _ => exact h
  | pre => exact h
  | fin i msg =>
    simp only [oracles]
    split
    · exact h
    · exact all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => List.mem_cons_of_mem _ h) _)) _)

theorem run_used (ov) (g g') (B : QProg C.PreSig C.P.M d α) {s : Live C} (h : l.length ∈ s.used) (ψ) :
    (B.simulate (oracles C pk (l ++ ⟨pub, a, g⟩ :: r)) ov s).runK H ψ K =
      (B.simulate (oracles C pk (l ++ ⟨pub, a, g'⟩ :: r)) ov s).runK H ψ K := by
  refine runK_sim_congr (fun s t : Live C => s = t ∧ l.length ∈ s.used) (fun _ _ e => by rw [e.1]) ?_
    (fun _ _ _ _ e => by rw [e.1]) B ⟨rfl, h⟩ ψ
  rintro q s _ ⟨rfl, h⟩ F F' hF
  rw [oracles_other pk l r pub a g g' fun ⟨_, _, _, e⟩ => e h]
  exact ev_congr_on (used_keeps pk _ q h) fun x hx => hF x.1 _ _ ⟨rfl, hx⟩

theorem run_defer {X : Type} (ov) (smp : Prog C.O X) (g : X → C.Mu → _) (B : QProg C.PreSig C.P.M d α) (s : Live C) (ψ) :
    (B.simulate (oracles C pk (l ++ ⟨pub, a, fun mu => smp.bind (g · mu)⟩ :: r)) ov s).runK H ψ K =
      smp.ev H fun x => (B.simulate (oracles C pk (l ++ ⟨pub, a, g x⟩ :: r)) ov s).runK H ψ K := by
  induction B generalizing s ψ with
  | pure a => simp only [runK_sim_pure, ev_const]
  | unif n k ih => simp only [runK_sim_unif, ih, ev_avg]
  | gate U h k ih => simp only [runK_sim_gate, ih]
  | measure b k ih => simp only [runK_sim_measure, ih, ev_add]
  | qquery x put h k ih => simp only [runK_sim_qquery, ih]
  | query q k ih =>
    simp only [runK_sim_query]
    by_cases v : Visits l.length q s
    · obtain ⟨msg, rfl, c⟩ := v
      have e : ∀ y : Session C, oracles C pk (l ++ y :: r) (.fin l.length msg) s =
          (C.digest pk msg).bind fun mu => (y.fin mu).bind fun r => .pure (some (y.a, r.1),
            { s with used := l.length :: s.used, signed := (msg, r.1) :: s.signed, prog := r.2 ++ s.prog }) := fun y => by
        simp only [oracles, ite_eq_left c, show (l ++ y :: r)[l.length]? = some y by simp]
      simp only [e, ev_bind, ev_pure, digest, sev_hash]
      exact ev_congr' fun x => ev_congr' fun y => run_used pk l r pub a H K ov _ _ _ List.mem_cons_self ψ
    · simp only [ih]
      rw [ev_comm]
      exact ev_congr' fun x => by rw [oracles_other pk l r pub a _ (g x) v]
end

theorem session_true (p : C.Presig) : session C true p =
    ⟨p.pub, p.a, fun mu => (C.sampleUntil (2 ^ 32)).bind fun ans => (fixed C (tokenOf C p ans)).fin mu⟩ := by
  unfold session
  generalize 2 ^ 32 = n
  rfl

theorem play_defer (strong A pk l r p) (H : Fn C.P.M) (ψ f) : (play C strong A pk (l ++ session C true p :: r)).run H ψ f =
    (C.sampleUntil (2 ^ 32)).ev H fun ans => (play C strong A pk (l ++ fixed C (tokenOf C p ans) :: r)).run H ψ f := by
  rw [session_true]
  generalize 2 ^ 32 = n
  simp only [play, run_bind, online]
  exact run_defer pk l r p.pub p.a H _ _ _ (fun ans => (fixed C (tokenOf C p ans)).fin) _ _ ψ

theorem vec_real (hP : ParamsOK C.P) (strong A k pk) (H : Fn C.P.M) (ψ f) (n : Nat) (r) :
    ((vec (C.freshPresig k pk) n).ev H fun ps => (play C strong A pk (ps.toList.map (session C true) ++ r)).run H ψ f) =
    (vec ((treeToken C k pk).lift C.treeReal) n).ev H fun ts => (play C strong A pk (ts.toList.map (fixed C) ++ r)).run H ψ f := by
  have h1 := token_real hP H k pk
  have h2 := fun l r p => play_defer strong A pk l r p H ψ f
  generalize (treeToken C k pk).lift C.treeReal = T at h1
  generalize C.sampleUntil (S := C.O) (2 ^ 32) = smp at h1 h2
  generalize C.freshPresig k pk = P at h1
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    simp only [vec, ev_bind, ev_pure, Vector.toList_push, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append, h1, h2]
    rw [ev_comm, ev_comm H H (vec T n)]
    refine ev_congr' fun p => ?_
    rw [ev_comm, ev_comm H H (vec T n)]
    exact ev_congr' fun ans => ih _

end Sim

theorem advance_eq_treeReal {C : Ctx} (hC : C.OK) (strong : Bool) (A : C.QPreForger) (qp : Nat) :
    probQROM (gameAdvance C true strong A qp) = probQROM ((treeAdv C strong A qp).lift C.treeReal) := by
  rw [Sim.treeAdv_lift fun _ => rfl]
  refine probQROM_congr fun H => ?_
  simp only [gameAdvance, advance, Sim.run_first]
  exact Sim.ev_congr' fun kp => by
    simpa only [List.append_nil] using Sim.vec_real hC.params strong A kp.1 kp.2 H (qinit A.d) b2r qp []

end Faest.Quantum
