import Signer.JoinFacts
import Quant.RunOut
import Signer.BackClash
import Orc.PointTools
/-! A win is a win on μ, or the verifier runs out, or two messages have one μ. -/
namespace MlDsa.Signer.Join
open Skel Skel.Q Skel.Dist Classical Spec
open Problems (Y bytesOf)
open Cover (Rets)

def pkAt (r : Forgery × World) : Bytes := (r.2.keys.getD r.1.1 ([], [])).1
def tested (r : Forgery × World) : Option (Bytes × Bytes × Bytes) := some (pkAt r, r.1.2.1.nat, r.1.2.2.nat)
/-- The first of the points l, other than x, with the value y. -/
noncomputable def twin (x : XQ) (y : Y) : List XQ → Orc (XQ × XQ)
  | [] => .ret (x, x)
  | z :: l => .ask z fun y' => if z ≠ x ∧ y' = y then .ret (x, z) else twin x y l
/-- The input for μ of the forgery, and one of a signing call with the same value. -/
noncomputable def twins (r : Forgery × World) : Orc (XQ × XQ) := .ask (hpt (pkAt r)) fun tr =>
  .ask (hpt (bytesOf tr ++ r.1.2.1.nat)) fun μ => twin (hpt (bytesOf tr ++ r.1.2.1.nat)) μ (r.2.log.map fun e => hpt (bytesOf tr ++ e.2.2.1))
theorem ask_one {α : Type} {p : XQ} {k : Y → Orc α} {n : Nat} (h : ∀ y, (k y).Budget (fun _ => 1) n) :
    (Prog.ask p k).Budget (fun _ => 1) (n + 1) := ⟨Nat.le_add_left 1 n, h⟩
theorem twin_budget (x : XQ) (y : Y) (l : List XQ) : (twin x y l).Budget (fun _ => 1) l.length := by
  induction l with
  | nil => trivial
  | cons z l ih =>
    rw [twin]
    refine ask_one fun y' => ?_
    split
    · trivial
    · exact ih
theorem twins_budget (r : Forgery × World) : (twins r).Budget (fun _ => 1) (r.2.log.length + 2) :=
  ask_one fun tr => ask_one fun μ => (twin_budget ..).mono (by rw [List.length_map])
variable (O : XQ → Y)
theorem twin_hit (x : XQ) {l : List XQ} {z : XQ} (hz : z ∈ l) (hn : z ≠ x) (e : O z = O x) :
    pv O ind ((twin x (O x) l).bind (collF id)) = 1 := by
  induction l with
  | nil => cases hz
  | cons a l ih =>
    simp only [twin, Prog.bind, pv]
    split
    · next c => simp only [Prog.bind, collF, pv, id, c.2, ne_eq, Ne.symm c.1, not_false_eq_true, and_self, decide_true, ind_true]
    · next c =>
      rcases List.mem_cons.1 hz with rfl | h
      · exact absurd ⟨hn, e⟩ c
      · exact ih h
theorem bytesOf_inj {a b : Y} (h : bytesOf a = bytesOf b) : a = b := by rw [← Orc.bytes_decode a, h, Orc.bytes_decode]

theorem won_split (s : Bool) (o : Forgery) (w : World) (hf : w.fault = false) : pv O ind (won s o w) ≤
    pv O ind (wonMu s o w) + pv O ind (Quant.runsOut (tested (o, w))) + pv O ind ((twins (o, w)).bind (collF id)) := by
  obtain ⟨v, hv⟩ := (Orc.verify_noCoin (pkAt (o, w)) o.2.1.nat o.2.2.nat).gives O
  have n1 := pv_nonneg O ind_nonneg (wonMu s o w)
  have n2 := pv_nonneg O ind_nonneg (Quant.runsOut (tested (o, w)))
  have n3 := pv_nonneg O ind_nonneg ((twins (o, w)).bind (collF id))
  let tr := bytesOf (O (hpt (pkAt (o, w))))
  let μ := fun m => bytesOf (O (hpt (tr ++ m)))
  have e1 : pv O ind (won s o w) = if o.1 ∈ w.exposed ∨ w.log.any fun e => e.1 = o.1 ∧
      e.2.2.1 = (if e.2.1 then μ o.2.1.nat else o.2.1.nat) ∧ (s → e.2.2.2 = o.2.2.nat) then 0 else ind (v != some false) := by
    simp only [won, hf, Orc.bind_eq, Orc.pure_eq, pv_bind, Bool.false_eq_true, if_false, pv_gives O (Orc.gives_64 O _)]
    split
    · next c => exact (if_pos c).symm
    · next c => exact (pv_gives O (hv.bind (f := fun r => .ret (r != some false)) rfl) ind).trans (if_neg c).symm
  have e2 : pv O ind (wonMu s o w) = if w.log.any fun e => e.1 = o.1 ∧ (if e.2.1 then e.2.2.1 else μ e.2.2.1) = μ o.2.1.nat ∧
      (s → e.2.2.2 = o.2.2.nat) then 0 else ind (v == some true) := by
    simp only [wonMu, Orc.bind_eq, Orc.pure_eq, pv_bind, pv_gives O (Orc.gives_64 O _)]
    rw [pv_gives O (Orc.gives_mapM (g := fun e => (e.1, if e.2.1 then e.2.2.1 else μ e.2.2.1, e.2.2.2)) _ fun e _ => ?_), List.any_map]
    · split
      · next c => exact (if_pos c).symm
      · next c => exact (pv_gives O (hv.bind (f := fun r => .ret (r == some true)) rfl) ind).trans (if_neg c).symm
    · obtain ⟨a, b, c, d⟩ := e
      cases b
      · exact (Orc.gives_64 O _).bind rfl
      · rfl
  have e3 : pv O ind (Quant.runsOut (tested (o, w))) = ind (v == none) := pv_gives O (hv.map _) ind
  rw [e1]
  split
  · grind
  · next c =>
    rw [e2] at n1 ⊢
    split
    · next d =>
      obtain ⟨e, he, d⟩ := List.any_eq_true.1 d
      obtain ⟨d1, d2, d3⟩ := of_decide_eq_true d
      have c' : ¬ e.2.2.1 = if e.2.1 then μ o.2.1.nat else o.2.1.nat := fun a =>
        c (.inr (List.any_eq_true.2 ⟨e, he, decide_eq_true ⟨d1, a, d3⟩⟩))
      cases x : e.2.1
      · rw [x] at c' d2
        have : pv O ind ((twins (o, w)).bind (collF id)) = 1 :=
          twin_hit O _ (List.mem_map.2 ⟨e, he, rfl⟩) (fun a => c' (List.append_cancel_left (congrArg (·.2.1) a))) (bytesOf_inj d2)
        have := ind_le_one (v != some false)
        grind
      · rw [x] at c' d2; exact absurd d2 c'
    · rw [e3]
      have : ind (v != some false) ≤ ind (v == some true) + ind (v == none) := by rcases v with _ | _ | _ <;> decide +kernel
      grind

theorem fault_stays {F : Type} (A : Prog Cmd Ans F) (w : World) : Rets (fun r => r.2.fault = w.fault) (A.via step1 w) :=
  (Rets.via (I := fun v => v.fault = w.fault) (fun t q h => (step1_rets t q).mono fun _ a => a.1.trans h) (Cover.rets_true A) rfl).mono
    fun _ a => a.2
theorem split (s : Bool) (A : Adv) : Processor.wins step1 {} (won s) A ≤ Processor.wins step1 {} (wonMu s) A +
    V ((A.via step1 {}).bind fun r => Quant.runsOut (tested r)) + V ((A.via step1 {}).bind fun r => (twins r).bind (collF id)) := by
  simp only [wins_eq]
  refine V_le₃ fun O => ?_
  simp only [pv_bind O ind (A.via step1 {}), ← pv_add]
  exact Quant.pv_rets (fault_stays A {}) O _ _ fun r hr => won_split O s r.1 r.2 hr

/-- The queries of a game and of a last program whose length grows with the log. -/
theorem game_budget {G : Reg XQ Y} {F β : Type} {cq : Nat} (k : F × World → Orc β) (m : Nat)
    (hk : ∀ r, (k r).Budget (fun _ => 1) (r.2.log.length + m)) (A : QP G Cmd Ans F) {n : Nat}
    (hA : A.Budget (fun c => work c + c.isSign) cq n) (w : World) :
    ((A.via step1 (fun _ => []) w).bind fun r => .ofProg (k r)).Budget (fun _ => 1) cq (n + w.log.length + m) := by
  induction A generalizing n w with
  | ret x => exact (QP.Budget.ofProg (hk _)).mono (by dsimp only; omega)
  | ask c f ih =>
    have := hA.1
    rw [QP.via, QP.bind_assoc]
    exact (Quant.budget_bind_rets (step1_budget w c) (step1_rets w c) (m := n - (work c + c.isSign) + (w.log.length + c.isSign) + m)
      fun r hr => (ih r.1 (n := n - (work c + c.isSign)) (hA.2 r.1) r.2).mono (by omega)).mono (by dsimp only at this; omega)
  | coin d f ih => exact fun b hb => ih b (hA b hb) w
  | meas I f ih => exact fun o => ih o (hA o) w
  | qry u f ih => have := hA.1; exact ⟨by omega, (ih hA.2 w).mono (by omega)⟩

/-- Collisions, against classical queries. -/
theorem coll_le (T : Orc (XQ × XQ)) {n : Nat} (h : T.Budget (fun _ => 1) n) :
    V (T.bind (collF id)) ≤ ((n + 2 : Nat) : Rat) ^ 2 / 2 ^ 512 := by
  have b : (T.bind (collF (Z := Y) id)).Budget (fun _ => 1) (n + 2) :=
    h.bind fun o => ask_one fun _ => ask_one (n := 0) fun _ => trivial
  have c := Clash.coll_le (p := 1 / 2 ^ 512) Cover.pr_Y (by decide +kernel) _ b []
  rw [decide_eq_false (fun ⟨_, _, _, _, a, _⟩ => nomatch a), ind_false, Rat.zero_add, List.length_nil, Nat.zero_add, Rat.natCast_mul] at c
  rw [Rat.div_def, Rat.pow_succ, Rat.pow_one]
  rw [Rat.div_def, Rat.one_mul] at c
  refine Rat.le_trans ?_ c
  have i : (inferInstance : DecidableEq XQ) = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  unfold V Dist.Pr
  rw [Prog.E_run_bind, Prog.E_run_bind, ← i]
  refine E_mono _ fun r => ?_
  simp only [collF, Prog.run, E_bind, E_pure]
  refine E_mono_supp fun a ha => E_mono_supp fun b hb => ?_
  have m : ∀ {τ : Table XQ Y} {x} {z : Y × Table XQ Y}, (lazy uY τ x).Supp z →
      (∀ p y, look τ p = some y → look z.2 p = some y) ∧ look z.2 x = some z.1 := fun {τ x z} hz => by
    unfold lazy at hz
    split at hz
    · next y e => rw [supp_pure hz]; exact ⟨fun _ _ e => e, e⟩
    · next e =>
      obtain ⟨y, _, rfl⟩ := supp_map hz
      refine ⟨fun p y' e' => ?_, by simp [look]⟩
      have : x ≠ p := fun c => by rw [c, e'] at e; cases e
      simp [look, this, e']
  by_cases c : r.1.1 ≠ r.1.2 ∧ id a.1 = id b.1
  · rw [decide_eq_true c, @decide_eq_true _ (propDecidable _) ⟨_, _, a.1, c.1, i ▸ (m hb).1 _ _ (m ha).2, i ▸ (show a.1 = b.1 from c.2) ▸ (m hb).2⟩]
  · rw [decide_eq_false c]; exact ind_nonneg _
theorem y_point (y' : Y) : (unif uY).E (fun y => if id y = id y' then 1 else 0) ≤ 1 / 2 ^ 512 :=
  Rat.le_trans (le_of_eq' (E_congr _ fun y => by by_cases e : y = y' <;> simp [e])) (Cover.pr_Y y')
end MlDsa.Signer.Join
