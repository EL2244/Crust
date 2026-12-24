import Model.PL.Inv
import Model.Stmt
namespace E2E.PL
open MM Classical Skel Skel.Dist Skel.Prog

theorem univY_ne : univ Y ≠ [] := List.ne_nil_of_mem (mem_univ (fun _ => 0))
theorem lazy_const (τ : Table Bytes Y) (x : Bytes) (c : Rat) : (lazy (univ Y) τ x).E (fun _ => c) = c := by
  cases h : look τ x with
  | some y => rw [E_lazy_some h]
  | none => rw [E_lazy_none h, E_const, mass_unif univY_ne, Rat.one_mul]

section
variable (U : Setup) (cap : Caps) (named : Bool) (E : Env) (S : Sys EngQ RunOut) (n : Nat) {α : Type}

noncomputable def lowStep : Step (Table Bytes Y × List S.σ) LQ LA := (low S n).step
noncomputable def vStep : Step (VSt × Table Bytes Y × List S.σ) VQ VA := (vaultSys E S n).step
theorem vStep_eq : vStep E S n = wrap (vault E) (lowStep S n) := rfl

theorem low_hash (τ : Table Bytes Y) (es : List S.σ) (x : Bytes) (G : LA × Table Bytes Y × List S.σ → Rat) :
    (lowStep S n (τ, es) (.inl x)).E G = (lazy (univ Y) τ x).E fun r => G (.inl r.1, (r.2, es)) :=
  (E_map _ _ _).trans (E_map (fun r : Y × Table Bytes Y => ((.inl r.1 : LA), r.2)) (lazy (univ Y) τ x) _)

theorem liftL_run (P : Prog Bytes Y α) (τ : Table Bytes Y) (es : List S.σ) (G : α × Table Bytes Y × List S.σ → Rat) :
    ((liftL P).run (lowStep S n) (τ, es)).E G = (P.run (lazy (univ Y)) τ).E fun r => G (r.1, (r.2, es)) := by
  induction P generalizing τ with
  | ret x => simp [liftL, run]
  | ask x k ih =>
    simp only [liftL, run, E_bind, low_hash]
    exact E_congr _ fun r => ih r.1 r.2
  | coin d k ih => simp only [liftL, run, E_bind]; exact E_congr _ fun b => ih b τ

theorem hash_step (v : VSt) (τ : Table Bytes Y) (es : List S.σ) (x : Bytes) (G : VA × VSt × Table Bytes Y × List S.σ → Rat) :
    (vStep E S n (v, (τ, es)) (.hash x)).E G = (lazy (univ Y) τ x).E fun r => G (.y r.1, (v, (r.2, es))) := by
  simp only [vStep_eq, wrap, vault, E_map, E_run_map, liftL_run, askH, run, E_bind, E_pure]

theorem forge_step (v : VSt) (τ : Table Bytes Y) (es : List S.σ) (m : Nat) (k : Key) (M σ : Bytes)
    (G : VA × VSt × Table Bytes Y × List S.σ → Rat) :
    (vStep E S n (v, (τ, es)) (.forge m k M σ)).E G
      = ((verifyProg E k M σ).run (lazy (univ Y)) τ).E fun r => G (.bit r.1, (v, (r.2, es))) := by
  simp only [vStep_eq, wrap, vault, E_map, E_run_map, liftL_run]

theorem liftC_run (P : Prog Bytes Y α) (s : World) (v : VSt) (τ : Table Bytes Y) (es : List S.σ)
    (G : (α × World) × VSt × Table Bytes Y × List S.σ → Rat) :
    (((liftC P).via (ctrl U cap E named) s).run (vStep E S n) (v, (τ, es))).E G
      = (P.run (lazy (univ Y)) τ).E fun r => G ((r.1, s), (v, (r.2, es))) := by
  induction P generalizing τ with
  | ret x => simp [liftC, via, run]
  | ask x k ih =>
    simp only [liftC, via, ctrl, askH, liftV, Prog.map, Prog.bind, run, E_bind, hash_step]
    exact E_congr _ fun r => ih r.1 r.2
  | coin d k ih => simp only [liftC, via, run, E_bind]; exact E_congr _ fun b => ih b τ

theorem forge_after (hZ : StmtZ) {k : Key} {x : Nat → Int} {l : List Bytes} {s : World} (hI : Inv U named s)
    (hR : ∀ n i cs I M, .begun n i cs I M ∈ s.log → M ∈ l) {m : Nat} (hn : Born s m k) (hx : Short x)
    (ht : tOf (E.xa k.ρ) x = k.t) (hh : k.Hinted) (v : VSt × Table Bytes Y × List S.σ) :
    1 ≤ ((((liftC (signZero E k x l)).map fun o => (k, o)).via (ctrl U cap E named) s).run (vStep E S n) v).E fun r =>
      ((forged (Signed U) r.1.1 r.1.2).run (vStep E S n) r.2).E fun z => ind z.1 := by
  obtain ⟨v, τ, es⟩ := v
  rw [Prog.map, E_via_bind, liftC_run]
  simp only [via, run, E_pure]
  have one : ((signZero E k x l).run (lazy (univ Y)) τ).E (fun _ => 1) = 1 := by
    simp only [signZero, muProg, askH, Prog.bind, Prog.map, run, E_bind, E_pure, lazy_const]
  refine Rat.le_trans (le_of_eq' one.symm) (E_mono_supp fun r hr => ?_)
  obtain ⟨hf, hv⟩ := hZ E k x l τ hx ht hh r hr
  unfold forged
  split
  · rw [if_neg fun sg => let ⟨_, _, _, _, hb⟩ := hI.signed_begun sg; hf (hR _ _ _ _ _ hb)]
    simp only [askBit, run, E_bind, forge_step, E_pure]
    exact le_of_eq' hv.symm
  · next hn' =>
    obtain ⟨_, r, hr, _⟩ := id hn
    exact absurd (decide_eq_true hn) (List.find?_eq_none.1 hn' m (List.mem_range.2 (List.getElem?_eq_some_iff.1 hr).1))

def Req (l : List Bytes) (s : World) : Prop := ∀ n i cs I M, .begun n i cs I M ∈ s.log → M ∈ l

theorem note_le {σ : Type} (st : Step σ VQ VA) (T : Prog Cmd Ans α) (l : List Bytes) (s : World) (v : σ)
    (hI : Inv U named s) (hR : Req l s) {g : (α × World) × σ → Rat} {g' : ((α × List Bytes) × World) × σ → Rat}
    (h : ∀ x l s v, Inv U named s → Req l s → g ((x, s), v) ≤ g' (((x, l), s), v)) :
    ((T.via (ctrl U cap E named) s).run st v).E g ≤ (((T.via noteReq l).via (ctrl U cap E named) s).run st v).E g' := by
  induction T generalizing l s v with
  | ret x => simp only [via, run, E_pure]; exact h x l s v hI hR
  | ask q k ih =>
    simp only [via, noteReq, Prog.bind, E_run_bind]
    refine (ctrl_eff U cap E named s q).E_le _ _ fun x t e => ih x.1 _ x.2 t (hI.step e) fun n i cs I M hm => ?_
    rcases e.begun_new hm with hm | ⟨_, rfl⟩
    · have := hR _ _ _ _ _ hm
      split
      · exact List.mem_cons_of_mem _ this
      · exact this
    · exact List.mem_cons_self
  | coin d k ih => simp only [via, run, E_bind]; exact E_mono _ fun b => ih b l s v hI hR
end

theorem budget_note {α : Type} (c : Cmd → Nat) (T : Prog Cmd Ans α) (l : List Bytes) (n : Nat) (h : Budget c T n) :
    Budget c (T.via noteReq l) n := by
  induction T generalizing l n with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a _ _ (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b l n (h b hb)
theorem budget_liftC {α : Type} (P : Prog Bytes Y α) (n : Nat) (h : Budget (fun _ => 1) P n) :
    Budget Cmd.isHash (liftC P) n ∧ Budget Cmd.isMsg (liftC P) 0 := by
  induction P generalizing n with
  | ret x => exact ⟨trivial, trivial⟩
  | ask x k ih =>
    unfold liftC
    refine ⟨⟨h.1, fun a => ?_⟩, Nat.le_refl _, fun a => ?_⟩ <;> cases a <;>
      first | exact (ih _ _ (h.2 _)).1 | exact (ih _ _ (h.2 _)).2 | exact fun b => b.elim
  | coin d k ih => exact ⟨fun b hb => (ih b n (h b hb)).1, fun b hb => (ih b n (h b hb)).2⟩
theorem budget_signZero (E : Env) (k : Key) (x : Nat → Int) (l : List Bytes) : Budget (fun _ => 1) (signZero E k x l) 3 :=
  ⟨(by decide : 1 ≤ 3), fun _ => ⟨(by decide : 1 ≤ 2), fun _ => ⟨(by decide : 1 ≤ 1), fun _ => trivial⟩⟩⟩

end E2E.PL

namespace E2E
open MM Classical Skel Skel.Dist Skel.Prog PL

theorem hopKey : StmtKey := by
  intro hZ U cap A
  refine ⟨?_, fun E qH qM hH hM => ⟨?_, ?_⟩⟩
  · unfold succKey succUF play keyToForge
    refine E_mono _ fun E => ?_
    rw [Pr_out_bind, Pr_out_bind]
    refine E_mono _ fun v0 => ?_
    rw [E_via_bind]
    refine note_le U cap false E _ (A E) [] {} v0 (Inv.init U false) (fun _ _ _ _ _ h => nomatch h) fun x l s v hI hR => ?_
    simp only [run, E_pure]
    by_cases c : (∃ n, Born s n x.1) ∧ Short x.2 ∧ tOf (E.xa x.1.ρ) x.2 = x.1.t ∧ x.1.Hinted
    · obtain ⟨⟨n, hn⟩, hx, ht, hh⟩ := c
      exact Rat.le_trans (ind_le_one _) (forge_after U cap false E eng cap.run hZ hI hR hn hx ht hh v)
    · rw [decide_eq_false c, ind_false]
      exact E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
  · exact (budget_note _ _ _ _ hH).bind fun r => Budget.bind (m := 0) (budget_liftC _ 3 (budget_signZero ..)).1 fun _ => trivial
  · exact Budget.bind (m := 0) (budget_note _ _ _ _ hM) fun r =>
      Budget.bind (n := 0) (m := 0) (budget_liftC _ 3 (budget_signZero ..)).2 fun _ => trivial

end E2E
