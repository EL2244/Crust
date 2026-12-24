import Model.AS.LaWalk
import Model.AS.LaFinal
import Model.AS.VLift
import Model.AS.VMain
set_option exponentiation.threshold 400
/-! StmtL from its parts. -/
namespace E2E.AS
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E.AL E2E.AD E2E.AB
open E2E.SKC (TK Lb Fixed label isR Tied)
open E2E.SKC.W (WI FR encO preFix)
open E2E.PB (PH Tb lz)
variable {E : Env} {nC : Nat} {cap : Caps} {α β : Type}

def liftX : Prog VQA VAA α → Prog XQ XA α
  | .ret x => .ret x
  | .ask q k => .ask (.v q) fun a => match a with | .v a => liftX (k a) | _ => Prog.fail
  | .coin d k => .coin d fun b => liftX (k b)
noncomputable def ctrlY (cap : Caps) (E : Env) (s : (Setup × World) × Lb) : CL → Prog XQ XA ((AnsA ⊕ VB) × ((Setup × World) × Lb))
  | .inr c => .ask (.tie c) fun a => match a with | .vb v => .ret (.inr v, s) | _ => Prog.fail
  | .inl q => match names s (.inl q) with
    | some y => .ask (.fix y.1 y.2.1 y.2.2) fun _ => (liftX (ctrlB cap E s q)).map fun r => (.inl r.1, r.2)
    | none => (liftX (ctrlB cap E s q)).map fun r => (.inl r.1, r.2)
theorem free_X (C : Prog VQA VAA α) (g : α → β) : Budget XQ.isTie ((liftX C).map g) 0 := by
  induction C with
  | ret => trivial
  | coin d k ih => exact fun b _ => ih b
  | ask q k ih => unfold liftX; exact And.intro (Nat.le_refl 0) fun a => by cases a <;> first | exact ih _ | exact fun b _ => b.elim
theorem bud_Y (T : Prog CL (AnsA ⊕ VB) α) (s) (n : Nat) (h : Budget isR T n) : Budget XQ.isTie (T.via (ctrlY cap E) s) n := by
  induction T generalizing s n with
  | ret x => trivial
  | coin d k ih => exact fun b hb => ih b s n (h b hb)
  | ask q k ih =>
    have one : Budget XQ.isTie (ctrlY cap E s q) (isR q) := by
      cases q with
      | inr c => exact And.intro (Nat.le_refl 1) fun a => by cases a <;> first | trivial | exact fun b _ => b.elim
      | inl q =>
        simp only [ctrlY, isR]; split
        · exact ⟨Nat.zero_le _, fun _ => (free_X _ _).mono (Nat.zero_le _)⟩
        · exact free_X _ _
    have h1 := h.1
    exact (one.bind fun r => ih r.1 r.2 _ (h.2 r.1)).mono (by omega)

abbrev GvS := (VHA × S1) × Tb
def XS.gs (x : XS) : GvS := ((x.h, x.g), x.τ)
section
variable {I : VHA × S1 → Prop} (hK : Keeps (gv E nC cap) I)
def Kept (I : VHA × S1 → Prop) (x : XS) : Prop := I (x.h, x.g) ∧ ∀ n i v, (flat x.h).Formed n i .seed v → x.fr n ≠ none
include hK
theorem prog_x (C : Prog VQA VAA α) {N : Nat → Prop} (x : XS) (J : Kept I x) (hN : SeedsA N C) (hs : ∀ n, N n → x.fr n ≠ none)
    (F : α × GvS → Rat) (F' : α × XS → Rat) (hF : ∀ a y, Kept I y → y.tab = x.tab → y.fr = x.fr → F (a, y.gs) ≤ F' (a, y)) :
    (C.run (wrap (gv E nC cap) lz) x.gs).E F ≤ ((liftX C).run (xstep E nC cap) x).E F' := by
  induction C generalizing x with
  | ret a => simp only [liftX, run, E_pure]; exact hF a x J rfl rfl
  | coin d k ih => simp only [liftX, run, E_bind]; exact E_mono _ fun b => ih b x J (hN b) hs hF
  | ask q k ih =>
    have z : ¬ ∃ n, Seed q n ∧ x.fr n = none := fun ⟨n, a, b⟩ => hs n (hN.1 n a) b
    simp only [liftX, run, E_bind, xstep, wrap, if_neg z, E_map]
    refine E_mono_supp fun r hr => ih r.1.1 { x with h := r.1.2.1, g := r.1.2.2, τ := r.2 } ⟨hK _ _ _ _ J.1 hr, fun n i v f => ?_⟩
      (hN.2 _) hs hF
    obtain ⟨-, y, -, rfl⟩ := supp_guarded hr
    generalize y.1.1 = a at f
    rcases q with ⟨q, M⟩ | ⟨pl, ps⟩
    · cases a with
      | opened => exact J.2 n i v f
      | a a =>
        rcases List.mem_cons.1 f with c | c
        · exact hs n (hN.1 n ⟨i, M, by cases c; rfl⟩)
        · exact J.2 n i v c
    · exact J.2 n i v (remark_formed.1 f)
theorem run_Y (A : Prog CL (AnsA ⊕ VB) α) (s : (Setup × World) × Lb) (x : XS) (J : Kept I x) (F : α × (SL × FR) × GvS → Rat)
    (F' : α × ((Setup × World) × Lb) × XS → Rat) (F0 : ∀ r, 0 ≤ F' r)
    (hF : ∀ a s y, Kept I y → F (a, ((s, y.tab), y.fr), y.gs) ≤ F' (a, s, y)) :
    (A.run (wrap (ctrlG cap E) (wrap (gv E nC cap) lz)) (((s, x.tab), x.fr), x.gs)).E F ≤
      (A.run (wrap (ctrlY cap E) (xstep E nC cap)) (s, x)).E F' := by
  induction A generalizing s x with
  | ret a => simp only [run, E_pure]; exact hF a s x J
  | coin d k ih => simp only [run, E_bind]; exact E_mono _ fun b => ih b s x J
  | ask q k ih =>
    rw [run, run, E_bind, E_bind, wrap, wrap, E_map, E_map]
    cases q with
    | inr c =>
      simp only [ctrlG, ctrlL, ctrlY, Prog.map, Prog.bind, run, E_bind, E_pure, xstep, E_map]
      exact E_mono _ fun r => ih _ s { x with tab := r.2 } J
    | inl q =>
      have go : ∀ (y : XS) N, Kept I y → SeedsA N (ctrlB cap E s q) → (∀ n, N n → y.fr n ≠ none) →
          ((ctrlB cap E s q).run (wrap (gv E nC cap) lz) y.gs).E (fun r => ((k (.inl r.1.1)).run (wrap (ctrlG cap E) (wrap (gv E nC cap) lz))
            (((r.1.2, y.tab), y.fr), r.2)).E F) ≤ ((liftX (ctrlB cap E s q)).run (xstep E nC cap) y).E fun r =>
              ((k (.inl r.1.1)).run (wrap (ctrlY cap E) (xstep E nC cap)) (r.1.2, r.2)).E F' := fun y N a b c =>
        prog_x hK _ y a b c _ _ fun r u d e f => by dsimp only; rw [← e, ← f]; exact ih _ _ u d
      have sm : ∀ {N} {C : Prog VQA VAA (AnsA × Setup × World)} (g : _ → AnsA × (Setup × World) × Lb), SeedsA N C → SeedsA N (C.map g) :=
        fun {N C} g => by
          induction C with
          | ret => exact id
          | ask q k ih => exact fun a => ⟨a.1, fun y => ih y (a.2 y)⟩
          | coin d k ih => exact fun a b => ih b (a b)
      simp only [ctrlG, ctrlL, ctrlY, E_run_map]
      cases e : names s (.inl q) with
      | none =>
        simp only [E_run_map]
        refine go x (fun _ => False) J ?_ fun _ c => c.elim
        rcases q with (q | ⟨D, i⟩) | l <;> simp only [ctrlB] <;> split <;> first | exact fun b => b.elim | trivial | skip
        · exact sm _ (seeds_lift _ _ (seeds_plain _ _ q (Option.map_eq_none_iff.1 e)))
        · exact sm _ ⟨fun _ ⟨_, _, c⟩ => (nomatch c), fun a => by cases a <;> first | trivial | exact fun b => b.elim⟩
      | some y =>
        obtain ⟨q, rfl⟩ : ∃ c, q = .inl (.c c) := by rcases q with (_ | _) | _ <;> first | exact ⟨_, rfl⟩ | cases e
        obtain ⟨⟨n, r, d⟩, p, rfl⟩ := Option.map_eq_some_iff.1 e
        obtain ⟨a, i, M, k', b⟩ := seeds_fix (E := E) (cap := cap) s.1 p
        have c : ctrlB cap E s (.inl (.c q)) = (ctrlA cap E false s.1 (.c q)).map fun r => (r.1, (r.2, s.2)) := if_neg fun c => c.1
        simp only [run, E_bind, xstep]
        split
        · have up : ∀ m, x.fr m ≠ none ∨ m = n → fixed x.fr n (encO (s.2 n)) d m ≠ none := fun m z => by
            unfold fixed; split
            · by_cases w : m = n
              · rw [w, PA.upd_self]; nofun
              · rw [PA.upd_ne _ _ w]; exact z.resolve_right w
            · exact z.elim id fun w => w ▸ ‹_›
          rw [E_pure, E_run_map]
          exact go { x with fr := fixed x.fr n (encO (s.2 n)) d } _ ⟨J.1, fun m j v f => up m (.inl (J.2 m j v f))⟩ (c ▸ sm _ a)
            fun m z => up m (.inr z)
        · rename_i np
          rw [E_zero_dist, c, E_run_map, b, run, E_bind, wrap, E_map]
          refine E_le_const _ Rat.le_refl fun r hr => (np ?_).elim
          obtain ⟨⟨⟨_, _, _, _, cs, _, z, _⟩, _⟩, _⟩ := supp_guarded hr
          exact ⟨i, cs, z⟩
end

theorem ghost {σ : Type} (st : Step σ VQA VAA) (A : Prog CL (AnsA ⊕ VB) α) (s : SL) (fr : FR) (t : σ) (g : (α × SL) × σ → Rat) :
    ((A.via (ctrlL cap E) s).run st t).E g = ((A.via (ctrlG cap E) (s, fr)).run st t).E fun r => g ((r.1.1, r.1.2.1), r.2) := by
  induction A generalizing s fr t with
  | ret a => simp only [via, run, E_pure]
  | coin d k ih => simp only [via, run, E_bind]; exact E_congr _ fun b => ih b s fr t
  | ask q k ih => simp only [via, ctrlG, E_run_bind, E_run_map]; exact E_congr _ fun r => ih _ _ _ _
attribute [local irreducible] Consistent BadX Tied
def Off (E : Env) (s : SL) (v : VSt) : Prop := Tied s.1.1.1 (standing s.1.1.1 s.1.1.2) s.1.2 s.2 ∧ ¬ Consistent s.1.1.1 E s.1.1.2 v
def OffW (E : Env) (nC : Nat) (cap : Caps) (o : Unit × SL × FR) (h : VHA) (v : VSt) : Prop :=
  InvL E nC cap o.2.1.1.1 o.2.1.1.2 o.2.2 h ∧ Off E o.2.1 v
theorem hopL_of (hE : StE) (hV : StV) (hP : StP) : StmtL := by
  intro U nC cap A q hS hA
  have nn : (0 : Rat) ≤ cap.run * (((nC + 2 ^ 110 : Nat) : Rat) / 2 ^ 384) + cap.kg * (1 / 2 ^ 258 + q / 2 ^ 407) :=
    have d : ∀ a b : Nat, (0 : Rat) ≤ a / 2 ^ b := fun _ _ => div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide))
    Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (d ..)) (Rat.mul_nonneg Rat.natCast_nonneg (Rat.add_nonneg (PG.inv_pow_nonneg 258) (d ..)))
  refine E_le_const _ nn fun E _ => ?_
  obtain ⟨I, I0, hK, hB⟩ := hV E nC cap
  let s0 : SL := (((U, {}), fun _ => none), [])
  let T := (A E).via (ctrlG cap E) (s0, fun _ => none)
  let W := OffW E nC cap
  have a : ((((A E).via (ctrlL cap E) s0).via (vaultA .one E) .init).out (lowA engA cap.run)).Pr (fun r => decide (Off E r.1.2 r.2)) =
      ((T.via (vaultA .one E) .init).out (lowA engA cap.run)).Pr fun r => decide (Off E r.1.2.1 r.2) := by
    simp only [Prog.out, Pr, E_map, E_bind]
    refine E_congr _ fun t => ?_
    exact (E_run_via (vaultA .one E) _ ((A E).via (ctrlL cap E) s0) .init t fun r => ind (decide (Off E r.1.2 r.2.1))).trans
      ((ghost _ _ _ _ _ _).trans (E_run_via (vaultA .one E) _ T .init t fun r => ind (decide (Off E r.1.2.1 r.2.1))).symm)
  have b := safe_valS (SafeA.via (I := fun (s : SL × FR) g => InvL E nC cap s.1.1.1 s.1.1.2 s.2 g) safe_G (A E) (s0, fun _ => none) []
    ⟨⟨P.inv_init, rfl, hS⟩, SKC.W.wi_init, PC.Wr.init, nofun⟩) (fun o v => Off E o.2.1 v) W fun _ _ _ => And.intro
  have c := run_Y hK (A E) s0.1 {} ⟨I0, nofun⟩ (fun r => ind (decide (W (r.1, r.2.1) r.2.2.1.1 r.2.2.1.2.v)))
    (fun r => Skel.lsum (List.range cap.kg) fun j => ind (decide (BadX j r.2.2))) (fun _ => Skel.lsum_nonneg fun _ _ => ind_nonneg _)
    fun o s y J => by
      by_cases z : ∀ j, j < cap.kg → ¬ BadX j y
      · rw [decide_eq_false fun w => w.2.2 (consistent w.1.inv.inv w.1.wi w.2.1 w.1.lab (hB _ J.1).2 J.2 z w.1.wr)]
        exact Skel.lsum_nonneg fun _ _ => ind_nonneg _
      · obtain ⟨j, hj⟩ := Classical.not_forall.1 z
        obtain ⟨hj, hb⟩ := Classical.not_imp.1 hj
        have := le_lsum_of_mem (u := List.range cap.kg) (f := fun j => ind (decide (BadX j y))) (fun _ _ => ind_nonneg _)
          (List.mem_range.2 hj)
        simp only [decide_eq_true (Classical.not_not.1 hb)] at this
        exact Rat.le_trans (ind_le_one _) this
  have d := Skel.lsum_le (u := List.range cap.kg) fun j _ => hP E nC cap j _ _ q (bud_Y (E := E) (cap := cap) (A E) s0.1 q (hA E))
  rw [Skel.lsum_const, List.length_range] at d
  rw [← E_run_via, ← E_run_via, ← E_run_via, E_lsum] at c
  rw [Rat.add_comm]
  exact Rat.le_trans (le_of_eq' ((congrArg _ (funext fun _ => decide_eq_decide.2 Iff.rfl)).trans a)) (Rat.le_trans b (Rat.le_trans (hE E nC cap _ W T) (Rat.add_le_add_right.2 (Rat.le_trans c d))))

end E2E.AS
