import Model.AS.Mid
/-! The adversary that sets the labels. -/
namespace E2E.AS.Fo
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AR E2E.AX E2E.AL
open E2E.SKC (TP isR ext Lb label Fixed Tied1)
attribute [local irreducible] unifT
variable {K : Kem1} {α : Type} {cap : Caps} {E : Env}

abbrev Q1 := (CmdA ⊕ Nat × Y) ⊕ TP
abbrev A1 := AnsA ⊕ Big
abbrev SB1 := ((Setup × World) × Lb) × AR.Fr.VS
noncomputable def stB (cap : Caps) (E : Env) : Step SB1 (CmdA ⊕ Nat × Y) AnsA := Prog.wrap (ctrlB cap E) (vstA .one E cap)
def raise : Prog CmdA AnsA α → Prog Q1 A1 α
  | .ret a => .ret a
  | .coin d k => .coin d fun b => raise (k b)
  | .ask q k => .ask (.inl (.inl q)) fun a => match a with | .inl a => raise (k a) | .inr _ => Prog.fail
noncomputable def implT (cap : Caps) (g : GS K) : SQA K ⊕ TP → Prog Q1 A1 ((SAA K ⊕ Big) × GS K)
  | .inl q => (raise (implSA cap g q)).map fun r => (.inl r.1, r.2)
  | .inr p => .ask (.inr p) fun a => match a with | .inr b => .ret (.inr b, g) | .inl _ => Prog.fail
def say (e : Option (Nat × Y)) : Prog Q1 A1 Unit := match e with | some e => .ask (.inl (.inr e)) fun _ => .ret () | none => .ret ()
abbrev SC1 := SB1 × Table TP Big
noncomputable def st1 (cap : Caps) (E : Env) : Step SC1 Q1 A1 := ext (univ Big) (stB cap E)
abbrev put1 (w : Setup × IW) (lb : Lb) : SB1 := (((w.1, w.2.1), lb), w.2.2)
theorem stB_E (w : Setup × IW) (lb : Lb) (q : CmdA) (f : AnsA × SB1 → Rat) :
    (stB cap E (put1 w lb) (.inl q)).E f = (istG cap E w q).E fun r => f (r.1, put1 r.2 lb) := by
  simp only [stB, Prog.wrap, ctrlB, put1, istG, E_map]
  split
  · rw [E_run_fail, E_zero_dist]
  · rw [E_run_map]
    have := istW_step .one E cap w.1 w.2 q fun r => f (r.1, (r.2.1, lb), r.2.2)
    simp only [istW, Prog.wrap, E_map] at this
    exact this
theorem raise_E (T : Prog CmdA AnsA α) (w : Setup × IW) (lb : Lb) (tb) (f : α × SC1 → Rat) :
    ((raise T).run (st1 cap E) (put1 w lb, tb)).E f = (T.run (istG cap E) w).E fun r => f (r.1, put1 r.2 lb, tb) := by
  induction T generalizing w with
  | ret a => simp only [raise, run, E_pure]
  | coin d k ih => simp only [raise, run, E_bind]; exact E_congr _ fun b => ih b w
  | ask q k ih =>
    simp only [raise, run, E_bind, st1, ext, E_map, stB_E]
    exact E_congr _ fun r => ih r.1 r.2
theorem implT_E (T : Prog (SQA K ⊕ TP) (SAA K ⊕ Big) α) (g : GS K) (w : Setup × IW) (lb : Lb) (tb) (f : (α × GS K) × SC1 → Rat) :
    ((T.via (implT cap) g).run (st1 cap E) (put1 w lb, tb)).E f =
      (T.run (ext (univ Big) (stG cap E)) ((g, w), tb)).E fun r => f ((r.1, r.2.1.1), put1 r.2.1.2 lb, r.2.2) := by
  induction T generalizing g w tb with
  | ret a => simp only [via, run, E_pure]
  | coin d k ih => simp only [via, run, E_bind]; exact E_congr _ fun b => ih b g w tb
  | ask q k ih =>
    cases q with
    | inl q =>
      simp only [via, implT, E_run_bind, E_run_map, raise_E, run, E_bind, ext, stG, Prog.wrap, E_map]
      exact E_congr _ fun r => ih _ _ _ _
    | inr p =>
      simp only [via, implT, Prog.bind, run, E_bind, ext, st1, E_map]
      exact E_congr _ fun r => ih _ g w r.2
theorem raise_free (T : Prog CmdA AnsA α) : Budget isR (raise T) 0 := by
  induction T with
  | ret a => trivial
  | coin d k ih => exact fun b _ => ih b
  | ask q k ih =>
    simp only [raise]
    exact ⟨Nat.le_refl _, fun a => by cases a with | inl a => exact ih a | inr _ => exact fun b _ => b.elim⟩
theorem implT_bud (T : Prog (SQA K ⊕ TP) (SAA K ⊕ Big) α) (g : GS K) (n : Nat) (h : Budget isR T n) : Budget isR (T.via (implT cap) g) n := by
  induction T generalizing g n with
  | ret a => trivial
  | coin d k ih => exact fun b hb => ih b g n (h b hb)
  | ask q k ih =>
    have b : Budget isR (implT cap g q) (isR q) := by
      cases q with
      | inl q => exact Budget.bind (n := 0) (m := 0) (raise_free _) fun _ => trivial
      | inr p => exact ⟨Nat.le_refl _, fun a => by cases a with | inr a => trivial | inl _ => exact fun b _ => b.elim⟩
    have h1 := h.1
    exact (Budget.bind b fun r => ih r.1 r.2 _ (h.2 r.1)).mono (by omega)
noncomputable def pay1 (E : Env) (r : Unit × SC1) : Rat := pay E r.2.1.1.1.1 (r.2.1.1.1.2, r.2.1.2) r.2.1.1.2 (look r.2.2)
theorem mid_out (hL : StmtLift K) (c : Cx) (T : AT K) (qR qM : Nat) (h1 : Budget (RCmdA.cost RCmd.isRo 0) T qR)
    (h2 : Budget (RCmdA.cost RCmd.isMsg 1) T qM) (z : ZS K) (g : GS K) : ∃ B : Prog Q1 A1 Unit, Budget isR B (qR + 86 * qM) ∧
      ∀ w lb tb, Sync z.x tb → mid c T z (g, w) lb ≤ (B.run (st1 c.cap c.E) (put1 w lb, tb)).E (pay1 c.E) := by
  induction T generalizing qR qM z g with
  | ret a =>
    refine ⟨.ret (), trivial, fun w lb tb sy => le_of_eq' ?_⟩
    simp only [mid, run, E_pure, pay1]
    rw [show lkX z.x = look tb from funext sy]
  | coin d k ih =>
    have : ∀ b, ∃ B : Prog Q1 A1 Unit, d.Supp b → Budget isR B (qR + 86 * qM) ∧ ∀ w lb tb, Sync z.x tb →
        mid c (k b) z (g, w) lb ≤ (B.run (st1 c.cap c.E) (put1 w lb, tb)).E (pay1 c.E) := fun b => by
      by_cases hb : d.Supp b
      · obtain ⟨B, p⟩ := ih b qR qM (h1 b hb) (h2 b hb) z g; exact ⟨B, fun _ => p⟩
      · exact ⟨.ret (), fun q => absurd q hb⟩
    obtain ⟨B, hB⟩ := axiomOfChoice this
    refine ⟨.coin d B, fun b hb => (hB b hb).1, fun w lb tb sy => ?_⟩
    simp only [mid, run, E_bind]; exact E_mono_supp fun b hb => (hB b hb).2 w lb tb sy
  | ask q k ih =>
    obtain ⟨T', b1, b2⟩ := hL c.cd c.cap c.E c.np c.nk c.cm c.named z q
    obtain ⟨B, hB⟩ := axiomOfChoice fun r : (RAnsA K × ZS K) × GS K => ih r.1.1 _ _ (h1.2 r.1.1) (h2.2 r.1.1) r.1.2 r.2
    refine ⟨(T'.via (implT c.cap) g).bind fun r => (say (ann q z.σ r.1.2.σ)).bind fun _ => B r, ?_, fun w lb tb sy => ?_⟩
    · have a1 := h1.1; have a2 := h2.1
      refine (Budget.bind (implT_bud _ g _ b1) fun r => Budget.bind (n := 0) ?_ fun _ => (hB r).1).mono (by omega)
      unfold say; split
      · exact ⟨Nat.le_refl _, fun _ => trivial⟩
      · trivial
    unfold mid
    split
    case isFalse => exact E_nonneg _ fun _ => ind_nonneg _
    rename_i pre
    rw [E_run_bind, implT_E]
    refine Rat.le_trans (sc_after c z q (g, w) pre _) (b2 _ (stG c.cap c.E) (g, w) tb _ _ sy (fun a t tb' sy' => ?_)
      fun _ => E_nonneg _ fun _ => ind_nonneg _)
    have := fun l => (hB (a, t.1)).2 t.2 l tb' sy'
    unfold after
    dsimp only
    split
    · exact E_nonneg _ fun _ => ind_nonneg _
    rename_i nf
    cases e : ann q z.σ a.2.σ with
    | none => exact this _
    | some y =>
      simp only [say, Prog.bind, run, E_bind, st1, ext, stB, Prog.wrap, ctrlB, E_map]
      rw [if_neg fun u => nf ⟨y, e, u⟩]
      simp only [run, E_pure]; exact this _

end E2E.AS.Fo
