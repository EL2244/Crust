import Model.SKC.Marks
import Model.SKC.Stage
import Model.SR.Main
namespace E2E.SKC
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SR
attribute [local irreducible] unifT
variable {K : Kem1}

def ann (σ σ' : Sh K) : Option (Nat × Y) := (σ'.w.rids[σ.w.rids.length]?).map fun y => (σ.w.rids.length, y)
noncomputable def after (σ σ' : Sh K) (w : World) (lb : Lb) (v : Lb → Rat) : Rat :=
  match ann σ σ' with | some e => if Fixed w e.1 then 0 else v (label lb e.1 e.2) | none => v lb
theorem after_le {σ σ' : Sh K} {w lb} {v v' : Lb → Rat} (h : ∀ l, v l ≤ v' l) : after σ σ' w lb v ≤ after σ σ' w lb v' := by
  unfold after; split
  · split; exact Rat.le_refl; exact h _
  · exact h _
theorem after_nonneg {σ σ' : Sh K} {w lb} {v : Lb → Rat} (h : ∀ l, 0 ≤ v l) : 0 ≤ after σ σ' w lb v := by
  unfold after; split
  · split; exact Rat.le_refl; exact h _
  · exact h _
noncomputable def lkX (x : SB K) (p : TP) : Option Big := look x.1.ro (.pub (.tie p.1 p.2.1 p.2.2))
noncomputable def pay (c : Cx) (w : IW) (lb : Lb) (lk : TP → Option Big) : Rat :=
  ind (decide (Tied1 c.W w.1 lb lk ∧ ¬ Consistent c.W c.E w.1 w.2.1))
abbrev AT (K : Kem1) := Prog (RCmd K) (RAns K) Unit
abbrev GS (K : Kem1) := GT K × List (GK K)

variable (c : Cx)
noncomputable def sc (σ : Sh K) (q : RCmd K) : SP K := sctrl c.cd c.U c.cap c.E c.np c.nk c.cm c.named σ q
noncomputable def hi : AT K → Sh K → RW K → Lb → Rat
  | .ret _, _, z, lb => pay c z.w lb (lkX z.x)
  | .coin d k, σ, z, lb => d.E fun b => hi (k b) σ z lb
  | .ask q k, σ, z, lb => (runR c (sc c σ q) z).E fun r => after σ r.1.2 r.2.w.1 lb fun l => hi (k r.1.1) r.1.2 r.2 l
noncomputable def stS : Step (GS K × IW) (SQ K) (SA K) := Prog.wrap implS (ist c.U c.cap c.E (unifT Om))
noncomputable def mid : AT K → Sh K → SB K → GS K × IW → Lb → Rat
  | .ret _, _, x, t, lb => pay c t.2 lb (lkX x)
  | .coin d k, σ, x, t, lb => d.E fun b => mid (k b) σ x t lb
  | .ask q k, σ, x, t, lb => ((sc c σ q x).run (stS c) t).E fun r => after σ r.1.1.2 r.2.2.1 lb fun l => mid (k r.1.1.1) r.1.1.2 r.1.2 r.2 l
theorem hi_nonneg (T : AT K) (σ z lb) : 0 ≤ hi c T σ z lb := by
  induction T generalizing σ z lb with
  | ret a => exact ind_nonneg _
  | coin d k ih => exact E_nonneg _ fun b => ih b _ _ _
  | ask q k ih => exact E_nonneg _ fun r => after_nonneg fun l => ih _ _ _ _
theorem mid_nonneg (T : AT K) (σ x t lb) : 0 ≤ mid c T σ x t lb := by
  induction T generalizing σ x t lb with
  | ret a => exact ind_nonneg _
  | coin d k ih => exact E_nonneg _ fun b => ih b _ _ _ _
  | ask q k ih => exact E_nonneg _ fun r => after_nonneg fun l => ih _ _ _ _ _
theorem stable_after {σ σ' : Sh K} {w lb} {v : Lb → GT K → Rat} (h : ∀ l, Stable (v l)) : Stable fun Γ => after σ σ' w lb fun l => v l Γ := by
  unfold after; split
  · split; exact En.stable_const 0; exact h _
  · exact h _
theorem hi_stable (T : AT K) (σ : Sh K) (z : RW K) (lb) : Stable fun Γ => hi c T σ { z with Γ := Γ } lb := by
  induction T generalizing σ z lb with
  | ret a => exact En.stable_const (pay c z.w lb (lkX z.x))
  | coin d k ih =>
    refine ⟨fun Γ Γ' e => E_congr _ fun b => (ih b σ z lb).1 Γ Γ' e, fun Γ x => ?_⟩
    simp only [hi]; rw [E_comm]; exact E_congr _ fun b => (ih b σ z lb).2 Γ x
  | ask q k ih =>
    exact stable_runR c (sc c σ q) (fun r => after σ r.1.2 r.2.w.1 lb fun l => hi c (k r.1.1) r.1.2 r.2 l)
      (fun b z => stable_after (σ := σ) (σ' := b.2) (w := z.w.1) (lb := lb) fun l => ih b.1 b.2 z l) z

theorem val_hi (T : AT K) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) (lb : Lb) (H : RInv c s x σ z) (N : Named s ∧ AllStored c.U s)
    (L : Link s x.1) (hl : ∀ n, lb n = s.rids[n]?) : En.valL c (rbroken c.U c.E) T s x ≤ hi c T σ z lb := by
  induction T generalizing s x σ z lb with
  | ret a =>
    simp only [En.valL, hi, via, run, E_pure]
    split
    · simp only [rbroken, run, E_pure, pay]
      by_cases b : RConsistent c.U c.E s
      · rw [decide_eq_false (not_not_intro (And.intro b N.2))]; exact ind_nonneg _
      · have y : Tied1 c.W z.w.1 lb (lkX z.x) ∧ ¬ Consistent c.W c.E z.w.1 z.w.2.1 :=
          ⟨tied_of H fun n y e => (hl n).trans e, fun g => b (cons_of H L g)⟩
        rw [decide_eq_true y]; exact ind_le_one _
    · simp only [run, E_pure, ind_false]; exact ind_nonneg _
  | coin d k ih => simp only [En.valL, hi, via, run, E_bind]; exact E_mono _ fun b => ih b s x σ z lb H N L hl
  | ask q k ih =>
    rw [En.valL_ask]
    have P : Post c (rctrl c.U c.cap c.E c.np c.named s q) x fun r y => (Named r.2 ∧ AllStored c.U r.2) ∧ Step1 s r.2 ∧ Moved s x r.2 y :=
      (((post_all (ctrl_all c.np c.named s q N.1)).and (post_stored q (H.wake q) N.2)).and (post_moved q L)).mono
        fun _ _ a => ⟨⟨a.1.1.1, a.1.2⟩, a.1.1.2, a.2⟩
    refine ((keeps c q _ x _ z (H.wake q)).post P) _ _ (fun r r' ⟨h, n, st, mv⟩ => ?_) (fun r d => En.lost c _ _ _ _ d)
      (fun _ => after_nonneg fun _ => hi_nonneg c _ _ _ _) fun b z => stable_after (σ := σ) (σ' := b.2) (w := z.w.1) (lb := lb) fun l => hi_stable c (k b.1) b.2 z l
    have e0 : σ.w.rids = s.rids := H.inv.rids
    have e1 : r'.1.2.w.rids = r.1.2.rids := h.2.inv.rids
    rw [h.1]
    unfold after ann
    rw [e0, e1]
    rcases st with st | ⟨lg, y, st⟩
    · rw [st, List.getElem?_eq_none (Nat.le_refl _)]
      exact ih _ _ _ _ _ _ h.2 n (L.step mv h.2) (st ▸ hl)
    · rw [st, List.getElem?_concat_length]
      dsimp only [Option.map]
      rw [if_neg (not_fixed h.2 N.1 lg st)]
      refine ih _ _ _ _ _ _ h.2 n (L.step mv h.2) fun m => ?_
      unfold label
      rw [if_pos ((hl _).trans (List.getElem?_eq_none (Nat.le_refl _))), st]
      unfold upd; split
      · rename_i e; rw [e, List.getElem?_concat_length]
      · rename_i e
        rw [hl m]
        by_cases l : m < s.rids.length
        · rw [List.getElem?_append_left l]
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
theorem hi_mid (T : AT K) (σ : Sh K) (z : RW K) (lb : Lb) (g : GT K) (h : Fr.Alike z.used z.known z.Γ g) :
    hi c T σ z lb ≤ mid c T σ z.x ((g, z.used), z.w) lb := by
  induction T generalizing σ z lb g with
  | ret a => exact Rat.le_refl
  | coin d k ih => exact E_mono _ fun b => ih b σ z lb g h
  | ask q k ih =>
    simp only [hi, mid]
    rw [Fr.E_runR]
    refine Rat.le_trans (Fr.stage2 c.U c.cap c.E (sc c σ q z.x)
      (fun a t Γ => after σ a.1.2 t.2.2.1 lb fun l => hi c (k a.1.1) a.1.2 ⟨a.2, t.1, t.2.1, t.2.2, Γ⟩ l)
      (fun a t w => after σ a.1.2 w.1 lb fun l => mid c (k a.1.1) a.1.2 a.2 (t, w) l)
      (fun _ _ _ => after_nonneg fun _ => mid_nonneg c _ _ _ _ _)
      (fun a u kn w Γ Γ' al => after_le fun l => ih _ _ ⟨a.2, u, kn, w, Γ⟩ l Γ' al) _ _ _ _ _ h) (le_of_eq' ?_)
    exact E_run_via implS (ist c.U c.cap c.E (unifT Om)) (sc c σ q z.x) (g, z.used) z.w fun r : ((RAns K × Sh K) × SB K) × GS K × IW =>
      after σ r.1.1.2 r.2.2.1 lb fun l => mid c (k r.1.1.1) r.1.1.2 r.1.2 r.2 l

abbrev Q1 := (Cmd ⊕ Nat × Y) ⊕ TP
abbrev A1 := Ans ⊕ Big
noncomputable def stB : Step ((World × Lb) × Fr.VS) (Cmd ⊕ Nat × Y) Ans := Prog.wrap (ctrlB c.W c.cap c.E) (vst c.E c.cap (unifT Om))
def up {α : Type} : Prog Cmd Ans α → Prog Q1 A1 α
  | .ret a => .ret a
  | .coin d k => .coin d fun b => up (k b)
  | .ask q k => .ask (.inl (.inl q)) fun a => match a with | .inl a => up (k a) | .inr _ => Prog.fail
noncomputable def implT (g : GS K) : SQ K ⊕ TP → Prog Q1 A1 ((SA K ⊕ Big) × GS K)
  | .inl q => (up (implS g q)).map fun r => (.inl r.1, r.2)
  | .inr p => .ask (.inr p) fun a => match a with | .inr b => .ret (.inr b, g) | .inl _ => Prog.fail
def say (e : Option (Nat × Y)) : Prog Q1 A1 Unit := match e with | some e => .ask (.inl (.inr e)) fun _ => .ret () | none => .ret ()
variable {c}
abbrev S1 := ((World × Lb) × Fr.VS) × Table TP Big
noncomputable def st1 (c : Cx) : Step S1 Q1 A1 := ext (univ Big) (stB c)
theorem up_E {α : Type} (T : Prog Cmd Ans α) (w : IW) (lb : Lb) (tb) (f : α × S1 → Rat) :
    ((up T).run (st1 c) (((w.1, lb), w.2), tb)).E f =
      (T.run (ist c.U c.cap c.E (unifT Om)) w).E fun r => f (r.1, ((r.2.1, lb), r.2.2), tb) := by
  induction T generalizing w with
  | ret a => simp only [up, run, E_pure]
  | coin d k ih => simp only [up, run, E_bind]; exact E_congr _ fun b => ih b w
  | ask q k ih =>
    simp only [up, run, E_bind, st1, ext, stB, ist, Prog.wrap, ctrlB, E_map, E_run_map]
    exact E_congr _ fun r : (Ans × World) × Fr.VS => ih r.1.1 (r.1.2, r.2)
theorem implT_E {α : Type} (T : Prog (SQ K ⊕ TP) (SA K ⊕ Big) α) (g : GS K) (w : IW) (lb : Lb) (tb) (f : (α × GS K) × S1 → Rat) :
    ((T.via implT g).run (st1 c) (((w.1, lb), w.2), tb)).E f =
      (T.run (ext (univ Big) (stS c)) ((g, w), tb)).E fun r => f ((r.1, r.2.1.1), ((r.2.1.2.1, lb), r.2.1.2.2), r.2.2) := by
  induction T generalizing g w tb with
  | ret a => simp only [via, run, E_pure]
  | coin d k ih => simp only [via, run, E_bind]; exact E_congr _ fun b => ih b g w tb
  | ask q k ih =>
    cases q with
    | inl q =>
      simp only [via, implT, E_run_bind, E_run_map, up_E, run, E_bind, ext, stS, Prog.wrap, E_map]
      exact E_congr _ fun r => ih _ _ _ _
    | inr p =>
      simp only [via, implT, Prog.bind, run, E_bind, ext, st1, E_map]
      exact E_congr _ fun r => ih _ g w r.2
theorem up_free {α : Type} (T : Prog Cmd Ans α) : Budget isR (up T) 0 := by
  induction T with
  | ret a => trivial
  | coin d k ih => exact fun b _ => ih b
  | ask q k ih =>
    simp only [up]
    exact ⟨Nat.le_refl _, fun a => by cases a with | inl a => exact ih a | inr _ => exact fun b _ => b.elim⟩
theorem implT_bud {α : Type} (T : Prog (SQ K ⊕ TP) (SA K ⊕ Big) α) (g : GS K) (n : Nat) (h : Budget isR T n) : Budget isR (T.via implT g) n := by
  induction T generalizing g n with
  | ret a => trivial
  | coin d k ih => exact fun b hb => ih b g n (h b hb)
  | ask q k ih =>
    have b : Budget isR (implT g q) (isR q) := by
      cases q with
      | inl q => exact Budget.bind (n := 0) (m := 0) (up_free _) fun _ => trivial
      | inr p => exact ⟨Nat.le_refl _, fun a => by cases a with | inr a => trivial | inl _ => exact fun b _ => b.elim⟩
    have h1 := h.1
    exact (Budget.bind b fun r => ih r.1 r.2 _ (h.2 r.1)).mono (by omega)
noncomputable def pay1 (c : Cx) (r : Unit × S1) : Rat := pay c (r.2.1.1.1, r.2.1.2) r.2.1.1.2 (look r.2.2)
theorem mid_out (hL : StmtLift K) (T : AT K) (qR qM : Nat) (h1 : Budget RCmd.isRo T qR) (h2 : Budget RCmd.isMsg T qM) (σ : Sh K)
    (x : SB K) (g : GS K) : ∃ B : Prog Q1 A1 Unit, Budget isR B (qR + 49 * qM) ∧ ∀ (w : IW) lb tb, Sync x tb →
      mid c T σ x (g, w) lb ≤ (B.run (st1 c) (((w.1, lb), w.2), tb)).E (pay1 c) := by
  induction T generalizing qR qM σ x g with
  | ret a =>
    refine ⟨.ret (), trivial, fun w lb tb sy => le_of_eq' ?_⟩
    simp only [mid, run, E_pure, pay1]
    rw [show lkX x = look tb from funext sy]
  | coin d k ih =>
    have : ∀ b, ∃ B : Prog Q1 A1 Unit, d.Supp b → Budget isR B (qR + 49 * qM) ∧ ∀ (w : IW) lb tb, Sync x tb →
        mid c (k b) σ x (g, w) lb ≤ (B.run (st1 c) (((w.1, lb), w.2), tb)).E (pay1 c) := fun b => by
      by_cases hb : d.Supp b
      · obtain ⟨B, p⟩ := ih b qR qM (h1 b hb) (h2 b hb) σ x g; exact ⟨B, fun _ => p⟩
      · exact ⟨.ret (), fun q => absurd q hb⟩
    obtain ⟨B, hB⟩ := axiomOfChoice this
    refine ⟨.coin d B, fun b hb => (hB b hb).1, fun w lb tb sy => ?_⟩
    simp only [mid, run, E_bind]; exact E_mono_supp fun b hb => (hB b hb).2 w lb tb sy
  | ask q k ih =>
    obtain ⟨T', b1, b2⟩ := hL c.cd c.U c.cap c.E c.np c.nk c.cm c.named σ q
    obtain ⟨B, hB⟩ := axiomOfChoice fun r : ((RAns K × Sh K) × SB K) × GS K =>
      ih r.1.1.1 _ _ (h1.2 r.1.1.1) (h2.2 r.1.1.1) r.1.1.2 r.1.2 r.2
    refine ⟨((T' x).via implT g).bind fun r => (say (ann σ r.1.1.2)).bind fun _ => B r, ?_, fun w lb tb sy => ?_⟩
    · have a1 := h1.1; have a2 := h2.1
      refine (Budget.bind (implT_bud _ g _ (b1 x)) fun r => Budget.bind (n := 0) ?_ fun _ => (hB r).1).mono (by omega)
      unfold say; split
      · exact ⟨Nat.le_refl _, fun _ => trivial⟩
      · trivial
    · rw [E_run_bind, implT_E]
      refine b2 _ (stS c) x (g, w) tb _ _ sy (fun a y t tb' sy' => ?_) fun _ => E_nonneg _ fun _ => ind_nonneg _
      have := fun l => (hB ((a, y), t.1)).2 t.2 l tb' sy'
      unfold after say
      dsimp only
      split
      · rename_i e _
        simp only [Prog.bind, run, E_bind, st1, ext, stB, Prog.wrap, ctrlB, E_map]
        split
        · exact E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
        · simp only [run, E_pure]; exact this _
      · exact this _

end E2E.SKC
