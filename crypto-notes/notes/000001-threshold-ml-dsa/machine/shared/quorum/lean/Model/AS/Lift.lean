import Model.AS.LiC
/-! The steps that adaptive corruptions add, and the whole simulator. -/
namespace E2E.AS.Li
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AR E2E.AX
open E2E.SKC (TP isR ext)
open E2E.SKC.Li (bud_fail n_Big)
variable {K : Kem1} {cd : Codec} {U : Setup} {cap : Caps} {E : Env} {nk cm : Nat} {σ : Sh K} {α β : Type}

section
attribute [local irreducible] Lift M.bind M.get loc unifT
theorem l_adv (c) : Lift (sAdv (K := K) cd nk cm c) 1 :=
  bind (m := 0) (l_onX cd nk cm fun _ => x_adv c) fun _ => by split; exact ret _ _; exact fail _
theorem l_view {b : ISt K} {P rid l} : Lift (viewOf U b P rid l) 0 := thn l_readS fun _ => thn (l_each (fun _ => l_look _) _) fun _ => ret _ _
theorem l_true {o ρ} : Lift (trueMsg U cap E σ o ρ) 0 := get fun _ => thn l_view fun _ => thn l_sTags fun _ => ret _ _
theorem l_psi {ρ : PRec K} : Lift (truePsi U E ρ) 0 := get fun _ => thn l_view fun _ => thn l_sTags fun _ => ret _ _
theorem l_cut {o p} : Lift (sCut U cap E σ o p) 0 :=
  get fun _ => thn (thn (l_each (fun _ => by split; exact l_learn _ _; exact fail _) _) fun _ => ret _ _) fun _ =>
    thn (get fun _ => thn (l_each (fun _ => thn l_psi fun _ => l_patch _ _) _) fun _ =>
      l_each (fun _ => thn l_true fun _ => thn (l_patch _ _) fun _ => ret _ _) _) fun _ => ret _ _
theorem l_sends {L} : ∀ (l : List AK.Await) (σ : Sh K), Lift (sends cd U cap nk cm L l σ) 0
  | [], _ => ret _ _
  | _ :: l, _ => get fun _ => thn (ite (ret _ _) (by split; exact ret _ _; exact l_before; exact fail _)) fun _ =>
      thn (l0 (n_Big rfl)) fun _ => l_sends l _
theorem l_corruption {o p t} : Lift (sCorruption cd U cap E nk cm σ o p t) 0 :=
  thn l_cut fun σ => thn (l_onX cd nk cm fun _ => x_corruption p) fun a => pt fun x => by
    by_cases c : t < x.2.L.due.length
    · exact ⟨_, fail 0, if_pos c⟩
    · exact ⟨_, thn (l_sends _ σ) fun _ => l_set _ _, if_neg c⟩
end

/-- The step for calls without a corruption. -/
noncomputable def down {τ : Type} (st : Step τ (SQA K) (SAA K)) : Step τ (SQ K) (SA K) := fun s q =>
  (st s (.q q)).bind fun r => match r.1 with | .a y => .pure (y, r.2) | _ => .zero
def liftT : Prog (SQ K ⊕ TP) (SA K ⊕ Big) α → Prog (SQA K ⊕ TP) (SAA K ⊕ Big) α
  | .ret x => .ret x
  | .ask (.inl q) k => .ask (.inl (.q q)) fun a => match a with | .inl (.a y) => liftT (k (.inl y)) | _ => Prog.fail
  | .ask (.inr p) k => .ask (.inr p) fun a => match a with | .inr b => liftT (k (.inr b)) | _ => Prog.fail
  | .coin d k => .coin d fun b => liftT (k b)
theorem liftS_E {τ : Type} (st : Step τ (SQA K) (SAA K)) (T : Prog (SQ K) (SA K) α) (s : τ) (f : α × τ → Rat) :
    ((liftS T).run st s).E f = (T.run (down st) s).E f := by
  induction T generalizing s with
  | ret x => rfl
  | coin d k ih => simp only [liftS, run, E_bind]; exact E_congr _ fun b => ih b s
  | ask q k ih =>
    simp only [liftS, run, E_bind, down]
    refine E_congr _ fun ⟨a, t⟩ => ?_
    cases a with
    | a y => simp only [E_pure]; exact ih y t
    | opened o => simp only [E_zero_dist]; exact E_run_fail _ _ _
theorem liftT_E {τ : Type} (st : Step τ (SQA K) (SAA K)) (T : Prog (SQ K ⊕ TP) (SA K ⊕ Big) α) (s : τ × Table TP Big) (f) :
    ((liftT T).run (ext (univ Big) st) s).E f = (T.run (ext (univ Big) (down st)) s).E f := by
  induction T generalizing s with
  | ret x => rfl
  | coin d k ih => simp only [liftT, run, E_bind]; exact E_congr _ fun b => ih b s
  | ask q k ih =>
    cases q with
    | inr p => simp only [liftT, run, E_bind, ext, E_map]; exact E_congr _ fun r => ih _ _
    | inl q =>
      simp only [liftT, run, E_bind, ext, E_map, down]
      refine E_congr _ fun ⟨a, t⟩ => ?_
      cases a with
      | a y => simp only [E_pure]; exact ih _ _
      | opened o => simp only [E_zero_dist]; exact E_run_fail _ _ _
theorem liftT_bud {T : Prog (SQ K ⊕ TP) (SA K ⊕ Big) α} {n : Nat} (h : Budget isR T n) : Budget isR (liftT T) n := by
  induction T generalizing n with
  | ret x => trivial
  | coin d k ih => rw [liftT]; exact fun b hb => ih b (h b hb)
  | ask q k ih =>
    cases q with
    | inr p => rw [liftT]; exact ⟨h.1, fun a => by cases a; exact bud_fail _ _; exact ih _ (h.2 _)⟩
    | inl q => rw [liftT]; exact ⟨h.1, fun a => by rcases a with (_ | _) | _; exact ih _ (h.2 _); exact bud_fail _ _; exact bud_fail _ _⟩
variable {x : SB K} {fx : β → SB K} {n : Nat}
theorem y_ret {a : β} (e : fx a = x) : LiftX (.ret a) x fx n :=
  ⟨.ret a, trivial, fun _ _ s tb f g h H _ => by simp only [run, E_pure]; exact H _ s tb (e ▸ h)⟩
theorem y_fail : LiftX Prog.fail x fx n :=
  ⟨Prog.fail, bud_fail _ _, fun _ _ _ _ _ _ _ _ _ => by rw [E_run_fail, E_run_fail]; exact Rat.le_refl⟩
theorem y_ite {p : Prop} {i : Decidable p} {a b : PX K β} (ha : LiftX a x fx n) (hb : LiftX b x fx n) : LiftX (@_root_.ite _ p i a b) x fx n := by
  split <;> assumption
theorem y_lift {T : M K α} {m : Nat} (h : Lift T m) (le : m ≤ n) {k : α × SB K → PX K β} (hk : ∀ r, LiftX (k r) r.2 fx 0) :
    LiftX ((liftS (T x)).bind k) x fx n := by
  obtain ⟨T', a, b⟩ := h
  obtain ⟨k', hk'⟩ := Classical.axiomOfChoice hk
  refine ⟨(liftT (T' x)).bind k', ((liftT_bud (a x)).bind fun r => (hk' r).1).mono le, fun τ st s tb f g h H g0 => ?_⟩
  rw [E_run_bind, E_run_bind, liftS_E, liftT_E]
  exact b τ _ x s tb _ _ h (fun v y t tb' h' => (hk' (v, y)).2 τ st t tb' f g h' H g0) fun _ => E_nonneg _ g0
theorem y_ask (q) {k : SAA K → PX K β} (hk : ∀ a, LiftX (k a) x fx n) : LiftX (.ask q k) x fx n := by
  obtain ⟨k', hk'⟩ := Classical.axiomOfChoice hk
  refine ⟨.ask (.inl q) fun a => match a with | .inl a => k' a | .inr _ => Prog.fail,
    ⟨Nat.zero_le _, fun a => by cases a; exact (hk' _).1; exact bud_fail _ _⟩, fun τ st s tb f g h H g0 => ?_⟩
  simp only [run, E_bind, ext, E_map]
  exact E_mono _ fun r => (hk' r.1).2 τ st r.2 tb f g h H g0

attribute [local irreducible] LiftX Lift sstep0 sAdv sCorruption sCut in
theorem _root_.E2E.AS.hopLift (K : Kem1) : StmtLift K := fun cd cap E np nk cm named z q => by
  have go : ∀ (U : Setup) (y : RCmd K) (l : List Party), LiftX ((liftS (sctrl cd U cap E np nk cm named z.σ y z.x)).map fun r =>
      (RAnsA.a r.1.1, { z with σ := r.1.2, x := r.2, met := l ++ z.met, t := z.t + 255 * y.isMsg })) z.x (·.2.x) (y.isRo + 86 * y.isMsg) :=
    fun U y l => y_lift (l_step np named _ y) (Nat.le_refl _) fun _ => y_ret rfl
  cases q with
  | c y =>
    refine y_ite (y_ret rfl) ?_
    cases y with
    | ro c => exact y_lift (l_adv c) (Nat.le_refl _) fun _ => y_ret rfl
    | setEk p e => exact y_ite (go ..) (y_ret rfl)
    | task p hd name per seed => exact y_ite (go ..) (y_ret rfl)
    | _ => exact go ..
  | corrupt p =>
    refine y_ite (y_ret rfl) (y_ask _ fun a => ?_)
    cases a with
    | a _ => exact y_fail
    | opened o =>
      refine y_ite (y_lift l_corruption (Nat.zero_le _) fun r => ?_) (y_lift l_cut (Nat.zero_le _) fun _ => y_ret rfl)
      split
      · exact y_ret rfl
      · exact y_fail

end E2E.AS.Li
