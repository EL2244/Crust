import Model.AR.EnBud
import Model.AR.SimX
import Model.AX.BudL
import Model.AG.Stmt
namespace E2E.AR
open MM Fields Classical Skel Skel.Prog E2E E2E.RO E2E.PG
attribute [local irreducible] unifT
namespace En
variable {K : Kem1} {α β : Type}

/-- T stays within n, and p holds of the result and of what is left. -/
def BL {Q A : Type} (c : Q → Nat) (p : α → Nat → Prop) : Prog Q A α → Nat → Prop
  | .ret x, n => p x n
  | .ask q k, n => c q ≤ n ∧ ∀ a, BL c p (k a) (n - c q)
  | .coin d k, n => ∀ b, d.Supp b → BL c p (k b) n
section
variable {Q A Q' A' τ : Type} {c : Q → Nat} {p : β → Nat → Prop}
theorem BL.bind {p' : α → Nat → Prop} {T : Prog Q A α} {f : α → Prog Q A β} {n : Nat} (h : BL c p' T n)
    (hf : ∀ x m, p' x m → BL c p (f x) m) : BL c p (T.bind f) n := by
  induction T generalizing n with
  | ret x => exact hf x n h
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem BL.after {P : α → Prop} {T : Prog Q A α} {f : α → Prog Q A β} {k n : Nat} (h : BI c P T k) (le : k ≤ n)
    (hf : ∀ x m, P x → n ≤ m + k → BL c p (f x) m) : BL c p (T.bind f) n := by
  induction T generalizing k n with
  | ret x => exact hf x n h (by omega)
  | ask q u ih =>
    have := h.1
    exact ⟨by omega, fun a => ih a (h.2 a) (by omega) fun x m y z => hf x m y (by omega)⟩
  | coin d u ih => exact fun b hb => ih b (h b hb) le hf
theorem BL.fail {n : Nat} : BL c p (Prog.fail : Prog Q A β) n := fun b _ => b.elim
theorem BL.budget {T : Prog Q A β} {n : Nat} (h : BL c p T n) : Budget c T n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem BL.via {c' : Q' → Nat} {I : τ → Nat → Nat → Prop} {impl : τ → Q → Prog Q' A' (A × τ)}
    (hi : ∀ t q k n, c q ≤ k → I t k n → BL c' (fun r m => I r.2 (k - c q) m) (impl t q) n) {T : Prog Q A α} {k n : Nat}
    (h : Budget c T k) (t : τ) (ht : I t k n) : BL c' (fun _ _ => True) (T.via impl t) n := by
  induction T generalizing k n t with
  | ret x => trivial
  | ask q u ih => exact (hi t q k n h.1 ht).bind fun r m hr => ih r.1 (h.2 r.1) r.2 hr
  | coin d u ih => exact fun b hb => ih b (h b hb) t ht
end
def cqA (a b : Nat) : SQA K → Nat | .q x => cq a b x | .cor _ => b
def ccA (a b : Nat) : AL.CmdA → Nat | .c x => ccL a b x | .corrupt .. => b
variable {a b : Nat} {cd : Codec} {U : Setup} {cap : Caps} {E : Env} {np nk cm : Nat}
theorem BL.lift {p : α → Nat → Prop} {T : Prog (SQ K) (SA K) α} {n : Nat} (h : BL (cq a b) p T n) : BL (cqA a b) p (liftS T) n := by
  induction T generalizing n with
  | ret x => exact h
  | ask q k ih => rw [liftS]; exact ⟨h.1, fun r => by cases r with | a y => exact ih y (h.2 y) | opened => exact BL.fail⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem liftS_bi {P : α → Prop} {T : Prog (SQ K) (SA K) α} {n : Nat} (h : BI (cq a b) P T n) : BI (cqA a b) P (liftS T) n := by
  induction T generalizing n with
  | ret x => exact h
  | ask q k ih => rw [liftS]; exact ⟨h.1, fun r => by cases r with | a y => exact ih y (h.2 y) | opened => exact bi_fail _⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem liftC_bi {P : α → Prop} {T : Prog Cmd Ans α} {n : Nat} (h : BI (ccL a b) P T n) : BI (ccA a b) P (liftC T) n := by
  induction T generalizing n with
  | ret x => exact h
  | ask q k ih => rw [liftC]; exact ⟨h.1, fun r => by cases r with | a y => exact ih y (h.2 y) | opened => exact bi_fail _⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem left_budget {Q A : Type} {c : Q → Nat} {p : α → Nat → Prop} {T : Prog Q A α} {n : Nat} (h : AX.Left c p T n) : Budget c T n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b _ => ih b (h b)
theorem mb_onX {T : AK.LSt K → AK.XP K (AK.BAA K × AK.LSt K)} {p : AK.LSt K → AK.BAA K × AK.LSt K → Nat → Prop}
    (h : ∀ L, AX.Left (AK.BQX.cost hcL 0) (p L) (T L) 0) :
    MBL a b ttL (onX cd nk cm T) 0 := ⟨fun x => by
  have g := left_budget (h x.2.L)
  refine BI.map (BI.via (I := fun _ => True) (c := fun q => a * AK.BQX.cost hcL 0 q) (fun y q _ => ?_) (g.scale a) x trivial) _ fun _ _ => trivial
  cases q with
  | q u => exact (locImpl_bud cd nk cm [] y u).map _ fun _ _ => trivial
  | _ => exact fun _ _ => trivial⟩
theorem mb_adv (c : Call K) : MBL a b ttL (sAdv cd nk cm c) 0 :=
  (mb_onX fun L => AX.left_boxL (cq := hcL) (u := 0) (m := AK.BQA.cost hcL 0) ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
    fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ _ _ _ => Nat.zero_le _, fun _ _ _ _ _ _ _ => Nat.zero_le _,
    fun _ _ _ _ => by rw [Nat.zero_mul]; exact Nat.le_refl _⟩ L (.adv c) 0 0 (by rw [Nat.zero_mul]; exact Nat.le_refl _)).then fun v => by
    split
    · exact .ret trivial
    · exact .fail
theorem mb_view (s : ISt K) (P rid l) : MBL a b ttL (viewOf U s P rid l) 0 :=
  (mb_readS ..).then fun _ => (mb_each0 (fun _ => mb_look _) _).then fun _ => .ret trivial
theorem mb_patch (n : KN K) (m) : MBL a b ttL (patch n m) 0 := ⟨fun _ => trivial⟩
theorem mb_true (σ : Sh K) (o ρ) : MBL a b ttL (trueMsg U cap E σ o ρ) 0 := by
  unfold trueMsg; exact .get fun _ => (mb_view ..).then fun _ => (mb_sTags ..).then fun _ => .ret trivial
theorem mb_psi (ρ : PRec K) : MBL a b ttL (truePsi U E ρ) 0 := by
  unfold truePsi; exact .get fun _ => (mb_view ..).then fun _ => (mb_sTags ..).then fun _ => .ret trivial
theorem mb_own (σ : Sh K) (o p) : MBL a b ttL (ownAll U cap E σ o p) 0 := by
  unfold ownAll
  exact .get fun _ => (mb_each0 (fun _ => (mb_psi _).then (mb_patch _)) _).then fun _ =>
    mb_each0 (fun _ => (mb_true ..).then fun _ => (mb_patch ..).then fun _ => .ret trivial) _
theorem mb_teachO (σ : Sh K) (o l) : MBL a b ttL (teachO σ o l) 0 := by
  unfold teachO; exact (mb_each0 (fun e => by split; exact mb_learn ..; exact .fail) _).then fun _ => .ret trivial
theorem mb_cut {σ : Sh K} (hs : Ok σ) (o p) : MBL a b Ok (sCut U cap E σ o p) 0 := by
  unfold sCut; exact .get fun _ => (mb_teachO ..).then fun _ => (mb_own ..).then fun _ => .ret ⟨hs.1, hs.2⟩
theorem mb_sends (L : AK.LSt K) (l : List AK.Await) (σ : Sh K) (hs : Ok σ) :
    MBL a b Ok (sends cd U cap nk cm L l σ) (b * 1024 * l.length) := by
  induction l generalizing σ with
  | nil => exact .ret hs
  | cons e l ih =>
    refine .get fun s => MBL.seq (P := Ok) (n := b * 1024) (b * 1024 * l.length) (.ite (fun _ => .ret hs) fun _ => ?_)
      (by rw [List.length_cons, Nat.mul_succ (b * 1024)]; omega) fun σ' h' => (mb_loc0 (nhL_getBig rfl)).then fun _ => ih σ' h'
    split
    · exact .ret hs
    · exact (mb_before hs ..).mono (Nat.mul_le_mul_left b (by rcases e.w with _ | _ | _ <;> decide))
    · exact .fail
theorem bl_corruption {σ : Sh K} (hs : Ok σ) (o p) (t k n : Nat) (x : SB K) (le : k + b * 1024 * t ≤ n) :
    BL (cq a b) (fun r m => Ok r.1.2.1 ∧ k + b * 1024 * r.1.2.2 ≤ m) (sCorruption cd U cap E nk cm σ o p t x) n := by
  refine BL.after ((mb_cut hs o p).out x) (Nat.zero_le _) fun r m hr e =>
    BL.after ((mb_onX fun L => AX.left_corruption0 L p rfl rfl rfl).out r.2) (Nat.zero_le _) fun u m' _ e' => ?_
  dsimp only; split
  · exact BL.fail
  · rename_i c
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
    rw [Nat.mul_add] at le
    refine BL.after ((mb_sends _ _ _ hr).out _) (by omega) fun v m'' hv e'' => ⟨hv, ?_⟩
    show k + b * 1024 * (_ + d - _) ≤ _
    rw [Nat.add_sub_cancel_left]; omega
theorem pay {i w u v B k t n : Nat} (o : i = 0 ∨ i = 1) (uv : u + B * 255 ≤ v) (le : w + v * i ≤ k) (h : k + B * t ≤ n) (m : Nat) :
    w + u * i ≤ n ∧ (n ≤ m + (w + u * i) → k - (w + v * i) + B * (t + 255 * i) ≤ m) := by
  rw [Nat.mul_add]; rcases o with rfl | rfl <;> omega
attribute [local irreducible] sctrl sAdv sCorruption sCut in
theorem stepA_bud (named : Bool) (z : ZS K) (q : AX.RCmdA K) (k n u v : Nat) (uv : u + b * 1024 * 255 ≤ v ∧ b ≤ v)
    (go : ∀ U y, BI (cq a b) (fun r => Ok r.1.2) (sctrl cd U cap E np nk cm named z.σ y z.x) (a * y.isHash + u * y.isMsg))
    (le : a * q.cost RCmd.isHash 0 + v * q.cost RCmd.isMsg 1 ≤ k) (h : Ok z.σ ∧ k + b * 1024 * z.t ≤ n) :
    BL (cqA a b) (fun r m => Ok r.2.σ ∧ k - (a * q.cost RCmd.isHash 0 + v * q.cost RCmd.isMsg 1) + b * 1024 * r.2.t ≤ m)
      (sstepA cd cap E np nk cm named z q) n := by
  have h2 := h.2
  cases q with
  | c y =>
    simp only [AX.RCmdA.cost] at le ⊢
    have no : Ok z.σ ∧ k - (a * y.isHash + v * y.isMsg) + b * 1024 * z.t ≤ n := ⟨h.1, by omega⟩
    have g : ∀ U l, BL (cqA a b) (fun (r : AX.RAnsA K × ZS K) m => Ok r.2.σ ∧ k - (a * y.isHash + v * y.isMsg) +
        b * 1024 * r.2.t ≤ m) ((liftS (sctrl cd U cap E np nk cm named z.σ y z.x)).map fun r =>
          (.a r.1.1, { z with σ := r.1.2, x := r.2, met := l ++ z.met, t := z.t + 255 * y.isMsg })) n := fun U l => by
      have o : y.isMsg = 0 ∨ y.isMsg = 1 := by cases y <;> first | exact .inl rfl | exact .inr rfl
      exact BL.after (liftS_bi (go U y)) (pay o uv.1 le h2 0).1 fun r m hr e => ⟨hr, (pay o uv.1 le h2 m).2 e⟩
    unfold sstepA; dsimp only
    split
    · exact no
    · split
      · exact BL.after (liftS_bi ((mb_adv _).out z.x)) (Nat.zero_le _) fun r m _ e => ⟨h.1, Nat.le_trans no.2 e⟩
      · exact g ..
      · split
        · exact g ..
        · exact no
      · split
        · exact g ..
        · exact no
      · exact g ..
  | corrupt p =>
    simp only [AX.RCmdA.cost] at le ⊢
    unfold sstepA; dsimp only
    split
    · exact ⟨h.1, by dsimp only; omega⟩
    · refine ⟨show b ≤ n by omega, fun r => ?_⟩
      cases r with
      | a => exact BL.fail
      | opened o =>
        show BL _ _ _ (n - b)
        dsimp only; split
        · refine (bl_corruption h.1 o p z.t (k - b) _ z.x (by omega)).lift.bind fun r m hr => ?_
          split
          · exact ⟨hr.1, by have := hr.2; dsimp only; omega⟩
          · exact BL.fail
        · exact BL.after (liftS_bi ((mb_cut h.1 o p).out z.x)) (Nat.zero_le _) fun r m hr e => ⟨hr, by dsimp only; omega⟩
theorem sim_bud (a b : Nat) (named : Bool) (φ : α → Sh K → β) (A : AX.RAdvA K α) {qH qM : Nat}
    (hH : Budget (AX.RCmdA.cost RCmd.isHash 0) (A E) qH) (hM : Budget (AX.RCmdA.cost RCmd.isMsg 1) (A E) qM) :
    Budget (ccA a b) (simBy K cd U cap np nk cm named φ A E) (a * qH + (a * 512 + b * 2 ^ 19) * qM) := by
  refine bud_map (BI.via (I := fun _ => True) (c := cqA a b) (fun g q _ => ?_) ?_ _ trivial).budget _
  · cases q with
    | q x => exact (liftC_bi (implS_bud a b g x)).map _ fun _ _ => trivial
    | cor p => exact ⟨Nat.le_refl _, fun r => by cases r <;> first | trivial | exact bi_fail _⟩
  · refine (BL.via (I := fun (z : ZS K) k n => Ok z.σ ∧ k + b * 1024 * z.t ≤ n) (fun z q k n le hz => stepA_bud named z q k n _ _ ⟨by omega, by omega⟩
      (fun U y => (step_bud a b cd U cap E np nk cm named _ y (by cases y <;> exact hz.1)).out z.x) le hz)
      ((hH.scale a).add (hM.scale (a * 512 + b * 2 ^ 19))) { U := U }
      ⟨⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩, Nat.le_of_eq (Nat.add_zero _)⟩).budget
end En
theorem simBy_within {K : Kem1} {α β : Type} (cd U cap np nk cm named) (φ : α → Sh K → β) (A : AX.RAdvA K α) {qH qR qM qA : Nat}
    (h : AX.WithinA A qH qR qM qA) : AL.WithinI (simBy K cd U cap np nk cm named φ A) (qH + 600 * qM) (2 ^ 19 * qM) := fun E => by
  have e1 : En.ccA 1 0 = AL.CmdA.isHash := by funext q; rcases q with q | _ <;> first | rfl | (cases q <;> rfl)
  have e2 : En.ccA 0 1 = AL.CmdA.isMsg := by funext q; rcases q with q | _ <;> first | rfl | (cases q <;> rfl)
  have h1 := En.sim_bud (cd := cd) (U := U) (cap := cap) (np := np) (nk := nk) (cm := cm) 1 0 named φ A (h E).1 (h E).2.2.1
  have h2 := En.sim_bud (cd := cd) (U := U) (cap := cap) (np := np) (nk := nk) (cm := cm) 0 1 named φ A (h E).1 (h E).2.2.1
  rw [e1, Nat.one_mul, Nat.zero_mul, Nat.add_zero] at h1
  rw [e2, Nat.zero_mul, Nat.zero_add, Nat.zero_mul, Nat.zero_add, Nat.one_mul] at h2
  exact ⟨h1.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _), h2⟩
theorem refB (K : RO.Kem1) : AG.StmtRefB K (fun cd U cap np nk cm named _ A => simR K cd U cap np nk cm named A) :=
  fun cd U cap np nk cm named _ A _ _ _ _ h => by unfold simR; exact simBy_within cd U cap np nk cm named _ A h

end E2E.AR
