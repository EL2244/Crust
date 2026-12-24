import OneOracle.Count
import Model.PM.Case
/-! The solver of the strong form reads the table a bounded number of times. -/
namespace Threshold.Moulin.OneOracle
open Skel Skel.Q Skel.Dist Classical E2E E2E.QM E2E.PF2 E2E.PM Quant Quant.Cnt
open Lighter (CallS Got)
open Sig.Encode (sigC)

section
variable {Q A Q' A' α τ : Type} {g : Q → Nat} {sm : Prop} {m : α → Nat} {k j : Nat}
theorem sum_cap (f : α → Nat) (c : Nat) : ∀ l : List α, (∀ x ∈ l, f x ≤ c) → (l.map f).sum ≤ c * l.length
  | [], _ => Nat.zero_le _
  | x :: l, h => by
    have := sum_cap f c l fun y hy => h y (List.mem_cons_of_mem _ hy); have := h x List.mem_cons_self
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; omega
theorem prod_eq {f f' : Nat → Dist α} (e : Nat → α) : ∀ l : List Nat, (∀ a ∈ l, f a = f' a) → prodF f e l = prodF f' e l
  | [], _ => rfl
  | a :: l, h => by rw [prodF, prodF, h a List.mem_cons_self, prod_eq e l fun b hb => h b (List.mem_cons_of_mem _ hb)]
theorem RP.test (l : List Cnt.Key) {p : Sb → Prop} {i : ∀ sb, Decidable (p sb)} (h : ∀ sb sb' : Sb, (∀ z ∈ l, sb z = sb' z) → p sb → p sb')
    {F G : Prog Q A α} (hF : RP g sm m k fun _ => F) (hG : RP g sm m k fun _ => G) :
    RP g sm m (k + l.length) fun sb => @_root_.ite _ (p sb) (i sb) F G := by
  rw [show (fun sb => @_root_.ite _ (p sb) (i sb) F G) = fun sb => (fun x : Prop => if x then F else G) (p sb) from funext fun sb => by congr]
  exact RP.peeks l (v := p) (fun a b e => propext ⟨h a b e, h b a fun z hz => (e z hz).symm⟩) (K := fun _ x => if x then F else G)
    fun x => .ite hF hG
theorem RP.last {T : Sb → Prog Q A α} (h : RP none' False none' k T) {c : Q → Nat} (hb : ∀ sb, (T sb).Budget c j)
    {f : Sb → τ → Q → Prog Q' A' (A × τ)} (Φ : τ → Nat) (hf : ∀ t q, RP none' True (fun r => Φ r.2) (Φ t + c q) (f · t q)) (t : τ) :
    RP none' True (fun r => Φ r.2) (k + j + Φ t) fun sb => (T sb).via (f sb) t := by
  induction h generalizing j t f with
  | ret x => exact .ret (x, t) (Nat.le_add_left ..)
  | @ask k q _ _ ih =>
    have := (hb sb0).1
    exact .more (((hf t q).frame (k + (j - c q))).bind fun r => .more (ih r.1 (fun sb => (hb sb).2 r.1) hf r.2) (by simp only [none']; omega)) (by omega)
  | coin d _ ih => exact .coin d fun b x => ih b x (fun sb => hb sb b x) hf t
  | more _ l ih => exact .more (ih hb hf t) (by omega)
  | read c' _ ih =>
    exact .more (.read c' fun s => ih s (fun _ => hb _) (f := fun sb => f (setAt sb c' s)) (fun t q => (hf t q).set c' s) t) (by omega)
  | _ => exact False.elim ‹_›
end
theorem hashAll_rp (l : List Bytes) : RP none' True List.length l.length fun _ => Lighter.Layer.hashAll l := by
  induction l with
  | nil => exact .ret [] (Nat.le_refl _)
  | cons x l ih => exact .ask x fun y => (ih.frame 1).map (y :: ·) fun _ => Nat.le_refl _

variable (xa : Rho → Mat) (A : Mat)
attribute [local irreducible] Lighter.Layer.select Lighter.Layer.points MM.FinT.elems KL unifT unifP prodF
theorem block_dp (t D R f x) : DP (fun b => 2 * held (tab 32 fun a => rawOf (b a))) 3072 fun sb =>
    KL.records (ball xa sb) A t (fun _ => D) R f x fun _ => false := by
  refine .bind _ fun ys hy => .bind D fun o _ => ?_
  have l : ∀ a ∈ List.range 32, (ys a).length = 32 := fun a ha => iid_length _ _ (prodF_supp hy a ha)
  refine .more (DP.loc (k := 2048) ((List.range 32).flatMap fun a => keysOf KL (ys a)) (fun sb sb' e => prod_eq _ _ fun a ha => ?_)
    fun sb b hb => ?_) ?_
  · have p : KL.pairOf (ball xa sb) (ys a) = KL.pairOf (ball xa sb') (ys a) := by
      unfold Lighter.Layer.pairOf; rw [sel_loc KL xa _ _ _ fun z hz => e z (List.mem_flatMap.2 ⟨a, ha, hz⟩)]
    rcases o a with ⟨v, _ | ⟨j, Z⟩⟩ <;> simp only [Lighter.Layer.post, p]
  · have := sum_cap (fun a => (rawOf (b a)).ys.length) 32 (List.range 32) fun a ha => by
      have s := prodF_supp hb a ha
      rw [if_neg Bool.false_ne_true] at s
      generalize o a = u at s
      rcases u with ⟨v, _ | ⟨j, Z⟩⟩ <;> obtain ⟨w, -, e⟩ := supp_map s <;> rw [e] <;> exact Nat.le_of_eq (l a ha)
    rw [List.length_range] at this
    simp only [held, tab, List.map_map, Function.comp_def]; omega
  · have := sum_cap (fun a => (keysOf KL (ys a)).length) 32 (List.range 32) fun a ha => by rw [keysOf, List.length_map, l a ha]
    rw [List.length_range] at this
    rw [List.length_flatMap]; omega
theorem playM_rp (μ live j l τ) : RP none' True (fun r => wt r.1.back) (held (l.map (·.2)) + 32 * l.length) fun sb =>
    playM srcH (ball xa sb) A μ live j l τ := by
  induction l generalizing live j τ with
  | nil => exact .ret _ (Nat.le_refl _)
  | cons x l ih =>
    obtain ⟨p, g⟩ := x
    simp only [playM]
    refine .coin _ fun d _ => .ite .fail ?_
    have n : (KL.pointsAt A μ (fun i => g.w i + p.2.2 i) d).length ≤ 32 := points_len KL A LF.KL_fit ..
    generalize KL.pointsAt A μ (fun i => g.w i + p.2.2 i) d = pts at n
    have a : RP none' True List.length (32 + if live then g.ys.length else 0) fun _ =>
        if (live && g.o.isSome) = true then .ret g.ys else if live = true then srcH.live (p.1, p.2.1) g.ys pts else srcH.other pts := by
      have b : ∀ k, RP none' True List.length (32 + k) fun _ => Lighter.Layer.hashAll pts := fun k => .more (hashAll_rp pts) (by omega)
      cases live
      · exact b _
      · exact .ite (.ret _ (Nat.le_add_left ..)) (b _)
    refine .more ((a.frame (held (l.map (·.2)) + 32 * l.length + if live then 0 else g.ys.length)).bind fun ys => .coin _ fun v _ =>
      .more (RP.sel KL xa (k := held (l.map (·.2)) + 32 * l.length + if live then 0 else g.ys.length) ys (C := fun sb o =>
        (playM srcH (ball xa sb) A μ (live && g.o.isNone && o.isSome) (j + 1) l (Lighter.plant pts ys τ)).map fun r =>
          ((⟨d :: r.1.ds, r.1.tbl, o.isSome && r.1.ok, v :: r.1.v, if live && g.o.isSome then g.o.map (j, ·) else r.1.o,
            if live then r.1.back else ((p.1, p.2.1), g) :: r.1.back⟩ : Lighter.Played),
            if live && g.o.isSome then (⟨μ, fun i => g.w i + p.2.2 i, d, ys⟩ : Plant) :: r.2 else r.2))
        fun o => ((ih ..).frame _).map _ fun r => ?_) (by omega)) ?_
    · cases live <;> simp [wt, held]; omega
    · cases live <;> simp [held] <;> omega
attribute [local irreducible] playM Lighter.Layer.records in
theorem srv_rp (ka H t) (s : SM) (q : CallS) : RP none' True (fun r => pot r.2.1) (pot s.1 + cS q) fun sb =>
    srv srcH (ball xa sb) A true ka (KL.simLaws (ball xa sb) A H t) s q := by
  cases q with
  | base c =>
    cases c with
    | hash x =>
      simp only [srv]
      split
      · exact .ret _ (Nat.le_add_right ..)
      · exact .ask x fun _ => .ret _ (Nat.le_add_right ..)
    | key => refine .ret _ ?_; split <;> exact Nat.le_add_right ..
    | convert V => exact .ite (.coin _ fun _ _ => .ret _ (Nat.le_add_right ..)) (.ret _ (Nat.le_add_right ..))
    | sample row f x v =>
      simp only [srv, Lighter.Layer.simLaws]
      split
      · refine .ite (.more (DP.coin ((block_dp xa A ..).frame (pot s.1)) fun b => ?_) (by simp only [cS]; omega)) (.ret _ (Nat.le_add_right ..))
        generalize (tab 32 fun a => rawOf (b a)) = gs
        refine .more (RP.test (k := held gs + pot s.1) (gs.flatMap fun g => keysOf KL g.ys) (fun sb sb' e h => h.imp_right (.imp fun g h => ⟨h.1, ?a⟩)) .fail
          (.ret _ ?b)) (by simp only [List.length_flatMap, keysOf, List.length_map, held]; omega)
        case a =>
          obtain ⟨m, u⟩ := h
          unfold Twice at u ⊢
          rwa [List.map_congr_left (f := KL.chal (ball xa sb')) (g := KL.chal (ball xa sb)) fun y hy => congrArg
            (fun s => Env.sib ⟨xa, fun _ => s⟩ ((bytesOf y).take KL.hc)) (e _ (List.mem_flatMap.2 ⟨g, m, List.mem_map_of_mem hy⟩)).symm]
        case b =>
          have : wt (gs.zipIdx.map fun g => ((s.1.blocks, g.2), g.1)) = held gs := by
            unfold wt; rw [List.map_map]; exact congrArg held (List.zipIdx_map_fst ..)
          simp only [pot, Lighter.Layer.stock, wt_append, this]; omega
      · exact .ret _ (Nat.le_add_right ..)
    | _ => exact .coin _ fun _ h => by cases supp_pure h; exact .ret _ (Nat.le_add_right ..)
  | phase μ l =>
    simp only [srv]
    split
    · next gs pool e =>
      split
      · next h =>
        have := take_le e; have := zip_le l gs; have := List.length_zip (l₁ := l) (l₂ := gs)
        refine .more (((playM_rp xa A μ true 0 (l.zip gs) _).frame (wt pool + (s.1.phases.map ph).sum)).map _ fun r => ?_)
          (by simp only [pot, cS]; omega)
        cases r.1.ok <;> simp [pot, ph]; omega
      · exact .ret _ (Nat.le_add_right ..)
    · exact .ret _ (Nat.le_add_right ..)
  | test p =>
    refine .coin _ fun _ h => ?_
    cases supp_pure h
    refine .ret _ ?_
    split
    · next v o b e => have := sum_set e (.tested o b); simp only [pot, ph] at *; omega
    · exact Nat.le_add_right ..
  | release p =>
    refine .coin _ fun _ h => ?_
    cases supp_pure h
    refine .ret _ ?_
    split
    · next o b e => have := sum_set e .done; simp only [pot, ph, wt_append] at *; omega
    · exact Nat.le_add_right ..
theorem pickM_loc (k μ l pl) (sb sb' : Sb) (h : ∀ z ∈ l.map fun σ => keyAt (sigC σ), sb z = sb' z) :
    pickM ⟨xa, sb⟩ k μ l pl = pickM ⟨xa, sb'⟩ k μ l pl := by
  have c : ∀ σ ∈ l, Env.sib ⟨xa, sb⟩ (sigC σ) = Env.sib ⟨xa, sb'⟩ (sigC σ) := fun σ m =>
    congrArg (fun s => Env.sib ⟨xa, fun _ => s⟩ (sigC σ)) (h _ (List.mem_map_of_mem m))
  have w : ∀ σ ∈ l, sigW1 ⟨xa, sb⟩ k σ = sigW1 ⟨xa, sb'⟩ k σ := fun σ m => by unfold sigW1; rw [c σ m]
  unfold pickM
  dsimp only
  generalize tags (cutA (xa k.ρ)) pl = τ
  rw [List.map_congr_left (l := l) (g := fun σ => (σ, look τ (bytesOf μ ++ Sig.Encode.w1Encode ((sigW1 ⟨xa, sb'⟩ k σ).getD fun _ _ => 0))))
    fun σ m => by rw [w σ m]]
  generalize e : (l.map fun σ => (σ, look τ (bytesOf μ ++ Sig.Encode.w1Encode ((sigW1 ⟨xa, sb'⟩ k σ).getD fun _ _ => 0)))) = tg
  have i : ∀ x ∈ tg, x.1 ∈ l := fun x m => by obtain ⟨σ, a, rfl⟩ := List.mem_map.1 (e ▸ m); exact a
  split
  · next x u => have a := i x (List.mem_of_find?_eq_some u); unfold solOf; rw [w _ a, c _ a]
  · cases u : meet [] (tg.map fun x => ((x.2.getD (0, 0)).1, x.1, (x.2.getD (0, 0)).2)) with
    | none => simp only [Option.map_none]
    | some r =>
      obtain ⟨-, _, a, b⟩ := E2E.PM.Ca.meet_some (R := fun _ _ => True) (P := fun x => x.2.1 ∈ l) u (List.pairwise_of_forall fun _ _ => trivial) nofun
        fun x m => by obtain ⟨y, a, rfl⟩ := List.mem_map.1 m; exact i y a
      simp only [Option.map_some, sisOf, c _ a, c _ b]
variable (H : AnaL) (ρ : Rho) (sd : Nat → Nat) (m : Nat → Int) (n : Nat)
attribute [local irreducible] srv Lighter.Layer.simLaws in
theorem srvT_rp {α : Type} (t s) {T : FS α} {k : Nat} (h : T.Budget cS k) :
    RP none' True (fun r => pot r.2.1) (pot s.1 + k) fun sb => T.via (srvT H ⟨xa, sb⟩ ρ sd m srcH true t) s :=
  .more (RP.last (f := fun sb => srvT H ⟨xa, sb⟩ ρ sd m srcH true t) (RP.const (k := 0) T) (fun _ => h) (fun s : SM => pot s.1)
    (srv_rp xa (cutA (xa ρ)) (.key sd (fun _ => 0) m) H.ana.toSims (vq (t.getD · 0))) s) (by omega)
attribute [local irreducible] srvT funW pickM
theorem funM_rp (s q) : RP none' True (fun r => pot r.2.2.2.1) (pot s.2.2.1 + 4096 * Q2.isMsg q) (funM H ⟨xa, ·⟩ ρ sd m n s q) := by
  have go := fun ot : Option (List Fields.Fq) => (srvT_rp xa H ρ sd m (ot.getD []) s.2.2 (funW_bud ρ n (xa ρ) (ot.getD []) s.2.1 q)).lift.map
    (m' := fun r : A2 × Option (List Fields.Fq) × SW × SM => pot r.2.2.2.1) (fun r => (r.1.1, ot, r.1.2, r.2)) fun _ => Nat.le_refl _
  unfold funM
  dsimp only
  split
  · refine .ask _ fun a => ?_
    cases a with
    | inl _ => exact .dead
    | inr t => exact go (some t)
  · exact go _
theorem endM_rp (t e o s) : RP none' True none' (pot s.1 + (cutS o.2).length) (endM H ⟨xa, ·⟩ ρ sd m t e o s) := by
  cases e with
  | none => exact .fail
  | some e =>
    simp only [endM, Prog.map]
    exact .more (((srvT_rp xa H ρ sd m t s (upH_bud (muProg ⟨ρ, moveT (xa ρ) t e⟩ o.1))).frame (cutS o.2).length).bind fun r =>
      .more (RP.peeks (k := 0) _ (pickM_loc xa ⟨ρ, moveT (xa ρ) t e⟩ r.1 (cutS o.2) r.2.2) (K := fun _ x => .ret x)
        fun x => .ret x (Nat.le_refl _)) (by rw [List.length_map]; omega)) (by omega)
end Threshold.Moulin.OneOracle
