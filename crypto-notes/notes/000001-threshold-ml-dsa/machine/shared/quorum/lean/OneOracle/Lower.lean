import OneOracle.LowerA
import Model.QL.OutD
import Model.QM.HopF
/-! The records and the phases read the table a bounded number of times; what is kept of a nonce carries credit. -/
namespace Threshold.Moulin.OneOracle
open Skel Skel.Q Skel.Dist Classical E2E E2E.QM E2E.PF2 Quant Quant.Cnt
open Lighter (Got Pool Ph PS Flat Rec Call CallS Laws takeAll ysLaw)
variable (K : Lighter.Layer) (xa : Rho → Mat) (A : Mat)

abbrev ball (sb : Sb) : Lighter.Ball := Env.sib ⟨xa, sb⟩
def keysOf (ys : List Y) : List Cnt.Key := ys.map fun y => keyAt ((bytesOf y).take K.hc)
theorem sel_loc (ys : List Y) (sb sb' : Sb) (h : ∀ z ∈ keysOf K ys, sb z = sb' z) : K.select (ball xa sb) ys = K.select (ball xa sb') ys := by
  unfold Lighter.Layer.select
  rw [List.map_congr_left (f := K.chal (ball xa sb)) (g := K.chal (ball xa sb')) fun y hy =>
    congrArg (fun s => Env.sib ⟨xa, fun _ => s⟩ ((bytesOf y).take K.hc)) (h _ (List.mem_map_of_mem hy))]
attribute [local irreducible] Lighter.Layer.select Lighter.Layer.points MM.FinT.elems
theorem DP.sel {α : Type} {m : α → Nat} {k : Nat} (ys : List Y) {C : Sb → Option Lighter.Two → Dist α} (h : ∀ x, DP m k (C · x)) :
    DP m (k + ys.length) fun sb => C sb (K.select (ball xa sb) ys) :=
  .more (DP.peeks (keysOf K ys) (sel_loc K xa ys) h) (by simp [keysOf])
theorem RP.sel {Q B α : Type} {m : α → Nat} {k : Nat} (ys : List Y) {C : Sb → Option Lighter.Two → Prog Q B α}
    (h : ∀ x, RP none' True m k (C · x)) : RP none' True m (k + ys.length) fun sb => C sb (K.select (ball xa sb) ys) :=
  .more (RP.peeks (keysOf K ys) (sel_loc K xa ys) h) (by simp [keysOf])
theorem points_len (hK : K.Fit) (μ w) : (K.points A μ w).length ≤ 32 := by
  unfold Lighter.Layer.points; rw [List.length_map]; exact (hK.2 _ _).1

theorem records_dp (t D R f x void) : DP none' 1024 fun sb => K.records (ball xa sb) A t (fun _ => D) R f x void := by
  refine .bind _ fun ys hy => .bind D fun o _ => DP.prod (k := 32) _ (List.range 32) fun a ha => ?_
  have l : (ys a).length = 32 := iid_length _ _ (prodF_supp hy a ha)
  refine .more (DP.loc (k := 0) (keysOf K (ys a)) (fun sb sb' e => ?_) fun _ _ _ => Nat.zero_le _) (by simp [keysOf, l])
  have p : K.pairOf (ball xa sb) (ys a) = K.pairOf (ball xa sb') (ys a) := by unfold Lighter.Layer.pairOf; rw [sel_loc K xa _ _ _ e]
  rcases o a with ⟨v, _ | ⟨j, Z⟩⟩ <;> simp only [Lighter.Layer.post, p]
variable (H : Lighter.Sims) (t : Lighter.Vq) (sd tt : Nat → Nat)
noncomputable abbrev low (sb : Sb) := K.serve (ball xa sb) A sd tt (K.simLaws (ball xa sb) A H t)
def cL : Call → Nat | .sample .. => 1024 | .opn .. => 32 | _ => 0
attribute [local irreducible] Lighter.Layer.records in
theorem low_rp (hK : K.Fit) (φ : Flat Rec) (q : Call) : RP none' True none' (cL q) (low K xa A H t sd tt · φ q) := by
  cases q with
  | sample row f x void =>
    refine DP.coin (m := none') ?_ fun _ => .ret _ (Nat.le_refl _)
    simp only [Lighter.Layer.stepR, Lighter.Layer.simLaws]
    split
    · split
      · exact (records_dp K xa A ..).map _ fun _ => Nat.le_refl _
      · exact .pure _ (Nat.zero_le _)
    · exact .pure _ (Nat.zero_le _)
  | opn i a μ wa =>
    refine DP.coin (m := none') ?_ fun _ => .ret _ (Nat.le_refl _)
    simp only [Lighter.Layer.stepR, Lighter.Layer.selOf]
    split
    · next ys w v o _ =>
      have l := points_len K A hK μ fun i => w i + wa i
      generalize K.points A μ (fun i => w i + wa i) = pts at l
      split
      · exact .zero
      · refine .more (DP.sel K xa (k := 0) (ys.take pts.length) (C := fun _ p => let sel := if pts.Nodup then p else none
          .pure (Lighter.Ans.w w, Flat.put { φ with tbl := Lighter.plant pts ys φ.tbl, used := μ :: φ.used } i a
            (.opened sel v (if sel = none then none else o)))) fun _ => .pure _ (Nat.le_refl _)) ?_
        simp only [List.length_take, cL]; omega
    · exact .pure _ (Nat.zero_le _)
  | _ => exact .of_eq fun _ => by simp only [low, Lighter.Layer.serve, Lighter.Layer.stepR, Lighter.Layer.simLaws]
attribute [local irreducible] Lighter.Layer.serve
theorem all_low (hK : K.Fit) (l : List Bytes) (φ) : RP none' True (fun r => 2 * r.1.length) (2 * l.length) fun sb =>
    (Lighter.askAll l).via (low K xa A H t sd tt sb) φ := by
  induction l generalizing φ with
  | nil => exact .ret _ (Nat.le_refl _)
  | cons x l ih =>
    simp only [Lighter.askAll, Lighter.hashC, Prog.bind, Prog.via, Prog.map]
    refine .more (((low_rp K xa A H t sd tt hK φ (.hash x)).frame (2 * l.length + 2)).bind fun r => ?_) (by simp only [cL, List.length_cons]; omega)
    obtain ⟨a, φ'⟩ := r
    cases a <;> try exact .dead
    simp only [Prog.bind, prog_via_bind]
    exact .more (((ih φ').frame 2).bind fun r => .ret _ (by simp only [List.length_cons]; omega)) (by omega)
theorem fetch_low (hK : K.Fit) (y i a φ) : RP none' True (fun r => r.1.ys.length) 96 fun sb =>
    (K.fetch (ball xa sb) A y i a).via (low K xa A H t sd tt sb) φ := by
  simp only [Lighter.Layer.fetch, Prog.via]
  refine .more (((low_rp K xa A H t sd tt hK φ _).frame 64).bind fun r => ?_) (Nat.le_refl _)
  obtain ⟨b, φ'⟩ := r
  cases b <;> try exact .dead
  rename_i w
  simp only [prog_via_bind]
  have l := points_len K A hK (Lighter.muAt y (32 * i + a)) fun i => w i + 0
  refine .more ((all_low K xa A H t sd tt hK _ φ').bind fun r => .more (RP.sel K xa (k := r.1.length) r.1 (C := fun sb p =>
    (match p with
      | none => (.ret ⟨w, r.1, (0, 0), none⟩ : Prog Call Lighter.Ans Got)
      | some c => .ask (.test i a c) fun z => match z with
        | .scalars v v' => .ask (.release i a) fun z => match z with
          | .out o => .ret ⟨w, r.1, (v, v'), o⟩
          | _ => .fail
        | _ => .fail).via (low K xa A H t sd tt sb) r.2) fun p => ?_) (by omega)) (by omega)
  cases p with
  | none => exact .ret _ (Nat.le_refl _)
  | some c =>
    refine .more (((low_rp K xa A H t sd tt hK r.2 (.test i a c)).frame r.1.length).bind fun z => ?_) (by simp [cL])
    obtain ⟨b, φ₂⟩ := z
    cases b <;> try exact .dead
    refine .more (((low_rp K xa A H t sd tt hK φ₂ (.release i a)).frame r.1.length).bind fun z => ?_) (by simp [cL])
    obtain ⟨b, φ₃⟩ := z
    cases b <;> try exact .dead
    exact .ret _ (Nat.le_add_left ..)
def held (gs : List Got) : Nat := (gs.map (·.ys.length)).sum
attribute [local irreducible] Lighter.Layer.fetch in
theorem turn_low (hK : K.Fit) (y i) (l : List Nat) (φ) : RP none' True (fun r => held r.1) (96 * l.length) fun sb =>
    (Lighter.inTurn (K.fetch (ball xa sb) A y i) l).via (low K xa A H t sd tt sb) φ := by
  induction l generalizing φ with
  | nil => exact .ret _ (Nat.le_refl _)
  | cons a l ih =>
    simp only [Lighter.inTurn, Prog.map, prog_via_bind]
    exact .more (((fetch_low K xa A H t sd tt hK y i a φ).frame (96 * l.length)).bind fun r => .more (((ih r.2).frame r.1.ys.length).bind
      fun s => .ret _ (by simp only [held, List.map_cons, List.sum_cons]; omega)) (by omega)) (by rw [List.length_cons]; omega)

def wt (p : Pool Got) : Nat := held (p.map (·.2))
theorem wt_append (p p' : Pool Got) : wt (p ++ p') = wt p + wt p' := by simp [wt, held]
def ph : Ph → Nat | .fixed _ _ b => wt b | .tested _ b => wt b | .done => 0
def pot (σ : PS Got Ph) : Nat := wt σ.pool + (σ.phases.map ph).sum
theorem wt_filter (p : Pool Got) (j) : wt (p.filter (·.1 ≠ j)) + ((p.lookup j).map (·.ys.length)).getD 0 ≤ wt p := by
  have f : ∀ p : Pool Got, wt (p.filter (·.1 ≠ j)) ≤ wt p := fun p => by
    induction p with
    | nil => exact Nat.le_refl _
    | cons x p ih => rw [List.filter_cons]; split <;> simp only [wt, held, List.map_cons, List.sum_cons] at ih ⊢ <;> omega
  induction p with
  | nil => exact Nat.le_refl _
  | cons x p ih =>
    obtain ⟨i, g⟩ := x
    have := f p
    by_cases e : j = i
    · subst e; simp [wt, held] at this ⊢; omega
    · have e' : (j == i) = false := beq_eq_false_iff_ne.2 e
      simp [wt, held, List.lookup_cons, e', Ne.symm e] at ih ⊢; omega
theorem take_le {l p gs p'} (h : takeAll l p = some (gs, p')) : held gs + wt p' ≤ wt p := by
  induction l generalizing p gs with
  | nil => cases h; simp [held]
  | cons j l ih =>
    obtain ⟨n, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨a, b⟩, e', h⟩ := Option.map_eq_some_iff.1 h
    cases h
    have := ih e'; have := wt_filter p j
    simp only [e, held, List.map_cons, List.sum_cons, Option.map_some, Option.getD_some] at *; omega
theorem zip_le (l : List Lighter.Pos) (gs : List Got) : held ((l.zip gs).map (·.2)) ≤ held gs := by
  induction l generalizing gs with
  | nil => exact Nat.zero_le _
  | cons x l ih => cases gs with
    | nil => exact Nat.le_refl _
    | cons g gs => have := ih gs; simp only [held, List.zip_cons_cons, List.map_cons, List.sum_cons] at *; omega
theorem sum_set {l : List Ph} {p x} (h : l[p]? = some x) (y) : ((l.set p y).map ph).sum + ph x = (l.map ph).sum + ph y := by
  induction l generalizing p with
  | nil => cases h
  | cons z l ih => cases p with
    | zero => cases h; simp only [List.set_cons_zero, List.map_cons, List.sum_cons]; omega
    | succ p => have := ih (p := p) h; simp only [List.set_cons_succ, List.map_cons, List.sum_cons]; omega
attribute [local irreducible] Lighter.Layer.pointsAt in
theorem play_dp (μ live j l τ) : DP (fun r => wt r.back) (held (l.map (·.2)) + 32 * l.length) fun sb => K.play (ball xa sb) A μ live j l τ := by
  induction l generalizing live j τ with
  | nil => exact .pure _ (Nat.le_refl _)
  | cons x l ih =>
    obtain ⟨p, g⟩ := x
    simp only [Lighter.Layer.play]
    refine .bind _ fun d _ => ?_
    split
    · exact .zero
    refine .bind _ fun u hu => .more (DP.sel K xa (k := held (l.map (·.2)) + 32 * l.length + if live then 0 else g.ys.length) u.1
      (C := fun sb o => (K.play (ball xa sb) A μ (live && g.o.isNone) (j + 1) l
        (Lighter.plant (K.pointsAt A μ (fun i => g.w i + p.2.2 i) d) u.1 τ)).map fun r =>
        (⟨d :: r.ds, r.tbl, o.isSome && r.ok, u.2 :: r.v, if live && g.o.isSome then g.o.map (j, ·) else r.o,
          if live then r.back else ((p.1, p.2.1), g) :: r.back⟩ : Lighter.Played)) fun o => ((ih ..).frame _).map _ fun r => ?_) ?_
    · cases live <;> simp [wt, held]; omega
    · cases live with
      | true => cases supp_pure hu; simp [held]; omega
      | false =>
        rw [if_neg Bool.false_ne_true, Lighter.fresh] at hu
        generalize unifNat _ = D at hu
        obtain ⟨ys, h1, h2⟩ := supp_bind hu
        obtain ⟨v, -, h2⟩ := supp_bind h2
        obtain ⟨v', -, rfl⟩ := supp_map h2
        have := iid_length _ _ h1
        simp [held, this]; omega
def cS : CallS → Nat | .base (.sample ..) => 4096 | .phase .. => 640 | _ => 0
attribute [local irreducible] Lighter.Layer.play Lighter.inTurn in
theorem star_rp (hK : K.Fit) (ka y) (σ : PS Got Ph) (φ) (q : CallS) : RP none' True (fun r => pot r.1.2) (pot σ + cS q) fun sb =>
    (K.serveS (ball xa sb) A ka y σ q).via (low K xa A H t sd tt sb) φ := by
  cases q with
  | base c =>
    cases c with
    | hash x =>
      simp only [Lighter.Layer.serveS]
      split
      · exact .ret _ (Nat.le_add_right ..)
      · simp only [Lighter.hashC, Prog.map, Prog.bind, Prog.via]
        refine .more (((low_rp K xa A H t sd tt hK φ (.hash x)).frame (pot σ)).bind fun r => ?_) (by simp [cL])
        obtain ⟨a, φ'⟩ := r
        cases a <;> first | exact .dead | exact .ret _ (Nat.le_add_left ..)
    | key => refine .ret _ ?_; split <;> exact Nat.le_add_right ..
    | convert V =>
      simp only [Lighter.Layer.serveS]
      split
      · exact .more (((low_rp K xa A H t sd tt hK φ (.convert V)).frame (pot σ)).bind fun r => .ret _ (Nat.le_add_left ..)) (by simp [cL])
      · exact .ret _ (Nat.le_add_right ..)
    | sample row f x v =>
      simp only [Lighter.Layer.serveS, Prog.via]
      refine .more (((low_rp K xa A H t sd tt hK φ (.sample row f x fun _ => false)).frame (pot σ + 3072)).bind fun r => ?_) (by simp only [cL, cS]; omega)
      obtain ⟨a, φ'⟩ := r
      cases a <;> try exact .ret _ (Nat.le_trans (Nat.le_add_right (pot σ) 3072) (Nat.le_add_left ..))
      simp only [Prog.map, prog_via_bind]
      refine .more (((turn_low K xa A H t sd tt hK y σ.blocks _ φ').frame (pot σ)).bind fun r => .ret _ ?_) (by rw [List.length_range]; omega)
      have : wt (r.1.zipIdx.map fun g => ((σ.blocks, g.2), g.1)) = held r.1 := by
        unfold wt; rw [List.map_map]; exact congrArg held (List.zipIdx_map_fst ..)
      simp only [pot, Lighter.Layer.stock, wt_append, this]; omega
    | _ => exact .coin _ fun _ h => by cases supp_pure h; exact .ret _ (Nat.le_add_right ..)
  | phase μ l =>
    refine DP.coin (m := fun r => pot r.2) ?_ fun _ => .ret _ (Nat.le_refl _)
    simp only [Lighter.Layer.inner]
    split
    · next gs pool e =>
      split
      · next h =>
        have := take_le e; have := zip_le l gs; have := List.length_zip (l₁ := l) (l₂ := gs)
        refine .more (((play_dp K xa A μ true 0 (l.zip gs) _).frame (wt pool + (σ.phases.map ph).sum)).map _ fun r => ?_)
          (by simp only [pot, cS]; omega)
        cases r.ok <;> simp [pot, ph]; omega
      · exact .pure _ (Nat.le_add_right ..)
    · exact .pure _ (Nat.le_add_right ..)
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
end Threshold.Moulin.OneOracle
