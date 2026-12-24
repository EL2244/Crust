import MoulinMajority.Sealed.Adaptive.OnBytes.Same.Proof.Desk
import MoulinMajority.Sealed.Adaptive.OnBytes.Same.Proof.Wires
/-! # Values at points, orders and steps on bytes -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Function Common Common.Threshold Common.Hop Moulin.Proof
open MoulinMajority.Adaptive.Sessions
variable {G : Setup} {C : Finset (Party G)} {V α α' β β' Q Q' Z Z' : Type} {R : Q → Type} {R' : Q' → Type} {W : Z → Type} {W' : Z' → Type}

namespace AtTables
variable {q : Q → Q'} {r : ∀ x, R' (q x) → R x} {f : β → β'} {g : α → α'}
theorem of {p p'} (h : Carries q r f p p') : AtTables q r f p p' := fun e => by
  rw [h.1, carried, fixed_map]; clear h
  refine congrArg (PMF.map f) ?_
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext ih)
  | ask x k ih => exact ih _
theorem bind {p p'} {k : α → Prog Q R β} {k' : α' → Prog Q' R' β'} (hp : AtTables q r g p p') (hk : ∀ a, AtTables q r f (k a) (k' (g a))) :
    AtTables q r f (p >>= k) (p' >>= k') := fun e => by
  rw [fixed_bind, fixed_bind, hp e, PMF.bind_map, PMF.map_bind]; exact congrArg _ (funext fun a => hk a e)
theorem map {p p'} {k : α → β} {k' : α' → β'} (hp : AtTables q r g p p') (hk : ∀ a, f (k a) = k' (g a)) : AtTables q r f (k <$> p) (k' <$> p') :=
  hp.bind fun a => of (.pure (hk a))
/-- Calls that are answered by programs that agree at each table. -/
theorem via {z : Z → Z'} {w : ∀ x, W' (z x) → W x} {p p'} (hp : Carries q r f p p') {h : (x : Q) → Prog Z W (R x)} {h' : (x : Q') → Prog Z' W' (R' x)}
    (hh : ∀ x, AtTables z w id (h x) (r x <$> h' (q x))) : AtTables z w f (p.via h) (p'.via h') := by
  rw [hp.1]; clear hp
  induction p with
  | ret a => exact of (.pure rfl)
  | draw d k ih => exact fun e => (congrArg d.bind (funext fun b => ih b e)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    have := (hh x).bind (f := f) (k := fun y => (k y).via h) (k' := fun y => (carried q r f (k y)).via h') ih
    rwa [bind_map_left] at this
theorem lifted {p p'} (h : AtTables q r f p p') : AtTables (Sum.map q id) (downCall r) f (onOracles p) (onOracles p') := fun e => by
  have low {Q α : Type} {R : Q → Type} (e : (x : Q ⊕ Empty) → Two R (fun _ => Unit) x) (p : Prog Q R α) : fixed e (onOracles p) = fixed (fun x => e (.inl x)) p := by
    induction p with
    | ret a => rfl
    | draw d k ih => exact congrArg d.bind (funext ih)
    | ask x k ih => exact ih _
  rw [low, low]; exact h _
/-- Where neither program draws, the values agree. -/
theorem eval {p p'} (h : AtTables q r f p p') (n : NoDraw p) (n' : NoDraw p') (e) : eval e p' = f (eval (fun x => r x (e (q x))) p) := by
  have := h e
  rw [fixed_eval _ n, fixed_eval _ n', PMF.pure_map] at this
  exact (PMF.mem_support_pure_iff ..).1 (this ▸ (PMF.mem_support_pure_iff ..).2 rfl)
end AtTables
theorem noDraw_list {ι : Type} {p : ι → Prog Q R α} (h : ∀ j, NoDraw (p j)) (l : List ι) : NoDraw (l.mapM p) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact noDraw_bind (h a) fun _ => noDraw_bind ih fun _ => trivial
theorem eval_list {ι : Type} (e) (p : ι → Prog Q R α) (l : List ι) : eval e (l.mapM p) = l.map fun j => eval e (p j) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, eval_bind, ih, eval_pure, List.map_cons]
theorem fixed_reads {ι : Type} (e) (w : Q) (l : List ι) (one : ι → Bool → Prog Q R β) (n : ∀ u h, NoDraw (one u h)) (k : R w → List (β × β) → α) :
    fixed e (Prog.ask w .ret >>= fun y => l.mapM (fun u => Prod.mk <$> one u false <*> one u true) >>= fun v => pure (k y v)) =
      .pure (k (e w) (l.map fun u => (eval e (one u false), eval e (one u true)))) := by
  rw [fixed_eval]
  · simp only [eval_bind, eval_list, eval_map, eval_pure, eval_ask, eval_ret, seq_eq_bind_map]
  · exact noDraw_bind (noDraw_call w) fun _ => noDraw_bind (noDraw_list (fun u => noDraw_bind (noDraw_map _ (n u false)) fun _ => noDraw_map _ (n u true)) l) fun _ => trivial
theorem getD_idxOf {ι : Type} [BEq ι] [LawfulBEq ι] {l : List ι} {u : ι} (m : u ∈ l) (f : ι → α) (d) : (l.map f).getD (l.idxOf u) d = f u := by
  have := List.idxOf_lt_length_of_mem m
  simp [List.getD_eq_getElem?_getD, this]

variable (N : Setting G V) (driver : MoulinMajority.Sessions.Driver (G.static C) V)
theorem up_input (x : MoulinMajority.Sealed.OnBytes.Point (G.static C)) : N.input x.up = (N.static C driver).input x := by
  rcases x with (_ | _ | _ | _ | _) | ⟨_, _ | ⟨_, _, _, _ | _⟩ | ⟨_ | _, _⟩⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _⟩ | _ <;> rfl
theorem up_streamIn (rk) (a b : Party G) (u : MoulinMajority.Use) (h) : streamIn rk a b u.up h = MoulinMajority.Sealed.OnBytes.streamIn (G := (G.static C)) rk a b u h := by
  cases u <;> cases h <;> rfl
theorem streams_same (rk a b) : AtTables upOctet downOctet id ((N.static C driver).value (.streams rk a b))
    (downPoint (C := C) (.streams rk a b) <$> N.value (.streams rk a b)) := by
  rw [Setting.value, MoulinMajority.Sealed.OnBytes.Setting.value]
  by_cases c : N.Names [a, b]
  swap; · rw [if_neg c, if_neg (show ¬ (N.static C driver).Names [a, b] from c)]; exact .of ⟨rfl⟩
  rw [if_pos c, if_pos (show (N.static C driver).Names [a, b] from c)]
  intro e
  refine ((fixed_map ..).trans (congrArg (PMF.map _) (fixed_reads e (.inr (.inr (.streams rk a b))) uses (fun u h => (streamIn rk a b u h).elim (pure none) fun f =>
      (fun y => some fun n : Fin (2 ^ 21) => Stream.draw (fun k => bytesOf f y k) (modulus h) n) <$> fn f) (fun u h => ?_) _))).trans
    (Eq.trans ?_ (congrArg (PMF.map _) (fixed_reads _ (.inr (.inr (.streams rk a b))) MoulinMajority.uses (fun u h => (MoulinMajority.Sealed.OnBytes.streamIn (G := (G.static C)) rk a b u h).elim (pure none) fun f =>
      (fun y => some fun n : Fin (2 ^ 21) => Stream.draw (fun k => MoulinMajority.Sealed.OnBytes.bytesOf f y k) (modulus h) n) <$> MoulinMajority.Sealed.OnBytes.fn f) (fun u h => ?_) _)).symm)
  · cases streamIn rk a b u h
    exacts [trivial, fun _ => trivial]
  swap
  · cases MoulinMajority.Sealed.OnBytes.streamIn (G := (G.static C)) rk a b u h
    exacts [trivial, fun _ => trivial]
  refine (PMF.pure_map ..).trans ((congrArg PMF.pure (funext₂ fun u n => ?_)).trans (PMF.pure_map ..).symm)
  dsimp only [downPoint, id]
  rw [getD_idxOf (l := uses) (Finset.mem_toList.2 (Finset.mem_univ _)), getD_idxOf (l := MoulinMajority.uses) (Finset.mem_toList.2 (Finset.mem_univ _)), up_streamIn, up_streamIn]
  cases MoulinMajority.Sealed.OnBytes.streamIn (G := (G.static C)) rk a b u false <;> cases MoulinMajority.Sealed.OnBytes.streamIn (G := (G.static C)) rk a b u true <;> rfl
/-- Away from the streams under run keys the calls are the same one by one. -/
theorem value_carries (x : MoulinMajority.Sealed.OnBytes.Point (G.static C)) (n : ∀ rk a b, x ≠ .streams rk a b) : Carries upOctet downOctet id ((N.static C driver).value x) (downPoint x <$> N.value x.up) := by
  have other (cut : ∀ u, downPoint x (x.up.cut u) = x.cut u) : Carries upOctet downOctet id
      (((N.static C driver).input x).elim (MoulinMajority.Sealed.OnBytes.spare x) fun f => (fun y => x.cut (MoulinMajority.Sealed.OnBytes.bytesOf f y)) <$> MoulinMajority.Sealed.OnBytes.fn f)
      (downPoint x <$> (N.input x.up).elim (spare x.up) fun f => (fun y => x.up.cut (bytesOf f y)) <$> fn f) := by
    rw [up_input N driver]
    cases (N.static C driver).input x
    · exact ⟨rfl⟩
    · exact ⟨congrArg (Prog.ask _) (funext fun y => congrArg Prog.ret (cut _))⟩
  rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  case streams => exact (n _ _ _ rfl).elim
  case dither =>
    refine Carries.back (f := id) ?_ fun _ => rfl
    exact .ite .rfl (fun _ => Carries.each (g := id) fun _ => ⟨rfl⟩) fun _ => ⟨rfl⟩
  all_goals exact other fun _ => rfl
theorem value_same (x : MoulinMajority.Sealed.OnBytes.Point (G.static C)) : AtTables upOctet downOctet id ((N.static C driver).value x) (downPoint x <$> N.value x.up) := by
  cases x with
  | streams rk a b => exact streams_same N driver rk a b
  | _ => exact .of (value_carries N driver _ nofun)
theorem oracle_same (z : MoulinMajority.Sealed.OnBytes.Oracle (G.static C)) : AtTables upOctet downOctet id ((N.static C driver).oracle z) (downOracle z <$> N.oracle (upOracle z)) := by
  cases z with
  | inl z => exact .of ⟨rfl⟩
  | inr x => exact value_same N driver x
theorem order_same (pub b) : Carries upOctet downOctet (·.up) ((N.static C driver).order pub b) (N.order (pub.map (·.up)) b.up) := by
  cases b with
  | «open» p task period seed =>
    simp only [MoulinMajority.Sealed.OnBytes.Bid.up, Setting.order, MoulinMajority.Sealed.OnBytes.Setting.order, up_settingTask N driver]
    rcases decodeParts task with _ | parts
    · exact .pure rfl
    simp only [Option.bind_some]
    rcases (N.static C driver).task pub parts with _ | _ | _ | _
    case some.batch => exact .next ⟨rfl⟩ fun _ => .next ⟨rfl⟩ fun _ => .pure (apply_ite MoulinMajority.Sealed.OnBytes.Order.up ..)
    all_goals exact .pure rfl
  | _ => exact .pure rfl
/-- The order for a command or a bid. -/
theorem bidden_same (l : MoulinMajority.Sessions.Shares (G.static C)) (x : Command (oldTypes C V) ⊕ MoulinMajority.Sealed.OnBytes.Bid) : Carries upOctet downOctet upGiven
    (x.elim (pure ∘ .inl) fun b => .inr <$> (N.static C driver).order (l.map (·.2.1)) b)
    ((upBidden x).elim (pure ∘ .inl) fun b => .inr <$> N.order ((upKept l).map (·.2.1)) b) := by
  cases x with
  | inl x => exact .pure rfl
  | inr b => rw [up_pub]; exact (order_same N driver _ b).map fun _ => rfl
/-- The step of a machine on an order, over Hash, XOF and PRF. -/
theorem octets_same (i l keys hedge) (d : MoulinMajority.Sealed.OnBytes.Desk (G.static C) V) (x) : AtTables upOctet downOctet upStepped
    (((d.step i (N.static C driver).form l x).via (MoulinMajority.Sealed.OnBytes.Want.real i keys hedge)).via (N.static C driver).oracle)
    (((d.up.step i N.form (upKept l) (upGiven x)).via (Want.real i keys hedge)).via N.oracle) :=
  .via (played_same (static_matches N driver) i l keys hedge d x) (oracle_same N driver)
theorem bytes_step_same (i n x) (s : (MoulinMajority.Sealed.OnBytes.onBytes (N.static C driver)).State) : AtTables (Sum.map upOctet id) (downCall downOctet) upMoved
    ((MoulinMajority.Sealed.OnBytes.onBytes (N.static C driver)).step i n x () s) ((onBytes N).step i n (upBidden x) () (upStore s.1, s.2.up)) :=
  .lifted ((AtTables.of (bidden_same N driver s.1.1 x)).bind fun o => (octets_same N driver i s.1.1 s.1.2.1 s.1.2.2 s.2 o).map fun _ => rfl)
/-- The step as the game serves it, where z and z' are the values beside the machines. -/
theorem served_same (i n x) (s : (MoulinMajority.Sealed.OnBytes.onBytes (N.static C driver)).State) (bad bad' z z') : AtTables upOctet downOctet (fun y => (upMoved y.1, z'))
    (((MoulinMajority.Sealed.OnBytes.onBytes (N.static C driver)).step i n x () s).serve ((MoulinMajority.Sealed.OnBytes.onBytes (N.static C driver)).link bad i) z)
    (((onBytes N).step i n (upBidden x) () (upStore s.1, s.2.up)).serve ((onBytes N).link bad' i) z') := by
  have low {β : Type} (p : MoulinMajority.Sealed.OnBytes.Octets (G.static C) β) : (onOracles p).serve ((MoulinMajority.Sealed.OnBytes.onBytes (N.static C driver)).link bad i) z = (·, z) <$> p := by
    induction p with
    | ret a => rfl
    | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  have low' {β : Type} (p : Octets G β) : (onOracles p).serve ((onBytes N).link bad' i) z' = (·, z') <$> p := by
    induction p with
    | ret a => rfl
    | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  refine fun e => (congrArg (fixed e) (low' _)).trans (Eq.trans ?_ (congrArg (fun p => PMF.map _ (fixed _ p)) (low _)).symm)
  refine AtTables.map (g := upMoved) ?_ (fun _ => by rfl) e
  exact (AtTables.of (bidden_same N driver s.1.1 x)).bind fun o => (octets_same N driver i s.1.1 s.1.2.1 s.1.2.2 s.2 o).map fun _ => rfl
end MoulinMajority.Adaptive.Sealed.OnBytes
