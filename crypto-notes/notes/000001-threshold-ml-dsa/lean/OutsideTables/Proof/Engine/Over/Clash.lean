import OutsideTables.Proof.Engine.Over.Basic
import OutsideTables.Proof.Engine.Over.Kernel
import SeedEngine.Proof.HonestStraight

/-! # Two requests under one name are a collision of the hash for names -/
noncomputable section
namespace OutsideTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over
open scoped ENNReal
namespace Clash

section General
variable {Z Y Q Q' σ α β : Type} {V : Z → Type} {R : Q → Type} {R' : Q' → Type}
theorem law_mono {o : Q → Bool} {x : Prog Q R α} {a b : ℕ} (h : Law.Calls o x a) (l : a ≤ b) : Law.Calls o x b := by
  induction x generalizing a b with
  | ret _ => trivial
  | draw m k ih => exact fun c hc => ih c (h c hc) l
  | ask z k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem law_bind {o : Q → Bool} {x : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (h : x.Calls o a) (h' : ∀ y, Law.Calls o (f y) b) :
    Law.Calls o (x >>= f) (a + b) := by
  induction x generalizing a with
  | ret y => exact law_mono (h' y) (Nat.le_add_left _ _)
  | draw m k ih => exact fun c _ => ih c (h c)
  | ask z k ih => exact ⟨h.1.trans (Nat.le_add_right _ _), fun r => law_mono (ih r (h.2 r)) (by have := h.1; omega)⟩
theorem law_serve {o : Q → Bool} {o' : Q' → Bool} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} (hk : ∀ x s, (k x s).Calls o' (o x).toNat)
    {x : Prog Q R α} {n : ℕ} (h : Law.Calls o x n) (s : σ) : Law.Calls o' (x.serve k s) n := by
  induction x generalizing n s with
  | ret _ => trivial
  | draw m f ih => exact fun c hc => ih c (h c hc) s
  | ask z f ih => exact law_mono (law_bind (hk z s) fun r => ih r.1 (h.2 r.1) r.2) (by have := h.1; omega)
variable (ν : (z : Z) → PMF (V z)) (o : Z → Bool) (f : (z : Z) → V z → Y)
theorem stays {x : Prog Z V α} {T : Tab V} {r} (hr : r ∈ (lawWith (ro ν) x T).support) (z v) (e : T z = some v) : r.2 z = some v := by
  refine lawWith_inv (Inv := fun T : Tab V => T z = some v) (fun y T e r hr => ?_) x e r hr
  obtain ⟨a, b⟩ := mem_ro ν hr
  by_cases d : z = y
  · subst d; rw [a, update_self, b v e]
  · rw [a, update_of_ne d, e]
/-- Two marked points hold values that meet under `f`. -/
def Coll (T : Tab V) : Prop := ∃ z z' v v', o z ∧ o z' ∧ z ≠ z' ∧ T z = some v ∧ T z' = some v' ∧ f z v = f z' v'
/-- The birthday bound on marked points. -/
theorem birthday {γ : ℝ≥0∞} (hγ : ∀ z y, o z → mean (ν z) (fun v => ind (f z v = y)) ≤ γ) {x : Prog Z V α} {n : ℕ} (hx : Law.Calls o x n) :
    mean (lawWith (ro ν) x fun _ => none) (fun r => ind (Coll o f r.2)) ≤ n * (n * γ) := by
  let dom (T : Tab V) : Set Z := {z | o z ∧ T z ≠ none}
  have up (T : Tab V) (z v) : dom (update T z (some v)) ⊆ if o z then insert z (dom T) else dom T := fun y hy => by
    by_cases d : y = z
    · subst d; rw [if_pos hy.1]; exact .inl rfl
    · have : y ∈ dom T := ⟨hy.1, by simpa only [update_of_ne d] using hy.2⟩
      split_ifs; exacts [.inr this, this]
  refine (mean_lawWith_le_calls (h := ro ν) (Ψ := fun T => ind (Coll o f T)) (δ := n * γ) (Inv := fun m T => (dom T).encard + m ≤ n) (c := o)
    (fun z T m l i r hr => ?_) (fun z T m l i => ?_) hx hx (by simp [dom])).trans (by rw [ind_neg (by simp [Coll]), zero_add])
  · refine le_trans ?_ i
    have := Set.encard_le_encard (up T z r.1)
    rw [(mem_ro ν hr).1]
    rcases e : o z with _ | _
    · rw [e] at this; simpa using this
    · rw [e] at this l
      calc _ ≤ (dom T).encard + 1 + (m - 1 : ℕ) := by gcongr; exacts [this.trans (Set.encard_insert_le _ _), le_rfl]
        _ = _ := by rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' (show 1 ≤ m from l)]
  rcases h : T z with _ | w
  swap
  · rw [ro_some ν h, mean_pure]; exact le_self_add
  have fin : (dom T).Finite := Set.finite_of_encard_le_coe (le_self_add.trans i)
  have card : (fin.toFinset.card : ℝ≥0∞) ≤ n := by
    have : (fin.toFinset.card : ℕ∞) ≤ n := by rw [← fin.encard_eq_coe_toFinset_card]; exact le_self_add.trans i
    exact_mod_cast this
  rw [ro_none ν h, mean_map]
  have split (v) : ind (Coll o f (update T z (some v))) ≤ ind (Coll o f T) + ind (o z ∧ ∃ y ∈ fin.toFinset, ∃ u, T y = some u ∧ f z v = f y u) := by
    refine (ind_mono fun ⟨y, y', u, u', a, a', ne, e, e', c⟩ => ?_).trans (ind_or_le _ _)
    by_cases d : y = z
    · subst d
      rw [update_of_ne ne.symm] at e'; rw [update_self] at e; cases e
      exact .inr ⟨a, y', by simp [dom, a', e'], u', e', c⟩
    · by_cases d' : y' = z
      · subst d'
        rw [update_of_ne d] at e; rw [update_self] at e'; cases e'
        exact .inr ⟨a', y, by simp [dom, a, e], u, e, c.symm⟩
      · rw [update_of_ne d] at e; rw [update_of_ne d'] at e'
        exact .inl ⟨y, y', u, u', a, a', ne, e, e', c⟩
  refine (mean_mono _ fun v _ => split v).trans ?_
  rw [mean_add, mean_const]
  gcongr
  rcases e : o z with _ | _
  · simp
  calc _ ≤ mean (ν z) fun v => ∑ y ∈ fin.toFinset, ind (∃ u, T y = some u ∧ f z v = f y u) :=
        mean_mono _ fun v _ => (ind_mono And.right).trans (ind_exists_mem_le _ _)
    _ ≤ ∑ _y ∈ fin.toFinset, γ := by
        rw [mean_sum]
        refine sum_le_sum fun y _ => ?_
        rcases c : T y with _ | u
        · simp
        · exact (mean_mono _ fun v _ => ind_mono fun ⟨u', a, b⟩ => by cases a; exact b).trans (hγ z (f y u) e)
    _ ≤ _ := by rw [sum_const, nsmul_eq_mul, Bool.toNat_true, Nat.cast_one, one_mul]; gcongr
end General

variable [Draws]
open Kernel
variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} {Cs : Finset p.Holder} {cap : ℕ} {X : F.Rules C C'} {α : Type} {key : Key}

/-! ## Requests stay filed -/
theorem list_orders (B : Book p) (j n) (g : Open p → Option (Book p)) (h : ∀ o, ∀ B' ∈ g o, B'.orders = B.orders) : (B.onList j n g).2.orders = B.orders := by
  unfold Book.onList
  rcases B.lists j n with _ | o
  · rfl
  · rcases e : g o with _ | B'
    · simp only [Option.elim, e]; rfl
    · simp only [Option.elim, e]; exact h o B' e
theorem mask_orders (gate : Prop) (k j n i) (B : Book p) : Leaves (fun r => r.2.orders = B.orders) (B.act C Cs cap gate k (.mask j n i)) := by
  simp only [Book.act]
  generalize pick k = q
  rcases B.lists j n with _ | o
  · exact rfl
  rw [Option.elim_some]
  rcases o.seeds with _ | e
  · exact rfl
  dsimp only
  split_ifs
  swap
  · exact rfl
  refine leaves_bind (leaves_true _) fun π _ => ?_
  rcases π with _ | π
  · exact rfl
  dsimp only
  generalize Book.records _ n = r
  rcases r with _ | r
  · exact rfl
  rw [Option.elim_some]
  split_ifs
  · exact leaves_map (leaves_all _ fun _ => rfl)
  · exact rfl
theorem act_orders (gate : Prop) (k) (x : OutsideTables.Call p) (hx : ∀ b y, x ≠ .order b y) (B : Book p) :
    Leaves (fun r => r.2.orders = B.orders) (B.act C Cs cap gate k x) := by
  cases x
  case order b y => exact (hx b y rfl).elim
  case mask => exact mask_orders ..
  case seeds | «open» | answer | respond | «show» =>
    refine list_orders B _ _ _ fun o B' e => ?_
    repeat' split at e
    all_goals cases e
    all_goals rfl
  case ask n i =>
    rw [Book.act]
    rcases B.records n with _ | r
    · exact rfl
    rw [Option.elim_some]
    rcases r.masks i with _ | y
    · exact rfl
    rw [Option.elim_some]
    split
    exacts [leaves_map (leaves_all _ fun _ => rfl), rfl]
  case spend j y =>
    show (Prod.snd (_, _) : Book p).orders = _
    dsimp only; split <;> rfl
  all_goals simp only [Book.act]
  all_goals repeat' split
  all_goals first | exact rfl | exact leaves_map (leaves_all _ fun _ => rfl)
theorem step_orders (gate : Prop) (x : OutsideTables.Call p) (hx : ∀ b y, x ≠ .order b y) (B : Book p) :
    Leaves (fun r => r.2.orders = B.orders) (Book.step C Cs cap gate x B) := by
  unfold Book.step
  split
  · exact act_orders gate _ x hx B
  split
  · split_ifs
    exacts [rfl, leaves_map (leaves_all _ fun _ => rfl)]
  · exact rfl
section Moves
variable {R : Rings p} {D : Finset p.Helper}
theorem booked_orders (gate : Prop) (x : OutsideTables.Call p) (hx : ∀ b y, x ≠ .order b y) (s : Desk R × Vault p) :
    Leaves (fun r => r.2.1.book.orders = s.1.book.orders) (booked C Cs cap key gate x s) :=
  leaves_map (leaves_serve (step_orders gate x hx _) _ _)
theorem sending_orders (x : OutsideTables.Call p) (hx : ∀ b y, x ≠ .order b y) (e) (s : Desk R × Vault p) :
    Leaves (fun r => r.2.1.book.orders = s.1.book.orders) (sending C Cs cap key x e s) := by
  refine leaves_bind (booked_orders True x hx s) fun r h => ?_
  dsimp only
  generalize sends _ e x _ = y
  rcases y with _ | y
  exacts [h, leaves_map (leaves_all _ fun _ => h)]
theorem move_orders (x : Move R) (h₁ : ∀ a b ν, x ≠ .hand a b ν) (h₂ : ∀ b y, x ≠ .call (.order b y)) (s : Desk R × Vault p) :
    Leaves (fun r => r.2.1.book.orders = s.1.book.orders) (move C D Cs cap key x s) := by
  obtain ⟨W, V⟩ := s
  cases x with
  | oracle z => exact leaves_map (leaves_all _ fun _ => rfl)
  | key named =>
    refine leaves_bind (booked_orders True .key nofun (W, V)) fun r h => ?_
    show Book.orders (Desk.book (ite _ _ _)) = _
    split_ifs <;> exact h
  | enrol a S =>
    simp only [move]; split_ifs
    exacts [leaves_bind (leaves_true _) fun _ _ => leaves_map (leaves_all _ fun _ => rfl), rfl]
  | hand a b ν => exact (h₁ a b ν rfl).elim
  | take j b w c => exact leaves_bind (leaves_true _) fun _ _ => booked_orders _ (.take j b w c) nofun _
  | seeds j n e => exact leaves_bind (leaves_true _) fun _ _ => booked_orders _ (.seeds j n e) nofun _
  | «show» j n i b => exact leaves_bind (leaves_true _) fun _ _ => booked_orders _ (.show j n i b) nofun _
  | answer j n i => exact leaves_map (sending_orders (.answer j n i) nofun _ _)
  | call x =>
    simp only [move]; split_ifs
    exacts [sending_orders x (fun b y e => h₂ b y (by rw [e])) 0 (W, V), rfl]
end Moves
/-- The requests and the mark for a clash stay. -/
def Same (s s' : F.Home) : Prop := s'.desk.book.orders = s.desk.book.orders ∧ (s'.clash ↔ s.clash)
theorem wired_same {Q : Type} {A : Q → Type} (x : Move F.R) (h₁ : ∀ a b ν, x ≠ .hand a b ν) (h₂ : ∀ b y, x ≠ .call (.order b y)) (s : F.Home) :
    Leaves (fun r => Same s r.2) (wired C C' Cs cap key x s : F.Code Q A _) :=
  leaves_map (leaves_mono (leaves_via (move_orders x h₁ h₂ _) _) fun _ h => ⟨h, .rfl⟩)
omit [Draws] in
theorem fold_orders (b : ℕ) (l : List ℕ) (B : Book p) : (l.foldl (fun B i => counted cap B (nameOf b i)) B).orders = B.orders := by
  induction l generalizing B with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, ih, counted]; split_ifs <;> rfl
/-- The moves that hash a request. -/
def names : Bytes ⊕ Move' F C C' → Bool
  | .inr (.engine (.hash (.name _))) | .inr (.start ..) | .inr (.join ..) => true | _ => false
variable (υ : F.Dg → F.Rounds)
theorem turn_same (x : Move' F C C') (h₁ : ∀ a y, x ≠ .start a y) (h₂ : ∀ j o, x ≠ .join j o) (s : F.Home) :
    Leaves (fun r => Same s r.2) (trimmed Cs cap true (F.runPorts C C') key υ x s) := by
  have same : Same s s := ⟨rfl, .rfl⟩
  cases x with
  | start a y => exact (h₁ a y rfl).elim
  | join j o => exact (h₂ j o rfl).elim
  | key named ring =>
    refine leaves_bind (wired_same (.key named) nofun nofun s) fun r h => ?_
    dsimp only; split
    exacts [leaves_bind (leaves_true _) fun _ _ => h, h]
  | fix k =>
    simp only [trimmed, turnBy, turn]; split_ifs
    exacts [same, leaves_map (leaves_all _ fun _ => same)]
  | read => exact same
  | draw a =>
    simp only [trimmed, turnBy, turn]; split_ifs
    exacts [same, leaves_map (leaves_all _ fun g => by dsimp only; split_ifs <;> exact same)]
  | hand a n ν =>
    simp only [trimmed, turnBy]
    rcases s.runs a n with _ | r
    · exact same
    rw [Option.elim_some]; split
    · exact same
    refine leaves_bind (leaves_true _) fun out _ => ?_
    rcases out with _ | out
    · exact same
    rw [Option.elim_some]; split
    exacts [leaves_bind (leaves_true _) fun _ _ => leaves_map (leaves_all _ fun _ => ⟨fold_orders .., .rfl⟩), ⟨fold_orders .., .rfl⟩]
  | late x =>
    have other : Leaves (fun r => Same s r.2) (turn Cs cap (F.runPorts C C') key υ (.late x) s) := by
      simp only [turn]; split_ifs with c
      exacts [wired_same x (fun _ _ _ e => by subst e; exact c) (fun _ _ e => by subst e; exact c) s, same]
    cases x
    case enrol a S =>
      simp only [trimmed, if_true]; split_ifs
      exacts [leaves_bind (leaves_true _) fun _ _ => leaves_map (leaves_all _ fun _ => same), same]
    all_goals exact other
  | engine z => exact leaves_map (leaves_all _ fun _ => same)

/-! ## The cells of names -/
def marked : Z F C C' → Bool | .inl (.inl (.name _)) => true | _ => false
def digestOf : (z : Z F C C') → ZV F C C' z → Option F.Dg | .inl (.inl (.name _)), v => some v | _, _ => none
/-- The calls that reach the hash for names. -/
def loud : ((F.setting C C').Both ⊕ Bytes) ⊕ Wire.Table F.R → Bool
  | .inl (.inl (.inl (.start ..))) | .inl (.inl (.inr (.hash (.name _)))) => true | _ => false
theorem port_calls {x : Prog (F.setting C C').Hash (Hash.Ans _) α} {n} (h : x.Calls (fun _ => true) n) : (port (F := F) x).Calls marked n := by
  exact one_mul n ▸ Prog.Calls.via (k := 1) (fun z => Prog.Calls.call_one _) h
theorem serve_calls {c : F.Code (F.setting C C').Both (Both.Ans _) α} {n} (h : c.Calls loud n) (f) : (serveRuns X c f).Calls marked n := by
  refine one_mul n ▸ Prog.Calls.serve (k := 1) ?_ h f
  rintro (((u | z) | z) | z) f
  · refine (port_calls ((Proof.functionalityCalls _ X.profile matching f).1 u)).mono ?_
    cases u <;> simp [loud]
  · cases z
    case hash z =>
      show (port ((·, f) <$> call z)).Calls _ _
      rw [port_map, port, via_call]
      refine ((Prog.Calls.call _).mono ?_).map
      cases z <;> simp [loud, marked]
    all_goals exact (port_calls ((Proof.functionalityCalls _ X.profile matching f).2 _)).mono (Nat.zero_le _)
  · exact (Prog.Calls.call_zero rfl _).map
  · exact (Prog.Calls.call_zero rfl _).map
theorem outer_calls (c : With F.R Bytes (fun _ => Out) α) : (outer c : F.Code (F.setting C C').Both (Both.Ans _) α).Calls loud 0 := by
  refine Prog.Calls.via (k := 0) (o := fun _ => false) (m := 0) ?_ (.none c 0)
  rintro (z | z) <;> exact Prog.Calls.call_zero rfl _
theorem port_call (z : (F.setting C C').Both) : (port (F := F) (call (R := Both.Ans _) z)).Calls loud (loud (.inl (.inl z))).toNat := by
  rw [port, via_call]; exact .call _
theorem turn_calls (x : Move' F C C') (s : F.Home) : (trimmed Cs cap true (F.runPorts C C') key υ x s).Calls loud (names (.inr x)).toNat := by
  have zero {β γ : Type} {x : F.Code (F.setting C C').Both (Both.Ans _) β} {f : β → F.Code (F.setting C C').Both (Both.Ans _) γ}
    (a : x.Calls loud 0) (b : ∀ y, (f y).Calls loud 0) : (x >>= f).Calls loud 0 := a.bind b
  have wire (x : Move F.R) (s : F.Home) : (wired C C' Cs cap key x s : F.Code (F.setting C C').Both (Both.Ans _) _).Calls loud 0 := (outer_calls _).map
  have table (z : Wire.Table F.R) : (look z : F.Code (F.setting C C').Both (Both.Ans _) _).Calls loud 0 := .call_zero rfl _
  cases x with
  | key named ring =>
    refine zero (wire ..) fun r => ?_
    dsimp only; split
    swap
    · trivial
    refine zero ?_ fun _ => trivial
    generalize (univ : Finset (Slot F.R × Entry)).toList = l
    induction l with
    | nil => trivial
    | cons i l ih => rw [List.forM_eq_forM, List.forM_cons, ← List.forM_eq_forM]; exact zero (port_call _) fun _ => ih
  | fix k => exact .ite trivial (.map (port_call _))
  | read => trivial
  | draw a => exact .ite trivial (.map (port_call _))
  | start a y => exact .ite (.map (port_call _)) trivial
  | hand a n ν =>
    simp only [trimmed, turnBy]
    rcases s.runs a n with _ | r
    · trivial
    refine .ite trivial (zero (port_call _) fun out => ?_)
    rcases out with _ | out
    · trivial
    · exact .ite (zero (table _) fun _ => .map (by rw [← outer_hand]; exact outer_calls _)) trivial
  | join j o => exact .ite trivial (.bind (b := 0) (port_call _) fun _ => (wire ..).map)
  | late x =>
    have other : (turn Cs cap (F.runPorts C C') key υ (.late x) s).Calls loud 0 := .ite (wire ..) trivial
    cases x
    case enrol a S =>
      simp only [trimmed, if_true]
      exact .ite (zero (table _) fun _ => .map (.map (table _))) trivial
    all_goals exact other
  | engine z =>
    refine .map ?_
    cases z
    case fix => trivial
    case enter =>
      show (port (call (R := Both.Ans _) (Sum.inl _) >>= fun _ => call (R := Both.Ans _) (Sum.inr _))).Calls _ _
      rw [port_bind]; exact zero (port_call _) fun _ => port_call _
    case hash z => cases z <;> exact port_call _
    all_goals exact port_call _

/-! ## The invariant -/
abbrev cell (o : F.Order) : Z F C C' := .inl (.inl (.name (.inl o)))
/-- Each filed request was hashed to its name, and a clash is a collision. -/
def Inv (s : F.Home) (T : Tab (ZV F C C')) : Prop :=
  (∀ b x, s.desk.book.orders b = some x → ∃ rid o, b = F.number rid ∧ x = o.toOrder ∧ T (cell o) = some rid) ∧ (s.clash → Coll marked digestOf T)
variable {s s' : F.Home} {T : Tab (ZV F C C')}
theorem Inv.later (h : Inv s T) (e : Same s s') {x : O F C C' α} {r} (hr : r ∈ (lawWith (ro ν) x T).support) : Inv s' r.2 :=
  ⟨fun b y d => let ⟨rid, o, a, b, c⟩ := h.1 b y (e.1 ▸ d); ⟨rid, o, a, b, stays ν hr _ _ c⟩,
    fun d => let ⟨z, z', v, v', a, a', ne, c, c', u⟩ := h.2 (e.2.1 d); ⟨z, z', v, v', a, a', ne, stays ν hr _ _ c, stays ν hr _ _ c', u⟩⟩
theorem Inv.file (h : Inv s T) {rid o} (e : T (cell o) = some rid) : Inv (s.file rid o) T := by
  unfold Home.file
  rcases d : s.desk.book.orders (F.number rid) with _ | x <;> simp only [d]
  · refine ⟨fun b y c => ?_, h.2⟩
    by_cases q : b = F.number rid
    · subst q; simp only [update_self, Option.some.injEq] at c; exact ⟨rid, o, rfl, c.symm, e⟩
    · exact h.1 b y (by simpa only [update_of_ne q] using c)
  · refine ⟨h.1, fun c => c.elim h.2 fun ne => ?_⟩
    obtain ⟨rid', o', a, rfl, b⟩ := h.1 _ _ d
    obtain rfl : rid = rid' := (Fintype.equivFin _).injective (Fin.ext a)
    exact ⟨cell o', cell o, _, _, rfl, rfl, fun q => ne (by cases q; rfl), b, e, rfl⟩
theorem cell_drawn (o : F.Order) {r} (hr : r ∈ (lawWith (ro ν) (port (call (Hash.name (G := F.setting C C') (.inl o)))) T).support) :
    r.2 (cell o) = some r.1 := by
  rw [port, via_call, lawWith_call] at hr
  rw [(mem_ro ν hr).1]; exact @update_self _ _ (fun _ _ => propDecidable _) ..
theorem left_inv (x : Move' F C C') (u : F.Home × (F.setting C C').Func) (h : Inv u.1 T) :
    ∀ r ∈ (lawWith (ro ν) (left Cs cap X true key υ x u) T).support, Inv r.1.2.1 r.2 := by
  obtain ⟨s, f⟩ := u
  intro r hr
  by_cases hx : (∀ a y, x ≠ .start a y) ∧ ∀ j o, x ≠ .join j o
  · exact h.later (lawWith_leaves (leaves_map (P := fun r => Same s r.2.1) (leaves_serve (turn_same υ x hx.1 hx.2 s) _ _)) T r hr) hr
  have same : Same s s := ⟨rfl, .rfl⟩
  cases x
  case key | fix | read | draw | hand | late | engine => exact (hx ⟨nofun, nofun⟩).elim
  case start a y =>
    simp only [Over.left, trimmed, turnBy, turn] at hr
    split_ifs at hr
    swap
    · exact h.later (by rw [mem_lawWith_pure.1 hr]; exact same) hr
    have e : serveRuns X (port ((F.runPorts C C').start a y)) f = port (user X.profile (.start a y ()) f) := serveRuns_user f _
    rw [serveRuns_map, Functor.map_map, e] at hr
    obtain ⟨q, hq, rfl⟩ := mem_lawWith_map.1 hr
    have now := h.later same hq
    obtain ⟨⟨_ | b, f'⟩, T'⟩ := q
    · exact now
    rcases y with o | z
    swap
    · exact now
    refine Inv.file (s := { s with runs := update s.runs a (update (s.runs a) (s.salts a) (some (b.1, o))) }) (rid := b.1) (o := o) now ?_
    simp only [user] at hq
    split at hq
    · cases mem_lawWith_pure.1 hq
    split_ifs at hq
    swap
    · cases mem_lawWith_pure.1 hq
    rw [port_bind] at hq
    obtain ⟨c, hc, hq⟩ := mem_lawWith_seq.1 hq
    have d := cell_drawn o hc
    have := mem_lawWith_pure.1 hq
    split_ifs at this
    · cases this; exact d
    · cases this
  case join j o =>
    simp only [Over.left, trimmed, turnBy, turn] at hr
    split_ifs at hr
    · exact h.later (by rw [mem_lawWith_pure.1 hr]; exact same) hr
    have e : serveRuns X (port ((F.runPorts C C').name o)) f = (·, f) <$> port (call (Hash.name (G := F.setting C C') (.inl o))) :=
      (serveRuns_adversary f _).trans (port_map ..)
    rw [serveRuns_bind, e, bind_map_left, _root_.map_bind] at hr
    obtain ⟨c, hc, hr⟩ := mem_lawWith_seq.1 hr
    have keep := wired_same (C := C) (C' := C') (Cs := Cs) (cap := cap) (key := key) (Q := (F.setting C C').Both) (A := Both.Ans _)
      (.call (.join j (F.number c.1))) nofun nofun (s.file c.1 o)
    rw [serveRuns_map, Functor.map_map] at hr
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    exact ((h.later same hc).file (cell_drawn o hc)).later (r := y) (lawWith_leaves (leaves_serve keep _ _) _ y hy) hy
end Clash
open Clash

theorem stepClash [Draws] : StepClash := by
  intro p F C C' Cs cap X P n hP
  rw [← mean_ind_true, MoulinCores.Blur.lazy_ro, mean_map, gameL]
  simp only [mean_lawWith_sample_seq]
  refine mean_le _ fun key _ => mean_le _ fun w _ => mean_le _ fun υ _ => mean_le _ fun t _ => ?_
  rw [whole_eq, mean_lawWith_seq]
  have calls : Law.Calls marked ((P w).serve (host (left Cs cap X true key υ)) ({}, first t)) n := by
    refine law_serve (o := names) ?_ (by have := hP w; unfold Names at this; convert this using 2 with z; rcases z with z | z <;> rfl) _
    rintro (z | x) u
    exacts [(Prog.Calls.call_zero rfl _).map, (serve_calls (turn_calls υ x u.1) u.2).map]
  have inv := lawWith_serve_inv (g := ro ν) (k := host (left Cs cap X true key υ)) (Inv := fun u T => Inv u.1 T) (by
    rintro (z | x) u T h r hr
    · exact h.later (by obtain ⟨q, -, rfl⟩ := mem_lawWith_map.1 hr; exact ⟨rfl, .rfl⟩) hr
    · exact left_inv υ x u h r hr) (P w) (s := ({}, first t)) (t := fun _ => none) ⟨nofun, False.elim⟩
  refine (mean_mono _ fun r hr => mean_le _ fun y hy => ind_mono fun c => (inv r hr).2 ?_).trans
    ((birthday ν marked digestOf (γ := 1 / Fintype.card F.Dg) ?_ calls).trans ?_)
  · obtain ⟨q, -, e⟩ := mem_lawWith_seq.1 hy
    rwa [mem_lawWith_pure.1 e] at c
  · rintro ((z | z) | z) y e <;> try cases e
    cases z <;> try cases e
    refine (mean_mono _ fun v _ => ind_mono fun c => ?_).trans ((mean_unif_set {v : F.Dg | some v = y} 1 ?_).trans (by rw [Nat.cast_one]))
    · exact c
    · exact Set.encard_le_one_iff.2 fun a b h h' => Option.some.inj (h.trans h'.symm)
  · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ← Nat.cast_pow, ENNReal.ofReal_natCast, Nat.cast_pow, sq, mul_one_div,
      mul_div_assoc]

end OutsideTables.Run
