import Graupel.Adaptive.Keygen.Proof.Wire.KeyGame
/-! # Real messages under keys: the two games on one program -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Keyed
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream)
open Graupel.Keygen.Links (Tools Seat Order Lines Coins CoinInput)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} (K : Keys)

/-! ## The program -/
variable (Λ T N F) in
abbrev Asks (Z : Type) (V : Z → Type) := Prog ((Wire.Call (tools Λ) T N F ⊕ Names) ⊕ Z) (Two (Tamper.Named (Wire.Call.Ans (tools Λ) T N F) Names) V)
variable (Λ) in
abbrev Cells (Z : Type) (V : Z → Type) := Prog (Wire.Cell (tools Λ) ⊕ Z) (Two (Wire.Cell.Ans (tools Λ)) V)
variable (Λ T N F) in
def start : Wire.Stage (tools Λ) T N F :=
  (false, Seat.blank, (⟨fun _ _ => Sum.inl false, 0, fun _ => none⟩, fun _ => ∅), ⟨⟨Keygen.Whole.View.start.table, []⟩, blank T N, ()⟩, [])
variable (c) in
def ending (f : Forgery types) (s : Wire.Stage (tools Λ) T N F) : Wire.Code (tools Λ) Prop :=
  ((∃ i, (s.2.1 i).round = 32) ∧ ·) <$> Wire.onAsk (tools Λ) (onQuery ((model F T N).forged 4 (c.new T N F s.2.2.2.2) f s.2.2.2.1))
variable (loads) in
/-- A layer with the set of fallen parties as its state, over the answers of Wire. -/
def layered {Z : Type} {V : Z → Type} (h : (x : Call Λ T N F) → Finset Party → Asks Λ T N F Z V (x.Ans × Finset Party)) (x : Call Λ T N F)
    (u : Finset Party × Wire.Stage (tools Λ) T N F) : Cells Λ Z V (x.Ans × Finset Party × Wire.Stage (tools Λ) T N F) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (h x u.1).serve (beside Λ T N loads F) u.2
theorem played_eq {Z : Type} {V : Z → Type} (h) (A : Adversary Λ T N F) : played Λ T N loads F c (Prod.fst <$> A.serve h ∅ : Asks Λ T N F Z V _) =
    A.serve (layered loads h) (∅, start Λ T N F) >>= fun r => up Λ (ending c r.1 r.2.2) := by
  rw [played, serve_map, serve_serve_pair, Functor.map_map, bind_map_left]
  rfl
def keyed (x : Call Λ T N F) (C : Finset Party) : Asks Λ T N F Spot Spot.Ans (x.Ans × Finset Party) :=
  passing Λ T N F K C (fun x => call (Sum.inl x)) (fun k x => call (Sum.inr (Sum.inl (k, Λ.hashed x))))
    (fun k d => call (Sum.inr (Sum.inr (k, (label d).2)))) x
def named (C : Finset Party) (k : Key) (x : Keygen.Links.Input Λ.Name Λ.Hist) : (tools Λ).Paired Λ.Name Λ.Hist :=
  (if e : ((pairOf x).1 ∈ C ∨ (pairOf x).2 ∈ C) ∧ ∃ b, K.1 (pairOf x) b = k then (Sum.inl e.2.choose, pairOf x)
    else (Sum.inr k, (pairOf x).2, (pairOf x).1), x)
def looks (x : Call Λ T N F) (C : Finset Party) : Asks Λ T N F Own (fun _ => Coins) (x.Ans × Finset Party) :=
  passing Λ T N F K C (fun x => call (Sum.inl x))
    (fun k x => (·.getD 0) <$> call (Sum.inl (Sum.inl (Wire.Call.look (Λ := tools Λ) (.inl (named K C k x))))))
    (fun k d => if (label d).2.1 ∈ C ∧ (ownSpot K d).1 = k then (·.getD 0) <$> call (Sum.inl (Sum.inl (Wire.Call.look (Λ := tools Λ) (.inr d))))
      else call (Sum.inr (k, (label d).2))) x
theorem looking_eq (A : Adversary Λ T N F) : looking Λ T N F K A = Prod.fst <$> A.serve (looks K) ∅ := rfl
/-- A call of the oracle at a key that no fall has shown. -/
def Hit (x : Call Λ T N F) (C : Finset Party) : Prop := match x with
  | .pair k y => ¬ ((pairOf y).1 ∈ C ∨ (pairOf y).2 ∈ C) ∧ ∃ b, K.1 (pairOf y) b = k
  | .own k d => (label d).2.1 ∉ C ∧ (ownSpot K d).1 = k
  | _ => False

/-! ## Single calls -/
variable {K}
section
variable {Z : Type} {V : Z → Type} (s : Wire.Stage (tools Λ) T N F)
theorem serve_wire (x) : (call (Sum.inl x) : Asks Λ T N F Z V _).serve (beside Λ T N loads F) s = up Λ (Wire.answer (tools Λ) T N loads F x s) :=
  serve_call ..
theorem serve_side (z : Z) : (call (Sum.inr z) : Asks Λ T N F Z V _).serve (beside Λ T N loads F) s = (·, s) <$> call (Sum.inr z) := serve_call ..
theorem serve_look {z : Wire.Secret (tools Λ)} (e : Wire.Shown (fallen T N F s.2.2.2.1) z) :
    (call (Sum.inl (Sum.inl (Wire.Call.look z))) : Asks Λ T N F Z V _).serve (beside Λ T N loads F) s =
      .ask (.inl (.inr (.inr z))) fun y => .ret (some y, s) := by
  rw [serve_wire]
  exact congrArg (up Λ) (if_pos e)
end
theorem shown_named {C : Finset Party} {k} {x : Keygen.Links.Input Λ.Name Λ.Hist} (ne : x.1 ≠ x.2.1) :
    Wire.Shown (Λ := tools Λ) C (.inl (named K C k x)) := by
  unfold named
  split_ifs with e
  exacts [.inr e.1, .inl (min_lt_max.2 ne)]
theorem spot_named (C : Finset Party) (k) (x : Keygen.Links.Input Λ.Name Λ.Hist) : pairSpot K (named K C k x) = (k, Λ.hashed x) := by
  unfold named pairSpot
  split_ifs with e
  exacts [congrArg (·, _) e.2.choose_spec, rfl]
theorem shown_own {C : Finset Party} {d : (tools Λ).Drawn Λ.Hist} (e : (label d).2.1 ∈ C) : Wire.Shown (Λ := tools Λ) C (.inr d) := by
  cases d <;> exact e
theorem kind_label (d : (tools Λ).Drawn Λ.Hist) : kindOf (label d).2.2.2 = (label d).1 := by cases d <;> rfl
theorem keeps_up {Z α : Type} {V : Z → Type} {G : Wire.Cell (tools Λ) ⊕ Z → Prop} {P : α → Prop} {p : Wire.Code (tools Λ) α}
    (h : Keeps (fun z => G (.inl z)) P p) : Keeps G P (up (V := V) Λ p) := h.via fun _ g => ⟨g, fun _ => trivial⟩
/-- A call keeps the order, and it reads neat cells unless it hits a key. -/
theorem keeps_looks (x : Call Λ T N F) {u} (t : Tidy K u.1 u.2) :
    Keeps (fun z => Hit K x u.1 ∨ Neat K z) (fun r => Tidy K r.2.1 r.2.2) (layered loads (looks K) x u) := by
  obtain ⟨C, s⟩ := u
  have wire {y} {P} (h : Keeps (fun z => Neat K (.inl z)) P (Wire.answer (tools Λ) T N loads F y s)) :
      Keeps (fun z => Hit K x C ∨ Neat K z) P ((call (Sum.inl y) : Asks Λ T N F Own (fun _ => Coins) _).serve (beside Λ T N loads F) s) := by
    rw [serve_wire]; exact h.via fun _ g => ⟨.inr g, fun _ => trivial⟩
  unfold layered looks
  cases x with
  | move x => 
    rw [passing, serve_map]
    exact Keeps.map (P := fun r => Tidy K r.1.2 r.2) (Keeps.map (P := fun r => Tidy K C r.2) (wire (keeps_move t x)) fun _ e => e) fun _ e => e
  | stream z => 
    rw [passing, serve_map]
    exact Keeps.map (P := fun r => Tidy K r.1.2 r.2) (Keeps.map (P := fun r => Tidy K C r.2) (wire (y := .inl (.stream z)) ⟨trivial, fun _ => by exact t⟩) fun _ e => e) fun _ e => e
  | hash z => 
    rw [passing, serve_map]
    exact Keeps.map (P := fun r => Tidy K r.1.2 r.2) (Keeps.map (P := fun r => Tidy K C r.2) (wire (y := .inl (.hash z)) ⟨trivial, fun _ => by exact t⟩) fun _ e => e) fun _ e => e
  | order i o => 
    rw [passing, serve_map]
    exact Keeps.map (P := fun r => Tidy K r.1.2 r.2) (Keeps.map (P := fun r => Tidy K C r.2) (wire (keeps_order t i o)) fun _ e => e) fun _ e => e
  | names σ => 
    rw [passing, serve_map]
    exact Keeps.map (P := fun r => Tidy K r.1.2 r.2) (Keeps.map (P := fun r => Tidy K C r.2) (wire (keeps_names t σ)) fun _ e => e) fun _ e => e
  | fall j =>
    rw [passing, serve_map]
    refine ((wire (keeps_fall t j)).map (P'' := fun r => Tidy K r.1.2 r.2) ?_).map fun _ => id
    rintro ⟨_ | y, s'⟩ e <;> exact e
  | pair k y =>
    rw [passing, serve_map, serve_ite]
    split_ifs with ne
    · exact t
    rw [serve_map, serve_look s (t.2.2 ▸ shown_named ne)]
    refine ⟨or_iff_not_imp_left.2 fun no => ?_, fun _ => t⟩
    unfold named
    split_ifs with e
    exacts [.inl ⟨rfl, rfl⟩, .inr ⟨k, rfl, rfl, fun b d => no ⟨fun m => e ⟨m, b, d⟩, b, d⟩⟩]
  | own k d =>
    rw [passing, serve_map, serve_ite]
    split_ifs with e
    · rw [serve_map, serve_look s (t.2.2 ▸ shown_own e.1)]; exact ⟨.inr trivial, fun _ => t⟩
    · rw [serve_side]
      refine ⟨or_iff_not_imp_left.2 fun no d' => ?_, fun _ => t⟩
      rw [kind_label] at d'
      exact no ⟨fun m => e ⟨m, d'⟩, d'⟩

/-! ## The game under keys -/
variable (K)
def spot : Wire.Cell (tools Λ) ⊕ Own → Cell
  | .inl (.inl z) => .inl z | .inl (.inr (.inl x)) => .inr (.inl x)
  | .inl (.inr (.inr (.inl z))) => .inr (.inr (.inl (pairSpot K z))) | .inl (.inr (.inr (.inr d))) => .inr (.inr (.inr (ownSpot K d)))
  | .inr u => .inr (.inr (.inr u))
def value : (z : Wire.Cell (tools Λ) ⊕ Own) → Cell.Ans (spot K z) → Two (Wire.Cell.Ans (tools Λ)) (fun _ => Coins) z
  | .inl (.inl _) | .inl (.inr (.inl _)) | .inl (.inr (.inr (.inl _))) | .inl (.inr (.inr (.inr _))) | .inr _ => id
def reading (z : Wire.Cell (tools Λ) ⊕ Own) : Prog Cell Cell.Ans (Two (Wire.Cell.Ans (tools Λ)) (fun _ => Coins) z) :=
  .ask (spot K z) fun v => .ret (value K z v)
variable {K}
theorem up_under {α : Type} (p : Wire.Code (tools Λ) α) : (up Λ p).via (under Λ K) = (up Λ p).via (reading K) := by
  rw [up, up, via_via, via_via]
  refine congrArg (Prog.via · p) (funext ?_)
  rintro (z | x | z | d) <;> rfl
theorem over_under (x : Call Λ T N F) {u} (t : Tidy K u.1 u.2) :
    (layered loads (keyed K) x u).via (under Λ K) = (layered loads (looks K) x u).via (reading K) := by
  obtain ⟨C, s⟩ := u
  unfold layered keyed looks
  cases x with
  | pair k y =>
    rw [passing, passing, serve_map, serve_map, serve_ite, serve_ite]
    split_ifs with ne
    · rfl
    rw [serve_map, serve_look s (t.2.2 ▸ shown_named ne), serve_side]
    show Prog.ask (R := Cell.Ans) (.inr (.inr (.inl (k, Λ.hashed y)))) _ = Prog.ask (.inr (.inr (.inl (pairSpot K (named K C k y))))) _
    rw [spot_named]; rfl
  | own k d =>
    rw [passing, passing, serve_map, serve_map, serve_ite, serve_side]
    split_ifs with e
    · rw [serve_map, serve_look s (t.2.2 ▸ shown_own e.1), ← e.2]; rfl
    · rw [serve_side]; rfl
  | _ =>
    simp only [passing, serve_map, via_map]
    erw [serve_wire, serve_wire, up_under]
theorem Keeps.mem {Q α σ : Type} {R : Q → Type} {G : Q → Prop} {P : α → Prop} {p : Prog Q R α} (h : Keeps G P p)
    {g : (x : Q) → σ → PMF (R x × σ)} {s} : ∀ r ∈ (lawWith g p s).support, P r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact h
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) r hb
  | ask x k ih => intro r hr; obtain ⟨y, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih y.1 (h.2 _) r hb
theorem tidy_start : Tidy K ∅ (start Λ T N F) :=
  ⟨fun _ => rfl, fun _ => ⟨notMem_empty _, fun _ => (if_neg (notMem_empty _)).mpr (by rfl)⟩, One.fallen_first.symm⟩
variable (A : Adversary Λ T N F)
theorem keyed_law : lawWith (ro Cell.law) ((played Λ T N loads F c (Prod.fst <$> A.serve (keyed K) ∅)).via (under Λ K)) (fun _ => none) =
    lawWith (ro Cell.law) ((played Λ T N loads F c (looking Λ T N F K A)).via (reading K)) fun _ => none := by
  rw [looking_eq, played_eq, played_eq, via_bind, via_bind, lawWith_seq, lawWith_seq, via_serve, via_serve, lawWith_serve, lawWith_serve,
    lawWith_congr (Inv := fun u : (Finset Party × Wire.Stage (tools Λ) T N F) × Tab Cell.Ans => Tidy K u.1.1 u.1.2)
      (h' := Common.under (ro Cell.law) fun x u => (layered loads (looks K) x u).via (reading K))]
  · simp only [up_under]; rfl
  · exact fun x u t => by simp only [over_under x t]; rfl
  · intro x u t r hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rw [over_under x t] at hy
    exact ((keeps_looks x t).via (G' := fun _ => True) fun _ _ => keeps_all _).mem y hy
  · exact tidy_start
variable (Λ) in
abbrev joint := laws (Wire.Cell.law (tools Λ)) fun _ : Own => unif Coins
variable (loads c K) in
/-- The run of the reduction for the keys K, on one table. -/
def run := lawWith (ro (joint Λ)) (played Λ T N loads F c (looking Λ T N F K A)) fun _ => none
theorem forge_le : .ofReal (forge Λ T N loads F c A) ≤
    mean (unif Keys) fun K => mean (run loads c K A) fun r => ind (r.1 ∨ Keygen.Links.Tables.Clash (spot K) r.2) := by
  rw [forge, Env.ofReal_pr, Env.law_true]
  refine (mean_pure ..).trans_le ((mean_bind ..).trans_le (mean_mono _ fun K _ => ?_))
  refine (congrArg (mean · _) (keyed_law A)).trans_le (renamed (spot K) (value K) ?_ _)
  rintro ((z | x | z | d) | u) <;> exact PMF.map_id _

/-! ## The game of Wire -/
theorem wire_law (X : Asks Λ T N F Own (fun _ => Coins) (Forgery types)) :
    mean (lawWith (ro (Wire.Cell.law (tools Λ))) ((aside (fun _ => unif Coins) X).serve (Wire.answer (tools Λ) T N loads F) (start Λ T N F) >>=
      fun r => ending c r.1 r.2) fun _ => none) (fun r => ind r.1) =
    mean (lawWith (ro (joint Λ)) (played Λ T N loads F c X) fun _ => none) fun r => ind r.1 := by
  have e := lawWith_abs (h := Common.under (ro (joint Λ)) (beside Λ T N loads F))
    (h' := Common.under (ro (Wire.Cell.law (tools Λ))) fun x (u : Tab (fun _ : Own => Coins) × Wire.Stage (tools Λ) T N F) =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> (keeps (fun _ => unif Coins) x u.1).serve (Wire.answer (tools Λ) T N loads F) u.2)
    (fun u => (((halves u.2).1, u.1), (halves u.2).2)) (by
      rintro (x | z) ⟨s, t⟩
      · have := congrArg (PMF.map fun r => (r.1.1, (r.2.1, r.1.2), r.2.2)) (law_left (ν := Wire.Cell.law (tools Λ)) (ν' := fun _ : Own => unif Coins) (Wire.answer (tools Λ) T N loads F x s) t)
        simp only [PMF.map_comp] at this
        simp only [Common.under, keeps, serve_map, serve_call, lawWith_map, PMF.map_comp]
        exact this
      · have := congrArg (PMF.map fun r => (r.1, (r.2.1, s), r.2.2)) (ro_right (ν := Wire.Cell.law (tools Λ)) (ν' := fun _ : Own => unif Coins) z t)
        simp only [PMF.map_comp] at this
        simp only [Common.under, beside, lawWith_map, lawWith_call, PMF.map_comp]
        refine this.trans ?_
        cases m : (halves t).1 z
        · rw [ro_none _ m]; simp only [keeps, m, serve_map, serve_sample, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
        · rw [ro_some _ m]; simp only [keeps, m, serve_pure, lawWith_pure, PMF.pure_map]; rfl) X (start Λ T N F, fun _ => none)
  rw [aside, serve_map, serve_serve_pair, Functor.map_map, bind_map_left, mean_lawWith_seq, mean_lawWith_serve, played, mean_lawWith_seq,
    mean_lawWith_serve]
  erw [← e, mean_map]
  refine mean_congr _ fun r _ => ?_
  have := congrArg (mean · fun r => ind r.1) (law_left (ν := Wire.Cell.law (tools Λ)) (ν' := fun _ : Own => unif Coins) (ending c r.1 r.2.1) r.2.2)
  simp only [mean_map] at this
  exact this.symm
theorem wire_eq : .ofReal (Wire.forge (tools Λ) T N loads F c (unkeyed Λ T N F A)) =
    mean (unif Keys) fun K => mean (run loads c K A) fun r => ind r.1 := by
  rw [Wire.forge, Env.ofReal_pr, Env.law_true]
  exact (mean_pure ..).trans ((mean_lawWith_sample_seq ..).trans (mean_congr _ fun K _ => wire_law (looking Λ T N F K A)))
end Graupel.Adaptive.Keygen.Keyed
