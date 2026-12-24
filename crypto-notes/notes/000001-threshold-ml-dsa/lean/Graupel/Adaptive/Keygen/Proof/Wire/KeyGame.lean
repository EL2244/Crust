import Graupel.Adaptive.Keygen.Proof.Wire.KeyTools
import Graupel.Adaptive.Keygen.Proof.Plays.Moves
import Graupel.Adaptive.Keygen.Proof.Plays.Store
import Graupel.Keygen.Links.Proof.Tidy
/-! # Real messages under keys: the cells that the game of Wire reads -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Keyed
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream)
open Graupel.Keygen.Links (Tools Seat Order Steps Ring Lines Coins CoinInput among prim)
open Graupel.Keygen.Links.Counts (step_none step_some step_moves)
open _root_.Graupel.Adaptive.Keygen.One (fallen_corrupt signing_corrupt signing_oracle)
variable {Λ : Tools} {T N : ℕ} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} (K : Keys)

/-! ## Proper names -/
def kindOf : CoinInput → Fin 4 | .masks | .errors => 0 | .errorKey _ => 1 | .opening .. => 2 | .coinKey .. => 3
abbrev Own := Digest × Party × Digest × CoinInput
/-- A cell of a pair names one of its keys, or another key with the greater party first. A cell of the private table has no key of coins. -/
def Neat : Wire.Cell (tools Λ) ⊕ Own → Prop
  | .inl (.inr (.inr (.inl ((n, a, b), x)))) => (n.isLeft ∧ (a, b) = pairOf x) ∨ ∃ k, n = .inr k ∧ (b, a) = pairOf x ∧ ∀ e, K.1 (pairOf x) e ≠ k
  | .inr u => K.2 u.2.1 (kindOf u.2.2.2) ≠ u.1
  | _ => True
/-- The names of party i, where O is the set of its peers with keys of the coordinator. -/
def Fits (i : Party) (names : Party → Bool ⊕ Key) (O : Finset Party) : Prop := i ∉ O ∧ ∀ j,
  if j ∈ O then ∃ k, names j = .inr k ∧ ∀ e, K.1 (min i j, max i j) e ≠ k else (names j).isLeft
def Normal (w : Wire.Store (tools Λ)) : Prop := ∀ i, Fits K i (w.1.names i) (w.2 i)
def Ok (C : Finset Party) : (Oracle ⊕ Stream) ⊕ Keygen.Links.Prim (tools Λ) → Prop
  | .inr (.link i names keys) => Fits K i names {j ∈ C | keys j ≠ 0}
  | _ => True
variable {K}
theorem neat_turned {w : Wire.Store (tools Λ)} (h : Normal K w) (i j : Party) (x) (e : pairOf x = (min i j, max i j)) :
    Neat K (.inl (.inr (.inr (.inl (Wire.turned (w.2 i) ((w.1.names i j, min i j, max i j), x)))))) := by
  have mem : (min i j ∈ w.2 i ∨ max i j ∈ w.2 i) ↔ j ∈ w.2 i := (Plays.pair_mem i j).trans (or_iff_right (h i).1)
  have := (h i).2 j
  unfold Wire.turned
  dsimp only
  by_cases m : j ∈ w.2 i
  · rw [if_pos (mem.2 m)]; rw [if_pos m] at this
    obtain ⟨k, a, b⟩ := this
    exact .inr ⟨k, a, e.symm, e ▸ b⟩
  · rw [if_neg (mt mem.1 m)]; rw [if_neg m] at this
    exact .inl ⟨this, e.symm⟩
variable (K) in
def Reading (O : Finset Party) : Keygen.Links.Public ⊕ Wire.Secret (tools Λ) → Prop
  | .inr (.inl z) => Neat K (.inl (.inr (.inr (.inl (Wire.turned O z))))) | _ => True
theorem keeps_ring {w : Wire.Store (tools Λ)} (hw : Normal K w) (x : Keygen.Links.Prim (tools Λ)) (nl : ∀ i n k, x ≠ .link i n k) :
    Keeps (Reading K (w.2 (Wire.caller x))) (fun r => r.2.names = w.1.names) (Ring.answer N ∅ x w.1) := by
  have stream (i j y) (e : pairOf y = (min i j, max i j)) : Keeps (Reading K (w.2 i)) (fun _ => True) (w.1.stream ∅ i j y) := by
    unfold Ring.stream
    rw [if_neg (notMem_empty j)]
    exact ⟨neat_turned hw i j y e, fun _ => trivial⟩
  have zero (i ι d) : Keeps (Reading K (w.2 i)) (fun _ => True) (w.1.zeroShare N ∅ i ι d) := by
    refine Keeps.map (P := fun _ => True) (Keeps.each fun j => .ite (fun _ => ?_) fun _ => trivial) fun _ _ => trivial
    exact (stream i j _ (by simp [pairOf])).map fun _ _ => trivial
  cases x with
  | link => exact absurd rfl (nl _ _ _)
  | pad i => exact (zero i _ _).map fun _ _ => rfl
  | tag i j | encrypt i j => exact (stream i j _ rfl).map fun _ _ => rfl
  | test i j | decrypt i j => exact (stream i j _ (by simp [pairOf, min_comm, max_comm])).map fun _ _ => rfl
  | point i j s d => exact (stream i j _ (by cases s <;> simp [pairOf, min_comm, max_comm])).map fun _ _ => rfl
  | stored i j => exact (stream i j _ (by simp [pairOf])).map fun _ _ => rfl
  | masks | errors | coinKey | G => exact ⟨trivial, fun _ => rfl⟩
  | reveal => exact rfl
  | vow i d y =>
    simp only [Ring.answer]; split
    · exact rfl
    · exact (zero i _ _).bind fun _ _ => ⟨trivial, fun _ => ⟨trivial, fun _ => rfl⟩⟩
theorem keeps_running {α : Type} {C} {P : α → Prop} {p : Steps (tools Λ) α} (h : Keeps (Ok K C) P p) {w} (hw : Normal K w) :
    Keeps (fun z => Neat K (.inl z)) (fun r => P r.1 ∧ Normal K r.2) (Wire.running N call C p w) := by
  refine h.serve (I := Normal K) (fun x w ok hw => ?_) hw
  rcases x with (z | z) | x
  · exact ⟨trivial, fun _ => hw⟩
  · exact ⟨trivial, fun _ => hw⟩
  by_cases l : ∃ i n k, x = .link i n k
  · obtain ⟨i, names, keys, rfl⟩ := l
    intro j
    show Fits K j (update w.1.names i names j) (update w.2 i _ j)
    by_cases e : j = i
    · subst e; rw [update_self, update_self]; exact ok
    · rw [update_of_ne e, update_of_ne e]; exact hw j
  refine Keeps.map ((keeps_ring (N := N) hw x fun i n k e => l ⟨i, n, k, e⟩).via ?_) fun y e i => ?_
  · rintro (((z | z) | z) | z | z) g <;> exact ⟨g, fun _ => trivial⟩
  · have := hw i
    rw [← e] at this
    cases x <;> first | exact this | exact absurd ⟨_, _, _, rfl⟩ l

/-! ## A step links only as its order says -/
section
variable {G : (Oracle ⊕ Stream) ⊕ Keygen.Links.Prim Λ → Prop} (g : ∀ x, (∀ i n k, x ≠ .inr (.link i n k)) → G x) (s : Seat Λ)
include g
theorem calm_prim (x : Keygen.Links.Prim Λ) (e : ∀ i n k, x ≠ .link i n k) : Keeps G (fun _ => True) (prim x) :=
  ⟨g _ fun i n k c => e i n k (Sum.inr.inj c), fun _ => trivial⟩
omit g in
theorem calm_among {β : Type} [Zero β] {p : Party → Prop} {f : Party → Steps Λ β} (h : ∀ j, Keeps G (fun _ => True) (f j)) :
    Keeps G (fun _ => True) (among p f) := Keeps.each fun j => .ite (fun _ => h j) fun _ => trivial
theorem calm_tags (e) : Keeps G (fun _ => True) (s.tagsTo N e) := calm_among fun _ => calm_prim g _ fun _ _ _ => nofun
theorem calm_speak (ι) : Keeps G (fun _ => True) (s.speak T N ι) := by
  unfold Seat.speak; dsimp only; split <;> repeat' first
    | exact calm_prim g _ fun _ _ _ => nofun
    | exact calm_tags g ..
    | refine calm_among fun _ => ?_
    | refine Keeps.each fun _ => ?_
    | refine Keeps.ite (fun _ => ?_) fun _ => ?_
    | refine Keeps.map (P := fun _ => True) ?_ fun _ _ => trivial
    | refine Keeps.bind (P := fun _ => True) ?_ fun _ _ => ?_
    | exact trivial
theorem calm_hear (t p) : Keeps G (fun _ => True) (s.hear N t p) := by
  cases p <;> simp only [Seat.hear, Seat.tested, Seat.opened] <;> repeat' first
    | exact calm_prim g _ fun _ _ _ => nofun
    | refine calm_among fun _ => ?_
    | refine Keeps.each fun _ => ?_
    | refine Keeps.ite (fun _ => ?_) fun _ => ?_
    | refine Keeps.map (P := fun _ => True) ?_ fun _ _ => trivial
    | refine Keeps.bind (P := fun _ => True) ?_ fun _ _ => ?_
    | exact trivial
theorem calm_step (o : Order Λ) (link : ∀ a b n k, o = .begin a b n k → G (.inr (.link s.me n k))) :
    Keeps G (fun _ => True) (s.step T N loads o) := by
  cases o with
  | begin name past names keys =>
    unfold Seat.step; dsimp only
    refine .ite (fun _ => trivial) fun _ => ⟨link _ _ _ _ rfl, fun _ => .ite (fun _ => ?_) fun _ => (calm_speak g ..).map fun _ _ => trivial⟩
    exact ⟨g _ fun _ _ _ => nofun, fun _ => (calm_speak g ..).map fun _ _ => trivial⟩
  | reply p sealed tags =>
    rcases e : s.view.take s.round ((p.cut N).reply 0 0 0 0 0) with _ | next
    · rw [step_none _ _ e]; trivial
    rw [step_some _ _ e]
    have take : Keeps G (fun _ => True) (next.via fun z => (.ask (.inl z) .ret : Steps Λ _)) :=
      (keeps_all next).via fun z _ => ⟨g (.inl z) fun _ _ _ => nofun, fun _ => trivial⟩
    unfold Keygen.Links.Counts.finish Seat.gather Seat.store
    repeat' first
      | exact calm_prim g _ fun _ _ _ => nofun
      | exact calm_hear g ..
      | exact take
      | exact calm_speak g ..
      | exact calm_tags g ..
      | refine calm_among fun _ => ?_
      | refine Keeps.each fun _ => ?_
      | refine Keeps.ite (fun _ => ?_) fun _ => ?_
      | refine Keeps.map (P := fun _ => True) ?_ fun _ _ => trivial
      | refine Keeps.bind (P := fun _ => True) ?_ fun _ _ => ?_
      | exact trivial
end
theorem fits_proper {C : Finset Party} {i : Party} (hi : i ∉ C) {o : Order (tools Λ)} {a b n k} (e : proper K C i o = .begin a b n k) :
    Fits K i n {j ∈ C | k j ≠ 0} := by
  cases o with
  | reply => cases e
  | begin s past names keys =>
    simp only [proper, Order.begin.injEq] at e
    obtain ⟨-, -, rfl, rfl⟩ := e
    refine ⟨fun m => hi (mem_filter.1 m).1, fun j => ?_⟩
    have one : (1 : Key) ≠ 0 := fun c => by simpa using congrFun c 0
    have all (y n : Bool ⊕ Key) (hn : n = y.elim .inl fun k => if j ∉ C then .inl false else
        if e : ∃ b, K.1 (min i j, max i j) b = k then .inl e.choose else .inr k) :
        if j ∈ C ∧ (if n.isRight then (1 : Key) else 0) ≠ 0 then ∃ k, n = .inr k ∧ ∀ e, K.1 (min i j, max i j) e ≠ k else n.isLeft := by
      subst hn
      rcases y with _ | k
      · simp
      by_cases m : j ∈ C
      · by_cases c : ∃ b, K.1 (min i j, max i j) b = k
        · simp only [Sum.elim_inr, m, not_true, if_false, dif_pos c]; simp
        · simp only [Sum.elim_inr, m, not_true, if_false, dif_neg c, Sum.isRight_inr, if_true]
          rw [if_pos ⟨trivial, one⟩]; exact ⟨k, rfl, fun e d => c ⟨e, d⟩⟩
      · simp [m]
    simp only [mem_filter]
    exact all (names j) _ rfl

/-! ## One answer of Wire -/
variable (K) in
/-- The seats bear their numbers, the names are proper, and C is the set of fallen parties. -/
def Tidy (C : Finset Party) (s : Wire.Stage (tools Λ) T N F) : Prop :=
  (∀ i, (s.2.1 i).me = i) ∧ Normal K s.2.2.1 ∧ C = fallen T N F s.2.2.2.1
theorem keeps_ask {α : Type} {P : α → Prop} {p : Keygen.Code α} (h : Leaves P p) :
    Keeps (fun z => Neat (Λ := Λ) K (.inl z)) P (Wire.onAsk (tools Λ) p) := (keeps_leaves h).via fun _ _ => ⟨trivial, fun _ => trivial⟩
variable {C : Finset Party} {s : Wire.Stage (tools Λ) T N F} (t : Tidy K C s)
include t
theorem keeps_move (x) : Keeps (fun z => Neat K (.inl z)) (fun r => Tidy K C r.2) (Wire.answer (tools Λ) T N loads F (.inl (.move x)) s) := by
  obtain ⟨b, s, w, g, l⟩ := s
  refine .ite (fun op => Keeps.map (P := fun r => fallen T N F r.2.1 = fallen T N F g) (keeps_ask ?_) fun _ e => ⟨t.1, t.2.1, t.2.2.trans e.symm⟩)
    fun _ => t
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact fun _ => rfl
  · rw [Plays.signing_step]; exact Hop.leaves_map _ fun o => Plays.fallen_put i r x g o
  · exact op.elim
  · exact x.elim
theorem keeps_order (i o) : Keeps (fun z => Neat K (.inl z)) (fun r => Tidy K C r.2)
    (Wire.answer (tools Λ) T N loads F (.inl (.order i (proper K C i o))) s) := by
  obtain ⟨b, s, w, g, l⟩ := s
  obtain ⟨me, normal, rfl⟩ := t
  refine .ite (fun _ => ⟨me, normal, rfl⟩) fun hi => Keeps.map (keeps_running (P := fun y => y.2.2.me = i) ?_ normal) fun y e => ⟨fun j => ?_, e.2, ?_⟩
  · refine ((calm_step (fun x e => ?_) (s i) _ fun _ _ _ _ e => ?_).and (G' := fun _ => True) (P' := fun y => y.2.2.me = i) ?_).mono fun _ e => e.2
    · rcases x with x | x
      · trivial
      · cases x <;> first | trivial | exact absurd rfl (e _ _ _)
    · rw [show (s i).me = i from me i]; exact fits_proper (Plays.mem_honest.1 (not_not.1 hi)).2 e
    · rcases step_moves (T := T) (N := N) (loads := loads) (s i) (proper K _ i o) with e | e
      · rw [e]; exact me i
      · exact (keeps_leaves e.2).mono fun _ e => e.1.trans (me i)
  · dsimp only
    by_cases c : j = i
    · rw [c, update_self]; exact e.1
    · rw [update_of_ne c]; exact me j
  · dsimp only; cases y.1.2.1 <;> rfl
theorem keeps_fall (j) : Keeps (fun z => Neat K (.inl z)) (fun r => Tidy K (if r.1.isSome then insert j C else C) r.2)
    (Wire.answer (tools Λ) T N loads F (.inl (.fall j)) s) := by
  obtain ⟨b, s, w, g, l⟩ := s
  refine .ite (fun _ => t) fun _ => ?_
  rw [signing_corrupt]
  split_ifs
  · exact ⟨t.1, t.2.1, (congrArg (insert j) t.2.2).trans (fallen_corrupt g j).symm⟩
  · exact t
theorem keeps_names (σ) : Keeps (fun z => Neat K (.inl z)) (fun r => Tidy K C r.2) (Wire.answer (tools Λ) T N loads F (.inr σ) s) := by
  obtain ⟨b, s, w, g, l⟩ := s
  exact .ite (fun _ => t) fun _ _ _ => t
end Graupel.Adaptive.Keygen.Keyed
