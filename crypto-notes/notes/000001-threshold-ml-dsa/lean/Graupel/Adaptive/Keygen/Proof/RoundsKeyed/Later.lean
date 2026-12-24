import Graupel.Adaptive.Keygen.Statement.RoundsKeyed
import Graupel.Adaptive.Keygen.Proof.Wire.KeyLaws
/-! # All rounds under keys: the cells that the later rounds read -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsKeyed
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Links (Seat Order Steps Ring)
open Graupel.Keygen.Links.Counts (step_moves)
open Keyed (Keeps pairOf kindOf keeps_all keeps_leaves calm_step)
open Rounds (Joint)
open _root_.Graupel.Adaptive.Keygen.One (fallen_corrupt signing_corrupt)
set_option exponentiation.threshold 512

/-! ## Calls and results along all paths that have a chance -/
section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {G : Q → Prop} {G' : Q' → Prop} {P : α → Prop} {P' : β → Prop} {p : Prog Q R α}
def Stays (G : Q → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw l k => ∀ b ∈ l.support, Stays G P (k b)
  | .ask x k => G x ∧ ∀ r, Stays G P (k r)
theorem stays (h : Keeps G P p) : Stays G P p := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Stays.bind {f : α → Prog Q R β} (h : Stays G P p) (hf : ∀ a, P a → Stays G P' (f a)) : Stays G P' (p >>= f) := by
  show Stays G P' (p.bind f)
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Stays.map {f : α → β} (h : Stays G P p) (hf : ∀ a, P a → P' (f a)) : Stays G P' (f <$> p) := h.bind hf
theorem Stays.mono {P₂ : α → Prop} (h : Stays G P p) (e : ∀ a, P a → P₂ a) : Stays G P₂ p := by simpa using h.map (f := id) e
theorem Stays.ite {c : Prop} {_ : Decidable c} {q : Prog Q R α} (h : c → Stays G P p) (h' : ¬ c → Stays G P q) : Stays G P (ite c p q) := by
  split_ifs with e; exacts [h e, h' e]
theorem Stays.via {g : (x : Q) → Prog Q' R' (R x)} (h : Stays G P p) (e : ∀ x, G x → Stays G' (fun _ => True) (g x)) : Stays G' P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact (e x h.1).bind fun r _ => ih r (h.2 r)
theorem Stays.serve {I : σ → Prop} {g : (x : Q) → σ → Prog Q' R' (R x × σ)} (h : Stays G P p)
    (e : ∀ x s, G x → I s → Stays G' (fun r => I r.2) (g x s)) {s : σ} (hs : I s) : Stays G' (fun r => P r.1 ∧ I r.2) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact ⟨h, hs⟩
  | draw l k ih => exact fun b m => ih b (h b m) hs
  | ask x k ih => exact (e x s h.1 hs).bind fun r m => ih r.1 (h.2 r.1) m
theorem Stays.weaken {G₂ : Q → Prop} (h : Stays G P p) (e : ∀ x, G x → G₂ x) : Stays G₂ P p := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact ⟨e x h.1, fun r => ih r (h.2 r)⟩
theorem Stays.mem (h : Stays G P p) {g : (x : Q) → σ → PMF (R x × σ)} {s} : ∀ r ∈ (lawWith g p s).support, P r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact h
  | draw l k ih => intro r hr; obtain ⟨b, m, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b m) r hb
  | ask x k ih => intro r hr; obtain ⟨y, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih y.1 (h.2 _) r hb
theorem Stays.table {ν : (z : Q) → PMF (R z)} (h : Stays G P p) {t : Tab R} (ht : ∀ z, t z ≠ none → G z) :
    ∀ r ∈ (lawWith (ro ν) p t).support, P r.1 ∧ ∀ z, r.2 z ≠ none → G z := by
  induction p generalizing t with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨h, ht⟩
  | draw l k ih => intro r hr; obtain ⟨b, m, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b m) ht r hb
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    refine ih y.1 (h.2 _) (fun z m => ?_) r hb
    rw [(mem_ro ν hy).1] at m
    by_cases e : z = x
    · exact e ▸ h.1
    · rw [update_of_ne e] at m; exact ht z m
end

/-! ## Proper names -/
variable {T N : ℕ} {J : Joint N} {m : ℕ} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} (K : Keys m)
/-- A cell names a key of its pair or another key. In the later rounds the other keys stand with the greater party first. -/
def Neat : Inner J m ⊕ Own → Prop
  | .inl (.inl (.inr (.inr (.inl ((a, p), x))))) => (a.isLeft ∧ p = pairOf x) ∨ ∃ k, a = .inr k ∧ p.swap = pairOf x ∧ ∀ e, K.1 (pairOf x) e ≠ k
  | .inl (.inr ((a, p), y)) => p = (min y.2.1 y.2.2.1, max y.2.1 y.2.2.1) ∧ (a.isLeft ∨ ∃ k, a = .inr k ∧ ∀ e, K.1 (between y) e ≠ k)
  | .inr u => K.2 u.2.1 (kindOf u.2.2.2) ≠ u.1
  | _ => True
def Fits (i : Party) (names : Party → Naming m) (O : Finset Party) : Prop := i ∉ O ∧ ∀ j,
  if j ∈ O then ∃ k, names j = .inr k ∧ ∀ e, K.1 (min i j, max i j) e ≠ k else (names j).isLeft
def Normal (w : Wire.Store (joint J m).late) : Prop := ∀ i, Fits K i (w.1.names i) (w.2 i)
def Ok (C : Finset Party) : (Oracle ⊕ Keygen.Whole.Stream) ⊕ Keygen.Links.Prim (joint J m).late → Prop
  | .inr (.link i names keys) => Fits K i names {j ∈ C | keys j ≠ 0}
  | _ => True
abbrev Tidied (z : Wire.Cell (joint J m).late) : Prop := Neat (J := J) K (.inl (.inl z))
variable {K}
theorem neat_turned {w : Wire.Store (joint J m).late} (h : Normal K w) (i j : Party) (x) (e : pairOf x = (min i j, max i j)) :
    Tidied K (.inr (.inr (.inl (Wire.turned (w.2 i) ((w.1.names i j, min i j, max i j), x))))) := by
  have mem : (min i j ∈ w.2 i ∨ max i j ∈ w.2 i) ↔ j ∈ w.2 i := (Plays.pair_mem i j).trans (or_iff_right (h i).1)
  have := (h i).2 j
  unfold Wire.turned
  dsimp only
  by_cases l : j ∈ w.2 i
  · rw [if_pos (mem.2 l)]; rw [if_pos l] at this
    obtain ⟨k, a, b⟩ := this
    exact .inr ⟨k, a, e.symm, e ▸ b⟩
  · rw [if_neg (mt mem.1 l)]; rw [if_neg l] at this
    exact .inl ⟨this, e.symm⟩
variable (K) in
def Reading (O : Finset Party) : Keygen.Links.Public ⊕ Wire.Secret (joint J m).late → Prop
  | .inr (.inl z) => Tidied K (.inr (.inr (.inl (Wire.turned O z)))) | _ => True
theorem keeps_ring {w : Wire.Store (joint J m).late} (hw : Normal K w) (x : Keygen.Links.Prim (joint J m).late) (nl : ∀ i n k, x ≠ .link i n k) :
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
theorem keeps_running {α : Type} {C} {P : α → Prop} {p : Steps (joint J m).late α} (h : Keeps (Ok K C) P p) {w} (hw : Normal K w) :
    Keeps (Tidied K) (fun r => P r.1 ∧ Normal K r.2) (Wire.running N call C p w) := by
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

/-! ## One answer of the later rounds -/
variable (K) in
/-- The seats bear their numbers, the names are proper, and C is the set of fallen parties. -/
def Settled (C : Finset Party) (s : Wire.Stage (joint J m).late T N F) : Prop :=
  (∀ i, (s.2.1 i).me = i) ∧ Normal K s.2.2.1 ∧ C = fallen T N F s.2.2.2.1
theorem keeps_ask {α : Type} {P : α → Prop} {p : Keygen.Code α} (h : Leaves P p) :
    Keeps (Tidied (J := J) K) P (Wire.onAsk (joint J m).late p) := (keeps_leaves h).via fun _ _ => ⟨trivial, fun _ => trivial⟩
variable (K) in
/-- The calls that keep this order: no look, no fall, and proper names in an order to begin. -/
def Mild (C : Finset Party) : Wire.Call (joint J m).late T N F → Prop
  | .look _ | .fall _ => False
  | .order i (.begin _ _ names keys) => i ∉ C → Fits K i names {j ∈ C | keys j ≠ 0}
  | _ => True
variable {C : Finset Party} {s : Wire.Stage (joint J m).late T N F} (t : Settled K C s)
include t
theorem keeps_later (x) (mild : Mild K C x) :
    Keeps (Tidied K) (fun r => Settled K C r.2) (Wire.answer (joint J m).late T N loads F (.inl x) s) := by
  obtain ⟨b, s, w, g, l⟩ := s
  rcases x with x | z | z | ⟨i, o⟩ | i | z | _
  · refine .ite (fun op => Keeps.map (P := fun r => fallen T N F r.2.1 = fallen T N F g) (keeps_ask ?_) fun _ e => ⟨t.1, t.2.1, t.2.2.trans e.symm⟩)
      fun _ => t
    rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
    · exact fun _ => rfl
    · rw [Plays.signing_step]; exact Hop.leaves_map _ fun o => Plays.fallen_put i r x g o
    · exact op.elim
    · exact x.elim
  · exact ⟨trivial, fun _ => t⟩
  · exact ⟨trivial, fun _ => t⟩
  · obtain ⟨me, normal, rfl⟩ := t
    refine .ite (fun _ => ⟨me, normal, rfl⟩) fun hi => Keeps.map (keeps_running (P := fun y => y.2.2.me = i) ?_ normal) fun y e => ⟨fun j => ?_, e.2, ?_⟩
    · refine ((calm_step (fun x e => ?_) (s i) _ fun _ _ _ _ e => ?_).and (G' := fun _ => True) (P' := fun y => y.2.2.me = i) ?_).mono fun _ e => e.2
      · rcases x with x | x
        · trivial
        · cases x <;> first | trivial | exact absurd rfl (e _ _ _)
      · subst e; rw [show (s i).me = i from me i]; exact mild (Plays.mem_honest.1 (not_not.1 hi)).2
      · rcases step_moves (T := T) (N := N) (loads := loads) (s i) o with e | e
        · rw [e]; exact me i
        · exact (keeps_leaves e.2).mono fun _ e => e.1.trans (me i)
    · dsimp only
      by_cases c : j = i
      · rw [c, update_self]; exact e.1
      · rw [update_of_ne c]; exact me j
    · dsimp only; cases y.1.2.1 <;> rfl
  · exact mild.elim
  · exact mild.elim
  · exact t
theorem keeps_fall (j) : Keeps (Tidied K) (fun r => Settled K (if r.1.isSome then insert j C else C) r.2)
    (Wire.answer (joint J m).late T N loads F (.inl (.fall j)) s) := by
  obtain ⟨b, s, w, g, l⟩ := s
  refine .ite (fun _ => t) fun _ => ?_
  rw [signing_corrupt]
  split_ifs
  · exact ⟨t.1, t.2.1, (congrArg (insert j) t.2.2).trans (fallen_corrupt g j).symm⟩
  · exact t
end Graupel.Adaptive.Keygen.RoundsKeyed
