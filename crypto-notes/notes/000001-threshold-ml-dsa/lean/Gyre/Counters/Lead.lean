import Gyre.Counters.Main
import Gyre.Engine.Statement.Progress
/-! # The count of steps of the honest coordinator

The coordinator leads a batch by a recursion on a count of steps. For all replies, key generation ends within 22 steps and a
batch of `B` attempts ends or sends its first vector within `28 + 4B`. Hence the counts that the claims pass never end a run
early. -/
noncomputable section
namespace Gyre.Counters
open Common Gyre.Circuit Gyre.Engine Gyre.Engine.Progress Classical
variable {α : Type} {p : Setup}

/-- At most `d` steps up to the end or the first vector for the coordinator, whatever values are opened. -/
def Steps : Plan Fq → ℕ → Prop
  | .sum _ k, d | .show _ _ k, d => 0 < d ∧ ∀ o, Steps (k o) (d - 1)
  | .coin k, d => 0 < d ∧ ∀ r, Steps (k r) (d - 1)
  | .ask k, d => 0 < d ∧ ∀ m, Steps (k m) (d - 1)
  | .echo k, d => 0 < d ∧ Steps k (d - 1)
  | .lock k, d => Steps k d
  | .tell .., d => 0 < d
  | .store .., _ | .stop, _ => True
theorem Steps.mono {c : Plan Fq} {d d'} (h : Steps c d) (l : d ≤ d') : Steps c d' := by
  induction c generalizing d d' with
  | sum _ _ ih | «show» _ _ _ ih | coin _ ih | ask _ ih => exact ⟨h.1.trans_le l, fun o => ih o (h.2 o) (by omega)⟩
  | echo _ ih => exact ⟨h.1.trans_le l, ih h.2 (by omega)⟩
  | lock _ ih => exact ih h l
  | tell => exact lt_of_lt_of_le h l
  | store | stop => trivial
theorem Steps.settle {c : Plan Fq} {d} (h : Steps c d) : Steps ((Plan.echo c).after (.echoed : Event p)).1 d := by
  cases c <;> exact h
theorem steps_ite {c : Prop} {_ : Decidable c} {a b : Plan Fq} {d} (ha : Steps a d) (hb : Steps b d) : Steps (if c then a else b) d := by
  split <;> assumption
theorem steps_fold {n m w l X Y Z} {k : Ext Fq → (ℕ → Ext Fq) → (ℕ → Ext Fq) → Ext Fq → Plan Fq} {d}
    (h : ∀ r F G E, Steps (k r F G E) d) : Steps (fold n m w l X Y Z k) (d + 2) :=
  ⟨Nat.succ_pos _, fun _ => ⟨Nat.succ_pos _, fun _ => h ..⟩⟩
theorem steps_shown {v note} {k : List Fq → Plan Fq} {d} (h : ∀ o, Steps (k o) d) : Steps (.echo (.show v note k)) (d + 2) :=
  ⟨Nat.succ_pos _, Nat.succ_pos _, h⟩
theorem steps_bySums {k : α → List (Claim Fq) → Plan Fq} {c : Circ Fq α} {d d'} (h : Within c d) (hk : ∀ a cs, Steps (k a cs) d') (cs) :
    Steps (bySums k c cs) (d + d') := by
  induction c generalizing d cs with
  | ret a => exact (hk a cs).mono (by omega)
  | ask _ _ ih => exact ⟨by have := h.1; omega, fun o => (ih o (h.2 o) _).mono (by have := h.1; omega)⟩
theorem steps_byShows {k : α → Plan Fq} {c : Circ Fq α} {d d'} (h : Within c d) (hk : ∀ a, Steps (k a) d') (note) :
    Steps (byShows k c note) (d + d') := by
  induction c generalizing d note with
  | ret a => exact (hk a).mono (by omega)
  | ask _ _ ih => exact ⟨by have := h.1; omega, fun o => (ih o (h.2 o) _).mono (by have := h.1; omega)⟩
theorem within_together (g : Bool) : ∀ (n : ℕ) (cs : List (Circ Fq α)), Within (together g n cs) n
  | 0, _ => trivial
  | n + 1, cs => by
    rw [together]
    split
    · trivial
    · exact ⟨by omega, fun _ => within_together g n _⟩
theorem steps_folds (τ : ℕ → Fq) {k : Plan Fq} {d} (h : Steps k d) : ∀ i m w X Y Z, Steps (folds τ k i m w X Y Z) (d + 4 + 2 * i) := by
  have last (i m w X Y Z) (e : ∀ i' m', i = i' + 1 → m = m' + 2 → False) : Steps (folds τ k i m w X Y Z) (d + 2 + 2) := by
    have lock : Steps (.lock k) d := h
    have stop (d) : Steps .stop d := trivial
    rw [folds.eq_2 _ _ _ _ _ _ _ _ e]
    with_reducible exact steps_fold fun _ _ _ _ => steps_ite (stop _) (steps_shown fun _ => steps_ite lock (stop _))
  intro i
  induction i with
  | zero => exact fun m w X Y Z => last _ _ _ _ _ _ nofun
  | succ i ih =>
    intro m w X Y Z
    match m with
    | 0 | 1 => exact (last _ _ _ _ _ _ fun _ _ _ e => by omega).mono (by omega)
    | m + 2 => rw [folds]; exact steps_fold fun _ _ _ _ => ih ..
theorem steps_check (τ : ℕ → Fq) (cs) {k : Plan Fq} {d} (h : Steps k d) : Steps (check τ cs k) (17 + d) := by
  unfold check
  split
  · trivial
  · exact ⟨by omega, fun _ => (steps_folds τ h 6 ..).mono (by omega)⟩
theorem steps_spend (H pk t) (s1 : Vec 5 Fq) (w) : ∀ n m rs, Steps (spend gyre H pk t s1 w n m rs) (2 * n + 1)
  | 0, none, _ | 0, some _, _ | _ + 1, none, [] | _ + 1, some _, [] => trivial
  | n + 1, none, r :: rs => ⟨by omega, fun m => ⟨by omega, (steps_spend H pk t s1 w n _ _).mono (by omega)⟩⟩
  | n + 1, some m, r :: rs => by
    rw [spend]
    refine (steps_byShows (d' := 2 * n + 1) (within_together false 2 _) (fun left => ?_) _).mono (by omega)
    split
    · exact Nat.succ_pos _
    · exact steps_spend H pk t s1 w n _ _
theorem steps_keygen (E) (τ : ℕ → Fq) : Steps (keygen E τ) 22 := by
  refine steps_bySums (d := 2) (d' := 20) ?_ (fun k cs => steps_check τ cs (d := 3) ?_) _
  · unfold keyPrepare
    dsimp only
    exact within_step (d := 1) _ _ fun _ _ => within_step (d := 0) _ _ fun _ _ => trivial
  · cases k with
    | none => trivial
    | some k =>
      refine ⟨by omega, steps_byShows (c := keyFinish E k) (d := 2) (d' := 0) ?_ (fun _ => ?_) _⟩
      · unfold keyFinish
        refine (within_opens _ _ _ _).bind (d' := 1) fun _ => ?_
        exact (within_opens _ _ _ _).bind (d' := 0) fun _ => trivial
      · trivial
theorem steps_sign (H a t) (s1 : Vec 5 Fq) (w B τ) : Steps (sign gyre H a t s1 w B τ) (28 + 4 * B) :=
  (steps_bySums (within_together true 10 _) (fun _ cs => steps_check τ cs (steps_spend H _ t s1 w _ _ _)) _).mono (by omega)

variable (H : Bytes → Out) (E : Rho → Mat) (sid : Sid p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (m : Bytes)
theorem outline_append (U : View p) (e) : outline H E sid D (U ++ [e]) = ((outline H E sid D U).after e).1 := by
  simp only [outline, Plan.run, List.foldl_append, List.foldl_cons, List.foldl_nil]
theorem lead_from : ∀ (n n' : ℕ) (U : View p), Steps (outline H E sid D U) n → n ≤ n' →
    lead H E sid D h m n U = lead H E sid D h m n' U := by
  intro n
  induction n with
  | zero =>
    intro n' U s _
    cases n' with
    | zero => rfl
    | succ n' =>
      rw [lead, lead]
      generalize outline H E sid D U = c at s
      cases c <;> first | rfl | exact absurd s.1 (by omega) | exact absurd s (lt_irrefl 0)
  | succ n ih =>
    intro n' U s l
    obtain ⟨n', rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
    have step (e) (s : Steps ((outline H E sid D U).after e).1 n) := ih n' (U ++ [e]) (outline_append H E sid D U e ▸ s) (by omega)
    rw [lead, lead]
    generalize outline H E sid D U = c at s step
    cases c with
    | sum _ k => simp only [fun o => step (.sums o) ((s.2 o).settle (p := p))]
    | coin k => simp only [fun r => step (.coin r) ((s.2 r).settle (p := p))]
    | echo k => simp only [step .echoed s.2.settle]
    | «show» _ _ k => simp only [fun o => step (.shown o) ((s.2 o).settle (p := p))]
    | ask k => simp only [step (.message m) ((s.2 m).settle (p := p))]
    | _ => rfl

/-- The coordinator is the same program at each count from 22 steps on in key generation, and from `28 + 4B` on in a batch of `B`
attempts. -/
theorem lead_same (n n' : ℕ) (hn : (match sid.1 with | .keygen => 22 | .sign _ _ B => 28 + 4 * B) ≤ n) (l : n ≤ n') :
    lead H E sid D h m n [] = lead H E sid D h m n' [] := by
  refine lead_from H E sid D h m n n' [] (Steps.mono ?_ hn) l
  show Steps (program gyre H E (size sid D) 0 0 sid.1) _
  cases sid.1 with
  | keygen => rw [program]; split; exacts [steps_keygen E _, trivial]
  | sign name w B =>
    rw [program]; split
    · exact (steps_sign ..).mono (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (min_le_left _ _)) 28)
    · trivial

/-- The count of prepared attempts is the same with any count of ten rounds or more. -/
theorem prepared_same (name : Name p) (B r : ℕ) (hr : 10 ≤ r) (U : View p) : prepared E name B U =
    match Strong.fed (together true r (List.replicate B (prepare (E name.rho) 0))) (U.filterMap fun | .sums o => some o | _ => none) with
    | .ret left => some (left.filterMap fun | .ret r => r | _ => none).length
    | _ => none := by
  rw [← together_same true 10 r _ (fun c hc => (List.eq_of_mem_replicate hc) ▸ within_gyre _ _) hr]
  rfl
end Gyre.Counters
