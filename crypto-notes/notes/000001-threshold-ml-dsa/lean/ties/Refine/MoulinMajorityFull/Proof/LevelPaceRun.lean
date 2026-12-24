import Refine.MoulinMajorityFull.Proof.LevelPaceBase
open Moulin.Proof.Box MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Shared.Games Moulin.Proof Common
variable {α β γ ι : Type} {t n c c' : ℕ}

def PS (t n : ℕ) (p : Prg α) (P : α → ℕ → ℕ → Prop) : Prop :=
  Spends t n p.run fun e t n => match e with | .ok a => P a t n | .error _ => True
theorem PS.imp {p : Prg α} {t n : ℕ} {P P' : α → ℕ → ℕ → Prop} (h : PS t n p P) (u : ∀ a t n, P a t n → P' a t n) :
    PS t n p P' := Spends.imp h fun e _ _ h' => by cases e <;> first | trivial | exact u _ _ _ h'
theorem ps_bind {p : Prg α} {f : α → Prg β} {P : β → ℕ → ℕ → Prop} (h : PS t n p fun a t n => PS t n (f a) P) :
    PS t n (p >>= f) P := by
  unfold PS at *
  rw [ExceptT.run_bind]
  refine spends_bind (Spends.imp h fun e _ _ h' => ?_)
  cases e with
  | ok x => exact h'
  | error e => trivial
theorem ps_query_fn (f : Fun) {P : f.Ans → ℕ → ℕ → Prop} (h : 1 ≤ n) (u : ∀ r, P r t (n - 1)) :
    PS t n (query (.fn f)) P := ⟨h, u⟩
theorem ps_query_ora (z : Ora) {P : z.Ans → ℕ → ℕ → Prop} (h : 1 ≤ n) (u : ∀ r, P r t (n - 1)) :
    PS t n (query (.ora z)) P := ⟨h, u⟩
theorem ps_trade (m : Option Bytes) {P : Got → ℕ → ℕ → Prop} (u : ∀ t', t = t' + 1 → ∀ r, P r t' n) :
    PS t n (query (.trade m)) P := u
theorem ps_leave (m : Option Bytes) {P : Unit → ℕ → ℕ → Prop} (u : P () t n) : PS t n (query (.leave m)) P := fun _ => u

def Cost (p : Prg α) (c : ℕ) (Q : α → Prop := fun _ => True) : Prop := ∀ t n, PS t (n + c) p fun a t' n' => t' = t ∧ n ≤ n' ∧ Q a
theorem Cost.mono {p : Prg α} {Q Q' : α → Prop} (h : Cost p c Q) (l : c ≤ c') (u : ∀ a, Q a → Q' a := by intros; trivial) :
    Cost p c' Q' := fun t n => by
  have e : n + c' = (n + (c' - c)) + c := by omega
  rw [e]
  exact (h t (n + (c' - c))).imp fun _ _ _ e' => ⟨e'.1, by omega, u _ e'.2.2⟩
theorem cost_pure {a : α} {Q : α → Prop} (h : Q a) : Cost (pure a : Prg α) c Q := fun _ _ => ⟨rfl, by omega, h⟩
theorem Cost.bind {p : Prg α} {f : α → Prg β} {Q : α → Prop} {Q' : β → Prop} (h : Cost p c Q) (u : ∀ x, Q x → Cost (f x) c' Q') :
    Cost (p >>= f) (c + c') Q' := fun t n => by
  rw [show n + (c + c') = (n + c') + c by omega]
  refine ps_bind ((h t (n + c')).imp fun a t₁ n₁ e => ?_)
  have v := u a e.2.2 t₁ (n₁ - c')
  rw [show n₁ - c' + c' = n₁ by omega] at v
  exact v.imp fun _ t₂ n₂ e' => ⟨e'.1.trans e.1, by omega, e'.2.2⟩
theorem Cost.next {p : Prg α} {f : α → Prg β} {Q' : β → Prop} {e : ℕ} (h : Cost p c) (u : ∀ x, Cost (f x) c' Q')
    (l : c + c' ≤ e := by omega) : Cost (p >>= f) e Q' := (h.bind fun x _ => u x).mono l
theorem Cost.map {p : Prg α} (g : α → β) (h : Cost p c) : Cost (g <$> p) c := by
  rw [← bind_pure_comp]; exact (h.next (c' := 0) fun _ => cost_pure trivial)
theorem Cost.map_all {p : Prg α} (g : α → β) {Q : β → Prop} (h : Cost p c) (hq : ∀ a, Q (g a)) : Cost (g <$> p) c Q := by
  rw [← bind_pure_comp]; exact (h.next (c' := 0) fun a => cost_pure (hq a))
theorem cost_ite {q : Prop} [Decidable q] {p p' : Prg α} {Q : α → Prop} (h : Cost p c Q) (u : Cost p' c Q) :
    Cost (if q then p else p') c Q := by split_ifs <;> assumption
theorem cost_halt (e : Halt) {Q : α → Prop} : Cost (halt e : Prg α) c Q := fun _ _ => trivial
theorem cost_need (q : Prop) [Decidable q] (e : Halt := .fail) : Cost (need q e) c := by
  unfold need; split_ifs
  exacts [cost_pure trivial, cost_halt e]
theorem cost_fn (f : Fun) : Cost (query (.fn f)) 1 := fun _ _ => ps_query_fn f (by omega) fun _ => ⟨rfl, by omega, trivial⟩
theorem cost_ora (z : Ora) : Cost (query (.ora z)) 1 := fun _ _ => ps_query_ora z (by omega) fun _ => ⟨rfl, by omega, trivial⟩
theorem cost_leave (m : Option Bytes) : Cost (query (.leave m)) 0 := fun _ _ => ps_leave m ⟨rfl, le_rfl, trivial⟩
theorem cost_hashAt (w : String) (parts : List Bytes) : Cost (hashAt w parts) 1 := (cost_fn _).map _
theorem cost_gAt (w : String) (parts : List Bytes) : Cost (gAt w parts) 1 := cost_fn _
theorem cost_prfAt (key : Bytes) (w : String) (parts : List Bytes) : Cost (prfAt key w parts) 1 := cost_fn _

theorem cost_each {m : ℕ} {g : Fin m → Prg α} (h : ∀ i, Cost (g i) c) : Cost (each m g) (m * c) := by
  induction m with
  | zero => exact cost_pure trivial
  | succ m ih =>
    exact (h 0).next (fun _ => (ih fun i => h i.succ).next (c' := 0) (e := m * c) (fun _ => cost_pure trivial) (by omega))
      (by rw [Nat.succ_mul]; omega)
theorem cost_mapM {g : ι → Prg α} (h : ∀ x, Cost (g x) c) (l : List ι) {m : ℕ} (hl : l.length ≤ m) :
    Cost (l.mapM g) (m * c) := by
  refine Cost.mono (Q := fun _ => True) (c := l.length * c) ?_ (Nat.mul_le_mul_right _ hl); clear hl
  induction l with
  | nil => exact cost_pure trivial
  | cons x l ih =>
    rw [List.mapM_cons]
    exact (h x).next (fun _ => ih.next (c' := 0) (fun _ => cost_pure trivial) le_rfl) (by simp [Nat.succ_mul, Nat.add_comm])
theorem cost_filterM {g : ι → Prg Bool} (h : ∀ x, Cost (g x) c) (l : List ι) {m : ℕ} (hl : l.length ≤ m) :
    Cost (l.filterM g) (m * c) := by
  have all (acc : List ι) : Cost (List.filterAuxM g l acc) (l.length * c) := by
    clear hl
    induction l generalizing acc with
    | nil => exact cost_pure trivial
    | cons x l ih => rw [List.filterAuxM]; exact (h x).next (fun _ => ih _) (by simp [Nat.succ_mul, Nat.add_comm])
  unfold List.filterM
  exact (all _).next (c' := 0) (fun _ => cost_pure trivial) (Nat.mul_le_mul_right _ hl)
theorem cost_anyM {g : ι → Prg Bool} (h : ∀ x, Cost (g x) c) (l : List ι) {m : ℕ} (hl : l.length ≤ m) :
    Cost (l.anyM g) (m * c) := by
  refine Cost.mono (Q := fun _ => True) (c := l.length * c) ?_ (Nat.mul_le_mul_right _ hl); clear hl
  induction l with
  | nil => exact cost_pure trivial
  | cons x l ih =>
    refine (h x).next (c' := l.length * c) (fun b => ?_) (by simp [Nat.succ_mul, Nat.add_comm])
    cases b
    exacts [ih, cost_pure trivial]
theorem cost_filterMapM {g : ι → Prg (Option α)} (h : ∀ x, Cost (g x) c) (l : List ι) {m : ℕ} (hl : l.length ≤ m) :
    Cost (l.filterMapM g) (m * c) := by
  have all (acc : List α) : Cost (List.filterMapM.loop g l acc) (l.length * c) := by
    clear hl
    induction l generalizing acc with
    | nil => exact cost_pure trivial
    | cons x l ih =>
      rw [List.filterMapM.loop]
      refine (h x).next (c' := l.length * c) (fun y => ?_) (by simp [Nat.succ_mul, Nat.add_comm])
      cases y
      exacts [ih _, ih _]
  unfold List.filterMapM
  exact (all _).mono (Nat.mul_le_mul_right _ hl)
theorem Cost.seq {q : Prg (α → β)} {p : Prg α} (h : Cost q c) (u : Cost p c') : Cost (q <*> p) (c + c') := by
  rw [seq_eq_bind_map]; exact h.next fun g => u.map g
end Refine.MoulinMajorityFull.Level
