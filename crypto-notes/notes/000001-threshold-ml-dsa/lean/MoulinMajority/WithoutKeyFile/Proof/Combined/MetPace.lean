import Shared.Games.Base.Mean
import MoulinMajority.Proof.Packed.Base
import MoulinMajority.WithoutKeyFile.Model.Bytes.Combined
open MoulinMajority.ByteBlame
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
variable {G : Setup} {α β γ ι : Type} {w o m o' m' c d c' d' : ℕ}

def Paced (w : ℕ) : CoordinatorProg G β → ℕ → ℕ → (β → ℕ → ℕ → Prop) → Prop
  | .ret a, o, m, P => P a o m
  | .draw p g, o, m, P => ∀ b ∈ p.support, Paced w (g b) o m P
  | .ask (.inl x) g, o, m, P => x.isOra.toNat ≤ o ∧ (!x.isOra).toNat ≤ m ∧
      ∀ y, Paced w (g y) (o - x.isOra.toNat) (m - (!x.isOra).toNat) P
  | .ask (.inr none) g, o, m, P => ∀ y, Paced w (g y) o m P
  | .ask (.inr (some _)) g, _, _, P => ∀ a, Paced w (g a) w 128 P
theorem paced_bind {p : CoordinatorProg G α} {f : α → CoordinatorProg G β} {P : β → ℕ → ℕ → Prop}
    (h : Paced w p o m fun a o m => Paced w (f a) o m P) : Paced w (p.bind f) o m P := by
  induction p generalizing o m with
  | ret a => exact h
  | draw p g ih => exact fun b hb => ih b (h b hb)
  | ask x g ih =>
    rcases x with x | _ | q
    exacts [⟨h.1, h.2.1, fun y => ih y (h.2.2 y)⟩, fun y => ih y (h y), fun y => ih y (h y)]
theorem Paced.mono {p : CoordinatorProg G β} {P P' : β → ℕ → ℕ → Prop} (h : Paced w p o m P) (lo : o ≤ o') (lm : m ≤ m')
    (u : ∀ a o m o' m', P a o m → o ≤ o' → m ≤ m' → P' a o' m') : Paced w p o' m' P' := by
  induction p generalizing o m o' m' with
  | ret a => exact u _ _ _ _ _ h lo lm
  | draw p g ih => exact fun b hb => ih b (h b hb) lo lm
  | ask x g ih =>
    rcases x with x | _ | q
    · exact ⟨h.1.trans lo, h.2.1.trans lm, fun y => ih y (h.2.2 y) (Nat.sub_le_sub_right lo _) (Nat.sub_le_sub_right lm _)⟩
    · exact fun y => ih y (h y) lo lm
    · exact fun y => ih y (h y) le_rfl le_rfl

def Tri (w : ℕ) (p : ByteBlame.Coordinator G β) (o m o' m' : ℕ) (Q : β → Prop) : Prop :=
  ∀ s, Paced w (p s) o m fun r a b => o' ≤ a ∧ m' ≤ b ∧ Q r.1
variable {p : ByteBlame.Coordinator G α} {f : α → ByteBlame.Coordinator G β} {Q Q₁ : α → Prop} {Q' : β → Prop}
theorem Tri.mono {o₁ m₁ o₁' m₁' : ℕ} (h : Tri w p o₁ m₁ o₁' m₁' Q₁) (a : o₁ ≤ o) (b : m₁ ≤ m) (a' : o' ≤ o₁') (b' : m' ≤ m₁')
    (u : ∀ x, Q₁ x → Q x) : Tri w p o m o' m' Q := fun s =>
  (h s).mono a b fun _ _ _ _ _ e l l' => ⟨a'.trans (e.1.trans l), b'.trans (e.2.1.trans l'), u _ e.2.2⟩
theorem Tri.bind {o'' m'' : ℕ} (h : Tri w p o m o' m' Q) (u : ∀ x, Q x → Tri w (f x) o' m' o'' m'' Q') :
    Tri w (p >>= f) o m o'' m'' Q' := fun s =>
  paced_bind ((h s).mono le_rfl le_rfl fun r _ _ _ _ e l l' =>
    (u r.1 e.2.2).mono (e.1.trans l) (e.2.1.trans l') le_rfl le_rfl (fun _ => id) r.2)
theorem Tri.map (g : α → β) (h : Tri w p o m o' m' fun x => Q' (g x)) : Tri w (g <$> p) o m o' m' Q' := fun s =>
  paced_bind ((h s).mono le_rfl le_rfl fun _ _ _ _ _ e l l' => ⟨e.1.trans l, e.2.1.trans l', e.2.2⟩)
theorem tri_pure {a : α} (lo : o' ≤ o) (lm : m' ≤ m) (h : Q a) : Tri w (pure a : ByteBlame.Coordinator G α) o m o' m' Q := fun _ => ⟨lo, lm, h⟩
theorem tri_hear (v : ByteBlame.View G) : Tri w (ByteBlame.askCorrupt v) o m w 128 fun _ => True := fun _ _ => ⟨le_rfl, le_rfl, trivial⟩

def Costs (w : ℕ) (p : ByteBlame.Coordinator G β) (c d : ℕ) (Q : β → Prop := fun _ => True) : Prop := ∀ o m, Tri w p (o + c) (m + d) o m Q
theorem Costs.mono (h : Costs w p c d Q) (a : c ≤ c') (b : d ≤ d' := by rfl) : Costs w p c' d' Q := fun o m =>
  (h o m).mono (by omega) (by omega) le_rfl le_rfl fun _ => id
theorem Costs.bind (h : Costs w p c d Q) (u : ∀ x, Q x → Costs w (f x) c' d' Q') : Costs w (p >>= f) (c + c') (d + d') Q' :=
  fun o m => ((h (o + c') (m + d')).mono (by omega) (by omega) le_rfl le_rfl fun _ => id).bind fun x e => u x e o m
theorem Costs.next {e : ℕ} (h : Costs w p c 0) (u : ∀ x, Costs w (f x) c' 0 Q') (l : c + c' ≤ e := by omega) :
    Costs w (p >>= f) e 0 Q' := (h.bind fun x _ => u x).mono l
theorem Costs.map (g : α → β) (h : Costs w p c d) : Costs w (g <$> p) c d := fun o m => (h o m).map g
theorem Costs.seq {q : ByteBlame.Coordinator G (α → β)} (h : Costs w q c 0) (u : Costs w p c' 0) : Costs w (q <*> p) (c + c') 0 :=
  h.next fun g => u.map g
theorem costs_pure {a : α} (h : Q a) : Costs w (pure a : ByteBlame.Coordinator G α) c d Q := fun _ _ => tri_pure (by omega) (by omega) h
theorem costs_ite {t : Prop} [Decidable t] {q : ByteBlame.Coordinator G α} (h : Costs w p c d Q) (u : Costs w q c d Q) :
    Costs w (if t then p else q) c d Q := by split_ifs <;> assumption
theorem Costs.after {o'' m'' : ℕ} (h : Costs w p c 0 Q) (l : o' + c ≤ o) (u : ∀ x, Q x → Tri w (f x) o' m o'' m'' Q') :
    Tri w (p >>= f) o m o'' m'' Q' := ((h o' m).mono l le_rfl le_rfl le_rfl fun _ => id).bind u
theorem costs_move (x : ByteMove G) : Costs w (ByteBlame.move x) x.isOra.toNat (!x.isOra).toNat := fun o m _ =>
  ⟨by omega, by omega, fun _ => ⟨by omega, by omega, trivial⟩⟩
theorem costs_count : Costs w (count (G := G)) 0 0 := fun _ _ _ _ => ⟨le_rfl, le_rfl, trivial⟩
theorem costs_modify (g : ByteBlame.CoordRuns G → ByteBlame.CoordRuns G) : Costs w (modify g : ByteBlame.Coordinator G PUnit) 0 0 :=
  fun _ _ _ => ⟨le_rfl, le_rfl, trivial⟩
theorem costs_gAt (x : String) (y : List Bytes) : Costs w (gAt (G := G) x y) 1 0 := costs_move _
theorem costs_hashAt (x : String) (y : List Bytes) : Costs w (hashAt (G := G) x y) 1 0 := (costs_move _).map _
theorem costs_drawn (n : ℕ) : Costs w (ByteBlame.drawn (G := G) n) 0 0 := fun _ _ _ _ _ => ⟨le_rfl, le_rfl, trivial⟩
theorem costs_oracles {q : X β} (h : Law.Calls (fun _ => true) q c) : Costs w (ByteBlame.oracles (G := G) q) c 0 := by
  intro o m s
  induction q generalizing c with
  | ret a => exact ⟨by omega, le_rfl, trivial⟩
  | draw p g ih => exact fun b hb => ih b (h b hb)
  | ask x g ih =>
    have l : 1 ≤ c := h.1
    refine ⟨show 1 ≤ _ by omega, Nat.zero_le _, fun y => ?_⟩
    rw [show o + c - (ByteMove.ora x : ByteMove G).isOra.toNat = o + (c - 1) from Nat.add_sub_assoc l o]
    exact ih y (h.2 y)

theorem costs_each {n : ℕ} {g : Fin n → ByteBlame.Coordinator G α} {a b : Fin n → ℕ} (h : ∀ i, Costs w (g i) (a i) (b i)) :
    Costs w (each n g) (∑ i, a i) (∑ i, b i) := by
  induction n with
  | zero => exact costs_pure trivial
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact (h 0).bind fun _ _ => (ih fun i => h i.succ).bind (c' := 0) (d' := 0) fun _ _ => costs_pure trivial
theorem costs_mapM {g : ι → ByteBlame.Coordinator G α} (h : ∀ x, Costs w (g x) c 0) (l : List ι) {n : ℕ} (hl : l.length ≤ n) :
    Costs w (l.mapM g) (n * c) 0 := by
  refine Costs.mono (c := l.length * c) ?_ (Nat.mul_le_mul_right _ hl); clear hl
  induction l with
  | nil => exact costs_pure trivial
  | cons x l ih =>
    rw [List.mapM_cons]
    exact (h x).next (fun _ => ih.next (c' := 0) (fun _ => costs_pure trivial) le_rfl) (by simp [Nat.succ_mul, Nat.add_comm])
theorem costs_filterM {g : ι → ByteBlame.Coordinator G Bool} (h : ∀ x, Costs w (g x) c 0) (l : List ι) {n : ℕ} (hl : l.length ≤ n) :
    Costs w (l.filterM g) (n * c) 0 := by
  have all (acc : List ι) : Costs w (List.filterAuxM g l acc) (l.length * c) 0 := by
    clear hl
    induction l generalizing acc with
    | nil => exact costs_pure trivial
    | cons x l ih => rw [List.filterAuxM]; exact (h x).next (fun _ => ih _) (by simp [Nat.succ_mul, Nat.add_comm])
  unfold List.filterM
  exact (all _).next (c' := 0) (fun _ => costs_pure trivial) (Nat.mul_le_mul_right _ hl)
theorem costs_anyM {g : ι → ByteBlame.Coordinator G Bool} (h : ∀ x, Costs w (g x) c 0) (l : List ι) {n : ℕ} (hl : l.length ≤ n) :
    Costs w (l.anyM g) (n * c) 0 := by
  refine Costs.mono (c := l.length * c) ?_ (Nat.mul_le_mul_right _ hl); clear hl
  induction l with
  | nil => exact costs_pure trivial
  | cons x l ih =>
    refine (h x).next (c' := l.length * c) (fun b => ?_) (by simp [Nat.succ_mul, Nat.add_comm])
    cases b
    exacts [ih, costs_pure trivial]
end MoulinMajority.WithoutKeyFile.OnBytes
