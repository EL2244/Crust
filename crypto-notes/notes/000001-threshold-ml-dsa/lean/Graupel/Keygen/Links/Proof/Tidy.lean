import Graupel.Keygen.Links.Proof.Plan
import Graupel.Keygen.Links.Proof.Rates
import Graupel.Proof.Top.NumCostsPrf
/-! # The program over the key store: its calls are counted, and they are fresh -/
noncomputable section
namespace Graupel.Keygen.Links.Counts
open Classical Finset Function Common Common.Threshold Whole
open Common.Hop (leaves_bind leaves_map leaves_true)
open Graupel.Proof.Whole (costs_add costs_le costs_map costs_then costs_ite costs_elim costs_drawn costs_via costs_serve costs_of_calls)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}

/-! ## Counts -/
theorem weighs_plus {Q α : Type} {R : Q → Type} {w w' : Q → ℕ} {p : Prog Q R α} {n n' : ℕ} (h : Weighs w p n) (h' : Weighs w' p n') :
    Weighs (w + w') p (n + n') := by
  induction p generalizing n n' with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x f ih => exact ⟨add_le_add h.1 h'.1, fun r => (ih r (h.2 r) (h'.2 r)).mono (by have := h.1; have := h'.1; simp; omega)⟩
/-- The weights a for calls of oracles, b for calls of G and m for messages. -/
def rate (a b m : ℕ) (x : Call Λ T N F ⊕ Names) : ℕ := if isOracle x then a else if isHash x then b else m
theorem weighs_counted {A : Adversary Λ T N C loads F} {qH q M : ℕ} (h : Counted A qH q M) (a b m : ℕ) :
    Weighs (rate a b m) (A ()) (a * qH + b * q + m * M) :=
  (weighs_plus (weighs_plus (costs_of_calls h.1 fun _ => le_rfl) (costs_of_calls h.2.1 fun _ => le_rfl))
    (costs_of_calls h.2.2 fun _ => le_rfl)).weaken (fun x => by
      simp only [rate, isMessage, Pi.add_apply]; cases isOracle x <;> cases isHash x <;> simp) le_rfl
theorem weighs_signer (d : ℕ) (i r x c s) : Weighs (fun _ => d) ((scheme F T N).step i r x c s) (8960 * d) := by
  dsimp only [scheme, Threshold.onOracles]
  refine costs_via (w := fun _ => d) (fun _ => ⟨le_rfl, fun _ => trivial⟩) (costs_elim trivial fun y => costs_map
    (costs_via (w := callRate d 0) (fun y => ?_) (rated_step (d := d) (e := 0) ..)))
  cases y; exacts [⟨le_rfl, fun _ => trivial⟩, trivial, trivial]
theorem weighs_move (d : ℕ) (x : Move (scheme F T N)) (g) :
    Weighs (fun _ => d) ((model F T N).answer x g) (if x.isOracle then d else 8960 * d) := by
  rcases x with z | ⟨i, run, x⟩ | _ | ⟨_, x⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine costs_ite (fun _ => costs_drawn fun _ => costs_add (m := 0) (costs_serve (fun y _ => ?_) (weighs_signer d ..) _)
      fun _ => trivial) trivial
    rcases y with y | y; exacts [⟨le_rfl, fun _ => trivial⟩, y.elim]
  · trivial
  · exact x.elim
theorem weighs_goal (d : ℕ) (l f g) : Weighs (fun _ => d) (Graupel.Release.goal F T N l f g) (d * 4) :=
  costs_of_calls (c := fun _ => true) ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩
    fun _ => (mul_one d).ge
theorem weighs_oracles {α : Type} {c : (Oracle ⊕ Stream) ⊕ Prim Λ → ℕ} {d n : ℕ} (h : ∀ z, c (.inl z) ≤ d) {p : Prog Oracle Oracle.Ans α}
    (hp : Weighs (fun _ => d) p n) : Weighs c (onOracles Λ p) n := costs_via (fun _ => ⟨h _, fun _ => trivial⟩) hp
def Rates.weight (W : Rates) : (Oracle ⊕ Stream) ⊕ Prim Λ → ℕ := Sum.elim (fun _ => W.ora) W.of
theorem Rates.rated (W : Rates) (i ι) : Rated (Λ := Λ) W T N i ι W.weight := ⟨fun _ => le_rfl, fun _ _ => le_rfl⟩
theorem weighs_atop {A : Adversary Λ T N C loads F} {qH q M : ℕ} (h : Counted A qH q M) (W : Rates) {k n : ℕ} (f : W.Fits k n)
    (l : 8960 * W.ora ≤ n) : Weighs W.weight (atop A) (W.ora * qH + W.G * q + n * M + W.ora * 4) := by
  refine costs_add (costs_serve (fun x ⟨b, s, g, e⟩ => ?_) (weighs_counted h ..) _) fun _ =>
    costs_map (weighs_oracles (fun _ => le_rfl) (weighs_goal ..))
  rcases x with (x | z | x | ⟨i, o⟩) | σ
  · refine costs_map (costs_ite (fun _ => costs_then (weighs_oracles (fun _ => le_rfl) (weighs_move W.ora x g)) ?_) trivial)
    cases x <;> first | exact le_rfl | exact l
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact costs_map (costs_ite (fun _ => trivial) (costs_map ((W.rated ..).step f o)))
  · exact costs_ite (fun _ => trivial) fun _ _ => trivial

/-! ## Fresh calls -/
variable (N C) in
/-- A fair call is free, but for the pad z, which has the weight 1. -/
def rough (z : Party × ℕ) : (Oracle ⊕ Stream) ⊕ Prim Λ → ℕ
  | .inl _ => 0
  | .inr x => if x.Fair Λ N C then match x with | .pad i ι .. => if (i, ι) = z then 1 else 2 | _ => 0 else 2
theorem fresh_bind {α β : Type} {z} {p : Steps Λ α} {n : ℕ} {P : α → Prop} {f : α → Steps Λ β} {S S₀ : Set (Party × ℕ)}
    (hp : Weighs (rough N C z) p n) (hl : Leaves P p) (hn : n ≤ 1) (hz : n = 1 → z ∉ S ∧ z ∈ S₀) (hS : S ⊆ S₀)
    (hf : ∀ a, P a → ∀ S' ⊆ S₀, Fresh Λ N C (f a) S') : Fresh Λ N C (p >>= f) S := by
  induction p generalizing n S with
  | ret a => exact hf a hl S hS
  | draw q k ih => exact fun b hb => ih b (hp b hb) (hl b) hn hz hS
  | ask x k ih =>
    rcases x with x | x
    · exact fun r => ih r (hp.2 r) (hl r) hn hz hS
    have a := hp.1.trans hn; have b := hp.2
    have fair : x.Fair Λ N C := by_contra fun u => by simp [rough, u] at a
    simp only [rough, if_pos fair] at a b
    cases x with
    | pad i ι =>
      obtain rfl : (i, ι) = z := by_contra fun u => by simp [u] at a
      obtain rfl : n = 1 := le_antisymm hn (by simpa [rough, fair] using hp.1)
      exact ⟨fair, (hz rfl).1, fun r => ih r (b r) (hl r) (by simp) (by simp) (Set.insert_subset (hz rfl).2 hS)⟩
    | _ => exact ⟨fair, fun r => ih r (b r) (hl r) hn hz hS⟩
theorem rated_rough (l : T ≤ N) {i : Party} (hi : i ∈ honest N C) (ι) :
    Rated (Λ := Λ) ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩ T N i ι (rough N C (i, ι)) := by
  refine ⟨fun _ => le_rfl, fun x u => ?_⟩
  have peer {j : Party} (u : j ≠ i ∧ (j.val < N ∨ j.val < T)) : Peer N i j := ⟨by omega, u.1⟩
  cases x <;> simp only [Near] at u <;> simp_all [rough, Prim.Fair, Rates.of]
/-- A step leaves the party as it is, or stops it, or moves it to the next round. -/
theorem step_moves (s : Seat Λ) (o : Order Λ) : s.step T N loads o = pure (none, none, s) ∨ 22 ≤ s.round ∧
    Leaves (fun y => y.2.2.me = s.me ∧ (y.2.2.round = 0 ∨ y.2.2.round = s.round + 1)) (s.step T N loads o) := by
  have speak (b : Seat Λ) (ι) : Leaves (fun y => y.2.me = b.me ∧ y.2.round = ι) (b.speak T N ι) := by
    unfold Seat.speak; dsimp only; split <;> (try split_ifs) <;>
      repeat first | exact ⟨rfl, rfl⟩ | refine leaves_bind (leaves_true _) fun _ _ => ?_
  cases o with
  | begin name past names keys =>
    by_cases r : s.round = 22
    · refine .inr ⟨r.ge, ?_⟩
      unfold Seat.step; dsimp only; rw [if_neg (not_not.2 r), r]
      refine leaves_bind (leaves_true _) fun _ _ => ?_
      split_ifs <;> exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (speak ..) fun _ u => ⟨u.1, .inr u.2⟩
    · exact .inl (if_pos r)
  | reply p sealed tags =>
    rcases e : s.view.take s.round ((p.cut N).reply 0 0 0 0 0) with _ | next
    · exact .inl (step_none _ _ e)
    refine .inr ⟨(Order.take_range e).1, ?_⟩
    rw [step_some _ _ e]
    refine leaves_bind (leaves_true _) fun ok _ => ?_
    by_cases u : ¬ ok
    · rw [if_pos u]; exact ⟨rfl, .inl rfl⟩
    rw [if_neg u]
    refine leaves_bind (leaves_true _) fun y _ => leaves_bind (leaves_true _) fun v _ => ?_
    unfold finish; dsimp only; split_ifs with _ a
    · exact leaves_map _ fun _ => ⟨rfl, .inr (by rw [a])⟩
    · exact leaves_bind (speak ..) fun _ u => ⟨u.1, .inr u.2⟩
    · exact ⟨rfl, .inl rfl⟩
/-- Each party has passed the rounds in which it padded. -/
def Passed (u : Bool × Floor Λ T N F) (S : Set (Party × ℕ)) : Prop := (∀ i, (u.2.1 i).me = i) ∧
  (u.1 = false → ∀ i, (u.2.1 i).round = 21) ∧ ∀ z ∈ S, (u.2.1 z.1).round = 0 ∨ z.2 ≤ (u.2.1 z.1).round
theorem fresh_upper {β : Type} (l : T ≤ N) (x) {u S} (h : Passed u S) {f : _ → Steps Λ β}
    (hf : ∀ r S', Passed r.2 S' → Fresh Λ N C (f r) S') : Fresh Λ N C (upper Λ T N C loads F x u >>= f) S := by
  obtain ⟨b, s, g, e⟩ := u
  have still (p) (hp : Weighs (rough N C default) p 0) (hl : Leaves (fun r => r.2.1 = b ∧ r.2.2.1 = s) p) : Fresh Λ N C (p >>= f) S :=
    fresh_bind hp hl (Nat.zero_le _) (by simp) subset_rfl fun r v S' m => hf _ _ <| by
      simp only [Passed, v.1, v.2]; exact ⟨h.1, h.2.1, fun z c => h.2.2 z (m c)⟩
  rcases x with (x | z | x | ⟨i, o⟩) | σ
  · refine still _ (costs_map (costs_ite (fun _ => costs_then (weighs_oracles (fun _ => le_rfl) (weighs_move 0 x g)) (by simp)) trivial)) ?_
    unfold upper front; dsimp only; split_ifs
    · rw [Functor.map_map]; exact leaves_map _ fun _ => ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · exact still _ ⟨le_rfl, fun _ => trivial⟩ fun _ => ⟨rfl, rfl⟩
  · exact still _ ⟨by simp [rough, Prim.Fair], fun _ => trivial⟩ fun _ => ⟨rfl, rfl⟩
  · unfold upper front; dsimp only; split_ifs with hi
    swap; · exact hf _ _ h
    rw [Functor.map_map, bind_map_left]
    rcases step_moves (T := T) (N := N) (loads := loads) (s i) o with v | ⟨r, v⟩
    · rw [v]; exact hf _ _ (by simpa only [Passed, update_eq_self] using h)
    have m : (s i).me = i := h.1 i
    have w := Rated.step (s := s i) (loads := loads) (k := 1) (n := 1) (rated_rough l (m.symm ▸ hi) _) (by simp [Rates.Fits]) o
    rw [m] at w
    refine fresh_bind (S₀ := insert (i, (s i).round + 1) S) w v le_rfl (fun _ => ⟨fun c => ?_, .inl rfl⟩) (Set.subset_insert ..)
      fun y ⟨y₁, y₂⟩ S' c => hf _ _ ⟨fun j => ?_, fun n => ?_, fun z d => ?_⟩
    · have := h.2.2 _ c; dsimp only at this; omega
    · rcases eq_or_ne j i with rfl | n
      · simpa [m] using y₁
      · simpa [n] using h.1 j
    · have := h.2.1 n i; dsimp only at this; omega
    · rcases eq_or_ne z.1 i with a | n
      · simp only [a, update_self]
        rcases c d with rfl | d
        · omega
        · have := h.2.2 z d; rw [a] at this; dsimp only at this; omega
      · rcases c d with rfl | d
        · exact absurd rfl n
        · simpa [n] using h.2.2 z d
  · cases b
    · refine fun d _ => hf _ _ ⟨h.1, nofun, fun z c => .inr ?_⟩
      have := h.2.2 z c; have := h.2.1 rfl z.1; dsimp only at *; omega
    · exact hf _ _ h
theorem fresh_serve {α β : Type} (l : T ≤ N) (p : Prog (Call Λ T N F ⊕ Names) (Tamper.Named (Call.Ans Λ T N F) Names) α) {u S}
    (h : Passed u S) {f : _ → Steps Λ β} (hf : ∀ r S', Fresh Λ N C (f r) S') :
    Fresh Λ N C (p.serve (upper Λ T N C loads F) u >>= f) S := by
  induction p generalizing u S with
  | ret a => exact hf ..
  | draw q k ih => exact fun b _ => ih b h
  | ask x k ih => rw [Prog.ask_eq, serve_seq, serve_call, LawfulMonad.bind_assoc]; exact fresh_upper l x h fun r _ v => ih r.1 v
theorem _root_.Graupel.Keygen.Links.tidy : Tidy := fun Λ T N C loads E F A qH q M h l => by
  refine ⟨fresh_serve l _ ⟨fun _ => rfl, fun _ _ => rfl, fun _ => False.elim⟩ fun r S => ?_, ?_, ?_⟩
  · exact fresh_bind (z := default) (weighs_oracles (fun _ => le_rfl) (weighs_goal 0 ..)) (leaves_true _) (Nat.zero_le _) (by simp)
      subset_rfl fun _ _ _ _ => trivial
  · refine Law.calls_mono ((weighs_atop h ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ (k := 0) (n := 128) (by simp [Rates.Fits]) (by simp)).calls ?_) (by simp)
    rintro (x | x); · exact le_rfl
    cases x <;> exact le_rfl
  · refine Law.calls_mono ((weighs_atop h ⟨0, 0, 0, 0, 0, 0, 0, 1, 1, 1⟩ (k := 1) (n := 256) (by simp [Rates.Fits]) (by simp)).calls ?_) (by simp)
    rintro (x | x); · exact le_rfl
    cases x <;> exact le_rfl
end Graupel.Keygen.Links.Counts
