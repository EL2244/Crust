import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Counted.Proof.Coordinator.LastRep
import MoulinMajority.Counted.Proof.Programs.ByteStub
import MoulinMajority.Counted.Proof.Programs.GameLLate
import MoulinMajority.Proof.Packed.SizeForms
open Cost MoulinMajority.Counted.Programs
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Moulin.Proof.Box (Ora X)
open MoulinMajority.OnBytes (Aim End lost)
open MoulinMajority.Approvals (Report Grant)
variable {G : Setup}
variable {α γ : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n β π : ℕ}

theorem evNot {p : Prop} (h : Ev E v p (sized a) c m) : Ev E v (¬ p) (sized 2) (.ite c (.num 0) (.num 1)) (m + 3) := inferInstance

section
variable {l : List α} {r : Cost.Rep α} {d : ℕ}
theorem size_300 (e : n < 2 ^ 300) : n.size ≤ 300 := Nat.size_le.2 e
theorem allOf {p : α → Prop} (h : Ev E v l (many r n) c m) (h' : ∀ z : Cost.Held r, Ev E (pair v z.w) (p z.a) (sized b) c' m')
    (e : n < 2 ^ 300) (e' : m' + 400 ≤ d) : Ev E v (∀ x ∈ l, p x) (sized 2)
      (walk c (.num 1) (.ite (.comp .snd .fst) (atCell c') (.num 0))) (m + n * d + 20) := by
  have := size_300 e
  refine Ev.le inferInstance ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left n (show _ ≤ d by omega)) _) _) (by omega)
abbrev mapCode (c c' : Code) : Code := walk (walk c (.num 0) (.pair (atCell c') (.comp .snd .fst))) (.num 0) (.pair .snd (.comp .snd .fst))
theorem mapOf {f : α → γ} {s : Cost.Rep γ} (h : Ev E v l (many r n) c m) (h' : ∀ z : Cost.Held r, Ev E (pair v z.w) (f z.a) s c' m')
    (e : n < 2 ^ 300) (e' : m' + 800 ≤ d) : Ev E v (l.map f) (many s n) (mapCode c c') (m + n * d + 40) := by
  have := size_300 e
  have g := h.revMap h'
  have g' : Ev E v (l.map f).reverse.reverse _ _ _ := inferInstance
  rw [List.reverse_reverse] at g'
  refine g'.le ?_
  have := Nat.mul_le_mul_left n (show (5 + m' + 1 + 3 + 1 + n.size + 23) + (5 + n.size + 23) ≤ d by omega)
  rw [Nat.mul_add] at this; omega
variable [Data α] [Inj α]
abbrev setCode (c : Code) : Code := walk c (.num 0) (ap .put (.comp .snd .fst) (.pair .snd (.num 1)))
theorem membersOf (h : Ev E v l (many (sized b) n) c m) (e : n < 2 ^ 300) (e' : 2 * b + 400 ≤ d) :
    Ev E v l asSet (setCode c) (m + n * d + 20) := by
  have := size_300 e
  refine h.members.le ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left n (show _ ≤ d by omega)) _) _) (by omega)
theorem nodupOf (h : Ev E v l (many (sized b) n) c m) (e : n < 2 ^ 300) (e' : 4 * b + 400 ≤ d) :
    Ev E v l.Nodup (sized 2) (.comp .fst (walk c (.pair (.num 1) (.num 0)) Cost.fresh)) (m + n * d + 30) := by
  have := size_300 e
  refine h.nodup.le ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left n (show _ ≤ d by omega)) _) _) _) _) (by omega)
theorem lookupOf [BEq α] [LawfulBEq α] {s : Cost.Rep γ} {l : List (α × γ)} (h : Ev E v l (many (Cost.both (sized b) s) n) c m) (e : n < 2 ^ 300) (e' : 2 * b + 800 ≤ d) :
    Ev E v (fun x => l.lookup x) (table (maybe s)) (walk (walk c (.num 0) (.pair .snd (.comp .snd .fst))) (.num 0)
      (ap .put (.comp .snd .fst) (.pair (.comp .fst .snd) (.pair (.num 1) (.comp .snd .snd))))) (m + n * d + 40) := by
  have := size_300 e
  refine (Ev.walk (x := ()) (s₀ := fun _ t => t = num 0) (m'' := 2 * b + 20) (fun p t => table (maybe s) (fun x => p.reverse.lookup x) t)
    (inferInstance : Ev E v l.reverse _ _ _) (m' := 1) ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ u x => by rw [u, get_zero]; rfl)
    (fun p y _ _ u t g g' => ?_) fun _ u => by simpa using u).le ?_
  · obtain ⟨y, y'⟩ := y
    have q' := table.put (f' := fun x => (p ++ [(y, y')]).reverse.lookup x) (Ev.soFar (E := E) (v := v) (u := u) g')
      (c' := .comp .fst .snd) (m' := 3) ⟨_, _, rfl, g.1, le_rfl⟩ (Ev.some (c := .comp .snd .snd) (m := 3) ⟨_, _, rfl, g.2, le_rfl⟩) (by simp) fun z g => by simp [List.lookup_cons, beq_false_of_ne g]
    exact (q'.le (by omega)).as fun _ => id
  · have := Nat.mul_le_mul_left n (show (5 + n.size + 23) + (2 * b + 20 + n.size + 23) ≤ d by omega)
    rw [Nat.mul_add] at this; omega
end
theorem listing_made : Made 256 fun g => ∀ (α : Type) E (r : Cost.Rep α) n (l : List α) u w, n < 2 ^ 300 → upto n l.length u →
    (∀ i : ℕ, ∀ y ∈ l[i]?, r y (w.get (code i).path).snd) → Ev E (pair u w) l (many r n) g (n * 2 ^ 12 + 2 ^ 7) :=
  ⟨_, fun α E r n l u w e h h' => by
    have := size_300 e
    have : Ev E (pair u w) l.length (upto n) .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have : Ev E (pair u w) (fun i : Fin l.length => l[i]) (table fun y t => r y t.snd) .snd 1 :=
      ⟨_, _, rfl, fun i => h' i _ (by simp), le_rfl⟩
    have g := mapOf (f := id) (d := 2 ^ 10) (s := r) (c' := .comp .snd .snd) (m' := 3)
      (inferInstance : Ev E (pair u w) (List.ofFn fun i : Fin l.length => l[i]) _ _ _) (fun z => ⟨_, _, rfl, z.ok, le_rfl⟩) e (by omega)
    simp only [List.map_id, Fin.getElem_fin, List.ofFn_getElem] at g
    refine g.le ?_
    have := Nat.mul_le_mul_left n (show 5 * n.size + 30 + 2 * n.size + 17 ≤ 3 * 2 ^ 10 by omega)
    omega, Sized.out.trans (by decide +kernel)⟩

theorem recs_made (G : Setup) : Made 512 fun g => ∀ E β n (s : State G) w, n < 2 ^ 300 → state β n s w →
    Ev E w s.stored (many stored n) g (n * 2 ^ 13 + 2 ^ 8) :=
  ⟨_, fun E β n s w e h => by
    have := size_300 e
    have f : Ev E w () (same (place 2 w)) (placeCode 2) 5 := ⟨_, _, run_place 2 w, rfl, le_rfl⟩
    have g := use2 (Programs.part (r := upto n) (x := s.stored.reverse.length) 0 ⟨by simpa using h.2.2.2.1.1, by simpa using h.1.2⟩ f)
      (Programs.part (r := fun (_ : Unit) t => t = place 1 (place 2 w)) (x := ()) 1 rfl f) fun u t p q =>
        listing_made.spec _ E stored n s.stored.reverse u t e p fun i y m => by
          have : maybe _ s.stored.reverse[i]? _ := h.2.2.2.1.2.1 i; rw [show s.stored.reverse[i]? = some y from m] at this; exact q ▸ this.2
    have g' : Ev E w s.stored.reverse.reverse _ _ _ := inferInstance
    rw [List.reverse_reverse] at g'
    refine g'.le ?_
    have := Nat.mul_le_mul_left n (show 5 + n.size + 23 ≤ 2 ^ 12 by omega)
    omega, Sized.out.trans (by decide +kernel)⟩
theorem tasks_made (G : Setup) : Made 512 fun g => ∀ E β n (s : State G) w, n < 2 ^ 300 → state β n s w →
    Ev E w (s.runs.map (·.transcript.task)) (many task n) g (n * 2 ^ 13 + 2 ^ 8) :=
  ⟨_, fun E β n s w e h => by
    obtain ⟨adds, h₀, h₁, -⟩ := h.2.1
    have f : Ev E w () (same (place 0 w)) (placeCode 0) 1 := ⟨_, _, run_place 0 w, rfl, le_rfl⟩
    have g := use2 (Programs.part (r := upto n) (x := (s.runs.map (less adds)).length) 0 ⟨by simpa using h₀, by simpa using h.1.1⟩ f)
      (Programs.part (r := fun (_ : Unit) t => t = place 1 (place 0 w)) (x := ()) 1 rfl f) fun u t p q =>
        listing_made.spec _ E (lateRun β) n (s.runs.map (less adds)) u t e p fun i y m => by
          have : maybe _ (s.runs[i]?.map _) _ := h₁ i; rw [← List.getElem?_map, show (s.runs.map (less adds))[i]? = some y from m] at this; exact q ▸ this.2
    have g' := mapOf (f := fun a : OnlineRun G => a.transcript.task) (d := 2 ^ 10) g (fun z => ev z.a.transcript.task) e (by omega)
    rw [List.map_map] at g'
    exact g'.le (by omega), Sized.out.trans (by decide +kernel)⟩

instance : Inj Report := ⟨fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h => by
  have := Inj.out (α := Bytes × Bytes × Shared.Gauss.Key × Vec 6 Fq × Bytes) h; simp_all⟩
section
variable {x : Report} [h : Ev E v x (sized b) c m]
instance : Ev E v x.committee (sized b) (.comp (placeCode 0) c) (m + 2) := h.place 0 fun _ ⟨e, u⟩ => by subst e; exact ⟨rfl, (le_pair u).1⟩
instance : Ev E v x.rho (sized 258) (.comp (placeCode 2) c) (m + 6) := h.place 2 fun _ u => u.1 ▸ ⟨rfl, Small.out x.rho⟩
instance : Ev E v x.t (sized (2 ^ 16)) (.comp (placeCode 3) c) (m + 8) :=
  h.place 3 fun _ u => u.1 ▸ ⟨rfl, (size_T x.t).trans (by decide)⟩
end
instance (priority := 430) {x : Report} [h : Ev E v x filed c m] : Ev E v x (sized (2 ^ 16)) c m := h.as fun _ g => g.1
instance {x : Report} [h : Ev E v x filed c m] : Ev E v x.name (sized 520) (.comp (placeCode 1) c) (m + 4) :=
  h.place 1 fun _ u => u.1.1 ▸ ⟨rfl, u.2.1⟩

section
variable {d : Approvals.Hosts G} [h : Ev E v d (logs β n) c m]
instance : Ev E v d.committees (many (Cost.both (sized β) (sized 520)) n) (.comp (placeCode 0) c) (m + 2) :=
  h.place 0 fun _ ⟨_, _, _, _, _, e, u⟩ => e ▸ u.1
instance : Ev E v d.disk (many (Cost.both cnt filed) n) (.comp (placeCode 1) c) (m + 4) := h.place 1 fun _ ⟨_, _, _, _, _, e, u⟩ => e ▸ u.2.1
instance : Ev E v d.spent (many spending n) (.comp (placeCode 2) c) (m + 6) := h.place 2 fun _ ⟨_, _, _, _, _, e, u⟩ => e ▸ u.2.2.1
instance : Ev E v d.opened (many (Cost.both cnt (sized β)) n) (.comp (placeCode 3) c) (m + 8) :=
  h.place 3 fun _ ⟨_, _, _, _, _, e, u⟩ => e ▸ u.2.2.2.1
instance : Ev E v d.vouched (many (Cost.both cnt filed) n) (.comp (placeCode 4) c) (m + 10) :=
  h.place 4 fun _ ⟨_, _, _, _, _, e, u⟩ => e ▸ u.2.2.2.2
end
end MoulinMajority.Counted.Cheaters
