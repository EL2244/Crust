-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.GameLists`.
import MoulinHelped.Adaptive.Counted.Proof.Code.GameLMore
open Cost MoulinMajority
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {γ : Type} {β : ℕ} {E : Library} {v : Val} {c c' : Code} {b m m' n : ℕ} {j : Party G} {I : SessionId G}

theorem ev_byRid {f : SessionId G → γ} {r} (h : Ev E v f (keyedBy Seated rkey r) c m) (h' : Ev E v I rid c' m') :
    Ev E v (f I) (r I) (ap .get c c') (m + m' + 2 * 2 ^ 30 + 2) := keyedBy.get h (h'.as fun _ u => u.2.1) (h'.fact fun _ u => u.1)

/-! ## The reads of the indexes -/
section
variable {l : List (OnlineRun G)} (h : Ev E v l (lates β) c m)
include h
theorem ev_latesAt {x : ℕ × ℕ} (h' : Ev E v x (sized b) c' m') :
    Ev E v (numbers (homeOf · = x) l) (many cnt l.length) (ap .get (.comp (placeCode 2) c) c') (m + m' + 2 * b + 8) :=
  (table.get (f := fun x => numbers (homeOf · = x) l) (h.place 2 fun _ ⟨_, u⟩ => u.2.2.1) h').le (by omega)
theorem ev_latesOf (h' : Ev E v j (sized b) c' m') :
    Ev E v (numbers (·.party = j) l) (many cnt l.length) (ap .get (.comp (placeCode 5) c) c') (m + m' + 2 * b + 14) :=
  (table.get (f := fun j => numbers (·.party = j) l) (h.place 5 fun _ ⟨_, u⟩ => u.2.2.2.2.2.1) h').le (by omega)
theorem ev_steps : Ev E v (fun i : ℕ => l[i]?.elim .other lastStep) (table step) (.comp (placeCode 4) c) (m + 10) :=
  h.place 4 fun _ ⟨_, u⟩ => u.2.2.2.2.1
end
theorem ev_earlies {l : List (PrepRun G)} (h : Ev E v l (earlies β) c m) (g : l.length ≤ n) :
    Ev E v l.length (upto n) (.comp (placeCode 0) c) (m + 2) := ev_count h (fun _ u => u.1) g
theorem ev_earliesOf {l : List (PrepRun G)} (h : Ev E v l (earlies β) c m) (h' : Ev E v j (sized b) c' m') :
    Ev E v (numbers (·.party = j) l) (many cnt l.length) (ap .get (.comp (placeCode 2) c) c') (m + m' + 2 * b + 8) :=
  (table.get (f := fun j => numbers (·.party = j) l) (h.place 2 fun _ u => u.2.2) h').le (by omega)
section
variable {l : List (Party G × KeyInfo × Vals)} (h : Ev E v l recorded c m)
include h
theorem ev_keys (g : l.length ≤ n) : Ev E v (l.map fun y => (y.1, y.2.1)) (sized (n * 2 ^ 17 + 1)) (.comp (placeCode 3) c) (m + 8) :=
  h.place 3 fun _ u => ⟨u.2.2.2.1.1, u.2.2.2.1.2.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ g))⟩
theorem ev_storedOf (h' : Ev E v j (sized b) c' m') :
    Ev E v (l.filter (·.1 = j)) (many stored l.length) (ap .get (.comp (placeCode 4) c) c') (m + m' + 2 * b + 12) :=
  (table.get (f := fun j => l.filter (·.1 = j)) (h.place 4 fun _ u => u.2.2.2.2) h').le (by omega)
end
theorem ev_logged {l : List (Tag G)} (h : Ev E v l (tagged β) c m) (g : l.length ≤ n) : Ev E v l (logged β n) (.comp .snd c) (m + 2) :=
  h.comp fun _ u => ⟨_, 1, rfl, ⟨u.2.1, g, u.2.2⟩, le_rfl⟩
section
variable {l : List (SessionId G × (Party G → OutputShares))} (h : Ev E v l passes c m)
include h
theorem ev_passed (h' : Ev E v I rid c' m') : Ev E v (passedAt l I) (maybe (_root_.Cost.both cnt (_root_.Cost.both cnt (atSeats I.1 keep))))
    (ap .get (.comp (placeCode 2) c) c') (m + m' + 2 ^ 31 + 8) :=
  (ev_byRid (f := passedAt l) (h.place 2 fun _ u => u.2.2.1) h').le (by omega)
theorem ev_due {ρ : ℕ} (h' : Ev E v ρ (sized b) c' m') : Ev E v (Stored.due l ρ).reverse (many (_root_.Cost.both cnt rid) l.length)
    (ap .get (.comp (placeCode 3) c) c') (m + m' + 2 * b + 10) :=
  (table.get (f := fun ρ => (Stored.due l ρ).reverse) (h.place 3 fun _ u => u.2.2.2.1) h').le (by omega)
theorem ev_committed {no : ℕ} (h' : Ev E v no (sized b) c' m') :
    Ev E v (l[no]?.map (·.1)) (maybe rid) (ap .get (.comp (placeCode 4) c) c') (m + m' + 2 * b + 12) :=
  (table.get (f := fun no : ℕ => l[no]?.map (·.1)) (h.place 4 fun _ u => u.2.2.2.2) h').le (by omega)
end
section
variable {l : List (SessionId G × Table G)} (h : Ev E v l drawnBy c m)
include h
theorem ev_drawn (h' : Ev E v I rid c' m') : Ev E v (l.lookup I) (maybe (streams I.1)) (ap .get (.comp .fst c) c') (m + m' + 2 ^ 31 + 4) :=
  (ev_byRid (f := fun I => l.lookup I) (h.place 0 fun _ u => u.1) h').le (by omega)
theorem ev_drawnOf (h' : Ev E v j (sized b) c' m') : Ev E v ((l.filter fun y => j ∈ seats y.1.1).map (·.1)) (many rid l.length)
    (ap .get (.comp .snd c) c') (m + m' + 2 * b + 4) :=
  (table.get (f := fun j => (l.filter fun y => j ∈ seats y.1.1).map (·.1)) (h.comp (c' := .snd) fun _ u => ⟨_, 1, rfl, u.2, le_rfl⟩) h').le (by omega)
end

/-! ## The streams of a session: a new table and a changed one -/
theorem drawPush_made (k : Kit G) : Made (2 ^ 12) fun c => ∀ E β π [Lends E G k β π] (l : List (SessionId G × Table G)) I T wl wI wT,
    drawnBy l wl → rid I wI → streams I.1 T wT → Ev E (tuple [wl, wI, wT]) ((I, T) :: l) drawnBy c (2 ^ 31 + 2 ^ 19 + 2 * π) :=
  ⟨_, fun E β π _ l I T wl wI wT h hI hT => by
    have f₁ : Ev E (tuple [wl, wI, wT]) l drawnBy .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have f₂ : Ev E (tuple [wl, wI, wT]) I rid (placeCode 1) 3 := ⟨_, _, run_place 1 _, hI, le_rfl⟩
    have f₃ : Ev E (tuple [wl, wI, wT]) T (streams I.1) (placeCode 2) 5 := ⟨_, _, run_place 2 _, hT, le_rfl⟩
    have f₄ : Ev E (tuple [wl, wI, wT]) I.1 task _ _ := f₂.place 0 fun _ p => p.2.2
    let g (j : Party G) := (l.filter fun y => j ∈ seats y.1.1).map (·.1)
    have f₅ : Ev E (tuple [wl, wI, wT]) (fun j => if j ∈ seats I.1 then I :: g j else g j) (table (many rid (l.length + 1))) _ _ :=
      Ev.walk (fun d => table (many rid (l.length + 1)) fun j => if j ∈ d then I :: g j else g j) (ev (seats I.1))
        (f₁.comp (c' := .snd) (e' := g) fun _ u => ⟨_, 1, rfl, u.2, le_rfl⟩) (fun _ p j => by simpa using (p j).le ((p j).1.trans (Nat.le_succ _)))
        (fun d j _ _ u s q p => (table.put (Ev.soFar p) (ev_snd q) (((f₂.inRound.two (ev_drawnOf f₁.inRound (ev_snd q))).as (e' := I :: g j)
          fun _ ⟨_, _, e, p, q⟩ => e ▸ many.cons p q).atCell) (by simp) fun z e => by simp [e]).as fun _ => id) fun _ => id
    refine (((keyedBy.put (f' := fun J => ((I, T) :: l).lookup J) (f₁.place 0 fun _ u => u.1) (f₂.as fun _ p => p.2.1) f₃.some
      (fun z p => rkey_one p hI.1) (by simp) fun z _ e => by simp [List.lookup_cons, beq_false_of_ne e]).two f₅).as ?_).le (by simp only [sizes]; omega)
    rintro _ ⟨_, _, rfl, p, q⟩
    exact ⟨p, fun j => by have := q j; by_cases e : j ∈ seats I.1 <;> simpa [e, g, Val.snd] using this⟩, Sized.out.trans (by decide +kernel)⟩
theorem lookup_swap {κ : Type} [BEq κ] [LawfulBEq κ] [DecidableEq κ] (I : κ) (T : γ) (J) : ∀ l : List (κ × γ),
    (l.map fun y => if y.1 = I then (I, T) else y).lookup J = if J = I then (l.lookup I).map fun _ => T else l.lookup J
  | [] => by simp
  | (K, x) :: l => by
    have := lookup_swap I T J l
    by_cases e : K = I <;> by_cases e' : J = I <;> by_cases e'' : J = K <;> simp_all [List.lookup_cons, beq_false_of_ne]
theorem drawSet_made (G : Setup) : Made (2 ^ 8) fun c => ∀ E (l : List (SessionId G × Table G)) I T wl wI wT,
    drawnBy l wl → rid I wI → streams I.1 T wT →
    Ev E (tuple [wl, wI, wT]) (l.map fun y => if y.1 = I then (I, T) else y) drawnBy c (2 ^ 32 + 64) :=
  ⟨_, fun E l I T wl wI wT h hI hT => by
    have f₁ : Ev E (tuple [wl, wI, wT]) l drawnBy .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have f₂ : Ev E (tuple [wl, wI, wT]) I rid (placeCode 1) 3 := ⟨_, _, run_place 1 _, hI, le_rfl⟩
    have f₃ : Ev E (tuple [wl, wI, wT]) T (streams I.1) (placeCode 2) 5 := ⟨_, _, run_place 2 _, hT, le_rfl⟩
    refine (((keyedBy.put (f' := fun J => (l.map fun y => if y.1 = I then (I, T) else y).lookup J) (f₁.place 0 fun _ u => u.1) (f₂.as fun _ p => p.2.1)
      (Ev.caseOption (·.map fun _ => T) (ev_drawn f₁ f₂) evNone fun _ => f₃.inRound.some) (fun z p => rkey_one p hI.1) (by rw [lookup_swap, if_pos rfl])
      fun z _ e => by rw [lookup_swap, if_neg e]).two (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E (tuple [wl, wI, wT]) () (same wl.snd) (.comp .snd .fst) 3)).as ?_).le (by omega)
    rintro _ ⟨_, _, rfl, p, rfl⟩
    refine ⟨p, fun j => ?_⟩
    have e : (l.map fun y => if y.1 = I then (I, T) else y).map (·.1) = l.map (·.1) := by
      rw [List.map_map]; exact List.map_congr_left fun y _ => by by_cases g : y.1 = I <;> simp [g]
    have g (l : List (SessionId G × Table G)) : (l.filter fun y => j ∈ seats y.1.1).map (·.1) = (l.map (·.1)).filter fun J => j ∈ seats J.1 := by
      rw [List.filter_map]; rfl
    have := h.2 j; dsimp only at this ⊢; rwa [g, e, ← g, List.length_map], Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code
