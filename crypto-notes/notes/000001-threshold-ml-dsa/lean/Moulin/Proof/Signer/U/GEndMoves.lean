import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinUnaided.Proof.Box.EndPaysAll
noncomputable section
namespace Moulin.Proof.FirmUp.End
open Classical Finset Function Shared.Games Common MoulinUnaided.Box
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {s s' : State G} {f : ℕ → Prop}

structure Moves (s s' : State G) (f : ℕ → Prop) : Prop where
  runs : ∀ (r : ℕ) u, s.runs[r]? = some u → s'.runs[r]? = some u
  waves : ∀ (c : ℕ) a, s.requests[c]? = some a → ∃ b, s'.requests[c]? = some b ∧ b.party = a.party ∧ b.run = a.run ∧
    b.start = a.start ∧ b.A = a.A ∧ b.mu = a.mu ∧ b.m = a.m ∧ (a.out2 = none → b.out2 = none) ∧
    (¬ f c → b.W = a.W ∧ ∀ i, b.attempts.Late i → a.attempts.Late i)
  new : ∀ (c : ℕ) b, s'.requests[c]? = some b → s.requests[c]? = none → ∀ i, ¬ b.attempts.Late i

namespace Moves
theorem same (hr : s'.runs = s.runs) (hw : s'.requests = s.requests) : Moves s s' f :=
  ⟨fun r u h => hr ▸ h, fun c a h => ⟨a, hw ▸ h, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => ⟨rfl, fun _ y => y⟩⟩,
    fun c b h h' => by rw [hw, h'] at h; cases h⟩
theorem refl : Moves s s f := same rfl rfl
theorem start {u : Run G} (hr : s'.runs = s.runs ++ [u]) (hw : s'.requests = s.requests) : Moves s s' f :=
  ⟨fun r u' h => by rw [hr]; exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1).trans h,
    fun c a h => ⟨a, hw ▸ h, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => ⟨rfl, fun _ y => y⟩⟩,
    fun c b h h' => by rw [hw, h'] at h; cases h⟩
theorem append {b : Request G} (hr : s'.runs = s.runs) (hw : s'.requests = s.requests ++ [b]) (hb : ∃ x, b.attempts = .two x) :
    Moves s s' f := by
  refine ⟨fun r u h => hr ▸ h, fun c a h => ⟨a, ?_, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => ⟨rfl, fun _ y => y⟩⟩,
    fun c b' h h' => ?_⟩
  · rw [hw]; exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1).trans h
  · rw [hw] at h
    have hc : s.requests.length ≤ c := List.getElem?_eq_none_iff.1 h'
    rw [List.getElem?_append_right hc] at h
    obtain ⟨x, hx⟩ := hb
    rcases e : c - s.requests.length with _ | k
    · rw [e] at h; cases h; intro i; rw [hx]; exact id
    · rw [e] at h; simp at h
theorem set {c : ℕ} {a b : Request G} (ha : s.requests[c]? = some a) (hr : s'.runs = s.runs) (hw : s'.requests = s.requests.set c b)
    (e : b.party = a.party ∧ b.run = a.run ∧ b.start = a.start ∧ b.A = a.A ∧ b.mu = a.mu ∧ b.m = a.m)
    (o : a.out2 = none → b.out2 = none) (w : ¬ f c → b.W = a.W ∧ ∀ i, b.attempts.Late i → a.attempts.Late i) : Moves s s' f := by
  refine ⟨fun r u h => hr ▸ h, fun k a' h => ?_, fun k b' h h' => ?_⟩
  · by_cases hk : k = c
    · subst hk
      rw [ha] at h; cases h
      refine ⟨b, ?_, e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2, o, w⟩
      rw [hw, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1]
    · refine ⟨a', ?_, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => ⟨rfl, fun _ y => y⟩⟩
      rw [hw, List.getElem?_set_ne (Ne.symm hk)]; exact h
  · rw [hw, List.getElem?_set] at h
    split_ifs at h with hk
    · subst hk; rw [ha] at h'; cases h'
    · rw [h'] at h; cases h
theorem trans {s'' : State G} (h : Moves s s' fun _ => False) (h' : Moves s' s'' fun _ => False) :
    Moves s s'' fun _ => False := by
  refine ⟨fun r u e => h'.runs r u (h.runs r u e), fun c a e => ?_, fun c b e e' i => ?_⟩
  · obtain ⟨b, hb, e1, e2, e3, e4, e5, e6, o, w⟩ := h.waves c a e
    obtain ⟨d, hd, d1, d2, d3, d4, d5, d6, o', w'⟩ := h'.waves c b hb
    exact ⟨d, hd, d1.trans e1, d2.trans e2, d3.trans e3, d4.trans e4, d5.trans e5, d6.trans e6, fun z => o' (o z),
      fun n => ⟨(w' id).1.trans (w id).1, fun i y => (w id).2 i ((w' id).2 i y)⟩⟩
  · cases e'' : s'.requests[c]? with
    | none => exact h'.new c b e e'' i
    | some b' =>
      obtain ⟨d, hd, -, -, -, -, -, -, -, w'⟩ := h'.waves c b' e''
      rw [hd] at e; cases e
      exact fun y => h.new c b' e'' e' i ((w' id).2 i y)
end Moves

def Fresh : Call G → ℕ → Prop
  | .turn c (.two _), c' => c = c'
  | _, _ => False
theorem on_ite {P : Msg × State G → Prop} {e : Prop} [Decidable e] {v : Msg × State G} (h : P v) :
    ∀ z ∈ (if e then some v else none), P z := by split_ifs; exacts [on_some h, nofun]
theorem after_moves (r j u L y yq k) : Yields (fun o => ∀ z ∈ o, Moves s z.2 f) (s.after r j u L y yq k) := by
  cases k with
  | rho => exact fun _ _ => on_some (Moves.same rfl rfl)
  | weights => exact fun _ => on_some (Moves.same rfl rfl)
  | serve => exact on_some (Moves.same rfl rfl)
  | _ => exact on_ite (Moves.same rfl rfl)
theorem answer_moves (x : Call G) (s : State G) : Yields (fun o => Moves s o.2 (Fresh x)) (answer x s) := by
  cases x with
  | ora z => exact .map (.all fun _ => .refl)
  | look => exact .pure .refl
  | toss ρ v => simp only [answer, State.toss]; split_ifs; exacts [.map (.all fun _ => .same rfl rfl), .pure .refl]
  | keygen N =>
    simp only [answer]; split
    · exact .any fun _ => .any fun _ => .pure (.start (u := .keygen _ _ _) rfl rfl)
    · exact .pure .refl
  | batch P key nb x =>
    simp only [answer]; split
    · exact .any fun _ => .any fun _ => .any fun _ => .any fun _ => .pure (.start (u := .batch _ _) rfl rfl)
    · exact .pure .refl
  | reshare P key N =>
    simp only [answer]; split
    · exact .any fun _ => .any fun _ => .any fun _ => .pure (.start (u := .reshare _ _ _ _) rfl rfl)
    · exact .pure .refl
  | net r j x =>
    refine .inRun (P := fun s' => Moves s s' _) (fun _ => .refl) fun u _ => ?_
    have h (o : Option (Msg × State G)) (h : ∀ z ∈ o, Moves s z.2 (Fresh (.net r j x))) : Moves s (o.elim s (·.2)) (Fresh (.net r j x)) := by
      cases o; exacts [.refl, h _ rfl]
    refine Yields.mono ?_ fun o y => h o y
    unfold State.step
    dsimp only
    split <;> first | exact .pure (on_some (Moves.same rfl rfl)) | exact .pure (on_ite (Moves.same rfl rfl)) | exact .pure nofun | skip
    · split_ifs; exacts [after_moves .., .pure nofun]
    · unfold State.begin; dsimp only
      split_ifs <;> first | exact .any fun _ => .pure (on_some (Moves.append rfl rfl ⟨_, rfl⟩)) | exact .pure nofun
  | relay r j L =>
    refine .inRun (P := fun s' => Moves s s' _) (fun _ => .refl) fun u _ => ?_
    have h (o : Option (Msg × State G)) (h : ∀ z ∈ o, Moves s z.2 (Fresh (.relay r j L))) : Moves s (o.elim s (·.2)) (Fresh (.relay r j L)) := by
      cases o; exacts [.refl, h _ rfl]
    refine Yields.mono ?_ fun o y => h o y
    unfold State.follow
    split
    · split_ifs
      · exact .any fun _ => .pure (on_some (Moves.same rfl rfl))
      · exact .pure nofun
    · split_ifs; exacts [.pure (on_some (Moves.same rfl rfl)), .pure nofun]
    · exact .pure nofun
  | turn c x =>
    refine .inWave (P := fun s' => Moves s s' _) .refl fun u a e _ => ?_
    have h (o : Option (Msg × State G)) (h : ∀ z ∈ o, Moves s z.2 (Fresh (.turn c x))) : Moves s (o.elim s (·.2)) (Fresh (.turn c x)) := by
      cases o; exacts [.refl, h _ rfl]
    refine Yields.mono ?_ fun o y => h o y
    unfold State.turn
    dsimp only
    split
    · next _ _ y ts ht =>
      refine .any fun picks => .pure ?_
      have w : ¬ Fresh (G := G) (.turn c (.two y)) c → False := fun n => n rfl
      split_ifs
      · exact on_some (Moves.set e rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ id fun n => (w n).elim)
      · exact on_some (Moves.set e rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ id fun n => (w n).elim)
    · next _ _ y ts ht =>
      refine .pure (on_some (Moves.set e rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ id fun _ => ⟨rfl, fun i l => ?_⟩))
      rw [ht]; simp only [Attempts.Late, Option.isSome_map] at l ⊢; exact l
    · exact .pure (on_some (Moves.set e rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ id fun _ => ⟨rfl, fun i l => l.elim⟩))
    · exact .pure nofun
  | unpad c =>
    refine .inWave (P := fun s' => Moves s s' _) .refl fun u a e _ => ?_
    have h (o : Option (Msg × State G)) (h : ∀ z ∈ o, Moves s z.2 (Fresh (G := G) (.unpad c))) : Moves s (o.elim s (·.2)) (Fresh (G := G) (.unpad c)) := by
      cases o; exacts [.refl, h _ rfl]
    refine Yields.mono ?_ fun o y => h o y
    unfold State.unpad
    split
    any_goals split_ifs
    all_goals first
      | exact .pure (on_some (Moves.set e rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => rfl) fun _ => ⟨rfl, fun _ y => y⟩))
      | exact .pure (on_some (Moves.set e rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun z => z) fun _ => ⟨rfl, fun _ y => y⟩))
      | exact .pure nofun
end Moulin.Proof.FirmUp.End
