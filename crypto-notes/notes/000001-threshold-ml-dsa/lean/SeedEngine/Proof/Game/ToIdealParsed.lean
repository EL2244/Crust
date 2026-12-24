import SeedEngine.Proof.Game.Front
/-! Each run in the simulator holds a request of the profile. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

namespace Ends
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type}
theorem bind {P : α → Prop} {P' : β → Prop} {c : Prog Q R α} {f : α → Prog Q R β} (h : Common.Leaves P c)
    (hf : ∀ a, P a → Common.Leaves P' (f a)) : Common.Leaves P' (c >>= f) := by
  induction c with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem triv (c : Prog Q R α) : Common.Leaves (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem seq {P' : β → Prop} (c : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Common.Leaves P' (f a)) :
    Common.Leaves P' (c >>= f) := bind (triv c) fun a _ => hf a
theorem map {P' : β → Prop} (c : Prog Q R α) {f : α → β} (hf : ∀ a, P' (f a)) : Common.Leaves P' (f <$> c) := seq c hf
theorem map' {P : α → Prop} {P' : β → Prop} {c : Prog Q R α} {f : α → β} (h : Common.Leaves P c) (hf : ∀ a, P a → P' (f a)) :
    Common.Leaves P' (f <$> c) := bind h hf
theorem pure {P : α → Prop} {a : α} (h : P a) : Common.Leaves P (Pure.pure a : Prog Q R α) := h
theorem via {P : α → Prop} {c : Prog Q R α} (h : Common.Leaves P c) (g : (x : Q) → Prog Q' R' (R x)) :
    Common.Leaves P (c.via g) := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact seq (g x) fun r => ih r (h r)
end Ends

/-- Each run that goes on holds a request that the profile parses. -/
def Parsed (X : G.Profile) (s : G.Sim) : Prop :=
  ∀ i n L, s.runs i n = .joining L ∨ s.runs i n = .live L → ∃ x, X.parse x = some L.req

theorem parsed_first : Parsed X Sim₀ := fun _ _ _ h => by rcases h with h | h <;> cases h

/-- A state whose runs differ in one entry. -/
theorem Parsed.put {s s' : G.Sim} (hs : Parsed X s) {i : G.H} {n : ℕ} {b : G.Mirror} (e : s'.runs = put s.runs i n b)
    (hb : ∀ L, b = .joining L ∨ b = .live L → ∃ x, X.parse x = some L.req) : Parsed X s' := by
  intro j m L h
  rw [e] at h
  unfold Setting.put at h
  by_cases hj : j = i
  · subst hj
    rw [update_self] at h
    by_cases hm : m = n
    · subst hm
      rw [update_self] at h
      exact hb L h
    · rw [update_of_ne hm] at h
      exact hs j m L h
  · rw [update_of_ne hj] at h
    exact hs j m L h

theorem Parsed.live {s s' : G.Sim} (hs : Parsed X s) {i : G.H} {n : ℕ} {L : G.Copy} (e : s'.runs = Setting.put s.runs i n (.live L))
    (hL : ∃ x, X.parse x = some L.req) : Parsed X s' :=
  hs.put e fun L' h => by
    rcases h with h | h <;> cases h
    exact hL

theorem Parsed.over {s s' : G.Sim} (hs : Parsed X s) {i : G.H} {n : ℕ} (e : s'.runs = Setting.put s.runs i n .over) :
    Parsed X s' := hs.put e fun L' h => by rcases h with h | h <;> cases h

theorem parsed_fails {s : G.Sim} (hs : Parsed X s) (i : G.H) (n : ℕ) : Common.Leaves (Parsed X) (fails s i n) :=
  Ends.map _ fun _ => hs.over rfl

theorem parsed_sends {s : G.Sim} (hs : Parsed X s) (N : G.Matching) (j : G.H) (n : ℕ) {L : G.Copy}
    (hL : ∃ x, X.parse x = some L.req) (T : G.Track) : Common.Leaves (fun r => Parsed X r.2) (sends X N s j n L T) := by
  unfold sends
  dsimp only
  split
  · split
    · exact Ends.seq _ fun _ => Ends.pure (hs.live rfl hL)
    · exact Ends.pure (hs.live rfl hL)
  · exact Ends.seq _ fun _ => Ends.seq _ fun _ => Ends.seq _ fun _ => Ends.pure (hs.live rfl hL)

theorem parsed_sends₀ {s : G.Sim} (hs : Parsed X s) (N : G.Matching) (j : G.H) (n : ℕ) {L : G.Copy}
    (hL : ∃ x, X.parse x = some L.req) (T : G.Track) : Common.Leaves (fun r => Parsed X r.2) (sends₀ X N s j n L T) := by
  unfold sends₀
  split
  · exact Ends.seq _ fun _ => Ends.pure (hs.live rfl hL)
  · exact Ends.via (parsed_sends hs N j n hL T) _

theorem parsed_simulator (c : G.Bare) {s : G.Sim} (hs : Parsed X s) :
    Common.Leaves (fun r => Parsed X r.2) (simulator X M c s) := by
  have stop {β : Type} (b : β) (i n) : Common.Leaves (fun r : β × G.Sim => Parsed X r.2) ((b, ·) <$> fails s i n) :=
    Ends.map' (parsed_fails hs i n) fun _ h => h
  cases c with
  | fix k => exact Ends.map _ fun _ => hs
  | started i n x rid =>
    rw [simulator]
    split
    · exact hs
    · next y hy =>
      exact Ends.seq _ fun _ => Ends.pure (hs.put rfl fun L h => by
        rcases h with h | h <;> cases h
        exact ⟨x, hy⟩)
  | join i n y =>
    rw [simulator]
    split
    · next L hL =>
      split
      · split
        · exact Ends.seq _ fun _ => parsed_sends hs _ _ _ (hs _ _ _ (.inl hL)) _
        · exact stop _ _ _
      · exact hs
    · exact hs
  | reply i n e =>
    rw [simulator]
    split
    · next L hL =>
      split
      · split
        · refine Ends.seq _ fun o => ?_
          cases o with
          | none => exact stop _ _ _
          | some v =>
            dsimp only
            split <;> exact Ends.seq _ fun _ => parsed_sends (L := { L with view := v }) hs _ _ _ (hs _ _ L (.inr hL)) _
        · exact stop _ _ _
      · exact hs
    · exact hs
  | aside i n p y =>
    rw [simulator]
    split
    · next L hL =>
      split
      · exact Ends.pure (hs.live rfl (hs _ _ L (.inr hL)))
      · exact stop _ _ _
    · exact hs
  | verdict i n y =>
    rw [simulator]
    split
    · split
      · refine Ends.seq _ fun _ => ?_
        split
        · exact Ends.seq _ fun _ => Ends.pure (hs.over rfl)
        · exact stop _ _ _
      · exact hs
    · exact hs

theorem parsed_simulator₀ (c : G.Bare) {s : G.Sim} (hs : Parsed X s) :
    Common.Leaves (fun r => Parsed X r.2) (simulator₀ X M c s) := by
  have stop {β : Type} (b : β) (i n) : Common.Leaves (fun r : β × G.Sim => Parsed X r.2) ((b, ·) <$> plain (fails s i n)) :=
    Ends.map' (Ends.via (parsed_fails hs i n) _) fun _ h => h
  cases c with
  | fix k => exact Ends.bind (Ends.via (parsed_simulator (.fix k) hs) _) fun _ h => Ends.seq _ fun _ => Ends.pure h
  | join i n y =>
    rw [simulator₀]
    split
    · next L hL =>
      split
      · split
        · exact Ends.seq _ fun _ => parsed_sends₀ hs _ _ _ (hs _ _ _ (.inl hL)) _
        · exact stop _ _ _
      · exact hs
    · exact hs
  | reply i n e =>
    rw [simulator₀]
    split
    · next L hL =>
      split
      · split
        · refine Ends.seq _ fun o => ?_
          cases o with
          | none => exact stop _ _ _
          | some v =>
            dsimp only
            split <;> exact Ends.seq _ fun _ => parsed_sends₀ (L := { L with view := v }) hs _ _ _ (hs _ _ L (.inr hL)) _
        · exact stop _ _ _
      · exact hs
    · exact hs
  | started i n x rid => exact Ends.via (parsed_simulator (.started i n x rid) hs) _
  | aside i n p y => exact Ends.via (parsed_simulator (.aside i n p y) hs) _
  | verdict i n y => exact Ends.via (parsed_simulator (.verdict i n y) hs) _

theorem parsed_front₀ (c : G.Call) {s : G.Sim} (hs : Parsed X s) : Common.Leaves (fun r => Parsed X r.2) (front₀ X M c s) := by
  cases c with
  | fix k => exact parsed_simulator₀ (.fix k) hs
  | join i n y e => exact Ends.seq _ fun _ => parsed_simulator₀ (.join i n y) hs
  | reply i n y e => exact Ends.seq _ fun _ => parsed_simulator₀ (.reply i n y) hs
  | start i x priv =>
    refine Ends.via (Ends.seq _ fun a => ?_) _
    rcases a with _ | ⟨rid, n⟩
    · exact hs
    · exact Ends.map' (Ends.via (parsed_simulator (.started i n x rid) hs) _) fun _ h => h
  | aside i n p y => exact Ends.via (Ends.via (parsed_simulator (.aside i n p y) hs) _) _
  | verdict i n y => exact Ends.via (Ends.via (parsed_simulator (.verdict i n y) hs) _) _
  | hash z => exact fun _ => hs
  | store k l v y => exact fun _ => hs
  | draw i => exact fun _ => hs
  | result i n => exact fun _ => hs
  | peek i n l => exact fun _ => hs

end SeedEngine.Proof.Game
