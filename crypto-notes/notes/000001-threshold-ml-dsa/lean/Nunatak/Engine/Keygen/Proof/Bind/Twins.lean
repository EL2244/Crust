import Nunatak.Engine.Keygen.Proof.Bind.Side
/-! # Rules for the relation between the two sides of one pair -/
noncomputable section
namespace Nunatak.Engine.Keygen.Bind
open Classical Function Common Nunatak.Protocol Nunatak.Whole Sound
variable {G : FieldQ} {κ : Kem} {Yb Y α : Type} {L : ℕ}
variable {c : Party} (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ) {K : Party → ℕ} {w : Draws κ}
  {s s' : List (Run G κ Y)}

theorem honest_cases : ∀ c i : Party, i ≠ c → i = c + 1 ∧ third i c = c + 2 ∨ i = c + 2 ∧ third i c = c + 1 := by decide
theorem low_le {i : Party} (hi : i ≠ c) : low c K ≤ K i := by
  rcases honest_cases c i hi with ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [min_le_left _ _, min_le_right _ _]
theorem low_eq {i : Party} (hi : i ≠ c) (h : low c K < K i) : K (third i c) = low c K := by
  unfold low at *
  rcases honest_cases c i hi with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e] <;> omega
theorem Twins.get (h : Twins c K s s') {k : ℕ} {r : Run G κ Y} (e : s[k]? = some r) :
    ∃ r', s'[k]? = some r' ∧ r'.note = r.note ∧ Alike c K k r.run r'.run := by
  have l : k < s'.length := h.1 ▸ (List.getElem?_eq_some_iff.1 e).1
  exact ⟨s'[k], List.getElem?_eq_getElem l, h.2 k r _ e (List.getElem?_eq_getElem l)⟩
theorem Twins.none (h : Twins c K s s') {k : ℕ} (e : s[k]? = none) : s'[k]? = none :=
  List.getElem?_eq_none_iff.2 (h.1 ▸ List.getElem?_eq_none_iff.1 e)
theorem Twins.notes (h : Twins c K s s') : s'.map Run.note = s.map Run.note := by
  refine List.ext_getElem? fun k => ?_
  rw [List.getElem?_map, List.getElem?_map]
  rcases e : s[k]? with _ | r
  · rw [h.none e]
  · obtain ⟨r', e', n, -⟩ := h.get e
    rw [e', Option.map_some, Option.map_some, n]
theorem Twins.set (h : Twins c K s s') (k : ℕ) {u u' : Run G κ Y} (n : u'.note = u.note) (a : Alike c K k u.run u'.run) :
    Twins c K (s.set k u) (s'.set k u') := by
  refine ⟨by simpa using h.1, fun m r r' e e' => ?_⟩
  by_cases x : k = m
  · subst x
    rw [List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.1 e).1)] at e
    rw [List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.1 e').1)] at e'
    cases e; cases e'; exact ⟨n, a⟩
  · rw [List.getElem?_set_ne x] at e e'
    exact h.2 m r r' e e'
theorem getElem?_snoc {β : Type} {l : List β} {b a : β} {m : ℕ} (e : (l ++ [b])[m]? = some a) :
    l[m]? = some a ∨ m = l.length ∧ a = b := by
  by_cases x : m < l.length
  · exact .inl ((List.getElem?_append_left x).symm.trans e)
  · have l' := (List.getElem?_eq_some_iff.1 e).1
    obtain rfl : m = l.length := by simp at l'; omega
    rw [List.getElem?_concat_length] at e
    exact .inr ⟨rfl, (Option.some.inj e).symm⟩
theorem Twins.append (h : Twins c K s s') {u u' : Run G κ Y} (n : u'.note = u.note) (a : Alike c K s.length u.run u'.run) :
    Twins c K (s ++ [u]) (s' ++ [u']) := by
  refine ⟨by simpa using h.1, fun m r r' e e' => ?_⟩
  rcases getElem?_snoc e with e | ⟨rfl, rfl⟩ <;> rcases getElem?_snoc e' with e' | ⟨x, rfl⟩
  · exact h.2 m r r' e e'
  · have := (List.getElem?_eq_some_iff.1 e).1
    have := h.1
    omega
  · have := (List.getElem?_eq_some_iff.1 e').1
    have := h.1
    omega
  · exact ⟨n, a⟩
theorem Twins.checks (h : Twins c K s s') {r r' : Run G κ Y} (n : r'.note = r.note) (i : Party) (d : Str64) (src : Option ℕ) :
    Checks c s' r' i d src = Checks c s r i d src := by
  unfold Checks named
  rw [n]
  rcases src with _ | a
  · rfl
  rw [Option.bind_some, Option.bind_some]
  rcases e : s[a]? with _ | u
  · rw [h.none e]
  · obtain ⟨u', e', n', -⟩ := h.get e
    rw [e', Option.bind_some, Option.bind_some, n']
theorem Twins.named (h : Twins c K s s') {i : Party} (hi : i ≠ c) (src : Option ℕ) :
    ((named s' src).bind fun u => u.run.sent 1 (third i c) i) = (named s src).bind fun u => u.run.sent 1 (third i c) i := by
  unfold Bind.named
  rcases src with _ | a
  · rfl
  rw [Option.bind_some, Option.bind_some]
  rcases e : s[a]? with _ | u
  · rw [h.none e]
  · obtain ⟨u', e', -, x⟩ := h.get e
    have := (x _ (third_facts i c hi).1).1
    rw [(third_facts i c hi).2.2] at this
    rw [e', Option.bind_some, Option.bind_some, this]
/-- A change of run `k` that keeps the roles and what the pair's instances hold. -/
theorem Tied.set {W : Keygen.Run G κ Y} (h : Tied c K w s W) {k : ℕ} {r u : Run G κ Y} (e : s[k]? = some r)
    (ro : u.note.roles = r.note.roles) (same : ∀ i ≠ c, k = K i → u.run.party i = r.run.party i ∧
      u.run.sent 1 i (third i c) = r.run.sent 1 i (third i c)) : Tied c K w (s.set k u) W := fun i hi => by
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := h i hi
  by_cases x : k = K i
  · subst x
    obtain ⟨p, q⟩ := same i hi rfl
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1]
    refine ⟨a₁, a₂, by rw [a₃, e, Option.bind_some, Option.bind_some, q], fun r' e' => ?_, fun z => a₅ fun r' e' => ?_⟩
    · cases e'; rw [ro, p]; exact a₄ r e
    · cases e.symm.trans e'; rw [← p]; exact z u rfl
  · rw [List.getElem?_set_ne x]; exact ⟨a₁, a₂, a₃, a₄, a₅⟩
theorem noteAfter_roles {i : Party} (bad : Option (Msg G κ)) (peer src) (o : Option (Sent G κ)) (round : ℕ) (ok : Prop) (n : Note κ) (g) :
    (noteAfter c i bad peer src o round ok n g).roles = n.roles := by
  unfold noteAfter
  split_ifs <;> rfl
theorem after_sent_ne (r : Keygen.Run G κ Y) {i j : Party} (hj : j ≠ i) (m n : ℕ) (o) : (r.after i m o).sent n j = r.sent n j := by
  rcases o with _ | ⟨out, st⟩
  · rfl
  simp only [Run.after]
  by_cases x : n = m
  · subst x; rw [update_self, update_of_ne hj]
  · rw [update_of_ne x]
theorem after_sent_other (r : Keygen.Run G κ Y) (i : Party) {m n : ℕ} (h : n ≠ m) (o) : (r.after i m o).sent n = r.sent n := by
  rcases o with _ | ⟨out, st⟩
  exacts [rfl, update_of_ne h _ _]
theorem after_party_ne (r : Keygen.Run G κ Y) {i j : Party} (hj : j ≠ i) (m : ℕ) (o) : (r.after i m o).party j = r.party j := by
  rcases o with _ | ⟨out, st⟩ <;> exact update_of_ne hj _ _
theorem after_coins (r : Keygen.Run G κ Y) (i : Party) (m : ℕ) (o) : (r.after i m o).coins = r.coins := by
  rcases o with _ | ⟨out, st⟩ <;> rfl
theorem after_roles (r : Keygen.Run G κ Y) (i : Party) (m : ℕ) (o) : (r.after i m o).roles = r.roles := by
  rcases o with _ | ⟨out, st⟩ <;> rfl
variable (c w) in
/-- The run of the byte game after both broadcasts of round 0. -/
def greeted (ρ : Roles) : Keygen.Run G κ Y :=
  ((started ρ w).after (c + 1) 0 (some (ahead w ρ (c + 1)))).after (c + 2) 0 (some (ahead w ρ (c + 2)))
variable [Fintype Yb] [Nonempty Yb]
/-- The start of the first run of the pair, over a byte game with no run yet. -/
theorem start_low (ρ : Roles) {u : Both G κ Yb L} (l : u.1.1.length = low c K) (e : u.2 = []) :
    sideOn c C nm Mac F expandA dg K (pure w) (.inr (.start ρ)) u = alone c C nm Mac F expandA dg (.inr (.start ρ))
      ((u.1.1, fun i => if i = c + 1 then some (plain c (c + 1) (ahead w ρ (c + 1)).1) else some (plain c (c + 2) (ahead w ρ (c + 2)).1)),
        [greeted c w ρ]) := by
  obtain ⟨n₁, n₂, n₃⟩ := (by decide : ∀ c : Party, c + 1 ≠ c ∧ c + 2 ≠ c ∧ c + 2 ≠ c + 1) c
  have go (i : Party) (hi : i ≠ c) (W : Keygen.Run G κ (Yb × Wire.Link L)) (p : W.party i = .init i ρ (w.1 i))
      (q : W.coins i = w.2.1 i) : pass c C nm Mac F expandA i none false (fun _ => none) [W] =
      pure (some (plain c i (ahead w ρ i).1), [W.after i 0 (some (ahead w ρ i))]) := by
    have z : (W.party i).stage = 0 := by rw [p]; rfl
    simp only [pass, wireOn, List.getElem?_cons_zero]
    rw [if_neg (by rw [p]; simp [hi, PState.done, PState.init]), if_pos (by omega), pure_bind, act_zero c C nm Mac F expandA _ z, z, p, q]
    rfl
  simp only [sideOn, if_pos l, e, pure_bind, List.nil_append]
  rw [go _ n₁ _ rfl rfl, pure_bind, go _ n₂ _ (after_party_ne _ n₃ _ _) rfl, pure_bind]
  rfl
end Nunatak.Engine.Keygen.Bind
