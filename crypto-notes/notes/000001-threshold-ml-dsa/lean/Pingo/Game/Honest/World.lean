import Pingo.Game.Honest.Closing

/-! # Pingo, an honest run: the game beside a network that obeys, as one world of machines -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function Common Common.Threshold
variable {Γ : Family} {α β ι : Type}

/-- The states of all machines, the resources, and the runs that may have begun. -/
structure World (Γ : Family) where (st : Party Γ → State Γ) (z : Ideal Γ) (begun : Party Γ → ℕ → Prop)
/-- How the world answers the moves of the coordinator. -/
def netRel (g : Table Γ) (C : Finset (Party Γ)) : Rel (Move (scheme Γ)) Move.Reply (World Γ)
  | .oracle o, w, r, w' => r = g o ∧ w' = w
  | .step i n x, w, r, w' => (x.isLeft ∧ w.begun i n ∧ r = none ∧ w' = w) ∨ ∃ out q z,
      Can (codeRel g (· ∈ C) i) ((w.st i).step i n x) w.z (out, q) z ∧ r = some (out, []) ∧
      w' = ⟨update w.st i q, z, fun i' n' => w.begun i' n' ∨ i' = i ∧ n' = n⟩
  | .ideal c x, w, r, w' => w'.st = w.st ∧ (c = none → r = some (w.z.answer (· ∈ C) none x).1 ∧ w' = { w with z := (w.z.answer (· ∈ C) none x).2 })
  | .corrupt _, w, _, w' => w' = w
variable {g : Table Γ} {C : Finset (Party Γ)}

/-- The static model, and how the game answers a move at a table. -/
abbrev static (Γ : Family) : Model (scheme Γ) := .static fun _ => Γ.row.f
abbrev gameRel (g : Table Γ) : Rel (Move (scheme Γ)) Move.Reply (Config (scheme Γ) × Unit) := fun x y r z =>
  Can (fix g) ((static Γ).answer x y.1) y.2 (r, z.1) z.2
theorem can_link {bad : Party Γ → Prop} {i : Party Γ} {p : Code Γ α} {z z' : Ideal Γ} {a : α}
    (h : Can (fix g) (p.serve ((scheme Γ).link bad i) z) () (a, z') ()) : Can (codeRel g bad i) p z a z' := by
  obtain ⟨_, c, rfl⟩ := (can_serve.1 h).follow (H' := codeRel g bad i) (S := fun y z => z = y.1) (u := z) (fun x s r t u e k => by
    subst e
    refine ⟨t.1, ?_, rfl⟩
    cases x with
    | inl x => obtain ⟨a, c, e⟩ := can_map.1 k; obtain ⟨rfl, e₂⟩ := Prod.mk.inj e; exact ⟨can_call.1 c, e₂⟩
    | inr x => exact (can_pure.1 k).1) rfl
  exact c
theorem can_obey {i : Party Γ} {p : Code Γ α} {c c' : Config (scheme Γ) × Unit} {o : Option α} (hi : c.1.log.Corrupt i)
    (h : Can (gameRel g) (Rounds.obey (S := scheme Γ) i p) c o c') : c'.1.log = c.1.log ∧ c'.1.state = c.1.state ∧
      ∃ a, o = some a ∧ Can (codeRel g c.1.log.Corrupt i) p c.1.shared a c'.1.shared := by
  induction p generalizing c with
  | ret a => obtain ⟨rfl, rfl⟩ := can_pure.1 h; exact ⟨rfl, rfl, a, rfl, can_pure.2 ⟨rfl, rfl⟩⟩
  | draw l k ih =>
    obtain ⟨b, hb, h⟩ := can_draw.1 (show Can _ (sample l >>= fun b => Rounds.obey (S := scheme Γ) i (k b)) _ _ _ from h)
    obtain ⟨x, y, a, e, h⟩ := ih b hi h
    exact ⟨x, y, a, e, can_draw.2 ⟨b, hb, h⟩⟩
  | ask x k ih =>
    cases x with
    | inl x =>
      obtain ⟨r, u, m, h⟩ := can_bind.1
        (show Can _ (call (Move.oracle (S := scheme Γ) x) >>= fun b => Rounds.obey (S := scheme Γ) i (k b)) _ _ _ from h)
      obtain ⟨r', m', e₀⟩ := can_map.1 (can_call.1 m)
      obtain ⟨e₁, e⟩ := Prod.mk.inj e₀
      obtain ⟨x', y, a, e', h'⟩ := ih r (e ▸ hi) h
      rw [e] at x' y h'
      have z : codeRel g c.1.log.Corrupt i (.inl x) c.1.shared r c.1.shared := ⟨e₁.trans (can_call.1 m'), rfl⟩
      exact ⟨x', y, a, e', Prog.ask_eq _ k ▸ can_bind.2 ⟨r, _, can_call.2 z, h'⟩⟩
    | inr x =>
      rw [Rounds.obey, Prog.ask_eq] at h
      replace h := can_bind.1 h
      obtain ⟨r, u, m, h⟩ := h
      replace m := can_call.1 m
      rw [gameRel, Model.answer, if_pos (by rintro _ ⟨⟩; exact hi)] at m
      obtain ⟨r', m', e₀⟩ := can_map.1 m
      obtain ⟨e₁, e⟩ := Prod.mk.inj e₀
      rw [e₁] at h
      obtain ⟨x', y, a, e', h'⟩ := ih r'.1 (by rw [e]; exact hi) h
      rw [e] at x' y h'
      have z : codeRel g c.1.log.Corrupt i (.inr x) c.1.shared r'.1 r'.2 := (can_pure.1 m').1
      exact ⟨x', y, a, e', Prog.ask_eq _ k ▸ can_bind.2 ⟨r'.1, r'.2, can_call.2 z, h'⟩⟩
/-- The world that the network's states and the state of the game give. -/
structure Shows (C : Finset (Party Γ)) (p : Public Γ.X) (y : Kept Γ × Config (scheme Γ) × Unit) (w : World Γ) : Prop where
  st : ∀ i, w.st i = (y.1 i).getD (y.2.1.state i)
  z : w.z = y.2.1.shared
  kept : ∀ i, (y.1 i).isSome ↔ i ∈ C
  bad : y.2.1.log.Corrupt = (· ∈ C)
  pub : y.2.1.log.pub = p
  begun : ∀ i n t, y.2.1.log.Started i n t → w.begun i n
theorem follows (p : Public Γ.X) (x : Move (scheme Γ)) (y : Kept Γ × Config (scheme Γ) × Unit) (r : x.Reply) (y') (w : World Γ)
    (s : Shows C p y w) (h : Can (gameRel g) (obeying x y.1) y.2 (r, y'.1) y'.2) : ∃ w', netRel g C x w r w' ∧ Shows C p y' w' := by
  obtain ⟨K, c, ⟨⟩⟩ := y; obtain ⟨K', c', ⟨⟩⟩ := y'
  obtain ⟨st, sz, kept, bad, pub, begun⟩ := s
  dsimp only at *
  have s : Shows C p (K, c, ()) w := ⟨st, sz, kept, bad, pub, begun⟩
  cases x with
  | oracle o =>
    obtain ⟨_, m, e⟩ := can_map.1 h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨_, m, e⟩ := can_map.1 (can_call.1 m); obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨w, ⟨can_call.1 m, rfl⟩, s⟩
  | corrupt i =>
    obtain ⟨_, m, e⟩ := can_map.1 h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have e := (can_pure.1 (can_call.1 m)).1
    rw [if_neg fun k => k.1] at e
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    exact ⟨w, rfl, s⟩
  | ideal who x =>
    obtain ⟨_, m, e⟩ := can_map.1 h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    replace m := can_call.1 m
    rw [gameRel, Model.answer] at m
    split_ifs at m with k
    · obtain ⟨a, m', e₁⟩ := can_map.1 m
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₁
      obtain ⟨rfl, -⟩ := can_pure.1 m'
      refine ⟨⟨w.st, (Ideal.answer c.log.Corrupt who x c.shared).2, w.begun⟩, ⟨rfl, ?_⟩, st, rfl, kept, bad, pub, begun⟩
      rintro rfl; rw [sz, ← bad]; exact ⟨rfl, rfl⟩
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (can_pure.1 m).1
      exact ⟨w, ⟨rfl, fun e => absurd (by simp [e]) k⟩, s⟩
  | step i n x =>
    rw [obeying] at h
    rcases e : K i with _ | q <;> simp only [e, Option.elim] at h
    · have hi : i ∉ C := fun k => by simpa [e] using (kept i).2 k
      obtain ⟨_, m, e'⟩ := can_map.1 h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
      replace m := can_call.1 m
      rw [gameRel, Model.answer] at m
      split_ifs at m with k
      · obtain ⟨_, -, m₁⟩ := can_draw.1 m
        obtain ⟨⟨⟨o, q₀⟩, z⟩, _, m₂, e₂⟩ := can_bind.1 m₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (can_pure.1 e₂).1
        obtain ⟨⟨out, q⟩, m₃, e₃⟩ := can_map.1 (can_link m₂)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₃
        refine ⟨_, .inr ⟨out, q₀, z, by rw [st, sz, ← bad]; simpa only [e, Option.getD_none] using m₃, rfl, rfl⟩,
          fun i' => ?_, rfl, kept, ?_, pub, fun i' n' t ⟨o, l, k⟩ => ?_⟩
        · by_cases q : i' = i
          · subst q; simp [e]
          · exact (update_of_ne q _ _).trans ((st i').trans (congrArg _ (@update_of_ne _ _ (Classical.decEq _) _ _ q q₀ c.state).symm))
        · rw [← bad]; funext i'; simp [Log.Corrupt, Log.add]
        · rcases List.mem_cons.1 k with k | k
          · injection k with a b; exact .inr ⟨a, b⟩
          · exact .inl (begun _ _ _ ⟨o, l, k⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (can_pure.1 m).1
        refine ⟨w, .inl ?_, s⟩
        by_contra k'
        exact k ⟨by rw [bad]; exact hi, trivial, fun l t b => k' ⟨l, begun _ _ _ b, rfl, rfl⟩⟩
    · have hi : i ∈ C := (kept i).1 (by simp [e])
      obtain ⟨o, m, e'⟩ := can_map.1 h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
      obtain ⟨l, st', a, rfl, m₁⟩ := can_obey (by rw [bad]; exact hi) m
      obtain ⟨⟨out, q'⟩, m₂, rfl⟩ := can_map.1 m₁
      refine ⟨_, .inr ⟨out, q', c'.shared, by rw [st, sz, ← bad]; simpa only [e, Option.getD_some] using m₂, rfl, rfl⟩,
        fun i' => ?_, rfl, fun i' => ?_, by rw [l]; exact bad, by rw [l]; exact pub,
        fun i' n' t k => .inl (begun _ _ t (by rw [l] at k; exact k))⟩
      · by_cases q : i' = i
        · subst q; simp
        · simp only [update_of_ne q]; rw [st']; exact st i'
      · by_cases q : i' = i
        · subst q; simp [hi]
        · simp only [update_of_ne q]; exact kept i'
/-- A run of the game is a run of the coordinator in the world. -/
theorem can_world {J : Job Γ} {r} (h : r ∈ (fixed g (J.run C)).support) : ∃ a, ∃ d ∈ Γ.deal.support, ∃ T E, ∃ w : World Γ,
    let p : Public Γ.X := ⟨(a, image a.2 d.1), d.2.1⟩
    Can (netRel g C) (J.coordinate p) ⟨fun i => ⟨p, d.2.2 i, ⟨fun _ => none, fun _ => none⟩, fun _ => ⟨fun _ _ => none, 0⟩⟩,
      ⟨T, E, fun _ _ _ => False, fun _ _ _ => none⟩, fun _ _ => False⟩ r.1.1 w ∧ Shows C p (r.1.2, r.2, ()) w := by
  obtain ⟨y, _, s, h⟩ := can_bind.1 (mem_fixed.1 h)
  obtain ⟨a, -, s⟩ := can_draw.1 s
  obtain ⟨d, hd, s⟩ := can_draw.1 s
  obtain ⟨T, -, s⟩ := can_draw.1 s
  obtain ⟨E, -, s⟩ := can_draw.1 s
  obtain ⟨rfl, -⟩ := can_pure.1 s
  obtain ⟨⟨rep, K⟩, c⟩ := r
  obtain ⟨w, h, s⟩ := (can_serve.1 (can_serve.1 h)).follow (follows (g := g) (C := C) _)
    (u := ⟨fun i => ⟨_, d.2.2 i, ⟨fun _ => none, fun _ => none⟩, fun _ => ⟨fun _ _ => none, 0⟩⟩, _, fun _ _ => False⟩)
    ⟨fun i => by dsimp only; split_ifs <;> rfl, rfl, fun i => by dsimp only; split_ifs with k <;> simp [k],
      by funext i; simp [Log.Corrupt], rfl, fun i n t ⟨o, l, k⟩ => by simp at k⟩
  exact ⟨a, d, hd, T, E, w, h, s⟩
end Pingo.Honest
