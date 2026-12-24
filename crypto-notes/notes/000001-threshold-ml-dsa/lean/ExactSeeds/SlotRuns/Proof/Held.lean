import ExactSeeds.SlotRuns.Proof.Sums
/-! A run reads only the sharings that its first view needs. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine Relation Setup Setup.Congr

section Seen
variable {Γ : Profile} {G : Engine Γ} (s : G.Seen) (x : Name) (l : Fin (6 * 256) → G.Sl)
/-- A place that does not read the gate reads the same wires in the same slots under each gate. -/
theorem touches_gate : ∀ c (y : Place Γ.σ c) w, ¬ Gated c y → s.Touches c y w →
    Seen.Touches { s with gate := x, gateAt := l } c y w ∧ Seen.slot { s with gate := x, gateAt := l } c y c w = s.slot c y c w
  | .two, .top .., w, _, r | .two, .mark _, w, _, r | .short, .fetch .., w, _, r | .short, .shift _, w, _, r => ⟨r, by cases w <;> rfl⟩
  | .long, .low _, _, g, _ | .long, .band _, _, g, _ => (g trivial).elim
  | .long, .release i, w, _, r => ⟨r, by
      rcases r with rfl | ⟨_, -, rfl⟩
      · unfold Seen.nonceWire
        split_ifs <;> rfl
      · rfl⟩
end Seen

variable {X : Setup} {u₀ u : X.G.Sight} {a : ℕ}
/-- What a place touches, and where, reads the names, the layout, the gate and its slots only. -/
theorem touches_congr {s s' : X.G.Seen} (n : s'.name = s.name) (k : s'.kept = s.kept) (f : s'.fresh = s.fresh) (l : s'.lay = s.lay)
    (g : s'.gate = s.gate) (g' : s'.gateAt = s.gateAt) (c x w) :
    (s.Touches c x w → s'.Touches c x w) ∧ s'.slot c x c w = s.slot c x c w := by
  cases s; cases s'
  cases n; cases k; cases f; cases l; cases g; cases g'
  rcases c with _ | _ | _ <;> cases x <;> cases w <;> exact ⟨id, rfl⟩
/-- The first view needs each wire that a place reads later, in the slot in which the place reads it. -/
theorem needs_of (p : X.After u₀ u) (o : u₀.req.gates ≠ []) (l : a < u.req.attempts.length) (c x w) (g : Gated c x → Noted u a)
    (r : (u.seen a).Touches c x w) : u₀.Needs c w ((u.seen a).slot c x c w) := by
  obtain ⟨e₁, e₂, e₃, -⟩ := after_names p a
  have e₄ := after_lay p a
  rw [after_req p] at l
  by_cases d : Gated c x
  · obtain ⟨i, li, e, e'⟩ := g d
    rw [after_req p] at li e
    rw [after_plan p] at e'
    have k := touches_congr (s := u.seen a) (s' := { u₀.seen a with
      gate := u₀.req.gates.getD i default, gateAt := u₀.plan.gates.getD i fun _ => X.G.base })
      e₁.symm e₂.symm e₃.symm e₄.symm e.symm e'.symm c x w
    exact ⟨a, l, i, li, x, k.1 r, k.2⟩
  · obtain ⟨r', e⟩ := touches_gate (u.seen a) (u₀.req.gates.getD 0 default) (u₀.plan.gates.getD 0 fun _ => X.G.base) c x w d r
    have k := touches_congr
      (s := { u.seen a with gate := u₀.req.gates.getD 0 default, gateAt := u₀.plan.gates.getD 0 fun _ => X.G.base })
      (s' := { u₀.seen a with gate := u₀.req.gates.getD 0 default, gateAt := u₀.plan.gates.getD 0 fun _ => X.G.base })
      e₁.symm e₂.symm e₃.symm e₄.symm rfl rfl c x w
    exact ⟨a, l, 0, List.length_pos_iff.2 o, x, k.1 r', k.2.trans e⟩

theorem readsHeld : ReadsHeld := by
  intro H Γ G ρ C k a s m r l g u w w' z j fits most once gates t path needs
  let X : Setup := ⟨H, Γ, G, ρ, C, 0, k, a, s, fits⟩
  have p : X.After (m.first r l g) u := Sched.after_of (fun u v ⟨e, ch, y, go, keep, clear, next, q⟩ => by
    rw [ExactSeeds.Proof.challenges_eq (hash := LowerBounds.Exact.fixedHash H) (H := H) Γ _ fun _ => rfl] at q
    exact ⟨e, y, ⟨go, keep, clear⟩, by rw [next, ← Prog.ret.inj q]; rfl⟩) path
  have h : X.Grown u := ⟨_, ⟨most, once, m, rfl⟩, p⟩
  have same (a) (l : a < u.req.attempts.length) :
      Same (X := X) u a (hand w z (u.seen a).tag (some j)) (hand w' z (u.seen a).tag (some j)) :=
    ⟨fun _ => rfl, fun c x y g r => needs c y _ (needs_of p gates l c x y g r)⟩
  have ver (v) := toward_congr h same rfl (fun _ _ => rfl) v
  refine ⟨Prod.ext (round_congr h same rfl) (Prod.ext ?_ ?_), ver j⟩
  · exact funext fun v => if_congr Iff.rfl (ver v) rfl
  · exact funext₂ fun c n => if_congr Iff.rfl (congrFun₂ (packet_congr h same rfl) c n) rfl
end ExactSeeds.SlotRuns.Proof
