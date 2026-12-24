import RobustTables.Witness.Joined.FrameMoves

/-! # Joined accounts beside the run: named points on `û` may read `e_u` -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open RobustTables.Knitting (Fns Hid below_move)
open RobustTables.Sworn (Keys)
open MoulinTables.Witness (made)
open Bench
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}

/-- The script asks for the key, makes the nonce `a`, and names points on `û` by the rule `φ` from the reply. -/
def reading (a : Name) (φ : (Fin 256 → Short) → Fin 256 → p.Party → Fp) : J.Player C (Option (Fin 256 → Short)) := do
  let _ ← play' (.inl (.late (.call .key fun _ => {})))
  let r ← play' (.inl (.late (.call (.nonce a 0) fun _ => {})))
  let e : Option (Fin 256 → Short) := r.bind (·.1)
  let _ ← play' (.inl (.name (some (.attempt a)) { second := fun i j => X.R.up (φ (e.getD 0) i j) } 0))
  pure e

/-- A move of the holders, as this game passes it on. -/
theorem Bench.on_plain {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {s K O b} {x : X.Move} (hx : ¬ Ledger.Gone x)
    {P : Option x.Reply → State J C → Keys J.Y → Prop}
    (h : ∀ v ∈ (fixed (fixedOf w g).G.all (Course.shownMoved J.R (Firm.move C U.1 Q key) (settled J x) s.1.1)).support, ∀ r, HEq r (some v.1) →
      P r (((v.2, s.1.2), s.2), K, O) b) : Ends U w Q key g t P (play' (.inl x)) (s, K, O) b := ends_call (.move (.inl x)) fun y hy => by
  obtain ⟨r, hr, e, e', e''⟩ := mem_move hx hy
  rw [below_move, ← fixedOf_low w, PMF.mem_support_map_iff] at hr
  obtain ⟨v, hv, rfl⟩ := hr
  rw [e', e'']
  exact h v hv _ e

/-- **The making of a nonce shows `e_u`, and points on `û` may read it.** From the first state, under fixed oracles, streams and keys and a key that passes its test, the script gets
the true `e_u` of its nonce, and the named points on `û` are those that any rule gives on this value. -/
theorem points_read_reply {U : Sets p.Party p.f} {ε : ℝ} (fine : X.Fine C U.1 ε) {key : Key} (hk : KeyTest key.2) (w : Hid J C) (Q : ℕ) (g : Fns J C) (t : J.Streams C)
    (k : Keys J.Y) (a : Name) (φ : (Fin 256 → Short) → Fin 256 → p.Party → Fp) : ∀ y ∈ (run U w Q key g t (reading a φ) (State.first J C) k).support,
      let s := y.1.2.1.1.1; let e := (s.2.2.nonces a).reply
      y.1.1 = some e ∧ (s.1.at' (some (.attempt a))).second = fun i j => X.R.up (φ e i j) := by
  show Ends U w Q key g t (fun r u _ => r = some (u.1.1.1.2.2.nonces a).reply ∧
    (u.1.1.1.1.at' (some (.attempt a))).second = fun i j => X.R.up (φ (u.1.1.1.2.2.nonces a).reply i j)) (reading a φ) (State.first J C) k
  refine ends_seq (on_plain (x := .late (.call .key _)) (s := Knitting.first J C) id fun v hv _ _ => ?_)
  simp only [Bench.settled, Course.shownMoved, Run.move_eq] at hv
  rw [(Controls.key_ends hk).1 hv]
  refine ends_seq (on_plain (x := .late (.call (.nonce a 0) _)) id fun v hv r hr => ?_)
  simp only [Bench.settled, Course.shownMoved, Run.move_eq] at hv
  obtain ⟨z, hz, rfl⟩ := (Controls.nonce_ends (r := {}) (C := C) (C' := U.1) (Q := Q) (G := (fixedOf w g).G) (known := 0) ⟨rfl, id⟩).1 hv
  have shown : z.1 = (z.2.nonces a).reply := by
    simp only [Vault.answer, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at hz
    obtain ⟨x, -, u, -, μ, -, rfl⟩ := hz
    simp only [update_self]
  obtain rfl := eq_of_heq hr
  refine ends_seq (on_plain (x := .name ..) id fun v hv _ _ => ends_pure ?_)
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hv
  clear * - fine shown
  refine ⟨congrArg some shown, ?_⟩
  dsimp only [Front.note]
  rw [if_pos ⟨rfl, by rintro _ ⟨⟩; exact Set.mem_insert ..⟩]
  simp only [Front.at', update_self, Option.getD_some, placed, fine.ok.rings.back, ← shown]
  rfl

end RobustTables.Witness.Knitted
