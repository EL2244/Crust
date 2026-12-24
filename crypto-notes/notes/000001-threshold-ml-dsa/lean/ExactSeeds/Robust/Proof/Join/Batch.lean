import ExactSeeds.Robust.Proof.Join.BatchAsks
/-! # The oracles, the known streams, salts, and the acts and ends of a batch -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup
open SlotBatch.Joined.Proof.Ending (coupled_support)
namespace Batching

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {cap : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {kn : Option (J a.2).Tables} {sd : G.accounts.veils.Said} {st : (J a.2).State}
  {T : Tapes (J a.2)} {T' : Tape G} {w : (J a.2).Inner' (h a.2) × Flags (J a.2)} {k : Clerk J h a.2} {x : Ideal J h}

/-- The call that names the known streams. -/
theorem both_fix (es : EngineStep) (ts : TidyStays) (ms : MarksStay) (f : (J a.2).Fits a.2) (f' : G.Fits)
    (r : Rel H s (⟨st, kn, sd⟩, T, w) (k, x, T', ())) (room : Room cap w.1 k x) (t t' u key) :
    Coupled (Goal H cap s (some (kn.getD (t, t'))) sd) 1 0
      (lawWith (lowest (J a.2) (h a.2)) (honest H a s hid (.inr (.fix t t' u key)) st) (T, w))
      (lawWith (below J h H E cap a s hid) (clerk (.plain H E) (a, image a.2 s) (.inr (.fix t t' u key)) k) (x, T', ())) := by
  obtain ⟨m, ss⟩ := x
  have hn : st.known = none ↔ kn = none := r.known.2
  have hk : k.known = none ↔ st.known = none := by
    rw [show k.known = _ from r.known.1]
    dsimp only
    cases e : st.known <;> cases kn <;> simp_all
  show Coupled _ 1 0 (lawWith _ (if st.known = none then _ else _) _) (lawWith _ (if k.known = none then _ else _) _)
  by_cases z : st.known = none
  · obtain rfl := hn.1 z
    rw [if_pos z, if_pos (hk.2 z), lawWith_seq, below_fix _ _ (r.desks.known.1.2 (hk.2 z)), PMF.pure_bind]
    have r₂ := rel_fix ms f f' r z (t, t') u key
    have e : ((fun y => ((.done : (J a.2).Answer), { y.2 with known := some ((t, t', u), key) })) <$> k.engine (.plain H E) (.inr (.fix t t'))) =
        Clerk.engine (.plain H E) { k with known := some ((t, t', u), key) } (.inr (.fix t t')) >>= fun y => pure (Setup.Answer.done, y.2) := by
      simp only [Clerk.engine, Functor.map_map, bind_pure_comp]
      rw [simulate_fix (k.back _) (Clerk.back _ { k with known := some ((t, t', u), key) })]
    erw [e]
    exact engine_then es ts f f' (.inr (.fix t t')) nofun (fun _ _ _ => Option.some_ne_none _) r₂.tidy r₂.desks { room with }
      (g := fun _ => pure (Setup.Answer.done, { st with known := some (u, key) })) fun o o' w' k' x' y =>
        Coupled.pure fun _ => .inr ⟨rfl, y.same r₂ (.inl nofun) nofun⟩
  · rw [if_neg z, if_neg fun y => z (hk.1 y)]
    cases kn with
    | none => exact (z (hn.2 rfl)).elim
    | some _ => exact Coupled.pure fun _ => .inr ⟨rfl, r⟩
end Batching
open Batching

theorem stepBatch_of (engine : EngineStep) (tidy : TidyStays) (rules : RulesRenamed) (usable : UsableStays) (marks : MarksStay)
    (response : ResponseTrue) : StepBatch := by
  intro Γ G J h H E cap a s hid f f' c ⟨⟨st, kn, sd⟩, T, w⟩ ⟨k, x, T', ⟨⟩⟩ hc r nb
  have room := (response Γ G J h H E cap a s hid f f' _ _ r).1 (not_lt.1 fun z => nb (.inr (.inr z)))
  have us := lawWith_leaves (h := lowest (J a.2) (h a.2)) (usable_keep (hid := hid) usable f f' r c) (T, w)
  have pass (hp : Passes c) (b : Both (J := J) (h := h) (a := a) E cap hid kn sd st T T' w k x H s c) :
      Coupled (fun r r' => Bad cap r.2 ∨ (r'.1 = r.1 ∧ Rel H s r.2 r'.2)) 1 0 (left J h H a s hid c (⟨st, kn, sd⟩, T, w))
        (right J h H E cap a s hid c (k, x, T', ())) := by
    rw [left_host hp, right_eq]
    exact (coupled_support b fun y hy _ z => z (us y hy)).map
  rcases c with (z | z | z) | c
  · exact pass trivial (both_hash engine tidy f f' r room z)
  · exact pass trivial (both_runs r z)
  · exact pass trivial (both_accounts r z)
  cases c with
  | fix t t' u key =>
    rw [left_eq, right_eq, quiet, lawWith_map, lower_via, PMF.map_comp]
    exact (coupled_support (both_fix engine tidy marks f f' r room t t' u key) fun y hy _ z => z (us y hy)).map
  | draw i => exact pass trivial (both_draw engine tidy f f' r room i)
  | root i n g => exact pass trivial (both_root engine tidy rules marks f f' r room i n g)
  | list i n l => exact pass trivial (both_list engine tidy rules marks f f' r room i n l)
  | round i n e => exact pass trivial (both_round engine tidy rules marks f f' r room i n e)
  | ready i n y => exact pass trivial (both_ready engine tidy rules marks f f' r room i n y)
  | opens i n => exact pass trivial (both_opens engine tidy rules marks f f' r room i n)
  | pads i n b => exact pass trivial (both_pads engine tidy f f' r room i n b)
  | entry i n => exact pass trivial (both_entry engine tidy f f' r room i n)
  | fail i n => exact pass trivial (both_fail rules marks f f' r i n)
  | _ => exact hc.elim
end ExactSeeds.Robust.Join.Proof
