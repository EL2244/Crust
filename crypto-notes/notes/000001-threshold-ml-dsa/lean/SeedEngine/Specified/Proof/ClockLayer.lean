import SeedEngine.Specified.Proof.ClockCounts
/-! The layer in its three parts. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α : Type} {X : G.Profile} {I : Intake G} {C : Finset G.Sets}
  {F : S.short.Fn}

/-- The call names streams. -/
def clockFix : G.Call → Bool
  | .fix _ => true
  | _ => false

/-- Calls of honest parties pass the second part and reach the third. -/
theorem clockLayer_run (g : S.long.Streams) {p : Prog G.Call (Call.Ans G) α} (hp : p.Calls clockFix 0) (o : Option S.long.Named)
    (w : Watch G) : ((p.via fun c => call (R := ClockAns S) (.inl (.run c))).serve (clockDress C g) o).serve (watching X) w =
      (fun r => ((r.1, o), r.2)) <$> p.serve (watch X) w := by
  induction p using Prog.induction_do generalizing w with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, via_bind, via_sample, map_bind, ih _ (hp _)]
  | hc c f ih =>
    have e : clockDress C g (.inl (.run c)) o = (·, o) <$> call (R := LookAns G) (.inl c) := by
      cases c with
      | fix t => exact absurd hp.1 (by simp [clockFix])
      | _ => rfl
    have h₂ (a) : (f a).Calls clockFix 0 := Prog.Calls.mono (hp.2 a) (Nat.zero_sub _).le
    simp only [serve_seq, serve_call, bind_map_left, via_bind, via_call, map_bind, e, watching, ih _ (h₂ _)]

theorem clockLayer_hash (g : S.long.Streams) (p : Prog G.Hash (Hash.Ans G) α) (o : Option S.long.Named) (w : Watch G) :
    ((p.via fun z => call (R := ClockAns S) (.inl (.run (.hash z)))).serve (clockDress C g) o).serve (watching X) w =
      (fun a => ((a, o), w)) <$> p.via fun z => call (R := Call.Ans G) (.hash z) := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, via_bind, via_sample, map_bind, ih]
  | hc z f ih =>
    have e : clockDress C g (.inl (.run (.hash z))) o = (·, o) <$> call (R := LookAns G) (.inl (.hash z)) := rfl
    simp only [serve_seq, serve_call, bind_map_left, via_bind, via_call, map_bind, e, watching, watch, ih]

variable (F) in
/-- The tables of streams that the first part names. -/
def clockNamed (n : S.short.Named × Y.Book) : S.long.Named := fun _ => .inr fun l => S.lengthened n.2 l (n.1.at F l)

variable (F) in
/-- The states of the three parts. -/
def clockParts (s : Notes S) : ((G.Desk × Shelf Y × Option S.short.Named) × Option S.long.Named) × Watch G :=
  (((s.1.1, s.2.1, s.2.2.map Prod.fst), s.2.2.map (clockNamed F)), s.1.2)

theorem clockLayer_step (d : G.Dg × G.K.Λ → Fin Y.first.keys → G.Dg) (g : S.long.Streams) (c : S.Act) (s : Notes S) :
    (fun r => (r.1, clockParts F r.2)) <$> layer X I C F d g c s =
      (fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2)) <$>
        ((hopsLayer X I C F d c (clockParts F s).1.1).serve (clockDress C g) (clockParts F s).1.2).serve (watching X) (clockParts F s).2 := by
  obtain ⟨⟨e, w⟩, sh, o⟩ := s
  have go (c : G.Call) (hc : clockFix c = false) : (fun r => (r.1, clockParts F r.2)) <$>
      ((fun r => (r.1.1, (r.1.2, r.2), sh, o)) <$> (intake X I c e).serve (watch X) w) =
      (fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2)) <$> (((fun r => (r.1, r.2, sh, o.map Prod.fst)) <$>
        (intake X I c e).via fun c => call (R := ClockAns S) (.inl (.run c))).serve (clockDress C g) (o.map (clockNamed F))).serve
          (watching X) w := by
    have n : (intake X I c e).Calls clockFix 0 := by
      have := realIntake_calls (X := X) (I := I) (o := clockFix) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) c e
      rwa [hc] at this
    rw [serve_map, serve_map, clockLayer_run g n]
    simp only [Functor.map_map, clockParts]
  rcases c with c | ⟨i, z⟩ | n | ⟨a, x⟩ | z | ⟨i, n, u⟩
  · cases c with
    | fix t => rfl
    | draw i => rfl
    | hash z => simp only [layer, hopsLayer, serve_map, clockLayer_hash, Functor.map_map, clockParts]
    | _ => exact go _ rfl
  · exact go _ rfl
  · cases o <;> rfl
  · simp only [layer, hopsLayer, clockParts]
    split_ifs with h
    · simp only [serve_map, serve_call, clockDress, dress, if_pos h, map_pure, via_pure, serve_pure, Option.getD_some]
      exact congrArg (fun v => pure (v, _)) (if_pos h)
    · simp only [map_pure, serve_pure]
      exact congrArg (fun v => pure (v, _)) (if_neg h)
  · simp only [layer, hopsLayer, serve_map, clockLayer_hash, Functor.map_map, clockParts]
  · have same : lowRaws C g (o.map (clockNamed F)) u = o.elim (Classical.arbitrary _) fun k => given C F k.2 g k.1 (.inl u) := by
      cases o <;> rfl
    obtain ⟨v, hv⟩ := clocked_pure (S := S) ((w.runs i n).map (·.stage)) i u (lowRaws C g (o.map (clockNamed F)) u)
    simp only [layer, hopsLayer, clockParts, serve_map, serve_call, serve_seq, clockDress, watching, map_bind, pure_bind, ← same, hv]
    rfl

theorem clockLayer : ClockLayer := by
  intro G _ Y S X I C F ω g α A
  have key := serve_abs (clockParts F) (h := layer X I C F ω.1 g)
    (h' := fun c v => (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((fun r => (r.1.1, r.1.2, r.2)) <$> (hopsLayer X I C F ω.1 c v.1.1).serve (clockDress C g) v.1.2).serve (watching X) v.2)
    (fun c s => by rw [serve_map, Functor.map_map]; exact clockLayer_step ω.1 g c s) A
    ((⟨0, fun _ _ => none⟩, ⟨0, fun _ _ => none⟩), (ω.2, fun _ => none), none)
  rw [layered, watched, clockDressed, hopsLayered, serve_map, serve_map, serve_map,
    serve_serve_pair (hopsLayer X I C F ω.1) (clockDress C g), serve_map, serve_serve_pair]
  simp only [Functor.map_map]
  have key' := congrArg (Prod.fst <$> ·) key
  simp only [Functor.map_map] at key'
  exact key'

end SeedEngine.Specified.Proof
