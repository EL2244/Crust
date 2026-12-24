import SeedEngine.Keyed.Statement.Layouts
import SeedEngine.Keyed.Proof.Queries
import SeedEngine.Proof.Game.MendAgreeLayer
/-! The parties in query form that complete strings are the parties in query form behind the layer for own lists. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical Setting
open SeedEngine.Proof.Game.Layer
variable {G : Setting} [G.Chosen] {X : G.Profile} {K : G.Keying} {S : Finset G.Sets} {α : Type} {fill : G.Fill}

theorem Ends.of_map {Q β γ : Type} {R : Q → Type} {P : γ → Prop} {c : Prog Q R β} {f : β → γ} (h : Common.Leaves P (f <$> c)) :
    Common.Leaves (fun a => P (f a)) c := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)

theorem knows_engine {d : G.Desk} {s : G.Real} (h : Knows d s) (c : G.Call) :
    Common.Leaves (fun r => Knows r.1.2 r.2) ((desk X fill c d).serve (engine X) s) := by
  obtain ⟨c', g, e, -, k⟩ := knows_step (X := X) (fill := fill) h c
  rw [e, serve_map, serve_call]
  exact Ends.map' k fun _ => id

omit [G.Chosen] in
theorem Knows.on {d : G.Desk} {s : G.Real} (h : Knows d s) (t : G.Table) : Knows d (s.on t) := ⟨h.1, h.2, h.3⟩

theorem knows_asks {d : G.Desk} {s : G.Real} (h : Knows d s) (c : G.Call) :
    Common.Leaves (fun r => Knows r.1.2 r.2) ((desk X fill c d).serve (asks X) s) := by
  have base (t : G.Table) := knows_engine (X := X) (fill := fill) (Knows.on h t) c
  have here := knows_engine (X := X) (fill := fill) h c
  cases c with
  | start i x priv =>
    simp only [desk, serve_map, serve_call] at here ⊢
    refine Ends.map' (P := fun r => Knows (if r.1.isSome then
      { d with runs := put d.runs i (d.count i) ((X.parse x).map fun y => (y.prog, 0, 0)) } else d) r.2) ?_ fun _ => id
    simp only [asks]
    refine Ends.bind (Ends.via (Ends.of_map here) _) fun o ho => ?_
    split
    · next rid _ y e _ => exact Ends.seq _ fun t => by rw [e] at ho; exact ho
    · exact ho
  | join i n y entry =>
    simp only [desk, serve_map, serve_call] at base ⊢
    refine Ends.map' (P := fun r => Knows (d.sent i n r.1) r.2) ?_ fun _ => id
    simp only [asks]
    split
    · exact Ends.seq _ fun t => Ends.via (Ends.of_map (base t)) _
    · exact h
  | reply i n e entry =>
    simp only [desk, serve_map, serve_call]
    refine Ends.map' (P := fun r => Knows (d.sent i n r.1) r.2) ?_ fun _ => id
    have stop : Knows d { s with runs := put s.runs i n .stopped } := h.put i n _ rfl rfl rfl (fun _ _ _ => rfl) nofun nofun
    simp only [asks]
    split
    · next L hL =>
      split_ifs
      · refine Ends.bind (Ends.via (advance_len ..) _) fun a ha => ?_
        cases a with
        | none => exact stop
        | some v =>
          refine Ends.seq _ fun t => Ends.bind (Ends.via (send_knows { L with view := v } ..) _) fun o ho => ?_
          obtain ⟨a, b, c⟩ := ho d n (by rw [h.live i n L hL, ha v rfl])
          exact h.put i n _ a rfl rfl b nofun fun L' k => by cases k; exact c
      · exact stop
    · exact h
  | verdict i n y =>
    simp only [desk, serve_map, serve_call] at base ⊢
    refine Ends.map' (P := fun r => Knows d r.2) ?_ fun _ => id
    simp only [asks]
    split
    · exact Ends.seq _ fun t => Ends.via (Ends.of_map (base t)) _
    · exact h
  | peek i n late =>
    simp only [desk, serve_map, serve_call] at base ⊢
    refine Ends.map' (P := fun r => Knows d r.2) ?_ fun _ => id
    simp only [asks]
    split
    · exact Ends.seq _ fun t => Ends.via (Ends.of_map (base t)) _
    · exact h
  | _ =>
    simp only [desk, serve_map, serve_call, asks, hashOnly] at here ⊢
    exact Ends.map' (Ends.via (Ends.of_map here) _) fun _ => id

variable (K X fill) in
/-- The layer for own lists, on the calls of an environment that names keys. -/
def deskK : (c : KCall K) → G.Desk → K.Holder (KCall.Ans K c × G.Desk)
  | .run c, d => (desk X fill c d).via fun c' => call (R := KCall.Ans K) (.run c')
  | c, d => (·, d) <$> call c

theorem deskK_step (F : K.Fn) (c : KCall K) (u : G.Desk × G.Real × Option K.Named) (h : Knows u.1 u.2.1) :
    (fun r => (r.1.1, r.2)) <$> (deskK X K fill c u.1).serve (opened X S F) u.2 = openedFilled X S F fill c u.2 ∧
      Common.Leaves (fun r => Knows r.1.2 r.2.1) ((deskK X K fill c u.1).serve (opened X S F) u.2) := by
  obtain ⟨d, s, ko⟩ := u
  rcases c with c | k | ⟨a, x⟩
  · constructor
    · cases c with
      | reply i n e entry =>
        simp only [deskK, desk, via_map, via_call, serve_map, serve_call, Functor.map_map, openedFilled, Real.completed]
        refine (id_map _).trans ?_
        split
        · next L hL => rw [h.live i n L hL]; rfl
        · next no => simp only [opened, asks]
      | _ =>
        simp only [deskK, desk, via_map, via_call, serve_map, serve_call, Functor.map_map, openedFilled]
        exact id_map _
    · by_cases hc : IsFix c
      · obtain ⟨t, rfl⟩ := hc; exact h
      have k := knows_asks (X := X) (fill := fill) h c
      cases c with
      | fix t => exact absurd ⟨t, rfl⟩ hc
      | _ =>
        simp only [deskK, desk, via_map, via_call, serve_map, serve_call, opened, Functor.map_map] at k ⊢
        exact Ends.map' (Ends.via (Ends.of_map k) _) fun _ => id
  · exact ⟨rfl, ⟨h.1, h.2, h.3⟩⟩
  · simp only [deskK, serve_map, serve_call, Functor.map_map, openedFilled]
    refine ⟨id_map _, ?_⟩
    simp only [opened]
    split_ifs
    exacts [fun _ => h, h]

/-- The environment behind the layer. -/
def desked (X : G.Profile) (fill : G.Fill) (B : K.Holder α) : K.Holder α := Prod.fst <$> B.serve (deskK X K fill) ⟨0, fun _ _ => none⟩

theorem filled_eq (F : K.Fn) (B : K.Holder α) :
    Prod.fst <$> B.serve (openedFilled X S F fill) (.first (Classical.arbitrary _), none) = exposed X S F (desked X fill B) := by
  have key := serve_abs_inv (Prod.snd : G.Desk × G.Real × Option K.Named → _) (I := fun u => Knows u.1 u.2.1)
    (h := fun c u => (fun r => (r.1.1, r.1.2, r.2)) <$> (deskK X K fill c u.1).serve (opened X S F) u.2)
    (h' := openedFilled X S F fill) (fun c u hu => by rw [Functor.map_map]; exact (deskK_step F c u hu).1)
    (fun c u hu => Ends.map' (deskK_step F c u hu).2 fun _ => id) B
    (s := (⟨0, fun _ _ => none⟩, .first (Classical.arbitrary _), none)) ⟨rfl, nofun, nofun⟩
  rw [← key, exposed, desked, serve_map, serve_serve_pair]
  simp only [Functor.map_map]

omit [G.Chosen] in
theorem desked_dress (F : K.Fn) (g : K.Streams) (B : K.Holder α) :
    (desked X fill B).via (dress S F g) = Prod.fst <$> (B.via (dress S F g)).serve (desk X fill) ⟨0, fun _ _ => none⟩ := by
  rw [desked, via_map, via_serve, serve_via]
  congr 2
  funext c d
  rcases c with c | k | ⟨a, x⟩
  · cases c <;> simp only [deskK, desk, dress, via_map, via_call, serve_call, serve_pure, map_pure]
  · simp only [deskK, desk, dress, via_map, via_call, serve_call]
  · rfl

end SeedEngine.Keyed.Proof
