import MoulinTables.Proof.Two.Engine.Digest.IdealBook

/-! # The ideal host of the scheme, in the oracles of the game on keys -/
noncomputable section
namespace MoulinTables.Two.Run.Hashing
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Forest
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Digests Layer Digest
open MoulinCores.Run.Swap (lift)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} (G : Digests L) {α : Type}

/-- The calls of the game on keys with those of the translator, and the same with cells for shifts. -/
abbrev Out4 (L : Layers V) := Big L ⊕ Digests.Ask L
abbrev Ans4 : Out4 L → Type := Two Big.Ans G.Ans
abbrev Ans5 : Out4 L ⊕ Sh p → Type := Two (Ans4 G) fun _ => Plus
abbrev Under := V.Call ⊕ (scheme G).A ⊕ (scheme G).Raw
abbrev UnderAns : Under G → Type := Two (Outer.Ans V.O.Ans) (scheme G).Below
def back : (c : Under G) → Prog (Out4 L ⊕ Sh p) (Ans5 G) (UnderAns G c)
  | .inl c => call (R := Ans5 G) (.inl (.inl (.inl (.inl (.inl c)))))
  | .inr (.inl (.inl (.inl (.inl z)))) => call (R := Ans5 G) (.inl (.inl (.inl (.inl (.inr z)))))
  | .inr (.inl (.inl (.inl (.inr z)))) => call (R := Ans5 G) (.inl (.inl (.inl (.inr z))))
  | .inr (.inl (.inl (.inr z))) => call (R := Ans5 G) (.inl (.inl (.inr z)))
  | .inr (.inl (.inr y)) => call (R := Ans5 G) (.inr y)
  | .inr (.inr (.inl t, ds)) => call (R := Ans5 G) (.inl (.inr (.inl t, ds)))
  | .inr (.inr (.inr u, ds)) => call (R := Ans5 G) (.inl (.inr (.inr u, ds)))
abbrev Five (L : Layers V) := (Keying.A L ⊕ Digests.Ask L) ⊕ Sh p
abbrev Five.Ans : Five L → Type := Two (Two (Keying.AV L) G.Ans) fun _ => Plus
def Five.from : (scheme G).A ⊕ (scheme G).Raw → Five L | .inl (.inl z) => .inl (.inl z) | .inl (.inr y) => .inr y | .inr z => .inl (.inr z)
def Five.cast : (z : (scheme G).A ⊕ (scheme G).Raw) → (Five.from G z).Ans G → (scheme G).Below z
  | .inl (.inl _) | .inl (.inr _) | .inr (.inl _, _) | .inr (.inr _, _) => id
theorem flat5 (W : Env V.Call (Outer.Ans V.O.Ans)) (x : Prog (Under G) (UnderAns G) α) : W.law (aside (scheme G).laws x) =
    W.law (aside L.law <| aside (fun _ => unif Out) <| aside Table.law <| aside G.law <| aside (fun _ : Sh p => unif Plus) (x.via (back G))) := by
  rw [Layer.law_aside, Layer.law_aside]
  refine congrArg _ (funext fun s => ?_)
  rw [Top.lazy_inner, Top.lazy_inner, Top.lazy_inner, Top.lazy_inner, ← lazy_rename _ (scheme G).laws (Five.from G) ?_ (Five.cast G) ?_, via_map, via_serve, serve_via]
  · congr 3; funext c t
    rcases c with c | (((z | z) | z) | y) | ⟨z | z, ds⟩
    all_goals simp only [lift, drawing, back, via_via, via_map, via_call, via_sample, serve_call, Five.cast, Five.from, id_map]
  · rintro ((z | z) | z) ((y | y) | y) e <;> cases e <;> rfl
  · rintro ((z | z) | ⟨t | u, ds⟩)
    all_goals first | exact (PMF.map_id _).symm | (cases u <;> exact (PMF.map_id _).symm)

/-- What was seen, and the table of shifts. -/
abbrev Held (L : Layers V) := Seen F.Tag F.Dg × (Sh p → Option Plus)
abbrev Code4 := Prog (Out4 L) (Ans4 G)
def up (x : F.Code L.Call L.Ans α) : Code4 G α := x.via fun c => call (R := Ans4 G) (.inl c)
def mine (z : Digests.Ask L) : Code4 G (G.Ans z) := call (R := Ans4 G) (.inr z)
/-- The cell of a shift. -/
def cell (y : Sh p) (T : Sh p → Option Plus) : Code4 G (Plus × (Sh p → Option Plus)) := Common.keeps (V := Ans4 G) (fun _ : Sh p => unif Plus) (.inr y) T
/-- The ideal host over the table of shifts. -/
def low (c : V.Call ⊕ (scheme G).Call) (u : Held L) : Code4 G (TopAns G c × Held L) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (((scheme G).idealTop c u.1).via (back G)).serve (Common.keeps fun _ : Sh p => unif Plus) u.2
def direct : (a : Keying.A L) → F.Code L.Call L.Ans (Keying.AV L a) | .inl (.inl z) => L.ask z | .inl (.inr z) => hashed z | .inr z => Wire.look z
theorem low_other (a : Keying.A L) (u : Held L) : (other G a).serve (low G) u = (·, u) <$> up G (direct a) := by
  rcases a with (z | z) | z <;>
    simp only [other, serve_call, low, Scheme.idealTop, Digest.Scheme.ideal, via_map, via_call, back, serve_map, Common.keeps, Functor.map_map, up, direct, Layers.ask, port,
      hashed, Wire.look]
theorem low_route (c : Big L) (u : Held L) : (routeD G c).serve (low G) u = (·, u) <$> call (R := Ans4 G) (.inl c) := by
  rcases c with ((c | z) | z) | z
  · simp only [routeD, serve_call, low, Scheme.idealTop, via_map, via_call, back, serve_map, Common.keeps, Functor.map_map]
  · rcases z with ⟨k, a | l | v, b⟩ | _ | _ | _
    case pad.list | pad.step =>
      simp only [routeD, own, serve_call, low, Scheme.idealTop, Digest.Scheme.ideal, via_map, via_call, back, serve_map, Common.keeps, Functor.map_map, place, read,
        Equiv.apply_symm_apply]
    all_goals exact low_other G (.inl (.inl _)) u
  · exact low_other G (.inl (.inr _)) u
  · rcases z with z | _ | _ | _ | _ | _ | _
    · cases z
      case body | lock =>
        simp only [routeD, own, serve_call, low, Scheme.idealTop, Digest.Scheme.ideal, via_map, via_call, back, serve_map, Common.keeps, Functor.map_map, place, read, id]
      all_goals exact low_other G (.inr _) u
    all_goals exact low_other G (.inr _) u
theorem low_routed (x : F.Code L.Call L.Ans α) (u : Held L) : (x.via (routeD G)).serve (low G) u = (·, u) <$> up G x := by
  rw [serve_via]; simp only [low_route]; rw [serve_still, up]
theorem low_shift (κ i l) (u : Held L) : (own G (.shift κ i) l).serve (low G) u = (fun r => (r.1, u.1, r.2)) <$> cell G (κ, l, i) u.2 := by
  simp only [own, serve_call, low, Scheme.idealTop, Digest.Scheme.ideal, via_map, via_call, back, serve_map, Functor.map_map, place, read, id, cell]
theorem cell_same (y : Sh p) (T) : (cell G y T).Same (sample (lookUp T y)) := by
  intro σ h s
  rcases e : T y with _ | v
  · simp only [cell, Common.keeps, lookUp, e, Option.elim, lawWith_map, lawWith_sample, PMF.map_comp]
    have m {β γ δ : Type} (f : β → γ) (g : γ → δ) (μ : PMF β) : PMF.map g (f <$> μ) = PMF.map (g ∘ f) μ := PMF.map_comp ..
    rw [m]
    generalize unif Plus = μ
    refine congrArg (PMF.map · μ) (funext fun v => ?_)
    simp only [comp_apply]
  · simp only [cell, Common.keeps, lookUp, e, Option.elim]
    exact (PMF.pure_map (·, s) (v, T)).symm
theorem low_shifted (key : Key) {x : Two.Code p α} (h : Late.Lite x) (k : Seen F.Tag F.Dg) (W : Vault p) :
    ((shiftedD G x).serve (low G) (k, W.shifts)).Same ((fun r => (r.1, k, r.2.shifts)) <$> up G (Frame.beside key x W)) := by
  induction x generalizing W with
  | ret a => exact .of_eq rfl
  | draw l f ih => exact Prog.Same.sample_right l fun b _ => ih b (h b) W
  | ask z f ih =>
    have e₁ (y : Top G (Two (fun _ => Out) Two.Ask.Reply z)) (e : shiftedD G (.ask z f) = y >>= fun r => shiftedD G (f r)) :
        (shiftedD G (.ask z f)).serve (low G) (k, W.shifts) = y.serve (low G) (k, W.shifts) >>= fun r => (shiftedD G (f r.1)).serve (low G) r.2 := by
      rw [e, serve_seq]
    have e₂ (y : F.Code L.Call L.Ans (Two (fun _ => Out) Two.Ask.Reply z × Vault p)) (e : Frame.beside key (.ask z f) W = y >>= fun r => Frame.beside key (f r.1) r.2) :
        (fun r => (r.1, k, r.2.shifts)) <$> up G (Frame.beside key (.ask z f) W) =
          up G y >>= fun r => (fun r => (r.1, k, r.2.shifts)) <$> up G (Frame.beside key (f r.1) r.2) := by
      rw [e, up, via_bind, _root_.map_bind]; rfl
    rcases z with z | z
    · rw [e₁ _ rfl, e₂ _ rfl, low_other, bind_map_left, up, up, via_map, bind_map_left]
      exact .right _ fun r => ih r (h.2 r) W
    · by_cases c : ∃ κ l i, z = .plus κ l i
      · obtain ⟨κ, l, i, rfl⟩ := c
        rw [e₁ (own G (.shift κ i) l) rfl, e₂ (sample (Vault.answer key (.plus κ l i) W)) rfl, low_shift, bind_map_left, up, via_sample]
        refine ((cell_same G _ _).left _).trans (Prog.Same.trans ?_ (Prog.Same.sample_map _ _ _).symm)
        exact .right _ fun r => ih r.1 (h.2 r.1) { W with shifts := r.2 }
      · have s : Stays z = false := by by_contra d; exact c (h.1 (by simpa using d))
        rw [e₁ (pure (blank z)) (by cases z <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ c), e₂ (pure (blank z, W)) (by cases z <;> first | rfl | cases s)]
        exact ih _ (h.2 _) W

end MoulinTables.Two.Run.Hashing
