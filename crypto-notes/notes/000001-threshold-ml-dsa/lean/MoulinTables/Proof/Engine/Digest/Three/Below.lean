import MoulinTables.Proof.Engine.Digest.Three.Real
import MoulinTables.Proof.Engine.Late.Book

/-! # Digests in three rounds: the ideal host with the table of shifts -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Run.Hashing
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Wire Opened Common.Prog Forest
open _root_.MoulinTables.Run.Frame Digests Digest Layer
open MoulinCores.Run.Swap (lift serve_quiet)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} (G : Digests L) {α β : Type}

/-- The calls of the game on layers, with those on digests. -/
abbrev Four (L : Layers V) := Low L ⊕ Digests.Ask L
abbrev Four.Ans : Four L → Type := Two (Low.Ans L) G.Ans
abbrev Fourth := Prog (Four L) (Four.Ans G)
def up (x : Frame.Code F L.Call L.Ans α) : Fourth G α := x.via fun c => call (R := Four.Ans G) (.inl c)
def own (z : Digests.Ask L) : Fourth G (G.Ans z) := call (R := Four.Ans G) (.inr z)
def forth : (z : Digests.Ask L) → G.Ans z → Digest.Scheme.Raw.Ans (scheme G) z | (.inl _, _), a | (.inr _, _), a => a
abbrev Five.Ans : Four L ⊕ Shift p → Type := Two (Four.Ans G) fun _ => Plus
def spread : (c : Floor G) → Prog (Four L ⊕ Shift p) (Five.Ans G) (Floor.Ans G c)
  | .inl c => call (R := Five.Ans G) (.inl (.inl (.inl (.inl (.inl c)))))
  | .inr (.inl (.inl (.inl (.inl z)))) => call (R := Five.Ans G) (.inl (.inl (.inl (.inl (.inr z)))))
  | .inr (.inl (.inl (.inl (.inr z)))) => call (R := Five.Ans G) (.inl (.inl (.inl (.inr z))))
  | .inr (.inl (.inl (.inr z))) => call (R := Five.Ans G) (.inl (.inl (.inr z)))
  | .inr (.inl (.inr z)) => call (R := Five.Ans G) (.inr z)
  | .inr (.inr z) => forth G z <$> call (R := Five.Ans G) (.inl (.inr z))
theorem law_spread (W : Env V.Call (Outer.Ans V.O.Ans)) (y : Prog (Floor G) (Floor.Ans G) α) : W.law (aside (scheme G).laws y) =
    W.law (aside L.law (aside (fun _ => unif Out) (aside Table.law (aside G.law (aside (fun _ => unif Plus) (y.via (spread G))))))) := by
  let e : (((L.Ask ⊕ Bytes) ⊕ Table F.R) ⊕ Digests.Ask L) ⊕ Shift p → (scheme G).A ⊕ (scheme G).Raw
    | .inl (.inl z) => .inl (.inl z) | .inl (.inr z) => .inr z | .inr z => .inl (.inr z)
  let k : ∀ z, (scheme G).Below (e z) → Two (Two (Cells.Ans L) G.Ans) (fun _ => Plus) z
    | .inl (.inl _), a | .inr _, a => a | .inl (.inr z), a => back G z a
  have := regroup W (scheme G).laws (Layer.both (Layer.both (cells L) G.law) fun _ => unif Plus) e ?_ k ?_
    (fun c s => (spread G c).serve (lift (lift (lift (lift (drawing W.answer))))) s) call ?_ y
  · rw [via_self] at this
    rw [← this]
    simp only [MoulinTables.Layer.law_aside, MoulinCores.Run.Swap.aside_serve, map_aside, lazy_aside, serve_via, cells]
  · rintro ((_ | _) | _) ((_ | _) | _) h <;> cases h <;> rfl
  · rintro ((_ | ⟨_ | u, _⟩) | _) <;> first | exact (PMF.map_id _).symm | (cases u <;> exact (PMF.map_id _).symm)
  · rintro (c | (((z | z) | z) | z) | ⟨z | z, ds⟩) s <;>
      simp only [lift, drawing, spread, via_map, via_call, via_sample, serve_call, serve_map, Functor.map_map, e, k] <;> rfl

/-- The table of shifts. -/
abbrev Shifts (p : Profile) := Shift p → Option Plus
/-- A look at it. -/
def shifted (z : Shift p) (T : Shifts p) : Fourth G (Plus × Shifts p) := Common.keeps (V := Four.Ans G) (fun _ : Shift p => unif Plus) (.inr z) T
/-- The ideal host on these calls. -/
def under' (c : Top G) (u : Seen F.Tag F.Dg × Shifts p) : Fourth G (Top.Ans G c × Seen F.Tag F.Dg × Shifts p) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (((scheme G).idealUp c u.1).via (spread G)).serve (Common.keeps fun _ : Shift p => unif Plus) u.2
theorem aside_under (D : Mid G α) : aside (fun _ => unif Plus) ((Prod.fst <$> D.serve (scheme G).idealUp fun _ => none).via (spread G)) =
    Prod.fst <$> D.serve (under' G) (fun _ => none, fun _ => none) := by
  simp only [aside, via_map, via_serve, serve_map, serve_serve_pair, Functor.map_map]; rfl
theorem route_under (c : Low L) (u) : (routeD G c).serve (under' G) u = (·, u) <$> call (R := Four.Ans G) (.inl c) := by
  rcases c with ((z | (⟨k, _ | _ | _, a⟩ | _ | _)) | z) | ((_ | _) | _ | _ | _) <;> try rfl
  all_goals
    simp only [routeD, want, serve_map, serve_call, under', Digest.Scheme.idealUp, Digest.Scheme.ideal, via_map, via_call, spread, Common.keeps, Functor.map_map, read,
      Equiv.apply_symm_apply]
theorem routed_under (x : Frame.Code F L.Call L.Ans α) (u) : (x.via (routeD G)).serve (under' G) u = (·, u) <$> up G x :=
  serve_quiet (fun c u => route_under G c u) x u
theorem hash_under (z : Bytes) (u) : (cell G (.inl (.inr z))).serve (under' G) u = (·, u) <$> up G (hashed z) := rfl
theorem shift_under (κ i l k T) : (want G (.shift κ i) l).serve (under' G) (k, T) = (fun r => (r.1, k, r.2)) <$> shifted G (κ, l, i) T := by
  simp only [want, serve_map, serve_call, under', Digest.Scheme.idealUp, Digest.Scheme.ideal, via_map, via_call, spread, Functor.map_map, read, shifted]
theorem node_under (t ds k T) : (asked G (.inl t, ds)).serve (under' G) (k, T) = (fun d : F.Dg => (d, k.note t ds d, T)) <$> own G (.inl t, ds) := rfl
theorem cell_under (u ds k T) : (asked G (.inr u, ds)).serve (under' G) (k, T) =
    ((scheme G).label u (k.read ds)).elim ((·, k, T) <$> own G (.inr u, ds)) fun z => (want G u z).serve (under' G) (k, T) := by
  simp only [asked, serve_map, serve_call, under', Digest.Scheme.idealUp, Digest.Scheme.ideal, want]
  cases (scheme G).label u (k.read ds) with
  | none => rfl
  | some z => simp only [Option.elim, via_map, serve_map, Functor.map_map, back]

/-! ## Steps of the book -/
/-- The calls of a step of the book, on the table of shifts. -/
def tabled : (c : Bytes ⊕ MoulinTables.Ask p) → Shifts p → Fourth G (Two (fun _ => Out) MoulinTables.Ask.Reply c × Shifts p)
  | .inl z, T => (·, T) <$> up G (hashed z)
  | .inr (.plus κ l i), T => shifted G (κ, l, i) T
  | .inr z, T => pure (blank z, T)
theorem book_under (x : MoulinTables.Code p α) (k T) : (x.via (bookD G)).serve (under' G) (k, T) = (fun r => (r.1, k, r.2)) <$> x.serve (tabled G) T := by
  rw [serve_via]
  refine (serve_abs (fun T => (k, T)) ?_ x T).symm
  rintro (z | z) T
  · rfl
  · cases z <;> first | rfl | exact (shift_under G _ _ _ _ _).symm
/-- The host of these calls in the game on layers. -/
def vaulted (L : Layers V) (key : Key) : (c : Bytes ⊕ MoulinTables.Ask p) → Vault p → Frame.Code F L.Call L.Ans (Two (fun _ => Out) MoulinTables.Ask.Reply c × Vault p)
  | .inl z, W => (·, W) <$> hashed z
  | .inr z, W => if Stays z then sample (Vault.answer key z W) else pure (blank z, W)
theorem book_same (key : Key) {x : MoulinTables.Code p α} (h : Late.Lite x) (T : Shifts p) :
    (up G (x.serve (vaulted L key) { shifts := T })).Same ((fun r => (r.1, { shifts := r.2 })) <$> x.serve (tabled G) T) := by
  induction x generalizing T with
  | ret a => exact .refl _
  | draw l k ih => exact Same.right (sample l) fun b => ih b (h b) T
  | ask c k ih =>
    have step : (up G (vaulted L key c { shifts := T })).Same ((fun r => (r.1, { shifts := r.2 })) <$> tabled G c T) := by
      rcases c with z | z
      · exact .refl _
      · by_cases s : Stays z
        · obtain ⟨κ, l, i, rfl⟩ := h.1 s
          simp only [vaulted, if_pos s, up, via_sample, tabled, shifted, Common.keeps, Vault.answer, lookUp]
          intro σ g t
          cases T (κ, l, i) with
          | none =>
            rw [lawWith_sample, lawWith_map, lawWith_map, lawWith_sample]
            show PMF.map _ (PMF.map _ (PMF.map _ _)) = _
            simp only [PMF.map_comp]; rfl
          | some v =>
            rw [lawWith_sample]
            show PMF.map _ (PMF.map _ (PMF.pure _)) = PMF.pure _
            rw [PMF.pure_map, PMF.pure_map]
        · have : tabled G (.inr z) T = pure (blank z, T) := by cases z <;> first | rfl | exact absurd rfl s
          simp only [vaulted, if_neg s, this]; exact .refl _
    show (up G (vaulted L key c _ >>= fun r => (k r.1).serve _ r.2)).Same (_ <$> (tabled G c T >>= fun r => (k r.1).serve _ r.2))
    rw [up, via_bind, _root_.map_bind]
    exact (step.left _).trans (by rw [bind_map_left]; exact .right _ fun r => ih r.1 (h.2 r.1) r.2)

end MoulinTables.Run.Hashing
