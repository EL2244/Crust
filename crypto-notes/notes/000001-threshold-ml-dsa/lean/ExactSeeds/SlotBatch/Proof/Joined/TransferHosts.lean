import ExactSeeds.SlotBatch.Proof.Joined.TransferPlan
import ExactSeeds.SlotBatch.Proof.Joined.TransferTools
import ExactSeeds.SlotBatch.Proof.Joined.KeysEndsTools
import ExactSeeds.SlotBatch.Proof.Joined.WholeTables
import SeedEngine.Proof.Honest
import SeedEngine.Keyed.Proof.Streams
/-! # The game with many keys and the world on fixed streams, as hosts for the calls of the parties -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Transfer.Many
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash asks give Real real engine)
open SeedEngine.Proof.Honest (rh)
open SeedEngine.Keyed.Proof (dressed Inv IsFix)
open Keys.Ends (serve_host)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (Y : S.Keyring) (H : Bytes → Out) {α : Type}
variable (S) in
abbrev Tables := (kid : S.Kid) → kid.J.E.Table × G.Streams
variable (S) in
instance tables : Fintype (Tables S) := inferInstance
variable (S) in
abbrev Floor := S.E.Real × Tab (Hash.Ans S.E)
/-- The key of a call. -/
def keyOf : S.Down → Option S.Kid
  | .inl _ => none
  | .inr y => some y.1
/-- A call on worlds that have started, where asks that name streams take `κ`. -/
def go (κ : Tables S) : (c : S.Down) → S.Worlds × Floor S → PMF (c.Ans × S.Worlds × Floor S)
  | .inl c, (w, e) => (rh S.X c e).map fun r => (r.1, w, r.2)
  | .inr ⟨kid, key, x⟩, (w, e) => (Setup.World.answer H ∅ kid.pk key (renamed (κ kid) x) ((w kid).getD (first (κ kid)))).map
      fun r => (renamedAns (κ kid) x r.1, update w kid (some r.2), e)
theorem go_keeps (κ : Tables S) (c s) : ∀ r ∈ (go H κ c s).support, ∀ z, s.1 z ≠ none → r.2.1 z ≠ none := by
  obtain ⟨w, e⟩ := s
  rcases c with c | ⟨kid, key, x⟩ <;> intro r hr z n <;> obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  · exact n
  · by_cases d : z = kid
    · subst d; simp
    · simpa only [update_of_ne d] using n
/-- The calls of the parties, with these asks changed. -/
def down (κ : Tables S) : (c : S.Down) → Prog S.Down Down.Ans c.Ans
  | .inl c => call (R := Down.Ans) (.inl c)
  | .inr ⟨kid, key, x⟩ => renamedAns (κ kid) x <$> call (R := Down.Ans) (.inr ⟨kid, key, renamed (κ kid) x⟩)
theorem parties_via (κ : Tables S) (c : S.Calls) (m) :
    (retell κ c).serve (Keys.parties ∅) m = (Keys.parties ∅ c m).via (down κ) := by
  obtain ⟨m, ⟨⟩⟩ := m
  rcases c with z | c
  · simp [retell, Keys.parties, host, down, via_map, via_call]
  cases c with
  | under kid x =>
    have e : (retell κ (.inr (.under kid x))).serve (Keys.parties ∅) (m, ()) = if m.Takes ∅ kid x then
        (fun y => (some (renamedAns (κ kid) x y), m, ())) <$>
          call (R := Down.Ans) (.inr ⟨kid, fun i => (m.keys i kid).getD 0, renamed (κ kid) x⟩) else pure (none, m, ()) := by
      rcases x with x | x
      · exact (serve_call ..).trans rfl
      · cases x <;> exact (serve_call ..).trans rfl
    rw [e]
    by_cases c : m.Takes ∅ kid x
    · simp only [Keys.parties, host, if_pos c, via_map, via_call, down, Functor.map_map]
    · simp only [Keys.parties, host, if_neg c, via_pure]
  | fix t => simp [retell, Keys.parties, host, down, via_map, via_call]
  | draw i => simp [retell, Keys.parties, host, down, via_map, via_call]
  | start i y => simp [retell, Keys.parties, host, down, via_map, via_call]
  | join i n y => simp only [retell, serve_call, Keys.parties, host]; split <;> simp [down, via_map, via_call]
  | round i n y => simp only [retell, serve_call, Keys.parties, host]; split <;> simp [down, via_map, via_call]
  | verdict i n y =>
    simp only [retell, serve_call, Keys.parties, host]
    split
    · simp only [via_bind, via_call, down]
      exact congrArg _ (funext fun _ => congrArg _ (funext fun a => by cases a <;> rfl))
    · rfl
theorem start_eq {J : Setup Γ G} : Setup.World.start (J := J) = (unif (J.E.Table × G.Streams)).map first := ext_mean fun g => by
  simp only [Setup.World.start, real, bind, pure, mean_bind, mean_map, mean_pure, mean_unif_prod, SeedEngine.Setting.oracle, Env.random]
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => mean_pure _ _))
theorem late_eq (κ : Tables S) (c : S.Down) (s) : lawWith (under (rh S.X) (Keys.Ends.both call (apart H ∅))) (down κ c) s =
    Tools.late (fun _ => first) keyOf (go H κ) c s := by
  obtain ⟨w, e⟩ := s
  rcases c with c | ⟨kid, key, x⟩
  · simp only [down, lawWith_call, Common.under, Keys.Ends.both, lawWith_map, PMF.map_comp, Tools.late, keyOf, Option.elim, go]; rfl
  · have idem (a b) : update (@update _ _ (fun a b => propDecidable (a = b)) w kid a) kid b = update w kid b := funext fun z => by
      by_cases c : z = kid
      · subst c; simp
      · simp [c]
    simp only [down, lawWith_map, lawWith_call, Common.under, Keys.Ends.both, apart, lawWith_sample, PMF.map_comp, Tools.late, keyOf, Option.elim, go,
      Tools.fill, update_self, Option.getD_some, update_idem]
    cases w kid with
    | none => simp only [start_eq, PMF.bind_map, PMF.map_bind, Option.getD_none, idem]; rfl
    | some v => simp only [Option.getD_some, PMF.bind_const, idem]; exact congrArg (PMF.map _) (PMF.pure_bind ..)
variable (B : S.Caller α) (φ : S.Test α)
/-- The program with the parties of key generation. -/
abbrev upper : Prog S.Down Down.Ans (α × S.Memory × Unit) := B.serve (Keys.parties ∅) (Keys.memory₀ S)
/-- The chance of the test on the hidden tables `h₀` and `h` and the known tables `κ₀` and `κ`. -/
def early (h₀ κ₀ : S.E.Table) (h κ : Tables S) : ℝ≥0∞ :=
  mean (lawWith (Tools.early (fun _ => first) keyOf (go H κ) h) (upper B) (fun _ => none, dressed (opened S).1 h₀ (some fun _ => κ₀), fun _ => none))
    fun r => ind (φ r.1.1 r.1.2.1 fun kid => (r.2.1 kid).elim (.start _) (·.1.1))
theorem after_fix (κ : Tables S) (e : Floor S) (ψ : α × S.Memory × S.Worlds → ℝ≥0∞) :
    mean (lawWith (rh S.X) ((B.via (retell κ)).serve (host call ∅ (apart H ∅)) (⟨0, fun _ => [], fun _ _ => none⟩, fun _ => none)) e)
      (fun r => ψ r.1) = mean (unif (Tables S)) fun h => mean (lawWith (Tools.early (fun _ => first) keyOf (go H κ) h) (upper B)
        (fun _ => none, e)) fun r => ψ (r.1.1, r.1.2.1, r.2.1) := by
  have d : (B.via (retell κ)).serve (Keys.parties ∅) (⟨0, fun _ => [], fun _ _ => none⟩, ()) = (upper B).via (down κ) := by
    rw [serve_via, via_serve]
    exact congrArg (B.serve · _) (funext₂ (parties_via κ))
  rw [← serve_host, mean_lawWith_map, mean_lawWith_serve, d, lawWith_via, funext₂ (late_eq H κ)]
  rw [Tools.late_early (fun _ => first) keyOf (go_keeps H κ) (upper B), SeedEngine.Keyed.Proof.unif_irrel _ (tables S) _ inferInstance]
theorem keys_early (κ₀ κ) : keysChance H ∅ (onKnown κ₀ κ B) φ =
    (mean (unif S.E.Table) fun h₀ => mean (unif (Tables S)) fun h => early H B φ h₀ κ₀ h κ).toReal := by
  rw [keysChance, Env.Pr, ← mean_ind_true, Env.mean_law]
  refine congrArg _ ((mean_bind ..).trans (congrArg _ (funext fun h₀ => (mean_map ..).trans ((mean_pure ..).trans ?_))))
  refine Eq.trans ?_ (after_fix H B κ (dressed (opened S).1 h₀ (some fun _ => κ₀), fun _ => none)
    fun r => ind (φ r.1 r.2.1 fun kid => (r.2.2 kid).elim (.start _) (·.1.1)))
  have one (m : S.Memory × S.Worlds) (k : Prog S.Calls S.Answers α) : (call (R := S.Answers) (.inr (.fix fun _ => κ₀)) >>= fun _ => k).serve
      (host call ∅ (apart (R := Call.Ans S.E) H ∅)) m = call (R := Call.Ans S.E) (.fix fun _ => κ₀) >>= fun _ =>
        k.serve (host call ∅ (apart H ∅)) m := rfl
  refine (mean_lawWith_seq (h := rh S.X) ..).trans ?_
  rw [onKnown, one]
  refine (mean_lawWith_call_seq (h := rh S.X) ..).trans (((mean_map ..).trans (mean_pure ..)).trans ?_)
  exact congrArg _ (funext fun _ => mean_lawWith_pure ..)

/-! ## On fixed streams -/
theorem stored_via {Q : Type} {R : Q → Type} (g kid key x w) : stored (Q := Q) (R := R) Y H g kid key x w =
    (stored (Q := Empty) (R := fun _ => Unit) Y H g kid key x w).via (·.elim) := by
  have f {L : Type} {V : L → Type} (ν : (l : L) → PMF (V l)) (l T) : (SeedEngine.Keyed.fetch (Q := Empty) (R := fun _ => Unit) ν l T).via
      (fun c => (c.elim : Prog Q R Unit)) = SeedEngine.Keyed.fetch ν l T := by
    unfold SeedEngine.Keyed.fetch
    split
    exacts [rfl, by rw [via_map, via_sample]]
  simp only [stored, onStore, via_map, via_serve]
  refine congrArg (_ <$> ·) (congrArg (Prog.serve · _ _) (funext₂ fun c s => ?_))
  obtain ⟨s, T, T'⟩ := s
  rcases c with (c | z) | ⟨i, u⟩
  · simp only [supplies, via_map, via_serve]
    refine congrArg (_ <$> ·) (congrArg (Prog.serve · _ _) (funext₂ fun c s => ?_))
    rcases c with z | ⟨j, P, u⟩
    exacts [(f ..).symm, rfl]
  · simp only [supplies, via_map, f]
  · rfl
theorem closed_still {Q σ β : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Empty (fun _ => Unit) β) (s : σ) :
    lawWith h (p.via (·.elim)) s = (LowerBounds.Exact.law p).map (·, s) := by
  rw [Whole.ToReal.closed_law, PMF.map_comp]
  induction p with
  | ret a => simp only [Prog.via, lawWith, PMF.pure_map]; rfl
  | draw l k ih => simp only [Prog.via, lawWith, PMF.map_bind, ih]
  | ask x => exact x.elim
/-- The world on fixed streams. -/
abbrev raw (g₀ : Raw₀ Y) (g : Raw₁ Y) := under (asked Y g₀) (Keys.Ends.both call (stored Y H g))
theorem played_raw (g₀ g) : mean (lawWith (asked Y g₀) (played Y H g B φ) (opened S)) (fun r => ind r.1) =
    mean (lawWith (raw Y H g₀ g) (upper B) (Stores.start, opened S)) fun r => ind (φ r.1.1 r.1.2.1 fun kid => (r.2.1 kid).1) := by
  have e := serve_host (S := S) call ∅ (stored (R := Call.Ans S.E) Y H g) B ⟨0, fun _ => [], fun _ _ => none⟩ Stores.start
  rw [played, ← e, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_serve]
  simp only [mean_lawWith_pure]
  rfl
end ExactSeeds.SlotBatch.Joined.Proof.Transfer.Many
