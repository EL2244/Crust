import ExactSeeds.SlotBatch.Proof.Joined.WholeBackFront
import ExactSeeds.SlotBatch.Proof.Joined.KeysEndsTools
/-! # The whole protocol: worlds apart and worlds on one table give one law -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole.Back
open Classical Finset Function Common Suite Label
open SlotRuns (Engine)
open SeedEngine.Setting (Call KCall hiddenKeys)
open SeedEngine.Setup.Setting (Serves Wire Look Draw gate onNames wiredSimulator)

section Tools
variable {Q α σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {A : Q → Prop}
theorem only_inv {Inv : σ → Prop} (hh : ∀ x s, A x → Inv s → ∀ r ∈ (h x s).support, Inv r.2) {p : Prog Q R α} (hp : Only A p)
    {s : σ} (hs : Inv s) : ∀ r ∈ (lawWith h p s).support, Inv r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) hs r hb
  | ask x k ih =>
    intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih y.1 (hp.2 y.1) (hh x s hp.1 hs y hy) r hb
theorem only_abs (abs : σ → τ) {Inv : σ → Prop}
    (e : ∀ x s, A x → Inv s → (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s))
    (hh : ∀ x s, A x → Inv s → ∀ r ∈ (h x s).support, Inv r.2) {p : Prog Q R α} (hp : Only A p) {s : σ} (hs : Inv s) :
    (lawWith h p s).map (fun r => (r.1, abs r.2)) = lawWith h' p (abs s) := by
  induction p generalizing s with
  | ret a => exact PMF.pure_map _ _
  | draw l k ih => simp only [lawWith, PMF.map_bind]; exact congrArg _ (funext fun b => ih b (hp b) hs)
  | ask x k ih =>
    simp only [lawWith, PMF.map_bind, ← e x s hp.1 hs, PMF.bind_map]
    exact bind_congr_support _ fun r hr => ih r.1 (hp.2 r.1) (hh x s hp.1 hs r hr)
end Tools

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Y : S.Keyring} {P : SeedEngine.Setup.Setting} (T : Serves S.E Y.keying P)
  (F : P.Dg → Y.keying.Fn) {W : P.Wiring}

/-! ## The calls that pass the code between the levels -/

/-- No read of a stream, and a draw only for a holder in `D`. -/
def Mild (D : S.E.H → Prop) : KCall Y.keying ⊕ P.Draw → Prop
  | .inl (.read ..) => False
  | .inl (.run (.draw j)) => D j
  | _ => True
theorem only_named (c : Above Y W) (hc : isStream c = false) (f : Front Y W) : Only (Mild fun j => (f.gate.runs j).isSome)
    ((gated T c f.gate).serve (onNames T F Wire.opens (wiredSimulator W) {S.E.plus}) f.step) := by
  refine only_serve (S := fun
    | .inr (.stream ..) => False | .inr (.run (.draw j) _) => (f.gate.runs j).isSome | _ => True) (fun x s hx => ?_) ?_ _
  · rcases x with x | ⟨n⟩ | ⟨c, runs⟩ | _
    · simp only [onNames]
      exact only_map (only_via (fun z => only_call (S := Mild fun j => (f.gate.runs j).isSome) (x := Sum.inr z) trivial) _)
    · exact ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩
    · exact ⟨by cases c <;> first | exact hx | trivial, fun _ => trivial⟩
    · exact hx.elim
  rcases c with (c | m | ⟨m, l, y⟩) | c | ⟨i, m⟩ | ⟨i, a, x⟩
  · exact only_map (only_call trivial)
  · exact only_map (only_call trivial)
  · simp only [gated, gate]
    split
    · refine ⟨trivial, fun r => ?_⟩
      rcases r with _ | a
      · trivial
      · show Only _ (if _ then _ else _)
        split
        · trivial
        · exact only_map (only_call trivial)
    · exact only_map (only_call trivial)
  · cases c
    case draw i =>
      simp only [gated, gate]
      split
      · exact only_map (only_call ‹_›)
      · trivial
    all_goals exact only_map (only_call trivial)
  · refine ⟨trivial, fun r => ?_⟩
    rcases r with _ | a
    · trivial
    · show Only _ (if _ then _ else _)
      split
      · exact only_map (only_call trivial)
      · trivial
  · cases hc
theorem rooted_quiet (c : Above Y W) (hc : isStream c = false) (f : Front Y W) (h : Hid Y) :
    rooted Y T F W c (f, h) = (fun y => (y.1, y.2, h)) <$> through Y T F W call c f := by
  have a {α : Type} {D} {q : Prog (KCall Y.keying ⊕ P.Draw) (Two (KCall.Ans Y.keying) (Draw.Ans P)) α} (hq : Only (Mild D) q) (d) :
      q.serve (soil Y) (d, h) = (fun r => (r.1, r.2, h)) <$> q.serve (floor Y call) d := by
    induction q using Prog.induction_do generalizing d with
    | hp a => rfl
    | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind]; exact congrArg _ (funext fun b => ih b (hq b) d)
    | hc x k ih =>
      have e : soil Y x (d, h) = (fun y => (y.1, y.2, h)) <$> floor Y call x d := by
        rcases x with (_ | _ | _) | _
        exacts [rfl, rfl, hq.1.elim, rfl]
      simp only [serve_seq, serve_call, e, bind_map_left, map_bind]
      exact congrArg _ (funext fun r => ih r.1 (hq.2 r.1) r.2)
  simp only [rooted, through, Functor.map_map]
  exact (congrArg _ (a (only_named T F c hc f) f.draws)).trans (Functor.map_map _ _ _)
theorem through_via {Q : Type} {R : Q → Type} (g : (c : S.E.Call) → Prog Q R (Call.Ans S.E c)) (c : Above Y W) (f : Front Y W) :
    through Y T F W g c f = (through Y T F W call c f).via g := by
  have e (x d) : (floor (P := P) Y call x d).via g = floor Y g x d := by
    rcases x with (c | _ | _) | z
    · cases c <;> simp only [floor, via_map, via_call, via_pure]
    · simp only [floor, via_bind, via_sample, via_map, via_call]
    · rfl
    · simp only [floor, SeedEngine.Keyed.fetch]; split <;> simp only [via_pure, via_map, via_sample]
  simp only [through, via_map, via_serve, e]
theorem through_draws (c : Above Y W) (hc : isStream c = false) (f : Front Y W) :
    Only (fun z => ∀ j, z = .draw j → (f.gate.runs j).isSome) (through Y T F W call c f) := by
  refine only_map (only_serve (fun x d hx => ?_) (only_named T F c hc f) _)
  rcases x with (c | _ | _) | z
  · cases c
    case fix => trivial
    case draw i => exact only_map (only_call fun j e => by cases e; exact hx)
    all_goals exact only_map (only_call nofun)
  · exact fun _ => only_map (only_call nofun)
  · trivial
  · simp only [floor, SeedEngine.Keyed.fetch]; split
    · trivial
    · exact fun _ => trivial
theorem through_start (i x y) (f : Front Y W) :
    through Y T F W call (.inr (.run (.start i x y))) f = (·, f) <$> call (R := Call.Ans S.E) (.start i x y) := rfl
theorem retold_cases {kid : S.Kid} (x : kid.J.Calls) : (∃ a b y, x = .inr (.fix a b y)) ∨
    ∀ (M : Type → Type 1) k (run : (x : kid.J.Calls) → M (kid.J.Answers x)), retold k run x = run x := by
  rcases x with z | y
  · exact .inr fun _ _ _ => rfl
  · cases y <;> first | exact .inr fun _ _ _ => rfl | exact .inl ⟨_, _, _, rfl⟩

/-! ## One call below the parties -/

variable (H : Bytes → Out) (C : Finset G.H) (cap : ℕ) (strong : Bool) {ε : Type} (E : Stand S ε)
abbrev lowA := under (E.apart Y H C cap strong) (routed Y T F W)
def absL (u : Front Y W × ε × Cells Y) : ((Front Y W × Hid Y) × S.Stores) × ε := (((u.1, hidOf Y u.2.2), storesOf Y u.2.2), u.2.1)
theorem low_above (c : Above Y W) (f : Front Y W) (e : ε) (w : Cells Y) : lowA T F H C cap strong E (.inl c) (f, e, w) =
    (lawWith E.engine (through Y T F W call c f) e).map fun r => (r.1.1, r.1.2, r.2, w) := by
  simp only [lowA, under, routed]
  rw [through_via, lawWith_via]
  simp only [lawWith_call]
  exact (congrArg _ (Keys.Ends.lawWith_still E.engine _ e w)).trans (PMF.map_comp _ _ _)
theorem low_taken {kid : S.Kid} (key x) (f : Front Y W) {e : ε} (w : Cells Y) (t : E.Takes kid e) :
    lowA T F H C cap strong E (.inr ⟨kid, key, x⟩) (f, e, w) = (lawWith E.alone (retold (M := Prog S.Down Down.Ans)
      (told Y f.step.2 kid) (fun x => call (R := Down.Ans) (.inr ⟨kid, key, x⟩)) x) e).map fun r => (r.1, f, r.2, w) := by
  simp only [lowA, under, routed, lawWith_map, PMF.map_comp]
  obtain ⟨a, b, y, rfl⟩ | q := retold_cases x
  · simp only [retold, lawWith_call, Stand.apart, Stand.alone, if_pos t, PMF.map_comp]; rfl
  · simp only [q, lawWith_call, Stand.apart, Stand.alone, if_pos t, PMF.map_comp]; rfl
theorem low_apart {kid : S.Kid} (key x) (f : Front Y W) {e : ε} (w : Cells Y) (t : ¬ E.Takes kid e) :
    lowA T F H C cap strong E (.inr ⟨kid, key, x⟩) (f, e, w) = (LowerBounds.Exact.law (retold
      (M := fun α => Prog Empty (fun _ => Unit) (α × Cells Y)) (told Y f.step.2 kid)
      (fun x => sample ((cells Y H C cap strong).call kid key x w)) x)).map fun r => (r.1, f, e, r.2) := by
  simp only [lowA, under, routed, lawWith_map, PMF.map_comp]
  obtain ⟨a, b, y, rfl⟩ | q := retold_cases x
  · simp only [retold, lawWith_call, Stand.apart, if_neg t, PMF.map_comp]
    exact congrArg (PMF.map _) (Env.law_sample Env.closed _).symm
  · simp only [q, lawWith_call, Stand.apart, if_neg t, PMF.map_comp]
    exact congrArg (PMF.map _) (Env.law_sample Env.closed _).symm
theorem abs_above (c : Above Y W) (hc : isStream c = false) (u : Front Y W × ε × Cells Y) :
    (lowA T F H C cap strong E (.inl c) u).map (fun r => (r.1, absL r.2)) = E.shared Y H C T F W (.inl c) (absL u) := by
  obtain ⟨f, e, w⟩ := u
  simp only [low_above, absL, Stand.shared, rooted_quiet T F c hc, lawWith_map, PMF.map_comp]
  rfl
/-- A call under a key leaves the other worlds, and a call of an oracle leaves the parties. -/
theorem apart_keeps {kid : S.Kid} (key x) (k : Known kid) (w : Cells Y) : ∀ r ∈ (LowerBounds.Exact.law (retold
      (M := fun α => Prog Empty (fun _ => Unit) (α × Cells Y)) k
      (fun x => sample ((cells Y H C cap strong).call kid key x w)) x)).support, (∀ kid', kid' ≠ kid → r.2 kid' = w kid') ∧
      ((∃ z, x = .inl z) → ((r.2 kid).getD (Cell.start Y kid)).1.1 = ((w kid).getD (Cell.start Y kid)).1.1) := by
  have a (x) : ∀ r ∈ ((cells Y H C cap strong).call kid key x w).support, (∀ kid', kid' ≠ kid → r.2 kid' = w kid') ∧
      ((∃ z, x = .inl z) → ((r.2 kid).getD (Cell.start Y kid)).1.1 = ((w kid).getD (Cell.start Y kid)).1.1) := by
    intro r hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine ⟨fun kid' c => update_of_ne c _ _, fun ⟨z, e⟩ => ?_⟩
    subst e
    obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    obtain rfl : u = (w kid).getD (Cell.start Y kid) := by
      cases e : w kid <;> rw [e] at hu <;> exact (PMF.mem_support_pure_iff _ _).1 hu
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    have l (st : kid.J.State) : Leaves (fun r => r.2 = st) (asking H C kid key (.inl z) st) := by
      rcases z with z | z <;> exact fun _ => rfl
    exact (congrArg (fun o => (Option.getD o (Cell.start Y kid)).1.1) (update_self kid _ w)).trans
      (leaves_closed (leaves_serve_result (l _) _ _) v hv)
  intro r hr
  obtain ⟨a', b, y, rfl⟩ | q := retold_cases x
  · exact ⟨(a (.inr (.fix k.1 k.2 y)) r ((congrArg (r ∈ ·.support) (Env.law_sample Env.closed _)).mp hr)).1, fun ⟨_, e⟩ => nomatch e⟩
  · rw [q] at hr
    exact a _ r ((congrArg (r ∈ ·.support) (Env.law_sample Env.closed _)).mp hr)
end ExactSeeds.SlotBatch.Joined.Proof.Whole.Back
