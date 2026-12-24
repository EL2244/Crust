import ExactSeeds.Proof.BatchLate
/-! # Steps that draw no batch, and the steps in which a batch begins and opens values -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset Function Common ExactSeeds.Protocol ExactSeeds.Batch
open scoped ENNReal

section Still
variable {Q : Type} {R : Q → Type} {Γ : Profile} {ρ : Rule} (σ : Slots) (A : Mat) (s : Pair)
/-- The true values on wires that stay as they are. -/
def still (h : Held ρ) : Values Q R Γ.N ρ Unit :=
  let t : Values Q R Γ.N ρ (Held ρ) := trueValues Γ.N ρ σ A s
  { go := fun _ _ _ _ _ => pure ()
    spoil := fun b r _ => Prod.map id (fun _ => ()) <$> t.spoil b r h
    settle := fun _ _ _ => pure ()
    top := fun a _ => t.top a h
    shift := fun a x c δ _ => Prod.map id (fun _ => ()) <$> t.shift a x c δ h
    mark := fun a x w c v _ => Prod.map id (fun _ => ()) <$> t.mark a x w c v h
    low := fun a g w c _ => Prod.map id (fun _ => ()) <$> t.low a g w c h
    band := fun a g D _ => t.band a g D h
    release := fun a c _ => Prod.map id (fun _ => ()) <$> t.release a c h }
theorem still_true (h : Held ρ) : Along (Q := Q) (R := R) (Γ := Γ) (fun _ => h) (still σ A s h) (trueValues Γ.N ρ σ A s) := by
  constructor <;> intros <;> rfl
theorem still_circuit {G : Program Γ.N} {Δ : Dealing G} (h : Held Δ.rule) (w1 : Name → Option Tops) (v : Hid Δ)
    (top : ∀ a w, w1 a = some w → w = tops (A.app (modq (h.nonce a)))) :
    Along (Q := Q) (R := R) (fun _ => (h, w1, v)) (still G.slots A s h) (circuitValues Δ A s) := by
  constructor <;> intros
  case top a _ =>
    show (w1 a).getD _ = _
    cases e : w1 a
    exacts [rfl, top a _ e]
  all_goals rfl
end Still

variable (W : World) (Γ : Profile) {G : Program Γ.N} (Δ : Dealing G) (C : Finset (Fin Γ.N)) (cap : ℕ) (pk : Online.Key) (s : Pair)
/-- The parties over the ideal preparation. -/
abbrev parties := host Γ Δ.rule C cap (fun y => call (R := W.R) y) W.hash pk (trueValues Γ.N Δ.rule G.slots pk.1.2 s)
/-- The simulator over these parties. -/
def served : Back Δ W.R W.R ((ℕ → Option Opened) × State Γ.N (Held Δ.rule)) :=
  below (simulator W Γ Δ) (parties W Γ Δ C cap pk s)
theorem served_base {x : Ask Γ.N Δ.rule} (hx : ¬ IsGo x) (os st) : (served W Γ Δ C cap pk s).base (.inr x) (os, st) =
    (fun r => (r.1, os, r.2)) <$> parties W Γ Δ C cap pk s (.inr x) st := by
  cases x
  case go => exact (hx trivial).elim
  all_goals simp [served, below, simulator, Functor.map_map]
theorem served_go (b z named os st) : (served W Γ Δ C cap pk s).base (.inr (.go b z named)) (os, st) =
    (fun r => (r.1, os, r.2)) <$> parties W Γ Δ C cap pk s (.inr (.go b (z.1, (os b).getD .blank) named)) st := by
  simp [served, below, simulator, Functor.map_map]

variable {W Γ Δ C cap pk s} {E : Type} {g : (x : W.Q) → E → PMF (W.R x × E)} {t : Late Δ}
theorem tied_call (h : Inv pk.1.2 t) (y : W.Q) :
    Tied pk.1.2 g t (fun v => steps pk.1.2 (circuits W Γ Δ C cap pk s) (.inl y) (t.d, t.store v))
      (steps pk.1.2 (served W Γ Δ C cap pk s) (.inl y) (t.d, t.os, t.st)) := by
  have := tied_seq (g := g) (call y) (leaves_true _) fun a _ => tied_pure h a
  convert this using 1
  all_goals simp [steps, circuits, served, below, simulator, host, Functor.map_map]
theorem tied_pass {x : Ask Γ.N Δ.rule} (hx : ¬ IsGo x) (h : Inv pk.1.2 t) :
    Tied pk.1.2 g t (fun v => passing (circuits W Γ Δ C cap pk s) { t.d with reqs := grown t.d.reqs x } (t.store v) x)
      (passing (served W Γ Δ C cap pk s) { t.d with reqs := grown t.d.reqs x } (t.os, t.st) x) := by
  let m := host Γ Δ.rule C cap (fun y => call (R := W.R) y) W.hash pk (still G.slots pk.1.2 s t.st.values) (.inr x)
    (lifted (fun _ => ()) t.st)
  let next (st : State Γ.N Unit) : Late Δ :=
    { t with d := { t.d with reqs := grown t.d.reqs x }, st := lifted (fun _ => t.st.values) st }
  have far (b : ℕ) (z : Note Δ) (r) (e : t.d.reqs[b]? = some r) : (grown t.d.reqs x)[b]? = some r := by
    cases x
    case name => rw [grown, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
    all_goals exact e
  have hid (st) : (next st).hid = t.hid := by
    cases x
    case name r =>
      refine (congrArg (redo t.coord t.γ) List.length_append).trans (redo_succ _ ?_)
      unfold Late.coord
      cases e : t.d.note t.d.reqs.length with
      | none => simp
      | some z => exact absurd (h.note _ z e).lt (lt_irrefl _)
    all_goals rfl
  have inv (st) (e : reqs st = grown (reqs t.st) x) : Inv pk.1.2 (next st) :=
    ⟨e.trans (congrArg (grown · x) h.reqs), fun b z c => let n := h.note b z c; ⟨n.A, n.index, far b z _ n.req, n.carried, n.opened⟩, h.gone, h.tops⟩
  have := tied_seq (g := g) (t := t) m (host_reqs _ C cap _ _ pk hx _) fun a ha =>
    (tied_pure (inv a.2 ha) (.inl a.1 : Shown Δ)).congr (hid a.2) fun _ _ => rfl
  convert this using 1
  · funext v
    refine (congrArg _ (host_over (still_circuit pk.1.2 s t.st.values t.w1 v fun a w e => (h.tops a w e).1) C cap (fun y => call (R := W.R) y) W.hash pk hx
      (lifted (fun _ => ()) t.st))).trans ?_
    rw [Functor.map_map]; rfl
  · rw [passing, served_base _ _ _ _ _ _ _ hx, Functor.map_map]
    refine (congrArg _ (host_over (still_true G.slots pk.1.2 s t.st.values) C cap (fun y => call (R := W.R) y) W.hash pk hx
      (lifted (fun _ => ()) t.st))).trans ?_
    rw [Functor.map_map]; rfl

/-- The hidden values of a batch that is under way fit its openings. -/
theorem hid_fits (law : BatchLaw) (hG : G.Sound) (h : Inv pk.1.2 t) {b : ℕ} {z : Note Δ} (hz : t.d.note b = some z)
    (hb : ¬ t.d.gone b) {o : Opened} (ho : t.os b = some o) {v : Hid Δ} (hv : v ∈ t.hid.support) :
    ∃ ξ κ, v b = some (ξ, κ) ∧ openedBy (z.start (heldParts t.st.values z.r)) ξ = o := by
  have c : t.coord b = some (hiddenLaw z t.st.values o) := by simp [Late.coord, hb, hz, ho]
  have := redo_mem (γ := t.γ) (h.note b z hz).lt c hv
  rw [hiddenLaw, PMF.mem_support_bind_iff] at this
  obtain ⟨y, hy, e⟩ := this
  rw [PMF.mem_support_map_iff] at e
  obtain ⟨κ, -, e⟩ := e
  obtain ⟨o', a, m, -⟩ := (h.note b z hz).opened
  obtain rfl : o' = o := Option.some.inj (a.symm.trans ho)
  exact ⟨y.2, κ, e.symm, (after_fits law hG (z.start (heldParts t.st.values z.r)) m hy).1⟩
theorem upTo_diff (o : Opened) {has : Family → Prop} (h : has .nonce) : (o.upTo has).diff = o.diff := if_pos h
theorem tied_enter (law : BatchLaw) (hG : G.Sound) (h : Inv pk.1.2 t) {b : ℕ} {z : Note Δ} (hz : t.d.note b = some z)
    (hb : ¬ t.d.gone b) {F : Family} {y : Δ.Named} (new : ¬ (z.Has F ∨ (F = .round ∧ ¬ z.Has .nonce)))
    (tie : Δ.Tie z.r z.pieces F y (if F = .round then z.seen.diff else 0)) :
    Tied pk.1.2 g t (fun v => opening (circuits W Γ Δ C cap pk s) t.d (t.store v) { z with named := update z.named F (some y) })
      (opening (served W Γ Δ C cap pk s) t.d (t.os, t.st) { z with named := update z.named F (some y) }) := by
  have n := h.note b z hz
  obtain rfl := n.index
  obtain ⟨o, ho, m, seen, fit⟩ := n.opened
  let z' : Note Δ := { z with named := update z.named F (some y) }
  have more (F') (c : z.Has F') : z'.Has F' := by
    by_cases e : F' = F
    · subst e; simp [z', Note.Has]
    · simpa [z', Note.Has, update_of_ne e] using c
  have fit' : Fit z' o := by
    refine ⟨fun F' y' e => ?_, fun c => ?_⟩
    · by_cases e' : F' = F
      · subst e'; obtain rfl : y = y' := by simpa [z'] using e
        exact tie
      · exact fit.ties F' y' (by simpa [z', update_of_ne e'] using e)
    · have : z.Has .nonce := by
        by_cases e : F = .round
        · exact not_not.1 fun c => new (.inr ⟨e, c⟩)
        · exact (fit.round (by simpa [z', Note.Has, update_of_ne (Ne.symm e)] using c)).1
      exact ⟨more _ this, seen ▸ upTo_diff o this⟩
  let t' : Late Δ := { t with d := { t.d with note := update t.d.note z.b (some { z' with seen := o.upTo z'.Has }) } }
  have inv : Inv pk.1.2 t' := by
    refine ⟨h.reqs, fun i x e => ?_, fun i c => ?_, h.tops⟩
    · by_cases c : i = z.b
      · subst c
        obtain rfl : { z' with seen := o.upTo z'.Has } = x := by simpa [t'] using e
        refine ⟨n.A, n.index, n.req, n.carried, o, ho, m, rfl, fun F' y' e => ?_, fun c => ⟨(fit'.round c).1, ?_⟩⟩
        · have := fit'.ties F' y' e
          split_ifs at this ⊢ with c
          · subst c
            have r := fit'.round (e ▸ Option.some_ne_none _ : z'.named _ ≠ none)
            rwa [r.2, ← upTo_diff o r.1] at this
          · exact this
        · exact upTo_diff o (fit'.round c).1
      · have n := h.note i x (by simpa [t', update_of_ne c] using e)
        exact ⟨n.A, n.index, n.req, n.carried, n.opened⟩
    · have : i ≠ z.b := fun e => hb (e ▸ c)
      simpa [t', update_of_ne this] using h.gone i c
  have hid : t'.hid = t.hid := redo_congr _ fun i _ => by
    by_cases c : i = z.b
    · subst c; simp only [Late.coord, t', update_self, hz]; rfl
    · simp only [Late.coord, t', update_of_ne c]
  have := (tied_pure (g := g) inv (.inr (o.upTo z'.Has) : Shown Δ)).congr hid
    (p := fun v => opening (circuits W Γ Δ C cap pk s) t.d (t.store v) z') fun v hv => by
      obtain ⟨ξ, κ, a, e⟩ := hid_fits law hG h hz hb ho hv
      have : ((circuits W Γ Δ C cap pk s).opened z' (t.store v)).upTo z'.Has = o.upTo z'.Has := by
        show ((v z.b).elim _ _ : Opened).upTo _ = _
        rw [a, Option.elim_some, ← e]
        exact upTo_eq hG (run_true hG fit' κ e)
      rw [opening, this]; rfl
  convert this using 1
  have : (served W Γ Δ C cap pk s).opened z' (t.os, t.st) = o := by
    show (t.os z.b).getD _ = _
    rw [ho]; rfl
  rw [opening, this]
end ExactSeeds.Proof.Batch
