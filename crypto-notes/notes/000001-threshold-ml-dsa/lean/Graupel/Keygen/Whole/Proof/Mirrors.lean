import Graupel.Keygen.Whole.Proof.Mirrors.Step
/-! # Key generation: the run on stand-ins mirrors the real run while the returned coins are true -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Common.Threshold _root_.Graupel.Keygen.Whole.Order
open Graupel.Release (Entry)
open Tamper (away)
attribute [local irreducible] rowsUnderSk rowsUnderOk places group
namespace Mirror
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {P : Public}

variable (C loads P) in
/-- The order of a run, with a table that holds the drawn answers. -/
def Kept (w : Held) (u : Stage T N F × Answers) : Prop :=
  Orderly T N C loads (u.1.2.1.holding N C u.1.1 w) u.2 ∧ (u.1.1 = none → ∀ j, u.1.2.1.round j = 21) ∧ Grows P.planted u.2
section
variable {w : Held} {lift : Party → RQ} {x : Call T N F ⊕ Names} {u : Stage T N F × Answers}
theorem kept_step (hO : Orders) (fit : Fit T N C) (h : Kept C loads P w u) :
    ∀ r ∈ (under (ro dist) (fixed T N C loads F w lift) x u).support, Kept C loads P w r.2 := fun r hr =>
  have ⟨a, b, c⟩ := (hO T N C loads E F fit).2.1 w lift x u h.1 h.2.1 r hr
  ⟨a, b, h.2.2.trans c⟩
theorem doomed_stays (h : Kept C loads P w u) (d : Doomed N C P u.1.2.1) :
    ∀ r ∈ (under (ro dist) (fixed T N C loads F w lift) x u).support, Doomed N C P r.2.1.2.1 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have m := (moved hy).1
  show Doomed N C P y.1.2.2.1
  generalize y.1.2.1 = n, y.1.2.2.1 = s at m ⊢
  cases m with
  | still => exact d
  | named σ e =>
    obtain ⟨j, hj, d | d⟩ := d
    · exact ⟨j, hj, .inl d⟩
    · have := h.2.1 e j; omega
  | step i x y hi e => exact doomed_step h.1 e d
end

variable (C P) (R : Others) (L L' : Lead) in
/-- One state under two leads. -/
def Twin (u u' : Stage T N F × Answers) : Prop :=
  ∃ n s g t, Sounds P s ∧ u = ((n, wear N C R L s, g), t) ∧ u' = ((n, wear N C R L' s, g), t)
variable {ω : Fin 4 → Coin} {R : Others} {L L' : Lead} {ok : Coefficients}
theorem twin {β : Type} (b : β) (n) {s : Run} (h : Sounds P s) (g : Config (scheme F T N) × List Entry) (t : Answers) :
    (fun r r' : (β × Stage T N F) × Answers => Doomed N C P r.1.2.2.1 ∨ r.1.1 = r'.1.1 ∧ Twin C P R L L' (r.1.2, r.2) (r'.1.2, r'.2))
      ((b, n, wear N C R L s, g), t) ((b, n, wear N C R L' s, g), t) := .inr ⟨rfl, n, s, g, t, h, rfl, rfl⟩
theorem move_eq {w lift} (m : Move (scheme F T N)) (n) (s : Run) (g l) :
    fixed T N C loads F w lift (.inl (.inl m)) (n, wear N C R L s, g, l) = if Open T N F s m then
      (fun r => (r.1, n, wear N C R L s, r.2, entries T N F g m r.1 ++ l)) <$> onOracle ((model F T N).answer m g)
    else pure (Tamper.refusal F T N m, n, wear N C R L s, g, l) := by
  have e : Open T N F (wear N C R L s) m ↔ Open T N F s m := by cases m <;> rfl
  rw [fixed_move]
  simp only [host, e]
  split_ifs
  exacts [Law.map_bind .., rfl]
theorem stream_eq {w lift} (z : Stream) (u) :
    fixed T N C loads F w lift (.inl (.inr (.inl z))) u = (·, u) <$> call (Sum.inr z) := rfl
theorem last_mean (f : Forgery types) (u : Run × Config (scheme F T N) × List Entry) (s : Run) (t : Answers)
    (φ : (Prop × Run) × Answers → ENNReal) :
    mean (lawWith (ro dist) (do pure (← (host T N C loads F).last f u, s) : Code (Prop × Run)) t) φ =
      mean (lawWith (ro dist) (onOracle (Graupel.Release.goal F T N u.2.2 f u.2.1)) t)
        fun y => φ ((u.1.stored.isSome ∧ y.1, s), y.2) :=
  (mean_lawWith_seq ..).trans ((mean_lawWith_map ..).trans (congrArg _ (funext fun _ => mean_pure ..)))
variable (hF : SameForms) (hU : SameUploads) (hD : Deals) (fit : Fit T N C) (hS : Same P L L')
  (hk : ∀ k, L.value (.ok k) = L'.value (.ok k) + ok k)
include hF hU hD fit hS hk
theorem answer_twin (x : Call T N F ⊕ Names) {u u' : Stage T N F × Answers} (h : Kept C loads P (L.whole ω R) u)
    (e : Twin C P R L L' u u') :
    Coupled (fun r r' => Doomed N C P r.2.1.2.1 ∨ r.1 = r'.1 ∧ Twin C P R L L' r.2 r'.2) 1 0
      (under (ro dist) (fixed T N C loads F (L.whole ω R) 0) x u)
      (under (ro dist) (fixed T N C loads F (L'.whole ω R) fun i => away C i • ringElement ok) x u') := by
  obtain ⟨n, s, ⟨g, l⟩, t, hs, rfl, rfl⟩ := e
  refine Coupled.map ?_
  dsimp only
  rcases x with (m | z | ⟨i, x⟩) | σ
  · rw [move_eq, move_eq]
    split_ifs
    · rw [lawWith_map, lawWith_map]; exact map_same _ fun y _ => twin _ n hs _ _
    · exact Coupled.pure (twin _ n hs _ _)
  · rw [stream_eq, stream_eq, lawWith_map, lawWith_map]
    exact map_same _ fun y _ => twin _ n hs _ _
  · rw [fixed_step, fixed_step]
    split_ifs with hi
    · rw [lawWith_map, lawWith_map]
      refine Coupled.map ((step_alike hF hU hD fit hS hk x h.1 h.2.2 hs hi).mono ?_ le_rfl le_rfl)
      rintro ⟨⟨o, r⟩, t⟩ ⟨⟨o', r'⟩, t'⟩ (d | ⟨e1, e2, s', hs', e3, e4⟩)
      · exact .inl d
      dsimp only at e1 e2 e3 e4
      subst e1 e2 e3 e4
      rcases o' with _ | m | p
      · exact twin none n (s := { s' with held := 0 }) hs' (g, l) t
      · exact twin (some m) n (s := { s' with held := 0 }) hs' (g, l) t
      · simp only [raised, Option.map_some, Sum.map_inr, Option.bind_some, Sum.getRight?_inr, Sum.getLeft?_inr, Option.elim_some,
          Pi.zero_apply, add_zero]
        exact .inr ⟨trivial, n, { s' with held := 0 }, _, t, hs', rfl, rfl⟩
    · exact Coupled.pure (twin _ n hs _ _)
  · rw [fixed_name, fixed_name]
    cases n with
    | none => exact Coupled.pure (twin _ _ (s := { s with round := fun _ => 22 }) hs _ _)
    | some _ => exact Coupled.pure (twin _ _ hs _ _)
theorem leads (hO : Orders) (A : Adversary T N C loads F) (G : View → Prop) :
    mean (outcome T N C loads F A P.planted L ω R 0) (fun r => ind (r.1 ∧ (r.2.at N C 31).coin = P.coin ∧ G (r.2.at N C 31))) ≤
      mean (outcome T N C loads F A P.planted L' ω R fun i => away C i • ringElement ok) fun r => ind (r.1 ∧ G (r.2.at N C 31)) := by
  have c := run (Lost := fun u => Kept C loads P (L.whole ω R) u ∧ Doomed N C P u.1.2.1)
    (Rel := fun u u' => Kept C loads P (L.whole ω R) u ∧ Twin C P R L L' u u')
    (h := under (ro dist) (fixed T N C loads F (L.whole ω R) 0))
    (h' := under (ro dist) (fixed T N C loads F (L'.whole ω R) fun i => away C i • ringElement ok))
    (fun x u h r hr => ⟨kept_step hO fit h.1 r hr, doomed_stays h.1 h.2 r hr⟩)
    (fun x u u' h => (with_left (answer_twin hF hU hD fit hS hk x h.1 h.2) (kept_step hO fit h.1)).mono
      (fun _ _ h => h.2.imp (fun d => ⟨h.1, d⟩) fun d => ⟨d.1, h.1, d.2⟩) le_rfl le_rfl) (A ())
    (s := ((none, L.start N C R, firstConfig T N C F, []), P.planted))
    (t := ((none, L'.start N C R, firstConfig T N C F, []), P.planted))
    ⟨⟨(hO T N C loads E F fit).1 L R _ _, fun _ _ => rfl, .refl _⟩,
      none, ⟨R.draws, 0, R.keys, 0, fun _ => 21, fun _ _ => none, 0, 0, 0, none⟩, _, _, fun _ _ _ e => (nomatch e), rfl, rfl⟩
  unfold outcome program
  rw [mean_map, mean_map, mean_lawWith_seq, mean_lawWith_seq]
  refine ((mean_lawWith_serve ..).trans_le ?_).trans_eq (mean_lawWith_serve ..).symm
  refine (c _ _ (fun _ => mean_le_one _ fun _ => ind_le_one _) fun r r' h => ?_).trans_eq (by rw [one_mul, add_zero])
  refine ((last_mean ..).trans_le ?_).trans_eq (last_mean ..).symm
  obtain ⟨k, d⟩ | ⟨e, -, n, s, g, t, -, e1, e2⟩ := h
  · refine (mean_le _ fun y _ => (ind_neg fun h => ?_).le).trans zero_le
    exact doomed_coin k.1 ((hO T N C loads E F fit).2.2.2 _ _ k.1 h.1.1) d h.2.1
  · obtain ⟨a, u⟩ := r; obtain ⟨a', u'⟩ := r'
    dsimp only at e e1 e2
    subst e e1 e2
    exact mean_mono _ fun y _ => ind_mono fun h => ⟨h.1, h.2.2⟩
end Mirror

theorem mirrors : Orders → StandsIn → SameForms → SameUploads → Deals → Mirrors :=
  fun hO hI hF hU hD _ _ _ _ _ _ A P κ f _ G fit bit =>
    Mirror.leads hF hU hD fit (hI P κ f bit) (fun _ => (zero_add _).symm) hO A G
end Graupel.Keygen.Whole
