import Sylvanite.Proof.Math.Uc.RefuseRare2Fp
import Sylvanite.Proof.Math.Oracle.Hidden
/-! The fresh inputs are independent of everything else, so the environment does not meet them. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open ENNReal
namespace Sylvanite.Final.Uc
open Model Sylvanite.Comp Privacy
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F]
  [Fintype A] [Nonempty A] [Fintype O] [Nonempty O] (bytes : O → Bytes)

/-- A fresh input for each key and tag in the list. -/
noncomputable def fill : List (ℕ × Bytes) → PMF (List Triple)
  | [] => PMF.pure []
  | a :: l => (PMF.uniformOfFintype O).bind fun y => (fill l).map ((a.1, a.2, bytes y) :: ·)

theorem fill_append (l l' : List (ℕ × Bytes)) :
    fill bytes (l ++ l') = (fill bytes l).bind fun a => (fill bytes l').map (a ++ ·) := by
  induction l with
  | nil => simp [fill]; exact (PMF.map_id _).symm
  | cons a l ih => simp [fill, ih, PMF.map_bind, PMF.map_comp, Function.comp_def]

theorem fill_draw (i : ℕ) (t : Bytes) (n : ℕ) : fill bytes (List.replicate n (i, t)) =
    (draw O n).map fun ys => (ys.map bytes).map (i, t, ·) := by
  induction n with
  | zero => simp [fill, draw, PMF.pure_map]
  | succ n ih => simp [List.replicate_succ, fill, draw, ih, PMF.map_bind, PMF.map_comp, Function.comp_def]

theorem draw_length (n : ℕ) : ∀ ys ∈ (draw O n).support, ys.length = n := by
  induction n with
  | zero => simp [draw]
  | succ n ih => simpa [draw] using fun _ _ _ h e => e ▸ congrArg (· + 1) (ih _ h)

theorem redraw {γ : Type} (i : ℕ) (t : Bytes) (n : ℕ) (b : Bool) (f : List Triple → γ) :
    ((draw O n).bind fun a => PMF.pure (f (if b then a.map fun y => (i, t, bytes y) else []))) =
    (draw O n).bind fun a => (fill bytes ((if b then a.map fun y => (i, t, bytes y) else []).map
      fun p => (p.1, p.2.1))).map f := by
  cases b
  · simp [fill, PMF.pure_map]
  rw [bind_congr_support (g := fun _ => (fill bytes (List.replicate n (i, t))).map f) (draw O n)
    (f := fun a => (fill bytes _).map f) fun a ha => by
      congr 2; simp [List.eq_replicate_iff, draw_length _ a ha], PMF.bind_const, fill_draw, PMF.map_comp]
  simp [PMF.map, Function.comp_def]

theorem fill_touch (hb : Function.Injective bytes) (l : List (ℕ × Bytes)) (K : List Triple) :
    Pr (fill bytes l) (fun N => ¬ N.Nodup ∨ ∃ p ∈ N, p ∈ K) ≤
      (l.length * (l.length + K.length) : ℕ) * (Fintype.card O : ℝ≥0∞)⁻¹ := by
  classical
  induction l generalizing K with
  | nil => exact (pr_eq_zero (by simp [fill])).le.trans zero_le
  | cons a l ih =>
    rw [fill, pr_bind_ex]
    refine (ex_le_add _ (g := fun y => if (a.1, a.2, bytes y) ∈ K then 1 else 0)
      (c := (l.length * (l.length + (K.length + 1)) : ℕ) * (Fintype.card O : ℝ≥0∞)⁻¹)
      fun y _ => ?_).trans ?_
    · split_ifs with e
      · exact (Pr_le_one _ _).trans le_self_add
      · rw [zero_add, Pr_map]
        refine (Pr_mono _ fun N _ hN => ?_).trans (ih ((a.1, a.2, bytes y) :: K))
        simp only [List.nodup_cons, List.mem_cons] at hN ⊢
        rcases hN with hN | ⟨p, rfl | hp, hK⟩
        · by_cases m : (a.1, a.2, bytes y) ∈ N
          · exact .inr ⟨_, m, .inl rfl⟩
          · exact .inl fun d => hN ⟨m, d⟩
        · exact absurd hK e
        · exact .inr ⟨p, hp, .inr hK⟩
    · have : Pr (PMF.uniformOfFintype O) (fun y => (a.1, a.2, bytes y) ∈ K) ≤
          K.length * (Fintype.card O : ℝ≥0∞)⁻¹ := by
        refine le_trans (Pr_mono _ fun y _ hy => ⟨_, hy, rfl⟩)
          (Pr_exists_list_le _ (fun p y => p = (a.1, a.2, bytes y)) K fun p _ => ?_)
        exact Hidden.pr_unif_unique fun y y' e e' => hb (by simpa using e.symm.trans e')
      rw [pr_eq_ex] at this
      refine (add_le_add ((ex_congr _ fun y _ => by split_ifs <;> rfl).le.trans this) le_rfl).trans ?_
      rw [← add_mul, ← Nat.cast_add]
      gcongr
      simp only [List.length_cons]; nlinarith

/-- A handler whose fresh inputs `nn` do not act on the rest `er` of the state. -/
theorem late {X σ τ β : Type} {RX : X → Type} (h : ∀ q, σ → PMF (RX q × σ))
    (h₀ : ∀ q, τ → PMF (RX q × τ × List (ℕ × Bytes))) (er : σ → τ) (nn : σ → List Triple)
    (step : ∀ q s, (h q s).map (fun o => (o.1, er o.2, nn o.2)) =
      (h₀ q (er s)).bind fun o => (fill bytes o.2.2).map fun l => (o.1, o.2.1, l ++ nn s))
    (c : Comp X RX β) (s : σ) (hs : nn s = []) :
    (c.run h s).map (fun o => (o.1, nn o.2)) =
      (c.run (fun q (t : τ × List (ℕ × Bytes)) => (h₀ q t.1).map fun o => (o.1, o.2.1, o.2.2 ++ t.2))
        (er s, [])).bind fun o => (fill bytes o.2.2).map (o.1, ·) := by
  have a := run_map_state' (h := h) (h' := fun q (t : τ × List Triple) => (h₀ q t.1).bind fun o =>
    (fill bytes o.2.2).map fun l => (o.1, o.2.1, l ++ t.2)) (fun s => (er s, nn s)) step c s
  have b := run_kernel
    (h := fun q (t : τ × List (ℕ × Bytes)) => (h₀ q t.1).map fun o => (o.1, o.2.1, o.2.2 ++ t.2))
    (h' := fun q (t : τ × List Triple) => (h₀ q t.1).bind fun o =>
      (fill bytes o.2.2).map fun l => (o.1, o.2.1, l ++ t.2))
    (fun t => (fill bytes t.2).map (t.1, ·)) (fun _ => True) (by simp) (fun q t _ => by
      simp only [PMF.bind_map, Function.comp_def, fill_append, PMF.map_bind, PMF.map_comp]
      rw [PMF.bind_comm (fill bytes t.2)]
      congr 1; funext o
      exact PMF.bind_comm ..) c (er s, []) trivial
  simp only [fill, PMF.pure_map, PMF.pure_bind] at b
  rw [hs, ← b] at a
  have := congrArg (PMF.map fun o => (o.1, o.2.2)) a
  simpa [PMF.map_comp, PMF.map_bind, Function.comp_def] using this

variable {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} (U : Aux P)

def GSession.erase (e : GSession C) : GSession C := { e with inputs := if e.own.isSome then [] else e.inputs }

def Ghost.erase (g : Ghost C F) : Ghost C F :=
  { g with sessions := g.sessions.map (·.map GSession.erase), nonces := [], tested := [] }

theorem erase_erase (e : GSession C) : e.erase.erase = e.erase := by
  obtain ⟨_, _, _, _ | _, _⟩ := e <;> rfl

def Op.starts : ((Rom Q A).E ⊕ Q) ⊕ Op Q F → ℕ | .inr (.start ..) => 1 | _ => 0

noncomputable def blind (H : Q → A) (q : ((Rom Q A).E ⊕ Q) ⊕ Op Q F) (t : Ghost C F × Tab Q O F) :=
  ((gi U bytes q ({ t.1 with nonces := [] }, t.2)).eval H).map fun o =>
    (o.1, (o.2.1.erase, o.2.2), o.2.1.nonces.map fun p => (p.1, p.2.1))

theorem gi_late (H : Q → A) (q) (s : Ghost C F × Tab Q O F) :
    ((gi U bytes q s).eval H).map (fun o => (o.1, (o.2.1.erase, o.2.2), o.2.1.nonces)) =
      (blind bytes U H q (s.1.erase, s.2)).bind fun o =>
        (fill bytes o.2.2).map fun l => (o.1, o.2.1, l ++ s.1.nonces) := by
  obtain ⟨g, t⟩ := s
  have ee : (Option.map (GSession.erase (C := C)) ∘ Option.map GSession.erase) = Option.map GSession.erase := by
    funext e; cases e <;> simp [erase_erase]
  have bp : ∀ {α β : Type} (p : PMF α) (f : α → β), (p.bind fun a => PMF.pure (f a)) = p.map f :=
    fun _ _ => rfl
  rcases q with (e | q) | q
  · exact e.elim
  · simp [blind, gi, ghostStep, Ghost.erase, fill, PMF.pure_map, ee]
  cases q with
  | start i pk k tg lens =>
    simp only [blind, gi, ghostStep, ghost, Ghost.erase]
    rcases g.clients.keys[k]?.join with _ | ck <;> by_cases ok : U.okLens lens <;>
      simp [blind, gi, ghostStep, ghost, Ghost.erase, fill, PMF.pure_map, ee, PMF.map_comp, Function.comp_def, bp, PMF.map_bind, ok]
    simp only [GSession.erase, Option.isSome_some, if_true]
    refine (PMF.bind_comm ..).trans (Eq.trans ?_ (PMF.bind_comm ..))
    congr 1; funext x
    exact redraw bytes i tg _ x.2.isSome fun l => (_, _, l ++ g.nonces)
  | cli q =>
    cases q with
    | load l => simp [blind, gi, ghostStep, ghost, Ghost.erase, fill, PMF.pure_map, ee, PMF.map_comp, Function.comp_def, bp]
    | start k tg xs =>
      simp only [blind, gi, ghostStep, ghost, Ghost.erase]
      rcases g.clients.keys[k]?.join with _ | ck <;> simp [blind, gi, ghostStep, ghost, Ghost.erase, fill, PMF.pure_map, ee, PMF.map_comp, Function.comp_def, bp, PMF.map_bind]
    | finish j r =>
      simp only [blind, gi, ghostStep, ghost, Ghost.erase, List.getElem?_map]
      rcases g.sessions[j]? with _ | _ | e <;> simp [blind, gi, ghostStep, ghost, Ghost.erase, fill, PMF.pure_map, ee, PMF.map_comp, Function.comp_def, bp, PMF.map_bind]
      congr 1; funext a
      obtain ⟨ck, tg, xs, own, st⟩ := e
      rcases a with ⟨⟨l, _ | d⟩, st⟩ <;> cases own <;>
        simp [blind, gi, ghostStep, ghost, Ghost.erase, fill, PMF.pure_map, ee, PMF.map_comp, Function.comp_def, bp, PMF.map_bind, GSession.erase, List.map_set]
  | finish j r =>
    simp only [blind, gi, ghostStep, ghost, Ghost.erase, List.getElem?_map]
    rcases g.sessions[j]? with _ | _ | e <;> simp [blind, gi, ghostStep, ghost, Ghost.erase, fill, PMF.pure_map, ee, PMF.map_comp, Function.comp_def, bp, PMF.map_bind]
    obtain ⟨ck, tg, xs, _ | own, st⟩ := e <;> rfl
  | _ => simp [blind, gi, ghostStep, ghost, Ghost.erase, fill, PMF.pure_map, ee, PMF.map_comp, Function.comp_def, bp, PMF.map_bind]

theorem gi_nonces (H : Q → A) (q) (s : Ghost C F × Tab Q O F) : ∀ o ∈ ((gi U bytes q s).eval H).support,
    o.2.1.nonces.length ≤ s.1.nonces.length + S.nOut * Op.starts q := by
  by_cases hq : ∃ i pk k t l, q = .inr (.start i pk k t l)
  · obtain ⟨i, pk, k, t, l, rfl⟩ := hq
    simp only [gi, ghostStep, ghost, Op.starts]
    rcases s.1.clients.keys[k]?.join with _ | ck <;> by_cases ok : U.okLens l <;> simp [ok]
    rotate_left
    · intro _ _ _ _ _ _ _ _ _ e _; subst e; exact le_self_add
    intro _ _ _ _ a ha _ _ _ _ _ e _
    subst e
    have := draw_length _ a ha
    simp only [List.length_append]; split <;> simp <;> omega
  have : Leaves (fun o => o.2.1.nonces = s.1.nonces) (gi U bytes q s) := by
    refine Leaves.map' (q := fun o => o.1.2.nonces = s.1.nonces) ?_ fun _ e => e
    refine Leaves.of_sim (p := fun o : _ × Ghost C F => o.2.nonces = s.1.nonces) (Leaves.of_subst ?_ _) _ _
    rcases q with (e | q) | q
    · exact e.elim
    · exact .map _ fun _ => rfl
    rcases q with q | (l | ⟨j, t, xs⟩ | ⟨j, r⟩) | ⟨i, pk, j, t, l⟩ | ⟨j, r⟩ | ⟨p, r, v⟩ | ⟨p, d, n⟩ | ⟨q, n⟩ <;>
      simp only [ghostStep, ghost]
    · exact .map _ fun _ => rfl
    · exact .map _ fun _ => rfl
    · split
      exacts [.pure rfl, .map _ fun _ => rfl]
    · split
      · exact .pure rfl
      · refine Leaves.of_subst (.bind _ fun o => ?_) _
        split
        exacts [.bind _ fun _ => .pure rfl, .pure rfl]
    · exact absurd ⟨_, _, _, _, _, rfl⟩ hq
    · split
      exacts [.pure rfl, .map _ fun _ => rfl]
    · exact .map _ fun _ => rfl
    · exact .bind _ fun _ => .map _ fun _ => rfl
    · exact .map _ fun _ => rfl
  intro o ho
  have e := this.run (fun q (u : Unit) => PMF.pure (H q, u)) () (o, ()) (by
    rw [eval_eq_run]; exact (PMF.mem_support_map_iff ..).2 ⟨o, ho, rfl⟩)
  exact (congrArg List.length e).le.trans le_self_add

theorem spend_leaves {X β : Type} {RX : X → Type} {w : X → ℕ} {c : Comp X RX β} {Φ n}
    (h : Spend w c Φ n) : Leaves (fun a => ∃ k ≤ n, Φ a k) c := by
  induction c generalizing n with
  | pure a => exact .pure ⟨n, le_rfl, h⟩
  | query q k ih =>
    exact .query fun r => by
      simpa using (ih r (h.2 r)).map' (k := id) fun _ ⟨k, a, b⟩ => ⟨k, a.trans (Nat.sub_le ..), b⟩
  | sample p k ih => exact .sample fun b => ih b (h b)

variable {U bytes} {free : Q → Prop} {cKey cLoad cBlind cEval cFin cVal cExt : ℕ}

theorem touch_le (h : Setting U bytes free cKey cLoad cBlind cEval cFin cVal cExt) {lim m α}
    {Z : Env (Rom Q A) free Leak α} {qH u qU qE qV qL qS qF : ℕ} (hZ : Bound Z qH u qU qE qV qL qS qF) :
    Pr (audited U bytes lim qH m Z) (fun x => Touch x.1.1 x.1.2.nonces) ≤
      (qS * S.nOut * (qS * S.nOut + qH) : ℕ) / (Fintype.card O : ℝ≥0∞) := by
  have z : OpBound P (fun _ => 0) 0 0 0 0 0 0 0 0 0 0 := by
    constructor <;> intros <;> first | exact cost_pub (Cost.zero _) | simp
  have a : OpBound P Op.starts 0 0 0 0 0 0 1 0 0 0 := by
    constructor <;> intros <;> first | exact cost_pub (Cost.zero _) | simp [Op.starts]
  have kn := spend_leaves (z.spend (bytes := bytes) (lim := lim) (m := m) hZ 1)
  have st := ((a.cost (bytes := bytes) (lim := lim) (m := m) hZ).mono
    (m := qS) (by simp [tBooks])).smul S.nOut
  rw [← Pr_map (E := fun x : Books F × Ghost C F => Touch x.1 x.2.nonces) (f := Prod.fst), audited_fst]
  refine rom_le_const fun H => ?_
  have l := late bytes (fun q s => (gi U bytes q s).eval H) (blind bytes U H)
    (fun s => (s.1.erase, s.2)) (·.1.nonces) (gi_late bytes U H) (books P bytes lim qH m Z) ({}, []) rfl
  rw [inside_eq, eval_map, eval_sim, Pr_map]
  refine (Pr_map _ (fun o : Books F × Ghost C F × Tab Q O F => (o.1, o.2.1.nonces))
    fun x => Touch x.1 x.2).ge.trans ?_
  rw [l]
  refine Pr_bind_le _ _ _ fun o ho => ?_
  obtain ⟨k, k1, k2⟩ := kn.run _ _ o ho
  have n := Cost.run_measure (fun t : _ × List (ℕ × Bytes) => t.2.length) (fun q t o ho => by
    obtain ⟨o', h', rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    obtain ⟨o, h'', rfl⟩ := (PMF.mem_support_map_iff ..).1 h'
    have := gi_nonces bytes U H q _ o h''
    simp only [List.length_append, List.length_map, List.length_nil] at this ⊢; omega) st _ o ho
  rw [Pr_map, div_eq_mul_inv]
  refine le_trans (fill_touch bytes h.static.bytes_inj o.2.2 (o.1.known.map Prod.fst)) ?_
  simp only [tBooks, List.length_nil, List.length_map] at k1 n ⊢
  rw [mul_comm qS]
  gcongr <;> omega

end Sylvanite.Final.Uc
