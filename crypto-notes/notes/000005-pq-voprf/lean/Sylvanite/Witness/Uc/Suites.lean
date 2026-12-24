import Sylvanite.Witness.Uc
import Sylvanite.Witness.Uc.Hide
import Sylvanite.Witness.LiveSuites
import Sylvanite.Spec.Claims.Rom
import Sylvanite.Spec.Uc.Sealed
/-!
Three weakened schemes at the suites: `leaky` and `keyless` of Witness/Uc.lean, and a client that accepts an altered
response. Under a key that the server has made the honest calls succeed, so no simulator brings the weakened suite close
to the functionality. In the unchanged suite, a session behind the filter on responses gives its value.
-/
open ENNReal
namespace Sylvanite.Final.Uc.Witness
open Model Privacy Sylvanite.Witness.Live
open Sylvanite.Witness (Always)
open Sylvanite.Comp hiding pure
variable {Q O : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R} {free : Q → Prop}

/-- KeyGen, Validate and Blind succeed. -/
noncomputable def begins (t : Bytes) (xs : List Bytes) : Comp Q R Bool :=
  keyed S fun sk pk => (·.2.isSome) <$> S.request sk pk t xs

theorem begins_le (H t xs) : Pr ((begins S t xs).eval H) (· = false) ≤ Pr ((once S t xs).eval H) (· = false) := by
  refine le_trans (keyed_le (l := [()]) (g := fun _ sk pk => S.checked sk pk t xs) (by simp) fun sk pk _ => ?_)
    (by simp [once_keyed])
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Scheme.checked, Scheme.session,
    bind_assoc, eval_bind, eval_map, Pr_map, pr_bind_ex]
  rw [pr_eq_ex]
  refine ex_mono _ ?_
  rintro ⟨_, _ | _⟩ -
  · simp [ex_pure]
  · simp

theorem madeKey_le (H t xs) : Pr ((madeKey S).eval H) (· = false) ≤ Pr ((begins S t xs).eval H) (· = false) := by
  simp only [madeKey, begins, keyed, eval_bind, eval_map, eval_coin, Pr_map, pr_bind_ex]
  refine ex_mono _ fun s _ => ?_
  rw [pr_eq_ex]
  refine ex_mono _ ?_
  rintro ⟨_, _ | _⟩ -
  · simp
  · simp

/-- A session on `ys` or `xs` under a new key; does its request begin with `ys`? -/
def lookKey (t : Bytes) (ys xs : List Bytes) : M.Adv (Hide free) (Hide.Ans R Leak) Bool := do
  let some k := (← call (RG := Hide.Ans R Leak) (.pass (.key none) trivial)).2 | pure false
  let _ ← call (RG := Hide.Ans R Leak) (.pass (.cli (.load (.full k.1 (some k.2)))) trivial)
  let r ← call (RG := Hide.Ans R Leak) (.start 0 t ys xs)
  pure (r.2.any (ys.flatten <+: ·))

theorem lookKey_run (lim b t) {ys xs} (h : SameLengths ys xs) :
    real (leaky S) lim (hidden b (lookKey (M := M) (free := free) t ys xs)) = M.run (hon (keyed S fun sk pk =>
      (·.2.any fun r => ys.flatten <+: (bif b then xs else ys).flatten ++ r.1) <$> S.request sk pk t (bif b then xs else ys))) := by
  simp only [real, hidden, lookKey, keyed, wrap_bind, wrap_call, hide, serve_bind, serve_map, serve_call, parties,
    Scheme.servers, Scheme.newSeed, hon_map, hon_bind, map_bind, bind_map_left, bind_assoc, hon_coin]
  congr 2; funext s; congr 1; funext ⟨l, k⟩
  rcases k with _ | ⟨sk, pk⟩
  · rfl
  simp only [pure_def, hon_pure, pure_bind', Option.map_some, wrap_bind, wrap_call, hide, serve_bind, serve_map, serve_call,
    parties, Scheme.clients, Scheme.request, hon_map, hon_bind, map_bind, bind_map_left, bind_assoc, h, not_true, if_false]
  congr 1; funext ⟨l, k⟩
  rcases k with _ | ck
  · rfl
  simp only [hon_pure, pure_bind', List.nil_append, List.getElem?_cons_zero, hon_map, hon_bind, map_bind, bind_map_left,
    bind_assoc, Functor.map_map]
  rw [map_def]; congr 1; funext ⟨_, o⟩; cases o <;> rfl

theorem leaky_key_fails {W : World Q R O} {ok} (hW : W.M.Pointwise ok) (X : Simulator M W Leak) (v lim t) {ys xs}
    (h : SameLengths ys xs) (hne : xs.flatten ≠ ys.flatten) : M.run (hon (begins S t ys)) true ≤
      ucAdv (leaky S) X v lim (hidden false (lookKey (free := free) t ys xs)) +
      ucAdv (leaky S) X v lim (hidden true (lookKey (free := free) t ys xs)) := by
  refine le_trans ?_ (real_hide (leaky S) X hW _)
  have e : ∀ r, ¬ ys.flatten <+: xs.flatten ++ r := fun r ⟨u, hu⟩ =>
    hne (List.append_inj_left hu (by simp only [List.length_flatten]; rw [h])).symm
  have z : real (leaky S) lim (hidden true (lookKey (M := M) (free := free) t ys xs)) true = 0 := by
    rw [lookKey_run S lim true t h, ← pr_true_eq]
    have : Always (· = false) (hon (keyed S fun sk pk => (·.2.any fun r => ys.flatten <+: xs.flatten ++ r.1) <$>
        S.request sk pk t xs) : M.Prog Bool) := by
      have any := fun {α} (c : Comp Q R α) => Always.of_forall (P := fun _ => True) (fun _ => trivial) c
      refine Always.subst ((any _).bind fun _ _ => (any _).bind ?_) _
      rintro ⟨_, _ | _⟩ -
      exacts [rfl, (any _).map fun o _ => by cases o.2 <;> simp [e]]
    refine pr_eq_zero fun b hb => ?_
    simp only [run_def, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hb
    obtain ⟨s, -, o, ho, rfl⟩ := hb
    simp [this.run _ s o ho]
  refine le_trans (le_of_eq ?_) le_sup_left
  rw [z, tsub_zero, lookKey_run S lim false t h, begins]
  congr 5; funext sk pk; congr 1; funext ⟨_, o⟩; cases o <;> simp

/-! ### A client that accepts an altered response -/

/-- A response gets a first byte 0. With another first byte the client still accepts, and puts 0 before each output. -/
abbrev lenient : Scheme Q R Leak :=
  { S with
    blindEval := fun k t r => Prod.map id (Option.map (0 :: ·)) <$> S.blindEval k t r
    finalize := fun st r => (fun o => ((o.1.1, o.1.2.map (·.map fun y => if r.head? = some 0 then y else 0 :: y)), o.2)) <$>
      S.finalize st r.tail }

/-- The server's answer is delivered with its first byte changed, and the server evaluates directly. -/
def alter (t x : Bytes) (xs : List Bytes) : Env M free Leak Unit := do
  let some k := (← ask (.key none)).2 | pure ()
  let _ ← ask (.cli (.load (.full k.1 (some k.2))))
  let some r := (← ask (.cli (.start 0 t (x :: xs)))).2 | pure ()
  let some a := (← ask (.eval 0 t r)).2 | pure ()
  let _ ← ask (.cli (.finish 0 (1 :: a.tail)))
  let _ ← ask (.value 0 t x)
  pure ()

/-- A session gives the value of a direct evaluation. -/
noncomputable def agrees (t x : Bytes) (xs : List Bytes) : Comp Q R Bool := keyed S fun sk pk => do
  let o := (← S.session sk pk t (x :: xs)).2.2.2.bind List.head?
  (fun y => decide (o.isSome ∧ o = y.2)) <$> S.evaluate sk t x

theorem lenient_real (hr : ∀ pk r, Always (fun o => ∀ k ∈ o.2, S.cref k = r) (S.validate pk (some r))) {lim : ℕ∞}
    (hl : lim ≠ 0) (t x xs) : M.run (hon (agrees S t x xs)) true ≤ Pr (real (lenient S) lim
      (notes (lenient S) true lim (alter (M := M) (free := free) t x xs))) (·.wrong = true) := by
  have hl' : ¬ lim ≤ ((0 : ℕ) : ℕ∞) := by simpa using hl
  rw [← pr_true_eq]
  refine Lift.pr_le (ε := 0) (Φ := fun a b => a = true → b.wrong = true) (run_lift_of fun u => ?_)
    (fun _ _ h e => h e) |>.trans_eq (add_zero _)
  simp only [notes, alter, ask, agrees, keyed, wrap_bind, wrap_call, serve_bind, serve_map, serve_call, parties,
    Scheme.servers, Scheme.newSeed, hon_map, hon_bind, hon_coin, map_bind, bind_map_left, bind_assoc, run_bind]
  refine Lift.bind_same _ fun ⟨s, u⟩ _ => Lift.bind_same _ fun ⟨⟨l, k⟩, u⟩ _ => ?_
  rcases k with _ | ⟨sk, pk⟩
  · exact lift_of_false (by simp)
  simp only [pure_def, hon_pure, run_pure, PMF.pure_bind, Option.map_some, wrap_bind, wrap_call, serve_bind, serve_map,
    serve_call, parties, Scheme.clients, Scheme.session, Scheme.request, hon_map, hon_bind, map_bind, bind_map_left,
    bind_assoc, run_bind, PMF.bind_bind]
  refine Lift.bind_same _ fun ⟨⟨l, k⟩, u⟩ hk => ?_
  rcases k with _ | ck
  · exact lift_of_false (by simp)
  have e : S.cref ck = S.ref sk := ((hr pk _).subst _).run _ _ _ hk ck rfl
  simp only [hon_pure, run_pure, PMF.pure_bind, List.nil_append, List.getElem?_cons_zero, hon_map, hon_bind, run_bind,
    run_map, PMF.bind_map, PMF.bind_bind, Function.comp_def]
  refine Lift.bind_same _ fun ⟨⟨l, o⟩, u⟩ _ => ?_
  rcases o with _ | ⟨req, st⟩
  · exact lift_of_false (by simp)
  simp only [hon_pure, run_pure, PMF.pure_bind, Option.map_some, wrap_bind, wrap_call, serve_bind, serve_map, serve_call,
    parties, Scheme.servers, Scheme.onKey, List.nil_append, List.getElem?_cons_zero, hon_map, hon_bind, map_bind,
    bind_map_left, bind_assoc, run_bind, run_map, PMF.bind_map, PMF.bind_bind, PMF.map_bind, Function.comp_def]
  refine Lift.bind_same _ fun ⟨⟨l, o⟩, u⟩ _ => ?_
  rcases o with _ | resp
  · exact lift_of_false (by simp)
  simp only [Prod.map, id, hon_pure, run_pure, PMF.pure_bind, Option.map_some, wrap_bind, wrap_call, serve_bind, serve_map,
    serve_call, parties, Scheme.servers, Scheme.clients, Scheme.onKey, List.nil_append, List.getElem?_cons_zero, hl',
    if_false, List.tail_cons, hon_map, hon_bind, map_bind, bind_map_left, bind_assoc, run_bind, run_map, PMF.bind_map,
    PMF.bind_bind, PMF.map_bind, PMF.pure_map, Function.comp_def, pure_def, wrap_pure, serve_pure]
  refine Lift.bind_same _ fun ⟨⟨⟨l, o⟩, st⟩, u⟩ _ => ?_
  refine Lift.bind_same (k := fun a => PMF.pure _) _ fun ⟨⟨l, y⟩, u⟩ _ => Lift.pure fun h => ?_
  rcases o with _ | _ | ⟨y', ys⟩ <;> simp at h
  subst h
  simp [note, noteFinish, Notes.record, Notes.audit, Fn.owner, Fn.served, Fn.grant, Fn.started, e, hl]

theorem lenient_fails (hr : ∀ pk r, Always (fun o => ∀ k ∈ o.2, S.cref k = r) (S.validate pk (some r)))
    {W : World Q R O} {ok} (hW : W.M.Pointwise ok) (X : Simulator M W Leak) {lim : ℕ∞} (hl : lim ≠ 0) (t x xs) :
    M.run (hon (agrees S t x xs)) true ≤ ucAdv (lenient S) X true lim
      (Notes.wrong <$> notes (lenient S) true lim (alter (free := free) t x xs)) :=
  (lenient_real S hr hl t x xs).trans <| (pr_real_le (X := X) (v := true) _ _).trans_eq <| by
    rw [ideal_wrong hW, zero_add]

/-! ### The filter leaves honest runs alone -/

/-- A session whose messages are delivered gives the value of a direct evaluation. -/
def relayed (t x : Bytes) (xs : List Bytes) : Env M free Leak Bool := do
  let some k := (← ask (.key none)).2 | pure false
  let _ ← ask (.cli (.load (.full k.1 (some k.2))))
  let some r := (← ask (.cli (.start 0 t (x :: xs)))).2 | pure false
  let some a := (← ask (.eval 0 t r)).2 | pure false
  let o := (← ask (.cli (.finish 0 a))).2.bind List.head?
  (fun y => decide (o.isSome ∧ o = y.2)) <$> ask (.value 0 t x)

theorem relayed_real (hr : ∀ pk r, Always (fun o => ∀ k ∈ o.2, S.cref k = r) (S.validate pk (some r))) {lim : ℕ∞}
    (hl : lim ≠ 0) (t x xs) : M.run (hon (agrees S t x xs)) true ≤
      real S lim (sealed 0 (relayed (M := M) (free := free) t x xs)) true := by
  have hl' : ¬ lim ≤ ((0 : ℕ) : ℕ∞) := by simpa using hl
  rw [← pr_true_eq, ← pr_true_eq]
  refine Lift.pr_le (ε := 0) (Φ := fun a b => a = true → b = true) (run_lift_of fun u => ?_)
    (fun _ _ h e => h e) |>.trans_eq (add_zero _)
  simp only [sealed, Wire.step, relayed, ask, agrees, keyed, wrap_bind, wrap_call, serve_bind, serve_map, serve_call, parties,
    Scheme.servers, Scheme.newSeed, hon_map, hon_bind, hon_coin, map_bind, bind_map_left, bind_assoc, run_bind]
  refine Lift.bind_same _ fun ⟨s, u⟩ _ => Lift.bind_same _ fun ⟨⟨l, k⟩, u⟩ _ => ?_
  rcases k with _ | ⟨sk, pk⟩
  · exact lift_of_false (by simp)
  simp only [pure_def, hon_pure, run_pure, PMF.pure_bind, Option.map_some, wrap_bind, wrap_call, Wire.step, serve_bind,
    serve_map, serve_call, parties, Scheme.clients, Scheme.session, Scheme.request, hon_map, hon_bind, map_bind,
    bind_map_left, bind_assoc, run_bind, PMF.bind_bind]
  refine Lift.bind_same _ fun ⟨⟨l, k⟩, u⟩ hk => ?_
  rcases k with _ | ck
  · exact lift_of_false (by simp)
  have e : S.cref ck = S.ref sk := ((hr pk _).subst _).run _ _ _ hk ck rfl
  simp only [hon_pure, run_pure, PMF.pure_bind, List.nil_append, List.getElem?_cons_zero, hon_map, hon_bind, run_bind,
    run_map, PMF.bind_map, PMF.bind_bind, Function.comp_def]
  refine Lift.bind_same _ fun ⟨⟨l, o⟩, u⟩ _ => ?_
  rcases o with _ | ⟨req, st⟩
  · exact lift_of_false (by simp)
  simp only [hon_pure, run_pure, PMF.pure_bind, Option.map_some, wrap_bind, wrap_call, Wire.step, serve_bind, serve_map,
    serve_call, parties, Scheme.servers, Scheme.onKey, List.nil_append, List.getElem?_cons_zero, hon_map, hon_bind, map_bind,
    bind_map_left, bind_assoc, run_bind, run_map, PMF.bind_map, PMF.bind_bind, PMF.map_bind, Function.comp_def]
  refine Lift.bind_same _ fun ⟨⟨l, o⟩, u⟩ _ => ?_
  rcases o with _ | resp
  · exact lift_of_false (by simp)
  simp only [wrap_bind, wrap_call, wrap_map, Wire.step]
  rw [if_neg (by simp [Wire.alters, Wire.note, e])]
  simp only [hon_pure, run_pure, PMF.pure_bind, wrap_bind, wrap_call, serve_bind, serve_map,
    serve_call, parties, Scheme.servers, Scheme.clients, Scheme.onKey, List.nil_append, List.getElem?_cons_zero, hl',
    if_false, hon_map, hon_bind, map_bind, bind_map_left, bind_assoc, run_bind, run_map, PMF.bind_map,
    PMF.bind_bind, PMF.map_bind, PMF.pure_map, PMF.map_comp, Function.comp_def, pure_def]
  refine Lift.bind_same _ fun ⟨⟨⟨l, o⟩, st⟩, u⟩ _ => ?_
  exact Lift.bind_same (k := fun a => PMF.pure _) _ fun _ _ => Lift.pure id

/-! ### The suites -/

variable (s : SuiteId) {free : Bytes → Prop} (X : Simulator Rom World.strings ℕ)

theorem strings_pointwise : World.strings.M.Pointwise fun _ => True :=
  letI : ∀ q : Bytes ⊕ Point, Fintype (SumR (Bridge.RB Bytes Block) (fun _ => Digest) q) := by
    rintro (q | q) <;> infer_instance
  have : ∀ q : Bytes ⊕ Point, Nonempty (SumR (Bridge.RB Bytes Block) (fun _ => Digest) q) := by
    rintro (q | q) <;> infer_instance
  Pointwise.rom

theorem begins_ge {t xs} (h : Allowed s.P.nMain s.tagged t xs) : 1 - s.err ≤ Rom.run (hon (begins s.D.spec t xs)) true :=
  true_ge (rom_hon (R := Bridge.RB Bytes Block) _ ▸ (ro_le_of_eval _ fun H _ => begins_le _ H t xs).trans (s.once h))

/-- Requests that contain the inputs. -/
theorem leaky_suite (v lim) {t ys xs} (a : Allowed s.P.nMain s.tagged t ys) (h : SameLengths ys xs)
    (hne : xs.flatten ≠ ys.flatten) : 1 - s.err ≤
      ucAdv (leaky s.D.spec) X v lim (hidden false (lookKey (free := free) t ys xs)) +
      ucAdv (leaky s.D.spec) X v lim (hidden true (lookKey (free := free) t ys xs)) :=
  (begins_ge s a).trans (leaky_key_fails _ strings_pointwise X v lim t h hne)

/-- Outputs that do not depend on the key. -/
theorem keyless_suite (v lim) : 1 - s.err ≤ ucAdv (keyless s.D.spec) X v lim
    (Notes.excess <$> notes (keyless s.D.spec) v lim (guess (free := free))) + 1 / Fintype.card Digest := by
  have a : Allowed s.P.nMain s.tagged [] (List.replicate s.P.nMain []) :=
    ⟨by simp, fun _ => rfl, by simp, fun y m => by simp [List.eq_of_mem_replicate m]⟩
  refine le_trans ?_ (keyless_fails _ encD_injective X v lim)
  exact true_ge (rom_hon (R := Bridge.RB Bytes Block) _ ▸ (ro_le_of_eval _ fun H _ =>
    (madeKey_le _ H _ _).trans (begins_le _ H _ _)).trans (s.once a))

theorem agrees_ge {t x xs} (a : Allowed s.P.nMain s.tagged t (x :: xs)) :
    1 - s.err ≤ Rom.run (hon (agrees s.D.spec t x xs)) true :=
  true_ge (rom_hon (R := Bridge.RB Bytes Block) _ ▸ (ro_le_of_eval _ fun H _ =>
    works_le (laws _ s.lens H) t x xs).trans (s.once a))

theorem named (pk r) : Always (fun o => ∀ k ∈ o.2, s.D.spec.cref k = r) (s.D.spec.validate pk (some r)) := by
  refine Always.subst ((Always.of_forall (P := fun _ => True) (fun _ => trivial) _).map fun o _ k hk => ?_) _
  exact Eq.symm (by simpa using (Option.mem_filter_iff.1 hk).2 : r = kref s.C k.kid)

/-- Altered responses accepted: the verifiable form, at any limit on errors but zero. -/
theorem lenient_suite {lim : ℕ∞} (hl : lim ≠ 0) {t x xs} (a : Allowed s.P.nMain s.tagged t (x :: xs)) :
    1 - s.err ≤ ucAdv (lenient s.D.spec) X true lim
      (Notes.wrong <$> notes (lenient s.D.spec) true lim (alter (free := free) t x xs)) :=
  (agrees_ge s a).trans (lenient_fails _ (named s) strings_pointwise X hl t x xs)

/-- The parties do not realise the functionality by refusing: behind the filter a session gives its value. -/
theorem relayed_suite {lim : ℕ∞} (hl : lim ≠ 0) {t x xs} (a : Allowed s.P.nMain s.tagged t (x :: xs)) :
    1 - s.err ≤ real s.D.spec lim (sealed 0 (relayed (M := Rom) (free := free) t x xs)) true :=
  (agrees_ge s a).trans (relayed_real _ (named s) hl t x xs)

end Sylvanite.Final.Uc.Witness
