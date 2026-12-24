import Sylvanite.Proof.Math.Final.PoprfTable
/-! The worlds with early keys as games on a table, and the point that a query aims at. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α : Type}
  {S : Scheme Q R Leak} {L : S.Last} {X : S.ClientSim} {twin : Q → Bool} {H : ∀ q, R q}

theorem at_serve_eq {G σ τ : Type} {RG : G → Type} (H e) (t : τ) (h : ∀ q, σ → Comp Q R (RG q × σ))
    (A : M.Adv G RG α) (s) : serve (M := M.at H e t) h A s = serve (M := M) h A s := by
  unfold serve; congr 1; funext q s; cases q <;> rfl

theorem strict_point (hL : S.LastLaws L H) (k t x) :
    ((S.strict L).point k t x).eval H = (L.point k t x).eval H := by
  obtain ⟨o, h1, h2, -⟩ := hL.point k t x
  obtain ⟨nm, hn⟩ := hL.name (S.ref k)
  show (_ <$> L.point k t x).eval H = _
  rw [eval_map, show (L.point k t x).eval H = _ from h1, PMF.pure_map]
  cases o with
  | none => rfl
  | some q => simp [Option.filter, h2 q nm rfl hn]

theorem strict_parse : (S.strict L).parse = L.parse := rfl

theorem strict_tape (u) : S.tape (S.strict L) u = S.tape L u := by
  induction u with
  | zero => rfl
  | succ u ih => rw [tape, tape, ih]; rfl

theorem named_tape (hL : S.LastLaws L H) {u all} (h : all ∈ ((S.tape L u).eval H).support) :
    ∀ k, some k ∈ all.map Prod.snd → Gives H (L.name (S.ref k.1)) k.2.2 := by
  induction u generalizing all with
  | zero => cases (PMF.mem_support_pure_iff _ _).1 h; simp
  | succ u ih =>
    simp only [tape, eval_bind, eval_map, PMF.mem_support_bind_iff, PMF.support_map] at h
    obtain ⟨ks, h1, d, h2, rfl⟩ := h
    intro k hk
    rw [List.map_append, List.mem_append] at hk
    refine hk.elim (ih h1 k) fun hk => ?_
    simp only [gen, eval_bind, PMF.mem_support_bind_iff] at h2
    obtain ⟨⟨l, _ | a⟩, -, h2⟩ := h2
    · cases (PMF.mem_support_pure_iff _ _).1 h2; simp at hk
    · obtain ⟨nm, hn⟩ := hL.name (S.ref a.1)
      simp only [Option.elim, eval_map, show (L.name _).eval H = _ from hn, PMF.pure_map,
        PMF.mem_support_pure_iff] at h2
      subst h2
      obtain rfl : k = _ := by simpa using hk
      exact hn

theorem getD_of_look {K : List (Option S.Key)} {nm sk i} (h : look K nm = some (sk, i)) :
    ∃ k, K.getD i none = some k ∧ k.1 = sk := by
  simp only [look, find, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨j, -, a, h, rfl, rfl⟩ := h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at h ⊢
  rcases e : K[j]? with _ | _ | k <;> simp [e] at h ⊢
  exact congrArg Prod.fst h

theorem idxOf_unique {β : Type} [BEq β] [LawfulBEq β] {l : List (Option β)} (h : (l.filterMap id).Nodup)
    {i a} (e : l[i]? = some (some a)) : l.idxOf? (some a) = some i := by
  induction l generalizing i with
  | nil => simp at e
  | cons b l ih =>
    cases i with
    | zero => obtain rfl : b = some a := by simpa using e
              simp [List.idxOf?_cons]
    | succ i =>
      have e' : l[i]? = some (some a) := by simpa using e
      have m : a ∈ l.filterMap id := List.mem_filterMap.2 ⟨_, List.mem_of_getElem? e', rfl⟩
      cases b with
      | none => simp [List.idxOf?_cons, ih (by simpa using h) e']
      | some b =>
        have h' : b ∉ l.filterMap id ∧ (l.filterMap id).Nodup := by simpa using h
        have : b ≠ a := fun x => h'.1 (x ▸ m)
        simp [List.idxOf?_cons, ih h'.2 e', this]

theorem look_self {all : List S.Drawn} (hd : S.Distinct all) {i k}
    (h : (all.map Prod.snd).getD i none = some k) : look (all.map Prod.snd) k.2.2 = some (k.1, i) := by
  have e : (all.map Prod.snd)[i]? = some (some k) := by
    rw [List.getD_eq_getElem?_getD] at h
    cases e : (all.map Prod.snd)[i]? <;> simp_all
  rw [look, find, idxOf_unique (i := i)]
  · simp only [Option.bind_some, List.getD_eq_getElem?_getD]
    rw [List.getElem?_map, e]; rfl
  · simpa [Distinct, List.filterMap_map, Function.comp_def] using hd
  · rw [List.getElem?_map, e]; rfl

variable (L) (pv : S.SK → Bytes → Bytes → Option Q) (K : List (Option S.Key))

/-- The last query of the evaluation at `p`. -/
def pt (p : Triple) : Option Q := (K.getD p.1 none).bind fun k => pv k.1 p.2.1 p.2.2

/-- The point that `q` names, and its last query. -/
def aim (q : Q) : Option (Triple × Q) :=
  (L.parse q).bind fun a => (look K a.1).bind fun k =>
    (pv k.1 a.2.1 a.2.2).map fun q' => ((k.2, a.2.1, a.2.2), q')

/-- `pv` gives the last queries under `H`, and each aims at its own point. -/
structure Aims (H : ∀ q, R q) : Prop where
  val : ∀ k t x, Gives H ((S.strict L).point k t x) (pv k t x)
  self : ∀ p q, pt pv K p = some q → aim L pv K q = some (p, q)

variable {L pv K}

theorem pt_of_aim {q p q'} (h : aim L pv K q = some (p, q')) : pt pv K p = some q' := by
  simp only [aim, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨a, -, ⟨sk, i⟩, h1, q'', h2, rfl, rfl⟩ := h
  obtain ⟨k, e, rfl⟩ := getD_of_look h1
  simp only [pt, e, Option.bind_some, h2]

theorem parse_of_aim {q a} (h : aim L pv K q = some a) : (L.parse q).isSome := by
  cases e : L.parse q <;> simp [aim, e] at h ⊢

theorem exists_aims (hL : S.LastLaws L H) {u all} (h : all ∈ ((S.tape L u).eval H).support)
    (hd : S.Distinct all) : ∃ pv, Aims L pv (all.map Prod.snd) H := by
  choose pv h1 h2 using fun k t x => hL.point k t x
  refine ⟨pv, fun k t x => (strict_point hL k t x).trans (h1 k t x), ?_⟩
  rintro ⟨i, t, x⟩ q e
  simp only [pt, Option.bind_eq_some_iff] at e
  obtain ⟨k, e1, e2⟩ := e
  have m : some k ∈ all.map Prod.snd := by
    rw [List.getD_eq_getElem?_getD] at e1
    cases e : (all.map Prod.snd)[i]? with
    | none => simp [e] at e1
    | some b => obtain rfl : b = some k := by simpa [e] using e1
                exact List.mem_of_getElem? e
  simp [aim, (h2 k.1 t x).1 q _ e2 (named_tape hL h k m), look_self hd e1, e2]

open Classical in
/-- `hashW` once the point and its last query are known. -/
noncomputable def aimedW (L : S.Last) (m : Mode) (w : Bool) (p : Triple) (q' q : Q) (s : S.World X) :
    Comp Q R (R q × S.World X) := do
  let y' ← if w then (fun r' => some (L.out q' r')) <$> Comp.ask q' else pure none
  let r ← Comp.ask q
  let same := y' = some (L.out q r)
  let s := { s with fp := s.fp || decide (q' ≠ q ∧ same) }
  if ¬ (if m = .out then same else q' = q) then pure (r, s) else
  let (ok, f) := S.pay s p
  if m = .real ∨ (m ≠ .inf ∧ !ok) then pure (r, { s with fn := f }) else
  (fun o => (L.patch q r o.1, { s with fn := o.2 })) <$> Comp.coin (S.rand p f)

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem passes_tab (H : ∀ q, R q) : RunsAs (tab (L.parse · |>.isSome) H) H (S.touch L twin) :=
  fun hc => run_tab H (fun q h => by simp [touch, h]) hc

theorem eval_stepW_strict (hA : S.Apart L X twin) (hL : S.LastLaws L H) (m w all q s) :
    (S.stepW L X (S.ahead m w all) q s).eval H =
      (S.stepW (S.strict L) X (S.ahead m w all) q s).eval H := by
  have ev : ∀ {α : Type} (c : Comp Q R α) T, c.run (tab (fun _ => false) H) T = (c.eval H).map (·, T) :=
    fun c => run_tab H (w := fun _ => 0) (by simp) (Cost.zero c)
  cases q with
  | inl q =>
    simp only [stepW, hashW, strict_parse]
    rcases L.parse q with _ | ⟨nm, t, x⟩
    · rfl
    · dsimp only
      rcases look _ nm with _ | ⟨sk, i⟩
      · rfl
      · exact (eval_bind ..).trans ((congrArg (PMF.bind · _) (strict_point hL ..).symm).trans
          (eval_bind ..).symm)
  | inr q =>
    simp only [stepW, eval_map]
    congr 1
    have := callW_tab (P := fun f T f' T' => f = f' ∧ T = T') (pt := (S.strict L).point) (m := m)
      (m' := m) (b := w) (b' := w) (all := all) hA (fun {_ c} _ => ev c) (by
        rintro p f T _ _ ⟨rfl, rfl⟩
        rw [ev, ev]
        refine (Lift.of_eq ?_).mono (by rintro _ _ rfl; exact ⟨rfl, rfl, rfl⟩) le_rfl
        congr 1
        unfold valW; split
        · rw [eval_bind, eval_bind]; erw [strict_point hL]
        · rfl) q s s.fn [] [] ⟨rfl, rfl⟩
    rw [ev, ev] at this
    have := close_zero (this.close (u := Prod.fst) (v := Prod.fst) fun a b h =>
      Prod.ext h.1 (by rw [h.2.1, ← h.2.2.2.1]))
    rw [PMF.map_comp, PMF.map_comp] at this
    exact (PMF.map_id _).symm.trans (this.trans (PMF.map_id _))

variable (L X) in
/-- The game with early keys, with the queries that parse answered from a table. -/
noncomputable def onTable (m : Mode) (w : Bool) (u : ℕ) (A : M.Adv Srv (Srv.Ans Leak) α) :
    M.Prog (Option (α × S.World X)) :=
  Prod.fst <$> (S.guarded (S.strict L) X u (S.ahead m w) A).sim (M.apart (L.parse · |>.isSome)) []

variable {ok : (∀ q, R q) → Prop}

theorem guarded_eq (hM : M.Pointwise ok) (hD : M.Local (L.parse · |>.isSome) twin)
    (hA : S.Apart L X twin) (hL : ∀ H, ok H → S.LastLaws L H) (m w u)
    {A : M.Adv Srv (Srv.Ans Leak) α} (h : Avoids A twin) :
    M.run (S.guarded L X u (S.ahead m w) A) = M.run (onTable L X m w u A) := by
  refine (hM.run_eq fun H hH τ e t => ?_).trans (hD _ (cost_guarded hA m w u h))
  rw [guarded, guarded, at_run_hon_bind, at_run_hon_bind, strict_tape]
  congr 1; funext all
  split_ifs
  · refine (run_map' (M := M.at H e t) ..).trans (.trans ?_ (run_map' (M := M.at H e t) ..).symm)
    congr 1
    have := serve_lift (M := M) (H := H) e t Eq (by
      rintro q s _ rfl
      exact (Lift.of_eq (eval_stepW_strict hA (hL H hH) m w all q s)).mono
        (by rintro _ _ rfl; exact ⟨rfl, rfl⟩) le_rfl) (expose (M := M) A) (rfl : ({} : S.World X) = {})
    have := close_zero (this.close (u := id) (v := id) fun a b h => Prod.ext h.1 h.2)
    rw [PMF.map_id, PMF.map_id] at this
    rwa [at_serve_eq, at_serve_eq] at this
  · rfl

/-- The handler of `onTable`. -/
noncomputable abbrev tstep (L : S.Last) (X : S.ClientSim) (m w all) :=
  tabled (L.parse · |>.isSome) (S.stepW (S.strict L) X (S.ahead m w all))

open Classical in
theorem at_onTable (hA : S.Apart L X twin) {τ} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t m w u)
    (A : M.Adv Srv (Srv.Ans Leak) α) :
    (M.at H e t).run (onTable (M := M) L X m w u A) = ((S.tape L u).eval H).bind fun all =>
      if S.Distinct all then
        ((M.at H e t).run (serve (M := M) (tstep L X m w all) (expose A) ({}, []))).map
        fun o => some (o.1, o.2.1) else PMF.pure none := by
  have : onTable L X m w u A = hon ((S.tape L u).sim (loc (L.parse · |>.isSome)) []) >>= fun a =>
      if S.Distinct a.1 then (fun o => some (o.1, o.2.1)) <$>
        serve (tstep L X m w a.1) (expose A) ({}, a.2) else .pure none := by
    rw [onTable, guarded, sim_bind, hon_sim_apart, map_bind, strict_tape]
    congr 1; funext a
    split_ifs
    · rw [sim_map, world, serve_sim_apart, Functor.map_map, Functor.map_map]
    · rfl
  refine (congrArg (M.at H e t).run this).trans ((at_run_hon_bind ..).trans ?_)
  rw [eval_loc, passes_tab H (touch_tape hA u), PMF.bind_map]
  congr 1; funext all
  simp only [Function.comp]
  split_ifs
  · exact run_map' (M := M.at H e t) ..
  · exact run_pure' (M := M.at H e t) _

theorem eval_tstep (m w all q s) : (tstep L X m w all q s).eval H =
    ((S.stepW (S.strict L) X (S.ahead m w all) q s.1).run (tab (L.parse · |>.isSome) H) s.2).map
      fun o => (o.1.1, o.1.2, o.2) := by rw [tstep, tabled, eval_map, eval_loc]

theorem run_hashW (hA : S.Apart L X twin) {all} (h : Aims L pv (all.map Prod.snd) H) (m w q s T) :
    (S.hashW (S.strict L) X (S.ahead m w all) q s).run (tab (L.parse · |>.isSome) H) T =
      ((aim L pv (all.map Prod.snd) q).elim ((·, s) <$> ask q) fun a => aimedW L m w a.1 a.2 q s).run
        (tab (L.parse · |>.isSome) H) T := by
  simp only [hashW, strict_parse, aim, ahead]
  rcases L.parse q with _ | ⟨nm, t, x⟩
  · rfl
  · simp only [Option.bind_some]
    rcases look (all.map Prod.snd) nm with _ | ⟨sk, i⟩
    · rfl
    · simp only [Option.bind_some]
      rw [run_bind, passes_tab (L := L) (twin := twin) H (hA.strict.point ..), show eval H _ = _ from h.val sk t x,
        PMF.pure_map, PMF.pure_bind]
      cases pv sk t x <;> rfl

theorem run_valW (hA : S.Apart L X twin) (h : Aims L pv K H) (c p f T) :
    (S.valW (S.strict L) c K p f).run (tab (L.parse · |>.isSome) H) T =
      ((pt pv K p).elim (coin (S.rand p f)) fun q => ask q >>= fun r =>
        if c.mode = .real then pure (L.out q r, f) else coin (S.rand p f)).run
        (tab (L.parse · |>.isSome) H) T := by
  unfold valW pt
  cases K.getD p.1 none with
  | none => rfl
  | some k =>
    dsimp only
    rw [run_bind, passes_tab (L := L) (twin := twin) H (hA.strict.point ..), show eval H _ = _ from h.val _ _ _,
      PMF.pure_map, PMF.pure_bind, Option.bind_some]
    cases pv k.1 p.2.1 p.2.2 <;> rfl

end Sylvanite.Final.Scheme
