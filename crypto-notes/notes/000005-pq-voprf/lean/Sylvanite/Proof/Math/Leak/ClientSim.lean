import Sylvanite.Proof.Math.Leak.ClientMid
import Sylvanite.Proof.Math.Final.Zero
/-! Simulation of the clients with the leakage of the code, in every model that is an average over fixed
functions and has a `Focus`. -/
set_option linter.unusedSimpArgs false
open ENNReal
namespace Sylvanite.Leak
open Suite Seeding Seeds Final Privacy Model Weigh Function Classical
open Sylvanite.Comp hiding pure bind
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (L : N.Shows)
  (W : (C.suite N).Codec) (Good : P.PkWit → Prop) {α : Type} {H : ∀ q, TR C N q}

/-- The typed function under `H`. -/
noncomputable abbrev typedOf (H : ∀ q, TR C N q) : ∀ q, (C.suite N).R q := induced (right H)

theorem eval_onT (c : (C.suite N).M α) : (onT c).eval H = c.eval (typedOf H) := by
  rw [eval_liftZ, Seeding.lift, eval_subst_of _ _ _ fun q => eval_of_val (val_base _ q)]

/-- The points of the inputs under `H`. -/
noncomputable abbrev xOf (H : ∀ q, TR C N q) (kid : Digest) (t : C.hashes.Tag)
    (xs : (C.suite N).Inputs) (i : Fin P.nMain) : P.F :=
  C.hashes.toX (typedOf H (.inl (.h1 kid t (xs i))))

theorem eval_points (kid t xs) :
    (pointsOf kid t xs).eval (typedOf H) = PMF.pure (xOf H kid t xs) :=
  eval_forFin_det _ fun i => by erw [eval_map, eval_ask, PMF.pure_map]

/-- The oracle of the client's proofs under `H`. -/
noncomputable abbrev clOf (H : ∀ q, TR C N q) : ∀ q, N.cl.R q := fun q => typedOf H (.inr (.inl q))

theorem eval_cl (c : Comp N.cl.Q N.cl.R α) :
    (liftCl (S := C.suite N) c).eval (typedOf H) = c.eval (clOf H) :=
  eval_subst_of _ _ _ (fun _ => rfl) c

theorem eval_inT (c : Comp N.cl.Q N.cl.R α) : (inT (C := C) c).eval H = c.eval (clOf H) :=
  (eval_onT _).trans (eval_cl c)

theorem eval_hash_bind {β} (q) (f : _ → (C.suite N).M β) :
    (hash (S := C.suite N) q >>= f).eval (typedOf H) = (f (typedOf H (.inl q))).eval (typedOf H) :=
  rfl

theorem eval_onT_bind {β} {c : (C.suite N).M α} {a} (h : c.eval (typedOf H) = PMF.pure a)
    (f : α → Comp (TQ C N) (TR C N) β) : (onT c >>= f).eval H = (f a).eval H := by
  rw [eval_bind, eval_onT, h, PMF.pure_bind]

theorem pure_inj {a b : α} (h : PMF.pure a = PMF.pure b) : a = b := by
  simpa using (h ▸ by simp : a ∈ (PMF.pure b).support)

theorem eval_blindOn (ck : (C.suite N).ClientKey) (t xs ts) :
    (blindOn L ck t xs ts).eval (typedOf H) =
    (C.hashes.toH (typedOf H (.inl (.ht ck.kid t)))).elim
      (PMF.pure ((0, tagShown (typedOf H (.inl (.ht ck.kid t)))), none)) fun h =>
      if ∃ i, xOf H ck.kid t xs i = 0 then PMF.pure
        ((0, tagShown (typedOf H (.inl (.ht ck.kid t))) ++ points (xOf H ck.kid t xs)), none) else
      ((firstL (fun u =>
        let ys := (C.suite N).slotX (xOf H ck.kid t xs) (C.sel (u (.inl ())))
        Prod.map id (Option.map fun o => (o.1, (⟨ck.kid, t, xs, o.1.ct, C.sel (u (.inl ())),
          (C.suite N).blindOf ys (P.slots o.2.w)⟩ : (C.suite N).ClientState))) <$>
          attempt L ck t h ys u) ts).eval (clOf H)).map fun r => ((r.1.1,
        tagShown (typedOf H (.inl (.ht ck.kid t))) ++ points (xOf H ck.kid t xs) ++ r.1.2), r.2) := by
  unfold blindOn
  rw [eval_hash_bind]
  rcases C.hashes.toH (typedOf H (.inl (.ht ck.kid t))) with _ | h
  · rfl
  refine (eval_bind ..).trans ((congrArg (PMF.bind · _) (eval_points ck.kid t xs)).trans
    ((PMF.pure_bind ..).trans ?_))
  dsimp only [Option.elim_some]
  by_cases hx : ∃ i, xOf H ck.kid t xs i = 0
  · erw [if_pos hx, if_pos hx]; rfl
  erw [if_neg hx, if_neg hx]
  exact (eval_bind ..).trans (congrArg (PMF.bind · _) (eval_cl _))

theorem real_eq (ck : (C.suite N).ClientKey) (info inputs) : ((fresh L W Good).blind ck info inputs).eval H =
    (blindWith W (realTries L) ck info inputs).eval H := by
  show Comp.eval H (coin (PMF.uniformOfFintype Digest) >>= fun _ =>
    Prod.map id (Option.map (Prod.map id some)) <$> liftR (parsed₂ W info inputs ((0, []), none)
      fun t xs => coin (PMF.uniformOfFintype (BlindTapes C N)) >>= fun ts =>
        Prod.map id (Option.map (Prod.map W.req id)) <$>
          (C.seeding N).lift (blindOn L ck t xs (List.ofFn ts)))) = _
  rw [eval_bind, eval_coin, PMF.bind_const, eval_map]
  unfold parsed₂ blindWith
  rcases partialInv W.tag info with _ | t <;> rcases partialInv W.inputs inputs with _ | xs
  iterate 3 exact PMF.pure_map _ _
  have e : ∀ ts, ((C.seeding N).lift (blindOn L ck t xs ts)).eval (right H) = _ := fun ts =>
    ((eval_liftZ H _).symm.trans (eval_onT _)).trans (eval_blindOn L ck t xs ts)
  dsimp only
  rw [eval_liftZ, eval_bind, eval_coin, eval_onT_bind (a := typedOf H (.inl (.ht ck.kid t))) rfl]
  simp only [eval_map, e]
  rcases C.hashes.toH (typedOf H (.inl (.ht ck.kid t))) with _ | h
  · dsimp only [Option.elim_none]
    erw [PMF.pure_map, PMF.bind_const, PMF.pure_map]; rfl
  refine Eq.trans ?_ (eval_onT_bind (eval_points (H := H) ck.kid t xs) _).symm
  dsimp only [Option.elim_some]
  by_cases hx : ∃ i, xOf H ck.kid t xs i = 0
  · simp only [if_pos hx]
    erw [PMF.pure_map, PMF.bind_const, PMF.pure_map]; rfl
  simp only [if_neg hx]
  erw [eval_map, eval_inT, realTries, eval_bind, eval_coin, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun ts => ?_)
  erw [PMF.map_comp, PMF.map_comp]
  congr 1; funext ⟨l, o⟩; cases o <;> rfl

/-! ### The simulator that draws its selector at the start -/

abbrev SelT (P : Params) := Fin P.nChk → Option (Fin P.nMain)
abbrev Names (N : Proofs P C.hashes) := (C.suite N).ClientKey × Bytes × List Bytes

/-- The selector of a live session. -/
noncomputable def withSel : Names N × Option (Dummy P) → PMF (Names N × Option (Dummy P × SelT P))
  | (a, none) => PMF.pure (a, none)
  | (a, some d) => (C.suite N).Dsel.map fun s => (a, some (d, s))

noncomputable abbrev late := (typed W (parties L W) Good).simulated (clientSim L W Good) false

noncomputable def lateBlind (ck : (C.suite N).ClientKey) (tag : Bytes) (xs : List Bytes) :
    Comp (TQ C N) (TR C N) (Shown × Option (Bytes × Names N × Option (Dummy P))) :=
  match partialInv W.tag tag with
  | some t => if (xs.map List.length).length ≠ P.nMain ∨ ∃ n ∈ xs.map List.length, 65535 ≤ n then
      pure ((0, []), none) else
    Prod.map id (Option.map fun o => (W.req o.1, (ck, tag, xs), some (ck.kid, t, o.1.ct, o.2))) <$>
      onT (dummyBlind L ck t)
  | none => pure ((0, []), none)

theorem lateBlind_eq (ck t xs) : (late L W Good).blind ck t xs = lateBlind L W ck t xs := by
  show _ <$> (clientSim L W Good).start _ _ _ = _
  unfold lateBlind clientSim
  dsimp only
  rcases partialInv W.tag t with _ | t
  · rfl
  dsimp only
  split_ifs
  · rfl
  refine (Functor.map_map ..).trans ?_
  congr 1; funext ⟨_, o⟩; cases o <;> rfl

noncomputable def lateFin : Names N × Option (Dummy P) → Bytes →
    Comp (TQ C N) (TR C N) ((Shown × Option (List Bytes)) × Names N × Option (Dummy P))
  | (a, none), _ => pure (((0, []), none), a, none)
  | (a, some (kid, t, ct, z)), resp => match partialInv W.resp resp with
    | none => pure (((0, finalShown W resp false), none), a, none)
    | some r => onT ((C.suite N).simAccept kid t ct z r) >>= fun ok =>
      if ok then (fun out => (((0, finalShown W resp true), some out), a, none)) <$>
        (a.2.2.zip (List.ofFn ((C.suite N).delta z r))).mapM fun xd =>
          (·.getD []) <$> liftR (keyFn W Good a.1 xd.2 a.2.1 xd.1)
      else pure (((0, finalShown W resp false), none), a, none)

theorem lateFin_eq (st r) : (late L W Good).finalize st r = lateFin W Good st r := by
  obtain ⟨a, _ | ⟨kid, t, ct, z⟩⟩ := st
  · rfl
  show (_ <$> (Final.clientSim W Good).finish (some (kid, t, ct, z)) r) >>= _ = _
  unfold lateFin Final.clientSim
  dsimp only
  rcases partialInv W.resp r with _ | r
  · rfl
  dsimp only
  erw [bind_map_left, bind_map_left]
  congr 1; funext b; cases b <;> rfl

noncomputable def earlyBlind (ck : (C.suite N).ClientKey) (t : Bytes) (xs : List Bytes) :
    Comp (TQ C N) (TR C N) (Shown × Option (Bytes × Names N × Option (Dummy P × SelT P))) :=
  lateBlind L W ck t xs >>= fun o => o.2.elim (pure (o.1, none)) fun r =>
    (fun y => (o.1, some (r.1, y))) <$> coin (withSel r.2)

noncomputable def earlyFin : Names N × Option (Dummy P × SelT P) → Bytes →
    Comp (TQ C N) (TR C N) ((Shown × Option (List Bytes)) × Names N × Option (Dummy P × SelT P))
  | (a, none), _ => pure (((0, []), none), a, none)
  | (a, some ((kid, t, ct, z), sel)), resp => match partialInv W.resp resp with
    | none => pure (((0, finalShown W resp false), none), a, none)
    | some r => onT ((C.suite N).simAcceptWith kid t ct z r sel) >>= fun ok =>
      if ok then (fun out => (((0, finalShown W resp true), some out), a, none)) <$>
        (a.2.2.zip (List.ofFn ((C.suite N).delta z r))).mapM fun xd =>
          (·.getD []) <$> liftR (keyFn W Good a.1 xd.2 a.2.1 xd.1)
      else pure (((0, finalShown W resp false), none), a, none)

noncomputable abbrev early := (fresh L W Good).sessions (earlyBlind L W) (earlyFin W Good)

variable {M : Model (TQ C N) (TR C N)} {τ : Type} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t₀ : τ)
  (A : Scheme.Env M Shown α)

theorem eval_simAccept (kid t ct z r) : (onT ((C.suite N).simAccept kid t ct z r)).eval H =
    (C.suite N).Dsel.bind fun sel => (onT ((C.suite N).simAcceptWith kid t ct z r sel)).eval H := by
  simp only [eval_onT, simAccept, simAcceptWith]
  split_ifs <;> simp

theorem late_early : (M.at H e t₀).run (Prod.fst <$> serve (late L W Good).fullOnly A {}) =
    (M.at H e t₀).run (Prod.fst <$> serve (early L W Good).fullOnly A {}) := by
  show (M.at H e t₀).run (Prod.fst <$> serve ((fresh L W Good).sessions (late L W Good).blind
    (late L W Good).finalize).fullOnly A {}) = _
  rw [funext₃ (lateBlind_eq L W Good), funext₂ (lateFin_eq L W Good)]
  refine (fresh L W Good).late_coins withSel (fun k t xs => ?_) ?_ e t₀ A
  · simp only [earlyBlind, eval_bind]
    refine congrArg _ (funext fun ⟨l, o⟩ => ?_)
    cases o <;> simp
  rintro ⟨a, _ | ⟨kid, t, ct, z⟩⟩ resp
  · simp [lateFin, withSel, earlyFin, PMF.pure_map]
  unfold withSel
  dsimp only
  erw [PMF.bind_map]
  simp only [lateFin, Function.comp_def, earlyFin]
  rcases partialInv W.resp resp with _ | r
  · refine Eq.trans ?_ (PMF.bind_const ..).symm
    exact (PMF.pure_bind ..).trans (PMF.pure_map ..)
  simp only [eval_bind]
  erw [eval_simAccept]
  simp only [PMF.bind_bind]
  refine congrArg _ (funext fun sel => congrArg _ (funext fun ok => ?_))
  cases ok
  · simp [PMF.pure_map]
  · simp [PMF.pure_map, PMF.map, Function.comp_def]

/-! ### Until a key is unfit -/

/-- The typed claim that the strings encode. -/
noncomputable def claimOf (c : Scheme.Raw) : Option (Claim (C.suite N)) :=
  (partialInv W.pk (Final.cut c.1)).bind fun k => (partialInv W.tag c.2.1).bind fun t =>
    (partialInv W.inputs c.2.2).map fun xs => (k, t, xs)

noncomputable def test (ck : (C.suite N).ClientKey) (info : Bytes) (inputs : List Bytes) :
    Comp (TQ C N) (TR C N) Bool :=
  match partialInv W.tag info, partialInv W.inputs inputs with
  | some t, some xs => onT (unfit Good ck t xs)
  | _, _ => pure false

theorem eval_unfit (ck : (C.suite N).ClientKey) (t xs) : (unfit Good ck t xs).eval (typedOf H) =
    PMF.pure (decide ((¬ ∃ w : P.PkWit, w.Encrypts ck.K ∧ Good w) ∨
      ∃ h, C.hashes.toH (typedOf H (.inl (.ht ck.kid t))) = some h ∧ ∃ i, xOf H ck.kid t xs i = 0 ∨
        P.tagKey ((C.suite N).keyOf Good ck.K) h + xOf H ck.kid t xs i = 0)) := by
  unfold unfit
  split_ifs with hw
  swap; · exact congrArg PMF.pure (decide_eq_true (.inl hw)).symm
  erw [eval_bind, eval_ask, PMF.pure_bind]
  split
  · rename_i h hh
    erw [eval_bind, eval_points, PMF.pure_bind]
    refine congrArg PMF.pure (decide_eq_decide.2 ⟨fun x => .inr ⟨h, hh, x⟩, fun x => ?_⟩)
    obtain ⟨_, e, x⟩ := x.resolve_left (not_not.2 hw)
    cases hh.symm.trans e; exact x
  · rename_i hn
    exact congrArg PMF.pure (decide_eq_false fun x =>
      (x.resolve_left (not_not.2 hw)).elim fun h x => hn h x.1).symm

theorem test_det (ck t xs) : ∃ v, Gives H (test W Good ck t xs) v := by
  unfold test; split
  exacts [⟨_, (eval_onT _).trans (eval_unfit ..)⟩, ⟨_, rfl⟩]

theorem test_qb (ck t xs) : (test W Good ck t xs).QBound (1 + P.nMain) := by
  unfold test; split
  swap; · exact .pure _ _
  refine onT_qb ?_
  unfold unfit; split_ifs
  swap; · exact .pure _ _
  refine (Weigh.hc _).bind fun r => ?_
  split
  · exact Cost.bind (m := 0) ((cost_forFin (m := 1) fun i =>
      (Weigh.hc (S := C.suite N) (a := 1) (b := 1) (.h1 ..)).map _).mono (mul_one _).le)
      fun _ => .pure _ _
  · exact .pure _ _

/-- A real session is the one that the dummy values, the key and the points define. -/
def Rebuilt (H : ∀ q, TR C N q) :
    Option (C.suite N).ClientState → Names N × Option (Dummy P × SelT P) → Prop
  | none, (_, none) => True
  | some cs, (a, some ((kid, t, ct, z), sel)) => kid = a.1.kid ∧ partialInv W.tag a.2.1 = some t ∧
    ∃ xs h, a.2.2 = W.inputs xs ∧ C.hashes.toH (typedOf H (.inl (.ht kid t))) = some h ∧
      (∀ i, xOf H kid t xs i ≠ 0 ∧
        P.tagKey ((C.suite N).keyOf Good a.1.K) h + xOf H kid t xs i ≠ 0) ∧
      cs = (C.suite N).rebuild a.1 t xs (P.tagKey ((C.suite N).keyOf Good a.1.K) h)
        (xOf H kid t xs) ct z sel
  | _, _ => False

theorem points_ne {n} {x : Fin n → P.F} (h : ∀ i, x i ≠ 0) : points x = List.replicate n [0] := by
  have : ∀ l : List (Fin n), upTo (fun i => Words.bit (x i = 0)) (x · = 0) l =
      List.replicate l.length [0] := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [upTo, if_neg (h a), ih]; simp [Words.bit, h a, List.replicate_succ]
  simpa [points] using this (List.finRange n)

theorem mid_early_blind (hW : ∀ x, W.input x = x.1) (ck info inputs)
    (ht : Gives H (test W Good ck info inputs) false) :
    Lift (Both fun x y => x.1 = y.1 ∧ Rebuilt W Good H x.2 y.2) 0
      ((blindWith W (midTries L Good) ck info inputs).eval H)
      ((earlyBlind L W ck info inputs).eval H) := by
  simp only [test] at ht
  unfold blindWith earlyBlind lateBlind
  rcases et : partialInv W.tag info with _ | t
  · exact .pure ⟨rfl, .none⟩
  rcases ex : partialInv W.inputs inputs with _ | xs
  · dsimp only
    rw [if_pos ((inputs_valid W hW inputs).1 ex)]
    exact .pure ⟨rfl, .none⟩
  simp only [et, ex] at ht
  replace ht := pure_inj (((eval_onT _).trans (eval_unfit Good ck t xs)).symm.trans ht)
  simp only [decide_eq_false_iff_not, not_or, not_not, not_exists, not_and] at ht
  dsimp only
  rw [if_neg (mt (inputs_valid W hW inputs).2 (by simp [ex]))]
  rw [eval_onT_bind (a := typedOf H (.inl (.ht ck.kid t))) rfl, eval_bind, eval_map, eval_onT]
  unfold dummyBlind
  rw [eval_hash_bind]
  rcases eh : C.hashes.toH (typedOf H (.inl (.ht ck.kid t))) with _ | h
  · erw [PMF.pure_map, PMF.pure_bind]
    exact .pure ⟨rfl, .none⟩
  have hx := ht.2 h eh
  erw [Option.elim_some, eval_onT_bind (eval_points ck.kid t xs),
    if_neg (fun ⟨i, e⟩ => (hx i).1 e), points_ne fun i => (hx i).1]
  have m : midTries L Good ck t xs h (xOf H ck.kid t xs) = rebuilt L Good ck t xs h _ :=
    if_pos ⟨by simpa using ht.1, fun i => (hx i).2⟩
  dsimp only
  erw [m, eval_map, eval_inT, rebuilt,
    dummyTries, bind_assoc', eval_bind, eval_coin, PMF.map_bind,
    eval_bind, eval_coin, PMF.map_bind, PMF.bind_bind]
  refine Lift.bind_same _ fun ts _ => ?_
  erw [eval_bind, eval_bind, eval_cl, PMF.map_bind, PMF.map_bind, PMF.bind_bind]
  refine Lift.bind_same _ fun ⟨l, o⟩ _ => ?_
  erw [eval_bind, eval_coin, PMF.map_bind, PMF.pure_map, PMF.pure_bind]
  rcases o with _ | ⟨req, z⟩
  · exact Lift.bind_left fun _ _ => Lift.map_left (.pure ⟨rfl, .none⟩)
  erw [eval_map, eval_coin, PMF.map_comp]
  exact Lift.bind_same _ fun sel _ => Lift.map_left (.pure
    ⟨rfl, .some ⟨rfl, rfl, et, xs, h, (partialInv_some ex).symm, eh, hx, rfl⟩⟩)

theorem fin_outputs (ok : W.Ok) {ck : (C.suite N).ClientKey} {info t xs h} (ht : partialInv W.tag info = some t)
    (eh : C.hashes.toH (typedOf H (.inl (.ht ck.kid t))) = some h)
    (hx : ∀ i, xOf H ck.kid t xs i ≠ 0 ∧
      P.tagKey ((C.suite N).keyOf Good ck.K) h + xOf H ck.kid t xs i ≠ 0) (δ : Fin P.nMain → P.F) :
    (((W.inputs xs).zip (List.ofFn δ)).mapM (fun xd => (·.getD []) <$>
      (liftR (keyFn W Good ck xd.2 info xd.1) : Comp (TQ C N) (TR C N) _))).eval H =
    PMF.pure (List.ofFn fun i => encD (typedOf H (.inl (.h2 ck.kid t (xs i)
      (δ i * P.chi (P.tagKey ((C.suite N).keyOf Good ck.K) h + xOf H ck.kid t xs i)))))) := by
  rw [outs_eq W Good ok ck ht xs, eval_map, eval_onT]
  refine (congrArg _ (eval_forFin_det (typedOf H) (a := fun i => some (typedOf H (.inl (.h2 ck.kid t
    (xs i) (δ i * P.chi (P.tagKey ((C.suite N).keyOf Good ck.K) h + xOf H ck.kid t xs i))))))
    fun i => ?_)).trans (PMF.pure_map ..)
  unfold devOut
  erw [eval_hash_bind, eh]
  dsimp only
  erw [eval_hash_bind, if_neg (not_or.2 (hx i))]
  rfl

theorem fresh_fin (cs r) : ((fresh L W Good).finalize (some cs) r).eval H =
    match partialInv W.resp r with
    | none => PMF.pure (((0, finalShown W r false), none), none)
    | some r' => (((C.suite N).finalize cs r').eval (typedOf H)).map fun o =>
      (((0, finalShown W r o.isSome), o.map fun y => List.ofFn fun i => encD (y i)), none) := by
  show Comp.eval H ((fun o => ((o.1, o.2.map fun y => List.ofFn fun i => encD (y i)), none)) <$>
    liftR ((fun o => ((0, finalShown W r o.isSome), o)) <$> (C.seeding N).wFinalize W _ r)) = _
  rw [eval_map, eval_liftZ, eval_map, PMF.map_comp]
  unfold wFinalize
  rcases partialInv W.resp r with _ | r'
  · exact PMF.pure_map ..
  · dsimp only
    rw [← eval_onT, eval_liftZ]; rfl

theorem mid_early_fin (ok : W.Ok) (x y r) (h : Rebuilt W Good H x y) :
    Lift (fun o o' => o.1 = o'.1 ∧ Rebuilt W Good H o.2 o'.2) 0
      (((fresh L W Good).finalize x r).eval H) ((earlyFin W Good y r).eval H) := by
  rcases x with _ | cs <;> obtain ⟨⟨ck, info, inputs⟩, _ | ⟨⟨kid, t, ct, z⟩, sel⟩⟩ := y
  · exact .pure ⟨rfl, trivial⟩
  · exact h.elim
  · exact h.elim
  obtain ⟨rfl, ht, xs, h, rfl, eh, hx, rfl⟩ := h
  rw [fresh_fin]
  unfold earlyFin
  dsimp only
  rcases partialInv W.resp r with _ | r'
  · exact .pure ⟨rfl, trivial⟩
  dsimp only
  rw [eval_bind, eval_onT, Suite.finalize]
  erw [accept_rebuild (S := C.suite N) fun i => (hx i).2, eval_bind, PMF.map_bind]
  refine Lift.bind_same _ fun b _ => ?_
  cases b
  · exact Lift.map_left (.pure ⟨rfl, trivial⟩)
  erw [if_pos rfl, if_pos rfl, eval_map, eval_map, fin_outputs W Good ok ht eh hx,
    eval_forFin_det (typedOf H) (a := fun i => typedOf H (.inl (.h2 ck.kid t (xs i)
      ((show P.F from (C.suite N).delta z r' i) * P.chi (P.tagKey ((C.suite N).keyOf Good ck.K) h +
        xOf H ck.kid t xs i))))) fun i => by erw [unblind_rebuild]; rfl,
    PMF.pure_map, PMF.pure_map, PMF.pure_map]
  exact .pure ⟨rfl, trivial⟩

theorem judge_holds (hd : ∀ st A π, (N.pk.verify st A π).Det) (k) (pk ref l)
    (ck : (C.suite N).ClientKey) (t xs)
    (hv : May H ((withTries L W Good k).validate pk ref) (l, some ck))
    (ht : Gives H (test W Good ck t xs) true) :
    Gives H (onT (judge Good ((some (pk, t, xs)).bind (claimOf W)))) true := by
  obtain ⟨o, ho, hk⟩ := val_wValidate (W := W) hd (right H) (Final.cut pk)
  change _ ∈ (Comp.eval H (expect ref <$> liftR ((((0, []) : Shown), ·) <$>
    (C.seeding N).wValidate W (Final.cut pk)))).support at hv
  rw [eval_map, eval_liftZ, eval_map, eval_of_val ho, PMF.pure_map, PMF.pure_map] at hv
  replace hv := (PMF.mem_support_pure_iff _ _).1 hv
  obtain rfl : o = some ck := (Option.filter_eq_some_iff.1 (Prod.mk.inj hv).2.symm).1
  obtain ⟨k, ek, -⟩ := hk _ rfl
  unfold test at ht
  split at ht
  swap; · cases pure_inj ht
  rename_i t' xs' et ex
  simp only [wValidate, ek, val_lift] at ho
  simp only [Gives, Option.bind_some, claimOf, ek, et, ex, Option.map_some, judge, eval_onT,
    eval_bind, eval_of_val ho, PMF.pure_bind] at ht ⊢
  exact ht

theorem fresh_real : (M.at H e t₀).run (Prod.fst <$> serve (fresh L W Good).fullOnly A {}) =
    (M.at H e t₀).run (Prod.fst <$> serve (withTries L W Good (realTries L)).fullOnly A {}) := by
  refine serve_fst_eq e t₀ (h := (fresh L W Good).fullOnly)
    (h' := (withTries L W Good (realTries L)).fullOnly) ((fresh L W Good).Alike Eq)
    (fun q s s' h => (fresh L W Good).alike_step (b := (fresh L W Good).blind)
      (b' := blindWith W (realTries L)) (f := (fresh L W Good).finalize)
      (f' := (fresh L W Good).finalize) Eq ?_ q h ?_) A ⟨rfl, .nil⟩
  · rintro x _ r rfl; exact .refl _ fun _ _ => ⟨rfl, rfl⟩
  · intro k t xs ck _ _
    erw [real_eq]
    refine .refl _ fun ⟨l, o⟩ _ => ⟨rfl, ?_⟩
    cases o; exacts [.none, .some ⟨rfl, rfl⟩]

/-! ### The core -/

section average
variable {Q : Type} {R : Q → Type} {M : Model Q R} {p} (hM : M.Pointwise p) {Λ : Type}
  {S : Scheme Q R Λ} {A : Scheme.Env M Λ α}

theorem serve_at {G σ τ} {RG : G → Type} (H) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t)
    (h : ∀ q, σ → Comp Q R (RG q × σ)) (A : M.Adv G RG α) (s) :
    serve (M := M.at H e t) h A s = serve (M := M) h A s := by
  unfold Model.serve; congr 1; funext q s; cases q <;> rfl

include hM

theorem fst_eq {σ σ'} {h : ∀ q, σ → Comp Q R (Cli.Ans Λ q × σ)} {h' : ∀ q, σ' → Comp Q R (Cli.Ans Λ q × σ')}
    {s s'} (hp : ∀ H τ (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) t,
      (M.at H e t).run (Prod.fst <$> serve h A s) = (M.at H e t).run (Prod.fst <$> serve h' A s')) :
    M.run (Prod.fst <$> serve h A s) = M.run (Prod.fst <$> serve h' A s') :=
  hM.run_eq fun H _ τ e t => by simpa only [serve_at] using hp H τ e t

theorem until_claim {St St' b b' f f'} {test} {judge : Option Scheme.Raw → Comp Q R Bool}
    (rel : (∀ q, R q) → St → St' → Prop)
    (det : ∀ H k t xs, ∃ v, Gives H (test k t xs) v)
    (hb : ∀ H k t xs, Gives H (test k t xs) false →
      Lift (Both fun x y => x.1 = y.1 ∧ rel H x.2 y.2) 0 ((b k t xs).eval H) ((b' k t xs).eval H))
    (hf : ∀ H x y r, rel H x y →
      Lift (fun o o' => o.1 = o'.1 ∧ rel H o.2 o'.2) 0 ((f x r).eval H) ((f' y r).eval H))
    (hj : ∀ H pk ref l ck t xs, May H (S.validate pk ref) (l, some ck) →
      Gives H (test ck t xs) true → Gives H (judge (some (pk, t, xs))) true) :
    Close (Pr (M.run ((S.sessions (St := St) b f).claimant test A >>= fun c => hon (judge c)))
        (· = true))
      (M.run (Prod.fst <$> serve (S.sessions (St := St) b f).fullOnly A {}))
      (M.run (Prod.fst <$> serve (S.sessions (St := St') b' f').fullOnly A {})) :=
  hM.close_bad fun H _ _ e t => by
    have := (S.until_test test (rel H) (det H) (hb H) (hf H) e t A).mono
      ((S.sessions b f).claimant_holds test (det H) (hj H) e t A)
    unfold Scheme.claimant at this ⊢
    rw [serve_at, serve_at, serve_at] at this
    exact this
end average

variable {L} {𝒩 : Near N.cl.Q N.cl.R} {cp cpk cvk : ℕ} {p} {δ εc : ℕ → ℝ≥0∞} {εh : ℕ → ℕ → ℝ≥0∞}

/-- The hash queries of the adversary and of the honest clients. -/
def callsT (P : Params) (cp cvk qH qL qS qF : ℕ) : ℕ :=
  qH + ((cvk + 4) * qL + (2 + 2 * P.nMain + P.blindTries * cp) * qS + (1 + P.nMain) * qF)

theorem calls_le {A : Scheme.Env M Shown α} {qH qL qS qF} (hA : Scheme.EnvBound A qH qL qS qF)
    {w : Cli (List Bytes) → ℕ} (h : ∀ q, w q ≤ (cvk + 4) * q.wLoad +
      (2 + 2 * P.nMain + P.blindTries * cp) * q.wStart + (1 + P.nMain) * q.wFinish) :
    Calls A w ((cvk + 4) * qL + (2 + 2 * P.nMain + P.blindTries * cp) * qS + (1 + P.nMain) * qF) :=
  (((hA.load.smul _).add (hA.start.smul _)).add (hA.finish.smul _)).mono_weight h

variable (L) in
/-- The program that names a start under an unfit key. -/
noncomputable abbrev claimer (A : Scheme.Env M Shown α) : M.Prog (Option Scheme.Raw) :=
  (withTries L W Good (midTries L Good)).claimant (test W Good) A

theorem claimer_cost (hL : L.Ok) (hp : ∀ st K wit y r, (N.proveCl st K wit y r).QBound cp)
    (hK : N.pk.Costs cpk cvk) {A : Scheme.Env M Shown α} {qH qL qS qF}
    (hA : Scheme.EnvBound A qH qL qS qF) :
    (claimer L W Good A).Cost (Sum.elim M.cost fun _ => 1) (callsT P cp cvk qH qL qS qF) := by
  refine Cost.map (cost_serve (w := fun q => wCall P cp cvk q +
    (1 + P.nMain) * q.wStart) ?_ hA.hash (calls_le hA ?_) _) _
  · have b := withTries_qb (L := L) (k := midTries L Good) W Good hK (mid_qb Good hL hp)
    rintro (l | ⟨k, t, xs⟩ | ⟨j, r⟩) s
    · exact (b _ _).map _
    · refine Cost.bind' (n := 1 + P.nMain) ?_ (fun _ => (b _ _).map _)
        (by simp [Cli.wStart, add_comm])
      rcases s.1.keys[k]?.bind id with _ | ck
      exacts [.pure _ _, test_qb ..]
    · exact (b _ _).map _
  · rintro (_ | _ | _) <;> simp [wCall, Cli.wLoad, Cli.wStart, Cli.wFinish]; omega

/-- Simulation up to the probability of a claim that holds. -/
theorem sim_of_claim (hM : M.Pointwise p) (F : Focus M 𝒩) (ok : W.Ok) (hW : ∀ x, W.input x = x.1)
    (hL : L.Ok) (hp : ∀ st K wit y r, (N.proveCl st K wit y r).QBound cp) (hK : N.pk.Costs cpk cvk)
    (hop : (partiesTaped W L).BlindHop Good M εh) (hS : SessionNear L Good 𝒩 δ)
    {A : Scheme.Env M Shown α} {qH qL qS qF} (hA : Scheme.EnvBound A qH qL qS qF)
    (h0 : Calls A Scheme.Cli.wShort 0) {ε} (hc : Pr (M.run (claimer L W Good A >>= fun c =>
      hon (onT (judge Good (c.bind (claimOf W)))))) (· = true) ≤ ε) :
    Close (εh qH qS + qS * δ (callsT P cp cvk qH qL qS qF + 1 + P.nMain) + ε)
      ((typed W (parties L W) Good).withClients ⊤ A)
      (((typed W (parties L W) Good).simulated (clientSim L W Good) false).withClients ⊤ A) := by
  have s1 : (fresh L W Good).withClients ⊤ A =
      M.run (Prod.fst <$> serve (withTries L W Good (realTries L)).fullOnly A {}) := by
    rw [Scheme.withClients, Scheme.serve_fullOnly _ h0]
    exact fst_eq hM fun H τ e t => fresh_real L W Good e t A
  have s2 := (real_mid W Good hL hp hK F hS hA.hash (calls_le hA (w := wCall P cp cvk) (by
    rintro (_ | _ | _) <;> simp [wCall, Cli.wLoad, Cli.wStart, Cli.wFinish]; omega)) hA.start
    (B := callsT P cp cvk qH qL qS qF) le_rfl).map Prod.fst
  rw [← run_map', ← run_map'] at s2
  have s3 := until_claim hM (S := fresh L W Good) (A := A) (b := blindWith W (midTries L Good))
    (b' := earlyBlind L W) (f := (fresh L W Good).finalize) (f' := earlyFin W Good)
    (test := test W Good) (judge := fun c => onT (judge Good (c.bind (claimOf W)))) (Rebuilt W Good)
    (fun _ => test_det W Good) (fun _ => mid_early_blind L W Good hW)
    (fun _ => mid_early_fin L W Good ok) fun _ => judge_holds L W Good hK.det (midTries L Good)
  have s6 : M.run (Prod.fst <$> serve (early L W Good).fullOnly A {}) =
      ((typed W (parties L W) Good).simulated (clientSim L W Good) false).withClients ⊤ A := by
    rw [Scheme.withClients, Scheme.serve_fullOnly _ h0]
    exact fst_eq hM fun H τ e t => (late_early L W Good e t A).symm
  have := (((hop A ⊤ qH qL qS qF hA).trans (s1 ▸ s2)).trans s3).mono
    (add_le_add le_rfl hc)
  rwa [s6] at this

/-- **Simulation of the clients**, with all that Blind and Finalize declassify. -/
theorem simCore (hM : M.Pointwise p) (F : Focus M 𝒩) (ok : W.Ok) (hW : ∀ x, W.input x = x.1)
    (hL : L.Ok) (hp : ∀ st K wit y r, (N.proveCl st K wit y r).QBound cp) (hK : N.pk.Costs cpk cvk)
    (hop : (partiesTaped W L).BlindHop Good M εh) (hS : SessionNear L Good 𝒩 δ)
    (hc : ClaimIn M Good εc) :
    (typed W (parties L W) Good).SimCore (clientSim L W Good) M fun qH qL qS qF =>
      εh qH qS + qS * δ (callsT P cp cvk qH qL qS qF + 1 + P.nMain)
        + εc (callsT P cp cvk qH qL qS qF) := by
  intro α A qH qL qS qF hA h0
  have s5 := hc _ _ ((claimer_cost W Good hL hp hK hA).map (·.bind (claimOf W)))
  rw [bind_map_left] at s5
  exact sim_of_claim W Good hM F ok hW hL hp hK hop hS hA h0 s5

end Sylvanite.Leak
