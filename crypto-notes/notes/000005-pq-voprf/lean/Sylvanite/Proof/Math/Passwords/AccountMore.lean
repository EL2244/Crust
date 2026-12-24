import Sylvanite.Proof.Math.Passwords.AccountMoreSym
/-! Obliviousness for `more`: the steps of HardenObl.lean. -/
open ENNReal
namespace Sylvanite.Pw.Account
open Final Final.Model Sylvanite.Comp Harden Back Privacy Obl

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {blank : O} {ob : O → Bytes} {Leak : Type}
  (hard : Stretch → Bytes → Bytes → Bytes) {M : Model Bytes H} (S : Scheme Bytes H Leak)
  {X : Uc.Simulator M (ef.world ob blank) Leak} (ver : Bool) (shape : Bytes → Option Shape)
  (A : Adv M Leak More More.Ans Bool)

def Rear.under (s : Rear ℕ ℕ) (d : Bytes) : Rear ℕ ℕ := { s with back.decoy := d, drawn := true }

section
variable {Q : Type} {R : Q → Type} (up : ∀ {β}, (ef.world ob blank).M.Prog β → Comp Q R β)

/-- The game with the decoy secret given by `dc`. -/
noncomputable def realStep (b : Bool) (dc : Comp Q R Bytes) : ∀ q : (M.E ⊕ Bytes) ⊕ (More ⊕ Unit), Rear ℕ ℕ × HS X →
    Comp Q R (SumR (SumR M.RE H) (SumR More.Ans fun _ => List Leak) q × (Rear ℕ ℕ × HS X))
  | .inl q, s => up ((fun o => (o.1, s.1, s.2.1, o.2)) <$> Uc.sim X (.inl q) s.2.2)
  | .inr (.inl q), s => dc >>= fun d =>
      up ((fun o => (o.1.1, o.1.2, o.2)) <$> (Rear.act shape b q (s.1.under d)).sim (hcall hard S X ver) s.2)
  | .inr (.inr _), s => Pure.pure (s.2.1, s)

noncomputable def real (b : Bool) (dc : Comp Q R Bytes) : Comp Q R Bool :=
  Prod.fst <$> A.sim (realStep hard S ver shape @up b dc) ({}, [], X.init, {})

noncomputable def symStepM (hd : Bytes × Bytes → Comp Q R Bytes) : ∀ q : (M.E ⊕ Bytes) ⊕ (More ⊕ Unit), (Sym × Side) × HS X →
    Comp Q R (SumR (SumR M.RE H) (SumR More.Ans fun _ => List Leak) q × ((Sym × Side) × HS X))
  | .inl q, s => up ((fun o => (o.1, s.1, s.2.1, o.2)) <$> Uc.sim X (.inl q) s.2.2)
  | .inr (.inl q), s => (need q s.1.1).elim (Pure.pure []) hd >>= fun h =>
      up ((fun o => (o.1.1, o.1.2, o.2)) <$> (actI shape h q s.1).sim (scall hard S X ver) s.2)
  | .inr (.inr _), s => Pure.pure (s.2.1, s)

noncomputable def symM (hd : Bytes × Bytes → Comp Q R Bytes) : Comp Q R Bool :=
  Prod.fst <$> A.sim (symStepM hard S ver shape @up hd) (({}, [], []), [], X.init, {})

variable {Q' : Type} {R' : Q' → Type}
theorem real_subst (b dc) (g : ∀ q, Comp Q' R' (R q)) : (real hard S ver shape A (X := X) @up b dc).subst g =
    real hard S ver shape A (X := X) (fun c => (up c).subst g) b (dc.subst g) := by
  simp only [real, subst_map, subst_sim]
  congr 2; funext q s
  rcases q with q | q | q
  · rfl
  · exact subst_bind ..
  · rfl

theorem symM_subst (hd) (g : ∀ q, Comp Q' R' (R q)) : (symM hard S ver shape A (X := X) @up hd).subst g =
    symM hard S ver shape A (X := X) (fun c => (up c).subst g) fun a => (hd a).subst g := by
  simp only [symM, subst_map, subst_sim]
  congr 2; funext q s
  rcases q with q | q | q
  · rfl
  · simp only [symStepM, subst_bind]; cases need q _ <;> rfl
  · rfl
end

theorem need_er (q h c) : need q (er h c) = need q c := by
  rcases q with _ | (_ | _ | ⟨_, _ | _, _⟩ | _ | _) | _ | _ | _ <;> rfl

theorem pr_more (ω : Fn0 O) (b) {d : Bytes} (hd : d.length = 32) : PR (ef := ef) (blank := blank) ob ω
    (fun x y _ => x = y) [] (real hard S ver shape A (X := X) (fun c => c) b (.pure d))
    (symM hard S ver shape A (X := X) (fun c => c) (handle (W := ef.world ob blank) b d)) := by
  refine (PR.sim (fun (s : Rear ℕ ℕ × HS X) (t : (Sym × Side) × HS X) l => t.2 = eraseH X s.2 ∧
      ∃ c G, (t.1 = (er s.1.hushed c, s.1.hushed, G) ∧ Got c s.1.got G) ∧ R ob hard ω b s.1.back.decoy l s.2 s.1.back c)
    ?_ A ⟨rfl, {}, [], ⟨rfl, by exact .nil⟩, rfl, rfl, rfl, rfl, .nil, by simp, .nil, rfl, .nil⟩).map fun _ _ _ _ e => e.1
  rintro (q | q | q) ⟨a, s⟩ ⟨_, _⟩ l ⟨rfl, c, G, ⟨rfl, hG⟩, h⟩
  · simp only [realStep, symStepM, eraseH, sim_erase, Functor.map_map]
    refine (PR.of_bis (sim_lists X (.inl q) s.2) l).map ?_
    rintro o _ l' e ⟨rfl, -, -, x, -⟩
    exact ⟨rfl, rfl, c, G, ⟨rfl, hG⟩, h.mono e (has_append (o := []) (by simpa using x))⟩
  · have h' : R ob hard ω b d l s (a.under d).back c := { h with decoy := rfl }
    have k u (hu : ∀ n, need q c = some n → u = hashF (fn ω) 32 "decoy handle" [d, pick b n]) : PR (ef := ef) (blank := blank) ob ω (fun (o : q.Ans × Rear ℕ ℕ × HS X) (o' : q.Ans × (Sym × Side) × HS X) l =>
        o.1 = o'.1 ∧ o'.2.2 = eraseH X o.2.2 ∧ ∃ c G, (o'.2.1 = (er o.2.1.hushed c, o.2.1.hushed, G) ∧ Got c o.2.1.got G) ∧
          R ob hard ω b o.2.1.back.decoy l o.2.2 o.2.1.back c) l
        ((fun o => (o.1.1, o.1.2, o.2)) <$> (Rear.act shape b q (a.under d)).sim (hcall hard S X ver) s)
        ((fun o => (o.1.1, o.1.2, o.2)) <$> (actI shape u q (er a.hushed c, a.hushed, G)).sim (scall hard S X ver) (eraseH X s)) := by
      rw [← er_act shape fun p e => pick b p = pick b e]
      erw [sim_map, Functor.map_map]
      exact (act_run shape hd h' (G := G) hG q u hu).map fun _ _ _ _ e =>
        ⟨e.1, e.2.1, _, _, ⟨by rw [e.2.2.1.1]; rfl, e.2.2.1.2⟩, { e.2.2.2 with decoy := rfl }⟩
    simp only [realStep, symStepM, need_er]
    cases e : need q c with
    | none => exact k [] (by simp [e])
    | some m => exact .right (.inl _) (k _ fun _ e' => by cases e.symm.trans e'; rfl)
  · exact .pure ⟨rfl, rfl, c, G, ⟨rfl, hG⟩, h⟩

theorem act_drawn (b q) (s : Rear ℕ ℕ) : (Rear.act (SK := ℕ) shape b q s).All fun o =>
    o.2.drawn = s.drawn ∧ o.2.back.decoy = s.back.decoy := by
  have bk q : (Back.step (SK := ℕ) shape b q s.back).All (·.2.decoy = s.back.decoy) := by
    rcases q with _ | _ | ⟨_, _ | _, _⟩ | ⟨_, i⟩ | ⟨j, _⟩ <;> simp only [Back.step, Back.begin]
    · exact .map (.of_forall _ fun _ => rfl)
    · split_ifs; exacts [.pure _ rfl, .map (.of_forall _ fun _ => rfl)]
    · split
      · split_ifs; exacts [.pure _ rfl, .map (.of_forall _ fun _ => rfl)]
      · exact .pure _ rfl
    · split_ifs; exacts [.pure _ rfl, .map (.of_forall _ fun _ => rfl)]
    · cases s.back.opened[i]?; exacts [.pure _ rfl, .map (.of_forall _ fun _ => rfl)]
    · refine .map (.of_forall _ fun o => ?_); dsimp only; split <;> rfl
  rcases q with _ | q | ⟨_, i, _⟩ | ⟨_, i, _⟩ | ⟨_, j⟩
  on_goal 5 =>
    simp only [Rear.act]
    cases s.got.lookup j
    exacts [.pure _ ⟨rfl, rfl⟩, .map ((bk (.rekey _ _)).mono fun _ e => ⟨rfl, e⟩)]
  · exact .pure _ ⟨rfl, rfl⟩
  · have k := bk q
    cases q
    case rekey => exact .pure _ ⟨rfl, rfl⟩
    all_goals exact .map (k.mono fun _ e => ⟨rfl, e⟩)
  all_goals
    simp only [Rear.act, Back.begin]
    cases s.back.stored[i]?
    exacts [.pure _ ⟨rfl, rfl⟩, .map (.map (.of_forall _ fun _ => ⟨rfl, rfl⟩))]

/-- The game with its secret in a cell. -/
noncomputable def inCells (b : Bool) : (ef.model blank).Adv (ℕ ⊕ Empty) (SumR (fun _ => Block) RE) Bool :=
  real hard S ver shape A (X := X) (fun c => alone c) b
    (first 32 <$> Model.call (RG := SumR (fun _ => Block) RE) (.inl 0))

theorem hybrid_cells (b) : hybrid hard S X ver (more shape b) A = runP _ (inCells hard S ver shape A (X := X) b) := by
  suffices l : Lift Eq 0 (hybrid hard S X ver (more shape b) A) (runP _ (inCells hard S ver shape A (X := X) b)) by
    simpa [PMF.map_id] using close_zero (l.close (u := id) (v := id) fun _ _ e => e)
  let h : ∀ p : ℕ ⊕ Empty, Log _ (SumR (fun _ => Block) RE) → Comp Pw.X (RX O) (SumR (fun _ => Block) RE p × Log _ _) :=
    fun p L => Comp.coin (ro (unif _) p L)
  let f := realStep hard S ver shape (X := X) (fun c => alone (M := ef.model blank) (RG := SumR (fun _ : ℕ => Block) RE) c) b
    (first 32 <$> Model.call (RG := SumR (fun _ => Block) RE) (.inl 0))
  have e₁ : hybrid hard S X ver (more shape b) A = (ef.model blank).run (Prod.fst <$>
    A.sim (hybStep hard S X ver (more shape b)) (({} : Rear ℕ ℕ), [], X.init, {})) := rfl
  have e₂ : runP _ (inCells hard S ver shape A (X := X) b) = (ef.model blank).run (Prod.fst <$>
      A.sim (fun q s => (fun o => (o.1.1, o.1.2, o.2)) <$> Model.serve h (f q s.1) s.2)
        (({}, [], X.init, {}), [])) := by
    simp only [runP, inCells, real, Model.serve, sim_map, sim_sim, Functor.map_map]; rfl
  rw [e₁, e₂]
  refine run_lift_of fun t => ?_
  simp only [run_map, run_sim]
  erw [run_sim]
  refine Lift.map_iff (Lift.map_iff ((run_lift_zero (fun (x : (Rear ℕ ℕ × HS X) × (ef.model blank).σ)
    (y : ((Rear ℕ ℕ × HS X) × Log (ℕ ⊕ Empty) (SumR (fun _ => Block) RE)) × (ef.model blank).σ) =>
    x.1 = y.1.1 ∧ x.2 = y.2 ∧ (if x.1.1.drawn then some x.1.1.back.decoy else none) = (y.1.2.get (.inl 0)).map (first 32))
    ?_ A ⟨rfl, rfl, rfl⟩).mono (fun _ _ e => e.1) le_rfl))
  rintro q ⟨⟨a, s⟩, t⟩ ⟨⟨_, L⟩, _⟩ ⟨rfl, rfl, e⟩
  dsimp only at e
  have draw : Lift (fun o o' => o = ((a.under (first 32 o'.1.1), s), t) ∧
      o'.2 = t ∧ some (first 32 o'.1.1) = (o'.1.2.get (.inl 0)).map (first 32)) 0
      (Comp.run (ef.model blank).step ((Rear.draw a).sim (hcall hard S X ver) s) t)
      (Comp.run (ef.model blank).step (hon (h (.inl 0) L)) t) := by
    have r : Comp.run (ef.model blank).step (hon (h (.inl 0) L)) t = (ro (unif _) (.inl 0) L).map (·, t) := run_coin ..
    rw [r, ro, Rear.draw]
    obtain ⟨bk, dr, hu, gt⟩ := a
    cases g : L.get (.inl 0) with
    | some x =>
      rw [g] at e
      cases dr
      · cases e
      obtain e : bk.decoy = first 32 x := Option.some.inj e
      simp only [if_true, PMF.pure_map]
      exact Lift.pure ⟨by rw [← e]; rfl, rfl, by rw [g]; rfl⟩
    | none =>
      rw [g] at e
      cases dr
      swap; · cases e
      have l : Comp.run (ef.model blank).step (((fun d => Rear.under ⟨bk, false, hu, gt⟩ d) <$>
          (Comp.ask (R := Call.Ans) (.rand 32) : Hon ℕ ℕ ℕ _)).sim (hcall hard S X ver) s) t =
          (bytes 32).map fun d => ((Rear.under ⟨bk, false, hu, gt⟩ d, s), t) := by
        erw [ask_sim]
        simp only [hcall]
        erw [run_map, run_map, run_coin, PMF.map_comp, PMF.map_comp]; rfl
      simp only [Bool.false_eq_true, if_false]
      erw [l]
      rw [← map_first (by decide), PMF.map_comp, PMF.map_comp, unif_eq]
      exact Lift.of_map _ _ _ fun x _ => ⟨rfl, rfl, by simp [Log.get]⟩
  rcases q with q | q | q <;>
    simp only [compose, f, hybStep, realStep, more, serve_map, serve_bind, serve_call, run_map, PMF.map_comp]
  · generalize Uc.sim X (.inl q) s.2 = p
    erw [serve_alone, run_map, run_map, run_map, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl, e⟩
  · erw [sim_bind, run_map, run_bind, run_bind, run_map, PMF.bind_map, PMF.map_comp, PMF.map_bind, PMF.map_bind]
    refine Final.Lift.bind0 draw ?_
    rintro _ - ⟨⟨x, L'⟩, _⟩ ⟨rfl, rfl, y⟩
    dsimp only [Function.comp]
    erw [serve_alone, run_map, run_map, PMF.map_comp, PMF.map_comp]
    refine Lift.of_map _ _ _ fun o ho => ⟨rfl, rfl, rfl, ?_⟩
    have k := (all_sim (act_drawn shape b q (a.under (first 32 x))) _ s).run _ _ o ho
    exact (show (if o.1.1.2.drawn then some o.1.1.2.back.decoy else none) = _ by rw [k.1, k.2]; rfl).trans y
  · exact Lift.map_iff (Lift.pure ⟨rfl, rfl, rfl, e⟩)

/-- Handles from cells named by `ι`. -/
noncomputable def onCellsM {N : Type} (ι : Bytes × Bytes → N) :
    (ef.model blank).Adv (N ⊕ Empty) (SumR (fun _ => Block) RE) Bool :=
  symM hard S ver shape A (X := X) (fun c => alone c)
    fun a => first 32 <$> Model.call (RG := SumR (fun _ => Block) RE) (.inl (ι a))

theorem onCellsM_via {N N' : Type} (ι : Bytes × Bytes → N) (j : N → N')
    (g : ∀ q : N ⊕ Empty, (ef.model blank).Adv (N' ⊕ Empty) (SumR (fun _ => Block) RE) (SumR (fun _ => Block) RE q))
    (h : ∀ n, g (.inl n) = Model.call (RG := SumR (fun _ => Block) RE) (.inl (j n))) :
    via g (onCellsM hard S ver shape A (X := X) ι) = onCellsM hard S ver shape A (X := X) fun a => j (ι a) := by
  rw [via, onCellsM, symM_subst, onCellsM]
  congr 1
  · funext β c; exact alone_subst c _ fun _ => rfl
  · funext a; erw [subst_map, subst_ask]; exact congrArg _ (h _)

theorem fix_real (b F) : runP _ (via (fixP F) (inCells hard S ver shape A (X := X) b)) =
    (ef.model blank).run (real hard S ver shape A (X := X) (fun c => c) b (.pure (first 32 (F 0)))) := by
  rw [← runP_alone (RP := RE), alone, via, inCells, real_subst]
  erw [real_subst]
  congr 2
  funext β c
  rw [alone_subst c _ fun _ => rfl]; rfl

theorem fix_sym (b F) : runP _ (via (fixP F)
      ((onCellsM hard S ver shape A (X := X) fun a => ((0 : ℕ), pick b a)).subst (keyed _ ins))) =
    (ef.model blank).run (symM hard S ver shape A (X := X) (fun c => c)
      (handle (W := ef.world ob blank) b (first 32 (F 0)))) := by
  rw [← runP_alone (RP := RE), alone, via, onCellsM, symM_subst, symM_subst]
  erw [symM_subst]
  congr 2
  funext β c
  rw [alone_subst c _ fun _ => rfl, alone_subst c _ fun _ => rfl]; rfl

theorem act_unknown (u q) (s : Sym × Side) :
    (actI shape u q s).All fun o => o.2.1.unknown = (need q s.1).toList ++ s.1.unknown := by
  refine .map ?_
  rcases q with _ | q | ⟨_, i, _⟩ | ⟨_, i, _⟩ | ⟨_, j⟩
  on_goal 5 =>
    simp only [actS, rekeyS, Sym.begin]
    cases s.2.2.lookup j
    exacts [.pure _ rfl, .map (.map (.of_forall _ fun _ => rfl))]
  · exact .pure _ rfl
  · have k := step_unknown shape u q s.1
    cases q
    case rekey => exact .pure _ rfl
    all_goals exact .map k
  all_goals
    simp only [actS, Sym.begin]
    cases s.1.stored[i]?
    exacts [.pure _ rfl, .map (.map (.of_forall _ fun _ => rfl))]

theorem matchedM : (pairs (onCellsM hard S ver shape A (X := X) fun a => (a.1, a.2, ())) []).All fun o => Matched o.2 := by
  simp only [pairs, onCellsM, symM, sim_map, sim_sim, Functor.map_map]
  refine .map ((All.sim (fun s : ((Sym × Side) × HS X) × List (Bytes × Bytes) =>
    s.2 = s.1.1.1.unknown ∧ Matched s.2) ?_ A ⟨rfl, by simp [Matched]⟩).mono fun _ e => e.2)
  rintro (q | q | q) ⟨⟨c, s⟩, l⟩ ⟨e₀, m⟩ <;> dsimp only at e₀ m
  · exact .map ((all_pairs (Φ := fun o => o.2.1 = c) (.map (.of_forall _ fun _ => rfl)) _).mono
      fun _ e => by rw [e.2, e.1]; exact ⟨e₀, m⟩)
  · have k := fun u l => all_pairs (RJ := SumR (fun _ : Bytes × Bytes × Unit => Block) RE)
      (All.map (f := fun o : (q.Ans × Sym × Side) × HS X => (o.1.1, o.1.2, o.2))
        (T := fun o : q.Ans × (Sym × Side) × HS X => o.2.1.1.unknown = (need q c.1).toList ++ c.1.unknown)
        (all_sim (act_unknown shape u q c) (scall hard S X ver) s)) l
    simp only [symStepM]
    cases e : need q c.1 with
    | none => exact .map ((k _ _).mono fun _ x => by rw [x.2, x.1, e]; exact ⟨e₀, m⟩)
    | some a =>
      refine .map (.query _ _ fun r => (k _ _).mono fun _ x => ?_)
      rw [x.2, x.1, e]
      have : ∀ u ∈ l, u.1 = a.1 ↔ u.2 = a.2 := by
        rcases q with _ | (_ | _ | ⟨_, _ | _, _⟩ | _ | _) | _ | _ | _ <;> simp only [need, Sym.need, reduceCtorEq] at e
        split_ifs at e with h
        cases e
        simpa [e₀] using h
      refine ⟨by rw [e₀]; rfl, fun x hx y hy => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx <;> rcases List.mem_cons.1 hy with rfl | hy
      · simp
      · exact eq_comm.trans ((this y hy).trans eq_comm)
      · exact this x hx
      · exact m x hx y hy
  · exact .pure _ ⟨e₀, m⟩

theorem cellsM_eq : runP _ (onCellsM hard S ver shape A (X := X) fun a => ((0 : ℕ), pick false a)) =
    runP _ (onCellsM hard S ver shape A (X := X) fun a => ((0 : ℕ), pick true a)) := by
  have sw : ∀ ι : Bytes × Bytes → Bytes, runP _ (onCellsM hard S ver shape A (X := X) fun a => ((0 : ℕ), ι a)) =
      runP _ (onCellsM hard S ver shape A (X := X) fun a => (ι a, ())) := fun ι => by
    rw [← reindex (ι := Sum.map (fun p : Bytes × Unit => ((0 : ℕ), p.1)) id) (RP' := SumR (fun _ : ℕ × Bytes => Block) RE)
      (Function.Injective.sumMap (fun _ _ e => Prod.ext (Prod.mk.inj e).2 rfl) Function.injective_id)
      (fun | .inl _ => id | .inr e => e.elim)
      (by rintro (_ | e); exacts [(PMF.map_id _).trans (unif_eq ..), e.elim]) (onCellsM hard S ver shape A fun a => (ι a, ())),
      onCellsM_via hard S ver shape A (fun a => (ι a, ())) (fun p => ((0 : ℕ), p.1)) _ fun _ => rfl]
  have := rename_arg (RZ := fun _ : Unit => Block) (RP := RE) (matchedM hard S ver shape A (X := X))
  have e₁ := onCellsM_via hard S ver shape A (X := X) (fun a => (a.1, a.2, ())) (fun q => (q.1, q.2.2))
    (byFst (RZ := fun _ : Unit => Block) (RP := RE)) fun _ => rfl
  have e₂ := onCellsM_via hard S ver shape A (X := X) (fun a => (a.1, a.2, ())) Prod.snd
    (bySnd (RZ := fun _ : Unit => Block) (RP := RE)) fun _ => rfl
  have := (congrArg _ e₁).symm.trans (this.trans (congrArg _ e₂))
  rw [sw, sw (pick true)]
  convert this using 2 <;> rfl

theorem actI_cost (p : Price) (u r) {s : Sym × Side} (h : s.1.Small) :
    Sp p (·.2.1.Small) (actI shape u r s) (r.price p) := by
  have small {h c} (e : Sym.Small c) : (er h c).Small := fun j m => by
    obtain ⟨i, lt, x⟩ := List.mem_mapIdx.1 m
    split_ifs at x
    · obtain ⟨y, z, rfl⟩ := Option.map_eq_some_iff.1 x
      exact e y (z ▸ List.getElem_mem lt)
    · exact e j (x ▸ List.getElem_mem lt)
  have bg : ∀ {cf first n} (_ : ∀ w, SpP p (·.2.p.states.length ≤ 2) (first w) n),
      Sp p (·.2.Small) (s.1.begin cf first) n := fun hf =>
    ((web_cost _ _).zb fun w _ => hf w).run.map fun r e j m => by
      rcases List.mem_append.1 m with m | m
      · exact h j m
      · cases r <;> simp [Except.toOption] at m
        exact m ▸ e
  have go : ∀ w r v kd, SpP p (·.2.p.states.length ≤ 2) (Sym.go shape w r 1 v kd) (p.start * 1) :=
    fun _ _ _ _ => (start_cost shape 1 _ _ _ _ le_rfl).map (fun _ x => x.trans one_le_two) le_rfl
  refine SP.map (P := fun o => o.2.1.Small) ?_ (fun _ => small) le_rfl
  rcases r with _ | q | ⟨_, i, _⟩ | ⟨_, i, _⟩ | ⟨cf, j⟩
  on_goal 5 =>
    simp only [actS]
    rcases s.2.2.lookup j with _ | o
    · exact h
    · exact (bg (n := p.start * 2) fun _ => (SpP.enrolment ..).zb fun _ e => (SpP.check ..).zb fun _ _ =>
        (start_cost shape 2 _ _ _ _ e).map (fun _ x => x) le_rfl).map (fun _ e => e) le_rfl
  · exact h
  · have k := Sym.step_cost shape p u q h
    cases q
    case rekey => exact h
    all_goals exact k.map (fun _ e => e) le_rfl
  all_goals
    simp only [actS, More.price]
    cases s.1.stored[i]?
    · exact h
  · exact (bg fun _ => (SpP.lift _).zb fun _ _ => go ..).map (fun _ e => e) (by omega)
  · exact (bg fun _ => go ..).map (fun _ e => e) (by omega)

/-! ### Costs and the hybrid bound -/
variable {a c qH q : ℕ}
  (hX : ∀ r s, (X.step r s).Cost (Sum.elim (Sum.elim (ef.world ob blank).M.cost fun _ => 1) fun _ => 1)
    (Sum.elim (fun r => a * Sum.elim M.cost (fun _ => 1) r) (fun _ => c) r))
  (hH : Model.Hashes A qH) (hq : Calls A (Sum.elim (fun _ => 1) fun _ => 0) q)

include hH hq in
theorem advM_cost : A.Cost (Sum.elim (fun r => a * Sum.elim M.cost (fun _ => 1) r)
    (Sum.elim (More.price (price c)) fun _ => 0)) (a * qH + (2 * c + 6) * q) :=
  ((Cost.smul a hH).add (Cost.smul (2 * c + 6) hq)).mono_weight (by
    rintro (r | (_ | (_ | _ | _ | _ | _) | _ | _ | _) | r) <;> simp [More.price, Blind.cost, price] <;> omega)

include hX hH hq in
theorem real_cost (b) (d : Bytes) : SCost (Sum.elim (ef.model blank).cost fun _ => 1)
    (real hard S ver shape A (X := X) (fun c => c) b (.pure d)) (a * qH + (2 * c + 6) * q) := by
  refine (SP.sim (fun s : Rear ℕ ℕ × HS X => s.1.back.shop.Small ∧ Single s.2.2.2) (fit := fun _ _ => True) ?_
    (.of_cost (advM_cost A hH hq)) ⟨⟨by simp, by simp⟩, by simp [Single]⟩).map (fun _ _ => trivial) le_rfl
  rintro (r | r | r) s h
  · exact ((simCosts hX).sim _ _).map (fun _ e => ⟨trivial, h.1, by simpa [Single, e] using h.2⟩) le_rfl
  · exact SP.map (party_cost hard S ver (simCosts hX) covers (Rear.act_cost shape _ b r (s := s.1.under d) h.1) h.2)
      (fun _ e => ⟨trivial, e⟩) le_rfl
  · exact SP.pure' ⟨trivial, h⟩

include hX hH hq in
theorem cellsM_hashes {N} (ι : Bytes × Bytes → N) :
    Model.Hashes (onCellsM hard S ver shape A (X := X) ι).prune (a * qH + (2 * c + 6) * q) := by
  refine SP.prune (P := fun _ => True) ((SP.sim (fun s : (Sym × Side) × HS X => s.1.1.Small ∧ Single s.2.2.2)
    (fit := fun _ _ => True) ?_ (.of_cost (advM_cost A hH hq)) ⟨by simp [Sym.Small], by simp [Single]⟩).map
    (fun _ _ => trivial) le_rfl)
  rintro (r | r | r) s h
  · exact sp_alone (((simCosts hX).sim _ _).map (fun _ e => ⟨trivial, h.1, by simpa [Single, e] using h.2⟩) le_rfl)
  · refine SP.bind (P := fun _ => True) (m := 0) ?_ fun u _ => sp_alone
      (SP.map (SP.sim (fun s : HS X => Single s.2.2) (scall_cost hard S ver hX)
        (actI_cost shape (price c) u r h.1) h.2) (fun _ e => ⟨trivial, e⟩) le_rfl)
    cases need r _; exacts [trivial, (SP.ask _).map (fun _ _ => trivial) le_rfl]
  · exact SP.pure' ⟨trivial, h⟩

include hq in
theorem cellsM_calls {N} (ι : Bytes × Bytes → N) :
    Calls (onCellsM hard S ver shape A (X := X) ι).prune (Sum.elim (fun _ => 1) fun _ => 0) q := by
  have z := fun {β} (p : (ef.model blank).Prog β) => sp_alone (RG := SumR (fun _ : N => Block) RE)
    (u := Sum.elim (fun _ => 1) fun _ => 0) (SP.of_cost (fit := fun _ _ => True) (Cost.zero p))
  refine SP.prune (P := fun _ => True) ((SP.sim (fun _ => True) (fit := fun _ _ => True) ?_
    (.of_cost hq) trivial).map (fun _ _ => trivial) le_rfl)
  rintro (r | r | r) s -
  · exact (z _).mono fun _ _ => ⟨trivial, trivial⟩
  · refine SP.bind (P := fun _ => True) (m := 1) ?_ (fun u _ => (z _).mono fun _ _ => ⟨trivial, trivial⟩) le_rfl
    cases need r _; exacts [trivial, (SP.ask _).map (fun _ _ => trivial) le_rfl]
  · exact SP.pure' ⟨trivial, trivial⟩

variable {L : Loss} (hL : Laws (ef.model blank) L) {lossP} (hP : CollP (ef.model blank) ob lossP)
include hX hH hq hL hP

theorem sideM_close (b) : Close (loss L lossP (a * qH + (2 * c + 6) * q) q) (hybrid hard S X ver (more shape b) A)
    (runP _ (onCellsM hard S ver shape A (X := X) fun a => ((0 : ℕ), pick b a))) := by
  have k := hL.keys ins (first 32) (1 / 2 ^ 256)
    (fun r a r' a' e => by simpa [ins, and_comm] using e) (fun k => pr_first (by decide) k) _ _ _
    (cellsM_hashes hard S ver shape A hX hH hq fun a => ((0 : ℕ), pick b a))
    (cellsM_calls hard S ver shape A hq fun a => ((0 : ℕ), pick b a))
  rw [runP_subst_prune, runP_prune] at k
  refine Close.trans ?_ k
  rw [hybrid_cells]
  have len (x : Block) : (first 32 x).length = 32 := length_bytes (by
    rw [← map_first (by decide)]; exact (PMF.mem_support_map_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, rfl⟩)
  have z (F : ℕ → Block) : Close (L.coll (a * qH + (2 * c + 6) * q) + lossP (a * qH + (2 * c + 6) * q) +
      L.search (a * qH + (2 * c + 6) * q) (1 / 2 ^ num(digestBits))) (runP _ (via (fixP F) (inCells hard S ver shape A (X := X) b)))
      (runP _ (via (fixP F) ((onCellsM hard S ver shape A (X := X) fun a => ((0 : ℕ), pick b a)).subst (keyed _ ins)))) := by
    rw [fix_real, fix_sym]
    exact (close_of_pr fun ω => pr_more hard S ver shape A (X := X) ω b (len (F 0))).mono
      (bad_le hL hP (real_cost hard S ver shape A hX hH hq b _))
  exact fun E => ⟨fix_le fun F => (z F E).1, fix_le fun F => (z F E).2⟩

theorem more_hybrid : adv (hybrid hard S X ver (more shape false) A) (hybrid hard S X ver (more shape true) A)
    ≤ 2 * loss L lossP (a * qH + (2 * c + 6) * q) q := by
  have h₀ := sideM_close hard S ver shape A hX hH hq hL hP false
  rw [cellsM_eq] at h₀
  exact adv_le_of_close ((h₀.trans (sideM_close hard S ver shape A hX hH hq hL hP true).symm).mono (two_mul _).ge)

end Sylvanite.Pw.Account
