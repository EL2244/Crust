import Freshet.Dealing.Proof.LazyViews.Steps
import Freshet.Dealing.Proof.LazyViews.FinalizeShare
/-! # The finalize vote

The lazy game and the views game make the same calls for a finalize vote: the digest and the checks, and after a passing
test the salt, the challenge, the tags, the check and the pad. The reduction reads the first of these again, and repairs the
row and the ciphertext. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {a : Rho × Mat} {m : Marks G} {σ : Joint G} {κ : Fin G.U} {l : Party G} {α β γ δ : Type}
namespace Finalize

/-! ## Programs that have run -/
section Ran
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
theorem ro_keeps (p : Prog Z V α) (T : (z : Z) → Option (V z)) :
    ∀ r ∈ (lawWith (ro ν) p T).support, ∀ z v, T z = some v → r.2 z = some v :=
  lawWith_inv (Inv := fun T' : (z : Z) → Option (V z) => ∀ z v, T z = some v → T' z = some v)
    (fun x T' hT r hr z v e => by
      obtain ⟨h1, h2⟩ := mem_ro ν hr
      rw [h1]
      by_cases hz : z = x
      · subst hz; rw [update_self, h2 v (hT z v e)]
      · rw [update_of_ne hz]; exact hT z v e) p fun _ _ e => e
/-- A program with no draw gives its result again on the last table. -/
theorem eval_of_mem {p : Prog Z V α} (hp : NoDraw p) (T : (z : Z) → Option (V z)) :
    ∀ r ∈ (lawWith (ro ν) p T).support, Eval r.2 p r.1 := by
  induction p generalizing T with
  | ret x => intro r hr; rw [mem_lawWith_pure.1 hr]; rfl
  | draw => exact hp.elim
  | ask z k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    refine ⟨y.1, ro_keeps ν _ _ r hb z y.1 ?_, ih y.1 (hp y.1) y.2 r hb⟩
    rw [(mem_ro ν hy).1, update_self]
end Ran

/-! ## A step of the views game, read by read -/
/-- The rest of a step of the views game, followed by the reduction's program `K` on its reply. -/
def runV (a : Rho × Mat) (q : Views.O G.views (β × Views.State G.views)) (K : β → SM G δ) (R : Sim G) (TV : TabV G) :
    PMF ((δ × Sim G) × World G) := (lawWith roV q TV).bind fun r => runR a (K r.1.1) R (r.1.2, r.2)
theorem runR_liftV_bind (mv : VMove G) (K : mv.Reply → SM G δ) (R : Sim G) (VS : Views.State G.views) (TV : TabV G) :
    runR a (liftV mv >>= K) R (VS, TV) = runV a (bareStep a mv VS) K R TV := by
  rw [runR_bind, runR_liftV, hV_eq]
  simp only [PMF.bind_map, runV, Function.comp_def]
theorem runV_bind (p : Views.O G.views α) (k : α → Views.O G.views (β × Views.State G.views)) (K : β → SM G δ)
    (R : Sim G) (TV : TabV G) : runV a (p >>= k) K R TV = (lawWith roV p TV).bind fun r => runV a (k r.1) K R r.2 := by
  simp only [runV, lawWith_seq, PMF.bind_bind]
theorem runV_pure (x : β) (VS : Views.State G.views) (K : β → SM G δ) (R : Sim G) (TV : TabV G) :
    runV a (pure (x, VS)) K R TV = runR a (K x) R (VS, TV) := PMF.pure_bind _ _
/-- The lazy game's program against the rest of a step of the views game and the reduction's program on its reply. -/
def BothV (a : Rho × Mat) (σ : Joint G) (p : LM G α) (q : Views.O G.views (β × Views.State G.views)) (K : β → SM G δ)
    (Q : α → δ → Joint G → Prop) : Prop :=
  Cpl (fun r r' => Q r.1.1 r'.1.1 (Joint.after r r')) (runL p σ.L σ.TL) (runV a q K σ.R σ.TV)
/-- Both sides read the views game's oracles by one program. -/
theorem BothV.read (hG : G.Valid) (h : Link κ m σ) (hex : ∀ z, ¬ m.ex z) (p : Views.O G.views α) (hp : NoDraw p)
    {f : α → LM G γ} {k : α → Views.O G.views (β × Views.State G.views)} {K : β → SM G δ} {Q : γ → δ → Joint G → Prop}
    (next : ∀ x σ', Link κ m σ' → Reads σ σ' → σ'.R = σ.R → Eval σ'.TV p x → BothV a σ' (f x) (k x) K Q) :
    BothV a σ (lRun (p.via emb) >>= f) (p >>= k) K Q := by
  have c := both_run (a := a) hG h hex (p.via emb) (calls_emb p)
  unfold Both at c
  rw [runR_runO_emb, ← PMF.map_id (runL _ _ _)] at c
  have c' := Cpl.supp (Coupled.of_map c)
  unfold BothV
  rw [runL_bind, runV_bind]
  refine Cpl.bind c' fun r r' e => ?_
  obtain ⟨⟨e1, e2, e3, -⟩, -, e4⟩ := e
  have e1' : r.1.1 = r'.1 := e1
  have := next r.1.1 ⟨r.1.2, r.2, σ.R, σ.VS, r'.2⟩ e2 e3 rfl (e1' ▸ eval_of_mem _ hp _ r' e4)
  rw [← e1']
  exact this
theorem runR_ask_g {R : Sim G} {VS : Views.State G.views} {TV : TabV G} {z : Views.GIn G.views} {v : z.Ans}
    (h : TV (.g z) = some v) (K : z.Ans → SM G δ) : runR a (ask (.g z) >>= K) R (VS, TV) = runR a (K v) R (VS, TV) := by
  refine (runR_liftV_bind (.oracle z) K R VS TV).trans ?_
  show ((roV (.g z) TV).bind _).bind _ = _
  rw [show roV (.g z) TV = PMF.pure (v, TV) from ro_some _ h, PMF.pure_bind]
  exact PMF.pure_bind _ _
theorem runR_ask_h {R : Sim G} {VS : Views.State G.views} {TV : TabV G} {x : Bytes} {v : Out}
    (h : TV (.h x) = some v) (K : Out → SM G δ) : runR a (ask (.h x) >>= K) R (VS, TV) = runR a (K v) R (VS, TV) := by
  refine (runR_liftV_bind (.hash x) K R VS TV).trans ?_
  show ((roV (.h x) TV).bind _).bind _ = _
  rw [show roV (.h x) TV = PMF.pure (v, TV) from ro_some _ h, PMF.pure_bind]
  exact PMF.pure_bind _ _

/-! ## The reads of a finalize vote -/
/-- The digest, and the check of each party at the notarization's polynomial. -/
def headV (tab : Dig) (M : Bytes) (φ : Row G) : Views.O G.views (Dig × (Party G → Fin 32 → Fin 256)) := do
  let dig ← Views.hashG (.digest (List.ofFn tab ++ M))
  let hs ← each G.N fun j => Views.hashG (St := G.views) (.check dig j (Locks.evalRow φ (G.x j)))
  pure (dig, hs)
set_option maxRecDepth 4000 in
/-- What the reads after a passing test give: the salt, four values of `H`, the tags, the check and the pad. -/
structure TailOut (G : Setting) where
  (salt : Core.Salt) (h0 h1 h2 h3 : Out) (tags : Party G → G.Tag) (check : Fin 24 → Fin 256) (pad : Share G)
/-- The reads after a passing test, at the party's column `col`. -/
def tailV (pk : PK) (dig : Dig) (M : Bytes) (φ : Row G) (w1 : Vec 6 (ZMod 16)) (l : Party G) (col : G.F → G.F) :
    Views.O G.views (TailOut G) := do
  let salt ← Views.hashG (St := G.views) (.salt dig φ)
  let h0 ← Views.hashH pk.encode
  let h1 ← Views.hashH (take 64 h0 ++ Core.formatted salt M)
  let h2 ← Views.hashH (take 64 h1 ++ w1Encode w1)
  let h3 ← Views.hashH (take 48 h2)
  let tags ← each G.N fun j => Views.hashG (St := G.views) (.tag dig true l j (col (G.x j)))
  let check ← Views.hashG (St := G.views) (.key dig l (col 0))
  let pad ← Views.hashG (St := G.views) (.pad dig l (col 0))
  pure ⟨salt, h0, h1, h2, h3, tags, check, pad⟩
theorem noDraw_hashG (z : Views.GIn G.views) : NoDraw (Views.hashG z) := fun _ => trivial
theorem noDraw_hashH (x : Bytes) : NoDraw (Views.hashH (St := G.views) x) := fun _ => trivial
theorem noDraw_headV (tab : Dig) (M : Bytes) (φ : Row G) : NoDraw (headV (G := G) tab M φ) :=
  noDraw_bind (noDraw_hashG _) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_hashG _) fun _ => trivial
theorem noDraw_tailV (pk : PK) (dig : Dig) (M : Bytes) (φ : Row G) (w1 : Vec 6 (ZMod 16)) (l : Party G)
    (col : G.F → G.F) : NoDraw (tailV pk dig M φ w1 l col) :=
  noDraw_bind (noDraw_hashG _) fun _ => noDraw_bind (noDraw_hashH _) fun _ => noDraw_bind (noDraw_hashH _) fun _ =>
    noDraw_bind (noDraw_hashH _) fun _ => noDraw_bind (noDraw_hashH _) fun _ =>
    noDraw_bind (noDraw_each fun _ => noDraw_hashG _) fun _ => noDraw_bind (noDraw_hashG _) fun _ =>
    noDraw_bind (noDraw_hashG _) fun _ => trivial
theorem each_then {Q : Type} {R : Q → Type} {n : ℕ} (f : Fin n → Prog Q R α) (g : Fin n → α → β) :
    each n (fun i => f i >>= fun x => pure (g i x)) = each n f >>= fun v => pure fun i => g i (v i) := by
  simp only [bind_pure_comp]; exact each_map f g

/-- The lazy game's finalize vote, once its records allow it. -/
theorem act_finalize {s : State G} {v n : Fin G.V} {M : Bytes} {φ : Row G} {listed : Finset (Party G)}
    {chks : Party G → Fin 32 → Fin 256} {d : Deal G} {tab : Dig} {ent : Fin G.V → Option (Fin G.V × Vec 6 (ZMod 16))}
    {π : Plan G} {t : Vec 6 Fq} {w1 : Vec 6 (ZMod 16)} (h1 : (s.proc κ l).deal = some d)
    (h2 : (s.proc κ l).table = some (tab, ent)) (h3 : (s.proc κ l).plan = some π)
    (h4 : (s.proc κ l).keys (keyOf v) = some t) (h5 : ent v = some (n, w1))
    (hc : s.HoldsDeal κ l d ∧ G.view M = G.global κ v ∧ (s.proc κ l).v3 v = none) :
    act s κ l a (.finalize v M φ listed chks) = (headV tab M φ).via emb >>= fun x =>
      if listed.card = G.N - G.f ∧ (∀ j ∈ listed, chks j = x.2 j) ∧
          ∀ j ∈ listed, j ∉ G.C → (s.proc κ j).v1 v = some (M, x.1, chks j) then
        ownRow s κ l d v 3 >>= fun row => match row with
          | some r => (tailV (PK.of a t) x.1 M φ w1 l ((s.proc κ l).column d v 3)).via emb >>= fun y =>
            pure (some ⟨fun z => Locks.evalRow r z, y.tags, y.check,
              (∑ i, rot (π.rot n i) ((s.proc κ l).packed (π.place (.inr n) i).1 (π.place (.inr n) i).2) +
                scale (sampleInBall y.h3) (∑ i, (s.proc κ l).packed (π.place (.inl (keyOf v)) i).1
                  (π.place (.inl (keyOf v)) i).2)) + y.pad⟩,
              s.put κ l { s.proc κ l with v3 := update (s.proc κ l).v3 v (some M) })
          | none => pure (none, s)
      else pure (none, s) := by
  simp only [act, h1, h2, h3, h4, h5, if_pos hc, headV, tailV, via_bind, via_pure, via_each, Views.hashG, Views.hashH,
    via_call, emb, each_then, digest, challengeOf, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, decide_eq_true_eq]
  refine congrArg _ (funext fun dig => congrArg _ (funext fun x => ?_))
  by_cases c : listed.card = G.N - G.f ∧ (∀ j ∈ listed, chks j = x j) ∧
      ∀ j ∈ listed, j ∉ G.C → (s.proc κ j).v1 v = some (M, dig, chks j)
  · refine (if_pos c).trans (Eq.trans ?_ (if_pos c).symm)
    refine congrArg _ (funext fun row => ?_)
    cases row
    · rfl
    · dsimp only
      refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
        congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_)))))
      exact congrFun (congrArg bind (via_each emb fun j => call (Views.Point.g (St := G.views)
        (.tag dig true l j ((s.proc κ l).column d v 3 (G.x j))))).symm) _
  · exact (if_neg c).trans (if_neg c).symm
/-- The views game's finalize vote, once its records allow it. -/
theorem step_finalize {VS : Views.State G.views} {w : ℕ} {b M : Bytes} {φ : Row G} {listed : Finset (Party G)}
    {chks : Party G → Fin 32 → Fin 256} {P : Fin 4 → G.F → G.F → G.F} {key : Views.Key G.views} {tab : Dig}
    {ent : Fin G.L → Option (Fin G.L × Vec 6 (ZMod 16))} {n : Fin G.L} {w1 : Vec 6 (ZMod 16)} {nn : Views.Nonce G.views}
    (h1 : VS.locks w = some P) (h2 : VS.keys (w / G.views.L) = some key) (h3 : VS.tabs l (w / G.views.L) = some (tab, ent))
    (h4 : Views.entAt (St := G.views) ent w = some (n, w1)) (h5 : VS.nonces (w / G.views.L) n = some nn)
    (hc : l ∉ G.C ∧ G.views.view b = w ∧ VS.v3 l w = none) (hb : G.views.body b = M) :
    bareStep a (.finalize l w b φ listed chks) VS = headV tab M φ >>= fun x =>
      if listed.card = G.N - G.f ∧ (∀ j ∈ listed, chks j = x.2 j) ∧
          ∀ j ∈ listed, j ∉ G.C → VS.v1 j w = some (b, x.1, chks j) then
        tailV (PK.of a key.t) x.1 M φ w1 l (fun z => P 3 z (G.x l)) >>= fun y =>
          pure (some ⟨fun z => P 3 (G.x l) z, y.tags, y.check,
            (rot nn.g (Views.shareOf (modq nn.y.1) nn.coins l) +
              scale (sampleInBall y.h3) (rot key.r (Views.shareOf (modq key.s.1) key.coins l))) + y.pad⟩,
            { VS with v3 := update VS.v3 l (update (VS.v3 l) w (some b)) })
      else pure (none, VS) := by
  subst hb
  obtain ⟨ny, ng, nc⟩ := nn
  have hc' : l ∉ G.views.C ∧ G.views.view b = w ∧ VS.v3 l w = none := hc
  simp only [bareStep, finalizeAt, h1, h2, h3, h4, h5, Views.passes, headV, tailV, each_then, digest, challengeOf,
    LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine (if_pos hc').trans ?_
  refine congrArg _ (funext fun dig => congrArg _ (funext fun x => ?_))
  by_cases c : listed.card = G.N - G.f ∧ (∀ j ∈ listed, chks j = x j) ∧
      ∀ j ∈ listed, j ∉ G.C → VS.v1 j w = some (b, dig, chks j)
  · exact (if_pos c).trans (Eq.trans rfl (if_pos c).symm)
  · exact (if_neg c).trans (if_neg c).symm

theorem runL_ownRow (s : State G) (d : Deal G) (v : Fin G.V) (k : Fin 4) (f : Option (Row G) → LM G α) (L : LState G)
    (TL : TabL G) : runL (lRun (ownRow s κ l d v k) >>= f) L TL =
      runL (f (if l ∈ d.base then some (((L.rows κ l).getD fun _ _ _ => 0) v k)
        else ((s.proc κ l).rows).map fun r => r v k)) L TL := by
  unfold ownRow
  by_cases h : l ∈ d.base
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl

/-- The reduction's reads after the views game's vote are those that the vote made. -/
theorem runR_replay {R : Sim G} {VS : Views.State G.views} {TV : TabV G} {tab : Dig} {M : Bytes} {φ : Row G} {dig : Dig}
    {pk : PK} {w1 : Vec 6 (ZMod 16)} {col : G.F → G.F} {y : TailOut G}
    (e0 : TV (.g (.digest (List.ofFn tab ++ M))) = some dig) (e : Eval TV (tailV pk dig M φ w1 l col) y)
    (K : (Fin 256 → ℤ) → SM G δ) :
    runR a (do
      let dig ← ask (.g (.digest (List.ofFn tab ++ M)))
      let salt ← ask (.g (.salt dig φ))
      let mu ← digest (fun x => ask (.h x)) pk (Core.formatted salt M)
      let x ← challengeOf (fun x => ask (.h x)) mu w1
      K x.2) R (VS, TV) = runR a (K (sampleInBall y.h3)) R (VS, TV) := by
  unfold tailV at e
  obtain ⟨salt, e1, e⟩ := eval_bind.1 e
  obtain ⟨h0, e2, e⟩ := eval_bind.1 e
  obtain ⟨h1, e3, e⟩ := eval_bind.1 e
  obtain ⟨h2, e4, e⟩ := eval_bind.1 e
  obtain ⟨h3, e5, e⟩ := eval_bind.1 e
  obtain ⟨tags, -, e⟩ := eval_bind.1 e
  obtain ⟨check, -, e⟩ := eval_bind.1 e
  obtain ⟨pad, -, e⟩ := eval_bind.1 e
  obtain rfl := eval_pure.1 e
  simp only [digest, challengeOf, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  exact (runR_ask_g e0 _).trans ((runR_ask_g (eval_call.1 e1) _).trans ((runR_ask_h (eval_call.1 e2) _).trans
    ((runR_ask_h (eval_call.1 e3) _).trans ((runR_ask_h (eval_call.1 e4) _).trans (runR_ask_h (eval_call.1 e5) _)))))

/-! ## The step -/
/-- The end of a step of the lazy game: the new processes are recorded. -/
def endL (r : α × State G) : LM G α := do
  modify fun st => { st with s := r.2 }
  pure r.1
/-- What the reduction does with the views game's reply. -/
def afterVote (a : Rho × Mat) (κ : Fin G.U) (l : Party G) (v n : Fin G.V) (M : Bytes) (φ : Row G) (sm : Sim G) (d : Deal G)
    (tab : Dig) (π : Plan G) (t : Vec 6 Fq) (w1 : Vec 6 (ZMod 16)) :
    Option (Views.Vote3 G.views) → SM G (Option (Views.Vote3 G.views))
  | some vote => do
    let dig ← ask (.g (.digest (List.ofFn tab ++ M)))
    let salt ← ask (.g (.salt dig φ))
    let mu ← digest (fun x => ask (.h x)) (PK.of a t) (Core.formatted salt M)
    let x ← challengeOf (fun x => ask (.h x)) mu w1
    modifyL fun st => { st with s := st.s.put κ l { (st.s.proc κ l) with v3 := update (st.s.proc κ l).v3 v (some M) } }
    pure (some ⟨fun y => (show G.F from vote.row y) + Locks.evalRow (rowShift sm.l κ d v 3 l) y, vote.tags, vote.check,
      vote.ct + repair sm.l κ π l (.inr n) (sm.coinsN κ n) (π.rot n) +
        scale x.2 (repair sm.l κ π l (.inl (keyOf v)) (sm.coinsK κ (keyOf v)) fun _ => 0)⟩)
  | none => pure none
/-- The list of parties that the reduction passes on: none if the party has no row. -/
def shownList (κ : Fin G.U) (l : Party G) (sm : Sim G) (d : Deal G) (listed : Finset (Party G)) : Finset (Party G) :=
  if l ∈ d.base ∨ (sm.l.s.proc κ l).rows.isSome then listed else ∅
/-- The reduction's finalize vote, after the draws and with its records up to date. -/
def finTail (a : Rho × Mat) (κ : Fin G.U) (l : Party G) (v : Fin G.V) (M : Bytes) (φ : Row G) (listed : Finset (Party G))
    (chks : Party G → Fin 32 → Fin 256) (sm : Sim G) : SM G (Option (Views.Vote3 G.views)) :=
  match (sm.l.s.proc κ l).deal, (sm.l.s.proc κ l).table, (sm.l.s.proc κ l).plan, (sm.l.s.proc κ l).keys (keyOf v) with
  | some d, some (tab, ent), some π, some t =>
    match ent v with
    | none => pure none
    | some (n, w1) =>
      if sm.l.s.HoldsDeal κ l d ∧ G.view M = G.global κ v ∧ (sm.l.s.proc κ l).v3 v = none then
        liftV (.finalize l (G.index κ v) (Names.named κ M) φ (shownList κ l sm d listed) chks) >>=
          afterVote a κ l v n M φ sm d tab π t w1
      else pure none
  | _, _, _, _ => pure none
theorem simFinalize_eq (v : Fin G.V) (M : Bytes) (φ : Row G) (listed : Finset (Party G))
    (chks : Party G → Fin 32 → Fin 256) : simFinalize a κ l v M φ listed chks = (do
      ensureSessionV κ
      ensureTabled a κ
      syncV κ
      let sm ← get
      finTail a κ l v M φ listed chks sm) := by
  unfold simFinalize
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
    congrArg _ (funext fun sm => ?_))))
  unfold finTail
  dsimp only
  rcases (sm.l.s.proc κ l).deal with _ | d
  · rfl
  rcases (sm.l.s.proc κ l).table with _ | ⟨tab, ent⟩
  · rfl
  rcases (sm.l.s.proc κ l).plan with _ | π
  · rfl
  rcases (sm.l.s.proc κ l).keys (keyOf v) with _ | t
  · rfl
  dsimp only
  rcases ent v with _ | ⟨n, w1⟩
  · rfl
  dsimp only
  refine if_congr Iff.rfl (congrArg _ (funext fun rep => ?_)) rfl
  cases rep <;> rfl
theorem both_of_bothV {mv : VMove G} {q : Views.O G.views (mv.Reply × Views.State G.views)} {p : LM G α}
    {K : mv.Reply → SM G δ} {Q : α → δ → Joint G → Prop} (e : bareStep a mv σ.VS = q)
    (h : BothV a σ p q K Q) : Both a σ p (liftV mv >>= K) Q := by
  unfold Both; rw [runR_liftV_bind, e]; exact h
theorem both_synced {x : Ask G} {g : Sim G → SM G δ} {Q : Option x.Value → δ → Joint G → Prop}
    (h : Both a (σ.sync κ) (lRun (act (σ.sync κ).L.s κ l a x) >>= endL) (g (σ.sync κ).R) Q) :
    Both a σ (lAct κ a l x) (syncV κ >>= fun _ => get >>= g) Q := h

theorem both_refuse (h : Rel κ σ) : Both a σ (lRun (pure ((none : Option α), σ.L.s)) >>= endL) (pure none) (Good κ) :=
  Cpl.pure (.inr ⟨rfl, h⟩)
theorem bothV_refuse (h : Rel κ σ) {s : State G} {VS : Views.State G.views} (hs : σ.L.s = s) (hv : σ.VS = VS)
    {K : Option α → SM G (Option α)} (hK : K none = pure none) :
    BothV a σ (lRun (pure ((none : Option α), s)) >>= endL) (pure (none, VS)) K (Good κ) := by
  subst hs hv
  unfold BothV
  rw [runV_pure, hK]
  exact both_refuse h
theorem runR_afterVote {R sm : Sim G} {VS : Views.State G.views} {TV : TabV G} {tab : Dig} {M : Bytes} {φ : Row G}
    {dig : Dig} {t : Vec 6 Fq} {w1 : Vec 6 (ZMod 16)} {col : G.F → G.F} {y : TailOut G} {v n : Fin G.V} {d : Deal G}
    {π : Plan G} (e0 : TV (.g (.digest (List.ofFn tab ++ M))) = some dig)
    (e : Eval TV (tailV (PK.of a t) dig M φ w1 l col) y) (vote : Views.Vote3 G.views) :
    runR a (afterVote a κ l v n M φ sm d tab π t w1 (some vote)) R (VS, TV) = PMF.pure
      ((some ⟨fun z => (show G.F from vote.row z) + Locks.evalRow (rowShift sm.l κ d v 3 l) z, vote.tags, vote.check,
        vote.ct + repair sm.l κ π l (.inr n) (sm.coinsN κ n) (π.rot n) +
          scale (sampleInBall y.h3) (repair sm.l κ π l (.inl (keyOf v)) (sm.coinsK κ (keyOf v)) fun _ => 0)⟩,
        { R with l := { R.l with s := R.l.s.put κ l { R.l.s.proc κ l with v3 := update (R.l.s.proc κ l).v3 v (some M) } } }),
        VS, TV) :=
  runR_replay e0 e fun c => do
    modifyL fun st => { st with s := st.s.put κ l { (st.s.proc κ l) with v3 := update (st.s.proc κ l).v3 v (some M) } }
    pure (some (⟨fun y => (show G.F from vote.row y) + Locks.evalRow (rowShift sm.l κ d v 3 l) y, vote.tags, vote.check,
      vote.ct + repair sm.l κ π l (.inr n) (sm.coinsN κ n) (π.rot n) +
        scale c (repair sm.l κ π l (.inl (keyOf v)) (sm.coinsK κ (keyOf v)) fun _ => 0)⟩ : Views.Vote3 G.views))
theorem runL_end (r : α × State G) (L : LState G) (TL : TabL G) :
    runL (lRun (pure r) >>= endL) L TL = PMF.pure ((r.1, { L with s := r.2 }), TL) := rfl
/-- The vote is sent and recorded on both sides. -/
theorem bothV_vote (hG : G.Valid) (h : Rel κ σ) {s : State G} {VS : Views.State G.views} (hs : σ.L.s = s) (hv : σ.VS = VS)
    {sm : Sim G} {tab : Dig} {M : Bytes} {φ : Row G} {dig : Dig} {t : Vec 6 Fq} {w1 : Vec 6 (ZMod 16)} {col : G.F → G.F}
    {y : TailOut G} {v n : Fin G.V} {d : Deal G} {π : Plan G} (hk : (σ.L.s.proc κ l).keys (keyOf v) ≠ none)
    (e0 : σ.TV (.g (.digest (List.ofFn tab ++ M))) = some dig) (e : Eval σ.TV (tailV (PK.of a t) dig M φ w1 l col) y)
    {row row' : G.F → G.F} {tags : Party G → G.Tag} {check : Fin 24 → Fin 256} {ct ct' : Share G}
    (hrow : row = fun z => row' z + Locks.evalRow (rowShift sm.l κ d v 3 l) z)
    (hct : ct = ct' + repair sm.l κ π l (.inr n) (sm.coinsN κ n) (π.rot n) +
      scale (sampleInBall y.h3) (repair sm.l κ π l (.inl (keyOf v)) (sm.coinsK κ (keyOf v)) fun _ => 0)) :
    BothV a σ (lRun (pure (some (⟨row, tags, check, ct⟩ : Views.Vote3 G.views),
        s.put κ l { s.proc κ l with v3 := update (s.proc κ l).v3 v (some M) })) >>= endL)
      (pure (some (⟨row', tags, check, ct'⟩ : Views.Vote3 G.views),
        { VS with v3 := update VS.v3 l (update (VS.v3 l) (G.index κ v) (some (Names.named κ M))) }))
      (afterVote a κ l v n M φ sm d tab π t w1) (Good κ) := by
  subst hs hv hrow hct
  unfold BothV
  rw [runV_pure, runR_afterVote e0 e, runL_end]
  exact Cpl.pure (.inr ⟨rfl, rel_v3 hG h v M hk⟩)

theorem finalize_core (hG : G.Fit) (h : Rel κ σ) (hl : l ∉ G.C) (rs : SessReady κ σ) (sL : Synced κ σ.L)
    (sR : Synced κ σ.R.l) (v : Fin G.V) (M : Bytes) (φ : Row G) (listed : Finset (Party G))
    (chks : Party G → Fin 32 → Fin 256) :
    Both a σ (lRun (act σ.L.s κ l a (.finalize v M φ listed chks)) >>= endL) (finTail a κ l v M φ listed chks σ.R)
      (Good κ) := by
  have hV := hG.1
  have sp := h.link.same.proc κ l
  have I := h.link.inv
  have V := h.link.votes
  unfold finTail
  rw [← sp.deal, ← sp.table, ← sp.plan, ← sp.keys, ← sp.v3]
  rcases h1 : (σ.L.s.proc κ l).deal with _ | d
  · simp only [act, h1]; exact both_refuse h
  rcases h2 : (σ.L.s.proc κ l).table with _ | ⟨tab, ent⟩
  · simp only [act, h1, h2]; exact both_refuse h
  rcases h3 : (σ.L.s.proc κ l).plan with _ | π
  · simp only [act, h1, h2, h3]; exact both_refuse h
  rcases h4 : (σ.L.s.proc κ l).keys (keyOf v) with _ | t
  · simp only [act, h1, h2, h3, h4]; exact both_refuse h
  rcases h5 : ent v with _ | ⟨n, w1⟩
  · simp only [act, h1, h2, h3, h4, h5]; exact both_refuse h
  simp only [h5, ← h.link.same.holdsDeal]
  by_cases hc : σ.L.s.HoldsDeal κ l d ∧ G.view M = G.global κ v ∧ (σ.L.s.proc κ l).v3 v = none
  swap
  · rw [if_neg hc]; simp only [act, h1, h2, h3, h4, h5, if_neg hc]; exact both_refuse h
  rw [if_pos hc, act_finalize h1 h2 h3 h4 h5 hc]
  -- the records of the views game
  have hL : 0 < G.L := slots_pos v
  obtain ⟨φ', ρ, w⟩ := h.sessOK hV rs ((heldDeal_iff hV).2 ⟨l, hl, hc.1⟩)
  obtain ⟨π', hp', hent⟩ := I.tableOk l tab ent h2
  obtain rfl : π = π' := Option.some.inj (h3.symm.trans hp'.1)
  have hπ := (heldPlan_iff hV).2 ⟨l, hl, hp'⟩
  have tabled := V.tabled l hl (by simp [h2])
  obtain ⟨π1, i1, y1, key, hπ1, hf1, hy1, hkey, ks, kr, kc, -⟩ := h.link.kd (keyOf v) (h.flags.keyed tabled)
  obtain rfl : π = π1 := Option.some.inj (hπ.symm.trans hπ1)
  obtain ⟨key', hkey', rfl⟩ := V.keys l (keyOf v) t hl h4
  obtain rfl : key = key' := Option.some.inj (hkey.symm.trans hkey')
  obtain ⟨π2, nn, hπ2, hnn, nc, hsup⟩ := h.link.nd n tabled
  obtain rfl : π = π2 := Option.some.inj (hπ.symm.trans hπ2)
  obtain ⟨hn1, hn2⟩ := hent.1 v n w1 h5
  obtain ⟨i2, y2, hf2, hy2, ny, ng⟩ := hsup hn1
  have kn : keyOf n = keyOf v := Fin.ext hn2
  obtain ⟨P, hP, hPe⟩ := w.locks v
  have e2 : σ.VS.keys (G.index κ v / G.views.L) = some key := by rw [index_div]; exact hkey
  have e3 : σ.VS.tabs l (G.index κ v / G.views.L) = some (tab, G.ents κ ent (G.offset κ + keyOf v)) := by
    rw [index_div, V.tabs l (keyOf v) hl, h2]; rfl
  have e4 : Views.entAt (St := G.views) (G.ents κ ent (G.offset κ + keyOf v)) (G.index κ v) =
      some (⟨n.val % G.L, Nat.mod_lt _ hL⟩, w1) := by rw [entAt_ents κ ent v hL, h5]; rfl
  have e5 : σ.VS.nonces (G.index κ v / G.views.L) ((⟨n.val % G.L, Nat.mod_lt _ hL⟩ : Fin G.L) : ℕ) = some nn := by
    rw [index_div, ← kn]; exact hnn
  have col : (σ.L.s.proc κ l).column d v 3 = fun z => P 3 z (G.x l) :=
    funext fun z => (column_eq hV h.link w sL hl h1 v 3 z).trans (hPe 3 z (G.x l)).symm
  obtain ⟨ls, hls, row⟩ : ∃ ls, shownList κ l σ.R d listed = ls ∧
      (¬ (l ∈ d.base ∨ (σ.R.l.s.proc κ l).rows.isSome) ∧ ls = ∅ ∨
        (l ∈ d.base ∨ (σ.R.l.s.proc κ l).rows.isSome) ∧ ls = listed) := by
    by_cases row : l ∈ d.base ∨ (σ.R.l.s.proc κ l).rows.isSome
    · exact ⟨_, if_pos row, .inr ⟨row, rfl⟩⟩
    · exact ⟨_, if_neg row, .inl ⟨row, rfl⟩⟩
  rw [hls]
  obtain ⟨hview, hbody⟩ := place_named hc.2.1
  refine both_of_bothV (step_finalize hP e2 e3 e4 e5 ⟨hl, hview, (V.v3 l v hl).trans (congrArg _ hc.2.2)⟩ hbody) ?_
  rw [lRun_bind, LawfulMonad.bind_assoc]
  refine BothV.read hV h.link (fun _ => id) _ (noDraw_headV tab M φ) fun x σ1 k1 rd1 eR1 ev1 => ?_
  have r1 := rd1.rel h k1
  have s1 : σ1.L.s = σ.L.s := rd1.kept.s
  have rows1 : σ1.L.rows = σ.L.rows := by rw [rd1.L]
  rcases row with ⟨row, rfl⟩ | ⟨row, rfl⟩
  · -- no row: both sides refuse after the test
    have c0 : ¬ ((∅ : Finset (Party G)).card = G.N - G.f ∧ (∀ j ∈ (∅ : Finset (Party G)), chks j = x.2 j) ∧
        ∀ j ∈ (∅ : Finset (Party G)), j ∉ G.C → σ.VS.v1 j (G.index κ v) = some (Names.named κ M, x.1, chks j)) := fun c => by
      have := hV.three; have := c.1; simp at this; omega
    rw [if_neg c0]
    split_ifs
    · rw [lRun_bind, LawfulMonad.bind_assoc]
      unfold BothV
      rw [runL_ownRow, if_neg fun e => row (.inl e)]
      have : (σ.L.s.proc κ l).rows = none := by
        have := sp.rows
        rcases e : (σ.L.s.proc κ l).rows with _ | r
        · rfl
        · exact absurd (.inr (by rw [← this, e]; rfl)) row
      rw [this]
      exact bothV_refuse r1 s1 rd1.VS rfl
    · exact bothV_refuse r1 s1 rd1.VS rfl
  have v1 : ∀ j, j ∉ G.C → (σ.VS.v1 j (G.index κ v) = some (Names.named κ M, x.1, chks j) ↔
      (σ.L.s.proc κ j).v1 v = some (M, x.1, chks j)) := fun j hj => by
    rw [V.v1 j v hj]; exact (Option.map_injective named1_inj).eq_iff (b := some (M, x.1, chks j))
  by_cases c : ls.card = G.N - G.f ∧ (∀ j ∈ ls, chks j = x.2 j) ∧
      ∀ j ∈ ls, j ∉ G.C → (σ.L.s.proc κ j).v1 v = some (M, x.1, chks j)
  swap
  · rw [if_neg c, if_neg fun c' => c ⟨c'.1, c'.2.1, fun j hj hC => (v1 j hC).1 (c'.2.2 j hj hC)⟩]
    exact bothV_refuse r1 s1 rd1.VS rfl
  rw [if_pos c, if_pos ⟨c.1, c.2.1, fun j hj hC => (v1 j hC).2 (c.2.2 j hj hC)⟩, lRun_bind, LawfulMonad.bind_assoc]
  obtain ⟨r, hr⟩ : ∃ r, (if l ∈ d.base then some (((σ.L.rows κ l).getD fun _ _ _ => 0) v 3)
      else ((σ.L.s.proc κ l).rows).map fun r => r v 3) = some r := by
    by_cases hb : l ∈ d.base
    · exact ⟨_, if_pos hb⟩
    · have := sp.rows.trans (row.resolve_left hb)
      obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 this
      exact ⟨r v 3, by rw [if_neg hb, e]; rfl⟩
  unfold BothV
  rw [runL_ownRow, rows1, hr]
  dsimp only
  rw [col, lRun_bind, LawfulMonad.bind_assoc]
  have k1' : Link κ (marksOf κ σ1.R) σ1 := r1.link
  refine BothV.read hV k1' (fun _ => id) _ (noDraw_tailV _ _ _ _ _ _ _) fun y σ2 k2 rd2 eR2 ev2 => ?_
  have r2 := rd2.rel r1 k2
  have s2 : σ2.L.s = σ.L.s := rd2.kept.s.trans s1
  have R2 : σ2.R = σ.R := eR2.trans eR1
  have VS2 : σ2.VS = σ.VS := rd2.VS.trans rd1.VS
  have e0 : σ2.TV (.g (.digest (List.ofFn tab ++ M))) = some x.1 := by
    unfold headV at ev1
    obtain ⟨dig, a1, a2⟩ := eval_bind.1 ev1
    obtain ⟨hs, -, a3⟩ := eval_bind.1 a2
    obtain rfl := eval_pure.1 a3
    exact rd2.TV _ _ (eval_call.1 a1)
  have sn := packed_repair hV h.link sL sR h3 hπ (w := .inr n) hn1 hf2 hy2 (σ.R.coinsN κ n) (π.rot n)
  have sk := packed_repair hV h.link sL sR h3 hπ (w := .inl (keyOf v)) trivial hf1 hy1 (σ.R.coinsK κ (keyOf v)) fun _ => 0
  simp only [rot_zero] at sk
  refine bothV_vote hV r2 s2 VS2 (by rw [s2, h4]; simp) e0 ev2 ?_ ?_
  · funext z
    exact (row_shown hV h.link hl w v 3 hr z).trans (congrArg (· + _) (hPe 3 (G.x l) z).symm)
  · rw [sn, sk, scale_add, ng, ny, nc, kr, ks, kc, rot_zero]
    abel
end Finalize
open Finalize in
/-- **The finalize vote.** -/
theorem finalizeStep (hG : G.Fit) (hs : SessionStep G) (hn : NoncesStep G) (v : Fin G.V) (M : Bytes) (φ : Row G)
    (listed : Finset (Party G)) (chks : Party G → Fin 32 → Fin 256) : AskStep (.finalize v M φ listed chks) := by
  intro a κ l σ hl h hb
  simp only [lazyAct, simAct]
  rw [simFinalize_eq]
  refine ready_nonces hs hn h hb fun σ' r1 r2 _ => both_synced ?_
  exact finalize_core hG (r1.sync hG.1) hl (r2.sync κ) (synced_syncL κ _) (synced_syncL κ _) v M φ listed chks
end Freshet.Dealing.LazyViews
