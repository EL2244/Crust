import Nunatak.Engine.Keygen.Proof.Coupling.HopSim
/-! # From the ideal game over one table to the ideal game

As for the simulator's game, the two games answer each call alike until a key of an honest pair is hit. Besides the runs and
the oracles, the relation holds the ideal functionality: its runs are equal but for the table of the batches, which the
points of the run give, and the ideal key of a run is drawn in both games when the simulator fixes the missing piece. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

variable {G : FieldQ} {κ : Kem} {Yb : Type} {α β : Type}

theorem set_same {l : List α} {k : ℕ} {r : α} (h : l[k]? = some r) : l.set k r = l :=
  List.ext_getElem? fun j => by rw [getElem?_put h]; split_ifs with e; exacts [by rw [e, h], rfl]

variable [Fintype Yb] [Nonempty Yb] {T : Table G κ Yb} {O : OTab G κ}

/-- A draw at a new point that stands for no call against a draw from its law. -/
theorem hop_point (t : Tie T O) {z : Pt G κ} (hz : T z = none) (hn : z.name = none) (hp : ∀ y, z ≠ .pub y)
    {Rel : α × Table G κ Yb → β × OTab G κ → Prop} {f : z.Seen Yb → TProg G κ Yb α} {g : z.Val Yb → OProg G κ β}
    (h : ∀ v, Tie (update T z (some v)) O → Hop Rel (f (z.view v)) (update T z (some v)) (g v) O) :
    Hop Rel (at' z >>= f) T (sample z.law >>= g) O := by
  unfold Hop Until
  rw [at', lawWith_call_seq, lawWith_sample_seq, table, seen_none _ _ hz, PMF.bind_map]
  refine (Joint.refl z.law (Rel := Eq) fun _ _ => rfl).bind ?_
  rintro v _ rfl
  by_cases d : HitKey (update T z (some v))
  · exact Until.dead hit_sticky d
  · exact h v (t.outer hz hn hp d)

variable (F : Str32 → Name → Yb × KRec G) (c : Party) (expandA : Rho → Mat)

/-- The host of the simulator: it passes the oracles on, and the ideal functionality answers its asks. -/
def below : (x : Call G κ ⊕ IAsk) → (ℕ → IRun Yb) → OProg G κ (Two Call.Reply IAsk.Reply x × (ℕ → IRun Yb))
  | .inl x, f => (·, f) <$> call (R := Call.Reply) x
  | .inr y, f => ideal expandA y f
theorem serve_below (p : OProg G κ α) (f : ℕ → IRun Yb) : (p.via oracle).serve (below expandA) f = (·, f) <$> p := by
  have : (fun x f => (oracle (G := G) (κ := κ) (X := IAsk) (RX := IAsk.Reply) x).serve (below expandA) f) =
      fun x (f : ℕ → IRun Yb) => (·, f) <$> call (R := Call.Reply) x := funext fun x => funext fun f => serve_call _ _ _
  rw [serve_via, this, serve_still, via_self]
theorem serve_outer (y : IAsk) (f : ℕ → IRun Yb) :
    (outerCall (G := G) (κ := κ) (RX := IAsk.Reply) y).serve (below expandA) f = ideal expandA y f := serve_call _ _ _

/-- The simulator's step once the missing piece is fixed, if it is to be. -/
def simRest (k : ℕ) (i : Party) (n : ℕ) (ib : Outbox G κ) (sr : SRun G κ Yb) :
    SProg G κ (Option (Party → Option (Shown G κ)) × SRun G κ Yb) := do
  let x ← runStep F c expandA .sim sr.run i sr.ext ib
  let _ ← (if (x.1.map fun y => y.2.kept.isSome) = some true then outerCall (RX := IAsk.Reply) (IAsk.keep k i) else pure () :
    SProg G κ Unit)
  pure (x.1.map fun y => showAll c y.1, { sr with run := x.2.after i n x.1 })
theorem simDeliver_eq (k : ℕ) (i : Party) (bad : Option (Msg G κ)) (honest : Bool) (sr : SRun G κ Yb) :
    simDeliver F c expandA k i bad honest sr = if i = c ∨ (sr.run.party i).done then pure (none, sr) else
      (if 5 ≤ (sr.run.party i).stage ∧ ¬ sr.fixed then fix F c k sr else pure sr : SProg G κ _) >>=
        simRest F c expandA k i (sr.run.party i).stage (inboxOf c sr.run i bad honest) := by
  unfold simDeliver simRest
  dsimp only
  split_ifs <;> first | rfl | (congr 1; funext _; congr 1; funext _; split_ifs <;> rfl)

/-- Run `k` of the two games, with the run of the ideal functionality. -/
structure ISlot (T : Table G κ Yb) (k : ℕ) (o o' : Option (SRun G κ Yb)) (ir ir' : IRun Yb) (tb : Tables G Yb) : Prop where
  run : o' = o.map fun sr => { sr with run := { sr.run with tables := tb } }
  mirror : Mirror T k tb
  empty : o = none → tb = noTables
  good : ∀ sr, o = some sr → Good c T k sr.run
  fn : ir' = { ir with table := fun x => T (.idealBatch k x) }
  fixed : ∀ sr, o = some sr → sr.fixed → ir.named.isSome
  fresh : (∀ sr, o = some sr → ¬ sr.fixed) → ir.key = none ∧ ir.named = none ∧ ∀ s, T (.key k s) = none
omit [Fintype Yb] [Nonempty Yb] in
variable {c} in
theorem ISlot.mono {T T' : Table G κ Yb} {k : ℕ} {o o' : Option (SRun G κ Yb)} {ir ir' : IRun Yb} {tb : Tables G Yb}
    (h : ISlot c T k o o' ir ir' tb) (e : Extends T T') (e' : ∀ z, Pt.run z = some k → T' z = T z) :
    ISlot c T' k o o' ir ir' tb :=
  ⟨h.run, h.mirror.congr fun z hz _ => e' z hz, h.empty, fun r hr => (h.good r hr).mono e,
    by rw [h.fn]; congr 1; exact funext fun x => (e' _ rfl).symm, h.fixed,
    fun a => ⟨(h.fresh a).1, (h.fresh a).2.1, fun s => (e' _ rfl).trans ((h.fresh a).2.2 s)⟩⟩
/-- The relation of the states of the two games. -/
def IdealInv (s : List (SRun G κ Yb) × (ℕ → IRun Yb)) (T : Table G κ Yb) (s' : List (SRun G κ Yb) × (ℕ → IRun Yb))
    (O : OTab G κ) : Prop :=
  Tie T O ∧ s.1.length = s'.1.length ∧ ∀ k, ∃ tb, ISlot c T k s.1[k]? s'.1[k]? (s.2 k) (s'.2 k) tb

/-- The simulator's run and the ideal functionality after the fix, with the record's values `v` and the ideal key `a`. -/
def fixOut (k : ℕ) (sr : SRun G κ Yb) (tb : Tables G Yb) (v : Plain G) (f : ℕ → IRun Yb) (a : Rho × Pair) :
    SRun G κ Yb × (ℕ → IRun Yb) :=
  ({ run := { sr.run with tables := tb }, fixed := true, ext := extOf F c expandA sr.run v a },
    update f k { f k with
      key := some ((a.1, expandA a.1), a.2)
      named := some (namedOf F c sr.run v, fun i => (sr.run.party i).keys (third i c)) })
omit [Fintype Yb] [Nonempty Yb] in
theorem law_key (g : Rho × Pair → OProg G κ α) (O : OTab G κ) :
    lawWith (ro Call.law) (sample (unif Rho) >>= fun ρ => sample Stock.key >>= fun a => g (ρ, a)) O =
      lawWith (ro Call.law) (sample keyLaw >>= g) O := by
  simp only [lawWith_sample_seq, keyLaw, PMF.bind_bind, PMF.bind_map, Function.comp_def]

/-- The simulator's fix draws the ideal key and reads the drawn record. -/
theorem serve_fix {k : ℕ} {sr : SRun G κ Yb} {tb : Tables G Yb} (m : Mirror T k tb) {w : Yb × KRec G}
    (hs : (sr.run.party (c + 1)).sid = (sr.run.party (c + 2)).sid)
    (hw : tb.2 (sr.run.party (c + 1)).sid (.inr (sr.run.party (c + 1)).sid) = some w) {f : ℕ → IRun Yb}
    (hk : (f k).key = none) (hn : (f k).named = none) :
    (fix F c k { sr with run := { sr.run with tables := tb } }).serve (below expandA) f =
      sample (unif Rho) >>= fun ρ => sample Stock.key >>= fun a =>
        pure (fixOut F c expandA k sr tb (plainOf w.2) f (ρ, a)) := by
  have hw' := hw; rw [hs] at hw'
  let X₁ := ctxAt F c sr.run.coins sr.run.key (c + 1) _ m hw
  let X₂ := ctxAt F c sr.run.coins sr.run.key (c + 2) _ m hw'
  have p₁ : ((sr.run.party (c + 2)).piece (c + 1)).run.serve (ans F c sr.run.coins sr.run.key (c + 2)) tb =
      pure (A.piece (sr.run.party (c + 2)) (valsAt F c (sr.run.party (c + 2)) (plainOf w.2)) (c + 1), tb) := by
    rw [← ctxAt_val F c sr.run.coins sr.run.key (c + 2) _ m hw']; exact Site.Pure.piece (X := X₂) ⟨rfl, rfl⟩ _
  have p₂ : ((sr.run.party (c + 1)).piece (c + 2)).run.serve (ans F c sr.run.coins sr.run.key (c + 1)) tb =
      pure (A.piece (sr.run.party (c + 1)) (valsAt F c (sr.run.party (c + 1)) (plainOf w.2)) (c + 2), tb) := by
    rw [← ctxAt_val F c sr.run.coins sr.run.key (c + 1) _ m hw]; exact Site.Pure.piece (X := X₁) ⟨rfl, rfl⟩ _
  obtain ⟨n₁, n₂, n₃, -⟩ := succ_ne c
  simp only [fix, serve_seq, serve_sim, p₁, p₂, serve_values, ans, if_neg n₁, if_neg n₂, pure_bind, serve_pure, via_pure,
    OptionT.run_pure, Option.getD_some]
  erw [serve_outer]
  simp only [ideal, hk, bind_assoc, pure_bind]
  refine bind_congr fun ρ => bind_congr fun a => ?_
  erw [serve_outer]
  simp only [ideal, pure_bind, update_self, update_idem, hn, Option.isSome_some, Option.isNone_none, and_self, if_true,
    fixOut, extOf, namedOf, if_neg n₃.symm]
  rfl

variable {k : ℕ} {sr : SRun G κ Yb} {o' : Option (SRun G κ Yb)} {ir : IRun Yb} {f : ℕ → IRun Yb} {tb : Tables G Yb}
  {i : Party}

theorem hop_fix (t : Tie T O) (h : ISlot c T k (some sr) o' ir (f k) tb) (hi : i ≠ c) :
    Hop (fun a b => a.1.1.run = sr.run ∧ (5 ≤ (sr.run.party i).stage → a.1.1.fixed) ∧ Tie a.2 b.2 ∧
        ISlot c a.2 k (some a.1.1) (some b.1.1) a.1.2 (b.1.2 k) tb ∧ (∀ j, j ≠ k → b.1.2 j = f j) ∧ Extends T a.2 ∧
        ∀ z, z.run ≠ some k → a.2 z = T z)
      (if 5 ≤ (sr.run.party i).stage ∧ ¬ sr.fixed then pFix F c expandA k sr ir else pure (sr, ir)) T
      ((if 5 ≤ (sr.run.party i).stage ∧ ¬ sr.fixed then fix F c k { sr with run := { sr.run with tables := tb } }
        else pure { sr with run := { sr.run with tables := tb } } : SProg G κ _).serve (below expandA) f) O := by
  split_ifs with e
  swap
  · exact Until.pure ⟨rfl, fun h5 => by simpa [h5] using e, t, { h with run := rfl }, fun _ _ => rfl, .refl _,
      fun _ _ => rfl⟩
  obtain ⟨hk, hn, hT⟩ := h.fresh fun _ e' => by cases e'; exact e.2
  obtain ⟨hs, -, -, -, hv⟩ := (h.good sr rfl).linked hi e.1
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hv
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 ((h.mirror.vals _).symm.trans hv)
  rw [serve_fix F c expandA h.mirror hs hw (by rw [h.fn]; exact hk) (by rw [h.fn]; exact hn)]
  refine Until.of_law (hop_point t (z := .key k (sr.run.party (c + 1)).sid) (hT _) rfl (by simp)
    (g := fun a => pure (fixOut F c expandA k sr tb (plainOf w.2) f a)) fun a t' => ?_) rfl
    (law_key (fun a => pure (fixOut F c expandA k sr tb (plainOf w.2) f a)) _)
  have ex : Extends T (update T (.key k (sr.run.party (c + 1)).sid) (some a)) := extends_update (Or.inr (hT _))
  refine hop_skip (ex _ _ hv) (Until.pure ?_)
  dsimp only [fixOut, Pt.view]
  refine ⟨rfl, fun _ => rfl, t', ⟨rfl, h.mirror.congr fun z _ hz => update_of_ne ?_ _ _,
    by simp, fun _ e' => by cases e'; exact (h.good sr rfl).mono ex, ?_, fun _ _ _ => rfl, fun a => absurd rfl (a _ rfl)⟩,
    fun j hj => update_of_ne hj _ _, ex, fun z hz => update_of_ne ?_ _ _⟩
  · rintro rfl; exact hz trivial
  · simp [h.fn]
  · rintro rfl; exact hz rfl

theorem hop_rest (t : Tie T O) (h : ISlot c T k (some sr) o' ir (f k) tb) (hi : i ≠ c)
    (h5 : 5 ≤ (sr.run.party i).stage → sr.fixed) (bad : Option (Msg G κ)) (honest : Bool) :
    Hop (fun a b => (a.1.map fun x => showAll c x.1) = b.1.1.1 ∧ Tie a.2 b.2 ∧
        (∃ tb', ISlot c a.2 k (some { sr with run := sr.run.after i (sr.run.party i).stage a.1 }) (some b.1.1.2)
          (keepIf ir i a.1) (b.1.2 k) tb') ∧ (∀ j, j ≠ k → b.1.2 j = f j) ∧ Extends T a.2 ∧ ∀ z, Still k z → a.2 z = T z)
      (pStep F c expandA false k sr.run i sr.ext (inboxOf c sr.run i bad honest)) T
      ((simRest F c expandA k i (sr.run.party i).stage (inboxOf c sr.run i bad honest)
        { sr with run := { sr.run with tables := tb } }).serve (below expandA) f) O := by
  have g := h.good sr rfl
  simp only [simRest, runStep, serve_sim, serve_seq, serve_map, serve_below, bind_map_left, after_tables, serve_pure]
  rw [← bind_pure (pStep ..)]
  refine Until.bind hit_sticky ((hop_step F c expandA g hi t h.mirror sr.ext bad honest).mono_support
    (Rel' := fun a b => a.1 = b.1.1 ∧ Tie a.2 b.2 ∧ Mirror a.2 k b.1.2 ∧ a ∈ (lawWith table
      (pStep F c expandA false k sr.run i sr.ext (inboxOf c sr.run i bad honest)) T).support)
    fun a ha b _ _ x => ⟨x.1, x.2.1, x.2.2, ha⟩) ?_
  rintro ⟨o, T'⟩ ⟨⟨_, tb'⟩, O'⟩ - ⟨rfl, t', m', ha⟩
  have ex := run_extends _ _ _ _ _ ha
  have st := fixes_pStep F c expandA k sr.run i _ _ T _ ha
  have fn : f k = { ir with table := fun x => T' (.idealBatch k x) } := by
    rw [h.fn]; congr 1; exact funext fun x => (st (.idealBatch k x) (Or.inr trivial)).symm
  have slot : ∀ kept, ISlot c T' k (some { sr with run := sr.run.after i (sr.run.party i).stage o })
      (some { sr with run := { sr.run.after i (sr.run.party i).stage o with tables := tb' } }) { ir with kept := kept }
      { f k with kept := kept } tb' := fun kept =>
    ⟨rfl, m', by simp, fun _ e => by cases e; exact g.step F expandA hi false _ bad honest _ ha, by rw [fn],
      fun _ e => by cases e; exact h.fixed sr rfl, fun a => by
        have := h.fresh fun _ e => by cases e; have := a _ rfl; exact this
        exact ⟨this.1, this.2.1, fun s => (st (.key k s) (Or.inr trivial)).trans (this.2.2 s)⟩⟩
  dsimp only
  split_ifs with e
  · have hn : (f k).named.isSome := by
      obtain ⟨a, rfl, e₁⟩ := Option.map_eq_some_iff.1 e
      have n := lawWith_leaves (leaves_pStep F c expandA false k sr.run i _ _) T _ ha a rfl
      have : 9 ≤ (sr.run.party i).stage := by
        by_contra l
        rw [n.kept (by omega), g.kept] at e₁; omega
      rw [fn]; exact h.fixed sr rfl (h5 (by omega))
    erw [serve_outer]
    simp only [ideal, hn, if_true, pure_bind]
    refine Until.pure ⟨rfl, t', ⟨tb', ?_⟩, fun j hj => update_of_ne hj _ _, ex, st⟩
    have := slot (update ir.kept i true)
    simpa only [keepIf, if_pos e, update_self, fn] using this
  · exact Until.pure ⟨rfl, t', ⟨tb', by simpa only [keepIf, if_neg e, fn] using slot ir.kept⟩, fun _ _ => rfl, ex, st⟩

theorem ideal_answer (x : Call G κ ⊕ Ask G κ Yb) (s : List (SRun G κ Yb) × (ℕ → IRun Yb)) (T : Table G κ Yb)
    (s' : List (SRun G κ Yb) × (ℕ → IRun Yb)) (O : OTab G κ) (h : IdealInv c s T s' O) :
    Hop (fun a b => a.1.1 = b.1.1 ∧ IdealInv c a.1.2 a.2 b.1.2 b.2) (idealHost' F c expandA false x s) T
      (idealHost F c expandA x s') O := by
  obtain ⟨t, hl, hs⟩ := h
  rcases x with x | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · simp only [idealHost', idealHost]
    exact Until.map ((hop_pub t x).mono_support fun a ha _ _ _ r => ⟨r.1, r.2.2, hl, fun k => (hs k).imp fun _ h =>
      h.mono (run_extends _ _ _ _ a ha) fun z hz => fixes_pub x T a ha z (by simp [hz])⟩)
  · simp only [idealHost', idealHost]
    refine hop_draw c roles fun r hr g => Until.pure ⟨trivial, t, by simp [hl], fun k => ?_⟩
    simp only [getElem?_snoc, ← hl]
    split_ifs with e
    · obtain ⟨tb, h⟩ := hs k
      have e' : s.1[k]? = none := by simp [e]
      obtain rfl := h.empty e'
      exact ⟨_, by rw [← hr]; rfl, h.mirror, by simp, fun _ e => by cases e; exact g k, h.fn,
        fun _ e => by cases e; simp, fun _ => h.fresh (by simp [e'])⟩
    · exact hs k
  · obtain ⟨tb, h⟩ := hs k
    have e' := h.run
    rcases e : s.1[k]? with _ | sr <;> rw [e] at e' h <;>
      simp only [idealHost', idealHost, e, e', Option.map_none, Option.map_some]
    · exact Until.pure ⟨rfl, t, hl, hs⟩
    rw [simDeliver_eq]
    by_cases hd : i = c ∨ (sr.run.party i).done
    · rw [if_pos hd, if_pos hd]
      exact Until.pure ⟨rfl, by rw [set_same e']; exact ⟨t, hl, hs⟩⟩
    have hi : i ≠ c := fun h => hd (Or.inl h)
    rw [if_neg hd, if_neg hd, serve_seq, bind_assoc]
    refine Until.of_law (Until.bind hit_sticky (hop_fix F c expandA t h hi) ?_) (by split_ifs <;> rfl) rfl
    rintro ⟨⟨⟨r₁, ext, fixed⟩, ir⟩, T₁⟩ ⟨⟨sr', f⟩, O₁⟩ - ⟨rfl, h5, t₁, h₁, hf, ex, fx⟩
    obtain rfl : sr' = _ := Option.some.inj h₁.run
    refine Until.bind hit_sticky (hop_rest F c expandA t₁ h₁ hi h5 bad honest) ?_
    rintro ⟨o, T₂⟩ ⟨⟨⟨_, sr'⟩, f'⟩, O₂⟩ - ⟨rfl, t₂, h₂, hf', ex', fx'⟩
    refine Until.pure ⟨rfl, t₂, by simp [hl], fun j => ?_⟩
    dsimp only
    rw [getElem?_put e, getElem?_put e']
    split_ifs with hj
    · subst hj; rw [update_self]; exact h₂
    · refine (hs j).imp fun _ h' => ?_
      dsimp only at hf hf'
      rw [update_of_ne hj, hf' j hj, hf j hj]
      exact h'.mono (ex.trans ex') fun z hz =>
        (fx' z (Or.inl (by simp [hz, hj]))).trans (fx z (by simp [hz, hj]))
  · obtain ⟨tb, h⟩ := hs k
    refine Until.pure ⟨?_, t, hl, hs⟩
    rw [h.fn]; rfl
  · obtain ⟨tb, h⟩ := hs k
    have e' : (s'.2 k).named = (s.2 k).named := by rw [h.fn]
    have e₁ : (s'.2 k).kept = (s.2 k).kept := by rw [h.fn]
    have e₂ : (s'.2 k).table x = T (.idealBatch k x) := by rw [h.fn]
    rcases e : (s.2 k).named with _ | ⟨_, keys⟩ <;> rw [e] at e' <;> simp only [idealHost', idealHost, e, e', e₁, e₂]
    · exact Until.pure ⟨rfl, t, hl, hs⟩
    split_ifs with h1 h2
    · exact Until.pure ⟨rfl, t, hl, hs⟩
    · rw [← bind_pure_comp]
      rcases e₃ : T (.idealBatch k x) with _ | v
      · refine hop_point t e₃ rfl (by simp) fun v t' => Until.pure ⟨rfl, t', hl, fun j => ?_⟩
        have ex : Extends T (update T (.idealBatch k x) (some v)) := extends_update (Or.inr e₃)
        by_cases hj : j = k
        · subst hj
          refine ⟨tb, h.run, h.mirror.congr fun z _ hz => update_of_ne (fun e : z = _ => hz (by rw [e]; trivial)) _ _, h.empty,
            fun r hr => (h.good r hr).mono ex, ?_, h.fixed, fun a => by simp [(h.fresh a).2.1] at e⟩
          simp only [update_self, h.fn, ← e]
          refine congrArg (fun N => ({ s.2 j with table := N } : IRun Yb)) (funext fun y => ?_)
          by_cases hy : y = x
          · subst hy; simp
          · simp [hy]
        · refine (hs j).imp fun _ h' => ?_
          dsimp only; rw [update_of_ne hj]
          exact h'.mono ex fun z hz => update_of_ne (by rintro rfl; cases hz; exact hj rfl) _ _
      · exact hop_skip e₃ (Until.pure ⟨rfl, t, hl, hs⟩)
    · exact Until.pure ⟨rfl, t, hl, hs⟩
  · obtain ⟨tb, h⟩ := hs k
    refine Until.pure ⟨?_, t, hl, hs⟩
    have e' := h.run
    rcases e : s.1[k]? with _ | sr <;> rw [e] at e' <;>
      simp only [e', Option.map_none, Option.map_some, Option.bind_none, Option.bind_some] <;> rfl

/-- **From the ideal game over one table to the ideal game.** -/
theorem idealHop (A : Adversary G κ Yb) : IdealHop F c expandA A := by
  have j := hop_serve (ideal_answer F c expandA) A (T := fun _ => none) (O := fun _ => none) (s := ([], fun _ => .init))
    (t := ([], fun _ => .init)) ⟨.empty, rfl, fun k => ⟨noTables, rfl, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl⟩, fun _ => rfl, fun _ e => (by cases e), rfl, fun _ e => (by cases e),
      fun _ => ⟨rfl, rfl, fun _ => rfl⟩⟩⟩
  unfold IdealHop idealLaw idealGame
  rw [mean_lawWith_map]
  obtain ⟨μ, h1, h2, hμ⟩ := j
  unfold idealTab
  rw [← h1, ← h2, mean_map, mean_map, mean_map, ← mean_add]
  refine mean_mono _ fun a ha => ?_
  rcases hμ a ha with d | ⟨e, -⟩
  · rw [ind_pos d]; exact (ind_le_one _).trans le_add_self
  · exact (ind_mono fun h => e ▸ h).trans le_self_add

end Nunatak.Engine.Keygen.Couple
