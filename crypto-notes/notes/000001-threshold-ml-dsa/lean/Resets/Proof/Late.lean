import Resets.Statement.Sealed
import Resets.Proof.Guarded
/-! # A sealed round may be computed when it opens

Under random oracles the order of calls does not matter, so the game in which a party computes a round at once is
bounded by the game in which the round is computed at the opening of its seal. -/
noncomputable section
namespace Resets
open Classical Finset Function Common Common.Threshold
open scoped ENNReal
variable {τ : Types} {O α β : Type} {RO : O → Type} {P : Sessions τ O RO} {U : Headers τ}
  {lead : U.Head → Option P.Round}

/-- Calls that are made before a run do not change the law of its result. -/
theorem orderless {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (q : Prog Z V β) (p : Prog Z V α) (φ : α → ℝ≥0∞)
    (T : Tab V) : mean (lawWith (ro ν) q T) (fun r => mean (lawWith (ro ν) p r.2) fun a => φ a.1) =
      mean (lawWith (ro ν) p T) fun a => φ a.1 := by
  induction q generalizing T with
  | ret a => simp [lawWith]
  | draw l k ih => simp only [lawWith, mean_bind, ih, mean_const]
  | ask z k ih =>
    simp only [lawWith, mean_bind, ih]
    rcases c : T z with _ | v
    · rw [ro_none _ c, mean_map]; exact (ro_early ν z p T c fun _ _ _ => rfl).symm
    · rw [ro_some _ c, mean_pure]

theorem Ready.before {H X past k} {B : Prop} (r : Ready P U lead H X past k B) : past = [] ∨ B :=
  r.elim (fun r => .inl r.1) fun r => r.2.imp_left And.left
/-- A round with its coins. -/
def round (i : τ.Id) (s : P.Store) (m : P.Mem) (H : U.Head) (X : P.Round) (past : List P.Round) :
    Prog (O ⊕ τ.Id × P.Node U) (P.Wide U) ((P.Out × List (Note τ)) × P.Mem) :=
  (call (R := P.Wide U) (.inr (i, H, X :: past))).bind fun c => onOracles (P.next i s m (U.number H) (X i) c)
theorem round_plain (i s m H X past) : NoDraw (round (P := P) (U := U) i s m H X past) := fun c => by
  have : ∀ {γ : Type} (p : Prog O RO γ), NoDraw p →
      NoDraw (onOracles (Ask := τ.Id × P.Node U) (Ans := fun _ => P.Coins) p) := by
    intro γ p n
    induction p with
    | ret a => trivial
    | draw => exact n.elim
    | ask x k ih => exact fun r => ih r (n r)
  exact this _ (P.tossed ..)
abbrev Lazy (P : Sessions τ O RO) (U : Headers τ) (lead : U.Head → Option P.Round) :=
  Log (P.sealed U lead) × Seals P U × (τ.Id × P.Node U → P.Mem)
def Opens (lead : U.Head → Option P.Round) (b : Seals P U) (i : τ.Id) (run : ℕ) (H : U.Head) (X : P.Round) (past : List P.Round) : Prop :=
  (i, H, X :: past) ∈ b.done ∧ (X i).1 = run ∧
    Ready P U lead H X past #{j ∈ U.signers H | (j, H, X :: past) ∈ b.echoed} (b.sent (i, H, past) ≠ none)
variable (C : Finset τ.Id) (st : τ.Id → P.Store)
/-- The game in which rounds are computed late. -/
def late : (x : Move (P.sealed U lead)) → Lazy P U lead → Prog (O ⊕ τ.Id × P.Node U) (P.Wide U) (x.Reply × Lazy P U lead)
  | .oracle z, s => (·, s) <$> call z
  | .corrupt _, s => pure (none, s)
  | .ideal c x, s => pure <| if ∀ i ∈ c, i ∈ C then
      (some (x.serve c s.2.1.echoed).1, s.1, { s.2.1 with echoed := (x.serve c s.2.1.echoed).2 }, s.2.2) else (none, s)
  | .step i run x, (w, b, m) => if i ∈ C ∨ x.isLeft ∧ (i, run) ∈ b.begun then pure (none, w, b, m) else match x with
    | .inl t => pure (some ((b.take i run (.inl t)).1, []), w.add (.step i run (.inl t) (b.take i run (.inl t)).1 []),
        (b.take i run (.inl t)).2, m)
    | .inr (.inl o) => pure (some ((b.take i run (.inr o)).1, []),
        w.add (.step i run (.inr (.inl o)) (b.take i run (.inr o)).1 []), (b.take i run (.inr o)).2, m)
    | .inr (.inr (H, [])) => pure (some (.refused, []), w.add (.step i run (.inr (.inr (H, []))) .refused []), b, m)
    | .inr (.inr (H, X :: past)) => if Opens lead b i run H X past then
        match b.sent (i, H, X :: past) with
        | some y => pure (some (.ran H y.1, y.2), w.add (.step i run (.inr (.inr (H, X :: past))) (.ran H y.1) y.2), b, m)
        | none => (round i (st i) (m (i, H, past)) H X past).bind fun r => .ret (some (.ran H r.1.1, r.1.2),
            w.add (.step i run (.inr (.inr (H, X :: past))) (.ran H r.1.1) r.1.2),
            { b with sent := update b.sent (i, H, X :: past) (some r.1), waiting := b.waiting.erase (i, H, X :: past) },
            update m (i, H, X :: past) r.2)
      else pure (some (.refused, []), w.add (.step i run (.inr (.inr (H, X :: past))) .refused []), b, m)

variable {σ : Type} (h : (x : O ⊕ τ.Id × P.Node U) → σ → PMF (P.Wide U x × σ))
structure Early (i : τ.Id) (s : P.Sealer U) (done : P.Node U → Prop) (sent : P.Node U → Option (P.Out × List (Note τ)))
    (m : P.Node U → P.Mem) (e : σ) (μ : P.Node U → P.Mem) : Prop where
  zero : ∀ H, μ (H, []) = P.fresh ∧ m (H, []) = P.fresh
  proc : ∀ p v, s.desk.procs p = some v → s.mem p = μ (v.head, v.past) ∧ (v.past = [] ∨ s.vault (v.head, v.past) ≠ none)
  vault : ∀ H l y, s.vault (H, l) = some y → ∃ X past, l = X :: past ∧ (past = [] ∨ s.vault (H, past) ≠ none) ∧
    Settled h e (round i s.store (μ (H, past)) H X past) (y, μ (H, l))
  done : ∀ n, done n ↔ s.vault n ≠ none
  opened : ∀ n, n ∈ s.opened ↔ sent n ≠ none
  sent : ∀ n y, sent n = some y → s.vault n = some y ∧ m n = μ n
structure Ahead (g : Config (P.sealed U lead)) (l : Lazy P U lead) (e : σ) : Prop where
  log : l.1 = g.log
  cor : ∀ i, g.log.Corrupt i ↔ i ∈ C
  begun : ∀ i r, (i, r) ∈ l.2.1.begun ↔ ∃ t, g.log.Started i r t
  echoed : l.2.1.echoed = g.shared
  loc : ∀ i ∉ C, l.2.1.desk i = (g.state i).desk ∧ (g.state i).store = st i ∧ ∃ μ, Early h i (g.state i)
    (fun n => (i, n) ∈ l.2.1.done) (fun n => l.2.1.sent (i, n)) (fun n => l.2.2 (i, n)) e μ

variable {C st h}
theorem Early.keeps {i s done sent m e e' μ} (I : Early (P := P) (U := U) h i s done sent m e μ) (k : Keeps h e e') :
    Early h i s done sent m e' μ :=
  { I with vault := fun H l y x => let ⟨X, past, a1, a2, a3⟩ := I.vault H l y x; ⟨X, past, a1, a2, a3.mono k⟩ }
theorem Early.put {i s done sent m e μ} (I : Early (P := P) (U := U) h i s done sent m e μ) {p v a}
    (h1 : a = μ (v.head, v.past)) (h2 : v.past = [] ∨ s.vault (v.head, v.past) ≠ none) :
    Early h i { s with desk := { s.desk with procs := update s.desk.procs p (some v) }, mem := update s.mem p a }
      done sent m e μ :=
  { I with
    proc := fun p' v' x => by
      by_cases c : p' = p
      · subst c; obtain rfl : v = v' := upd_some x
        exact ⟨(update_self ..).trans h1, h2⟩
      · obtain ⟨a1, a2⟩ := I.proc p' v' ((update_of_ne c ..).symm.trans x)
        exact ⟨(update_of_ne c ..).trans a1, a2⟩ }
theorem Early.seal {i s done sent m e e' μ} (I : Early (P := P) (U := U) h i s done sent m e μ) {p H X past y a}
    (hv : s.desk.procs p = some ⟨H, past, some X⟩) (hs : s.vault (H, X :: past) = none) (k : Keeps h e e')
    (hy : Settled h e' (round i s.store (μ (H, past)) H X past) (y, a)) :
    Early h i { s with desk := { s.desk with procs := update s.desk.procs p (some ⟨H, X :: past, none⟩) }
                       mem := update s.mem p a, vault := update s.vault (H, X :: past) (some y) }
      (fun n => n = (H, X :: past) ∨ done n) sent m e' (update μ (H, X :: past) a) := by
  have old : ∀ {n'}, s.vault n' ≠ none → n' ≠ (H, X :: past) := fun x c => x (c ▸ hs)
  have nil : ∀ H', ((H', []) : P.Node U) ≠ (H, X :: past) := fun H' c => by cases c
  have oldμ : ∀ {H' l}, l = [] ∨ s.vault (H', l) ≠ none → update μ (H, X :: past) a (H', l) = μ (H', l) := fun x =>
    update_of_ne (x.elim (fun c => c ▸ nil _) old) ..
  have keep : ∀ {H' l}, l = [] ∨ s.vault (H', l) ≠ none →
      l = [] ∨ update s.vault (H, X :: past) (some y) (H', l) ≠ none := fun x =>
    x.imp_right fun x => by rw [update_of_ne (old x)]; exact x
  refine ⟨fun H' => ⟨(update_of_ne (nil H') ..).trans (I.zero H').1, (I.zero H').2⟩, fun p' v x => ?_, fun H' l y' x => ?_,
    fun n => ?_, I.opened, fun n y' x => ?_⟩
  · by_cases c : p' = p
    · subst c; obtain rfl := upd_some x
      exact ⟨(update_self ..).trans (update_self (H, X :: past) a μ).symm, .inr (by simp)⟩
    · obtain ⟨a1, a2⟩ := I.proc p' v ((update_of_ne c ..).symm.trans x)
      exact ⟨(update_of_ne c ..).trans (a1.trans (oldμ a2).symm), keep a2⟩
  · by_cases c : (H', l) = (H, X :: past)
    · cases c; obtain rfl : y = y' := upd_some x
      exact ⟨X, past, rfl, keep (I.proc p _ hv).2, by rw [oldμ (I.proc p _ hv).2, update_self]; exact hy⟩
    · obtain ⟨Y, l', a1, a2, a3⟩ := I.vault H' l y' ((update_of_ne c ..).symm.trans x)
      exact ⟨Y, l', a1, keep a2, by rw [oldμ a2, update_of_ne c]; exact a3.mono k⟩
  · by_cases c : n = (H, X :: past)
    · subst c; simp
    · simp only [c, false_or, update_of_ne c]; exact I.done n
  · obtain ⟨a1, a2⟩ := I.sent n y' x
    have c := old (n' := n) (by rw [a1]; simp)
    exact ⟨(update_of_ne c ..).trans a1, a2.trans (update_of_ne c ..).symm⟩
theorem Early.open {i s done sent m e μ} (I : Early (P := P) (U := U) h i s done sent m e μ) {H X past y}
    (hv : s.vault (H, X :: past) = some y) : Early h i { s with opened := insert (H, X :: past) s.opened } done
      (update sent (H, X :: past) (some y)) (update m (H, X :: past) (μ (H, X :: past))) e μ :=
  { I with
    zero := fun H' => ⟨(I.zero H').1, (update_of_ne (by rintro ⟨⟩) ..).trans (I.zero H').2⟩
    opened := fun n => by
      by_cases c : n = (H, X :: past)
      · subst c; simp
      · simp only [Set.mem_insert_iff, c, false_or, update_of_ne c]; exact I.opened n
    sent := fun n y' x => by
      by_cases c : n = (H, X :: past)
      · subst c; obtain rfl : y = y' := upd_some x; exact ⟨hv, update_self ..⟩
      · rw [update_of_ne c] at x ⊢; exact I.sent n y' x }
theorem Ahead.stepped {g : Config (P.sealed U lead)} {w b m e e'} (A : Ahead C st h g (w, b, m) e) {i run x a ns s z}
    {b' : Seals P U} {m'} (k : Keeps h e e') (hz : b'.echoed = z)
    (hb : b'.begun = if x.isLeft then (i, run) :: b.begun else b.begun) (hd : b'.desk = update b.desk i s.desk)
    (hs : s.store = (g.state i).store) (h1 : ∀ j ≠ i, ∀ n, ((j, n) ∈ b'.done ↔ (j, n) ∈ b.done) ∧
      b'.sent (j, n) = b.sent (j, n) ∧ m' (j, n) = m (j, n))
    (I : ∃ μ, Early h i s (fun n => (i, n) ∈ b'.done) (fun n => b'.sent (i, n)) (fun n => m' (i, n)) e' μ) :
    Ahead C st h ⟨g.log.add (.step i run x a ns), update g.state i s, z⟩ (w.add (.step i run x a ns), b', m') e' where
  log := congrArg (Log.add · _) A.log
  cor j := (corrupt_add ..).trans (A.cor j)
  begun j r := by
    have := A.begun j r
    rw [show (w.add _, b', m').2.1.begun = _ from hb]
    rcases x with t | y <;> simp [Log.Started, Log.add, exists_or] at this ⊢ <;> simp [this]
  echoed := hz
  loc j hj := by
    obtain ⟨a1, a2, μ, a3⟩ := A.loc j hj
    by_cases c : j = i
    · subst c; simp only [hd, update_self]; exact ⟨trivial, hs.trans a2, I⟩
    · simp only [hd, update_of_ne c, (h1 j c _).1, (h1 j c _).2.1, (h1 j c _).2.2]
      exact ⟨a1, a2, μ, a3.keeps k⟩

theorem ahead_le (f) (ν : (x : O ⊕ τ.Id × P.Node U) → PMF (P.Wide U x)) (K : α → Log (P.sealed U lead) → Prog _ (P.Wide U) Prop)
    (p : Prog (Move (P.sealed U lead)) Move.Reply α) {g l T} (A : Ahead C st (ro ν) g l T) :
    mean (lawWith (ro ν) ((p.serve (Model.static f : Model (P.sealed U lead)).answer g).bind fun r => K r.1 r.2.log) T)
      (fun r => ind r.1) ≤
    mean (lawWith (ro ν) ((p.serve (late C st) l).bind fun r => K r.1 r.2.1) T) fun r => ind r.1 := by
  have R := repeats_random ν
  induction p generalizing g l T with
  | ret a => simp only [Prog.serve, Prog.bind, A.log, le_refl]
  | draw d k ih => simp only [Prog.serve, Prog.bind, lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b A
  | ask x k ih =>
    obtain ⟨w, b, m⟩ := l
    obtain rfl : w = g.log := A.log
    have hz : b.echoed = g.shared := A.echoed
    simp only [Prog.serve, Prog.bind_assoc]
    -- both hosts answer with no call
    have quiet : ∀ {a g' l'}, ((Model.static f : Model (P.sealed U lead)).answer x g = .ret (a, g') ∨
        (Model.static f : Model (P.sealed U lead)).answer x g = .draw (.pure ()) fun _ => .ret (a, g')) →
        late C st x (g.log, b, m) = .ret (a, l') → Ahead C st (ro ν) g' l' T →
        mean (lawWith (ro ν) (((Model.static f : Model (P.sealed U lead)).answer x g).bind fun r =>
          ((k r.1).serve (Model.static f).answer r.2).bind fun r => K r.1 r.2.log) T) (fun r => ind r.1) ≤
        mean (lawWith (ro ν) ((late C st x (g.log, b, m)).bind fun r =>
          ((k r.1).serve (late C st) r.2).bind fun r => K r.1 r.2.1) T) fun r => ind r.1 := by
      rintro a g' l' (e1 | e1) e2 A' <;> rw [e1, e2]
      · exact ih a A'
      · simp only [Prog.bind, lawWith, PMF.pure_bind]; exact ih a A'
    cases x with
    | oracle z =>
      simp only [Model.answer, late, Prog.bind_map', lawWith_bind, lawWith_call, mean_bind]
      refine mean_mono _ fun r hr => ?_
      simpa only [lawWith_bind, mean_bind] using ih r.1 (g := g) (l := (g.log, b, m)) (T := r.2)
        { A with loc := fun i hi => let ⟨a1, a2, μ, a3⟩ := A.loc i hi; ⟨a1, a2, μ, a3.keeps (R z T r hr).2⟩ }
    | corrupt i => exact quiet (.inl (by simp [Model.answer, Model.static]; rfl)) rfl A
    | ideal c x =>
      by_cases d : ∀ i ∈ c, i ∈ C
      · exact quiet (a := some (x.serve c g.shared).1) (g' := { g with shared := (x.serve c g.shared).2 })
          (l' := (g.log, { b with echoed := (x.serve c g.shared).2 }, m))
          (.inl (by simp only [Model.answer]; rw [if_pos fun i hi => (A.cor i).2 (d i hi)]; rfl))
          (by simp only [late]; rw [if_pos d, hz]; rfl) { A with echoed := rfl }
      · exact quiet (.inl (by simp only [Model.answer]; rw [if_neg fun y => d fun i hi => (A.cor i).1 (y i hi)]; rfl))
          (by simp only [late]; rw [if_neg d]; rfl) A
    | step i run x =>
      have iff : (i ∈ C ∨ x.isLeft ∧ (i, run) ∈ b.begun) ↔
          ¬ (¬ g.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t)) := by
        rw [A.cor i, show (i, run) ∈ b.begun ↔ _ from A.begun i run]
        by_cases a : i ∈ C <;> simp [a]
      by_cases d : i ∈ C ∨ x.isLeft ∧ (i, run) ∈ b.begun
      · exact quiet (.inl (answer_refused f (iff.1 d))) (by simp only [late]; rw [if_pos d]; rfl) A
      have go := answer_step f (not_not.1 (mt iff.2 d))
      obtain ⟨hd, hst, μ, I⟩ : b.desk i = (g.state i).desk ∧ (g.state i).store = st i ∧ ∃ μ, Early (ro ν) i (g.state i)
        (fun n => (i, n) ∈ b.done) (fun n => b.sent (i, n)) (fun n => m (i, n)) T μ := A.loc i fun c => d (.inl c)
      have idle : x.isLeft = false → ∀ a ns, Ahead C st (ro ν) ⟨g.log.add (.step i run x a ns), update g.state i (g.state i),
          g.shared⟩ (g.log.add (.step i run x a ns), b, m) T := fun e a ns =>
        A.stepped (Keeps.refl _) hz (by simp [e]) (by rw [← hd, update_eq_self]) rfl (fun _ _ _ => ⟨.rfl, rfl, rfl⟩) ⟨μ, I⟩
      have orders : ∀ y : Command τ ⊕ P.Order U, x = y.map id .inl →
          late C st (.step i run x) (g.log, b, m) = .ret (some ((b.take i run y).1, []),
            g.log.add (.step i run x (b.take i run y).1 []), (b.take i run y).2, m) →
          mean (lawWith (ro ν) (((Model.static f : Model (P.sealed U lead)).answer (.step i run x) g).bind fun r =>
            ((k r.1).serve (Model.static f).answer r.2).bind fun r => K r.1 r.2.log) T) (fun r => ind r.1) ≤
          mean (lawWith (ro ν) ((late C st (.step i run x) (g.log, b, m)).bind fun r =>
            ((k r.1).serve (late C st) r.2).bind fun r => K r.1 r.2.1) T) fun r => ind r.1 := by
        intro y hy e
        rcases take_cases i run (g.state i).desk y with ⟨t, rfl, k'⟩ | ⟨o, rfl, k' | ⟨p, H, -, k'⟩ | ⟨p, p', v, k1, -, k'⟩ |
          ⟨p, H, past, X, k1, -, k'⟩ | ⟨p, H, past, X, rfl, k1, rfl, k'⟩⟩ <;> subst hy <;>
          simp only [Seals.take, hd, k'] at e
        · exact quiet (.inr (go.trans rfl)) e (A.stepped (s := { g.state i with desk := { (g.state i).desk with
            armed := (run, t) :: (g.state i).desk.armed } }) (Keeps.refl _) hz (by rfl) (by rfl) (by rfl) (fun _ _ _ => ⟨.rfl, rfl, rfl⟩)
            ⟨μ, { I with }⟩)
        · exact quiet (.inr (go.trans (by simp only [Sum.map_inr, k']; rfl))) e
            (A.stepped (Keeps.refl _) hz (by rfl) (by rfl) (by rfl) (fun _ _ _ => ⟨.rfl, rfl, rfl⟩) ⟨μ, I⟩)
        · exact quiet (.inr (go.trans (by simp only [Sum.map_inr, k']; rfl))) e
            (A.stepped (Keeps.refl _) hz (by rfl) (by rfl) (by rfl) (fun _ _ _ => ⟨.rfl, rfl, rfl⟩)
              ⟨μ, I.put (v := ⟨H, [], none⟩) (I.zero H).1.symm (.inl rfl)⟩)
        · exact quiet (.inr (go.trans (by simp only [Sum.map_inr, k']; rfl))) e
            (A.stepped (Keeps.refl _) hz (by rfl) (by rfl) (by rfl) (fun _ _ _ => ⟨.rfl, rfl, rfl⟩)
              ⟨μ, I.put (I.proc p v k1).1 (I.proc p v k1).2⟩)
        · have J := I.put (p := p) (v := ⟨H, past, some X⟩) (I.proc p _ k1).1 (I.proc p _ k1).2
          rw [update_eq_self] at J
          exact quiet (.inr (go.trans (by simp only [Sum.map_inr, k']; rfl))) e
            (A.stepped (Keeps.refl _) (congrArg (insert (i, H, X :: past)) hz) (by rfl) (by rfl) (by rfl) (fun _ _ _ => ⟨.rfl, rfl, rfl⟩) ⟨μ, J⟩)
        have left : (Model.static f : Model (P.sealed U lead)).answer (.step i (X i).1 (Sum.map id .inl (.inr (.go p)))) g =
            .draw (.pure ()) fun _ => (round i (g.state i).store (μ (H, past)) H X past).bind fun r => .ret (some (.done, []),
              ⟨g.log.add (.step i (X i).1 (Sum.map id .inl (.inr (.go p))) .done []), update g.state i { g.state i with
                desk := { (g.state i).desk with procs := update (g.state i).desk.procs p (some ⟨H, X :: past, none⟩) }
                mem := update (g.state i).mem p r.2, vault := update (g.state i).vault (H, X :: past) (some r.1) },
                g.shared⟩) := by
          refine go.trans (congrArg _ (funext fun _ => ?_))
          simp only [Sum.map_inr, k']
          rw [serve_onOracles (S := P.sealed U lead), ← show (g.state i).mem p = μ (H, past) from (I.proc p _ k1).1]
          simp only [round, Prog.bind_eq, Prog.bind_assoc]; rfl
        rw [left, e]
        simp only [Prog.bind, Prog.bind_assoc, lawWith, PMF.pure_bind]
        rw [lawWith_bind, mean_bind]
        rcases hv : (g.state i).vault (H, X :: past) with _ | y
        · rw [← orderless ν (round i (g.state i).store (μ (H, past)) H X past) _ ind T]
          refine mean_mono _ fun r hr => ih _ (A.stepped (R.keeps _ _ r hr) hz (by rfl) (by rfl) (by rfl)
            (fun j c n => ⟨by simp [c], rfl, rfl⟩) ⟨update μ (H, X :: past) r.1.2, ?_⟩)
          simpa only [Set.mem_insert_iff, Prod.mk.injEq, true_and] using
            I.seal k1 hv (R.keeps _ _ r hr) (R.settled (round_plain i _ _ H X past) _ r hr)
        · obtain ⟨_, _, e1, -, e2⟩ := I.vault _ _ _ hv
          cases e1
          rw [e2.law, mean_pure]
          refine ih _ (A.stepped (Keeps.refl _) hz (by rfl) (by rfl) (by rfl) (fun j c n => ⟨by simp [c], rfl, rfl⟩) ⟨μ, ?_⟩)
          have J := I.put (p := p) (v := ⟨H, X :: past, none⟩) rfl (.inr (by simp [hv]))
          have e3 : (fun n => (i, n) ∈ insert (i, H, X :: past) b.done) = fun n => (i, n) ∈ b.done := funext fun n => by
            have : (i, H, X :: past) ∈ b.done := (I.done _).2 (by simp [hv])
            rw [Set.insert_eq_of_mem this]
          simp only [e3, ← hv, update_eq_self]
          exact J
      rcases x with t | o | ⟨H, _ | ⟨X, past⟩⟩
      · exact orders (.inl t) rfl (by simp only [late]; rw [if_neg d]; rfl)
      · exact orders (.inr o) rfl (by simp only [late]; rw [if_neg d]; rfl)
      · exact quiet (.inr (go.trans rfl)) (by simp only [late]; rw [if_neg d]; rfl) (idle rfl _ _)
      have cond : (X i).1 = run ∧ Ready P U lead H X past #{j ∈ U.signers H | (j, H, X :: past) ∈ g.shared}
          ((H, past) ∈ (g.state i).opened) ↔ (X i).1 = run ∧
          Ready P U lead H X past #{j ∈ U.signers H | (j, H, X :: past) ∈ b.echoed} (b.sent (i, H, past) ≠ none) := by
        rw [hz, I.opened]
      have left : (Model.static f : Model (P.sealed U lead)).answer (.step i run (.inr (.inr (H, X :: past)))) g =
          .draw (.pure ()) fun _ => (fun r : (P.Said U × List (Note τ)) × P.Sealer U => Prog.ret (some r.1,
            ⟨g.log.add (.step i run (.inr (.inr (H, X :: past))) r.1.1 r.1.2), update g.state i r.2, g.shared⟩))
          (match (g.state i).vault (H, X :: past) with
          | some y => if (X i).1 = run ∧ Ready P U lead H X past #{j ∈ U.signers H | (j, H, X :: past) ∈ g.shared}
              ((H, past) ∈ (g.state i).opened) then
            ((.ran H y.1, y.2), { g.state i with opened := insert (H, X :: past) (g.state i).opened })
            else ((.refused, []), g.state i)
          | none => ((.refused, []), g.state i)) := go.trans rfl
      by_cases o : Opens lead b i run H X past
      swap
      · refine quiet (.inr (left.trans ?_)) (by simp only [late]; rw [if_neg d, if_neg o]; rfl) (idle rfl .refused [])
        rcases hv : (g.state i).vault (H, X :: past) with _ | y
        · rfl
        · simp only []; rw [if_neg fun c => o ⟨(I.done _).2 (by simp [hv]), cond.1 c⟩]
      obtain ⟨y, hv⟩ := Option.ne_none_iff_exists'.1 ((I.done _).1 o.1)
      simp only [hv, if_pos (cond.2 o.2)] at left
      rcases hs : b.sent (i, H, X :: past) with _ | y'
      · obtain ⟨_, _, e1, -, e2⟩ := I.vault _ _ _ hv
        cases e1
        have e3 : m (i, H, past) = μ (H, past) := o.2.2.before.elim (fun c => by rw [c, (I.zero H).1]; exact (I.zero H).2)
          fun c => let ⟨_, c⟩ := Option.ne_none_iff_exists'.1 c; (I.sent _ _ c).2
        rw [left]
        simp only [late]; rw [if_neg d, if_pos o, hs]
        simp only [Prog.bind, Prog.bind_assoc, lawWith, PMF.pure_bind, e3, ← hst]
        rw [lawWith_bind (round ..), e2.law, PMF.pure_bind]
        refine ih _ (A.stepped (Keeps.refl _) hz (by rfl) (by rw [← hd, update_eq_self]) (by rfl) (fun j c n => ⟨.rfl,
          update_of_ne (fun y => c (Prod.mk.inj y).1) .., update_of_ne (fun y => c (Prod.mk.inj y).1) ..⟩) ⟨μ, ?_⟩)
        have e4 : ∀ {γ : Type} (F : τ.Id × P.Node U → γ) v, (fun n => update F (i, H, X :: past) v (i, n)) =
            update (fun n => F (i, n)) (H, X :: past) v := fun F v => funext fun n => by
          by_cases c : n = (H, X :: past)
          · subst c; simp
          · rw [update_of_ne c, update_of_ne fun y => c (Prod.mk.inj y).2]
        simp only [e4]
        exact I.open hv
      · obtain rfl : y = y' := Option.some.inj (hv.symm.trans (I.sent _ _ hs).1)
        rw [Set.insert_eq_of_mem ((I.opened _).2 (by simp [hs]))] at left
        exact quiet (.inr left) (by simp only [late]; rw [if_neg d, if_pos o, hs]; rfl) (idle rfl _ _)
end Resets
