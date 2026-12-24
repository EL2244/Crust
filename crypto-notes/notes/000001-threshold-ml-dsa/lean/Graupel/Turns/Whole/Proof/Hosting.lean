import Graupel.Turns.Crew.Proof.RandomKeys
import Graupel.Turns.Whole.Statement.Layers.Outer
/-! # Graupel with tokens: the calls of a step, the game's rules, and simulations -/
noncomputable section
namespace Graupel.Turns.Whole
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (via_twice serve_kept map_twice map_done map_then then_map then_assoc)
open scoped ENNReal
export Crew (Only Only.via_eq Only.serve_eq Only.fixed_eq Only.mono Only.bind Only.map Only.via Only.ite only_true only_call
  only_each only_mapM only_digest only_forEach only_openAll only_pick only_pad usual_pad usual_coins usual_shareValue Below'
  mem_fixed)
variable {Q Q' α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {n : ℕ} {E : Evaluator}

instance : ∀ x : Keyed, Countable x.Ans := by rintro (_ | _ | _) <;> infer_instance
instance : ∀ c : PairCall, Countable c.Ans := by rintro ⟨_, _ | _⟩ <;> infer_instance
instance : ∀ c : Cell, Countable c.Ans := by rintro (_ | _) <;> infer_instance

/-! ## Graupel's code inside the scheme's code -/
theorem old_pure (a : α) : old (E := E) (pure a) = pure a := rfl
theorem old_bind (p : Graupel.Code E α) (f : α → Graupel.Code E β) : old (p >>= f) = old p >>= fun a => old (f a) :=
  Hop.via_bind ..
theorem old_map (p : Graupel.Code E α) (f : α → β) : old (f <$> p) = f <$> old p := Hop.via_map ..
theorem old_ite (c : Prop) {_ : Decidable c} (p p' : Graupel.Code E α) : old (ite c p p') = ite c (old p) (old p') := by
  split_ifs <;> rfl
theorem leaves_old {P : α → Prop} {p : Graupel.Code E α} (h : Leaves P p) : Leaves P (old p) := Proof.Text.leaves_via h _

/-! ## The calls of a step -/
section
variable {P : Call E ⊕ Extra → Prop}
theorem only_old {p : Graupel.Code E α} (h : Only (fun x => P (.inl x)) p) : Only P (old p) := h.via fun _ u => only_call u
theorem only_new {x : Extra} (h : P (.inr x)) : Only P (new (E := E) x) := only_call h
theorem only_among {D : Finset Party} {f : Party → Code E Key} (h : ∀ j ∈ D, Only P (f j)) : Only P (among D f) :=
  only_each fun j => by split_ifs with u; exacts [(h j u).map, trivial]
theorem only_elim {o : Option α} {f : α → Code E β} (h : ∀ v, Only P (f v)) :
    Only P (o.elim (pure none) fun v => some <$> f v) := by cases o; exacts [trivial, (h _).map]
theorem only_padResponse {q : Secrets} {D g x} (h : ∀ j ∈ D.erase q.id, P (.inr (.prf j (.pad (min q.id j) (max q.id j) g x)))) :
    Only P (padResponse (E := E) q D g x) :=
  (only_each fun j => by split_ifs with u; exacts [only_new (h j u), trivial]).map
end
/-- A call of party i in a step that is neither the first online round nor an approval. A pad names the pair, a coin or a
token names the party, and no gate value, mask, approval value or approval key is read. -/
def Usual (i : Party) : Call E ⊕ Extra → Prop
  | .inl x => Crew.Usual i x
  | .inr (.hash _) => True
  | .inr (.prf j (.token k ..)) => j = i ∧ k = i
  | .inr (.prf j (.pad lo hi ..)) => j ≠ i ∧ lo = min i j ∧ hi = max i j
  | .inr _ => False
section
variable (Z : Sizes) (q : Secrets) (D : Finset Party)
theorem usual_commitW (s rid a b) : Only (Crew.Usual q.id) (commitW (E := E) q D s rid a b) :=
  (usual_coins ..).bind fun _ => (usual_coins ..).bind fun _ => (usual_pad ..).bind fun _ => (usual_coins ..).bind fun _ =>
    Only.bind (only_call trivial) fun _ => trivial
theorem usual_padResponse (g x) : Only (Usual q.id) (padResponse (E := E) q D g x) :=
  only_padResponse fun _ u => ⟨(Finset.mem_erase.1 u).1, rfl, rfl⟩
theorem usual_shareLock (rid view a k) : Only (Usual q.id) (shareLock (E := E) q D rid view a k) := by
  unfold shareLock
  repeat first
    | exact trivial
    | refine Only.bind (by first
        | exact only_old (only_call trivial) | exact only_old (usual_pad ..) | exact only_old (usual_coins ..)
        | exact only_old (only_each fun _ => only_call trivial) | exact only_new ⟨rfl, rfl⟩) fun _ => ?_
theorem usual_shareResponse (s1 view a k) : Only (Usual q.id) (shareResponse (E := E) Z q D s1 view a k) := by
  unfold shareResponse
  exact Only.ite ((only_new trivial).bind fun _ => (usual_padResponse ..).map)
    ((only_old (only_call trivial)).bind fun _ => (only_old (usual_coins ..)).bind fun _ => (usual_padResponse ..).map)
end
/-- The input is neither a request to open nor a request to approve. -/
def Other : Input → Prop | .opening .. | .approval .. => False | _ => True
variable (F : Primitives E) (Z : Sizes) (C : Finset Party)
theorem usual_step (s : State E) (r) {x} (h : Other x) : Only (Usual s.secrets.id) (step Z s r x) := by
  have hash (y) : Only (Crew.Usual s.secrets.id) (Graupel.hash (E := E) y) := only_call trivial
  unfold step
  dsimp only
  split
  all_goals try exact False.elim h
  all_goals repeat' first
    | with_reducible refine Only.ite ?_ ?_
    | with_reducible exact usual_shareLock ..
    | with_reducible exact usual_shareResponse ..
    | with_reducible refine Only.bind ?_ fun _ => ?_
    | with_reducible refine Only.map ?_
    | refine only_old (P := Usual s.secrets.id) (show Only (Crew.Usual s.secrets.id) _ from ?_)
    | with_reducible refine only_forEach fun _ _ _ => ?_
    | with_reducible refine only_each fun _ => ?_
    | with_reducible refine only_mapM (fun _ => ?_) _
    | with_reducible refine only_openAll (fun _ _ => ?_) ..
    | with_reducible exact hash _
    | with_reducible exact usual_coins ..
    | with_reducible exact usual_commitW ..
    | with_reducible exact usual_shareValue ..
    | with_reducible exact only_pick (fun _ => trivial) ..
    | with_reducible refine only_elim fun _ => ?_
    | split
    | exact trivial
    | exact only_call trivial
    | exact fun _ => trivial
/-- The calls of any step name the pair of parties or the party itself. -/
def Paired (i : Party) : Call E ⊕ Extra → Prop
  | .inl (.prf j (.gate lo hi ..)) => lo = min i j ∧ hi = max i j
  | .inr (.approval j x) => x.lo = min i j ∧ x.hi = max i j
  | .inr (.mask _) => True
  | x => Usual i x
theorem Usual.paired {i : Party} (x : Call E ⊕ Extra) (h : Usual i x) : Paired i x := by
  rcases x with (_ | _ | ⟨_, _ | _ | _⟩) | (_ | _ | _ | _) <;> first | exact h | exact False.elim h
theorem paired_step (s : State E) (r x) : Only (Paired s.secrets.id) (step Z s r x) := by
  by_cases h : Other x
  · exact (usual_step Z s r h).mono Usual.paired
  have dig (pk m) : Only (Paired s.secrets.id) (old (digest (shake (E := E)) pk m)) :=
    only_old (only_digest (fun _ => only_call trivial) ..)
  unfold step
  dsimp only
  split
  all_goals try exact (h trivial).elim
  · exact Only.ite ((dig ..).bind fun _ => (only_among fun _ _ => only_new ⟨rfl, rfl⟩).map) trivial
  · split
    · refine Only.ite ((dig ..).bind fun _ => Only.bind (only_new trivial) fun _ => Only.bind ?_ fun _ =>
        (only_among fun _ _ => only_call ⟨rfl, rfl⟩).bind fun _ => Only.bind (only_each fun a => ?_) fun _ => trivial) trivial
      · exact (only_among fun _ _ => only_call ⟨rfl, rfl⟩).bind fun _ => (only_among fun _ _ => only_new ⟨rfl, rfl⟩).map
      · exact Option.rec trivial (fun _ => Only.map (only_new trivial)) (ite ..)
    · trivial
  · trivial
/-- A command or a message reads the party's number and table alone. -/
theorem input_same {p p' : Secrets} (id : p.id = p'.id) (table : p.table = p'.table) (x) : input Z p x = input Z p' x := by
  unfold input; rw [id, table]

/-! ## A step neither reads nor changes the stored keys -/
def reseat (p : Secrets) (y : Output × State E) : Output × State E := (y.1, { y.2 with secrets := p })
theorem step_keys (k : Party → Key) (p : Secrets) (s1 run batch r x) :
    step (E := E) Z ⟨{ p with keys := k }, s1, run, batch⟩ r x =
      reseat { p with keys := k } <$> step Z ⟨p, s1, run, batch⟩ r x := by
  have bind {α : Type} {f : Output × State E → Output × State E} {q : Code E α} {g g' : α → Code E (Output × State E)}
      (h : ∀ a, g' a = f <$> g a) : q >>= g' = f <$> (q >>= g) := (congrArg _ (funext h)).trans (then_map ..).symm
  have map {α : Type} {f : Output × State E → Output × State E} {q : Code E α} {g g' : α → Output × State E}
      (h : ∀ a, g' a = f (g a)) : g' <$> q = f <$> g <$> q := (congrArg (· <$> q) (funext h)).trans (map_twice ..).symm
  have cond {f : Output × State E → Output × State E} {c : Prop} {_ : Decidable c} {a b a' b' : Code E (Output × State E)}
      (h : a' = f <$> a) (h' : b' = f <$> b) : ite c a' b' = f <$> ite c a b := by split_ifs <;> assumption
  have e₀ : coins (E := E) { p with keys := k } = coins p := rfl
  have e₁ : commitW (E := E) { p with keys := k } = commitW p := by
    unfold commitW
    rw [e₀, show pad (E := E) { p with keys := k } = pad p from rfl, show phaseShare { p with keys := k } = phaseShare p from rfl]
  have e₂ : shareLock (E := E) { p with keys := k } = shareLock p := rfl
  have e₃ : shareValue (E := E) { p with keys := k } = shareValue p := rfl
  have e₄ : shareResponse (E := E) Z { p with keys := k } = shareResponse Z p := rfl
  have e₅ : maskKeys (E := E) { p with keys := k } = maskKeys p := rfl
  have e₆ : gateValue (E := E) { p with keys := k } = gateValue p := rfl
  have e₇ : approvalValue (E := E) { p with keys := k } = approvalValue p := rfl
  unfold step
  dsimp only
  rw [e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇]
  simp only [old_bind, old_map, old_ite, old_pure]
  split
  all_goals repeat' first | refine cond ?_ ?_ | refine bind fun _ => ?_ | exact map fun _ => rfl | split | rfl
/-- A step keeps the party's secrets. -/
theorem step_secrets (s : State E) (r x) : Leaves (·.2.secrets = s.secrets) (step Z s r x) := by
  have := step_keys Z s.secrets.keys s.secrets s.s1 s.run s.batch r x
  rw [show step Z s r x = _ from this]
  exact leaves_map _ fun _ => rfl

/-! ## The game's rules -/
abbrev Conf := Config (scheme F Z)
def Allowed (w : Log (scheme F Z)) (i : Party) (r : ℕ) (x : Command types ⊕ Input) : Prop :=
  ¬ w.Corrupt i ∧ (model F Z).allows w i r x ∧ (x.isLeft → ∀ t, ¬ w.Started i r t)
def after (g : Conf F Z) (i : Party) (r : ℕ) (x : Command types ⊕ Input) (y : Output × State E) : Conf F Z :=
  ⟨g.log.add (.step i r x y.1 []), update g.state i y.2, ()⟩
section
variable (ora : (z : Oracle) → (Party → State E) → σ → Prog Q R (z.Ans × σ))
  (act : ℕ → Input → State E → (Party → State E) → σ → Prog Q R ((Output × State E) × σ))
theorem hosting_step (i r x g u) : hosting F Z ora act (.step i r x) (g, u) = if Allowed F Z g.log i r x then
      (fun y => (some (y.1.1, []), after F Z g i r x y.1, y.2)) <$> (input Z (g.state i : State E).secrets x).elim
        (pure ((.refused, g.state i), u)) fun x => act r x (g.state i) g.state u
    else pure (none, g, u) := by
  by_cases h : Allowed F Z g.log i r x
  · exact (if_pos h).trans (if_pos h).symm
  · exact (if_neg h).trans (if_neg h).symm
theorem hosting_via (f : (x : Q) → Prog Q' R' (R x)) (x g) : (hosting F Z ora act x g).via f =
    hosting F Z (fun z s u => (ora z s u).via f) (fun r x s t u => (act r x s t u).via f) x g := by
  obtain ⟨g, u⟩ := g
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact Hop.via_map ..
  · rw [hosting_step, hosting_step]
    split_ifs
    · refine (Hop.via_map ..).trans ?_
      cases input Z (g.state i : State E).secrets x <;> rfl
    · rfl
  · rfl
  · exact x.elim
/-- A host below the game's code joins its state to the side state. -/
theorem hosting_serve (h : (x : Q) → τ → Prog Q' R' (R x × τ)) (x g u t) : (hosting F Z ora act x (g, u)).serve h t =
    (fun y => ((y.1, y.2.1, y.2.2.1), y.2.2.2)) <$>
      hosting F Z (fun z s (v : σ × τ) => (fun y => (y.1.1, y.1.2, y.2)) <$> (ora z s v.1).serve h v.2)
        (fun r x s s' v => (fun y => (y.1.1, y.1.2, y.2)) <$> (act r x s s' v.1).serve h v.2) x (g, u, t) := by
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · refine (serve_map ..).trans (Eq.symm ?_)
    exact (map_twice ..).trans (map_twice ..)
  · rw [hosting_step, hosting_step]
    split_ifs
    · refine (serve_map ..).trans (Eq.trans ?_ (map_twice ..).symm)
      cases input Z (g.state i : State E).secrets x
      · rfl
      · symm; exact map_twice ..
    · rfl
  · rfl
  · exact x.elim
end
theorem opening_via (ora : (z : Graupel.Oracle) → Prog Q R z.Ans) (f : (x : Q) → Prog Q' R' (R x)) :
    (opening F Z C ora).via f = opening F Z C fun z => (ora z).via f := by
  simp only [opening, Hop.via_map, via_twice]

/-! ## Simulations -/
section
variable {ora : (z : Oracle) → (Party → State E) → σ → Prog Q R (z.Ans × σ)}
  {act : ℕ → Input → State E → (Party → State E) → σ → Prog Q R ((Output × State E) × σ)}
  {ora' : (z : Oracle) → (Party → State E) → τ → Prog Q' R' (z.Ans × τ)}
  {act' : ℕ → Input → State E → (Party → State E) → τ → Prog Q' R' ((Output × State E) × τ)}
/-- A relation on the log, the parties' states and the side states, kept by oracle calls, refusals and steps, is kept by
each move. The two sides have one log. -/
theorem hosting_le (g : (z : Q) → R z) (g' : (z : Q') → R' z)
    (Rel : Log (scheme F Z) → (Party → State E) → σ → (Party → State E) → τ → Prop)
    (same : ∀ w s u s' u' i x, Rel w s u s' u' → ¬ w.Corrupt i → input Z (s i).secrets x = input Z (s' i).secrets x)
    (oracle : ∀ w s u s' u' z, Rel w s u s' u' →
      Below' (fun a b => a.1 = b.1 ∧ Rel w s a.2 s' b.2) (fixed g (ora z s u)) (fixed g' (ora' z s' u')))
    (refused : ∀ w s u s' u' i r x, Rel w s u s' u' → Allowed F Z w i r x → input Z (s i).secrets x = none →
      Rel (w.add (.step i r x Output.refused [])) s u s' u')
    (step : ∀ w s u s' u' i r x y, Rel w s u s' u' → Allowed F Z w i r x → input Z (s i).secrets x = some y →
      Below' (fun a b => a.1.1 = b.1.1 ∧ Rel (w.add (.step i r x a.1.1 [])) (update s i a.1.2) a.2 (update s' i b.1.2) b.2)
        (fixed g (act r y (s i) s u)) (fixed g' (act' r y (s' i) s' u')))
    (x : Move (scheme F Z)) (c : Conf F Z × σ) (c' : Conf F Z × τ) (G G' : _ → ℝ≥0∞)
    (rel : c.1.log = c'.1.log ∧ Rel c.1.log c.1.state c.2 c'.1.state c'.2)
    (le : ∀ r d d', d.1.log = d'.1.log ∧ Rel d.1.log d.1.state d.2 d'.1.state d'.2 → G (r, d) ≤ G' (r, d')) :
    avg (fixed g (hosting F Z ora act x c)) G ≤ avg (fixed g' (hosting F Z ora' act' x c')) G' := by
  obtain ⟨⟨w, s, _⟩, u⟩ := c
  obtain ⟨⟨w', s', _⟩, u'⟩ := c'
  obtain ⟨rfl, rel⟩ : w = w' ∧ Rel w s u s' u' := rel
  have stay {r} : avg (.pure (r, (⟨w, s, ()⟩, u))) G ≤ avg (.pure (r, (⟨w, s', ()⟩, u'))) G' := by
    rw [avg_pure, avg_pure]; exact le _ _ _ ⟨rfl, rel⟩
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · refine (congrArg (avg · G) (fixed_map ..)).trans_le (le_of_le_of_eq ?_ (congrArg (avg · G') (fixed_map ..)).symm)
    rw [avg_map, avg_map]
    exact oracle w s u s' u' z rel _ _ fun a b e =>
      (le a.1 (⟨w, s, ()⟩, a.2) (⟨w, s', ()⟩, b.2) ⟨rfl, e.2⟩).trans_eq (congrArg (fun v => G' (v, ⟨w, s', ()⟩, b.2)) e.1)
  · rw [hosting_step, hosting_step]
    dsimp only
    split_ifs with ok
    swap; · exact stay
    erw [fixed_map, fixed_map, avg_map, avg_map, ← same w s u s' u' i x rel ok.1]
    cases e : input Z (s i).secrets x with
    | none =>
      refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
      refine le _ _ _ ⟨rfl, ?_⟩
      have := refused w s u s' u' i r x rel ok e
      rwa [← update_eq_self i s, ← update_eq_self i s'] at this
    | some y =>
      refine step w s u s' u' i r x y rel ok e _ _ fun a b h => ?_
      exact (le _ _ (after F Z ⟨w, s', ()⟩ i r x b.1, b.2) ⟨congrArg (fun o => w.add (.step i r x o [])) h.1, h.2⟩).trans_eq
        (congrArg (fun v => G' (some (v, []), _, b.2)) h.1)
  · exact stay
  · exact x.elim
end
/-- The parties' states at the start. -/
def Fresh (w : Log (scheme F Z)) (s : Party → State E) : Prop := w.events = C.toList.map (Event.corrupt (S := scheme F Z)) ∧
  ∃ (share : Party → RQ) (s1 : Party → Vec 5 Fq) (K : Party × Party → Key), s = fun i => ⟨⟨i, Z.f + 1, Z.N, w.pub,
    F.hash (.inr (.key w.pub.toPublished Z)), share i, fun j => K (min i j, max i j)⟩, s1 i, fun _ => .idle, fun _ => none⟩
theorem leaves_opening (ora : (z : Graupel.Oracle) → Prog Q R z.Ans) : Leaves (fun y => Fresh F Z C y.2.log y.2.state ∧
    y.1 = (y.2.log.pub, fun i => if i ∈ C then some (y.2.state i) else none)) (opening F Z C ora) := by
  refine Proof.Text.leaves_then (P := fun d => ∃ (share : Party → RQ) (s1 : Party → Vec 5 Fq) (K : Party × Party → Key),
    d.2 = fun i => (⟨⟨i, Z.f + 1, Z.N, d.1, F.hash (.inr (.key d.1.toPublished Z)), share i, fun j => K (min i j, max i j)⟩,
      s1 i, fun _ => .idle, fun _ => none⟩ : State E)) (Proof.Text.leaves_via ?_ _) fun d h => ⟨⟨rfl, h⟩, rfl⟩
  exact leaves_bind (leaves_true _) fun _ _ _ _ _ => ⟨_, _, _, rfl⟩
/-- A game on oracles with the laws ν, from the oracles of the dealer, the first side state, the answers to oracle calls,
the steps and the verdict. -/
def hosted (ν : (z : Q) → PMF (R z)) (dealer : (z : Graupel.Oracle) → Prog Q R z.Ans) (u : σ)
    (ora : (z : Oracle) → (Party → State E) → σ → Prog Q R (z.Ans × σ))
    (act : ℕ → Input → State E → (Party → State E) → σ → Prog Q R ((Output × State E) × σ))
    (last : α → Conf F Z × σ → Prog Q R Bool) : Game (Given E) (Moves F Z) α :=
  .on ν ((fun y => (y.1, y.2, u)) <$> opening F Z C dealer) (hosting F Z ora act) last
/-- A simulation between two games on the same oracles, from a relation at each fixed table. -/
theorem hosted_le [∀ z, Countable (R z)] {ν : (z : Q) → PMF (R z)} {dealer} {u : σ} {u' : τ} {ora act last ora' act' last'}
    (Rel : ((c : Q) → R c) → Log (scheme F Z) → (Party → State E) → σ → (Party → State E) → τ → Prop)
    (first : ∀ g w s, Fresh F Z C w s → Rel g w s u s u')
    (move : ∀ g x c c' (G G' : _ → ℝ≥0∞), c.1.log = c'.1.log ∧ Rel g c.1.log c.1.state c.2 c'.1.state c'.2 →
      (∀ r d d', d.1.log = d'.1.log ∧ Rel g d.1.log d.1.state d.2 d'.1.state d'.2 → G (r, d) ≤ G' (r, d')) →
      avg (fixed g (hosting F Z ora act x c)) G ≤ avg (fixed g (hosting F Z ora' act' x c')) G')
    (fin : ∀ g a (c : Conf F Z × σ) (c' : Conf F Z × τ), c.1.log = c'.1.log → Rel g c.1.log c.1.state c.2 c'.1.state c'.2 →
      fixed g (last a c) true ≤ fixed g (last' a c') true) (A : Given E → Prog (Move (scheme F Z)) (Moves F Z) α) :
    (hosted F Z C ν dealer u ora act last).chance A ≤ (hosted F Z C ν dealer u' ora' act' last').chance A := by
  refine on_le _ (fun g c c' => c.1.log = c'.1.log ∧ Rel g c.1.log c.1.state c.2 c'.1.state c'.2) (fun g G G' le => ?_) move
    (fun g a c c' h => fin g a c c' h.1 h.2) A
  refine ((congrArg (avg · G) (fixed_map ..)).trans (avg_map ..)).trans_le
    (le_of_le_of_eq ?_ ((congrArg (avg · G') (fixed_map ..)).trans (avg_map ..)).symm)
  exact avg_le_avg fun y m => le _ _ _ ⟨rfl, first g _ _ (mem_fixed (leaves_opening F Z C _) g y m).1⟩
end Graupel.Turns.Whole
