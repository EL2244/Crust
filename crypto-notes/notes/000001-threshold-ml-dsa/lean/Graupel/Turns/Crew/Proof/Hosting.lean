import Common.Hops.Proof.On
import Graupel.Proof.Top.OutKeys
import Graupel.Turns.Crew.Proof.Plan
/-! # Graupel by turns: the game's rules, simulations, and code whose calls meet a condition -/
noncomputable section
namespace Graupel.Turns.Crew
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (via_twice serve_kept map_twice map_done map_then then_map then_assoc)
open scoped ENNReal
variable {Q Q' α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {n : ℕ}

instance : ∀ z : Oracle, Countable z.Ans := by rintro (_ | _) <;> infer_instance
instance : ∀ z : Private, Countable z.Ans := by rintro (_ | _ | _) <;> infer_instance
instance : ∀ c : Cells, Countable c.Ans := by rintro (_ | _ | _) <;> infer_instance

/-! ## Code whose calls meet a condition -/
/-- On each path, each call meets P. -/
def Only (P : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only P (k b)
  | .ask x k => P x ∧ ∀ r, Only P (k r)
section
variable {P P' : Q → Prop}
theorem Only.via_eq {p : Prog Q R α} (h : Only P p) {f f' : (x : Q) → Prog Q' R' (R x)} (e : ∀ x, P x → f x = f' x) :
    p.via f = p.via f' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask x k ih =>
    show (f x >>= fun r => (k r).via f) = f' x >>= fun r => (k r).via f'
    rw [e x h.1]; exact congrArg _ (funext fun r => ih r (h.2 r))
theorem Only.serve_eq {p : Prog Q R α} (h : Only P p) {f f' : (x : Q) → σ → Prog Q' R' (R x × σ)} (e : ∀ x s, P x → f x s = f' x s)
    (s : σ) : p.serve f s = p.serve f' s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (h b) s)
  | ask x k ih =>
    show (f x s >>= fun r => (k r.1).serve f r.2) = f' x s >>= fun r => (k r.1).serve f' r.2
    rw [e x s h.1]; exact congrArg _ (funext fun r => ih r.1 (h.2 r.1) r.2)
/-- Two routes that give each allowed call the same distribution at fixed tables give the program the same one. -/
theorem Only.fixed_eq {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {p : Prog Q R α} (h : Only P p) {g : (z : Z) → V z}
    {g' : (z : Z') → V' z} {f : (x : Q) → Prog Z V (R x)} {f' : (x : Q) → Prog Z' V' (R x)}
    (e : ∀ x, P x → fixed g (f x) = fixed g' (f' x)) : fixed g (p.via f) = fixed g' (p.via f') := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b (h b))
  | ask x k ih =>
    show fixed g (f x >>= fun r => (k r).via f) = fixed g' (f' x >>= fun r => (k r).via f')
    rw [fixed_bind, fixed_bind, e x h.1]; exact congrArg _ (funext fun r => ih r (h.2 r))
theorem Only.mono {p : Prog Q R α} (h : Only P p) (e : ∀ x, P x → P' x) : Only P' p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨e x h.1, fun r => ih r (h.2 r)⟩
theorem Only.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Only P p) (h' : ∀ a, Only P (f a)) : Only P (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Only.map {p : Prog Q R α} {g : α → β} (h : Only P p) : Only P (g <$> p) := h.bind fun _ => trivial
theorem Only.via {P₁ : Q' → Prop} {p : Prog Q R α} (h : Only P p) {f : (x : Q) → Prog Q' R' (R x)} (e : ∀ x, P x → Only P₁ (f x)) :
    Only P₁ (p.via f) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact Only.bind (p := f x) (e x h.1) fun r => ih r (h.2 r)
theorem Only.ite {c : Prop} {_ : Decidable c} {a b : Prog Q R α} (h : Only P a) (h' : Only P b) : Only P (ite c a b) := by
  split_ifs <;> assumption
theorem only_true (p : Prog Q R α) : Only (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem only_call {x : Q} (h : P x) : Only P (call x : Prog Q R _) := ⟨h, fun _ => trivial⟩
theorem only_each {f : Fin n → Prog Q R α} (h : ∀ i, Only P (f i)) : Only P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem only_mapM {f : β → Prog Q R γ} (h : ∀ b, Only P (f b)) (l : List β) : Only P (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons b l ih => rw [List.mapM_cons]; exact (h b).bind fun _ => ih.bind fun _ => trivial
theorem only_digest {H : Bytes → Prog Q R Out} (h : ∀ y, Only P (H y)) (k m) : Only P (digest H k m) :=
  (h _).bind fun _ => (h _).bind fun _ => trivial
end

/-! ## The calls of Graupel's steps -/
variable {E : Evaluator}
section
variable {P : Call E → Prop}
theorem only_forEach {L : Fin n → Option β} {f : Fin n → β → Graupel.Code E γ} (h : ∀ a v, L a = some v → Only P (f a v)) :
    Only P (forEach L f) := only_each fun a => by
  cases e : L a; exacts [trivial, (h a _ e).map]
theorem only_openAll {D : Finset Party} {commit : Party → Opener → Graupel.Code E (Digest × β)} (h : ∀ j o, Only P (commit j o)) (L o) :
    Only P (openAll D commit L o) := (only_each fun _ => by split_ifs; exacts [(h _ _).map, trivial]).map
theorem only_pick (ora : ∀ y, P (.oracle (.H y))) (A μ w) : Only P (pickChallenge (E := E) A μ w) := by
  unfold pickChallenge
  refine Only.bind (only_each fun _ => only_call (ora _)) fun _ => ?_
  exact Only.bind (only_each fun _ => Only.map (only_call (ora _))) fun _ => trivial
theorem only_pad {q : Secrets} {D m x} (h : ∀ j ∈ D.erase q.id, P (.prf j (.pad (min q.id j) (max q.id j) m x))) :
    Only P (pad (E := E) q D m x) := (only_each fun j => by split_ifs with u; exacts [only_call (h j u), trivial]).map
end
/-- A call of party i in a step that is not Graupel's first online round. A pad names the pair, a coin names the party,
and neither a gate value nor the oracle of Graupel's gate is read. -/
def Usual (i : Party) : Call E → Prop
  | .prf j (.pad lo hi ..) => j ≠ i ∧ lo = min i j ∧ hi = max i j
  | .prf j (.coins k ..) => j = i ∧ k = i
  | .prf _ (.gate ..) | .oracle (.gate ..) => False
  | _ => True
section
variable (q : Secrets) (D : Finset Party)
theorem usual_pad (m x) : Only (Usual q.id) (pad (E := E) q D m x) := only_pad fun _ u => ⟨(Finset.mem_erase.1 u).1, rfl, rfl⟩
theorem usual_coins (s u x) : Only (Usual q.id) (coins (E := E) q s u x) := only_call ⟨rfl, rfl⟩
theorem usual_commitW (s rid a b) : Only (Usual q.id) (commitW (E := E) q D s rid a b) :=
  (usual_coins ..).bind fun _ => (usual_coins ..).bind fun _ => (usual_pad ..).bind fun _ => (usual_coins ..).bind fun _ =>
    Only.bind (only_call trivial) fun _ => trivial
theorem usual_shareValue (view a k) : Only (Usual q.id) (shareValue (E := E) q D view a k) :=
  Only.bind (only_call trivial) fun _ => (usual_coins ..).bind fun _ => (usual_pad ..).map
theorem usual_shareResponse (rid view a k) : Only (Usual q.id) (shareResponse (E := E) q D rid view a k) := by
  unfold shareResponse
  repeat first
    | exact trivial
    | refine Only.bind (by first | exact only_call trivial | exact usual_pad .. | exact usual_coins .. | exact only_each fun _ => only_call trivial) fun _ => ?_
end
def NoSign : Graupel.Input → Prop | .sign .. => False | _ => True
theorem usual_step (s : State E) (r) {x} (h : NoSign x) : Only (Usual s.secrets.id) (Graupel.step s r x) := by
  have hash (y) : Only (Usual s.secrets.id) (Graupel.hash (E := E) y) := only_call trivial
  unfold Graupel.step
  dsimp only
  split
  all_goals try exact False.elim h
  all_goals repeat' first
    | with_reducible refine Only.ite ?_ ?_
    | with_reducible refine Only.bind ?_ fun _ => ?_
    | with_reducible refine Only.map ?_
    | with_reducible refine only_forEach fun _ _ _ => ?_
    | with_reducible refine only_each fun _ => ?_
    | with_reducible refine only_mapM (fun _ => ?_) _
    | with_reducible refine only_openAll (fun _ _ => ?_) ..
    | with_reducible exact hash _
    | with_reducible exact usual_coins ..
    | with_reducible exact usual_commitW ..
    | with_reducible exact usual_shareValue ..
    | with_reducible exact usual_shareResponse ..
    | with_reducible exact only_pick (fun _ => trivial) ..
    | split
    | exact trivial
    | exact only_call trivial
    | exact fun _ => trivial
variable (F : Primitives E) (Z : Sizes) (C : Finset Party)
theorem input_noSign {p x y} (h : input Z p x = some (.other y)) : NoSign y := by
  unfold input at h
  split at h <;> first | (split_ifs at h; cases h; trivial) | (split_ifs at h; cases h) | cases h
  rename_i no
  cases y <;> first | trivial | exact (no _ _ _ _ rfl).elim
/-- A command or a message reads the party's number and table alone. -/
theorem input_same {p p' : Secrets} (id : p.id = p'.id) (table : p.table = p'.table) (x) : input Z p x = input Z p' x := by
  unfold input; rw [id, table]
/-- A step keeps the party's secrets. -/
theorem old_secrets (s : State E) (r x) : Leaves (·.2.secrets = s.secrets) (Graupel.step s r x) := by
  have := Out.step_keys s.secrets.keys s.secrets s.run s.batch r x
  rw [show Graupel.step s r x = _ from this]
  exact leaves_map _ fun _ => rfl

/-! ## The game's rules -/
abbrev Conf := Config (scheme F Z)
def Allowed (w : Log (scheme F Z)) (i : Party) (r : ℕ) (x : Command types ⊕ Graupel.Input) : Prop :=
  ¬ w.Corrupt i ∧ (model F Z).allows w i r x ∧ (x.isLeft → ∀ t, ¬ w.Started i r t)
def after (g : Conf F Z) (i : Party) (r : ℕ) (x : Command types ⊕ Graupel.Input) (y : Output × State E) : Conf F Z :=
  ⟨g.log.add (.step i r x y.1 []), update g.state i y.2, ()⟩
section
variable (ora : (z : Oracle) → (Party → State E) → σ → Prog Q R (z.Ans × σ))
  (act : ℕ → Input → State E → (Party → State E) → σ → Prog Q R ((Output × State E) × σ))
theorem hosting_step (i r x g u) : hosting F Z ora act (.step i r x) (g, u) = if Allowed F Z g.log i r x then
      (fun y => (some (y.1.1, []), after F Z g i r x y.1, y.2)) <$> (input Z (g.state i : State E).secrets x).elim
        (pure ((.other .refused, g.state i), u)) fun x => act r x (g.state i) g.state u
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
/-- The left distribution gives no more than the right one, for tests that respect the relation. -/
def Below' (Rel : α → β → Prop) (p : PMF α) (p' : PMF β) : Prop :=
  ∀ G G' : _ → ℝ≥0∞, (∀ a b, Rel a b → G a ≤ G' b) → avg p G ≤ avg p' G'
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
      Rel (w.add (.step i r x (Output.other .refused) [])) s u s' u')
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
  ∃ (share : Party → RQ) (K : Party × Party → Key), s = fun i => ⟨⟨i, Z.f + 1, Z.N, w.pub,
    F.hash (.sharing w.pub.toPublished (Z.f + 1) Z.N), share i, fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩
theorem leaves_opening (ora : (z : Graupel.Oracle) → Prog Q R z.Ans) : Leaves (fun y => Fresh F Z C y.2.log y.2.state ∧
    y.1 = (y.2.log.pub, fun i => if i ∈ C then some (y.2.state i) else none)) (opening F Z C ora) := by
  refine Proof.Text.leaves_then (P := fun d => ∃ (share : Party → RQ) (K : Party × Party → Key), d.2 = fun i =>
    (⟨⟨i, Z.f + 1, Z.N, d.1, F.hash (.sharing d.1.toPublished (Z.f + 1) Z.N), share i, fun j => K (min i j, max i j)⟩,
      fun _ => .idle, fun _ => none⟩ : State E)) (Proof.Text.leaves_via ?_ _) fun d h => ⟨⟨rfl, h⟩, rfl⟩
  exact leaves_bind (leaves_true _) fun _ _ _ _ => ⟨_, _, rfl⟩
theorem mem_fixed {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (g : (z : Q) → R z) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => exact fun b m => (PMF.mem_support_pure_iff ..).1 m ▸ h
  | draw q k ih => exact fun a m => let ⟨b, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b (h b) a m
  | ask x k ih => exact ih _ (h _)
/-- A simulation between two games on the cells, from a relation at each fixed table. -/
theorem gameOf_le {u : σ} {u' : τ} {ora act last ora' act' last'}
    (Rel : ((c : Cells) → c.Ans) → Log (scheme F Z) → (Party → State E) → σ → (Party → State E) → τ → Prop)
    (first : ∀ g w s, Fresh F Z C w s → Rel g w s u s u')
    (move : ∀ g x c c' (G G' : _ → ℝ≥0∞), c.1.log = c'.1.log ∧ Rel g c.1.log c.1.state c.2 c'.1.state c'.2 →
      (∀ r d d', d.1.log = d'.1.log ∧ Rel g d.1.log d.1.state d.2 d'.1.state d'.2 → G (r, d) ≤ G' (r, d')) →
      avg (fixed g (hosting F Z ora act x c)) G ≤ avg (fixed g (hosting F Z ora' act' x c')) G')
    (fin : ∀ g a (c : Conf F Z × σ) (c' : Conf F Z × τ), c.1.log = c'.1.log → Rel g c.1.log c.1.state c.2 c'.1.state c'.2 →
      fixed g (last a c) true ≤ fixed g (last' a c') true) (A : Given E → Prog (Move (scheme F Z)) (Moves F Z) α) :
    (gameOf F Z C u ora act last).chance A ≤ (gameOf F Z C u' ora' act' last').chance A := by
  refine on_le _ (fun g c c' => c.1.log = c'.1.log ∧ Rel g c.1.log c.1.state c.2 c'.1.state c'.2) (fun g G G' le => ?_) move
    (fun g a c c' h => fin g a c c' h.1 h.2) A
  refine ((congrArg (avg · G) (fixed_map ..)).trans (avg_map ..)).trans_le
    (le_of_le_of_eq ?_ ((congrArg (avg · G') (fixed_map ..)).trans (avg_map ..)).symm)
  exact avg_le_avg fun y m => le _ _ _ ⟨rfl, first g _ _ (mem_fixed (leaves_opening F Z C _) g y m).1⟩
end Graupel.Turns.Crew
