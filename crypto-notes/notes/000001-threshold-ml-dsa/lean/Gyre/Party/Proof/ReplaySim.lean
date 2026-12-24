import Gyre.Party.Proof.NamingPlan
/-! # Naming: a member and its replay take a message alike -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical Polynomial
open Gyre.Engine (Plan bySums check folds)

/-- Two programs ask the same up to the opening before the lock. In a resharing they are compared up to the first echo. -/
def Pre (rs : Prop) : Plan Fq → Plan Fq → Prop
  | .sum v g, .sum v' g' => v = v' ∧ ∀ o, Pre rs (g o) (g' o)
  | .coin g, .coin g' => ∀ r, Pre rs (g r) (g' r)
  | .echo P, .echo Q => rs ∨ Pre rs P Q
  | .show v n _, .show v' n' _ => v = v' ∧ n = n'
  | .stop, .stop => True
  | _, _ => False
theorem pre_bySums {α : Type} {rs} {k k' : α → List (Engine.Claim Fq) → Plan Fq} (h : ∀ a cs, Pre rs (k a cs) (k' a cs)) (c : Circuit.Circ Fq α) (cs) :
    Pre rs (bySums k c cs) (bySums k' c cs) := by
  induction c generalizing cs with
  | ret a => exact h a cs
  | ask r c ih => exact ⟨rfl, fun o => ih o _⟩
theorem pre_folds {rs} (τ : ℕ → Fq) (k k' : Plan Fq) (i m w X Y Z) : Pre rs (folds τ k i m w X Y Z) (folds τ k' i m w X Y Z) := by
  induction i generalizing m w X Y Z with
  | zero =>
    unfold folds
    exact ⟨rfl, fun o r => by dsimp only; split; exacts [trivial, .inr ⟨rfl, rfl⟩]⟩
  | succ i ih =>
    obtain _ | _ | m := m <;> unfold folds
    · exact ⟨rfl, fun o r => by dsimp only; split; exacts [trivial, .inr ⟨rfl, rfl⟩]⟩
    · exact ⟨rfl, fun o r => by dsimp only; split; exacts [trivial, .inr ⟨rfl, rfl⟩]⟩
    · exact ⟨rfl, fun o r => ih ..⟩
theorem pre_check {rs} (τ : ℕ → Fq) (cs) (k k' : Plan Fq) : Pre rs (check τ cs k) (check τ cs k') := by
  unfold check; split
  exacts [trivial, fun _ => pre_folds ..]
theorem pre_program (x : Task) (H E n) (s1 s1' : Vec 5 Fq) (τ) : Pre (x.kind = .reshare) (x.program H E n s1 τ) (x.program H E n s1' τ) := by
  unfold Task.program
  split
  · exact pre_bySums (fun _ _ => pre_check ..) ..
  · exact pre_bySums (fun _ _ => pre_check ..) ..
  · exact .inl ‹_›
  · trivial
theorem program_first {w : World} (hv : w.x.Valid w.O) {n : ℕ} (fit : w.x.kind = .sign → w.x.fit n ≠ 0) (s1 τ) :
    tagOf (w.x.program w.H w.E n s1 τ) ∈ [0, 2] := by
  obtain ⟨M, -, h, -, -, t⟩ := pair_program (w := { w with P := fun t => C (s1 t) }) (f := 0) hv (fun _ => by simp) (fun t => C (τ t))
    (fun _ => by simp) n fit
  have := h 0 s1 fun _ _ => by simp
  simp only [eval_C] at this
  rw [← this, tag_map]; exact t

variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
/-- The same party in the same batch. -/
structure Alter (y z : Member) : Prop where (task : z.task = y.task) (me : z.me = y.me) (seed : z.seed = y.seed) (batch : z.batch = y.batch)
/-- The lists of keys agree but for the member's own place. -/
def Agree (D : List ℕ) (i : ℕ) (g g' : List Bytes) : Prop := D.Nodup ∧ g.length = D.length ∧ g'.length = D.length ∧
  ∀ k < D.length, D.getD k 0 ≠ i → g.getD k [] = g'.getD k []
structure Runs (rs : Prop) (i : ℕ) (r r' : Run) : Prop where
  (members : r'.members = r.members) (got : Agree r.members i r.got r'.got) (view : r'.view = r.view) (free : r.locked = false ∧ r'.locked = false)
  (shown : r'.shown = r.shown) (vote : r'.vote = r.vote)
theorem Agree.zip {D i g g'} (h : Agree D i g g') : (D.zip g').filter (·.1 ≠ i) = (D.zip g).filter (·.1 ≠ i) := by
  obtain ⟨-, h1, h2, h3⟩ := h
  induction D generalizing g g' with
  | nil => rfl
  | cons a D ih =>
    obtain _ | ⟨b, g⟩ := g; · simp at h1
    obtain _ | ⟨b', g'⟩ := g'; · simp at h2
    have := ih (by simpa using h1) (by simpa using h2) fun k hk => h3 (k + 1) (by simpa using hk)
    by_cases e : a = i
    · simpa [e] using this
    · obtain rfl : b = b' := h3 0 (by simp) e
      simpa [e] using this
theorem Agree.at {D i g g'} (h : Agree D i g g') {l : ℕ} (hl : l ≠ i) : g'.getD (D.idxOf l) [] = g.getD (D.idxOf l) [] := by
  by_cases m : l ∈ D
  · have := List.idxOf_lt_length_of_mem m
    exact (h.2.2.2 _ this (by rw [List.getD_eq_getElem _ _ this, List.getElem_idxOf]; exact hl)).symm
  · rw [List.idxOf_eq_length m, List.getD_eq_default _ _ h.2.2.1.le, List.getD_eq_default _ _ h.2.1.le]
section
variable {y z : Member} {rs : Prop} {r r' : Run}
theorem statement_twin (t : Alter y z) (h : r'.view = r.view) (k b) : z.statement O r' k b = y.statement O r k b := by
  unfold Member.statement; rw [t.batch, h]
theorem vouch_twin (t : Alter y z) (h : Runs rs y.me r r') (k b) : (z.vouch O r' k b).1 = (y.vouch O r k b).1 := by
  unfold Member.vouch; dsimp only; rw [statement_twin t h.view, t.batch, t.me, h.members, h.got.zip]
theorem vouched_twin (t : Alter y z) (j p s) : z.Vouched O j p s ↔ y.Vouched O j p s := by
  unfold Member.Vouched Member.made; rw [t.batch, t.me, t.seed, t.task]
theorem quorum_twin (t : Alter y z) (h : Runs rs y.me r r') (k b) : z.Quorum O r' k b ↔ y.Quorum O r k b := by
  unfold Member.Quorum Member.proofs
  simp only [h.members, t.task, statement_twin t h.view, vouched_twin t]
theorem parts_twin (t : Alter y z) (h : Runs rs y.me r r') (v) {req : Request} (hq : req.active.Nodup) : z.parts O r' v req = y.parts O r v req := by
  unfold Member.parts Member.made
  simp only [h.members, t.batch, t.me, t.seed, h.view]
  congr 2
  refine List.flatMap_congr fun b hb => if_congr Iff.rfl (List.map_congr_left fun c _ => ?_) rfl
  congr 2
  refine List.map_congr_left fun l hl => ?_
  rw [h.got.at ((hq.sublist (group_sublist ..)).mem_erase_iff.1 hl).1]
theorem request_nodup {b i D f req} (h : request b i D f = some req) : req.active.Nodup :=
  (parties_some (request_some h).1).2.2.2.1.imp ne_of_lt
/-- Both run, with programs that ask the same. -/
def Both (rs : Prop) (y z : Member) : Prop := Alter y z ∧ ∃ r r', y.phase = .running r ∧ z.phase = .running r' ∧ Runs rs y.me r r' ∧ Pre rs r.plan r'.plan
theorem enter_twin (t : Alter y z) (hz : z.last = true) (me me') {req : Request} (hq : req.active.Nodup) (P : Plan Fq) : ∀ {Q r r'}, Pre rs P Q →
    Runs rs y.me r r' → Both rs (y.enter O E Ends me req r P).2 (z.enter O E Ends me' req r' Q).2 ∧
      (y.last = true → (z.enter O E Ends me' req r' Q).1 = (y.enter O E Ends me req r P).1) := by
  induction P with
  | coin k ih =>
    rintro (_ | k' | _ | _ | _ | _ | _ | _ | _) r r' h g <;> try exact h.elim
    unfold Member.enter
    rw [g.view]
    exact ih _ (h _) { g with view := rfl }
  | sum v k =>
    rintro (⟨v', k'⟩ | _ | _ | _ | _ | _ | _ | _ | _) r r' h g <;> try exact h.elim
    obtain rfl := h.1
    refine ⟨⟨{ t with }, _, _, rfl, rfl, { g with }, h⟩, fun hy => ?_⟩
    simp only [Member.enter, Member.answerParts, hy, hz, if_true, parts_twin t g v hq]
  | echo k =>
    rintro (_ | _ | k' | _ | _ | _ | _ | _ | _) r r' h g <;> try exact h.elim
    refine ⟨⟨{ t with }, _, _, rfl, rfl, { g with }, h⟩, fun _ => ?_⟩
    have := vouch_twin (O := O) (rs := rs) (r := { r with plan := .echo k }) (r' := { r' with plan := .echo k' }) t { g with } 1 (zeros 64)
    simp only [Member.enter, Member.echo, Member.echoKind, g.free.1, g.free.2, Bool.false_eq_true, if_false] at this ⊢
    rw [this]
  | «show» v n k =>
    rintro (_ | _ | _ | ⟨v', n', k'⟩ | _ | _ | _ | _ | _) r r' h g <;> try exact h.elim
    obtain ⟨rfl, rfl⟩ := h
    have g' : Runs rs y.me { r with plan := .show v n k, shown := 0 } { r' with plan := .show v n k', shown := 0 } := { g with shown := rfl }
    simp only [Member.enter, Member.showKind, g.free.1, g.free.2, Bool.false_eq_true, not_false_eq_true, if_true, if_false]
    refine ⟨⟨{ t with }, _, _, rfl, rfl, ?_, ⟨rfl, rfl⟩⟩, fun _ => ?_⟩
    · simp only [g.free.1, g.free.2] at g'; exact g'
    · have := vouch_twin (O := O) t g' 2 (O.digest 19 (pack v))
      simp only [g.free.1, g.free.2] at this
      rw [this]
  | stop =>
    rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) r r' h g <;> try exact h.elim
    exact ⟨⟨{ t with }, _, _, rfl, rfl, { g with }, trivial⟩, fun _ => by simp only [Member.enter, g.free.1, g.free.2]⟩
  | _ => intro Q r r' h; cases Q <;> exact h.elim
theorem answer_twin (t : Alter y z) {b rep v} (h : y.answer O b = .ok (rep, v)) : v = y ∧ z.answer O b = .ok (rep, z) := by
  unfold Member.answer at h ⊢
  rw [t.task, t.batch, t.me, t.seed]
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h
/-- Two running members take a message alike, if it is not one at which a member locks. -/
theorem both_take (h : Both rs y z) (hz : z.last = true) {me kind b rep v} (h6 : kind ≠ 6) (h5 : rs → kind ≠ 5)
    (e : y.handle O H E Ends me kind b = .ok (rep, v)) :
    ∃ rep' v', z.handle O H E Ends none kind b = .ok (rep', v') ∧ Both rs v v' ∧ (y.last = true → rep' = rep) := by
  obtain ⟨t, r, r', e1, e2, g, p⟩ := h
  have both : Both rs y z := ⟨t, r, r', e1, e2, g, p⟩
  have hy : y.handle O H E Ends me kind b = match r.vote with
      | .none => y.run O E Ends me r kind b
      | .cast => if kind ≠ 9 then throw .outOfTurn else
          if y.Quorum O r 7 b then pure (6 :: y.seed, y.at' { r with vote := .disclosed }) else throw .tooFew
      | .disclosed => throw .outOfTurn := by
    unfold Member.handle; rw [e1]; split <;> rename_i h <;> first | (cases h; rfl) | (cases h; done) | (exfalso; simp_all)
  have hz' : z.handle O H E Ends none kind b = match r'.vote with
      | .none => z.run O E Ends none r' kind b
      | .cast => if kind ≠ 9 then throw .outOfTurn else
          if z.Quorum O r' 7 b then pure (6 :: z.seed, z.at' { r' with vote := .disclosed }) else throw .tooFew
      | .disclosed => throw .outOfTurn := by
    unfold Member.handle; rw [e2]; split <;> rename_i h <;> first | (cases h; rfl) | (cases h; done) | (exfalso; simp_all)
  rw [hy] at e
  rw [hz', g.vote]
  have ok {a b : Bytes × Member} (e : (pure a : Reply) = .ok b) : a = b := Except.ok.inj e
  have next {P Q req mark taken} (hp : Pre rs P Q) (hq : Request.active req |>.Nodup)
      (e : y.enter O E Ends me req { r with view := O.view r.view mark taken } P = (rep, v)) :
      ∃ rep' v', (pure (z.enter O E Ends none req { r' with view := O.view r'.view mark taken } Q) : Reply) = .ok (rep', v') ∧ Both rs v v' ∧
        (y.last = true → rep' = rep) := by
    have := enter_twin (O := O) (E := E) (Ends := Ends) t hz me none hq P hp
      (r := { r with view := O.view r.view mark taken }) (r' := { r' with view := O.view r'.view mark taken }) { g with view := by rw [g.view] }
    rw [e] at this
    exact ⟨_, _, rfl, this⟩
  cases hv : r.vote <;> rw [hv] at e <;> dsimp only at e ⊢
  rotate_left
  · split_ifs at e with c1 c2 <;> try cases e
    rw [if_neg c1, if_pos ((quorum_twin t g ..).2 c2), t.seed]
    exact ⟨_, _, rfl, ⟨{ t with }, _, _, rfl, rfl, { g with vote := rfl }, p⟩, fun _ => rfl⟩
  · cases e
  obtain ⟨D, got, V, P, l, n, vo⟩ := r
  obtain ⟨D', got', V', Q, l', n', vo'⟩ := r'
  obtain ⟨rfl, rfl⟩ : l = false ∧ l' = false := g.free
  obtain rfl : D' = D := g.members
  have asked {i req} (h : ((request b i D' y.batch.f).elim (throw .malformed) pure : Except Abort Request) = .ok req) : req.active.Nodup := by
    cases q : request b i D' y.batch.f <;> rw [q] at h <;> cases h
    exact request_nodup q
  have g0 : Runs rs y.me ⟨D', got, V, P, false, n, vo⟩ ⟨D', got', V', Q, false, n', vo'⟩ := g
  unfold Member.run at e ⊢
  simp only [Bool.false_eq_true, false_and, if_false, t.batch] at e ⊢
  split at e
  · obtain ⟨rfl, h⟩ := answer_twin t e
    exact ⟨_, _, h, both, fun _ => rfl⟩
  · rename_i P _ _ _ _
    cases q : parties b 0 y.batch.listed <;> rw [q] at e <;> simp only [bind, Except.bind] at e ⊢
    · cases e
    cases P <;> cases Q <;> first | exact p.elim | skip
    · obtain rfl := p.1
      dsimp only at e ⊢
      split at e <;> cases e
      exact ⟨_, _, rfl, both, fun hy => by simp only [Member.answerParts, hy, hz, if_true, parts_twin t g0 _ (asked ‹_›)]⟩
    · cases ok e; exact ⟨_, _, rfl, both, fun _ => rfl⟩
    · cases ok e
      exact ⟨_, _, rfl, ⟨{ t with }, _, _, rfl, rfl, g0, p⟩, fun _ => congrArg (4 :: ·) (vouch_twin t g0 ..)⟩
    · cases e
    · cases ok e; exact ⟨_, _, rfl, both, fun _ => rfl⟩
  · cases Q <;> first | exact p.elim | skip
    obtain rfl := p.1
    split at e
    swap; · cases e
    simp only [bind, Except.bind] at e ⊢
    split at e; · cases e
    rename_i q _ _ _
    simp only [q]
    exact next (p.2 _) (asked ‹_›) (ok e)
  · cases Q <;> first | exact p.elim | skip
    obtain rfl := p.1
    simp only [bind, Except.bind] at e ⊢
    split at e <;> cases e
    exact ⟨_, _, rfl, both, fun hy => by simp only [Member.answerParts, hy, hz, if_true, parts_twin t g0 _ (asked ‹_›)]⟩
  · cases Q <;> first | exact p.elim | skip
    split at e
    swap; · cases e
    simp only []
    rw [if_pos ((quorum_twin t g0 ..).2 ‹_›)]
    exact next (p.resolve_left fun c => h5 c rfl) .nil (ok e)
  · exact absurd rfl h6
  · contradiction
  · contradiction
  · cases ok e
    exact ⟨_, _, rfl, ⟨{ t with }, _, _, rfl, rfl, { g0 with vote := rfl }, p⟩,
      fun _ => congrArg (4 :: ·) (vouch_twin (rs := rs) t (by exact { g0 with vote := rfl }) ..)⟩
  · cases e
end
end Gyre.Party.Naming
