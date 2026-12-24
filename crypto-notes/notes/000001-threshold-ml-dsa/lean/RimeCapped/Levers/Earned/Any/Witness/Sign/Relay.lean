import RimeCapped.Levers.Earned.Any.Witness.SignClaims
import RimeCapped.Levers.Witness.Any.Steps
/-! # A run under two counts that loses no state is a run with earned responses -/
noncomputable section
namespace RimeCapped.Levers.Earned.AnySet.Wit
open Classical Finset Function Common Levers.Row RimeCapped.Wit
open RimeEarned (Price Purse Answer)
open Levers.Any (Party Signers Key)
open Any.Wit (Lead Next Point Ans)
variable {G : Sharing} {α β : Type} {pr : Price} {D : Any.Draws G} {R : (z : Point G) → Ans D z → Prop} {a : Rho × Mat} {key : Key G} {i₀ : Party G}
  {s s' : Any.State G} {p : Purses G Unit} {o : List (Party G)} {cap : Party G → ℕ}

/-- No state is lost, and the responses lie within cap. -/
def Whole (cap : Party G → ℕ) (s : Any.State G) : Prop := (∀ x ∈ s.sessions, x.2 ≠ .gone) ∧ ∀ i, (s.books i).res ≤ cap i
/-- A holder that may respond has earned the price. -/
def Rich (pr : Price) (cap : Party G → ℕ) (s : Any.State G) : Prop := ∀ i, cap i ≤ 1 ∧ (cap i = 1 → pr.D ≤ min pr.C (s.books i).att)
/-- The purse and the relay follow the state. -/
structure Kept (pr : Price) (s : Any.State G) (p : Purses G Unit) (o : List (Party G)) : Prop where
  (owner : p.owner = o.map (·, ())) (held : s.sessions.map (·.1) = o)
  credit : ∀ i, (s.books i).res = 0 → p.credit (i, ()) = min pr.C (s.books i).att
  sent : ∀ h, p.sent h ≠ ∅ → ∃ i, o[h]? = some i ∧ (s.books i).res ≠ 0
  copies : p.copies = 0
theorem osome {q : Any.Step D α} {f : α → Any.Step D β} {b} (c : Can R (q >>= f).run (some b)) : ∃ x, Can R q.run (some x) ∧ Can R (f x).run (some b) :=
  (can_obind.1 c).resolve_left fun h => nomatch h.2
theorem took {h} {f : Party G → Any.Session G → Any.Step D (β × Any.State G)} {v} (c : Can R (s.take D h f) (v, s')) :
    (s.sessions[h]? = none ∧ v = none ∧ s' = s) ∨ ∃ i u, s.sessions[h]? = some (i, u) ∧
      ((v = none ∧ s' = s.put h i .gone ((s.books i).closed u.slots)) ∨ ∃ x, v = some x ∧ Can R (f i u).run (some (x, s'))) := by
  rw [Any.State.take] at c
  rcases e : s.sessions[h]? with _ | ⟨i, u⟩ <;> rw [e] at c
  · exact .inl ⟨rfl, Prod.mk.inj c⟩
  obtain ⟨_ | ⟨x, t⟩, d, k⟩ := can_map.1 c <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj k
  exacts [.inr ⟨i, u, rfl, .inl ⟨rfl, rfl⟩⟩, .inr ⟨i, u, rfl, .inr ⟨x, rfl, d⟩⟩]
theorem take_of {h i u} {f : Party G → Any.Session G → Any.Step D (β × Any.State G)} {x} (e : s.sessions[h]? = some (i, u)) (c : Can R (f i u).run (some (x, s'))) :
    Can R (s.take D h f) (some x, s') := by
  rw [Any.State.take, e]; exact can_map.2 ⟨_, c, rfl⟩
theorem not_whole {h i u b} (e : s.sessions[h]? = some (i, u)) : ¬ Whole cap (s.put h i .gone b) := fun w =>
  w.1 _ (List.mem_set (List.getElem?_eq_some_iff.1 e).1 _) rfl
variable (pr R a key) in
/-- How a move that loses no state changes the state. -/
inductive Did (s : Any.State G) : (m : Any.Move G) → m.Reply D → Any.State G → Prop
  | still {m v s'} : s'.sessions = s.sessions → s'.books = s.books → (∀ (p : Purses G Unit) u, turned D p u m = none) → (∀ (p : Purses G Unit) u, after pr D p u m v = p) →
      (∀ i, m ≠ .commit i) → (∀ h j, m ≠ .respond h j) → Did s m v s'
  | refused {i} : Did s (.commit i) none s
  | born {i v u} : Did s (.commit i) (some v) { s with sessions := s.sessions ++ [(i, .committed u)] }
  | absent {m v} : s.sessions[handle m]? = none → (∀ (p : Purses G Unit) u, ¬ Purse.Owns p (handle m) u → turned D p u m = some v) → (∀ i, m ≠ .commit i) → (∀ h j, m ≠ .respond h j) →
      Did s m v s
  | unasked {h j} : s.sessions[h]? = none → Did s (.respond h j) none s
  | moved {m v i u} {x : Next G} : s.sessions[handle m]? = some (i, u) → u ≠ .gone → x.b = s.books i → (∀ (p : Purses G Unit) u, Purse.Owns p (handle m) u → turned D p u m = none) →
      (∀ (p : Purses G Unit) u, after pr D p u m v = p) → step D a key m s = Any.answer D a key m s → (∀ i, m ≠ .commit i) → (∀ h j, m ≠ .respond h j) → Did s m v (s.moved (handle m) i x)
  | opened {h F S list sums i u v} : s.sessions[h]? = some (i, .committed u) →
      Can R (step D a key (.open h F S list sums) s) (some u.sd, s.put h i (.opened v) (((s.books i).opened G.ρ.ns).drawn G.ρ.K)) →
      Did s (.open h F S list sums) (some u.sd) (s.put h i (.opened v) (((s.books i).opened G.ρ.ns).drawn G.ρ.K))
  | answered {h j i u ready r z} : s.sessions[h]? = some (i, .flagged u ready) → ready j = some r → Can R (Any.respond D i key u j r) z →
      Did s (.respond h j) (some z) (s.put h i (.flagged u ready) ((s.books i).answered (u.first + j % G.ρ.ns) r.1.I r.1.c))
theorem did {m v} (c : Can R (Any.answer D a key m s) (v, s')) (w : Whole cap s') : Did pr R a key s m v s' := by
  cases m with
  | hash y => obtain ⟨_, -, e⟩ := can_map.1 c; cases e; exact .still rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) nofun nofun
  | ask y => obtain ⟨_, -, e⟩ := can_map.1 c; cases e; exact .still rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) nofun nofun
  | deal y =>
    have e := can_pure.1 c
    split_ifs at e <;> cases e <;> exact .still rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) nofun nofun
  | name y =>
    have e := can_pure.1 c
    split_ifs at e <;> cases e <;> exact .still rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) nofun nofun
  | commit i =>
    rw [Any.answer] at c
    rcases e : s.gid.filter fun _ => decide (i ∉ G.C.1) with _ | g <;> rw [e] at c
    · cases c; exact .refused
    obtain ⟨_ | r, -, k⟩ := can_map.1 c <;> cases k
    · simpa using Did.refused
    · exact .born
  | «open» h F S list sums =>
    rw [Any.answer] at c
    rcases took c with ⟨e, rfl, rfl⟩ | ⟨i, u, e, ⟨-, rfl⟩ | ⟨x, rfl, d⟩⟩
    · exact .absent e (fun _ _ k => if_neg k) nofun nofun
    · exact absurd w (not_whole e)
    cases u <;> try cases d
    obtain ⟨g, d₁, d⟩ := osome d
    obtain ⟨t, d₂, d⟩ := osome d
    obtain ⟨v, d₃, d⟩ := osome d
    cases d
    obtain ⟨_, d₄, d₃⟩ := osome d₃
    refine .opened e ?_
    rw [step]
    refine take_of e ?_
    refine can_obind.2 (.inr ⟨g, d₁, can_obind.2 (.inr ⟨t, d₂, can_obind.2 (.inr ⟨(), ?_, ?_⟩)⟩)⟩)
    · rw [can_test] at d₄ ⊢
      rw [if_pos (Option.ite_none_right_eq_some.1 d₄.symm).1.1]
    obtain ⟨fd, d₅, d₃⟩ := can_lbind.1 d₃
    obtain ⟨vw, d₆, d₃⟩ := can_lbind.1 d₃
    cases d₃
    exact can_lbind.2 ⟨fd, d₅, can_lbind.2 ⟨vw, d₆, rfl⟩⟩
  | refine h sds es =>
    rw [Any.answer] at c
    rcases took c with ⟨e, rfl, rfl⟩ | ⟨i, u, e, ⟨-, rfl⟩ | ⟨x, rfl, d⟩⟩
    · exact .absent e (fun _ _ k => if_neg k) nofun nofun
    · exact absurd w (not_whole e)
    cases u <;> try cases d
    obtain ⟨g, -, d⟩ := osome d
    obtain ⟨r, -, d⟩ := osome d
    cases d
    exact .moved (x := ⟨_, _, [], []⟩) e nofun rfl (fun _ _ k => if_pos k) (fun _ _ => rfl) rfl nofun nofun
  | reveal h msg live =>
    rw [Any.answer] at c
    rcases took c with ⟨e, rfl, rfl⟩ | ⟨i, u, e, ⟨-, rfl⟩ | ⟨x, rfl, d⟩⟩
    · exact .absent e (fun _ _ k => if_neg k) nofun nofun
    · exact absurd w (not_whole e)
    cases u <;> try cases d
    obtain ⟨g, -, d⟩ := osome d
    obtain ⟨r, -, d⟩ := osome d
    cases d
    exact .moved (x := ⟨_, _, [msg], []⟩) e nofun rfl (fun _ _ k => if_pos k) (fun _ _ => rfl) rfl nofun nofun
  | sign h sds tags =>
    rw [Any.answer] at c
    rcases took c with ⟨e, rfl, rfl⟩ | ⟨i, u, e, ⟨-, rfl⟩ | ⟨x, rfl, d⟩⟩
    · exact .absent e (fun _ _ k => if_neg k) nofun nofun
    · exact absurd w (not_whole e)
    cases u <;> try cases d
    obtain ⟨g, -, d⟩ := osome d
    obtain ⟨r, -, d⟩ := osome d
    cases d
    exact .moved (x := ⟨_, _, [], _⟩) e nofun rfl (fun _ _ k => if_pos k) (fun _ _ => rfl) rfl nofun nofun
  | respond h j =>
    rw [Any.answer] at c
    rcases took c with ⟨e, rfl, rfl⟩ | ⟨i, u, e, ⟨-, rfl⟩ | ⟨x, rfl, d⟩⟩
    · exact .unasked e
    · exact absurd w (not_whole e)
    cases u <;> try cases d
    obtain ⟨r, d₁, d⟩ := osome d
    obtain ⟨_, -, d⟩ := osome d
    obtain ⟨z, d₂, d⟩ := can_lbind.1 d
    cases d
    exact .answered e (can_need.1 d₁).symm d₂
  | expire h =>
    rw [Any.answer] at c
    obtain ⟨⟨v, t⟩, c', k⟩ := can_map.1 c
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj k
    rcases took c' with ⟨e, rfl, rfl⟩ | ⟨i, u, e, ⟨-, rfl⟩ | ⟨x, rfl, d⟩⟩
    · exact .absent e (fun _ _ k => if_neg k) nofun nofun
    · exact absurd w (not_whole e)
    · cases d
theorem whole_put {h i u u' b} (e : s.sessions[h]? = some (i, u)) (ne : u ≠ .gone) (le : (s.books i).res ≤ b.res) (es : s'.sessions = s.sessions.set h (i, u'))
    (eb : s'.books = update s.books i b) (w : Whole cap s') : Whole cap s := by
  refine ⟨fun x hx => ?_, fun l => le_trans ?_ (w.2 l)⟩
  · obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem hx
    by_cases c : h = k
    · subst c; rw [(List.getElem?_eq_some_iff.1 e).2]; exact ne
    · exact w.1 _ (es ▸ List.mem_of_getElem? ((List.getElem?_set_ne c).trans (List.getElem?_eq_getElem lt)))
  · rw [eb]; by_cases c : l = i
    · subst c; rwa [update_self]
    · rw [update_of_ne c]
theorem Did.back {m v} (d : Did pr R a key s m v s') (w : Whole cap s') : Whole cap s := by
  cases d with
  | still e e' => exact ⟨e ▸ w.1, e' ▸ w.2⟩
  | born => exact ⟨fun x hx => w.1 x (List.mem_append_left _ hx), w.2⟩
  | moved e ne b => exact whole_put e ne (b ▸ le_rfl) rfl rfl w
  | opened e => exact whole_put (b := ((s.books _).opened G.ρ.ns).drawn G.ρ.K) e nofun le_rfl rfl rfl w
  | answered e => exact whole_put e nofun (Nat.le_succ _) rfl rfl w
  | _ => exact w
theorem back {q : Lead D α} {v} (c : Can R (q.serve (Any.answer D a key) s) (v, s')) (w : Whole cap s') : Whole cap s := by
  induction q generalizing s with
  | ret b => cases c; exact w
  | draw l k ih => obtain ⟨x, -, c⟩ := c; exact ih x c
  | ask m k ih =>
    obtain ⟨⟨x, t⟩, d, c⟩ := can_bind.1 (show Can R (Any.answer D a key m s >>= fun r => (k r.1).serve (Any.answer D a key) r.2) _ from c)
    exact (did (pr := ⟨0, 0, 0⟩) d (ih x c)).back (ih x c)
theorem relay_base {m : Any.Move G} (n : ∀ i, m ≠ .commit i) (n' : ∀ h j, m ≠ .respond h j) (o) :
    relay D i₀ m o = (·, o) <$> call (R := Request.Reply D) (.base (o.getD (handle m) i₀, ()) m) := by
  cases m <;> first | rfl | exact absurd rfl (n _) | exact absurd rfl (n' _ _)
theorem Kept.owns (K : Kept pr s p o) {h i u} (e : s.sessions[h]? = some (i, u)) : o[h]? = some i ∧ o.getD h i₀ = i ∧ p.Owns h (i, ()) := by
  have : o[h]? = some i := by rw [← K.held, List.getElem?_map, e]; rfl
  exact ⟨this, by rw [List.getD_eq_getElem?_getD, this]; rfl, by rw [Purse.Owns, K.owner, List.getElem?_map, this]; rfl⟩
theorem Kept.lacks (K : Kept pr s p o) {h} (e : s.sessions[h]? = none) (u) : ¬ p.Owns h u := by
  rw [Purse.Owns, K.owner, ← K.held, List.getElem?_map, List.getElem?_map, e]; nofun
theorem held_set {h i u} (e : s.sessions[h]? = some (i, u)) (u') : (s.sessions.set h (i, u')).map (·.1) = s.sessions.map (·.1) := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
  rw [List.map_set]
  exact (congrArg _ (by rw [List.getElem_map, e])).trans (List.set_getElem_self (by simpa using lt))
theorem other {i l : Party G} (k : l ≠ i) (f : Party G × Unit → ℕ) (n) : @update _ _ (fun a b => propDecidable (a = b)) f (i, ()) n (l, ()) = f (l, ()) :=
  @update_of_ne _ _ (_) _ _ (by simpa using k) _ _
/-- One move. -/
theorem Did.relay (ns : G.ρ.ns = G.ρ.K) (one : 1 ≤ pr.cap) {m v} (c : Can R (Any.answer D a key m s) (v, s')) (d : Did pr R a key s m v s')
    (w : Whole cap s') (K : Kept pr s p o) (r : Rich pr cap s) :
    Rich pr cap s' ∧ ∃ p' o', Kept pr s' p' o' ∧ Can R ((relay D i₀ m o).serve (party pr D a key) (s, p)) ((v, o'), s', p') := by
  cases d with
  | still e e' t f n n' =>
    refine ⟨fun i => e' ▸ r i, p, o, ⟨K.owner, e ▸ K.held, e' ▸ K.credit, e' ▸ K.sent, K.copies⟩, ?_⟩
    rw [relay_base n n', serve_map, serve_call, party, t]
    refine can_map.2 ⟨_, can_map.2 ⟨(v, s'), ?_, rfl⟩, by rw [f]⟩
    cases m <;> first | exact c | exact absurd (t .empty (i₀, ())) (by simp [turned, Purse.Owns, Purse.empty])
  | refused =>
    refine ⟨r, p, o, K, ?_⟩
    rw [Wit.relay, serve_map, serve_call, party, turned, if_pos rfl]
    exact can_map.2 ⟨_, can_map.2 ⟨_, c, rfl⟩, rfl⟩
  | @born i v u =>
    refine ⟨r, p.born (i, ()), o ++ [i], ⟨by simp [Purse.born, K.owner], by simp [K.held], K.credit, fun h k => (K.sent h k).imp fun l k =>
      ⟨by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 k.1).1]; exact k.1, k.2⟩, K.copies⟩, ?_⟩
    rw [Wit.relay, serve_map, serve_call, party, turned, if_pos rfl]
    exact can_map.2 ⟨_, can_map.2 ⟨_, c, rfl⟩, rfl⟩
  | absent e t n n' =>
    refine ⟨r, p, o, K, ?_⟩
    rw [relay_base n n', serve_map, serve_call, party, t _ _ (K.lacks e _)]
    exact can_map.2 ⟨_, rfl, rfl⟩
  | unasked e =>
    refine ⟨r, p, o, K, ?_⟩
    rw [Wit.relay, serve_map, serve_call, party, if_pos (K.lacks e _)]
    exact can_map.2 ⟨_, rfl, rfl⟩
  | @moved m v i u x e ne b t f st n n' =>
    have eb : (s.moved (handle m) i x).books = s.books := by simp [Any.State.moved, Any.State.put, b]
    refine ⟨fun l => eb ▸ r l, p, o, ⟨K.owner, (held_set e _).trans K.held, eb ▸ K.credit, eb ▸ K.sent, K.copies⟩, ?_⟩
    rw [relay_base n n', serve_map, serve_call, party, (K.owns e).2.1, t _ _ (K.owns (i₀ := i₀) e).2.2, st]
    exact can_map.2 ⟨_, can_map.2 ⟨_, c, rfl⟩, by rw [f]⟩
  | @opened h F S list sums i u v e c' =>
    refine ⟨fun l => ⟨(r l).1, fun k => ((r l).2 k).trans (min_le_min_left _ ?_)⟩, p.earn pr (i, ()), o,
      ⟨K.owner, (held_set e _).trans K.held, fun l k => ?_, fun h' q => (K.sent h' q).imp fun l k => ⟨k.1, ?_⟩, K.copies⟩, ?_⟩
    · by_cases k : l = i
      · subst k; simp [Any.State.put, Books.drawn, Books.opened]
      · simp [Any.State.put, k]
    · by_cases k' : l = i
      · subst k'
        simp only [Any.State.put, update_self, Books.drawn, Books.opened, Purse.earn] at k ⊢
        rw [K.credit l k]; omega
      · simp only [Any.State.put, update_of_ne k', Purse.earn] at k ⊢
        rw [other k', K.credit l k]
    · by_cases k' : l = i
      · subst k'; simpa [Any.State.put, Books.drawn, Books.opened] using k.2
      · simpa [Any.State.put, k'] using k.2
    rw [relay_base (m := .open h F S list sums) nofun nofun, serve_map, serve_call, party, handle, (K.owns e).2.1, turned, if_pos (K.owns (i₀ := i₀) e).2.2]
    exact can_map.2 ⟨_, can_map.2 ⟨_, c', rfl⟩, rfl⟩
  | @answered h j i u ready x z e hx c' =>
    have up := w.2 i
    simp only [Any.State.put, update_self, Books.answered] at up
    have c1 : cap i = 1 := by have := (r i).1; omega
    have z0 : (s.books i).res = 0 := by omega
    have nil : p.sent h = ∅ := by_contra fun k => by
      obtain ⟨l, k, k'⟩ := K.sent h k
      cases (K.owns (i₀ := i₀) e).1.symm.trans k; exact k' z0
    have rich : ¬ p.Short pr (i, ()) [j] := by simpa [Purse.Short, K.credit i z0] using (r i).2 c1
    refine ⟨fun l => ⟨(r l).1, fun k => ((r l).2 k).trans (min_le_min_left _ ?_)⟩, p.pay pr h (i, ()) [j], o,
      ⟨K.owner, (held_set e _).trans K.held, fun l k => ?_, fun h' k => ?_, K.copies⟩, ?_⟩
    · by_cases k : l = i
      · subst k; simp [Any.State.put, Books.answered]
      · simp [Any.State.put, k]
    · by_cases k' : l = i
      · subst k'; simp [Any.State.put, Books.answered] at k
      · simp only [Any.State.put, update_of_ne k', Purse.pay] at k ⊢
        rw [other k', K.credit l k]
    · by_cases k' : h' = h
      · subst k'; exact ⟨i, (K.owns (i₀ := i₀) e).1, by simp [Any.State.put, Books.answered]⟩
      · simp only [Purse.pay, update_of_ne k'] at k
        refine (K.sent h' k).imp fun l k => ⟨k.1, ?_⟩
        by_cases k' : l = i
        · subst k'; simp [Any.State.put, Books.answered]
        · simpa [Any.State.put, k'] using k.2
    rw [Wit.relay, serve_map, serve_call, party, (K.owns e).2.1, if_neg (not_not.2 (K.owns (i₀ := i₀) e).2.2), if_neg rich]
    refine can_map.2 ⟨_, can_map.2 ⟨(some [z], _), take_of e (can_obind.2 (.inr ⟨(), ?_, ?_⟩)), rfl⟩, rfl⟩
    · exact (if_pos ⟨⟨by simp, by simp, by simpa [nil] using one, by simp [nil]⟩, by simp [hx]⟩).symm
    simp only [List.mapM_cons, List.mapM_nil, StateT.run_bind, StateT.run_pure, pure_bind]
    refine can_obind.2 (.inr ⟨(z, _), can_obind.2 (.inr ⟨x, hx.symm, can_lbind.2 ⟨z, c', rfl⟩⟩), ?_⟩)
    rw [ns, Nat.mod_eq_of_lt j.2]; rfl
/-- A whole run. -/
theorem carried (ns : G.ρ.ns = G.ρ.K) (one : 1 ≤ pr.cap) {q : Lead D α} {v} (c : Can R (q.serve (Any.answer D a key) s) (v, s')) (w : Whole cap s')
    (K : Kept pr s p o) (r : Rich pr cap s) :
    ∃ p' o', Kept pr s' p' o' ∧ Can R ((q.serve (relay D i₀) o).serve (party pr D a key) (s, p)) ((v, o'), s', p') := by
  induction q generalizing s p o with
  | ret b => cases c; exact ⟨p, o, K, rfl⟩
  | draw l k ih => obtain ⟨x, m, c⟩ := c; exact (ih x c K r).imp fun _ h => h.imp fun _ h => ⟨h.1, x, m, h.2⟩
  | ask m k ih =>
    obtain ⟨⟨x, t⟩, d, c⟩ := can_bind.1 (show Can R (Any.answer D a key m s >>= fun r => (k r.1).serve (Any.answer D a key) r.2) _ from c)
    obtain ⟨r', p₁, o₁, K₁, c₁⟩ := (did d (back c w)).relay (i₀ := i₀) ns one d (back c w) K r
    obtain ⟨p', o', K', c'⟩ := ih x c K₁ r'
    refine ⟨p', o', K', ?_⟩
    show Can R ((relay D i₀ m o >>= fun r => (k r.1).serve (relay D i₀) r.2).serve _ _) _
    rw [serve_seq]; exact can_bind.2 ⟨_, c₁, c'⟩
end RimeCapped.Levers.Earned.AnySet.Wit
