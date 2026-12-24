import Graupel.Keygen.Links.Witness.JoinedNames
import Graupel.Keygen.Program.Witness.Paths
import MoulinUnaided.Proof.Active.Played
import MoulinUnaided.Proof.Active.EngineForgets
/-! # A relayed session that deals nothing, up to the last echo, on streams that name their reader

The first proof follows Graupel.Keygen.Program.Witness.Undealt, and it keeps the state before the pass. -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Played
open Common Moulin.Engine Classical Finset Function Graupel.Keygen.Links.Effects Single MoulinUnaided.Played
open Graupel.Keygen.Links.Many hiding Asks
open Graupel.Keygen.Links (Many.Asks.map Many.Asks.bind Cut.session)
open MoulinUnaided.Engine.Witness.Enter (landed sentOf crew echoAt Ahead Deaf together_round obeys_crew common_congr held_congr)
open MoulinUnaided.Engine.Witness.Enter.At (landed_eq)
open MoulinUnaided.EngineWire.Witness (bodies tagsFor)
variable {G : Setup} {F : Face G} {Γ : Suite G}
attribute [local irreducible] ZMod

/-- The session up to the pass. -/
def opening (Φ : Wider Γ) (t : Task G) (o : ℕ) (s : Crs G) (ρ : Rules G) (m : ℕ) : Player F Γ (Stage Γ) := do
  let _ ← turn (crowd t) false fun _ j => move (.start j t)
  let y ← turn (crowd t) none fun c _ => move (.begin (o + c) (nonces t o))
  let own ← turn (bought t) (.inl none, []) fun _ j => do
    pure (← onward (if j ∈ t.old then (do (scene ρ s t).party j (← drawn j)) else newcomer j (t.to.getD 0) : Steps G _).run,
      ← vows (t, nonces t o) j)
  (List.range m).foldlM (round Φ t o F (ρ.lay t))
    ⟨[], fun j => if j ∈ G.C then some { speak j (t, []) (own j).1 with listed := (own j).2 } else y j, fun j => (own j).1⟩
/-- Each run has kept its outputs on the replies cs, and the relay holds the tags of its last echo. -/
def Ended (W : Way F Γ) (t : Task G) (o : ℕ) (a : Party G → Kept G) (z : Stage Γ) (st : Spot Γ) : Prop :=
  z.cs ≠ [] ∧ nameOf (t, z.cs) = (t, nonces t o) ∧ ∀ c j, (crowd t)[c]? = some j → st.D.nonces (o + c) = some (nonces t o) ∧
    (∃ b, st.h.runs[o + c]? = some b ∧ b.party = j ∧ b.dg = (t, z.cs) ∧ b.kept = some { a j with given := 0 }) ∧
    ∀ i ∈ (t.old ∪ t.new).erase j, tagsFor t z.y j i = (fl W (.inl (.final, i, j, between i j (t, z.cs), []))).1
theorem opens {W : Way F Γ} {w₀ : Spot Γ} {t : Task G} {n : ℕ} (I : Calm w₀ ∅ 0) (hG : G.Ok) (ht : t.Ok) (no : t.to = none)
    (hn : w₀.len + (crowd t).length ≤ W.ρ.nb) (hm : w₀.D.matrices W.L W.s.W t = some W.s.W) (hF : (W.ρ.lay t).Fits t)
    (hP : Engine.Witness.Plain t (W.ρ.lay t) n) (hok : Keys W t w₀.len) {P} (hE : Ends (scene W.ρ W.s t) P) : ∃ a out z st, P a out ∧
      (∀ j ∈ t.old, (a j).out = some out) ∧ Mv W (opening W.Φ t w₀.len W.s W.ρ (n + 7)) w₀ z st ∧ Ended W t w₀.len a z st ∧
      ∃ h e w, (honest t.old).head? = some h ∧ e.t = t ∧ (∀ j ∈ t.old \ G.C, e.shares j = out.held.map ((scene W.ρ W.s t).share j (a j).σ)) ∧
        ∀ (v : F.W) (y : F.T), Walk (top W.g W.ok y) (lines W.Φ W.ρ W.L W.s (.inl (.pass w₀.len v (tagsFor t z.y h))) st.whole) [] (some y, w) [(v, e)] := by
  let D := scene W.ρ W.s t
  have new (j) : j ∉ t.new := by rw [Task.new, no]; exact notMem_empty j
  have old {j} (hj : j ∈ t.old ∪ t.new) : j ∈ t.old := (mem_union.1 hj).resolve_right (new j)
  obtain ⟨h, hh⟩ : ∃ h, (honest t.old).head? = some h := by
    obtain ⟨j, hj⟩ := Moulin.Engine.honest_old hG ht
    exact Option.isSome_iff_exists.1 (List.isSome_head?.2 (List.ne_nil_of_mem (mem_honest.2 hj)))
  have ho := mem_union_left t.new (head_old hh)
  have hS : #(t.old ∪ t.new) ≤ 256 :=
    (card_le_card fun _ => old).trans ((MoulinUnaided.Engine.Witness.Sum.card_old (D := D) hG ht).2.trans (by norm_num))
  let b₀ (b : Body G) : Common G := ⟨b, nonces t w₀.len, fun j => if j ∈ t.old ∪ t.new then List.replicate 8 0 else [], 0⟩
  let v (j : Party G) (b : Body G) := cells (share W (t, [b₀ b]) j)
  obtain ⟨a, out, hk, hout, pa⟩ := hE v fun b => cells_sum (share_sum (d := (t, [b₀ b])))
  set k := fun j => if j ∈ (scene W.ρ W.s t).t.old ∪ (scene W.ρ W.s t).t.new then some (a j) else none
  have ha (j) (hj : j ∈ t.old ∪ t.new) : k j = some (a j) := if_pos hj
  have hs : ∀ j ∈ t.old ∪ t.new, (k j).isSome := fun j hj => by rw [ha j hj]; rfl
  obtain ⟨r₀, h1, h2⟩ := together_round ⟨h, ho⟩ hk hs
  replace h1 (j) (hj : j ∈ t.old ∪ t.new) : Engine.Witness.Enter.Hops (Engine.Witness.naming (v j) (crew D j)) (r₀ j) := by
    have := h1 j hj
    rwa [crew, if_pos (show j ∈ D.t.old from old hj)] at *
  have ob (j) (hj : j ∈ t.old ∪ t.new) := obeys_crew (D := D) hF hP hj
  obtain ⟨right, _, next⟩ := h2.resolve_left fun c => by
    have := h1 h ho
    rw [c h ho, ha h ho] at this
    simpa [List.range'] using ((ob h ho).hops (hops_named this) _ rfl).1
  have : ∀ j, ∃ r : Stop G, sentOf r = sentOf (r₀ j) ∧ (j ∈ t.old ∪ t.new → ∃ m q, r = .inr (m, q) ∧
      r₀ j = .inr (m, fun x => q { x with held := v j x.body }) ∧ Engine.Witness.Enter.Hops (crew D j) (.inr (m, q))) := fun j => by
    by_cases hj : j ∈ t.old ∪ t.new
    swap; · exact ⟨_, rfl, fun c => absurd c hj⟩
    obtain ⟨m, q, e, p⟩ := hops_naming (h1 j hj) (right j hj)
    exact ⟨.inr (m, q), by rw [e]; rfl, fun _ => ⟨m, q, rfl, e, p⟩⟩
  choose r e₀ hr using this
  obtain ⟨r₁, g1, g2⟩ := together_round ⟨h, ho⟩ next hs
  let R (j) : Got G := let x := Engine.Witness.relay t (W.ρ.lay t) 0 (fun i => sentOf (r i)) j; { x with held := v j x.body }
  have h3 (j) (hj : j ∈ t.old ∪ t.new) : ∃ m q, r j = .inr (m, q) ∧ Engine.Witness.Enter.Hops (crew D j) (.inr (m, q)) ∧ m.echo = echoAt t n j 0 ∧
      Deaf (j ∈ t.old) m.echo q ∧ Engine.Witness.Enter.Hops (q (R j)) (r₁ j) ∧ MoulinUnaided.Engine.Witness.Enter.Stop.Obeys (j ∈ t.old) (r₁ j)
        ((List.range' 1 (n + 5 + 1)).map (echoAt t n j)) fun rs => Engine.Witness.Enter.Keeps (R j :: rs) := by
    obtain ⟨m, q, e, e', p⟩ := hr j hj
    obtain ⟨es, e1, hd, o⟩ := (ob j hj).hops p
    obtain ⟨e2, rfl⟩ := List.cons.inj e1
    have := g1 j hj
    rw [e', show (fun i => (r₀ i).elim (fun _ => {}) (·.1)) = fun i => sentOf (r i) from funext fun i => (e₀ i).symm] at this
    exact ⟨m, q, e, p, e2.symm, hd, this, (o _).hops this⟩
  obtain ⟨_, st₁, _, st₂, _, st₃, p1, p2, p3, B⟩ := play_open (n := n) (r := r) I ht hh (by simp [no]) hn hm fun j hj => by
    obtain ⟨m, q, e, p, hm, -⟩ := h3 j hj
    rw [e]; exact ⟨p, nofun, hm.trans (by simp [echoAt])⟩
  have body {giv r z st} (B : Board W w₀ ∅ t n h giv r z st) : ∀ i ∈ t.old ∪ t.new, (sentOf (r i)).body = bodies z.y i := fun i hi => by
    rw [bodies, (B.said i hi).1]; exact (expected_body ..).1.symm
  obtain ⟨z₁, st₄, p4, ez, B₁⟩ := play_round (Ly := W.ρ.lay t) (r' := r₁) (H := fun j => (R j).held) id hS hh hok B (fun j hj => by
      rw [if_pos ⟨rfl, old hj⟩, reply, funext (B.first rfl)]
      exact congrArg (fun b => cells (share W (t, [b₀ b]) j)) (common_congr (body B))) (fun j hj => by
      obtain ⟨m, q, e, -, hm, hd, p, o⟩ := h3 j hj
      exact ⟨m, q, e, hm, hd, by rwa [← hd.1 (by rw [hm]; simp [echoAt])] at p, Ahead.ne (t := t) (L := W.ρ.lay t) (g := 0) g2 hs hj⟩) 0
  have l₁ : z₁.cs.length = 1 := by rw [ez]; rfl
  obtain ⟨r₂, g3, h4⟩ := next_stops (Ly := W.ρ.lay t) (Post := fun j rs => Engine.Witness.Enter.Keeps (R j :: rs)) ho hs g2 fun j hj =>
    let ⟨_, _, _, _, _, _, _, o⟩ := h3 j hj; o
  let R₁ := Engine.Witness.relay t (W.ρ.lay t) 0 fun i => sentOf (r₁ i)
  let f (a : Kept G) : Kept G := { a with given := 0 }
  obtain ⟨z₂, st₅, p5, ez₂, B₂⟩ := play_round (Ly := W.ρ.lay t) (r' := fun j => turned f (r₂ j)) (H := fun j => (R₁ j).held) id hS hh hok B₁
    (fun j _ => by rw [if_neg fun c => by rw [c.1] at l₁; cases l₁]; exact congrFun (held_congr (body B₁)) j) (fun j hj => by
      obtain ⟨m, q, e, hm, hd, p, -⟩ := h4 j hj
      obtain ⟨m₀, q₀, -, p₀, -, -, p₁, -⟩ := h3 j hj
      refine ⟨m, q, e, l₁ ▸ hm, hd, ?_, turned_ne (Ahead.ne g3 hs hj)⟩
      rw [got, if_neg (new j), ungiven (D := D) (old hj) (new j) m₀ q₀ p₀ _ m q (e ▸ p₁) (R₁ j)]
      exact hops_map f p) 1
  have l₂ : z₂.cs.length = 2 := by rw [ez₂, List.length_cons, l₁]
  obtain ⟨z, st, r', p6, B', l₃, -, q⟩ := play_loop (Ly := W.ρ.lay t) (f := fun _ => f) (Post := fun j a => a.given = (R₁ j).given)
    (I := fun _ _ => True) (lit := False) id hS hh hok hs (((List.range (n + 5)).map Nat.succ).map Nat.succ) r₂ z₂ st₅ l₂.ge B₂ g3 (fun j hj => by
      obtain ⟨_, _, -, -, -, -, o⟩ := h4 j hj
      rw [l₂, List.length_map, List.length_map, List.length_range]
      convert o using 2
      exact funext fun a => propext ⟨fun e => ⟨_, _, _, rfl, e⟩, fun ⟨_, _, _, e, e'⟩ => by cases e; exact e'⟩) nofun
  have fin (j) (hj : j ∈ t.old ∪ t.new) : r' j = .inl (some (f (a j))) := by rw [(q j hj).1, ha j hj]; rfl
  have kept (j) (hj : j ∈ t.old \ G.C) : (World.run ⟨st.h.runs, [], [], []⟩ (t, z.cs) j).bind (·.kept) = some (f (a j)) := by
    have hj' := mem_union_left t.new (mem_sdiff.1 hj).1
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 (mem_crowd.2 (mem_sdiff.2 ⟨hj', (mem_sdiff.1 hj).2⟩))
    obtain ⟨⟨b, hb, e1, e2, -⟩, -⟩ := B'.seat c j hc
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun b : Run G => b.party = j ∧ b.dg = (t, z.cs)).2
      ⟨_, List.mem_of_getElem? hb, decide_eq_true ⟨(landed_eq ..).1.trans e1, (landed_eq ..).2.trans e2⟩⟩)
    obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some hb')
    obtain e | ⟨-, b₂, e, -⟩ := B'.cases hc'
    · exact (I.tasks _ (List.mem_of_getElem? e)).elim
    have found := List.find?_some hb'
    rw [(of_decide_eq_true found).1, fin j hj'] at e
    rw [World.run, hb', e]; rfl
  have ne : z.cs ≠ [] := fun c => by rw [c, l₂] at l₃; simp at l₃
  have tags {h} (ho : h ∈ t.old ∪ t.new) (j) (hj : j ∈ (t.old ∪ t.new).erase h) :
      tagsFor t z.y h j = (fl W (.inl (.final, j, h, between j h (t, z.cs), []))).1 := by
    have last : outEcho t j (r' j) = some .final := by rw [fin j (mem_of_mem_erase hj)]; rfl
    rw [(B'.tags ho hj last).1, (B'.said j (mem_of_mem_erase hj)).2 last]
  have ended : Ended W t w₀.len a z st := ⟨ne, B'.name ne, fun c j hc => by
    have hj := (mem_sdiff.1 (mem_crowd.1 (List.mem_of_getElem? hc))).1
    obtain ⟨⟨b, hb, e1, e2, -⟩, ns, -⟩ := B'.seat c j hc
    exact ⟨ns, ⟨_, hb, (landed_eq ..).1.trans e1, (landed_eq ..).2.trans e2, by rw [fin j hj]; rfl⟩, tags hj⟩⟩
  obtain ⟨⟨⟨h, _, _⟩, hb, rfl, rfl, -⟩, -⟩ := B'.seat 0 h (crowd_head hh)
  rw [fin h ho] at hb
  have p7 := play_pass (D := st.D) (u := st.u) (tags := tagsFor t z.y h) (by exact hS) hb
    (fine hok (B'.name ne)) (mem_crowd.1 (List.mem_of_getElem? (crowd_head hh))) hh rfl
    (fun c => (I.passed _ (B'.grown.passed ▸ c)).false)
    (by simp only [World.entry, landed, Option.bind_eq_bind, Option.bind_some, f, hout h (old ho)]; rfl) (tags ho)
  refine ⟨a, out, z, st, pa, hout, p1.bind (p2.bind (p3.bind (by
    rw [List.range_succ_eq_map, List.range_succ_eq_map, List.map_cons, List.foldlM_cons]
    exact p4.bind (by rw [List.foldlM_cons]; exact p5.bind p6)))), ended, h, _,
      Spot.whole { st with h := { st.h with passed := w₀.len :: st.h.passed } }, hh, ?_, fun j hj => ?_,
      fun v y => Walk.map (fun r : (Option F.T × Book Γ) × Desk G × Held Γ => (r.1.1, r.1.2, r.2)) (a := ((some y, st.b), _))
        (Walk.bind (p := carried W.ρ W.L W.s (.inl (.inl (.pass ..))) st.below) ((p7 v y []).map _) (.ret _ _))⟩
  · rfl
  · simp only [kept j hj, Option.elim_some, f]
variable {Φ : Wider Γ} {ρ : Rules G} {L : Limits} {s : Crs G} {n : Name G} {w : Whole Γ}
theorem asks_opening (t o m) : Single.Asks (During (t, nonces t o)) (opening (F := F) Φ t o s ρ m) := by
  have one (x) (h : During (t, nonces t o) (.inl x)) : Single.Asks (During (t, nonces t o)) (move (F := F) (Γ := Γ) x) := ⟨h, fun _ => trivial⟩
  have all {β : Type} (l d) {f : ℕ → Party G → Player F Γ β} (h : ∀ c j, Single.Asks (During (t, nonces t o)) (f c j)) :
      Single.Asks (During (t, nonces t o)) (turn l d f) := Many.Asks.map (asks_mapM (fun _ => h _ _) _)
  have step (z i) : Single.Asks (During (t, nonces t o)) (round Φ t o F (ρ.lay t) z i) := by
    refine (all _ _ fun _ _ => by exact one (.reply ..) trivial).bind fun _ => (all _ _ fun _ j => ?_).bind fun _ => by trivial
    split
    · refine Many.Asks.bind ?_ fun _ _ => trivial
      rename_i m _ _
      cases m.echo
      exacts [trivial, (asks_mapM (fun _ => Many.Asks.map (one (.G _) trivial)) _).bind fun _ => one (.G _) trivial]
    · trivial
  refine (all _ _ fun _ _ => by exact one (.start ..) rfl).bind fun _ => (all _ _ fun _ _ => by exact one (.begin ..) rfl).bind fun _ =>
    (all _ _ fun _ j => ?_).bind fun _ => ?_
  · refine fun _ => Many.Asks.bind (p := vows _ j) (Many.Asks.map (asks_mapM (fun _ => ?_) _)) fun _ => trivial
    exact Only.ite (fun _ => Many.Asks.map (one (.G _) trivial)) fun _ => trivial
  generalize Stage.mk _ _ _ = z
  induction List.range m generalizing z with
  | nil => trivial
  | cons x l ih => rw [List.foldlM_cons]; exact (step z x).bind ih
theorem lines_base {x : F.Q} (hx : F.outer x) :
    Named.lines Φ ρ L s (.inl (.base x)) w = .ask (.inl (.base x)) fun r => .ret (some r, w) := by
  rw [Named.lines, Named.padding, Common.serve_map, pass_eq, wire, Common.serve_map, serve_op, parties, answer, if_pos hx]
  rfl

variable (g : Handle G × (Input G Piece Piece ⊕ PadInput G) → (Γ.Tag × Dealt) × Pad) (n) (y : F.T)
/-- The host top, where streams name their reader. Each stream serves the session n and a pair in rising order. -/
def seen : Host (Two (Top.Reply F) fun _ : Read G => Wide.Ans Γ) (List (F.W × Outputs G))
  | .inl x, l, r, l' => top g (fun _ => True) y (.inl x) l r l'
  | .inr x, l, r, l' => (Cut.session x.2).1 = n ∧ (Cut.session x.2).2.1 < (Cut.session x.2).2.2 ∧ r = g (x.2.handle, Γ.flat x.2) ∧ l' = l
variable {g n y}
theorem seen_lines (I : Alone n w) {x : Move F Γ} (h : During n (.inl x) ∨ Late w x) {P : List _ → Prop} {l a l'}
    (m : Walk (fun z l r l' => top g (fun _ => True) y z l r l' ∧ P l') (lines Φ ρ L s (.inl x) w) l a l') :
    Walk (fun z l r l' => seen n g y z l r l' ∧ P l') (Named.lines Φ ρ L s (.inl x) w) l a l' := by
  rw [← lines_forget] at m
  refine (walk_only (Active.Played.only (Active.Played.unvia m) (forgets _ _ _ Φ ρ L s _ w).2) (inside_lines I x h)).2.mono ?_
  rintro (z | z) l r l' ⟨inside, fits, m⟩
  · cases m with | ask _ _ hy m => cases m; exact hy
  · cases m with | ask _ _ hy m =>
      cases m
      refine ⟨⟨inside, ?_, hy.1.2⟩, hy.2⟩
      have := (not_not.1 (of_decide_eq_false fits)).1
      obtain ⟨_, (⟨_, _, _, _, _⟩ | ⟨_, _, _⟩) | ⟨_, _, _⟩⟩ := z <;> exact this
/-- Up to the pass the relay reads draws and streams of its session alone. -/
theorem seen_opening (hρ : ρ.Ok) {t o m z w'} (I : Alone (t, nonces t o) w)
    (p : Walk (top g (fun _ => True) y) ((opening Φ t o s ρ m).serve (lines Φ ρ L s) w) [] (z, w') []) :
    Alone (t, nonces t o) w' ∧ Walk (fun x w r w' => During (t, nonces t o) x ∧ Walk (fun z l r l' => seen (t, nonces t o) g y z l r l' ∧ l' = [])
      (Named.lines Φ ρ L s x w) [] (r, w') []) (opening (F := F) Φ t o s ρ m) w z w' := by
  replace p := (Graupel.Keygen.Program.Witness.walk_suffix (fun x _ _ _ m => by
    rcases x with (x | x | x) | x
    exacts [m.elim, m.2 ▸ List.suffix_rfl, m.2 ▸ List.suffix_cons .., m.2.2 ▸ List.suffix_rfl]) p).2
  obtain ⟨_, p, I', rfl, -⟩ := (walk_only p.unserve (asks_opening t o m)).2.sim (I := fun a w => Alone (t, nonces t o) w ∧ a.1 = w ∧ a.2 = [])
    (h' := fun x w r w' => During (t, nonces t o) x ∧ Walk (fun z l r l' => seen (t, nonces t o) g y z l r l' ∧ l' = [])
      (Named.lines Φ ρ L s x w) [] (r, w') []) (by
      rintro (x | x) ⟨w, _⟩ r ⟨w', l'⟩ _ ⟨I, rfl, rfl⟩ ⟨h, m⟩
      swap; · exact h.elim
      have m := (seen_lines I (.inl h) m).mono fun _ _ _ _ q => And.intro q.1 (List.suffix_nil.1 q.2)
      obtain ⟨_, -, rfl⟩ := m.sim (h' := fun _ _ _ _ => True) (I := fun l (_ : Unit) => l = []) (fun _ _ _ _ _ _ q => ⟨(), trivial, q.2⟩) () rfl
      exact ⟨w', ⟨h, m⟩, (walk_leaves m (alone_lines hρ I x h) :), rfl, rfl⟩) w ⟨I, rfl, rfl⟩
  exact ⟨I', p⟩
theorem walk_session {σ : Type} {H : Host (Asking F Γ) σ} {t o m v a z b i r c} (p : Walk H (opening Φ t o s ρ m) a z b)
    (head : (honest t.old).head? = some i) (pass : H (.inl (.pass o v (tagsFor t z.y i))) b r c) :
    ∃ x, Walk H (session Φ t o s ρ m fun _ => v) a x c := by
  rw [show session (F := F) Φ t o s ρ m (fun _ => v) = opening Φ t o s ρ m >>= _ by
    simp only [session, opening, LawfulMonad.bind_assoc]; rfl]
  exact ⟨_, p.bind (by rw [head]; exact .ask r c pass (.ret _ _))⟩
end MoulinUnaided.EngineWire.Played
