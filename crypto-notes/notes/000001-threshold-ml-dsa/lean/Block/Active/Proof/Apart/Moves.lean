import Block.Active.Proof.Apart.Inv
/-! # The moves other than a reply, with cuts and behind the guard -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire.Apart
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels MoulinBlock.Engine Classical Finset Function
variable {G : Setup} {α β γ : Type} {F : Face G} {Γ : Suite G} (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α) (g : Handle G × In G → Γ.Tag × Dealt)

def moveR (x : Move F Γ ⊕ Small Γ) (v : Floor K Γ × Named Γ) : Prog K.Z K.V (Asking F Γ x × Floor K Γ × Named Γ) :=
  (plainMove ρ L s K x v).via (fixing g)
variable {ρ L s K g} {b : Base K Γ} {k : Named Γ} {T : Sides G} {U : Own Γ} {D : Desk G} {w : Guard G}
theorem core_serve {σ : Type} (h : (y : K.Z ⊕ Prim Γ) → σ → Prog K.Z K.V (Two K.V (Prim.Ans Γ) y × σ)) (m : Move F Γ) (u : σ) :
    (core ρ L s K (.inl m) (D, b)).serve h u = (fun r => ((r.1.1, r.1.2, r.2.1), r.2.2)) <$> (wire L s.W m D).serve
      (fun x (z : Base K Γ × σ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (bottom ρ s K (.inl x) z.1).serve h z.2) (b, u) := by
  have : (fun (x : Op F ⊕ Prim Γ) z => (Prog.ask (Sum.inl x) .ret : Prog _ (Asked F Γ) _).serve (bottom ρ s K) z) = fun x z => bottom ρ s K (.inl x) z :=
    funext₂ fun _ _ => serve_call ..
  rw [core, serve_map, wiring, serve_via, this, serve_serve_pair, Functor.map_map]
theorem passR (m : Move F Γ) : (pass m).serve (moveR ρ L s K g) ((D, b), k) =
    (fun r => (r.1.1, (r.1.2, r.2.1), r.2.2)) <$> (wire L s.W m D).serve (codeR ρ s K g) (b, k) := by
  refine (serve_call ..).trans ?_
  rw [moveR, plainMove, via_map, via_serve]
  exact (congrArg _ (core_serve (primR K g) m k)).trans (Functor.map_map ..)
def Post (T : Sides G) (r : (β × Desk G) × Base K Γ × Left Γ) (r' : (β × Guard G) × Floor K Γ × Named Γ) : Prop :=
  r.1.1 = r'.1.1 ∧ r'.2 = ((r.1.2, r.2.1), r.2.2.1) ∧ (r.2.2.2.1.late ↔ T.late) ∧ Knows r.1.2.nonces r.2.1.1.1.runs r.2.2.2.1 r.2.2.2.2 r'.1.2
def Along (T : Sides G) (next : β → Guard G) (r : (β × Desk G) × Base K Γ × Left Γ) (r' : (β × Desk G) × Base K Γ × Named Γ) : Prop :=
  r.1 = r'.1 ∧ r'.2 = (r.2.1, r.2.2.1) ∧ (r.2.2.2.1.late ↔ T.late) ∧ Knows r.1.2.nonces r.2.1.1.1.runs r.2.2.2.1 r.2.2.2.2 (next r.1.1)
theorem passes_on {m : Move F Γ} {next : m.Reply → Guard G} {p} (h : Link (Along T next) p ((wire L s.W m D).serve (codeR ρ s K g) (b, k))) :
    Link (Post T) p (((fun y => (y, next y)) <$> pass m).serve (moveR ρ L s K g) ((D, b), k)) := by
  rw [serve_map, passR, Functor.map_map, ← id_map p]
  refine .map (h.mono ?_)
  rintro ⟨r, _⟩ ⟨_, _⟩ ⟨rfl, rfl, h⟩
  exact ⟨rfl, rfl, h⟩
def looked (b : Base K Γ) := b.1.1.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1))
theorem lookL (f : _ → Code F Γ β) (z) : (op .look >>= f).serve (codeL ρ s K g) z = (f (looked z.1)).serve (codeL ρ s K g) z := by
  rw [serve_seq, opL, look_eq]; rfl
theorem lookR (f : _ → Code F Γ β) (z) : (op .look >>= f).serve (codeR ρ s K g) z = (f (looked z.1)).serve (codeR ρ s K g) z := by
  rw [serve_seq, opR, look_eq]; rfl
theorem link_op {x : Op F} {P} (h : Leaves P (ofCoins (parties ρ s x b.1.1))) : Link (fun r r' => r.1 = r'.1 ∧ ∃ b', r.2 = (b', k, T, U) ∧
    r'.2 = (b', k) ∧ P (r.1, b'.1.1)) ((op x).serve (codeL ρ s K g) (b, k, T, U)) ((op x).serve (codeR ρ s K g) (b, k)) := by
  rw [opL, opR, stepOf, Functor.map_map, Functor.map_map]
  exact .map ((Link.leaves (leaves_serve h _ _)).mono fun _ _ e => e.1 ▸ ⟨rfl, _, rfl, rfl, e.2⟩)
theorem link_list {ι : Type} {f : ι → Code F Γ β} (h : ∀ y b, Link (Keeps b k T U fun _ T' => T' = T) ((f y).serve (codeL ρ s K g) (b, k, T, U))
    ((f y).serve (codeR ρ s K g) (b, k))) (l : List ι) : Link (Keeps b k T U fun _ T' => T' = T)
      ((l.mapM f).serve (codeL ρ s K g) (b, k, T, U)) ((l.mapM f).serve (codeR ρ s K g) (b, k)) := by
  induction l generalizing b with
  | nil => exact .pure ⟨rfl, b, T, rfl, rfl, rfl, .refl _, rfl⟩
  | cons y l ih =>
    simp only [List.mapM_cons, serve_seq, serve_pure]
    refine (h y b).bind ?_
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, b₁, T, rfl, rfl, hb, -, rfl⟩
    refine ih.bind ?_
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, b₂, T, rfl, rfl, hb₂, -, rfl⟩
    exact .pure ⟨rfl, b₂, T, rfl, rfl, hb₂.trans hb, .refl _, rfl⟩
variable (I : Knows D.nonces b.1.1.runs T U w)
include I
theorem stay (a : β) : Link (Along T fun _ => w) (pure ((a, D), b, k, T, U) : Prog K.Z K.V _) (pure ((a, D), b, k)) := .pure ⟨rfl, rfl, .rfl, I⟩
theorem move_base (x) : Link (Along T fun _ => w) ((wire L s.W (.base x) D).serve (codeL ρ s K g) (b, k, T, U))
    ((wire L s.W (.base x) D).serve (codeR ρ s K g) (b, k)) := by
  rw [wire, serve_map, serve_map]
  refine .map ((link_op (leaves_base x _)).mono ?_)
  rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, b', rfl, rfl, h⟩
  exact ⟨rfl, rfl, .rfl, (show b'.1.1.runs = _ from h) ▸ I⟩
theorem move_hash (x) : Link (Along T fun _ => w) ((wire L s.W (.G x) D).serve (codeL ρ s K g) (b, k, T, U))
    ((wire L s.W (.G x) D).serve (codeR ρ s K g) (b, k)) := by
  rw [wire, serve_map, serve_map]
  refine .map ((link_toss (.G x)).mono ?_)
  rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, b', T, rfl, rfl, h, -, rfl⟩
  exact ⟨rfl, rfl, .rfl, h ▸ I⟩
theorem move_key (n i j y) : Link (Along T fun _ => w) ((wire L s.W (.key n i j y) D).serve (codeL ρ s K g) (b, k, T, U))
    ((wire L s.W (.key n i j y) D).serve (codeR ρ s K g) (b, k)) := by
  rw [wire, serve_map, serve_map, keyL, keyR]
  exact .pure ⟨rfl, rfl, .rfl, I⟩
theorem move_start (hρ : ρ.Ok) (j t) : Link (Along T fun r => if r then { w with runs := w.runs ++ [(j, t)] } else w)
    ((wire L s.W (.start j t) D).serve (codeL ρ s K g) (b, k, T, U)) ((wire L s.W (.start j t) D).serve (codeR ρ s K g) (b, k)) := by
  have no : Link (Along T fun r => if r then { w with runs := w.runs ++ [(j, t)] } else w) (pure ((false, D), b, k, T, U) : Prog K.Z K.V _)
    (pure ((false, D), b, k)) := .pure ⟨rfl, rfl, .rfl, I⟩
  rw [wire, lookL, lookR]
  rcases D.matrices L s.W t with _ | W
  · exact no
  dsimp only
  split_ifs
  swap; · exact no
  rw [serve_seq, serve_seq]
  refine (link_op (leaves_start hρ j t W _)).bind ?_
  rintro ⟨m, _⟩ ⟨_, _⟩ ⟨rfl, b', rfl, rfl, ⟨rfl, h⟩ | ⟨e, a, h, rfl, d, c, q⟩⟩
  · exact .pure ⟨rfl, rfl, .rfl, (show b'.1.1.runs = _ from h) ▸ I⟩
  · obtain ⟨m, rfl⟩ := Option.isSome_iff_exists.1 e
    have := I.start (a := a) (by rw [d]) c q
    rw [d] at this
    exact .pure ⟨rfl, rfl, .rfl, (show b'.1.1.runs = _ from h) ▸ this⟩
theorem move_begin (c ns) : Link (Along T fun r => if r.isSome then { w with nonces := update w.nonces c ns } else w)
    ((wire L s.W (.begin c ns) D).serve (codeL ρ s K g) (b, k, T, U)) ((wire L s.W (.begin c ns) D).serve (codeR ρ s K g) (b, k)) := by
  have no : Link (Along T fun r : Option (Message Γ) => if r.isSome then { w with nonces := update w.nonces c ns } else w)
    (pure ((none, D), b, k, T, U) : Prog K.Z K.V _) (pure ((none, D), b, k)) := .pure ⟨rfl, rfl, .rfl, I⟩
  rw [wire, lookL, lookR]
  simp only [looked, List.getElem?_map]
  rcases e : b.1.1.runs[c]? with _ | a
  · exact no
  simp only [Option.map_some]
  split_ifs with h
  swap; · exact no
  rw [serve_seq, serve_seq, serve_map, serve_map, bind_map_left, bind_map_left]
  refine (link_list (fun e b => ?_) _).bind ?_
  · split_ifs
    · rw [serve_map, serve_map]
      refine .map ((link_toss (.commit ((a.dg.1, ns), e) a.party)).mono ?_)
      rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, h⟩; exact ⟨rfl, h⟩
    · exact .pure ⟨rfl, b, T, rfl, rfl, rfl, .refl _, rfl⟩
  · rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, b', T, rfl, rfl, hb, -, rfl⟩
    exact .pure ⟨rfl, rfl, .rfl, hb ▸ I.begin e h.1 h.2.1⟩
theorem move_pass (c v tags) : Link (Post T) ((wire L s.W (.pass c v tags) D).serve (codeL ρ s K g) (b, k, T, U))
    ((guard (.inl (.inl (.pass c v tags))) w).serve (moveR ρ L s K g) ((D, b), k)) := by
  have idle {T' : Sides G} (h : ∀ a ∈ b.1.1.runs[c]?, a.kept = none) : ((·, D) <$> op (.pass c v)).serve (codeL ρ s K g) (b, k, T', U) =
      pure ((none, D), b, k, T', U) ∧ ((·, D) <$> op (.pass c v)).serve (codeR ρ s K g) (b, k) = pure ((none, D), b, k) := by
    rw [serve_map, serve_map, opL, opR, stepOf, pass_idle h]; exact ⟨rfl, rfl⟩
  rw [guard]
  split_ifs with h
  · obtain ⟨j, h⟩ := h
    obtain ⟨a, ns, e, n⟩ := I.found h
    obtain ⟨m, o⟩ := (I.alone e n).1 h
    rw [wire, lookL]
    simp only [looked, List.getElem?_map, e, Option.map_some]
    split_ifs
    swap; · exact .pure ⟨rfl, rfl, .rfl, I⟩
    obtain ⟨T', e', q, -⟩ := testedL (ρ := ρ) (s := s) (g := g) (b := b) (k := k) (T := T) (U := U) (i := a.party) (d := a.dg) .final (fun _ => []) tags
    rw [serve_seq, e', pure_bind]
    dsimp only
    split_ifs with ok
    swap; · exact .pure ⟨rfl, rfl, q.2.1, I.grow q⟩
    by_cases d : a.dg.2 = []
    · rw [(idle fun _ x => by cases e.symm.trans x; exact (I.run c a e).kept d).1]; exact .pure ⟨rfl, rfl, q.2.1, I.grow q⟩
    · obtain ⟨_, n', x⟩ := (I.run c a e).name d
      cases n.symm.trans n'
      exact absurd (x ▸ o) (ok.1 j m)
  refine passes_on (next := fun _ => w) ?_
  rw [wire, lookL, lookR]
  simp only [looked, List.getElem?_map]
  rcases e : b.1.1.runs[c]? with _ | a
  · exact stay I _
  simp only [Option.map_some]
  split_ifs
  swap; · exact stay I _
  obtain ⟨T', e', q, -⟩ := testedL (ρ := ρ) (s := s) (g := g) (b := b) (k := k) (T := T) (U := U) (i := a.party) (d := a.dg) .final (fun _ => []) tags
  rw [serve_seq, serve_seq, e', testedR, pure_bind, pure_bind]
  dsimp only
  have no : Link (Along T fun _ : Option F.T => w) (pure ((none, D), b, k, T', U) : Prog K.Z K.V _) (pure ((none, D), b, k)) :=
    .pure ⟨rfl, rfl, q.2.1, I.grow q⟩
  by_cases d : a.dg.2 = []
  · have := idle (T' := T') fun _ x => by cases e.symm.trans x; exact (I.run c a e).kept d
    split_ifs <;> simp only [this, serve_pure] <;> exact no
  obtain ⟨ns, n, x⟩ := (I.run c a e).name d
  have all : (∀ j ∈ (Echo.final.senders a.dg.1).erase a.party, ¬ Cuts T (nameOf a.dg) a.party j) = True :=
    eq_true fun j m o => h ⟨j, (I.alone e n).2 ⟨m, x ▸ o⟩⟩
  simp only [all, true_and]
  split_ifs
  swap; · exact no
  rw [serve_map, serve_map]
  refine .map ((link_op (leaves_pass c v _)).mono ?_)
  rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, b', rfl, rfl, z⟩
  exact ⟨rfl, rfl, q.2.1, (show b'.1.1.runs = _ from z) ▸ I.grow q⟩
end MoulinBlock.EngineWire.Apart
