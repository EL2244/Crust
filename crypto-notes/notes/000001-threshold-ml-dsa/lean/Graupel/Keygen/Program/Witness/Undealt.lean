import MoulinUnaided.Proof.Played.Engine
/-! # A session that deals nothing passes from any calm state of the network -/
noncomputable section
namespace Graupel.Keygen.Program.Witness
open Classical Finset Common Moulin.Engine MoulinUnaided.Played MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Played
open MoulinUnaided.Engine.Witness (Plain naming relay)
open MoulinUnaided.Engine.Witness.Enter (Hops landed sentOf crew echoAt Ahead Keeps Deaf together_round obeys_crew common_congr held_congr)
open MoulinUnaided.Engine.Witness.Enter.At (landed_eq)
open MoulinUnaided.EngineWire.Witness (bodies tagsFor)
variable {G : Setup} {F : Face G} {Γ : Suite G} {W : Way F Γ} {w₀ : MoulinUnaided.EngineWire.Played.Spot Γ} {t : Task G} {n : ℕ}
attribute [local irreducible] ZMod

/-- The relay's session ends in one entry on the task, whichever seeds the desk holds besides. The entry has the shares of the honest
parties, and the relay gets what the corrupt parties hold. -/
theorem passes (I : Calm w₀ ∅ 0) (hG : G.Ok) (ht : t.Ok) (no : t.to = none) (hn : w₀.len + (crowd t).length ≤ W.ρ.nb)
    (hm : w₀.D.matrices W.L W.s.W t = some W.s.W) (hF : (W.ρ.lay t).Fits t) (hP : Plain t (W.ρ.lay t) n) (hok : Keys W t w₀.len)
    {P} (hE : Ends (scene W.ρ W.s t) P) (u : Piece → F.W) (y) : ∃ a out e r w d, P a out ∧ (∀ j ∈ t.old, (a j).out = some out) ∧ e.t = t ∧
      (∀ j ∈ t.old \ G.C, e.shares j = out.held.map ((scene W.ρ W.s t).share j (a j).σ)) ∧
      (r.1 = fun j => if j ∈ (t.old ∪ t.new) ∩ G.C then some (trimmed t j (a j)) else none) ∧ Walk (top W.g W.ok y)
        ((session W.Φ t w₀.len W.s W.ρ (n + 7) u).serve (lines W.Φ W.ρ W.L W.s) w₀.whole) [] ((some y, r), w) [(d, e)] := by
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
  replace h1 (j) (hj : j ∈ t.old ∪ t.new) : Hops (naming (v j) (crew D j)) (r₀ j) := by
    have := h1 j hj
    rwa [crew, if_pos (show j ∈ D.t.old from old hj)] at *
  have ob (j) (hj : j ∈ t.old ∪ t.new) := obeys_crew (D := D) hF hP hj
  obtain ⟨right, _, next⟩ := h2.resolve_left fun c => by
    have := h1 h ho
    rw [c h ho, ha h ho] at this
    simpa [List.range'] using ((ob h ho).hops (hops_named this) _ rfl).1
  have : ∀ j, ∃ r : Stop G, sentOf r = sentOf (r₀ j) ∧ (j ∈ t.old ∪ t.new → ∃ m q, r = .inr (m, q) ∧
      r₀ j = .inr (m, fun x => q { x with held := v j x.body }) ∧ Hops (crew D j) (.inr (m, q))) := fun j => by
    by_cases hj : j ∈ t.old ∪ t.new
    swap; · exact ⟨_, rfl, fun c => absurd c hj⟩
    obtain ⟨m, q, e, p⟩ := hops_naming (h1 j hj) (right j hj)
    exact ⟨.inr (m, q), by rw [e]; rfl, fun _ => ⟨m, q, rfl, e, p⟩⟩
  choose r e₀ hr using this
  obtain ⟨r₁, g1, g2⟩ := together_round ⟨h, ho⟩ next hs
  let R (j) : Got G := let x := relay t (W.ρ.lay t) 0 (fun i => sentOf (r i)) j; { x with held := v j x.body }
  have h3 (j) (hj : j ∈ t.old ∪ t.new) : ∃ m q, r j = .inr (m, q) ∧ Hops (crew D j) (.inr (m, q)) ∧ m.echo = echoAt t n j 0 ∧
      Deaf (j ∈ t.old) m.echo q ∧ Hops (q (R j)) (r₁ j) ∧ MoulinUnaided.Engine.Witness.Enter.Stop.Obeys (j ∈ t.old) (r₁ j)
        ((List.range' 1 (n + 5 + 1)).map (echoAt t n j)) fun rs => Keeps (R j :: rs) := by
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
  obtain ⟨r₂, g3, h4⟩ := next_stops (Ly := W.ρ.lay t) (Post := fun j rs => Keeps (R j :: rs)) ho hs g2 fun j hj =>
    let ⟨_, _, _, _, _, _, _, o⟩ := h3 j hj; o
  let R₁ := relay t (W.ρ.lay t) 0 fun i => sentOf (r₁ i)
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
  obtain ⟨⟨⟨h, _, _⟩, hb, rfl, rfl, -⟩, -⟩ := B'.seat 0 h (crowd_head hh)
  rw [fin h ho] at hb
  have p7 := play_pass (D := st.D) (u := st.u) (tags := tagsFor t z.y h) (by exact hS) hb
    (fine hok (B'.name fun c => by rw [c, l₂] at l₃; simp at l₃)) (mem_crowd.1 (List.mem_of_getElem? (crowd_head hh))) hh rfl
    (fun c => (I.passed _ (B'.grown.passed ▸ c)).false)
    (by simp only [World.entry, landed, Option.bind_eq_bind, Option.bind_some, f, hout h (old ho)]; rfl) (fun j hj => by
      have last : outEcho t j (r' j) = some .final := by rw [fin j (mem_of_mem_erase hj)]; rfl
      rw [(B'.tags ho hj last).1, (B'.said j (mem_of_mem_erase hj)).2 last]; rfl)
    (u (Channels.chain (Γ.hash ∘ .inl) (t, nonces t w₀.len) (Digest.near (t, z.cs)).2)) y []
  refine ⟨a, out, _, _, _, _, pa, hout, ?_, fun j hj => ?_, funext fun j => ?_, p1.then (p2.then (p3.then (Mv.then (x := z) (b := st) (by
    rw [List.range_succ_eq_map, List.range_succ_eq_map, List.map_cons, List.foldlM_cons]
    exact p4.bind (by rw [List.foldlM_cons]; exact p5.bind p6)) (by
    dsimp only
    rw [hh, serve_seq]
    exact Walk.bind (Walk.bind (p := lines W.Φ W.ρ W.L W.s (.inl (.pass ..)) st.whole) (Walk.map _
      (Walk.bind (p := carried W.ρ W.L W.s (.inl (.inl (.pass ..))) st.below) (p7.map _) (.ret _ _))) (.ret _ _)) (.ret _ _)))))⟩
  · rfl
  · simp only [kept j hj, Option.elim_some, f]
  · dsimp only
    rw [B'.own j]; split_ifs with c
    exacts [by rw [fin j (mem_inter.1 c).1, trimmed, if_neg (new j)]; rfl, rfl]
end Graupel.Keygen.Program.Witness
