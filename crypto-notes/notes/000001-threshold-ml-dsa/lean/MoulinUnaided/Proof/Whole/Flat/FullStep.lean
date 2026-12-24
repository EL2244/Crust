import MoulinUnaided.Proof.Shared.FullStep
import MoulinUnaided.Proof.Whole.Flat.FullHost
open _root_.Common Moulin.Engine MoulinUnaided.Engine.Shared MoulinUnaided.Whole.BaseView MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.CrsLayer.Any MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.ProtocolView.Unplaced
open Classical Finset MoulinUnaided.Whole.DigestLayer
open _root_.Common (ofCoins Two Tab lazyT Leaves laws)
open MoulinUnaided.Whole.BaseView (Side Later Sighted Can left Weighs can_serve)
open MoulinUnaided.Whole.SeedLayer (lower Taking)
open MoulinUnaided.Whole.CrsLayer (upper marks Block Supply Tell Cell2 Telling)
variable {G : Setup} {F : Face G} {It Pad Share Long α β : Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share]
  [Fintype Long] [Nonempty Long]
  {c₀ : Tests} {V : Taking F α} {S : BaseView.Side F It Pad Share Long V.σ}
  {name : Digest G → Piece} {gate : ℕ → ℕ} {ρ : Rules G} {Good : V.σ → Prop} {view : V.σ → Sighted G It} {quiet : (Low F).Q → Bool}
attribute [local irreducible] Engine.Shared.answer Moulin.Engine.answer comKeys
theorem weighs_steps {x : Deed G It Empty} {y} (hx : Is x y) (z) : Weighs (weight x) (steps c₀ V name gate ρ z (.move y)) 1 := by
  cases x <;> cases hx
  · rename_i j t
    have one (n s) : weight (F := F) (It := It) (.start j t) (.start j (t.at n) s) = 1 := if_pos ⟨_, _, t.back_at n, rfl⟩
    rw [steps, Any.layer]
    dsimp only
    split_ifs
    all_goals first | trivial | skip
    all_goals
      split
      · refine ⟨Nat.zero_le _, fun _ => ⟨(one ..).le, fun o => ?_⟩⟩
        cases o
        exacts [trivial, ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ _ => trivial⟩⟩]
      · trivial
  · rename_i c r h o
    have go (u) : Weighs (weight (F := F) (It := It) (.reply c r h o)) (call (CrsLayer.Tell.move (.reply c r h o)) >>= fun y : Seen G =>
        (fun z => (((y, z.1), z.2) : (Seen G × List ℕ) × CrsLayer.Book G (ComKeys G))) <$> CrsLayer.opens c u) 1 :=
      ⟨by simp [weight, Does], fun _ => by
        rw [show weight _ _ = 1 by simp [weight, Does]]
        exact Weighs.bind (p := CrsLayer.opens c u) (weighs_opens _ c _) fun _ => trivial⟩
    rw [steps, Any.layer]
    refine ⟨Nat.zero_le _, fun l => ?_⟩
    change Weighs _ (match l[c]? with | some (j, d, e) => _ | _ => _) 1
    repeat' first
      | exact go _ | exact ⟨Nat.zero_le _, fun _ => trivial⟩ | exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => go _⟩⟩ | split
variable (hS : Sound V S Good view quiet)
include hS
theorem same_step {x : Deed G It Empty} {y} (hx : Is x y) {z r} (hz : (world ∅ V z).Tidy ρ ∧ Good (post ∅ V z))
    (h : Can (ν V) (host c₀ V name gate ρ (.move y) z) r) :
    Same S ρ Good z.1.2 r.2.1.2 ∧ Shifts (digs (world ∅ V z)) (digs (world ∅ V r.2)) x := by
  obtain ⟨a, ha, rfl⟩ := h.map
  have eq {l : List (Party G × Digest G)} : Shifts l l x := by cases x <;> first | exact .inl rfl | exact hx.elim
  have := can_serve (wt := weight x) (fun n w w' => Same S ρ Good w w' ∧ (n = 0 → digs w'.1 = digs w.1) ∧ Shifts (digs w.1) (digs w'.1) x)
    (fun w => w.1.Tidy ρ ∧ Good w.2.1) (fun _ w hw => ⟨⟨hw, fun _ _ h => ⟨h, rfl⟩, rfl⟩, fun _ => rfl, eq⟩)
    (fun y w o n w' hn hw hy ho h => ?_) (fun y w o hw hy ho => (same_call hS hw hy ho).1.1) le_rfl (weighs_steps hx z) hz ha
  · exact ⟨this.1, this.2.2⟩
  obtain ⟨h1, h2, h3⟩ := same_call hS hw (hy.trans hn) ho
  refine ⟨⟨h.1.1, h1.2.1.trans h.1.2.1, h.1.2.2.trans h1.2.2⟩, fun e => (h.2.1 (by omega)).trans (h2 (by omega)), ?_⟩
  by_cases e : weight x y = 0
  · exact h2 e ▸ h.2.2
  · exact h.2.1 (by omega) ▸ h3 (by omega)
omit hS in
theorem host_gate {c v} (z : St ∅ V) : host c₀ V name gate ρ (.move (.pass c v)) z = pure ((none, []), z) ∨
    ∃ k, ∃ f : Bool → CrsLayer.Book G (ComKeys G), host c₀ V name gate ρ (.move (.pass c v)) z =
      (fun r => ((r.1, []), (f r.1.isSome, r.2), ())) <$> server ∅ V ρ (.move (.pass c (v, k))) z.1.2 := by
  rw [host, steps, Any.layer, serve_look]
  split
  · split
    · rename_i k _
      exact .inr ⟨k.name, fun b => if b then _ else _, (Law.bind_assoc ..).trans rfl⟩
    · exact .inl rfl
  · exact .inl rfl
omit hS in
theorem run_move {γ : Type} (y : Move (upper F)) (f : y.Reply × List ℕ → γ) (z : St ∅ V × Tb V) : run (game c₀ V name gate ρ) (f <$> move y) z =
    (lazyT (ν V) ((fun r => (f r.1, r.2)) <$> host c₀ V name gate ρ (.move y) z.1) z.2).map fun r => (r.1.1, r.1.2, r.2) := by
  refine (run_map _ _ _).trans ((congrArg (PMF.map _) ((run_call _ _).trans (law_eq c₀ V name gate ρ _ z))).trans ?_)
  rw [lazyT_map, PMF.map_comp, PMF.map_comp]; rfl
theorem run_later (y : Later G It) (z : St ∅ V × Tb V) : run (game c₀ V name gate ρ) (later V S y) z =
    (lazyT (ν V) (left ((fun r => (r.1.map (.inr ∘ .inr), put ∅ V z.1 r.2)) <$>
      ((fun r => (S.shown y r.1, r.2)) <$> V.answer (S.step y, none) (post ∅ V z.1)))) z.2).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [later, run_move, host_pass rfl, server, step, engine_base (F := Low F) (hS.outer.2 y)]
  simp only [left, Hop.via_map, Functor.map_map]
  rfl
theorem of_later {y : Later G It} {z : St ∅ V × Tb V} {r : _ × St ∅ V × Tb V} (h : r ∈ (run (game c₀ V name gate ρ) (later V S y) z).support) :
    ∃ o, Can V.ν (V.answer (S.step y, none) (post ∅ V z.1)) o ∧ r.1 = (S.shown y o.1).map (.inr ∘ .inr) ∧
      r.2.1 = put ∅ V z.1 o.2 := by
  rw [run_later hS] at h
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  obtain ⟨_, h1, h2⟩ := (Can.left ⟨_, _, hb⟩).map
  obtain ⟨o, h3, rfl⟩ := h1.map
  exact ⟨o, h3, congrArg Prod.fst h2.symm, congrArg Prod.snd h2.symm⟩
omit hS in
theorem of_move {γ : Type} {y : Move (upper F)} {f : y.Reply × List ℕ → γ} {z : St ∅ V × Tb V} {r : _ × St ∅ V × Tb V}
    (h : r ∈ (run (game c₀ V name gate ρ) (f <$> move y) z).support) :
    ∃ o, Can (ν V) (host c₀ V name gate ρ (.move y) z.1) o ∧ r.1 = f o.1 ∧ r.2.1 = o.2 := by
  rw [run_move] at h
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  obtain ⟨o, h1, h2⟩ := Can.map ⟨_, _, hb⟩
  exact ⟨o, h1, congrArg Prod.fst h2.symm, congrArg Prod.snd h2.symm⟩
theorem of_gate {c v} {z : St ∅ V} {o} (hz : (world ∅ V z).Tidy ρ ∧ Good (post ∅ V z))
    (h : Can (ν V) (host c₀ V name gate ρ (.move (.pass c v)) z) o) :
    Same S ρ Good z.1.2 o.2.1.2 ∧ digs (world ∅ V o.2) = digs (world ∅ V z) := by
  rcases host_gate (name := name) (gate := gate) (ρ := ρ) (c := c) (v := v) z with e | ⟨k, f, e⟩ <;> rw [e] at h
  · cases h.pure; exact ⟨⟨hz, fun _ _ h => ⟨h, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨b, hb, rfl⟩ := h.map
  replace hb := (of_step hb).1
  have m := moves_of_can (by trivial) hb
  refine ⟨?_, digs_same ((digs_moves (It := Empty) m).1 rfl)⟩
  have k : Good b.2.2.1 ∧ S.pads b.2.2.1 = S.pads z.1.2.2.1 := by
    rcases engine_gate (K := V) (ρ := ρ) (s := noStr) (c := c) (v := (v, k)) (z.1.2.1, z.1.2.2.1) with e | ⟨a, -, e', -, -, e⟩ <;>
      rw [e] at hb
    · rw [show b.2.2.1 = z.1.2.2.1 from congrArg (·.2.2) hb.pure]; exact ⟨hz.2, rfl⟩
    · obtain ⟨o, ho, e⟩ := hb.map
      rw [← show o.2 = b.2.2.1 from congrArg (·.2.2) e]; exact ho.leaves (hS.enter _ e' _ hz.2)
  exact ⟨⟨hz.1.moves m, k.1⟩, holds_moves hz.1.sane m, k.2⟩
theorem pads_later (y : Later G It) {z : St ∅ V × Tb V} (hz : Good (post ∅ V z.1)) {r : Option (Out V S) × St ∅ V × Tb V}
    (hr : r ∈ (run (game c₀ V name gate ρ) (later V S y) z).support) :
    match (DigestLayer.moved S.request y.deed (sees ∅ V view r.2.1).waves).filter fun _ => r.1.any (stack ∅ V S).padded with
    | none => (stack ∅ V S).pads r.2.1 = (stack ∅ V S).pads z.1
    | some (j, g, L) => (∀ g' L', (g', L') ≠ (g, L) → (stack ∅ V S).pads r.2.1 g' L' = (stack ∅ V S).pads z.1 g' L') ∧
      (∃ π ∈ (stack ∅ V S).pads r.2.1 g L, (∀ π₀ ∈ (stack ∅ V S).pads z.1 g L, π = π₀) ∧
        ∃ o ∈ r.1, (stack ∅ V S).repad g L j π r.2.1 = (o, r.2.1)) ∧
      match y.deed with | .net g' .. => g = g' | .turn c _ => ∃ w ∈ (sees ∅ V view z.1).waves[c]?, g = w.2.1 | _ => True := by
  obtain ⟨o, ho, e1, e2⟩ := of_later hS hr
  have := (ho.leaves (hS.step _ _ hz)).2
  unfold Side.Stepped at this
  dsimp only at this
  obtain ⟨r, r', T⟩ := r
  dsimp only at e1 e2
  subst e1 e2
  rw [Option.any_map]
  change match (DigestLayer.moved S.request y.deed (view o.2).2).filter fun _ => (S.shown y o.1).any S.padded with
    | none => _ | some (j, g, L) => _
  generalize (DigestLayer.moved S.request y.deed (view o.2).2).filter (fun _ => (S.shown y o.1).any S.padded) = m at this ⊢
  rcases m with _ | ⟨j, g, L⟩
  · exact this
  · obtain ⟨h1, ⟨π, h2, h3, o', h4, h5⟩, h6⟩ := this
    exact ⟨h1, ⟨π, h2, h3, _, Option.mem_map_of_mem _ h4, congrArg (fun y : S.Shown × V.σ => ((.inr (.inr y.1) : Out V S), put ∅ V z.1 y.2)) h5⟩, h6⟩
theorem fresh_later (y : Later G It) (z : St ∅ V × Tb V) (t : Moulin.Engine.Task G) : let p := run (game c₀ V name gate ρ) (later V S y) z
    p = p.bind fun r : Option (Out V S) × St ∅ V × Tb V => match (DigestLayer.moved S.request y.deed (sees ∅ V view r.2.1).waves).filter fun w =>
        r.1.any (stack ∅ V S).padded ∧ (stack ∅ V S).pads z.1 w.2.1 w.2.2 = none with
      | none => .pure r
      | some (j, g, L) => (unif _).map fun π => let o := (stack ∅ V S).repad g L j (merge t π
        (((stack ∅ V S).pads r.2.1 g L).getD (Classical.arbitrary _))) r.2.1; (some o.1, o.2, r.2.2) := by
  rw [run_later hS]
  refine redrawn (κ := fun r : Option (Out V S) × St ∅ V => match (DigestLayer.moved S.request y.deed (view (post ∅ V r.2)).2).filter fun w =>
        r.1.any (stack ∅ V S).padded ∧ S.pads (post ∅ V z.1) w.2.1 w.2.2 = none with
      | none => .pure r
      | some (j, g, L) => (unif _).map fun π => let o := (stack ∅ V S).repad g L j (merge t π
        ((S.pads (post ∅ V r.2) g L).getD (Classical.arbitrary _))) r.2; (some o.1, o.2))
    (((hS.fresh y (post ∅ V z.1) t).map _ fun ⟨o, k⟩ => ?_).via _) z.2 fun a b c => ?_
  · rw [Side.again, Option.any_map]
    change (match (DigestLayer.moved S.request y.deed (view k).2).filter fun w => o.any S.padded ∧ S.pads (post ∅ V z.1) w.2.1 w.2.2 = none with
      | none => _ | some (j, g, L) => _) = _
    generalize (DigestLayer.moved S.request y.deed (view k).2).filter (fun w => o.any S.padded ∧ S.pads (post ∅ V z.1) w.2.1 w.2.2 = none) = m
    rcases m with _ | ⟨j, g, L⟩
    · simp only [PMF.pure_map]
    · simp only [PMF.map_comp]; rfl
  · change (match (DigestLayer.moved S.request y.deed (view (post ∅ V b)).2).filter fun w =>
      a.any (stack ∅ V S).padded ∧ S.pads (post ∅ V z.1) w.2.1 w.2.2 = none with | none => _ | some (j, g, L) => _) = _
    generalize (DigestLayer.moved S.request y.deed (view (post ∅ V b)).2).filter (fun w =>
      a.any (stack ∅ V S).padded ∧ S.pads (post ∅ V z.1) w.2.1 w.2.2 = none) = m
    rcases m with _ | ⟨j, g, L⟩
    · simp only [PMF.pure_map]
    · simp only [PMF.map_comp]; rfl
end MoulinUnaided.Whole.ProtocolView.Unplaced
