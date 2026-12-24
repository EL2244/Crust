import Moulin.Proof.Majority.Link.NetBase
import Moulin.Proof.Majority.Roster.LoneFullHost
open Common MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace Moulin.Engine.Maj.Full.Strung.Lone
open Classical Finset Moulin.Engine.Maj.Dig
open _root_.Common (ofCoins Two Tab lazyT Leaves laws)
open MoulinUnaided.Whole.SeedLayer (upper lower Taking marks Block)
open MoulinUnaided.Whole.KeyStore (Store Tell Cell2 Telling)
variable {G : Setup} {F : Face G} {It Pad Share Long α β : Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share]
  [Fintype Long] [Nonempty Long] {D : Finset (Fin 256)} {V : Taking F α} {S : Side F It Pad Share Long V.σ}
  {name : Digest G → Piece} {gate : ℕ → ℕ} {ρ : Rules G} {Good : V.σ → Prop} {view : V.σ → Sighted G It} {quiet : (Low F).Q → Bool}
attribute [local irreducible] answer comKeys

def weight (x : Deed G It Empty) : Tell F (ComKeys G) Unit → ℕ
  | .move .look | .move (.audit _) => 0 | .move y => if Is x y then 1 else 2 | _ => 0
theorem weighs_opens (x : Deed G It Empty) (c u) : Weighs (weight (F := F) x) (MoulinUnaided.Whole.KeyStore.opens c u) 0 := by
  refine ⟨le_rfl, fun l => ?_⟩
  change Weighs _ (match l[c]? with | some (j, d, some e) => _ | _ => _) _
  split
  · dsimp only
    repeat' first | trivial | exact ⟨le_rfl, fun _ => trivial⟩ | refine Weighs.bind ?_ fun _ => ?_ | split
  · trivial
theorem weighs_steps {x : Deed G It Empty} {y} (hx : Is x y) (z) : Weighs (weight x) (steps D V name gate ρ z (.move y)) 1 := by
  cases x <;> cases hx
  · rw [steps, MoulinUnaided.Whole.KeyStore.layer]
    dsimp only
    split_ifs
    all_goals first | trivial | skip
    all_goals
      split
      · refine ⟨Nat.zero_le _, fun _ => ⟨by simp [weight, Is], fun o => ?_⟩⟩
        cases o
        exacts [trivial, ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ _ => trivial⟩⟩]
      · trivial
  · rename_i c r q
    have go (u) : Weighs (weight (F := F) (It := It) (.reply c r q)) (call (Tell.move (.reply c r q)) >>= fun y : Seen G =>
        (fun z => (((y, z.1), z.2) : (Seen G × List ℕ) × MoulinUnaided.Whole.KeyStore.Book G (ComKeys G))) <$> MoulinUnaided.Whole.KeyStore.opens c u) 1 :=
      ⟨by simp [weight, Is], fun _ => by
        rw [show weight _ _ = 1 by simp [weight, Is]]; exact Weighs.bind (p := MoulinUnaided.Whole.KeyStore.opens c u) (weighs_opens _ c _) fun _ => trivial⟩
    rw [steps, MoulinUnaided.Whole.KeyStore.layer]
    refine ⟨Nat.zero_le _, fun l => ?_⟩
    change Weighs _ (match l[c]? with | some (j, d, e) => _ | _ => _) 1
    repeat' first
      | exact go _ | exact ⟨Nat.zero_le _, fun _ => trivial⟩ | exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => go _⟩⟩ | split
theorem still_call {y : Tell F (ComKeys G) Unit} (hy : (y matches .move _ | .fix ..) = false) {w r}
    (h : Can (ν V) (server D V ρ y w) r) : r.2 = w := by
  rcases y with _ | _ | _ | _ | _ | (_ | _) | _ <;> try cases hy
  all_goals first | (cases h.pure; rfl) | (obtain ⟨_, -, rfl⟩ := h.map; rfl)
variable (hS : Sound V S Good view quiet)
include hS
theorem keeps_mild {p : Mid (Low F) β} (hp : p.Calls (fun | .base y => !quiet y | .draw .. => false | .enter .. => true) 0)
    {k r} (hk : Good k) (h : Can V.ν ((ofCoins p).serve V.around k) r) : Good r.2 ∧ S.pads r.2 = S.pads k := by
  induction p generalizing k with
  | ret a => cases h.pure; exact ⟨hk, rfl⟩
  | coin n f ih =>
    obtain ⟨T, T', h⟩ := h
    obtain ⟨b, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    exact ih b (hp b) hk ⟨T, T', h⟩
  | ask x f ih =>
    obtain ⟨o, h1, h2⟩ := Can.bind (p := V.around x k) (f := fun o => (ofCoins (f o.1)).serve _ o.2) h
    have : Good o.2 ∧ S.pads o.2 = S.pads k := by
      cases x with
      | base y => exact h1.leaves (hS.quiet y k (by simpa using hp.1) hk)
      | draw e l => obtain ⟨_, -, rfl⟩ := h1.map; exact ⟨hk, rfl⟩
      | enter => cases hp.1
    have h3 := ih o.1 (by simpa using hp.2 o.1) this.1 h2
    exact ⟨h3.1, h3.2.trans this.2⟩
variable (S ρ Good) in
def Same (w w' : Ground D V) : Prop := (Firm ρ w'.1 ∧ Good w'.2.1) ∧ Holds ρ w.1 w'.1 ∧ S.pads w'.2.1 = S.pads w.2.1
theorem same_move {y : Move (Low F)} (hy : Early y) {w r}
    (hw : Firm ρ w.1 ∧ Good w.2.1) (h : Can (ν V) (server D V ρ (.move y) w) r) : Same S ρ Good w r.2 := by
  have m := paired_firm hw.1 (paired_of_can (of_server h).1)
  obtain ⟨b, hb, e⟩ := (of_server h).1.map
  have := keeps_mild hS (calls_paired (F := Low F) (fun _ _ => rfl) (fun _ => rfl) hS.box y hy w.1) hw.2 hb
  rw [show b.2 = r.2.2.1 from congrArg (·.2.2) e] at this
  exact ⟨⟨m.1, this.1⟩, m.2, this.2⟩
theorem same_call {x : Deed G It Empty} {y w r} (hw : Firm ρ w.1 ∧ Good w.2.1) (hy : weight x y ≤ 1)
    (h : Can (ν V) (server D V ρ y w) r) :
    Same S ρ Good w r.2 ∧ (weight x y = 0 → digs r.2.1 = digs w.1) ∧ (weight x y = 1 → Dig.Shifts (digs w.1) (digs r.2.1) x) := by
  have refl : Same S ρ Good w w := ⟨hw, fun _ _ h => ⟨h, rfl⟩, rfl⟩
  cases y with
  | fix d g => cases h.pure; exact ⟨⟨⟨hw.1.same rfl fun _ => id, hw.2⟩, holds_of_eq rfl rfl, rfl⟩, fun _ => rfl, nofun⟩
  | move y =>
    have m := digs_paired (It := It) (paired_of_can (of_server h).1)
    by_cases hx : Is x y
    · refine ⟨same_move hS (by cases x <;> cases hx <;> trivial) hw h, fun e => ?_, fun _ => m.2 x hx⟩
      cases x <;> cases hx <;> simp [weight, Is] at e
    · cases y with
      | audit c => exact ⟨same_move hS (y := .audit c) trivial hw h, fun _ => m.1 rfl, fun e => absurd e zero_ne_one⟩
      | look => exact ⟨same_move hS (y := .look) trivial hw h, fun _ => m.1 rfl, fun e => absurd e zero_ne_one⟩
      | _ => simp [weight, hx] at hy
  | _ => rw [still_call rfl h]; exact ⟨refl, fun _ => rfl, nofun⟩
theorem same_step {x : Deed G It Empty} {y} (hx : Is x y) {z r} (hz : Firm ρ (world D V z) ∧ Good (post D V z))
    (h : Can (ν V) (host D V name gate ρ (.move y) z) r) :
    Same S ρ Good z.1.2 r.2.1.2 ∧ Dig.Shifts (digs (world D V z)) (digs (world D V r.2)) x := by
  obtain ⟨a, ha, rfl⟩ := h.map
  have eq {l : List (Party G × Digest G)} : Dig.Shifts l l x := by cases x <;> first | exact .inl rfl | exact hx.elim
  have := can_serve (wt := weight x) (fun n w w' => Same S ρ Good w w' ∧ (n = 0 → digs w'.1 = digs w.1) ∧ Dig.Shifts (digs w.1) (digs w'.1) x)
    (fun w => Firm ρ w.1 ∧ Good w.2.1) (fun _ w hw => ⟨⟨hw, fun _ _ h => ⟨h, rfl⟩, rfl⟩, fun _ => rfl, eq⟩)
    (fun y w o n w' hn hw hy ho h => ?_) (fun y w o hw hy ho => (same_call hS hw hy ho).1.1) le_rfl (weighs_steps hx z) hz ha
  · exact ⟨this.1, this.2.2⟩
  obtain ⟨h1, h2, h3⟩ := same_call hS hw (hy.trans hn) ho
  refine ⟨⟨h.1.1, h1.2.1.trans h.1.2.1, h.1.2.2.trans h1.2.2⟩, fun e => (h.2.1 (by omega)).trans (h2 (by omega)), ?_⟩
  by_cases e : weight x y = 0
  · exact h2 e ▸ h.2.2
  · exact h.2.1 (by omega) ▸ h3 (by omega)

omit hS in
theorem host_gate {c l v} (z : St D V) : host D V name gate ρ (.move (.gate c l v)) z = pure ((none, []), z) ∨
    ∃ k, ∃ f : Bool → MoulinUnaided.Whole.KeyStore.Book G (ComKeys G), host D V name gate ρ (.move (.gate c l v)) z =
      (fun r => ((r.1, []), (f r.1.isSome, r.2), ())) <$> server D V ρ (.move (.gate c l (v, k))) z.1.2 := by
  rw [host, steps, MoulinUnaided.Whole.KeyStore.layer, serve_look]
  split
  · split
    · rename_i k _
      exact .inr ⟨k.name, fun b => if b then _ else _, (Law.bind_assoc ..).trans rfl⟩
    · exact .inl rfl
  · exact .inl rfl
variable (D V view) in
def sees (z : St D V) : Dig.View G It :=
  ⟨(world D V z).runs.map fun a => (a.seat, a.dg, a.wait.bind (·.1)), (view (post D V z)).1, (view (post D V z)).2⟩
omit hS in
theorem sees_digs (z) : (sees D V view z).digs = digs (world D V z) := List.map_map ..
omit hS in
theorem run_move {γ : Type} (y : Move (upper F)) (f : y.Reply × List ℕ → γ) (z : St D V × Tb V) : Dig.run (game D V name gate ρ) (f <$> move y) z =
    (lazyT (ν V) ((fun r => (f r.1, r.2)) <$> host D V name gate ρ (.move y) z.1) z.2).map fun r => (r.1.1, r.1.2, r.2) := by
  refine (run_map _ _ _).trans ((congrArg (PMF.map _) ((run_call _ _).trans (law_eq D V name gate ρ _ z))).trans ?_)
  rw [lazyT_map, PMF.map_comp, PMF.map_comp]; rfl
theorem run_later (y : Later G It) (z : St D V × Tb V) : Dig.run (game D V name gate ρ) (later V S y) z =
    (lazyT (ν V) (left ((fun r => (r.1.map (.inr ∘ .inr), put D V z.1 r.2)) <$>
      ((fun r => (S.shown y r.1, r.2)) <$> V.answer (S.step y, none) (post D V z.1)))) z.2).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [later, run_move, host_pass rfl, server, engine_base (F := Low F) (hS.outer.2 y)]
  simp only [left, Hop.via_map, Functor.map_map]
  rfl
theorem of_later {y : Later G It} {z : St D V × Tb V} {r : _ × St D V × Tb V} (h : r ∈ (Dig.run (game D V name gate ρ) (later V S y) z).support) :
    ∃ o, Can V.ν (V.answer (S.step y, none) (post D V z.1)) o ∧ r.1 = (S.shown y o.1).map (.inr ∘ .inr) ∧
      r.2.1 = put D V z.1 o.2 := by
  rw [run_later hS] at h
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  obtain ⟨_, h1, h2⟩ := (Can.left ⟨_, _, hb⟩).map
  obtain ⟨o, h3, rfl⟩ := h1.map
  exact ⟨o, h3, congrArg Prod.fst h2.symm, congrArg Prod.snd h2.symm⟩
omit hS in
theorem of_move {γ : Type} {y : Move (upper F)} {f : y.Reply × List ℕ → γ} {z : St D V × Tb V} {r : _ × St D V × Tb V}
    (h : r ∈ (Dig.run (game D V name gate ρ) (f <$> move y) z).support) :
    ∃ o, Can (ν V) (host D V name gate ρ (.move y) z.1) o ∧ r.1 = f o.1 ∧ r.2.1 = o.2 := by
  rw [run_move] at h
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  obtain ⟨o, h1, h2⟩ := Can.map ⟨_, _, hb⟩
  exact ⟨o, h1, congrArg Prod.fst h2.symm, congrArg Prod.snd h2.symm⟩
theorem of_gate {c l v} {z : St D V} {o} (hz : Firm ρ (world D V z) ∧ Good (post D V z))
    (h : Can (ν V) (host D V name gate ρ (.move (.gate c l v)) z) o) :
    Same S ρ Good z.1.2 o.2.1.2 ∧ digs (world D V o.2) = digs (world D V z) := by
  rcases host_gate (name := name) (gate := gate) (ρ := ρ) (c := c) (l := l) (v := v) z with e | ⟨k, f, e⟩ <;> rw [e] at h
  · cases h.pure; exact ⟨⟨hz, Holds.refl, rfl⟩, rfl⟩
  obtain ⟨b, hb, rfl⟩ := h.map
  replace hb := (of_server hb).1
  have m := paired_of_can hb
  refine ⟨?_, (digs_paired (It := Empty) m).1 rfl⟩
  have k : Good b.2.2.1 ∧ S.pads b.2.2.1 = S.pads z.1.2.2.1 := by
    rcases engine_gate (K := V) (ρ := ρ) (c := c) (l := l) (v := (v, k)) (z.1.2.1, z.1.2.2.1) with e | ⟨a, -, e', -, e⟩ <;>
      rw [e] at hb
    · rw [show b.2.2.1 = z.1.2.2.1 from congrArg (·.2.2) hb.pure]; exact ⟨hz.2, rfl⟩
    · obtain ⟨o, ho, e⟩ := hb.map
      rw [← show o.2 = b.2.2.1 from congrArg (·.2.2) e]; exact ho.leaves (hS.enter _ e' _ hz.2)
  exact ⟨⟨(paired_firm hz.1 m).1, k.1⟩, (paired_firm hz.1 m).2, k.2⟩
omit hS in
theorem redrawn {γ : Type} {p : Code V (γ × (St D V))} {κ} (h : Redraws κ p) (T)
    {f : γ × St D V × Tb V → PMF (γ × St D V × Tb V)}
    (hf : ∀ a b c, f (a, b, c) = (κ (a, b)).map fun r => (r.1, r.2, c)) :
    let q := (lazyT (ν V) p T).map fun r => (r.1.1, r.1.2, r.2); q = q.bind f := by
  intro q
  simp only [q]
  rw [PMF.bind_map]
  refine (congrArg (PMF.map _) (h.law T)).trans ?_
  rw [PMF.map_bind]
  exact congrArg _ (funext fun r => by rw [Function.comp_apply, hf, PMF.map_comp]; rfl)
theorem pads_later (y : Later G It) {z : St D V × Tb V} (hz : Good (post D V z.1)) {r : Option (Out V S) × St D V × Tb V}
    (hr : r ∈ (Dig.run (game D V name gate ρ) (later V S y) z).support) :
    match (Dig.moved S.wave y.deed (sees D V view r.2.1).waves).filter fun _ => r.1.any (stack D V S ρ).padded with
    | none => (stack D V S ρ).pads r.2.1 = (stack D V S ρ).pads z.1
    | some (j, g, L) => (∀ g' L', (g', L') ≠ (g, L) → (stack D V S ρ).pads r.2.1 g' L' = (stack D V S ρ).pads z.1 g' L') ∧
      (∃ π ∈ (stack D V S ρ).pads r.2.1 g L, (∀ π₀ ∈ (stack D V S ρ).pads z.1 g L, π = π₀) ∧
        ∃ o ∈ r.1, (stack D V S ρ).repad g L j π r.2.1 = (o, r.2.1)) ∧
      match y.deed with | .net g' .. => g = g' | .turn c _ => ∃ w ∈ (sees D V view z.1).waves[c]?, g = w.2.1 | _ => True := by
  obtain ⟨o, ho, e1, e2⟩ := of_later hS hr
  have := (ho.leaves (hS.step _ _ hz)).2
  unfold Side.Stepped at this
  dsimp only at this
  obtain ⟨r, r', T⟩ := r
  dsimp only at e1 e2
  subst e1 e2
  rw [Option.any_map]
  change match (Dig.moved S.wave y.deed (view o.2).2).filter fun _ => (S.shown y o.1).any S.padded with
    | none => _ | some (j, g, L) => _
  generalize (Dig.moved S.wave y.deed (view o.2).2).filter (fun _ => (S.shown y o.1).any S.padded) = m at this ⊢
  rcases m with _ | ⟨j, g, L⟩
  · exact this
  · obtain ⟨h1, ⟨π, h2, h3, o', h4, h5⟩, h6⟩ := this
    exact ⟨h1, ⟨π, h2, h3, _, Option.mem_map_of_mem _ h4, congrArg (fun y : S.Shown × V.σ => ((.inr (.inr y.1) : Out V S), put D V z.1 y.2)) h5⟩, h6⟩
theorem fresh_later (y : Later G It) (z : St D V × Tb V) (t : Task G) : let p := Dig.run (game D V name gate ρ) (later V S y) z
    p = p.bind fun r : Option (Out V S) × St D V × Tb V => match (Dig.moved S.wave y.deed (sees D V view r.2.1).waves).filter fun w =>
        r.1.any (stack D V S ρ).padded ∧ (stack D V S ρ).pads z.1 w.2.1 w.2.2 = none with
      | none => .pure r
      | some (j, g, L) => (unif _).map fun π => let o := (stack D V S ρ).repad g L j (merge t π
        (((stack D V S ρ).pads r.2.1 g L).getD (Classical.arbitrary _))) r.2.1; (some o.1, o.2, r.2.2) := by
  rw [run_later hS]
  refine redrawn (κ := fun r : Option (Out V S) × St D V => match (Dig.moved S.wave y.deed (view (post D V r.2)).2).filter fun w =>
        r.1.any (stack D V S ρ).padded ∧ S.pads (post D V z.1) w.2.1 w.2.2 = none with
      | none => .pure r
      | some (j, g, L) => (unif _).map fun π => let o := (stack D V S ρ).repad g L j (merge t π
        ((S.pads (post D V r.2) g L).getD (Classical.arbitrary _))) r.2; (some o.1, o.2))
    (((hS.fresh y (post D V z.1) t).map _ fun ⟨o, k⟩ => ?_).via _) z.2 fun a b c => ?_
  · rw [Side.again, Option.any_map]
    change (match (Dig.moved S.wave y.deed (view k).2).filter fun w => o.any S.padded ∧ S.pads (post D V z.1) w.2.1 w.2.2 = none with
      | none => _ | some (j, g, L) => _) = _
    generalize (Dig.moved S.wave y.deed (view k).2).filter (fun w => o.any S.padded ∧ S.pads (post D V z.1) w.2.1 w.2.2 = none) = m
    rcases m with _ | ⟨j, g, L⟩
    · simp only [PMF.pure_map]
    · simp only [PMF.map_comp]; rfl
  · change (match (Dig.moved S.wave y.deed (view (post D V b)).2).filter fun w =>
      a.any (stack D V S ρ).padded ∧ S.pads (post D V z.1) w.2.1 w.2.2 = none with | none => _ | some (j, g, L) => _) = _
    generalize (Dig.moved S.wave y.deed (view (post D V b)).2).filter (fun w =>
      a.any (stack D V S ρ).padded ∧ S.pads (post D V z.1) w.2.1 w.2.2 = none) = m
    rcases m with _ | ⟨j, g, L⟩
    · simp only [PMF.pure_map]
    · simp only [PMF.map_comp]; rfl
end Moulin.Engine.Maj.Full.Strung.Lone
