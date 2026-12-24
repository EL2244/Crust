import MoulinUnaided.Proof.Whole.Committees.KemKeyUpon
import MoulinUnaided.Proof.Whole.Committees.OnePathStep
import MoulinUnaided.Proof.Whole.Flat.OnePathSim
import MoulinUnaided.Witness.WholePaths
open Common MoulinUnaided.Box MoulinUnaided.Engine.Witness MoulinUnaided.Layout MoulinUnaided.Whole.Committees MoulinUnaided.Whole.Committees.OneWorld MoulinUnaided.Whole.Committees.Register MoulinUnaided.Whole.DigestLayer.Seeded MoulinUnaided.Whole.DigestLayer.Seeded.Follow.Even MoulinUnaided.Whole.Pairwise.KemCode MoulinUnaided.Whole.Pairwise.OnHosts MoulinUnaided.Whole.Pairwise.OnHosts.KemCode MoulinUnaided.Whole.Parts.Sizes MoulinUnaided.Whole.Parts.Sizes.Path
noncomputable section
namespace MoulinUnaided.Whole.Real.Path
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.Pairwise.KemCode (Table Hash Ans)
open MoulinUnaided.Whole.Pairwise.OnHosts (atopHost atop_host)
open MoulinUnaided.Whole.Pairwise.OnHosts.Carry (Level Both go_both store_runs both_svc)
open MoulinUnaided.Whole.DigestLayer.Seeded.Follow (up)
open MoulinUnaided.Whole.DigestLayer.Seeded.Follow.Even (Equal Quiet carries_same reads_same free_same)
open MoulinUnaided.Whole.Committees.Wit (idle)
open MoulinUnaided.Whole.Parts.Sizes.Path (settled turn cut under walk_right eval_walk comp_call comp_pure Fixed matrix Kinds turn_up listed_on listed_cut)
open _root_.Common (Two ofCoins right NoDraw)
open _root_.Common (Nothing)
open Common.Hop (eval)
variable {G : Box.Setup} {α : Type} {s : Places} {k : Kit G} {last : α → State G → Moulin.Proof.Box.X Bool} {t : Pairwise.KemCode.Table}
  {Ω : Fixed (old s k last t)} {ρ : ℕ}
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

variable (s k last t) in
abbrev ora₀ (d : Pairwise.OnHosts.Drawn k.N) : (y : Ora k.N (Kinds G)) →
    Pairwise.OnHosts.Above (OneWorld.digests (settled k t) (Plan.Φ s k last t)) (Kinds G) Nothing y.Reply
  | .dec a y => pure ((k.K.at t).dec (d.sk a) y) | .table c x => pure (through k.base d.pk (d.table c).2 x)
  | .named _ x => pure (through k.base d.pk 0 x)
variable (s k last) in
abbrev ora₁ (d : Pairwise.OnHosts.Drawn k.N) : (y : Ora k.N (Kinds G)) →
    Pairwise.OnHosts.Above (closed (code s k last)) (Kinds G) Nothing y.Reply
  | .dec a y => run (KemCode.cell (code s k last)) (k.K.dec (d.sk a) y)
  | .table c x => pure (through k.base d.pk (d.table c).2 x) | .named _ x => pure (through k.base d.pk 0 x)
variable (s k last t) in
abbrev host₀ := atopHost (k.K.at t) k.nb (through k.base) (OneWorld.digests (settled k t) (Plan.Φ s k last t))
  (OneWorld.seen (settled k t) (Plan.Φ s k last t)) 0 (ora₀ s k last t)
variable (s k last t) in
abbrev host₁ := atopHost (k.K.at t) k.nb (through k.base) (closed (code s k last))
  (seen s k last) 0 (ora₁ s k last)
theorem linked_old (x z) : (OneWorld.linked (settled k t) (Plan.Φ s k last t)).host x z = host₀ s k last t x z := by
  refine (congrFun₂ (atop_host ..) x z).trans (congrArg₂ (fun n o => atopHost _ n _ _ _ 0 o x z) (Nat.one_mul _) ?_)
  funext d y
  cases y <;> rfl
theorem of_linked {g x z a} (w : Walk g ((OneWorld.linked (settled k t) (Plan.Φ s k last t)).host x z) a) : Walk g (host₀ s k last t x z) a :=
  (congrArg (Walk g · a) (linked_old x z)).mp w
theorem linked_new (hΩ : Tabled Ω) (ok : k.Ok) {x z a} (f : Fits x) (w : Walk (high Ω) (host₁ s k last t x z) a) :
    Walk (high Ω) ((linked s k last).host (.inl x) z) a := by
  refine (congrArg (Walk _ · a) (if_pos f)).mpr ((walk_run hΩ (noDraw_met ok.2.1 x)).bind ?_)
  refine (congrArg (Walk _ · a) ((congrFun₂ (atop_host ..) x z).trans ?_)).mpr w
  unfold host₁ atopHost
  rw [layer_met ok.2.2.2]
  congr 3
  funext d y
  cases y <;> rfl
theorem oras (hΩ : Tabled Ω) (ok : k.Ok) (d y a) (w : Walk (Path.under Ω) (ora₀ s k last t d y) a) : Walk (high Ω) (ora₁ s k last d y) a := by
  cases y <;> cases w
  exacts [walk_run hΩ (ok.2.1.2.2 _ _), .ret _, .ret _]
def Beside (z : (old s k last t).σ) (z' : (game s k last).σ) : Prop :=
  z'.1 = z.1 ∧ Level (B := OneWorld.net (settled k t) (Plan.Φ s k last t)) (B' := net s k last)
    (Λ := OneWorld.digests (settled k t) (Plan.Φ s k last t)) (Λ' := closed (code s k last)) id
    (Equal (Unwritten s k last)) z.2 z'.2
variable (ρ) in
def Fine (z : (old s k last t).σ) : Prop := (∀ y ∈ z.1.2, y.1 = ρ) ∧ Follow.Even.Quiet (G.on ρ) z.2.2.2.2.1
theorem fits_cut (few : #(G.on ρ) ≤ 255) (x e) : Fits (B := net s k last) (N := k.N) (.go x (Path.cut (G.on ρ) e)) :=
  ⟨(card_le_card fun i hi => by_contra fun n => by simp [Path.cut, n] at hi).trans few,
    (card_le_card fun i hi => by_contra fun n => by simp [Path.cut, n] at hi).trans few⟩
variable {z z₁ : (old s k last t).σ} {z' : (game s k last).σ}

theorem go_step (hΩ : Tabled Ω) (ok : k.Ok) (few : #(G.on ρ) ≤ 255) {l y e r}
    (w : Walk Ω ((old s k last t).host (.act (.go (l, y) e)) z) (r, z₁)) (f : Fine ρ z) (b : Beside z z') :
    ∃ r' z₁', Walk (raised Ω) ((game s k last).host (.inl (.act (.go (l, some (turn y)) (Path.cut (G.on ρ) e)))) z') (r', z₁') ∧
      r = r'.map (fun a => ((a.1.1, a.1.2.1), a.2)) ∧ Beside z₁ z₁' := by
  obtain ⟨u, z⟩ := z
  obtain ⟨u', z'⟩ := z'
  obtain ⟨rfl, b⟩ : u' = u ∧ _ := b
  have pass (hy : ∀ j c name, y = .start j c name → c.old ∪ c.new ⊆ G.on ρ)
      (e₀ : (OneWorld.taking (β := α) (settled k t) (Plan.Φ s k last t)).host (.act (.go (l, y) e)) u' =
        (·, u') <$> Common.call (Sum.inl (Up.go (B := OneWorld.net (settled k t) (Plan.Φ s k last t)) (l, y) e)))
      (e₁ : (registering (β := α) s k last).host (.inl (.act (.go (l, some (turn y)) (Path.cut (G.on ρ) e)))) u' =
        (·, u') <$> Common.call (Sum.inl (Sum.inl (Up.go (B := net s k last) (l, some (turn y)) (Path.cut (G.on ρ) e))))) :
      ∃ r' z₁', Walk (raised Ω) ((game s k last).host (.inl (.act (.go (l, some (turn y)) (Path.cut (G.on ρ) e)))) (u', z'))
        (r', z₁') ∧ r = r'.map (fun a => ((a.1.1, a.1.2.1), a.2)) ∧ Beside z₁ z₁' := by
    obtain ⟨⟨r, z₂⟩, w', e₂⟩ := (comp_call e₀).1 w
    cases e₂
    replace w := of_linked w'
    have C := carries_same (Y := ProtocolLayer.telling G) (keep := false) (A := k.A) (nb := k.nb) (route := (family s k last).route) (Ω := Path.under Ω)
      (Ω' := high Ω) (S := (family s k last).S) (Λ := (family s k last).Λ) kept (fun c z r hc w => walk_code hΩ (fun _ e => hc _ e) w) l y hy
    obtain ⟨r', z₂', p, e₃, b'⟩ := go_both (oras hΩ ok) C (fun _ => rfl) (e' := Path.cut (G.on ρ) e)
      (fun a ha => ⟨fun i hi => ⟨if_pos (ha hi.2.1), if_pos (ha hi.2.1)⟩, rfl, rfl, rfl⟩) w b f.2
    exact ⟨r', (u', z₂'), (comp_call e₁).2 ⟨_, linked_new hΩ ok (fits_cut few ..) (turn_up y ▸ p), rfl⟩, e₃, rfl, b'⟩
  cases y with
  | start j c name =>
    by_cases h : Committees.Listed u'.2 c name.2.2 e.pk
    · exact pass (fun _ _ _ q => by cases q; exact listed_on f.1 h) (if_pos h)
        (congrArg (Prog.via _) (if_pos ((listed_cut f.1).2 h)))
    · cases (comp_pure (if_neg h)).1 w
      exact ⟨none, (u', z'), (comp_pure (congrArg (Prog.via _) (if_neg (mt (listed_cut f.1).1 h)))).2 rfl, rfl, rfl, b⟩
  | _ => exact pass nofun rfl rfl
theorem store_step (hΩ : Tabled Ω) (ok : k.Ok) {β : Type} {p p'} (h : Carry.Both p p') {d m v a m₁ v₁} {y y₁ : (OneWorld.digests (settled k t) (Plan.Φ s k last t)).σ}
    {y'} (w : Walk.Under (β := β) (Path.under Ω) (Pairwise.OnHosts.inner (through k.base) _ (OneWorld.seen (settled k t) (Plan.Φ s k last t)) 0 (ora₀ s k last t) d)
      (ofCoins p) (m, y, v) a (m₁, y₁, v₁)) (l : Equal (Unwritten s k last) y y') :
    Walk.Under (high Ω) (Pairwise.OnHosts.inner (through k.base) (closed (code s k last)) (seen s k last) 0
      (ora₁ s k last) d) (ofCoins p') (m, y', v) a (m, y', v₁) ∧ m₁ = m ∧ y₁ = y :=
  store_runs (B := OneWorld.net (settled k t) (Plan.Φ s k last t)) (B' := net s k last) (Λ := OneWorld.digests (settled k t) (Plan.Φ s k last t))
    (Λ' := closed (code s k last)) (Ω := Path.under Ω) (Ω' := high Ω) (μ := id)
    (L := Equal (Unwritten s k last)) (S := OneWorld.seen (settled k t) (Plan.Φ s k last t)) (S' := seen s k last) (s₁ := (m₁, y₁, v₁))
    (oras hΩ ok) h (fun m _ _ l => reads_same kept (lowest Ω) l m) w l
theorem take_step (hΩ : Tabled Ω) (ok : k.Ok) {c r} (w : Walk Ω ((old s k last t).host (.take c) z) (r, z₁)) (b : Beside z z') :
    ∃ z₁', Walk (raised Ω) ((game s k last).host (.inl (.take c)) z') (r, z₁') ∧ Beside z₁ z₁' := by
  obtain ⟨u, d, n, m, y, v⟩ := z
  obtain ⟨u', z'⟩ := z'
  obtain ⟨rfl, y', rfl, l⟩ : u' = u ∧ _ := b
  rcases e : (readCommittee k.width c).filter (Fit <| ·.shape u'.1) with _ | ro
  · have e₁ : (registering (β := α) s k last).host (.inl (.take c)) u' = pure (none, u') := by
      simp only [registering, Register.registering, e]; rfl
    have e₀ : (OneWorld.taking (β := α) (settled k t) (Plan.Φ s k last t)).host (.take c) u' = pure (none, u') := by
      simp only [OneWorld.taking, e]; rfl
    cases (comp_pure e₀).1 w
    exact ⟨_, (comp_pure e₁).2 rfl, rfl, y', rfl, l⟩
  let no := k.number (k.index c) (ro.shape u'.1)
  let h (j : Box.Party G) := if j ∈ G.on no \ G.C then (List.finRange k.N.count).find? (u'.1 · = ro.keys.getD (G.point j - 1) []) else none
  obtain ⟨⟨r, z₂⟩, w', e₂⟩ := (comp_call (y := .seat h) (f := fun _ => (some no, u'.1, (no, ro.keys) :: u'.2))
    (by simp only [OneWorld.taking, e]; rfl)).1 w
  cases e₂
  replace w := of_linked w'
  replace w := walk_map.1 w
  obtain ⟨⟨a, m₁, y₁, v₁⟩, w, e₂⟩ := w
  cases e₂
  obtain ⟨p, rfl, rfl⟩ := store_step hΩ ok (p' := Pairwise.OnHosts.layer (k.K.at t) k.nb true d.pk
    (d.table · |>.1) (.seat h) n) (.svc _ fun _ => .ret _) w l
  have e₁ : (registering (β := α) s k last).host (.inl (.take c)) u' = (fun _ => (some no, u'.1, (no, ro.keys) :: u'.2)) <$>
      Common.call (Sum.inl (Sum.inl (Up.seat h))) := by simp only [registering, Register.registering, e]; rfl
  exact ⟨_, (comp_call e₁).2 ⟨_, linked_new hΩ ok trivial (Walk.map _ p), rfl⟩, rfl, y', rfl, l⟩
theorem first_step (hΩ : Tabled Ω) (ok : k.Ok) {i} (w : Walk Ω ((old s k last t).first ()) (i, z)) :
    ∃ i' z', Walk (raised Ω) ((game s k last).first ()) (i', z') ∧ Beside z z' := by
  obtain ⟨a, w₁, w₂⟩ := Walk.split (p := Common.right ((OneWorld.linked (settled k t) (Plan.Φ s k last t)).first ())) w
  cases w₂
  obtain ⟨d, w₂, w₃⟩ := Walk.split (p := Pairwise.OnHosts.hosts (k.K.at t)) (walk_right.1 w₁)
  cases w₃
  obtain ⟨c, -, rfl⟩ := walk_map.1 w₂
  let d := Drawn.of (k.K.at t) c.1 c.2
  have made : Walk (high Ω) (KemCode.hosts k.K (KemCode.read (KemCode.cell (T := Kinds G) (R' := Nothing)
      (code s k last)))) d := (Walk.unif c).bind ((congrArg (Walk _ _) (eval_made id c.1 c.2)).mp
    (walk_run hΩ (noDraw_made ok.2.1 id c.1 c.2)))
  have p : Walk (high Ω) ((linked s k last).first ()) (((d.pk, ()), d.pk), d, .init, d.pk,
    (d.pk, ⟨[], ∅, fun x => ((.empty, fun _ => []), (family s k last).Λ.init x)⟩), .empty) := made.bind (.ret _)
  exact ⟨_, _, (walk_right.2 p).bind (.ret _), rfl, _, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
theorem Beside.plainly (b : Beside z z') : Path.plainly t z' = z := by
  obtain ⟨u, d, n, m, ⟨p, born, lines⟩, v⟩ := z
  obtain ⟨u', z'⟩ := z'
  obtain ⟨rfl, ⟨p', born', ended', lines'⟩, rfl, rfl, rfl, rfl, l⟩ : u' = u ∧ _ := b
  obtain rfl : lines = fun x => ((lines' x).1.1, (lines' x).2) := funext fun x => Prod.ext (l x).1.symm (l x).2.1
  rfl
theorem Beside.clean (b : Beside z z') (h : Lines.Wit.Clean z) : Unflagged z' := by
  obtain rfl := b.plainly
  exact h
theorem fine_back {x r} (w : Walk Ω ((old s k last t).host x z) (r, z₁)) (f : Fine ρ z₁) : Fine ρ z := by
  obtain ⟨u, z⟩ := z
  have call {y g} (e : (OneWorld.taking (β := α) (settled k t) (Plan.Φ s k last t)).host x u = g <$> Common.call (Sum.inl y))
      (hg : ∀ a, u.2 ⊆ (g a).2.2) : Fine ρ (u, z) := by
    obtain ⟨⟨r, z₂⟩, w', e₂⟩ := (comp_call e).1 w
    cases e₂
    replace w := of_linked w'
    exact ⟨fun y hy => f.1 y (hg r hy), Carry.back (P := Follow.Even.Quiet (G.on ρ))
      (fun _ _ _ _ w q => Follow.Even.host_back w q) (fun _ _ _ _ _ _ => Follow.Even.refit_back) w f.2⟩
  have stay {a} (e : (OneWorld.taking (β := α) (settled k t) (Plan.Φ s k last t)).host x u = pure (a, u)) : Fine ρ (u, z) := by
    cases (comp_pure e).1 w; exact f
  rcases x with c | ⟨⟨l, y⟩, e⟩ | _ | _ | _ | _ | _
  · rcases e : (readCommittee k.width c).filter (Fit <| ·.shape u.1) with _ | ro
    · exact stay (by simp only [OneWorld.taking, e]; rfl)
    · exact call (by simp only [OneWorld.taking, e]; rfl) fun _ => List.subset_cons_self _ _
  · cases y with
    | start j c name =>
      by_cases h : Committees.Listed u.2 c name.2.2 e.pk
      exacts [call (if_pos h) fun _ => List.Subset.refl _, stay (if_neg h)]
    | _ => exact call rfl fun _ => List.Subset.refl _
  all_goals first | exact stay rfl | exact call rfl fun _ => List.Subset.refl _
end MoulinUnaided.Whole.Real.Path
