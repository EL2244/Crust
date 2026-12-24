import Ml87.Glaze.Moulin.Proof.Engine.FormEnds
import Ml87.Glaze.Moulin.Proof.Engine.RedrawLogRun
import Ml87.Glaze.Groups.Proof.Engine.Act
-- A copy of `Ml87.Glaze.Joined.Proof.Engine.Stands` for keys on small groups.
/-! # Where a run stands in its program -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Function Classical Shared.Circuit
open Moulin (Fp)
open Moulin.Engine (Setup Mode World Crs Halt Next PartyProg Steps Heard Results Task Got Sent Var Cell Quiet next_bind next_quiet next_guard_bind fly_bind_run run_lift_bind)
open Moulin.Engine.Hiding (ends_bind ends_true ends_pure ends_iff)
open Moulin.Engine.Redraw (runAfter)
variable {G : Setup} {α β : Type}
abbrev Tip {Q α : Type} {R : Q → Type} (p : Coin.Prog Q R α) (a : α) := Shared.Circuit.Leaf p a
abbrev Ended (G : Setup) := Moulin.Engine.Kept G
/-- What is left of a program, what it heard last and what it opened. -/
abbrev Place (G : Setup) := Moulin.Engine.Rounds G (Option Results) × Heard G × List (Form × Fp)
def Place.hear (y : Place G) (x : List Fp) : Place G := match y.1 with
  | .done _ => y | .step _ _ v k => (k ⟨y.2.1.g, y.2.1.y, x⟩, ⟨y.2.1.g, y.2.1.y, x⟩, y.2.2 ++ v.zip x)
/-- The end holds the shares `σ` with the cells and the outputs of the program. -/
def Final (σ : Var → Fp) (cells : Fin 192 → Cell → Fp) (y : Place G) (κ : Ended G) : Prop :=
  κ.σ = σ ∧ κ.cells = cells ∧ κ.seen = y.2.2 ∧ ∃ out, y.1 = .done (some out) ∧ κ.out = some out
variable (t : Task G) (j : Moulin.Engine.Party G) (σ : Var → Fp) (cells : Fin 192 → Cell → Fp)
/-- The code `P` runs the rest of the program on `σ`. -/
def Poised (y : Place G) (P : PartyProg G (Option (Ended G))) : Prop := y.1.Lists false ∧ ∃ (D : Moulin.Engine.Scene G) (given : _) (K : _ → Steps G (Ended G)), D.t = t ∧
  (∀ h seen, K (none, h, seen) = Alternative.failure) ∧ (∀ out h seen, Moulin.Engine.Hiding.Ends (Final σ cells (.done (some out), h, seen)) (K (some out, h, seen)).run) ∧
  P = (D.shows j σ given y.1 y.2.1 y.2.2 >>= K).run
/-- The share of party `j`. -/
def portion (f : Form) : Fp := f.on σ + if ∀ i ∈ t.old, j ≤ i then f.2 else 0
variable {t j σ cells} {y : Place G} {P : PartyProg G (Option (Ended G))}
theorem run_guard (c : Prop) [Decidable c] (f : Unit → Steps G α) : (guard c >>= f).run = if c then (f ()).run else .ret none := by
  unfold guard; split <;> rfl
theorem Poised.step (h : Poised t j σ cells y P) {a b v k} (e : y.1 = .step a b v k) : ∃ m f, P = .ask (.send m) f ∧ m.echo = none ∧ m.body.vals = v.map (portion t j σ) ∧
    ∀ r, (v.length ≤ r.body.vals.length → Poised t j σ cells (y.hear r.body.vals) (f r)) ∧ (¬ v.length ≤ r.body.vals.length → f r = .ret none) := by
  obtain ⟨p, hd, seen⟩ := y
  obtain rfl : p = _ := e
  obtain ⟨⟨rfl, rfl, l⟩, D, given, K, rfl, k0, k1, rfl⟩ := h
  simp only [Moulin.Engine.Scene.shows, LawfulMonad.bind_assoc]
  erw [run_lift_bind]
  refine ⟨_, _, rfl, rfl, rfl, fun r => ⟨fun c => ⟨l _, D, given, K, rfl, k0, k1, ?_⟩, fun c => ?_⟩⟩
  · exact (run_guard ..).trans (if_pos ⟨c, fun q => nomatch q.1⟩)
  · exact (run_guard ..).trans (if_neg fun q => c q.1)
theorem Poised.done (h : Poised t j σ cells y P) {o} (e : y.1 = .done o) : ∀ κ, Tip P (some κ) → Final σ cells y κ := by
  obtain ⟨p, hd, seen⟩ := y
  obtain rfl : p = _ := e
  obtain ⟨-, D, given, K, -, k0, k1, rfl⟩ := h
  simp only [Moulin.Engine.Scene.shows, LawfulMonad.pure_bind]
  cases o with
  | none => rw [k0]; exact fun κ l => nomatch leaf_pure.1 l
  | some out => exact ends_iff.1 (k1 out hd seen)
theorem Poised.none (h : Poised t j σ cells y P) (e : y.1 = .done none) : P = .ret none := by
  obtain ⟨p, hd, seen⟩ := y
  obtain rfl : p = _ := e
  obtain ⟨-, D, given, K, -, k0, -, rfl⟩ := h
  simp only [Moulin.Engine.Scene.shows, LawfulMonad.pure_bind, k0]; rfl
theorem leaf_next {p : PartyProg G α} {z} (h : Next p z) : z.elim (Tip p) fun q => ∀ r a, Tip (q.2 r) a → Tip p a := by
  induction h with
  | ret a => exact .ret a
  | @coin n k z i _ ih => cases z; exacts [.coin i ih, fun r a l => .coin i (ih r a l)]
  | @draw l k z x _ ih => cases z; exacts [.ask x ih, fun r a l => .ask x (ih r a l)]
  | fly m k => exact fun r a l => .ask r l

/-! ## The rounds before the program -/
/-- The code fails, or sends a message that waits for no dealing and goes on as `Q` says. -/
def Then (P : PartyProg G (Option α)) (Q : (Got G → PartyProg G (Option α)) → Prop) : Prop :=
  ∀ z, Next P z → z = .inl none ∨ ∃ m k, z = .inr (m, k) ∧ m.echo ≠ some .four ∧ Q k
section
variable {Q : (Got G → PartyProg G (Option β)) → Prop}
theorem Then.lift {q : PartyProg G α} (hq : Quiet q) {f : α → Steps G β} (hf : ∀ a, Then (f a).run Q) : Then (OptionT.lift q >>= f).run Q := fun z h => by
  rw [run_lift_bind] at h
  rcases next_bind.1 h with ⟨a, -, h⟩ | ⟨m, k, hm, -⟩
  · exact hf a z h
  · obtain ⟨a, ha⟩ := next_quiet hq hm; cases ha
theorem Then.guard {c : Prop} [Decidable c] {f : Unit → Steps G β} (hf : Then (f ()).run Q) : Then (guard c >>= f).run Q := fun z h =>
  (next_guard_bind h).elim (fun h => .inl h.2) fun h => hf z h.2
theorem Then.fly {D : Moulin.Engine.Scene G} {n m} {f : Got G × Moulin.Engine.Scene G → Steps G β} (hm : m.echo ≠ some .four)
    (hf : Q fun r => (_root_.guard (Moulin.Engine.Replied j n m r) >>= fun _ => f (r, D.took n r)).run) : Then (D.exchange j n m >>= f).run Q := fun z h => by
  rw [fly_bind_run] at h
  cases h
  exact .inr ⟨_, _, rfl, hm, by simpa only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind] using hf⟩
end
variable (L : Moulin.Engine.Layout G) (fresh : Spot → Fp) (t j)
/-- The place at the start of the program. -/
def outset (cells : Fin 192 → Cell → Fp) (g : Moulin.Engine.Coin) : Place G := (L.run cells g, ⟨g, 0, []⟩, [])
/-- The code fails or starts the program. -/
def Begin (r : Got G) (P : PartyProg G (Option (Ended G))) : Prop := P = .ret none ∨ ∃ σ, (∀ v, σ (.inl v) = fresh v) ∧ Poised t j σ r.body.cells (outset L r.body.cells r.g) P
/-- After `n + 1` more replies the program starts. -/
def Before : ℕ → (Got G → PartyProg G (Option (Ended G))) → Prop
  | 0, k => ∀ r, Begin t j L fresh r (k r)
  | n + 1, k => ∀ r, Then (k r) (Before n)
variable {t j L fresh}
theorem Begin.guard {r c} [Decidable c] {f : Unit → Steps G (Ended G)} (h : Begin t j L fresh r (f ()).run) : Begin t j L fresh r (guard c >>= f).run := by
  rw [run_guard]; split; exacts [h, .inl rfl]
attribute [local irreducible] Moulin.Engine.Hiding.Ends in
theorem Begin.middle {r} {D : Moulin.Engine.Scene G} (ht : D.t = t) (hL : D.L = L) (hl : (L.run r.body.cells r.g).Lists false) {σ given lo} (hσ : ∀ v, σ (.inl v) = fresh v)
    {f : _ → Steps G (Ended G)} (hf : ∀ z, Moulin.Engine.Hiding.Ends (· = z.1) (f z).run) : Begin t j L fresh r (D.middle j σ given lo r >>= f).run := by
  subst hL
  unfold Moulin.Engine.Scene.middle
  rw [LawfulMonad.bind_assoc]
  refine .inr ⟨σ, hσ, hl, D, given, _, ht, fun _ _ => rfl, fun out h seen => ?_, rfl⟩
  refine ends_bind (mid := fun z => Final σ r.body.cells (.done (some out), h, seen) z.1) ?_ fun z hz => ends_iff.2 fun κ l => ends_iff.1 (hf z) κ l ▸ hz
  exact ends_bind (ends_true _) fun _ _ => ends_bind (ends_true _) fun _ _ => ends_pure ⟨rfl, rfl, rfl, out, rfl, rfl⟩
attribute [local irreducible] Moulin.Engine.family Moulin.Engine.elt Moulin.Engine.Hiding.Ends in
theorem ends_back {F : Moulin.Engine.Front G} {κ x m mw me c} (e : F.kept = κ) : Moulin.Engine.Hiding.Ends (· = κ) (F.back j x m mw me c).run := by
  subst e
  unfold Moulin.Engine.Front.back
  iterate 8 refine ends_bind (ends_true _) fun _ _ => ?_
  exact ends_pure rfl
theorem elim_twice {ι κ : Type} (f : ι → α) (g g' : κ → α) (v : ι) : Sum.elim (Sum.elim f g ∘ Sum.inl) g' (.inl v) = f v := rfl
attribute [local irreducible] Moulin.Engine.family Moulin.Engine.elt Moulin.Engine.Hiding.Ends Begin in
theorem then_party (D : Moulin.Engine.Scene G) (hf : D.L.Fits D.t) (ht : D.t.to = none) (x) :
    Then (D.party j x).run (Before D.t j D.L (fun v => Moulin.Engine.cell (D.phase x v.1) v.2) 2) := by
  unfold Moulin.Engine.Scene.party Moulin.Engine.Scene.front Moulin.Engine.Scene.products Moulin.Engine.toss
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine .fly (by simp) fun r1 => .guard <| .lift (.family fun _ => .family fun _ => .elt _ (.draw _)) fun ga => .lift (.unif _) fun c => .fly (by simp) fun r2 =>
    .guard <| .guard <| .lift (.unif _) fun u => .lift (.family fun _ => .elt _ (.draw _)) fun pm => .guard <| .fly (by simp [Moulin.Engine.Scene.took, ht]) fun r3 =>
    Begin.guard <| Begin.guard <| Begin.middle (by rfl) (by rfl) (by simpa only [ht, Option.isSome_none] using hf.lists r3.body.cells r3.g)
      (fun v => elim_twice _ _ _ v) fun z => ends_bind (ends_true _) fun _ _ => ends_back rfl

/-! ## Runs -/
variable (ρ : Moulin.Engine.Rules G) (s : Crs G)
abbrev Lane (G : Setup) := Moulin.Engine.Run G
def cellsOf (d : Moulin.Engine.Digest G) : Fin 192 → Cell → Fp := d.2.reverse[2]?.elim 0 (·.body.cells)
def heardIn (d : Moulin.Engine.Digest G) : List (List Fp) := (d.2.reverse.drop 3).map (·.body.vals)
/-- The place in the program that a digest gives. -/
def placeIn (d : Moulin.Engine.Digest G) : Place G := (heardIn d).foldl Place.hear (outset (ρ.lay d.1) (cellsOf d) 0)
def freshOf (a : Lane G) (v : Spot) : Fp := Moulin.Engine.cell ((Moulin.Engine.scene ρ s a.dg.1).phase a.x v.1) v.2
/-- What the waiting code and the end of a run say of the shares `σ`, at the place `y`. -/
structure Holding (σ : Var → Fp) (cells : Fin 192 → Cell → Fp) (y : Place G) (a : Lane G) : Prop where
  wait : ∀ e k, a.wait = some (e, k) → (e = none ∧ (∀ o, y.1 ≠ .done o) ∧ ∃ m, Poised a.dg.1 a.party σ cells y (.ask (.send m) fun r => (k r).run)) ∨
    (∃ out, y.1 = .done (some out)) ∧ ∀ r κ, Tip (k r).run (some κ) → Final σ cells y κ
  kept : ∀ κ ∈ a.kept, Final σ cells y κ
/-- The run is past the third reply, on the shares `σ`. -/
structure Stands (σ : Var → Fp) (a : Lane G) : Prop extends Holding σ (cellsOf a.dg) (placeIn ρ a.dg) a where
  (long : 3 ≤ a.dg.2.length) (fresh : ∀ v, σ (.inl v) = freshOf ρ s a v)
structure Young (a : Lane G) : Prop where
  (short : a.dg.2.length ≤ 2) (kept : a.kept = none)
  wait : ∀ e k, a.wait = some (e, k) → e ≠ some .four ∧ Before a.dg.1 a.party (ρ.lay a.dg.1) (freshOf ρ s a) (2 - a.dg.2.length) fun r => (k r).run
variable {ρ s} {μ : Mode (bare G)} {a : Lane G} {z : Halt G (Option (Ended G))}
theorem runAfter_cases (μ : Mode (bare G)) (a : Lane G) (z) : (∀ e k, (runAfter μ a z).wait = some (e, k) → ∃ m f, z = .inr (m, f) ∧ e = m.echo ∧ (fun r => (k r).run) = f) ∧
    ∀ κ ∈ (runAfter μ a z).kept, κ ∈ a.kept ∨ z = .inl (some κ) := by
  rcases z with (_ | κ) | ⟨m, f⟩
  · exact ⟨nofun, fun _ h => .inl h⟩
  · simp only [runAfter]; split
    · exact ⟨nofun, fun _ h => .inl h⟩
    · exact ⟨nofun, fun _ h => .inr (by cases h; rfl)⟩
  · exact ⟨fun _ _ h => by cases h; exact ⟨_, _, rfl, rfl, rfl⟩, fun _ h => .inl h⟩
theorem arrive (hk : a.kept = none) (hz : Next P z) (h : Poised a.dg.1 a.party σ cells y P ∨ P = .ret none ∨
    (∃ out, y.1 = .done (some out)) ∧ ∀ κ, Tip P (some κ) → Final σ cells y κ) : Holding σ cells y (runAfter μ a z) := by
  obtain ⟨c1, c2⟩ := runAfter_cases μ a z
  obtain ⟨e1, e2, -⟩ := Moulin.Engine.Redraw.runAfter_same (μ := μ) a z
  have tail (h : (∃ out, y.1 = .done (some out)) ∧ ∀ κ, Tip P (some κ) → Final σ cells y κ) : Holding σ cells y (runAfter μ a z) := by
    refine ⟨fun e k hw => .inr ⟨h.1, fun r κ l => ?_⟩, fun κ hκ => ?_⟩
    · obtain ⟨m, f, rfl, -, rfl⟩ := c1 e k hw
      exact h.2 κ (leaf_next hz r _ l)
    · obtain q | rfl := c2 κ hκ
      · rw [hk] at q; cases q
      · exact h.2 κ (leaf_next hz)
  have dead (h : P = .ret none) : Holding σ cells y (runAfter μ a z) := by
    subst h; cases hz; exact ⟨nofun, fun κ (q : κ ∈ a.kept) => by rw [hk] at q; cases q⟩
  rcases h with h | h | h
  · rcases e : y.1 with (_ | out) | ⟨_, _, v, k⟩
    · exact dead (h.none e)
    · exact tail ⟨⟨out, e⟩, h.done e⟩
    · obtain ⟨m, f, rfl, em, -⟩ := h.step e
      cases hz
      refine ⟨fun e' k' hw => .inl ?_, fun κ (q : κ ∈ a.kept) => by rw [hk] at q; cases q⟩
      cases hw
      exact ⟨em, by rw [e]; nofun, m, h⟩
  · exact dead h
  · exact tail h
section
variable {d : Moulin.Engine.Digest G} {x : Moulin.Engine.Common G}
theorem cellsOf_cons (h : 3 ≤ d.2.length) : cellsOf (d.1, x :: d.2) = cellsOf d := by
  simp only [cellsOf, List.reverse_cons]; rw [List.getElem?_append_left (by rw [List.length_reverse]; omega)]
theorem heardIn_cons (h : 3 ≤ d.2.length) : heardIn (d.1, x :: d.2) = heardIn d ++ [x.body.vals] := by
  simp only [heardIn, List.reverse_cons]; rw [List.drop_append_of_le_length (by simpa using h), List.map_append]; rfl
theorem placeIn_cons (h : 3 ≤ d.2.length) : placeIn ρ (d.1, x :: d.2) = (placeIn ρ d).hear x.body.vals := by
  simp only [placeIn, cellsOf_cons h, heardIn_cons h, List.foldl_append, List.foldl_cons, List.foldl_nil]
theorem placeIn_third (h : d.2.length = 2) : cellsOf (d.1, x :: d.2) = x.body.cells ∧ placeIn ρ (d.1, x :: d.2) = outset (ρ.lay d.1) x.body.cells 0 := by
  have e : cellsOf (d.1, x :: d.2) = x.body.cells := by
    simp only [cellsOf, List.reverse_cons]; rw [List.getElem?_append_right (by simp [h])]; simp [h]
  refine ⟨e, ?_⟩
  rw [placeIn, e, heardIn, List.drop_eq_nil_of_le (by simp [h])]; rfl
end
variable {b : Lane G} {x : Moulin.Engine.Common G} {e k} {r : Got G}
/-- The run `b` is `a` with the reply `x` in its digest. -/
structure Took (a b : Lane G) (x : Moulin.Engine.Common G) : Prop where (party : b.party = a.party) (dg : b.dg = (a.dg.1, x :: a.dg.2)) (draws : b.x = a.x) (kept : b.kept = none)
theorem Took.same (h : Took a b x) : freshOf ρ s (runAfter μ b z) = freshOf ρ s a := by
  obtain ⟨-, e2, e3, -⟩ := Moulin.Engine.Redraw.runAfter_same (μ := μ) b z
  unfold freshOf; rw [e2, e3, h.dg, h.draws]
theorem Stands.reply (h : Stands ρ s σ a) (hw : a.wait = some (e, k)) (hb : Took a b x) (hr : r.body = x.body) (hz : Next (k r).run z) : Stands ρ s σ (runAfter μ b z) := by
  obtain ⟨-, e2, -⟩ := Moulin.Engine.Redraw.runAfter_same (μ := μ) b z
  refine ⟨?_, by rw [e2, hb.dg]; exact h.long.trans (Nat.le_succ _), by rw [hb.same]; exact h.fresh⟩
  rw [e2, hb.dg, cellsOf_cons h.long, placeIn_cons h.long, ← hr]
  refine arrive hb.kept hz ?_
  rw [hb.party, hb.dg]
  rcases h.wait e k hw with ⟨-, ne, m, p⟩ | ⟨⟨out, d⟩, l⟩
  · rcases c : (placeIn ρ a.dg).1 with o | ⟨_, _, v, f⟩
    · exact absurd c (ne o)
    obtain ⟨_, _, q, -, -, n⟩ := p.step c
    cases q
    by_cases l : v.length ≤ r.body.vals.length
    exacts [.inl ((n r).1 l), .inr (.inl ((n r).2 l))]
  · have : (placeIn ρ a.dg).hear r.body.vals = placeIn ρ a.dg := by unfold Place.hear; rw [d]
    rw [this]; exact .inr (.inr ⟨⟨out, d⟩, l r⟩)
theorem Young.reply (h : Young ρ s a) (hw : a.wait = some (e, k)) (hb : Took a b x) (hr : r.body = x.body) (hg : r.g = 0) (hz : Next (k r).run z) :
    Young ρ s (runAfter μ b z) ∨ ∃ σ, Stands ρ s σ (runAfter μ b z) := by
  obtain ⟨e1, e2, -⟩ := Moulin.Engine.Redraw.runAfter_same (μ := μ) b z
  obtain ⟨c1, c2⟩ := runAfter_cases μ b z
  have q := (h.wait e k hw).2
  rcases h.short.eq_or_lt with l | l
  · rw [l] at q
    obtain ⟨c, p⟩ := placeIn_third (ρ := ρ) (x := x) l
    have long : 3 ≤ (runAfter μ b z).dg.2.length := by rw [e2, hb.dg]; simp [l]
    rcases q r with q | ⟨σ, f, q⟩
    · exact .inr ⟨Sum.elim (freshOf ρ s a) 0, arrive hb.kept hz (.inr (.inl q)), long, by rw [hb.same]; exact fun v => Sum.elim_inl _ _ v⟩
    · refine .inr ⟨σ, ?_, long, by rw [hb.same]; exact f⟩
      rw [e2, hb.dg, c, p]
      exact arrive hb.kept hz (.inl (by rw [hb.party, hb.dg, ← hr, ← hg]; exact q))
  · rw [show 2 - a.dg.2.length = 2 - (a.dg.2.length + 1) + 1 by omega] at q
    have n := q r z hz
    refine .inl ⟨by rw [e2, hb.dg]; exact l, ?_, fun e' k' hw' => ?_⟩
    · cases c : (runAfter μ b z).kept with
      | none => rfl
      | some κ =>
        obtain u | rfl := c2 κ c
        · rw [hb.kept] at u; cases u
        · obtain u | ⟨_, _, u, -⟩ := n <;> cases u
    · obtain ⟨m, f, rfl, rfl, u⟩ := c1 e' k' hw'
      obtain u' | ⟨_, _, u', n⟩ := n <;> cases u'
      rw [hb.same, e1, e2, hb.dg, hb.party, u]
      exact n
theorem young_start {t : Task G} {j x} (hf : (ρ.lay t).Fits t) (ht : t.to = none) (hz : Next ((Moulin.Engine.scene ρ s t).party j x).run z) :
    Young ρ s (runAfter μ (.fresh j t x) z) := by
  obtain ⟨e1, e2, e3, -⟩ := Moulin.Engine.Redraw.runAfter_same (μ := μ) (.fresh j t x) z
  obtain ⟨c1, c2⟩ := runAfter_cases μ (.fresh j t x) z
  have n := then_party (Moulin.Engine.scene ρ s t) hf ht x z hz
  refine ⟨by rw [e2]; exact Nat.zero_le _, ?_, fun e' k' hw' => ?_⟩
  · cases c : (runAfter μ (.fresh j t x) z).kept with
    | none => rfl
    | some κ =>
      obtain u | rfl := c2 κ c
      · cases u
      · obtain u | ⟨_, _, u, -⟩ := n <;> cases u
  · obtain ⟨m, f, rfl, rfl, u⟩ := c1 e' k' hw'
    obtain u' | ⟨_, _, u', n⟩ := n <;> cases u'
    rw [u]; exact n
theorem Stands.drop (h : Stands ρ s σ a) : Stands ρ s σ { a with wait := none } := ⟨⟨nofun, h.kept⟩, h.long, h.fresh⟩
theorem Young.drop (h : Young ρ s a) : Young ρ s { a with wait := none } := ⟨h.short, h.kept, nofun⟩

end Glaze.Game.Joined.OnEngine
