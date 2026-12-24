import Graupel.Proof.Resharing.BookStep
import Graupel.Proof.Resharing.KeepAlg
open Graupel.Proof Graupel.Proof.Two.Weights
/-! # Graupel across resharing: what the runs of new parties have added, weighed, listed and stored -/
noncomputable section
namespace Graupel.Reshare.Keep
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.Out Graupel.Reshare.Runs
open Graupel.Proof.Two.Weights (Drawn decode eps)
open Graupel.Proof.Weights (Entries)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {α : Type}

/-! ## Steps -/
/-- The points and the tags that come to a new party. -/
abbrev Dealing := ByParty Point × (Number → Option Key)
/-- The step is round 4 of a new party, and its test of form passes. -/
def Adds (c : Core E L) (r : ℕ) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) (a : Role L × Digest × Dealing) : Prop :=
  c.runs r = .joined a.1 a.2.1 ∧ x = .inr (.inr (.points a.2.2.1 a.2.2.2)) ∧ 128 ≤ a.1.me.val ∧
    On (fun j => j ∈ a.1.q.signers ∧ ¬ a.1.me.party ∈ low (L.t a.1.q.new)) a.2.2.1
/-- The step is round 5, and its tests pass. -/
def Weighs (c : Core E L) (r : ℕ) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) (o : Role L) (d : Digest) (p : Point)
    (z : ByParty Digest) : Prop :=
  ∃ b, c.runs r = .added o d p b ∧ x = .inr (.inr (.bytes z)) ∧ On (·.val < L.n o.q.new) z ∧ z o.me.party = some b
variable (F) in
/-- How a step changes the stage of its run and the stored share. -/
structure Moves (c : Core E L) (r : ℕ) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) (c' : Core E L) (l : Trace E L) : Prop where
  joined : ∀ o d, c'.runs r = .joined o d → c.runs r = .joined o d ∨ ∃ tid n, c.runs r = .greeted o tid n
  added : ∀ o d p b, c'.runs r = .added o d p b → c.runs r = .added o d p b ∨ ∃ a, Adds c r x a
  weighed : ∀ o d v p w, c'.runs r = .weighed o d v p w → c.runs r = .weighed o d v p w ∨ ∃ o d p z, Weighs c r x o d p z
  listed : ∀ o d v y u, c'.runs r = .listed o d v y u → c.runs r = .listed o d v y u ∨
    ∃ p w, c.runs r = .weighed o d v p w ∧ y = p.1 ∧ u = listOf c.table w p
  held : c'.held.map (·.secrets) = c.held.map (·.secrets) ∨ c.held = none ∧ ∃ o d v y u ls h, c.runs r = .listed o d v y u ∧
    ls o.me.party = some u ∧ Passes (L.t o.q.new) (L.n o.q.new) (fun k => (ls k).getD 0) ∧ Listed F l (.handle v ls) h ∧
    ∀ st ∈ c'.held, Listed F l (.group c.table.toPublished (L.t o.q.new) (L.n o.q.new) h) st.secrets.handle ∧ st.secrets.share = y
variable {s : Seat L} {a : Now E L kem.CT} {c : Core E L} {r : ℕ}
theorem paths_all (p : Steps E L kem.CT α) : Paths F C s p a fun _ b => Grown a.trace b.trace := by
  suffices ∀ b, Grown a.trace b.trace → Paths F C s p b fun _ b => Grown a.trace b.trace from this a (.refl _)
  induction p with
  | ret => exact fun _ => id
  | draw _ _ ih => exact fun b g y _ => ih y b g
  | ask x _ ih =>
    refine fun b g y b' e => ih y b' ?_
    have step : Grown b.trace b'.trace := by
      rcases x with z | x | x
      · exact e ▸ .refl _
      · rw [e.2]; cases x
        exacts [⟨List.subset_cons_self .., List.suffix_refl _⟩, ⟨List.Subset.refl _, List.suffix_cons ..⟩]
      · rw [e.1]
        rcases x with _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ | _ | _ | _ <;>
          first | exact .refl _ | exact ⟨List.Subset.refl _, List.suffix_cons ..⟩
    exact ⟨List.Subset.trans g.1 step.1, g.2.trans step.2⟩
theorem paths_and {p : Steps E L kem.CT α} {P P'} (h : Paths F C s p a P) (h' : Paths F C s p a P') :
    Paths F C s p a fun y b => P y b ∧ P' y b := by
  induction p generalizing a with
  | ret => exact ⟨h, h'⟩
  | draw _ _ ih => exact fun y m => ih y (h y m) (h' y m)
  | ask _ _ ih => exact fun y b e => ih y (h y b e) (h' y b e)
theorem paths_then {β : Type} {p : Steps E L kem.CT α} {f : α → Steps E L kem.CT β} {Q} (h : ∀ y b, Paths F C s (f y) b Q) :
    Paths F C s (p >>= f) a Q := (paths_all p).bind fun y b _ => h y b
theorem moves_same {x l} {c' : Core E L} (runs : c'.runs r = c.runs r) (held : c'.held.map (·.secrets) = c.held.map (·.secrets)) :
    Moves F c r x c' l :=
  ⟨fun _ _ e => .inl (runs ▸ e), fun _ _ _ _ e => .inl (runs ▸ e), fun _ _ _ _ _ e => .inl (runs ▸ e),
    fun _ _ _ _ _ e => .inl (runs ▸ e), .inl held⟩
theorem run_put (y : Stage L) : (c.put r y).runs r = y := by simp [Core.put]
theorem moves_idle {x l} : Moves F c r x (c.put r .idle) l := by
  refine ⟨?_, ?_, ?_, ?_, .inl rfl⟩ <;> simp only [run_put] <;> exact nofun
theorem advance_moves (x : Msg kem.CT) : Paths F C s (advance c r x) a fun y b => Moves F c r (.inr (.inr x)) y.2 b.trace := by
  have put {y l} (h₁ : ∀ o d, y = .joined o d → ∃ tid n, c.runs r = .greeted o tid n)
      (h₂ : ∀ o d p b, y = .added o d p b → ∃ a, Adds c r (.inr (.inr x)) a)
      (h₃ : ∀ o d v p w, y = .weighed o d v p w → ∃ o d p z, Weighs c r (.inr (.inr x)) o d p z)
      (h₄ : ∀ o d v z u, y = .listed o d v z u → ∃ p w, c.runs r = .weighed o d v p w ∧ z = p.1 ∧ u = listOf c.table w p) :
      Moves F c r (.inr (.inr x)) (c.put r y) l :=
    ⟨fun _ _ e => .inr (h₁ _ _ (run_put y ▸ e)), fun _ _ _ _ e => .inr (h₂ _ _ _ _ (run_put y ▸ e)),
      fun _ _ _ _ _ e => .inr (h₃ _ _ _ _ _ (run_put y ▸ e)), fun _ _ _ _ _ e => .inr (h₄ _ _ _ _ _ (run_put y ▸ e)), .inl rfl⟩
  unfold advance
  dsimp only
  split
  case h_7 => exact moves_same rfl rfl
  all_goals rename_i e
  · exact paths_ite (fun _ => paths_then fun _ _ => paths_then fun _ _ => paths_then fun _ _ =>
      put (fun _ _ u => by cases u; exact ⟨_, _, e⟩) nofun nofun nofun) fun _ => moves_idle
  · exact paths_ite (fun _ => moves_idle) fun _ => paths_then fun _ _ => paths_ite
      (fun _ => paths_then fun _ _ => paths_then fun _ _ => paths_then fun _ _ => moves_idle) fun _ => moves_idle
  · exact paths_ite (fun u => paths_then fun _ _ => paths_ite (fun _ => paths_then fun _ _ => paths_then fun _ _ =>
      put nofun (fun _ _ _ _ _ => ⟨(_, _, _, _), e, rfl, u⟩) nofun nofun) fun _ => moves_idle) fun _ => moves_idle
  · exact paths_ite (fun u => paths_then fun _ _ => paths_then fun _ _ => paths_then fun _ _ =>
      put nofun nofun (fun _ _ _ _ _ _ => ⟨_, _, _, _, _, e, rfl, u⟩) nofun) fun _ => moves_idle
  · exact paths_then fun _ _ => paths_ite (fun _ => put nofun nofun nofun fun _ _ _ _ _ u => by cases u; exact ⟨_, _, e, rfl, rfl⟩)
      fun _ => moves_idle
  · refine paths_ite (fun u => (paths_hash _).bind fun h b hb => (paths_all _).bind fun _ b' g => (paths_hash _).bind fun n b'' hn =>
      (paths_all _).map fun _ z g' => ⟨?_, ?_, ?_, ?_, .inr ⟨Option.isNone_iff_eq_none.1 u.2.2.2, _, _, _, _, _, _, h, e, u.2.1, u.2.2.1,
        ⟨g'.2.subset ?_, hb.1⟩, fun st m => ?_⟩⟩) fun _ => moves_idle
    iterate 4 simp only [run_put]; exact nofun
    · rw [hn.2]; exact .tail _ (g.2.subset (by rw [hb.2]; exact .head _))
    · cases m; exact ⟨⟨g'.2.subset (by rw [hn.2]; exact .head _), hn.1⟩, rfl⟩
theorem step_moves (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) :
    Paths F C s (c.step r x) a fun y b => Moves F c r x y.2 b.trace := by
  have leaves {β : Type} {P : β → Prop} {p : Steps E L kem.CT β} (h : Leaves P p) : ∀ b, Paths F C s p b fun y _ => P y := by
    induction p with
    | ret => exact fun _ => h
    | draw _ _ ih => exact fun b y _ => ih y (h y) b
    | ask _ _ ih => exact fun _ y b _ => ih y (h y) b
  unfold Core.step
  dsimp only
  split
  · exact moves_same rfl rfl
  · cases e : c.held
    · exact moves_same rfl rfl
    · exact (leaves (Text.leaves_via (step_secrets ..) _) _).map fun _ _ u => moves_same rfl (by rw [e]; exact congrArg some u)
  · refine paths_ite (fun _ => ?_) fun _ => moves_same rfl rfl
    cases c.role _
    · exact moves_same rfl rfl
    refine Paths.map (P := fun (y : Reply kem.CT × Core E L) _ => ∃ o t n, y.2 = c.put r (.greeted o t n))
      (fun _ _ => ?_) fun y _ ⟨_, _, _, e⟩ => ?_
    · refine paths_then fun _ _ => paths_then fun _ _ => paths_then fun _ _ => paths_then fun _ _ => ?_
      exact ⟨_, _, _, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, .inl (by rw [Prod.map_snd, id, e]; rfl)⟩ <;> simp only [Prod.map_snd, id, e, run_put] <;> exact nofun
  · rename_i y e
    obtain rfl : x = .inr (.inr y) := by
      unfold action at e
      split at e <;> first | cases e; rfl | cases e | split at e <;> cases e | (dsimp only at e; split at e <;> cases e)
    exact (advance_moves y).map fun _ _ => id

/-! ## The box, and what the layer keeps -/
abbrev Cell := Digest × ByParty Digest
def box : Weights.Setup :=
  { Value := Two.Weights.Drawn, O := Cell, VO := fun _ => Two.Weights.Drawn, νO := fun _ => unif _, cap := 2 ^ 32, eps := eps }
def spread (l : Entries) : ByParty Digest := fun i => l.1[i.val]?
abbrev Points := Digest → Party → Option Point
variable (C) in
def honest (r : L.Place) : Finset Party := {i | i.val < L.n r ∧ (r, i) ∉ C}
variable (C) in
def Complete (r : L.Place) (p : Party → Option Point) : Prop := ∀ i ∈ honest C r, (p i).isSome
variable (C) in
def farAt (table : Table) (key : RQ) (r : L.Place) (p : Party → Option Point) : Set Two.Weights.Drawn :=
  {y | Far table key (L.t r) (L.n r) (honest C r) (fun i => (p i).getD 0) y}
/-- The added points and the bytes by run and party, the party whose bytes came last, and the state of the box. -/
structure Seen where
  (pts : Points) (byt : Digest → Party → Digest) (last : Digest → Option Party) (t : Weights.State box)
variable (F C) (G : Cell → Two.Weights.Drawn) (table : Table) (key : RQ) (P : Past L) (core : Seat L → Core E L) (l : Trace E L) (n : Seen)
def Aims (d : Digest) (ρ : L.Place) : Prop := ∃ s r o, P.joined s r = some (o, d) ∧ o.q.new = ρ
/-- The party of the role o added p in the run d, and it read the weights at the list x. -/
def Read (o : Role L) (d v : Digest) (p : Point) (x : ByParty Digest) : Prop :=
  Listed F l (.view d x) v ∧ n.pts d o.me.party = some p ∧ x o.me.party = some (n.byt d o.me.party) ∧
    (n.last d = some o.me.party → G (d, x) ∈ farAt C table key o.q.new (n.pts d) → n.t.won)
structure Mine : Prop where
  base : ∃ f : ZQ → RQ, Low (L.t 0) f ∧ f 0 = key ∧ ∀ j, (core (0, j)).held.map (·.secrets.share) = some (f (point j))
  rec' : ∀ d i p, n.pts d i = some p → ∃ s r o, P.joined s r = some (o, d) ∧ o.me = newNo i ∧ ∀ o' d', (core s).runs r ≠ .joined o' d'
  full : ∀ d ρ i, Aims P d ρ → (n.pts d i).isSome → Complete C ρ (n.pts d) → (n.last d).isSome
  fired : ∀ d m, n.last d = some m → ∃ ρ, Aims P d ρ ∧ m ∈ honest C ρ ∧ Complete C ρ (n.pts d) ∧
    ∀ e : Entries, e.1[m.val]? = some (n.byt d m) → farAt C table key ρ (n.pts d) ⊆ n.t.bad (d, e)
  used : n.t.used.Nodup ∧ ∀ d ∈ n.t.used, (n.last d).isSome
  added : ∀ s r o d p b, (core s).runs r = .added o d p b → n.pts d o.me.party = some p ∧ n.byt d o.me.party = b
  weighed : ∀ s r o d v p w, (core s).runs r = .weighed o d v p w → ∃ x, Read F C G table key l n o d v p x ∧ w = decode (G (d, x))
  listed : ∀ s r o d v y u, (core s).runs r = .listed o d v y u →
    ∃ x p, Read F C G table key l n o d v p x ∧ y = p.1 ∧ u = listOf table (decode (G (d, x))) p
  held : ∀ s ∉ C, s.1 ≠ 0 → ∀ st ∈ (core s).held, ∃ r o d v x p, ∃ ls : ByParty Values, ∃ h, P.joined s r = some (o, d) ∧ 128 ≤ o.me.val ∧
    Read F C G table key l n o d v p x ∧ ls o.me.party = some (listOf table (decode (G (d, x))) p) ∧
    Passes (L.t o.q.new) (L.n o.q.new) (fun k => (ls k).getD 0) ∧ Listed F l (.handle v ls) h ∧
    Listed F l (.group table.toPublished (L.t o.q.new) (L.n o.q.new) h) st.secrets.handle ∧ st.secrets.share = p.1
/-- What was seen stays, and a new last party had added nothing before. -/
structure Keeps (n n' : Seen) : Prop where
  pts : ∀ d i p, n.pts d i = some p → n'.pts d i = some p ∧ n'.byt d i = n.byt d i
  last : ∀ d m, n.last d = some m → n'.last d = some m ∧ n'.pts d = n.pts d
  new : ∀ d m, n'.last d = some m → n.last d = some m ∨ n.pts d m = none
  (won : n.t.won → n'.t.won) (bad : ∀ c, n.t.bad c ⊆ n'.t.bad c)
variable {F C G table key P core l n} {P' : Past L} {l' : Trace E L} {n' : Seen} {v v' : Vault L kem.CT} {Begun Begun' : Seat L → ℕ → Prop}
theorem Read.mono {o d w p x} (h : Read F C G table key l n o d w p x) (sub : l.runs ⊆ l'.runs) (k : Keeps n n') :
    Read F C G table key l' n' o d w p x :=
  ⟨h.1.mono sub, (k.pts _ _ _ h.2.1).1, (k.pts _ _ _ h.2.1).2 ▸ h.2.2.1, fun e far => (k.new _ _ e).elim
    (fun u => k.won (h.2.2.2 u ((k.last _ _ u).2 ▸ far))) fun u => absurd (u.symm.trans h.2.1) nofun⟩
theorem Aims.later {d ρ} (h : Aims P d ρ) (a : Later P P' v v') : Aims P' d ρ :=
  let ⟨s, r, o, j, e⟩ := h; ⟨s, r, o, (a.joined _ _ _ j).1, e⟩
theorem Aims.same (B : Book F C P core l v table Begun) (ap : Apart F l) {d ρ ρ'} (h : Aims P d ρ) (h' : Aims P d ρ') : ρ = ρ' :=
  let ⟨_, _, _, j, e⟩ := h; let ⟨_, _, _, j', e'⟩ := h'; e ▸ e' ▸ congrArg (·.new) (B.request ap j j')
/-- A step keeps the invariant, if its new points, weights and last parties are accounted for. -/
theorem Mine.carry (h : Mine F C G table key P core l n) (B : Book F C P core l v table Begun) {x c'}
    (B' : Book F C P' (update core s c') l' v' table Begun') (ap : Apart F l') (a : Later P P' v v') (sub : l.runs ⊆ l'.runs)
    (hs : s ∉ C) (runs : ∀ r' ≠ r, c'.runs r' = (core s).runs r') (m : Moves F (core s) r x c' l') (k : Keeps n n')
    (rec' : ∀ d i p, n'.pts d i = some p → n.pts d i = some p ∨
      ∃ o, P.joined s r = some (o, d) ∧ o.me = newNo i ∧ ∀ o' d', c'.runs r ≠ .joined o' d')
    (full : ∀ d ρ, Aims P' d ρ → n'.pts d ≠ n.pts d → Complete C ρ (n'.pts d) → (n'.last d).isSome)
    (fired : ∀ d j, n'.last d = some j → n.last d = some j ∨ ∃ ρ, Aims P' d ρ ∧ j ∈ honest C ρ ∧ Complete C ρ (n'.pts d) ∧
      ∀ e : Entries, e.1[j.val]? = some (n'.byt d j) → farAt C table key ρ (n'.pts d) ⊆ n'.t.bad (d, e))
    (used : n'.t.used.Nodup ∧ ∀ d ∈ n'.t.used, (n'.last d).isSome)
    (added : (∃ a, Adds (core s) r x a) → ∀ o d p b, c'.runs r = .added o d p b → n'.pts d o.me.party = some p ∧ n'.byt d o.me.party = b)
    (weighed : (∃ o d p z, Weighs (core s) r x o d p z) → ∀ o d w p y, c'.runs r = .weighed o d w p y →
      ∃ z, Read F C G table key l' n' o d w p z ∧ y = decode (G (d, z))) :
    Mine F C G table key P' (update core s c') l' n' := by
  have run {s' r'} (ne : ¬ (s' = s ∧ r' = r)) : (update core s c' s').runs r' = (core s').runs r' := by
    by_cases e : s' = s
    · subst e; rw [update_self, runs _ fun u => ne ⟨rfl, u⟩]
    · rw [update_of_ne e]
  have cases' {Q : Stage L → Seat L → ℕ → Prop} (old : ∀ s' r', Q ((core s').runs r') s' r') (now : Q (c'.runs r) s r) (s' r') :
      Q ((update core s c' s').runs r') s' r' := by
    by_cases e : s' = s ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := e; rwa [update_self]
    · rw [run e]; exact old ..
  have tab := (B.seat s).2
  refine ⟨?_, fun d i p e => ?_, fun d ρ i aim some all => ?_, fun d j e => ?_, used, ?_, ?_, ?_, fun s' hs' ne st mem => ?_⟩
  · obtain ⟨f, low, zero, all⟩ := h.base
    refine ⟨f, low, zero, fun j => ?_⟩
    by_cases e : (0, j) = s
    · subst e
      rw [update_self]
      rcases m.held with u | u
      · have := congrArg (Option.map (·.share)) u
        rw [Option.map_map, Option.map_map] at this
        exact this.trans (all j)
      · exact absurd (all j) (by rw [u.1]; exact nofun)
    · rw [update_of_ne e]; exact all j
  · rcases rec' d i p e with u | ⟨o, j, me, no⟩
    · obtain ⟨s', r', o, j, me, no⟩ := h.rec' d i p u
      refine ⟨s', r', o, (a.joined _ _ _ j).1, me, fun o' d' z => ?_⟩
      by_cases w : s' = s ∧ r' = r
      · obtain ⟨rfl, rfl⟩ := w
        rw [update_self] at z
        rcases m.joined _ _ z with y | ⟨_, _, y⟩
        · exact no _ _ y
        · have := B.stage s' r'; rw [y] at this; exact absurd (this.2.2.2.2.1.symm.trans j) nofun
      · exact no _ _ (run w ▸ z)
    · exact ⟨s, r, o, (a.joined _ _ _ j).1, me, by rwa [update_self]⟩
  · by_cases same : n'.pts d = n.pts d
    swap; exact full d ρ aim same all
    rw [same] at some all
    obtain ⟨p, e⟩ := Option.isSome_iff_exists.1 some
    obtain ⟨s', r', o, j, -⟩ := h.rec' d i p e
    have old : Aims P d o.q.new := ⟨s', r', o, j, rfl⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h.full d _ i old some (aim.same B' ap (old.later a) ▸ all))
    rw [(k.last _ _ hy).1]; rfl
  · refine (fired d j e).elim (fun u => ?_) id
    obtain ⟨ρ, aim, good, all, far⟩ := h.fired d j u
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (all j good)
    rw [(k.last _ _ u).2, (k.pts _ _ _ hp).2]
    exact ⟨ρ, aim.later a, good, all, fun e u => (far e u).trans (k.bad _)⟩
  · have old (s' r' o d p b) (e : (core s').runs r' = .added o d p b) := (h.added _ _ _ _ _ _ e).elim fun u w =>
      (k.pts _ _ _ u).imp_right (·.trans w)
    exact cases' (Q := fun y _ _ => ∀ o d p b, y = .added o d p b → n'.pts d o.me.party = some p ∧ n'.byt d o.me.party = b) old
      fun _ _ _ _ e => (m.added _ _ _ _ e).elim (old _ _ _ _ _ _)
      fun u => added u _ _ _ _ e
  · have old (s' r' o d w p y) (e : (core s').runs r' = .weighed o d w p y) := (h.weighed _ _ _ _ _ _ _ e).imp fun _ u =>
      And.intro (u.1.mono sub k) u.2
    exact cases' (Q := fun y _ _ => ∀ o d w p z, y = .weighed o d w p z →
      ∃ x, Read F C G table key l' n' o d w p x ∧ z = decode (G (d, x))) old fun _ _ _ _ _ e =>
      (m.weighed _ _ _ _ _ e).elim (old _ _ _ _ _ _ _) fun u => weighed u _ _ _ _ _ e
  · have old (s' r' o d w y u) (e : (core s').runs r' = .listed o d w y u) := (h.listed _ _ _ _ _ _ _ e).imp fun _ u =>
      u.imp fun _ u => And.intro (u.1.mono sub k) u.2
    refine cases' (Q := fun y _ _ => ∀ o d w z u, y = .listed o d w z u →
      ∃ x p, Read F C G table key l' n' o d w p x ∧ z = p.1 ∧ u = listOf table (decode (G (d, x))) p) old fun _ _ _ _ _ e =>
      (m.listed _ _ _ _ _ e).elim (old _ _ _ _ _ _ _) fun ⟨p, w, z, e₁, e₂⟩ => ?_
    obtain ⟨y, rd, rfl⟩ := h.weighed _ _ _ _ _ _ _ z
    exact ⟨y, p, rd.mono sub k, e₁, tab ▸ e₂⟩
  · have old (st₀) (m₀ : st₀ ∈ (core s').held) (e : st.secrets = st₀.secrets) :=
      let ⟨r', o, d, w, y, p, ls, g, j, me, rd, u₁, u₂, u₃, u₄, u₅⟩ := h.held s' hs' ne st₀ m₀
      (⟨r', o, d, w, y, p, ls, g, (a.joined _ _ _ j).1, me, rd.mono sub k, u₁, u₂, u₃.mono sub, e ▸ u₄.mono sub, e ▸ u₅⟩ :
        ∃ r o d v x p, ∃ ls : ByParty Values, ∃ h, P'.joined s' r = some (o, d) ∧ 128 ≤ o.me.val ∧ Read F C G table key l' n' o d v p x ∧
          ls o.me.party = some (listOf table (decode (G (d, x))) p) ∧ Passes (L.t o.q.new) (L.n o.q.new) (fun k => (ls k).getD 0) ∧
          Listed F l' (.handle v ls) h ∧ Listed F l' (.group table.toPublished (L.t o.q.new) (L.n o.q.new) h) st.secrets.handle ∧
          st.secrets.share = p.1)
    by_cases e : s' = s
    swap; exact old st (by rwa [update_of_ne e] at mem) rfl
    subst e
    rw [update_self] at mem
    rcases m.held with u | ⟨-, o, d, w, y, u, ls, g, z, u₁, u₂, u₃, u₄⟩
    · obtain ⟨st₀, m₀, e⟩ := Option.map_eq_some_iff.1 (u.symm.trans (congrArg _ mem))
      exact old st₀ m₀ e.symm
    · obtain ⟨b, p, rd, rfl, rfl⟩ := h.listed _ _ _ _ _ _ _ z
      have tie := B.stage s' r; rw [z] at tie
      obtain ⟨o', d', _, j, me, -⟩ := B.view _ _ _ tie.2.1
      cases tie.1.symm.trans j
      exact ⟨r, o, d, w, b, p, ls, g, (a.joined _ _ _ j).1, me, rd.mono sub k, u₁, u₂, u₃, tab ▸ (u₄ st mem).1, (u₄ st mem).2⟩
end Graupel.Reshare.Keep
