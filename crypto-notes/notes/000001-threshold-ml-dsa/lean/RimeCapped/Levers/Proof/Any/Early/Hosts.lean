import RimeCapped.Proof.Any.Early.Filter
import RimeCapped.Levers.Proof.Any.Joint.Cross
import RimeCapped.Levers.Proof.Early.Hosts
/-! # Both boxes on public states

The public state is a state of the box whose vectors z and plans are not read. The early box keeps the vector and the plan of each armed attempt in a hidden
cell. A response counts as observed when it is fixed, also if it shows later or never. -/
noncomputable section
namespace RimeCapped.Levers.Any.Early
open Classical Finset Function Common Levers.Row Any.Box
open RimeCapped.Early (shown pmf_map pmf_pure)
open RimeCapped.Any (Outcomes)
variable {G : Sharing} (S : Source G) (A : Mat)

abbrev Plan (G : Sharing) := G.ρ.Places × (Name G → Option (Vec 6 ℤ))
abbrev Hid (G : Sharing) := Pair × Option (Plan G)
abbrev Spot (G : Sharing) := Option (Party G × Fin G.ρ.Qa)
instance (priority := high) : DecidableEq (Spot G) := fun _ _ => propDecidable _
theorem elim_some {α β : Type} (a : α) (b : β) (f : α → β) : (some a).elim b f = f a := Eq.trans rfl rfl
theorem elim_none {α β : Type} (b : β) (f : α → β) : none.elim b f = b := Eq.trans rfl rfl
/-- The cell of the attempt n. -/
def cell (n : Name G) : Spot G := if h : n.2 < G.ρ.Qa then some (n.1, ⟨n.2, h⟩) else none
theorem cell_ne {n n' : Name G} (h : n.2 < G.ρ.Qa) (e : n' ≠ n) : cell n' ≠ cell n := by
  unfold cell; split_ifs <;> simp [← Prod.ext_iff, e]
theorem cell_ne_none {n : Name G} (h : n.2 < G.ρ.Qa) : cell n ≠ none := by simp [cell, h]
abbrev Seen : Call G → Type
  | .books _ | .slot _ | .close .. => Unit | .draw .. => Option G.ρ.Index | .refine .. => Option (Vec 6 ℤ) | .respond .. => Option Pair
variable {S}
/-- The test of a draw. -/
def May (s : Box.State S) (i : Party G) (ℓ : ℕ) (arm : Option (Arm G)) : Prop :=
  (s.books i).MayDraw ℓ ∧ ∀ x ∈ arm, Peak G.ρ.P x.c ∧ Injective (fun l => (x.members (i, (s.books i).att) l).1) ∧ x.h < min G.ρ.T (holders G) ∧
    ∀ l, ∃ u ∈ s.entries (x.mates l), u.lead = none ∧ u.refined = none
/-- The entry that a refinement takes, the armed attempt that leads an entry, and the plan from the outcomes of all members. -/
def unrefined (s : Box.State S) (n : Name G) : Option (Entry G) := (s.entries n).filter (·.refined = none)
def leader (s : Box.State S) (u : Entry G) : Option (Name G × Armed G × Entry G) := do let m ← u.lead; pure (m, ← s.armed m, ← s.entries m)
def planOf (m : Name G) (x : Arm G) (I : G.ρ.Places) (o : Outcomes (x.h + 1)) : Plan G :=
  (I, fun n' => ((List.finRange _).find? (x.members m · = n')).bind o)
/-- The entry that responds with its set, and the armed attempt with the sum of the refinements if it responds on its arm and all members kept. -/
def asked (s : Box.State S) (n : Name G) (c : Challenge) : Option (Entry G × G.ρ.Places) :=
  ((s.entries n).filter fun u => ¬ u.responded ∧ (s.books n.1).MayAnswer u.slot ∧ Peak G.ρ.P c).bind
    fun u => u.refined.join.map fun v => (u, v.1)
def ready (s : Box.State S) (n : Name G) (c : Challenge) (I : G.ρ.Places) : Option (Armed G × Vec 6 ℤ) :=
  ((s.armed n).filter (·.arm.c = c)).bind fun x => (s.kept n x.arm I).map (x, ·)
def shows (s : Box.State S) (u : Entry G) : Option Pair := u.lead.bind fun m => (s.armed m).bind fun x =>
  x.response.filter fun _ => ∀ l, ∃ v ∈ s.entries (x.arm.members m l), v.responded
/-- The states after a draw, a refinement and a response. -/
def afterDraw (s : Box.State S) (i : Party G) (ℓ : ℕ) (arm : Option (Arm G)) (r : Option (G.ρ.Index × Pair)) : Box.State S :=
  let n := (i, (s.books i).att)
  { s with
    books := update s.books i ((s.books i).drawn 1)
    entries := fun m => (update s.entries n (r.map fun r => ⟨ℓ, r.1, none, none, false⟩) m).map fun u =>
      if ∃ x ∈ arm, ∃ l, x.members n l = m then { u with lead := some n } else u
    armed := update s.armed n (do pure ⟨← arm, (← r).2, none, none⟩) }
def afterRefine (s : Box.State S) (n : Name G) (u : Entry G) (I : G.ρ.Places) (r : Option (Vec 6 ℤ)) : Box.State S :=
  { s with entries := update s.entries n (some { u with refined := some (r.map (I, ·)) }) }
def afterRespond (s : Box.State S) (n : Name G) (c : Challenge) (u : Entry G) (I : G.ρ.Places) (z : Option (Armed G × Pair)) : Box.State S :=
  { s with
    books := update s.books n.1 ((s.books n.1).answered u.slot I c), entries := update s.entries n (some { u with responded := true })
    armed := z.elim s.armed fun (x, z) => update s.armed n (some { x with response := some z })
    src := z.elim (S.closed (n.1, u.slot) s.src) fun (x, z) => S.answered (n.1, u.slot) (x.arm.h + 1) I c x.arm.shift z s.src }
variable (S)
def touch : Call G → Box.State S → Spot G
  | .draw i .., s => cell (i, (s.books i).att)
  | .refine n _, s => ((s.entries n).bind (·.lead)).bind cell
  | .respond n _, _ => cell n
  | _, _ => none
/-- The cell once the plan is drawn. -/
def planned (s : Box.State S) (u : Entry G) (I : G.ρ.Places) (b : Hid G) : PMF (Hid G) :=
  ((leader s u).filter fun _ => b.2 = none).elim (pure b) fun (m, x, v) => (fun o => (b.1, some (planOf m x.arm I o))) <$>
    joint (x.arm.h + 1) S.e (s.centre m v.slot x.arm) (fun l => s.index (x.arm.members m l)) b.1 I
/-- The outcome of the refinement of n, from the cell b of its leader. -/
def outcome (s : Box.State S) (n : Name G) (u : Entry G) (I : G.ρ.Places) (b : Hid G) : PMF (Option (Vec 6 ℤ)) :=
  (((u.lead.bind s.armed).bind fun _ => b.2).filter (·.1 = I)).elim (idealFiner u.k I) fun plan => pure (plan.2 n)
/-- The observation in the early box and the new value of the cell, from its value b. -/
def obs : (c : Call G) → Box.State S → Hid G → PMF (Seen c × Hid G)
  | .books _, _, b | .slot _, _, b | .close .., _, b => pure ((), b)
  | .draw i ℓ arm, s, b => if May s i ℓ arm then arm.elim ((fun k => (some k, 0, none)) <$> unif G.ρ.Index) fun x =>
      let t := x.t + ∑ l, point (s.index (x.mates l))
      (fun r => (r.1.join, r.2, none)) <$> shown (first S.e S.N A x.h t (s.centre (i, (s.books i).att) ℓ x) G) (fun z => index (Common.image A z - t)) 4096 0
    else pure (none, b)
  | .refine n I, s, b => (unrefined s n).elim (pure (none, b)) fun u => (planned S s u I b).bind fun b => (·, b) <$> outcome S s n u I b
  | .respond n c, s, b => pure (((asked s n c).bind fun a => ready s n c a.2).map fun y => (b.1.1, b.1.2 + y.2), b)
/-- The observation in the late box. -/
def late : (c : Call G) → Box.State S → PMF (Seen c)
  | .books _, _ | .slot _, _ | .close .., _ => pure ()
  | .draw i ℓ arm, s => if May s i ℓ arm then some <$> unif G.ρ.Index else pure none
  | .refine n I, s => (unrefined s n).elim (pure none) fun u => idealFiner u.k I
  | .respond n c, s => (asked s n c).elim (pure none) fun a => (ready s n c a.2).elim (pure none) fun y =>
      some <$> summedLaw S.e A y.1.arm.h y.1.arm.t (s.centre n a.1.slot y.1.arm) (fun l => s.index (y.1.arm.members n l)) a.2 y.2
/-- The reply and the next public state, from the observation. -/
def fin : (c : Call G) → Box.State S → Seen c → c.Reply × Box.State S
  | .books i, s, _ => (s.books i, s)
  | .slot i, s, _ => ((), if i ∉ G.C.1 ∧ (s.books i).MayOpen then
      { s with books := update s.books i ((s.books i).opened 1), src := S.opened (i, (s.books i).next) s.src } else s)
  | .close i ℓ, s, _ => ((), if ℓ ∈ (s.books i).slots then
      { s with books := update s.books i ((s.books i).closed {ℓ}), src := S.closed (i, ℓ) s.src } else s)
  | .draw i ℓ arm, s, o => if May s i ℓ arm then (some o, afterDraw s i ℓ arm (o.map (·, 0))) else (none, s)
  | .refine n I, s, r => (unrefined s n).elim (none, s) fun u => (r, afterRefine s n u I r)
  | .respond n c, s, z => (asked s n c).elim (none, s) fun a =>
      let s' := afterRespond s n c a.1 a.2 ((s.armed n).bind fun x => z.map (x, ·)); (some (shows s' a.1), s')
/-- The state of a box, from the public state and the cells. -/
def put (b : Hid G) (x : Armed G) : Armed G := { x with z := b.1, plan := b.2 }
def fill (u : Box.State S × (Spot G → Hid G)) : Box.State S := { u.1 with armed := fun n => (u.1.armed n).map (put (u.2 (cell n))) }
/-- Armed attempts have cells of their own. -/
def Tidy (s : Box.State S) : Prop := ∀ n x, s.armed n = some x → n.2 < G.ρ.Qa
theorem tidy_fin (x : Call G) (s : Box.State S) (h : Tidy S s) (o : Seen x) : Tidy S (fin S x s o).2 := by
  cases x with
  | books => exact h
  | slot | close => simp only [fin]; split_ifs <;> exact h
  | draw i ℓ arm =>
    simp only [fin]
    split_ifs with c
    · intro n x e
      by_cases a : n = (i, (s.books i).att)
      · exact a ▸ c.1.1
      · exact h n x ((update_of_ne a _ _).symm.trans e)
    · exact h
  | refine n I => simp only [fin]; cases unrefined s n <;> exact h
  | respond n c =>
    simp only [fin]
    rcases asked s n c with _ | a
    · exact h
    rcases hx : s.armed n with _ | y
    · exact h
    rcases o with _ | z
    · exact h
    intro m x e
    by_cases a : m = n
    · exact a ▸ h n y hx
    · exact h m x ((update_of_ne a _ _).symm.trans e)

/-! ## The boxes, step by step -/
theorem answer_draw (early : Bool) (s : Box.State S) (i : Party G) (ℓ : ℕ) (arm : Option (Arm G)) :
    Box.answer early S A (.draw i ℓ arm) s = if May s i ℓ arm then (fun r => (some (r.map (·.1)), afterDraw s i ℓ arm r)) <$>
      (arm.filter fun _ => early).elim ((fun k => some (k, 0)) <$> unif G.ρ.Index) fun x =>
        let t := x.t + ∑ l, point (s.index (x.mates l))
        Option.map (fun z : Pair => (index (Common.image A z - t), z)) <$> tries (first S.e S.N A x.h t (s.centre (i, (s.books i).att) ℓ x) G) 4096
    else pure (none, s) := by
  simp only [Box.answer, May]; congr
theorem answer_refine (early : Bool) (s : Box.State S) (n : Name G) (I : G.ρ.Places) :
    Box.answer early S A (.refine n I) s = (unrefined s n).elim (pure (none, s)) fun u =>
      (((leader s u).filter fun x => early ∧ x.2.1.plan = none).elim (pure s) fun y =>
        (fun o => { s with armed := update s.armed y.1 (some { y.2.1 with plan := some (planOf y.1 y.2.1.arm I o) }) }) <$>
          joint (y.2.1.arm.h + 1) S.e (s.centre y.1 y.2.2.slot y.2.1.arm) (fun l => s.index (y.2.1.arm.members y.1 l)) y.2.1.z I).bind fun s =>
        (fun r => (r, afterRefine s n u I r)) <$>
          (((u.lead.bind s.armed).bind (·.plan)).filter (·.1 = I)).elim (idealFiner u.k I) fun plan => pure (plan.2 n) := by
  simp only [Box.answer, unrefined, map_eq_pure_bind]; rfl
theorem answer_respond (early : Bool) (s : Box.State S) (n : Name G) (c : Challenge) :
    Box.answer early S A (.respond n c) s = (asked s n c).elim (pure (none, s)) fun a =>
      (fun z => (some (shows (afterRespond s n c a.1 a.2 z) a.1), afterRespond s n c a.1 a.2 z)) <$>
        (ready s n c a.2).elim (pure none) fun y => (fun z => some (y.1, z)) <$> if early then pure (y.1.z.1, y.1.z.2 + y.2) else
          summedLaw S.e A y.1.arm.h y.1.arm.t (s.centre n a.1.slot y.1.arm) (fun l => s.index (y.1.arm.members n l)) a.2 y.2 := by
  simp only [Box.answer, asked]
  rcases Option.filter _ (s.entries n) with _ | u
  · rfl
  rcases h : u.refined.join with _ | v
  · simp only [Option.elim_some, Option.bind_some, h]; rfl
  · simp only [Option.elim_some, Option.bind_some, h, Option.map_some, map_eq_pure_bind]; rfl
end RimeCapped.Levers.Any.Early
