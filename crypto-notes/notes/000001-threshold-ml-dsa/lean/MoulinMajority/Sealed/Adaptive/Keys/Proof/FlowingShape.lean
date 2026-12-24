import MoulinMajority.Sealed.Adaptive.Keys.Proof.FlowingBase
/-! # The host after the step as a program on the reads, and the facts that its states keep -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Flow
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions (pairOf)
open MoulinMajority.Adaptive.Sealed.Many (runOut runOut_ask low lowLaw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
open MoulinMajority.Adaptive.OnBytes (PairPoint)
attribute [local irreducible] pairOf

abbrev Names (G : Setup) := List ((Dig × Pr G) × Option (Handle G))
/-- A read of a cell as a read, where l holds the first names of run keys. -/
def tr (l : Names G) : (z : At G) → Reads G (Below G z)
  | .inl (.inl (.key rid p)) => get (.run ((l.lookup (rid, p)).getD none) rid p true)
  | .inl (.inl (.seeds i u th)) => get (.seeds (i, u, th))
  | .inl (.inl (.base (.streams y a b))) => get (.ask y (.inl (a, b)))
  | .inl (.inr (.run h rid p)) => get (.run h rid p false)
  | .inl (.inr (.base (.wide y))) => get (.ask y (.inr ()))
  | z => get (.cell z)
abbrev Entry (G : Setup) := Dig × Party G × Option (Handle G) × Bool
abbrev Freed (G : Setup) := (Dig × Dig) × List ((Dig × Party G × Party G) × PairStreams)
def freed (j : Party G) (x : Entry G) : Reads G (Freed G) := do
  let y ← get (.show (.inl (x.2.2.1, x.1, pairOf j x.2.1))); let v ← get (.flow x.2.2.1 x.1 j x.2.1 x.2.2.2); let w ← get (.flow x.2.2.1 x.1 x.2.1 j x.2.2.2)
  pure ((x.1, y), [((y, j, x.2.1), v), ((y, x.2.1, j), w)])
def sowed (j : Party G) (x : Seeded G) : Reads G (Dig × (Fin 4 → Stream)) := do
  let y ← get (.show (.inr (j, x.2))); let v ← get (.wide (j, x.2)); pure (y, v)
variable (W : Gear G) (s : Mid G)
def keysOf (j : Party G) : Low G (List ((Pr G × Handle G) × Dig)) :=
  (s.named.filter fun z => z.hidden ∧ (s.toChest.mate j (pairOf z.i z.j)).isSome).mapM fun z => ((pairOf z.i z.j, z.h), ·) <$> Chest.value peek z
def drawsOf (j : Party G) : Low G (List (Drawn G)) :=
  (s.vault.sources.filter (·.1 = j)).mapM fun x => do pure (⟨j, x.2, ← look (.drawn j x.2), ← look (.secret j x.2)⟩ : Drawn G)
def felled (j : Party G) (keys : List ((Pr G × Handle G) × Dig)) (f : List (Freed G)) (w : List (Dig × (Fin 4 → Stream))) (l : List (Drawn G)) : Mid G := { s with
  vault := { s.vault with fallen := s.vault.fallen ++ [j], draws := s.vault.draws ++ l }
  ring := { s.ring with
    down := s.ring.down ++ [j]
    shown := s.ring.shown ++ (List.range s.ring.made.length).filter fun n => n ∉ s.ring.shown ∧ ∃ c ∈ s.ring.made[n]?, c.sender = j ∨ c.host = j }
  opened := s.opened ++ keys, flows := s.flows ++ (f.map (·.2)).flatten, wides := s.wides ++ w, rks := f.map (·.1) ++ s.rks }
/-- The stream lies under a hidden run key, or under one that was hidden at its first use. -/
def Veiled (i j : Party G) (h : Option (Handle G)) (rid : Dig) : Prop :=
  i ∉ s.vault.fallen ∧ ¬ s.Crossed rid true ∧ (j ∉ s.vault.fallen ∨ (s.entered W i j h rid).toChest.Noted i j h rid)
def skeleton : (x : Svc G) → Mid G → Reads G (x.Ans × Mid G)
  | .fall j, s => if j ∈ s.vault.fallen then pure (s.toChest.store W j, s) else do
    let f ← (s.toChest.flowing j).mapM (freed j); let w ← (s.asked.filter (·.1 = j)).mapM (sowed j)
    let k ← (keysOf s j).via (tr []); let l ← (drawsOf s j).via (tr [])
    pure (s.toChest.store W j, felled s j k f w l)
  | .wish i (.flow j h rid out), s => if Veiled W s i j h rid then
      let x := if out then (i, j) else (j, i); let s := s.entered W i j h rid; let y := s.toChest.judge i j h rid
      (·, { s with toChest := y.2 }) <$> get (.flow h rid x.1 x.2 y.1)
    else (mid W true true false (.wish i (.flow j h rid out)) s).via (tr s.names)
  | .wish i (.wide u th), s => if Refused s.vault i (.wide u th) ∨ s.Crossed th true then pure (0, s) else
      (fun y => (wideOf y, { s.note th true with asked := (i, u, th) :: s.asked })) <$> get (.wide (i, u, th))
  | .wish i (.old κ (.runKey j rid)), s =>
    (mid W true true false (.wish i (.old κ (.runKey j rid))) s).via (tr (@Mid.listed G i κ s (Bad.of s.vault.fallen.toFinset) j rid).names)
  | x, s => (mid W true true false x s).via (tr s.names)

/-! ## The part of the state that decides the reads -/
structure Part (G : Setup) where
  (kinds : List (Dig × Bool)) (names truth : Names G) (offs : List (Dig × Pr G × Option (Handle G))) (asked : List (Seeded G)) (fallen : List (Party G))
  (draws : List (Drawn G)) (opened : List ((Pr G × Handle G) × Dig)) (named : List (Named G)) (flows : List ((Dig × Pr G) × PairStreams))
  (wides : List (Dig × (Fin 4 → Stream)))
def part : Part G := ⟨s.kinds, s.names, s.truth, s.offs, s.asked, s.vault.fallen, s.vault.draws, s.opened, s.named, s.flows, s.wides⟩
def Part.used (c : Part G) : List (Name G) := c.truth.map (fun z => .inl (z.2, z.1)) ++ c.offs.map (fun z => .inl (z.2.2, z.1, z.2.1)) ++ c.asked.map .inr
def Down (F : List (Party G)) : Name G → Prop | .inl k => Opened F k.2.2 | .inr k => k.1 ∈ F
def Part.closed (c : Part G) (k : Name G) : Prop := Down c.fallen k ∨ match k with | .inl k => c.names.lookup k.2 ≠ none | .inr k => (k.2.2, false) ∈ c.kinds
def Part.book (c : Part G) (S : Shown G) : Book G := ⟨c.used, c.closed, (c.names.lookup ·), (c.truth.lookup ·), S⟩
def tag : Name G → Dig | .inl k => k.2.1 | .inr k => k.2.2
def Part.Known (c : Part G) (y : Dig) : Rest G → Prop | .inl x => (c.flows.lookup (y, x)).isSome | .inr _ => (c.wides.lookup y).isSome
structure Good (c : Part G) (S : Shown G) : Prop where
  (names : ∀ z ∈ c.names, (z.1.1, false) ∈ c.kinds) (kinds : ∀ k ∈ c.used, (tag k, true) ∈ c.kinds) (first : ∀ h x, .inl (h, x) ∈ c.used → c.names.lookup x = none)
  (truth : ∀ z ∈ c.truth, c.truth.lookup z.1 = some z.2) (offs : ∀ z ∈ c.offs, c.truth.lookup (z.1, z.2.1) ≠ some z.2.2)
  (pairs : ∀ h rid p, .inl (h, rid, p) ∈ c.used → p.1 ≤ p.2) (opened : ∀ z ∈ c.opened, Opened c.fallen z.1.1)
  (named : ∀ z ∈ c.named, z.hidden ∨ z.i ∈ c.fallen ∨ z.j ∈ c.fallen) (out : ∀ k ∈ c.used, Down c.fallen k → k ∈ S.map (·.1))
  (known : ∀ p ∈ S, ∀ x, fits p.1 x → c.Known p.2 x) (draws : ∀ z ∈ c.draws, z.i ∈ c.fallen)
theorem used_inl {c : Part G} {h x} : .inl (h, x) ∈ c.used ↔ (x, h) ∈ c.truth ∨ (x.1, x.2, h) ∈ c.offs := by
  simp only [Part.used, List.mem_append, List.mem_map, Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false, Prod.mk.injEq]
  exact or_congr ⟨fun ⟨z, m, e, e'⟩ => by subst e e'; exact m, fun m => ⟨_, m, rfl, rfl⟩⟩ ⟨fun ⟨z, m, e, e'⟩ => by subst e e'; exact m, fun m => ⟨_, m, rfl, rfl⟩⟩
theorem used_inr {c : Part G} {k} : .inr k ∈ c.used ↔ k ∈ c.asked := by simp [Part.used]

/-! ## Programs on cells -/
/-- The program reads cells that ok allows, and its results meet P. -/
def Tidy (ok : At G → Prop) (P : α → Prop) : Low G α → Prop
  | .ret a => P a | .draw _ k => ∀ b, Tidy ok P (k b) | .ask z k => ok z ∧ ∀ v, Tidy ok P (k v)
section
variable {ok ok' : At G → Prop} {P : α → Prop} {P' : β → Prop}
theorem Tidy.bind {p : Low G α} {f : α → Low G β} (h : Tidy ok P p) (u : ∀ a, P a → Tidy ok P' (f a)) : Tidy ok P' (p >>= f) := by
  show Tidy ok P' (p.bind f)
  induction p with
  | ret a => exact u a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem Tidy.map {p : Low G α} (f : α → β) (h : Tidy ok (fun _ => True) p) (u : ∀ a, P' (f a)) : Tidy ok P' (f <$> p) := h.bind fun a _ => u a
theorem Tidy.ite {c : Prop} {_ : Decidable c} {p q : Low G α} (h : Tidy ok P p) (u : Tidy ok P q) : Tidy ok P (if c then p else q) := by
  split_ifs; exacts [h, u]
theorem Tidy.all {A : Type} {f : A → Low G α} {l : List A} (h : ∀ x ∈ l, Tidy ok P (f x)) : Tidy ok (∀ y ∈ ·, P y) (l.mapM f) := by
  induction l with
  | nil => exact nofun
  | cons x l ih =>
    rw [List.mapM_cons]
    exact (h x (.head _)).bind fun _ u => (ih fun y m => h y (.tail _ m)).bind fun _ w => List.forall_mem_cons.2 ⟨u, w⟩
theorem Tidy.mono {p : Low G α} {P' : α → Prop} (h : Tidy ok P p) (u : ∀ z, ok z → ok' z) (w : ∀ a, P a → P' a) : Tidy ok' P' p := by
  induction p with
  | ret a => exact w a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨u z h.1, fun v => ih v (h.2 v)⟩
theorem Tidy.mapM {A : Type} {f : A → Low G α} (h : ∀ x, Tidy ok (fun _ => True) (f x)) (l : List A) : Tidy ok (fun _ => True) (l.mapM f) :=
  (Tidy.all (l := l) fun x _ => h x).mono (fun _ => id) fun _ _ => trivial
theorem one {z : At G} (h : ok z) : Tidy ok (fun _ => True) (.ask z .ret) := ⟨h, fun _ => trivial⟩
end
theorem tidy_value (z : Named G) : Tidy Plain (fun _ => True) (Chest.value peek z) := by
  have (x : PairPoint) : Tidy Plain (fun _ => True) (Chest.read (G := G) peek x) := by obtain ⟨_ | _, _⟩ := x <;> exact one trivial
  exact (this _).bind fun _ _ => (this _).bind fun _ _ => trivial
/-- The oracle as honest code and the adversary meet it. -/
def pub (hid : Bool) : (x : Point G) → Low G x.Ans := s.toChest.ask look peek hid fun x => look (.base x)
theorem answer_eq [Bad] (hid : Bool) : s.answer W hid false = pub s hid := by
  refine congrArg (s.toChest.ask look peek hid) (funext fun x => ?_)
  cases x with
  | cover l y v i => dsimp only; split <;> simp
  | markHash v j i y => dsimp only; split <;> simp
  | _ => rfl
/-- What a program may read beside plain cells: run keys under names that meet run. -/
structure Allowed (ok : At G → Prop) (run : Option (Handle G) → Dig → Pr G → Prop) : Prop where
  plain : ∀ z, Plain z → ok z
  own : ∀ o rid p, run o rid p → Tidy ok (fun _ => True) (s.toChest.own look peek true o (.run rid p))
  down : ∀ o rid p, Opened s.vault.fallen p → run o rid p
  opened : ∀ z ∈ s.opened, ∀ rid, run (some z.1.2) rid z.1.1
/-- It may also read seeds of fallen parties, and points with no stream that was set. -/
structure Asked (ok : At G → Prop) : Prop where
  seeds : ∀ z ∈ s.vault.draws, ∀ th, ok (seedsAt (z.i, z.s, th))
  streams : ∀ y a b, s.flows.lookup (y, a, b) = none → ok (baseAt y (.inl (a, b)))
  wide : ∀ y, s.wides.lookup y = none → ok (baseAt y (.inr ()))
variable {W s} {ok : At G → Prop} {run : Option (Handle G) → Dig → Pr G → Prop} (h : Allowed s ok run)
include h
theorem Allowed.owned (o) (u : Keyed G) (c : ∀ rid p, u = .run rid p → run o rid p) : Tidy ok (fun _ => True) (s.toChest.own look peek true o u) := by
  cases u
  exacts [h.own _ _ _ (c _ _ rfl), one (h.plain _ trivial), one (h.plain _ trivial)]
theorem Allowed.keyed (y u) : Tidy ok (fun _ => True) (pub s true (.keyed y u)) := by
  have pl (z : At G) (u : Plain z) : Tidy ok (fun _ => True) (.ask z .ret) := one (h.plain z u)
  simp only [Flow.pub, Chest.ask, Vault.ask]; split
  · next c => cases u; exacts [h.own _ _ _ (h.down _ _ _ c.2.1), pl _ trivial, pl _ trivial]
  · cases e : s.opened.find? fun z => z.1.1 = u.pair ∧ z.2 = y with
    | none => exact pl _ trivial
    | some z =>
      have := h.opened z (List.mem_of_find?_eq_some e)
      have v := List.find?_some e
      rw [(of_decide_eq_true v).1] at this
      exact h.owned _ u fun _ _ w => by subst w; exact this _
theorem Allowed.pub (k : Asked s ok) (x) : Tidy ok (fun _ => True) (pub s true x) := by
  have pl (z : At G) (u : Plain z) : Tidy ok (fun _ => True) (.ask z .ret) := one (h.plain z u)
  cases x with
  | keyed y u => exact h.keyed y u
  | draw => simp only [Flow.pub, Chest.ask, Vault.ask]; cases s.vault.fallen.find? _ <;> exact pl _ trivial
  | nonce | secret => simp only [Flow.pub, Chest.ask, Vault.ask]; cases s.vault.draws.find? _; exacts [pl _ trivial, .ite (pl _ trivial) (pl _ trivial)]
  | seeds y th i =>
    simp only [Flow.pub, Chest.ask, Vault.ask]
    cases e : s.vault.draws.find? _
    exacts [pl _ trivial, .ite (one (k.seeds _ (List.mem_of_find?_eq_some e) th)) (pl _ trivial)]
  | streams y a b =>
    simp only [Flow.pub, Chest.ask, Vault.ask]
    cases e : s.flows.lookup (y, a, b)
    exacts [one (k.streams y a b e), trivial]
  | _ => exact pl _ trivial
theorem Allowed.more (k : Asked s ok) (x) : Tidy ok (fun _ => True) (s.toChest.more peek x) := by
  have pl (z : At G) (u : Plain z) : Tidy ok (fun _ => True) (.ask z .ret) := one (h.plain z u)
  cases x with
  | cts => exact pl _ trivial
  | half k y => rw [Chest.more]; generalize s.ring.point true k y = x; obtain ⟨_ | _, _⟩ := x <;> exact pl _ trivial
  | coins => rw [Chest.more]; cases s.vault.draws.find? _; exacts [pl _ trivial, .ite (pl _ trivial) (pl _ trivial)]
  | wide y => rw [Chest.more]; cases e : s.wides.lookup y; exacts [one (k.wide y e), trivial]
theorem Allowed.using (i j o) (u : Keyed G) (c : ∀ rid p, u = .run rid p → run o rid p) : Tidy ok (fun _ => True) (s.using W true i j o u) := by
  rw [Mid.using, Chest.under_eq]; cases s.toChest.found W i j o
  exacts [h.owned o u c, .ite (h.owned o u c) (((tidy_value _).mono h.plain fun _ => id).bind fun y _ => h.keyed y u)]
theorem Allowed.mark (i κ l j out v) : Tidy ok (fun _ => True) (s.mark W i κ l j out v) := h.using i j _ (.mark ..) nofun
theorem Allowed.echo (i κ j out v e) : Tidy ok (fun _ => True) (s.echo W i κ j out v e) := h.using i j _ (.echo ..) nofun
theorem Allowed.close [Bad] (i κ l v S last m) : Tidy ok (fun y => part y.2 = part s) (s.close W false i κ l v S last m) := by
  refine (Tidy.mapM (fun j => h.mark ..) _).bind fun give _ => (Tidy.mapM (fun j => h.mark ..) _).bind fun due _ => ?_
  have pad (t : Mid G) : Tidy ok (fun _ => True) ((t.held.lookup (l, v, i)).elim (look (.base (.cover l (total due) v i))) (pure ·.2)) := by
    cases t.held.lookup (l, v, i); exacts [one (h.plain _ trivial), trivial]
  have hs : Tidy ok (fun _ => True) (((others S i).zip due).mapM fun y => look (.base (.markHash v y.1 i y.2))) :=
    Tidy.mapM (fun y : Party G × Mark => one (z := .inl (.inl (.base (.markHash v y.1 i y.2)))) (h.plain _ trivial)) _
  by_cases g : s.Gave l v i <;> cases last <;> simp only [g, Bool.false_eq_true, false_and, if_false, if_true, pure_bind]
  · exact (pad s).bind fun _ _ => by exact rfl
  · exact hs.bind fun _ _ => (pad s).bind fun _ _ => by exact rfl
  · exact (pad { s with held := [] ++ s.held }).bind fun _ _ => by exact rfl
  · exact hs.bind fun _ _ => (pad { s with held := [] ++ s.held }).bind fun _ _ => by exact rfl
omit h in
/-- The calls that change nothing in the part. -/
def Calm : Svc G → Prop
  | .fall _ | .wish _ (.flow ..) | .wish _ (.wide ..) | .wish _ (.old _ (.runKey ..)) | .wish _ (.old _ (.seeds ..)) => False | _ => True
omit h in
/-- The calls that pass a point on to the oracles. -/
def Passes : Svc G → Prop | .ask _ | .more _ | .wish _ (.old _ (.pub _)) => True | _ => False
theorem Allowed.calm {x : Svc G} (c : Calm x) (k : Passes x → Asked s ok) : Tidy ok (fun y => part y.2 = part s) (mid W true true false x s) := by
  have pl (z : At G) (u : Plain z) : Tidy ok (fun _ => True) (.ask z .ret) := one (h.plain z u)
  let _ := Bad.of s.vault.fallen.toFinset
  rcases x with z | x | x | z | _ | _ | ⟨i, x⟩
  · exact ⟨h.plain _ trivial, fun _ => rfl⟩
  · show Tidy _ _ (_ <$> s.answer W true false x); rw [answer_eq]; exact (h.pub (k trivial) x).map _ fun _ => rfl
  · exact (h.more (k trivial) x).map _ fun _ => rfl
  · exact ⟨h.plain _ trivial, fun _ => rfl⟩
  · exact rfl
  · exact c.elim
  refine .ite rfl ?_
  rcases x with ⟨κ, x⟩ | _ | ⟨u, t, j⟩ | _ | _
  · cases x with
    | ora z => exact ⟨h.plain _ trivial, fun _ => rfl⟩
    | hash | nonce => exact ⟨h.plain _ trivial, fun _ => rfl⟩
    | pub x => show Tidy _ _ (_ <$> s.answer W true false x); rw [answer_eq]; exact (h.pub (k trivial) x).map _ fun _ => rfl
    | seeds | runKey => exact c.elim
    | tag => exact (h.echo ..).map _ fun _ => rfl
    | check => exact .ite ((h.echo ..).map _ fun _ => rfl) rfl
    | close => exact .ite rfl (h.close ..)
    | due => exact .ite rfl ((Tidy.mapM (fun _ => h.mark ..) _).map _ fun _ => rfl)
    | expects => exact .ite rfl ((h.mark ..).map _ fun _ => rfl)
  · exact ⟨h.plain _ trivial, fun _ => rfl⟩
  · show Tidy _ _ (_ <$> s.toChest.send W peek i u t j)
    unfold Chest.send; cases s.sends.lookup _
    exacts [⟨h.plain _ trivial, fun _ => by show part _ = part _; dsimp only; split <;> rfl⟩, rfl]
  all_goals exact c.elim
end MoulinMajority.Adaptive.Sealed.Keys.Flow
