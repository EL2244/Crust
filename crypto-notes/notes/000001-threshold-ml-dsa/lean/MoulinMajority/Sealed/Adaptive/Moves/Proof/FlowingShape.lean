import MoulinMajority.Sealed.Adaptive.Moves.Proof.FlowingBase
/-! # The host after the step as a program on the reads, and the facts that its states keep -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Flow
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
  | .inl (.inl (.key rid p)) => get (.run ((l.lookup (rid, p)).getD none) rid p (rising ((l.lookup (rid, p)).getD none) ∅ p) true)
  | .inl (.inl (.seeds i u th)) => get (.seeds (i, u, th))
  | .inl (.inl (.base (.streams y n))) => get (.ask y (.inl n))
  | .inl (.inr (.run h rid p n)) => get (.run h rid p n false)
  | .inl (.inr (.pad h rid a b n)) => get (.pad h rid a b n)
  | .inl (.inr (.base (.source y))) => get (.ask y (.inr ()))
  | .inl (.inr (.base (.wide y))) => get (.wider y)
  | z => get (.cell z)
abbrev Entry (G : Setup) := Dig × Party G × Option (Handle G) × Bool
abbrev Laid (G : Setup) := ((Dig × Labels G) × PairStreams) × (Option (Handle G) × Dig × Pr G × Labels G) × Pad
abbrev Freed (G : Setup) := (Dig × Dig) × List (Laid G)
/-- The streams under the run key y and the late pad under the pair key. -/
def laid (h : Option (Handle G)) (rid : Dig) (R : Finset (Party G)) (y : Dig) (a b : Party G) (v : PairStreams × Pad) : Laid G :=
  (((y, nums h R a b), update v.1 .online v.2), (h, rid, (a, b), marks h R a b), v.1 .online)
def freed (role : Dig → Finset (Party G)) (j : Party G) (x : Entry G) : Reads G (Freed G) := do
  let y ← get (.show (runName x.2.2.1 x.1 (pairOf j x.2.1) (role x.1)))
  let v ← get (.flow x.2.2.1 x.1 j x.2.1 (role x.1) x.2.2.2); let w ← get (.flow x.2.2.1 x.1 x.2.1 j (role x.1) x.2.2.2)
  pure ((x.1, y), [laid x.2.2.1 x.1 (role x.1) y j x.2.1 v, laid x.2.2.1 x.1 (role x.1) y x.2.1 j w])
def sowed (j : Party G) (x : Seeded G) : Reads G (Dig × Dig × (Fin 4 → Stream)) := do
  let y ← get (.show (.inr (j, x.2))); let k ← get (.source (j, x.2)); let v ← get (.wide (j, x.2)); pure (y, k, v)
variable (W : Gear G) (s : Mid G)
def keysOf (j : Party G) : Low G (List ((Pr G × Handle G) × Dig)) :=
  (s.named.filter fun z => z.hidden ∧ (s.toChest.mate j (pairOf z.i z.j)).isSome).mapM fun z => ((pairOf z.i z.j, z.h), ·) <$> Chest.value peek z
def drawsOf (j : Party G) : Low G (List (Drawn G)) :=
  (s.vault.sources.filter (·.1 = j)).mapM fun x => do pure (⟨j, x.2, ← look (.drawn j x.2), ← look (.secret j x.2)⟩ : Drawn G)
def knownOf : Low G (List Dig) := (s.named.filter (¬ ·.hidden)).mapM (Chest.value peek)
def felled (j : Party G) (keys : List ((Pr G × Handle G) × Dig)) (f : List (Freed G)) (w : List (Dig × Dig × (Fin 4 → Stream))) (l : List (Drawn G)) (known : List Dig) : Mid G :=
  let k : Chest G := { s.toChest with
    vault := { s.vault with fallen := s.vault.fallen ++ [j], draws := s.vault.draws ++ l }
    ring := { s.ring with
      down := s.ring.down ++ [j]
      shown := s.ring.shown ++ (List.range s.ring.made.length).filter fun n => n ∉ s.ring.shown ∧ ∃ c ∈ s.ring.made[n]?, c.sender = j ∨ c.host = j }
    opened := s.opened ++ keys, flows := s.flows ++ (f.map (·.2)).flatten.map (·.1), lates := s.lates ++ (f.map (·.2)).flatten.map (·.2), wides := s.wides ++ w }
  { s with toChest := k, rks := f.map (·.1) ++ s.rks, clashed := s.clashed || known.any fun y => k.route y ≠ s.toChest.route y }
/-- The stream lies under a hidden run key, or under one that was hidden at its first use. -/
def Veiled (i j : Party G) (h : Option (Handle G)) (rid : Dig) (R : Finset (Party G)) : Prop :=
  i ∉ s.vault.fallen ∧ ¬ s.Barred rid R ∧ (j ∉ s.vault.fallen ∨ (s.entered W i j h rid R).toChest.Noted i j h rid)
def skeleton : (x : Svc G) → Mid G → Reads G (x.Ans × Mid G)
  | .fall j, s => if j ∈ s.vault.fallen then pure (s.toChest.store W j, s) else do
    let f ← (s.toChest.flowing j).mapM (freed s.toChest.role j); let w ← (s.asked.filter (·.1 = j)).mapM (sowed j)
    let k ← (keysOf s j).via (tr []); let l ← (drawsOf s j).via (tr []); let n ← (knownOf s).via (tr [])
    pure (s.toChest.store W j, felled s j k f w l n)
  | .wish i (.flow j h rid out R), s => if Veiled W s i j h rid R then
      let x := if out then (i, j) else (j, i); let s := s.entered W i j h rid R; let y := s.toChest.judge i j h rid
      (fun v => (v.1, { s with toChest := y.2 })) <$> get (.flow h rid x.1 x.2 R y.1)
    else (mid W true true false (.wish i (.flow j h rid out R)) s).via (tr s.names)
  | .wish i (.wide u th), s => if Refused s.vault i (.wide u th) ∨ s.Crossed th true then pure (0, s) else
      (fun y => (wideOf y, { s.note th true with asked := (i, u, th) :: s.asked })) <$> get (.wide (i, u, th))
  | .wish i (.old κ (.runKey j rid)), s =>
    (mid W true true false (.wish i (.old κ (.runKey j rid))) s).via (tr (@Mid.listed G i κ s (Bad.of s.vault.fallen.toFinset) j rid).names)
  | x, s => (mid W true true false x s).via (tr s.names)

/-! ## The part of the state that decides the reads -/
structure Part (G : Setup) where
  (kinds : List (Dig × Bool)) (names truth : Names G) (offs : List (Dig × Pr G × Option (Handle G))) (asked : List (Seeded G)) (roles : List (Dig × Finset (Party G)))
  (fallen : List (Party G)) (draws : List (Drawn G)) (opened : List ((Pr G × Handle G) × Dig)) (named : List (Named G)) (flows : List ((Dig × Labels G) × PairStreams))
  (lates : List ((Option (Handle G) × Dig × Pr G × Labels G) × Pad)) (wides : List (Dig × Dig × (Fin 4 → Stream)))
def part : Part G := ⟨s.kinds, s.names, s.truth, s.offs, s.asked, s.roles, s.vault.fallen, s.vault.draws, s.opened, s.named, s.flows, s.lates, s.wides⟩
def Part.role (c : Part G) (rid : Dig) : Finset (Party G) := (c.roles.lookup rid).getD ∅
def Part.used (c : Part G) : List (Name G) :=
  c.truth.map (fun z => runName z.2 z.1.1 z.1.2 (c.role z.1.1)) ++ c.offs.map (fun z => runName z.2.2 z.1 z.2.1 (c.role z.1)) ++ c.asked.map .inr
def Down (F : List (Party G)) : Name G → Prop | .inl k => Opened F k.2.2.1 | .inr k => k.1 ∈ F
def Part.closed (c : Part G) (k : Name G) : Prop := Down c.fallen k ∨ match k with | .inl k => c.names.lookup (k.2.1, k.2.2.1) ≠ none | .inr k => (k.2.2, false) ∈ c.kinds
def Part.book (c : Part G) (S : Shown G) (K : Keyring G) : Book G := ⟨c.used, c.closed, (c.names.lookup ·), (c.truth.lookup ·), (c.roles.lookup ·), S, K⟩
def tag : Name G → Dig | .inl k => k.2.1 | .inr k => k.2.2
def Part.Known (c : Part G) (y : Dig) : Rest G → Prop | .inl x => (c.flows.lookup (y, x)).isSome | .inr _ => (c.wides.lookup y).isSome
structure Good (c : Part G) (S : Shown G) (K : Keyring G) : Prop where
  (names : ∀ z ∈ c.names, (z.1.1, false) ∈ c.kinds) (kinds : ∀ k ∈ c.used, (tag k, true) ∈ c.kinds)
  (first : ∀ h rid p n, .inl (h, rid, p, n) ∈ c.used → c.names.lookup (rid, p) = none)
  (truth : ∀ z ∈ c.truth, c.truth.lookup z.1 = some z.2) (offs : ∀ z ∈ c.offs, c.truth.lookup (z.1, z.2.1) ≠ some z.2.2)
  (pairs : ∀ h rid p n, .inl (h, rid, p, n) ∈ c.used → p.1 ≤ p.2 ∧ c.roles.lookup rid = some (c.role rid)) (opened : ∀ z ∈ c.opened, Opened c.fallen z.1.1)
  (named : ∀ z ∈ c.named, z.hidden ∨ z.i ∈ c.fallen ∨ z.j ∈ c.fallen) (out : ∀ k ∈ c.used, Down c.fallen k → k ∈ S.map (·.1))
  (known : ∀ p ∈ S, ∀ x, fits p.1 x → c.Known p.2 x) (draws : ∀ z ∈ c.draws, z.i ∈ c.fallen)
  (late : ∀ q ∈ S, ∀ h rid a b R, q.1 = runName h rid (pairOf a b) R → (c.lates.lookup (h, rid, (a, b), marks h R a b)).isSome)
  (keys : ∀ q ∈ K, (c.wides.find? (·.2.1 = q.2)).isSome)
theorem used_inl {c : Part G} {h rid p n} : .inl (h, rid, p, n) ∈ c.used ↔ (((rid, p), h) ∈ c.truth ∨ (rid, p, h) ∈ c.offs) ∧ n = rising h (c.role rid) p := by
  simp only [Part.used, List.mem_append, List.mem_map, Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false, Prod.mk.injEq, or_and_right]
  exact or_congr ⟨fun ⟨z, m, e₁, e₂, e₃, e₄⟩ => by subst e₁ e₂ e₃ e₄; exact ⟨m, rfl⟩, fun m => ⟨_, m.1, rfl, rfl, rfl, m.2.symm⟩⟩
    ⟨fun ⟨z, m, e₁, e₂, e₃, e₄⟩ => by subst e₁ e₂ e₃ e₄; exact ⟨m, rfl⟩, fun m => ⟨_, m.1, rfl, rfl, rfl, m.2.symm⟩⟩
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
theorem plain_read (x : PairPoint) : Tidy Plain (fun _ => True) (Chest.read (G := G) peek x) := by obtain ⟨_ | _, _⟩ := x <;> exact one ⟨trivial, id⟩
theorem tidy_value (z : Named G) : Tidy Plain (fun _ => True) (Chest.value peek z) := (plain_read _).bind fun _ _ => (plain_read _).bind fun _ _ => trivial
/-- The oracle as honest code and the adversary meet it. -/
def pub (hid : Bool) : (x : Spot G) → Low G x.Ans := s.toChest.ask look peek hid fun x => look (.base x)
theorem answer_eq [Bad] (hid : Bool) : s.answer W hid false = pub s hid := by
  refine congrArg (s.toChest.ask look peek hid) (funext fun x => ?_)
  cases x with
  | cover l y v i => dsimp only; split <;> simp
  | markHash v j i y => dsimp only; split <;> simp
  | _ => rfl
/-- What a program may read beside plain cells: run keys under names that meet run, and late pads under keys that were shown. -/
structure Allowed (ok : At G → Prop) (run : Option (Handle G) → Dig → Pr G → Prop) : Prop where
  plain : ∀ z, Plain z → ok z
  own : ∀ o rid p n, run o rid p → Tidy ok (fun _ => True) (s.toChest.ownAt look peek true o p (.run rid n))
  route : ∀ y z, s.toChest.route y = some z → ∀ rid, run z.1 rid z.2 ∧ ∀ n, Tidy ok (fun _ => True) (s.toChest.late peek z.1 rid (facing (marks z.1) z.2 n) n)
/-- It may also read seeds of fallen parties, and points with no value that was set. -/
structure Asked (ok : At G → Prop) : Prop where
  seeds : ∀ z ∈ s.vault.draws, ∀ th, ok (seedsAt (z.i, z.s, th))
  streams : ∀ y n, s.flows.lookup (y, n) = none → ok (baseAt y (.inl n))
  source : ∀ y, s.wides.lookup y = none → ok (baseAt y (.inr ()))
  wide : ∀ y, s.wides.find? (·.2.1 = y) = none → ok (widerAt y)
variable {W s} {ok : At G → Prop} {run : Option (Handle G) → Dig → Pr G → Prop} (h : Allowed s ok run)
include h
theorem Allowed.owned (o R) (u : Keyed G) (c : ∀ rid p, u = .run rid p → run o rid p) : Tidy ok (fun _ => True) (s.toChest.own look peek true o R u) := by
  cases u
  exacts [h.own _ _ _ _ (c _ _ rfl), one (h.plain _ ⟨trivial, id⟩), one (h.plain _ ⟨trivial, id⟩)]
theorem Allowed.keyed (y u) : Tidy ok (fun _ => True) (pub s true (.keyed y u)) := by
  simp only [Flow.pub, Chest.ask, Vault.ask]
  cases e : s.toChest.route y with
  | none => exact one (h.plain _ ⟨trivial, id⟩)
  | some z => cases u; exacts [h.own _ _ _ _ (h.route y z e _).1, one (h.plain _ ⟨trivial, id⟩), one (h.plain _ ⟨trivial, id⟩)]
theorem Allowed.pub (k : Asked s ok) (x) : Tidy ok (fun _ => True) (pub s true x) := by
  have pl (z : At G) (u : Plain z) : Tidy ok (fun _ => True) (.ask z .ret) := one (h.plain z u)
  cases x with
  | keyed y u => exact h.keyed y u
  | draw => simp only [Flow.pub, Chest.ask, Vault.ask]; cases s.vault.fallen.find? _ <;> exact pl _ ⟨trivial, id⟩
  | nonce | secret => simp only [Flow.pub, Chest.ask, Vault.ask]; cases s.vault.draws.find? _; exacts [pl _ ⟨trivial, id⟩, .ite (pl _ ⟨trivial, id⟩) (pl _ ⟨trivial, id⟩)]
  | seeds y th i =>
    simp only [Flow.pub, Chest.ask, Vault.ask]
    cases e : s.vault.draws.find? _
    exacts [pl _ ⟨trivial, id⟩, .ite (one (k.seeds _ (List.mem_of_find?_eq_some e) th)) (pl _ ⟨trivial, id⟩)]
  | streams y n =>
    simp only [Flow.pub, Chest.ask, Vault.ask]
    cases e : s.flows.lookup (y, n)
    exacts [one (k.streams y n e), trivial]
  | _ => exact pl _ ⟨trivial, id⟩
theorem Allowed.pad (y rid n) : Tidy ok (fun _ => True) (s.toChest.more peek (.pad y rid n)) := by
  rw [Chest.more]; cases e : s.toChest.route y
  exacts [one (h.plain _ ⟨trivial, id⟩), (h.route y _ e rid).2 n]
theorem Allowed.more (k : Asked s ok) (x) : Tidy ok (fun _ => True) (s.toChest.more peek x) := by
  have pl (z : At G) (u : Plain z) : Tidy ok (fun _ => True) (.ask z .ret) := one (h.plain z u)
  cases x with
  | context => exact pl _ ⟨trivial, id⟩
  | half k y => exact (plain_read _).mono h.plain fun _ => id
  | coins => rw [Chest.more]; cases s.vault.draws.find? _; exacts [pl _ ⟨trivial, id⟩, .ite (pl _ ⟨trivial, id⟩) (pl _ ⟨trivial, id⟩)]
  | pad => exact h.pad ..
  | source y => rw [Chest.more]; cases e : s.wides.lookup y; exacts [one (k.source y e), trivial]
  | wide y => rw [Chest.more]; cases e : s.wides.find? _; exacts [one (k.wide y e), trivial]
theorem Allowed.using (i j o R) (u : Keyed G) (c : ∀ rid p, u = .run rid p → run o rid p) : Tidy ok (fun _ => True) (s.using W true i j o R u) := by
  rw [Mid.using, Chest.under_eq]; cases s.toChest.found W i j o
  exacts [h.owned o R u c, .ite (h.owned o R u c) (((tidy_value _).mono h.plain fun _ => id).bind fun y _ =>
    locked_ind (m := Low G) (fun _ p => Tidy ok (fun _ => True) p) (h.keyed y) o R u)]
theorem Allowed.padded (i j o R rid x) (c : Tidy ok (fun _ => True) (s.toChest.late peek o rid x (marks o R x.1 x.2))) :
    Tidy ok (fun _ => True) (s.toChest.padded W peek i j o R rid x) := by
  rw [Chest.padded_eq]; cases s.toChest.found W i j o
  exacts [c, .ite c (((tidy_value _).mono h.plain fun _ => id).bind fun y _ => h.pad ..)]
theorem Allowed.mark (i κ l j out v) : Tidy ok (fun _ => True) (s.mark W i κ l j out v) := h.using i j _ _ (.mark ..) nofun
theorem Allowed.echo (i κ j out v e) : Tidy ok (fun _ => True) (s.echo W i κ j out v e) := h.using i j _ _ (.echo ..) nofun
theorem Allowed.close [Bad] (i κ l v S last m) : Tidy ok (fun y => part y.2 = part s) (s.close W false i κ l v S last m) := by
  refine (Tidy.mapM (fun j => h.mark ..) _).bind fun give _ => (Tidy.mapM (fun j => h.mark ..) _).bind fun due _ => ?_
  have pad (t : Mid G) : Tidy ok (fun _ => True) ((t.held.lookup (l, v, i)).elim (look (G := G) (.base (.cover l (total due) v (number κ.new i)))) (pure ·.2)) := by
    cases t.held.lookup (l, v, i); exacts [one (h.plain _ ⟨trivial, id⟩), trivial]
  have hs : Tidy ok (fun _ => True) (((others S i).zip due).mapM fun y => look (G := G) (.base (.markHash v (number κ.new y.1) (number κ.new i) y.2))) :=
    Tidy.mapM (fun y : Party G × Mark => one (z := .inl (.inl (.base (.markHash v (number κ.new y.1) (number κ.new i) y.2)))) (h.plain _ ⟨trivial, id⟩)) _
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
  let _ := Bad.of s.vault.fallen.toFinset
  rcases x with z | x | x | z | _ | _ | ⟨i, x⟩
  · exact ⟨h.plain _ ⟨trivial, id⟩, fun _ => rfl⟩
  · show Tidy _ _ (_ <$> s.answer W true false x); rw [answer_eq]; exact (h.pub (k trivial) x).map _ fun _ => rfl
  · exact (h.more (k trivial) x).map _ fun _ => rfl
  · exact ⟨h.plain _ ⟨trivial, id⟩, fun _ => rfl⟩
  · exact rfl
  · exact c.elim
  refine .ite rfl ?_
  rcases x with ⟨κ, x⟩ | _ | ⟨u, t, j⟩ | _ | _ | _
  · cases x with
    | ora z => exact ⟨h.plain _ ⟨trivial, id⟩, fun _ => rfl⟩
    | hash | nonce => exact ⟨h.plain _ ⟨trivial, id⟩, fun _ => rfl⟩
    | pub x => show Tidy _ _ (_ <$> s.answer W true false (spot i κ x)); rw [answer_eq]; exact (h.pub (k trivial) _).map _ fun _ => rfl
    | seeds | runKey => exact c.elim
    | tag => exact (h.echo ..).map _ fun _ => rfl
    | check => exact .ite ((h.echo ..).map _ fun _ => rfl) rfl
    | close => exact .ite rfl (h.close ..)
    | due => exact .ite rfl ((Tidy.mapM (fun _ => h.mark ..) _).map _ fun _ => rfl)
    | expects => exact .ite rfl ((h.mark ..).map _ fun _ => rfl)
  · exact ⟨h.plain _ ⟨trivial, id⟩, fun _ => rfl⟩
  · show Tidy _ _ (_ <$> s.toChest.send W peek i u t j)
    unfold Chest.send; cases s.sends.lookup _
    exacts [⟨h.plain _ ⟨trivial, id⟩, fun _ => by show part _ = part _; dsimp only; split <;> rfl⟩, rfl]
  · exact c.elim
  · exact c.elim
  · exact ⟨h.plain _ ⟨trivial, id⟩, fun _ => rfl⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Flow
