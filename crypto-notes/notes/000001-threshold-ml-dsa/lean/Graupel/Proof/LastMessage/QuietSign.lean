import Graupel.Proof.LastMessage.QuietHanded
open Graupel.Proof Graupel.Proof.Sign Graupel.Proof.Up Graupel.Reductions
/-! # Graupel: the remaining layers pass moments and locks on, so each caller below the layer watch is quiet -/
noncomputable section
namespace Graupel.LastMessage
open Classical Finset Function Graupel.Proof.Games Common
open Graupel.Proof.Two.Up Graupel.Proof.Two.Up.Held
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Sign (Caps Output Top Mid Inner Batch Public InReply MidReply)
open Graupel.Reductions (toCore toInner)
open Graupel.Proof.Two.Sign (Engine)
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (C : Caps) (H : ℕ) (g : Bytes → Out) (pk : PK)

/-! ## Handovers -/
def exactHeld : (x : Held.Call S) → x.Reply → Prop | .sum x .., o => exactSum g pk x o | _, _ => True
/-- Moments and closes are calls that were made. -/
def Passed (made : Sums.Call → Prop) : Sums.Call → Prop
  | .moment x => made (.moment x)
  | .close τ l' => made (.close τ l')
  | _ => True
def Relayed (l : List (Ask S)) : Held.Call S → Prop | .sum x .. => Passed (fun x => ∃ r n, Ask.sum x r n ∈ l) x | _ => True
variable {g pk}
theorem does_bare {c : Held.Call S → Prop} (q d) : Does (sideOk (exactHeld g pk)) (onLeft c) (fun _ => True) (Held.bare R q d) := by
  have str (a b k) : Does (sideOk (exactHeld g pk)) (onLeft c) (fun _ => True) (Offsets.streams (m := Under S)
      (fun z => call (Sum.inr z)) a b k) := .each fun _ => by split_ifs; exacts [.ask trivial, trivial]
  cases q <;> simp only [Held.bare, Offsets.Setting.answer] <;> try trivial
  all_goals
    split
    · refine .ite (fun _ => (str ..).then fun _ => ?_) fun _ => .pure trivial
      first | exact (Does.sample _).then fun _ => .pure trivial | exact .pure trivial
    · exact .pure trivial
theorem quiet_held {B : Two.Up.Given S → Prog (Ask S) Ask.Reply Output} (i : Public E)
    (h : ∀ y, Stays (exactAsk g pk) (listed _) (fun o l => SparedSum g pk o fun x => ∃ r n, Ask.sum x r n ∈ l) (B (i, y)) []) :
    Stays (exactHeld g pk) (listed _) (fun o l => SparedSum g pk o fun x => ∃ r n, Call.sum (S := S) x r n ∈ l)
      ((toHeld R Output).run B i) [] := by
  have ora (z : Sign.Top) : Does (sideOk (exactHeld g pk)) (onLeft (Relayed ([] : List (Ask S)))) (fun _ => True)
    (Held.asked (.sum (.ora z) 0 0)) := .ask trivial
  refine Stays.lift (toHeld R Output) (fun _ _ => True) (fun l _ => Relayed l) (c₀ := Relayed [])
    ((ora _).then fun _ => (ora _).then fun _ => (ora _).then fun _ => (Does.sample _).then fun _ => ⟨h _, trivial, fun _ => id⟩)
    (fun x l s _ => ⟨Relayed (x :: l), .mono (P := fun r => exactAsk g pk x r.1) ?_ fun r u =>
      ⟨u, trivial, fun z hz => hz.elim (fun v => ?_) id⟩⟩)
    fun o l s u _ => ⟨_, rfl, fun l' hl f hf x m v ⟨_, _, p⟩ e ⟨_, _, q⟩ => u f hf x m v (hl _ p) e (hl _ q)⟩
  · cases x with
    | add e => exact .over (.ask (x := Sum.inl (Call.add e)) trivial) fun _ => trivial
    | sum y r n =>
      have go : Does (sideOk (exactHeld g pk)) (onLeft (Relayed (Ask.sum y r n :: l))) (fun r => exactSum g pk y r.1)
          ((·, s) <$> Held.asked (.sum y r (stored s.d r n))) :=
        .map (.call (x := Sum.inl (Call.sum y r _)) (by cases y <;> first | trivial | exact ⟨_, _, List.mem_cons_self ..⟩))
          fun _ u => u
      cases y <;> try exact go
      exact .ite (fun _ => go) fun _ => .pure trivial
    | hand q => exact .ite (fun _ => .pure trivial) fun _ => .over (does_bare ..) fun _ => trivial
    | list p ρ =>
      refine .ite (fun _ => (does_bare ..).then ?_) fun _ => .pure trivial
      rintro ⟨_ | ⟨k, _, _⟩, _⟩
      · exact .pure trivial
      refine .over ?_ fun _ => trivial
      cases s.y k
      exacts [.over (.ask (x := Sum.inl (Call.list ρ)) trivial) fun _ => trivial, .pure trivial]
  · rcases z with _ | ⟨_ | _ | _ | _ | _, _, _⟩ | _ <;> first
      | trivial | exact let ⟨r, n, m⟩ := v; ⟨r, n, List.mem_cons_of_mem _ m⟩

/-! ## Sums -/
/-- A try that waits keeps the name of its moment. -/
def Named {Y : Type} (t : Up.Tries Y) : Prop := ∀ τ h, t.stage τ = .picked h ∨ t.stage τ = .told h → h.x.τ = τ
theorem Named.put {Y : Type} {t t' : Up.Tries Y} (h : Named t) {τ y} (e : t'.stage = update t.stage τ y)
    (u : ∀ k, y = .picked k ∨ y = .told k → k.x.τ = τ) : Named t' := fun τ' k v => by
  rw [e] at v
  by_cases w : τ' = τ
  · subst w; rw [update_self] at v; exact u k v
  · rw [update_of_ne w] at v; exact h τ' k v
theorem does_serve {Q Y : Type} {V : Q → Type} {ok : (x : Q) → V x → Prop} {c : Q → Prop} (k : Up.Code V E Y)
    (S : Up.Setup E) (T) (x : Sums.Call) {t : Up.Tries Y} (n : Named t)
    (up : ∀ z, Does ok c (exactTop g pk z) (k.up z)) (piece : ∀ y, Does ok c (fun _ => True) (k.piece y))
    (shown : ∀ y α, x = .moment y → Does ok c (fun _ => True) (k.shown y α)) (told : ∀ h, Does ok c (fun _ => True) (k.told h))
    (closed : ∀ h l', x = .close h.x.τ l' → Does ok c (fun _ => True) (k.closed h l')) :
    Does ok c (fun r => exactSum g pk x r.1 ∧ Named r.2) (k.serve C S T x t) := by
  have any (z) : Does ok c (fun _ => True) (k.up z) := (up z).mono fun _ _ => trivial
  have hash (y) : Does ok c (fun _ => True) (hashing k.up y) := any (.inl (.inl (.inl (.h y))))
  cases x with
  | ora z => exact .map (up z) fun _ u => ⟨u, n⟩
  | more y =>
    simp only [Up.Code.serve]; split_ifs
    · exact (piece y).then fun _ => (any (.inl (.inr (.tau _)))).then fun _ => .over (.each fun _ =>
        (any (.inl (.inr (.name _ _)))).then fun y => any (.inl (.inr (.gen y)))) fun _ => ⟨trivial, n⟩
    · exact ⟨trivial, n⟩
  | moment y =>
    simp only [Up.Code.serve]; split
    · split_ifs
      · refine (shown y _ rfl).then fun r => ?_
        split
        · exact ⟨trivial, n.put rfl (by rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩))⟩
        · refine Does.then ((hash _).then fun _ => (hash _).then fun _ => trivial) fun _ => Does.then (Does.then (.each fun _ => hash _)
            fun _ => .over (.each fun _ => .over (hash _) fun _ => trivial) fun _ => trivial) fun o => ⟨trivial, n.put rfl ?_⟩
          cases o
          · rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
          · rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩); rfl
      · exact ⟨trivial, n⟩
    · exact ⟨trivial, n⟩
  | tell τ =>
    simp only [Up.Code.serve]; split
    · next h e => exact .over (told h) fun _ => ⟨trivial, n.put rfl (by rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩); exact n _ _ (.inl e))⟩
    · exact ⟨trivial, n⟩
  | close τ l' =>
    simp only [Up.Code.serve]; split
    · next h e => exact .over (closed h l' (by
        rw [n τ h (by revert e; cases t.stage τ <;> simp [Up.Stage.live])])) fun _ => ⟨trivial, n.put rfl (by rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩))⟩
    · exact ⟨trivial, n⟩
variable (g pk) in
def exactSign : (x : Sign.Call Sign.Top Batch) → Sign.Reply E x → Prop | .ora z, o => exactTop g pk z o | _, _ => True
variable (g pk) in
/-- The forged message does not have the μ of a moment whose try was locked. -/
def SparedUse (o : Output) (made : Sign.Use → Prop) : Prop :=
  ∀ f ∈ o, ∀ x m y, made (.moment x) → x.m = some m → made (.lock y) → y.τ = x.τ → muOf g pk f.1 ≠ muOf g pk m
def Called (made : Sums.Call → Prop) : Sign.Call Sign.Top Batch → Prop
  | .use (.moment y) => ∃ x, made (.moment x) ∧ y.τ = x.τ ∧ y.m = x.m
  | .use (.lock y) => ∃ l', made (.close y.τ l')
  | _ => True
theorem does_calling (S : Two.Up.Setup E) (T off) {made : Sums.Call → Prop} : let k := calling S T off
    let D {α : Type} (p : Up.Below E α) := Does (sideOk (exactSign g pk)) (onLeft (Called made)) (fun _ => True) p
    (∀ y α, made (.moment y) → D (k.shown y α)) ∧ (∀ h, D (k.told h)) ∧ ∀ h l', made (.close h.x.τ l') → D (k.closed h l') := by
  have ora (z : Sign.Top) : Does (sideOk (exactSign (E := E) g pk)) (onLeft (Called made)) (fun _ => True) (below (.ora z)) :=
    .ask trivial
  refine ⟨fun y α u => ?_, fun h => .over (.sample _) fun _ => trivial, fun h l' u => ?_⟩
  all_goals simp only [calling]; split_ifs
  · exact (Does.sample _).then fun _ => .over (.ask (x := Sum.inl (Sign.Call.use (.moment _))) ⟨y, u, rfl, rfl⟩) fun _ => trivial
  · trivial
  · refine Does.then (.each fun _ => ora _) fun _ => (Does.sample _).then fun _ => (Does.sample _).then fun _ =>
      (Does.ask (x := Sum.inl (Sign.Call.use (.lock _))) ⟨l', u⟩).then fun _ => (Does.sample _).then fun _ =>
        Does.then (.each fun _ => ?_) fun _ => trivial
    split_ifs; exacts [trivial, ora _]
  · trivial
theorem quiet_sign {B : Public E → Prog (Held.Call S) Held.Call.Reply Output} (i : Public E)
    (h : Stays (exactHeld g pk) (listed _) (fun o l => SparedSum g pk o fun x => ∃ r n, Call.sum (S := S) x r n ∈ l) (B i) []) :
    Stays (exactSign g pk) (listed _) (fun o l => SparedUse g pk o fun u => .use u ∈ l) ((toSign R C H Output).run B i) [] := by
  let J (l : List (Held.Call S)) := Called fun x => ∃ r n, Call.sum (S := S) x r n ∈ l
  have ora (l) (z : Sign.Top) : Does (sideOk (exactSign (E := E) g pk)) (onLeft (J l)) (exactTop g pk z) (below (.ora z)) :=
    .call (x := Sum.inl (Sign.Call.ora z)) trivial
  have any (z : Sign.Top) := (ora [] z).mono (P₁ := fun _ => True) fun _ _ => trivial
  refine Stays.lift (toSign R C H Output) (fun _ s => Named s.2.t) (fun l _ => J l) (c₀ := J [])
    ((any _).then fun _ => (any _).then fun _ => (any _).then fun _ => ⟨h, by rintro _ _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩), fun _ => id⟩)
    (fun x l s n => ⟨J (x :: l), .map (P := fun r => exactHeld g pk x r.1 ∧ Named r.2.t) ?_ fun r u =>
      ⟨u.1, u.2, fun z hz => hz.elim (fun v => ?_) id⟩⟩)
    fun o l s u _ => ⟨_, rfl, fun l' hl f hf x m y p e q τ => ?_⟩
  · cases x with
    | add e => refine ⟨trivial, ?_⟩; unfold State.add; split_ifs <;> exact n
    | sum y r off =>
      have k (r' f) := does_calling (g := g) (pk := pk) (R.at r') (added s.1 s.2.e) f
        (made := fun x => ∃ m n, Call.sum (S := S) x m n ∈ Call.sum y r off :: l)
      have mem {y'} (e : y = y') : ∃ r' n, Call.sum (S := S) y' r' n ∈ Call.sum y r off :: l := ⟨r, off, e ▸ List.mem_cons_self ..⟩
      exact .map (does_serve C (keeping (fun r f => calling (R.at r) (added s.1 s.2.e) f) r off) _ _ y n (ora _)
        (fun x => .over (.ask (x := Sum.inl (Sign.Call.more x)) trivial) fun _ => trivial)
        (fun x α e => .over ((k r off).1 x α (mem e)) fun _ => trivial)
        (fun h => (k h.y.2.1 h.y.2.2).2.1 ⟨h.x, h.α, h.name, h.c, h.y.1⟩)
        fun h l' e => (k h.y.2.1 h.y.2.2).2.2 ⟨h.x, h.α, h.name, h.c, h.y.1⟩ l' (mem e)) fun _ u => u
    | list ρ => exact .ite (fun _ => .over (.sample _) fun _ => ⟨trivial, n⟩) fun _ => ⟨trivial, n⟩
  · rcases z with _ | _ | _ | _ <;> try trivial
    · exact let ⟨x, ⟨r, n, m⟩, w⟩ := v; ⟨x, ⟨r, n, List.mem_cons_of_mem _ m⟩, w⟩
    · exact let ⟨x, r, n, m⟩ := v; ⟨x, r, n, List.mem_cons_of_mem _ m⟩
  · obtain ⟨x', a, b, d⟩ := hl _ p
    obtain ⟨v, w⟩ := hl _ q
    exact u f hf x' m v a (d ▸ e) (b ▸ τ ▸ w)

/-! ## The table and the labels -/
variable (g pk) in
def exactMid : (x : Sign.Call Mid Batch) → MidReply x → Prop
  | .ora (.inl (.inl (.h y))), o => Exact g pk y o
  | _, _ => True
def Used {Z Z' β β' : Type} (l : List (Sign.Call Z β)) : Sign.Call Z' β' → Prop | .use u => .use u ∈ l | _ => True
theorem Used.more {Z Z' β β' : Type} {l : List (Sign.Call Z β)} {z : Sign.Call Z' β'} (h : Used l z) (x) :
    Used (x :: l) z := by
  cases z; exacts [trivial, trivial, List.mem_cons_of_mem _ h]
theorem quiet_core {B : Sign.Caller E} (i : Sign.Given)
    (h : ∀ a b c, Stays (exactSign g pk) (listed _) (fun o l => SparedUse g pk o fun u => .use u ∈ l) (B ⟨i.1, i.2.2, a, b, c⟩) []) :
    Stays (exactMid g pk) (listed _) (fun o l => SparedUse g pk o fun u => .use u ∈ l) ((toCore E.toEngine).run B i) [] := by
  refine Stays.lift (toCore E.toEngine) (fun _ _ => True) (fun l _ => Used l) (c₀ := fun _ => False)
    (.over (.sample _) fun _ => ⟨h .., trivial, nofun⟩)
    (fun x l s _ => ⟨Used (x :: l), .mono (P := fun r => exactSign g pk x r.1) ?_ fun r u =>
      ⟨u, trivial, fun z hz => hz.elim (·.more x) id⟩⟩)
    fun o l s u _ => ⟨_, rfl, fun l' hl f hf x m y p e q => u f hf x m y (hl _ p) e (hl _ q)⟩
  rcases x with (z | z) | x | u
  · exact ⟨trivial, fun r v => by rcases z with ((_ | _) | _) | _ <;> exact v⟩
  · refine .over ?_ fun _ => trivial
    cases z <;> simp only [Sign.Plant.read] <;> split_ifs <;> first | trivial | exact .ask trivial
  · exact ⟨trivial, fun _ _ => trivial⟩
  · exact ⟨List.mem_cons_self .., fun _ _ => trivial⟩
theorem quiet_inner {B : Sign.Given → Prog (Sign.Call Mid Batch) MidReply Output} (i : Sign.Given)
    (h : Stays (exactMid g pk) (listed _) (fun o l => SparedUse g pk o fun u => .use u ∈ l) (B i) []) :
    Stays (exactInner g pk) (listed _) (fun o l => SparedUse g pk o fun u => .use u ∈ l) (toInner.run B i) [] := by
  refine Stays.lift toInner (fun _ _ => True) (fun l _ => Used l) (c₀ := fun _ => False) ⟨h, trivial, nofun⟩
    (fun x l s _ => ⟨Used (x :: l), .mono (P := fun r => exactMid g pk x r.1) ?_ fun r u =>
      ⟨u, trivial, fun z hz => hz.elim (·.more x) id⟩⟩)
    fun o l s u _ => ⟨_, rfl, fun l' hl f hf x m y p e q => u f hf x m y (hl _ p) e (hl _ q)⟩
  rcases x with (z | z) | x | u
  · exact ⟨trivial, fun r v => by rcases z with (_ | _) | _ <;> exact v⟩
  · refine .over ?_ fun _ => trivial
    unfold Sign.Marks.read; cases s z; exacts [.ask trivial, trivial]
  · refine ⟨trivial, fun r _ => ?_⟩
    cases r
    · trivial
    · exact .over ((Does.sample _).then fun _ => Does.then (.each fun _ => (Does.sample _).then fun _ =>
        .over (.over (.sample _) fun _ => trivial) fun _ => trivial) fun _ => trivial) fun _ => trivial
  · exact ⟨List.mem_cons_self .., fun _ _ => trivial⟩

/-! ## The record of names -/
theorem recorded {Z β : Type} (l : List (Sign.Call Z β)) : let s := l.foldr Record.note ⟨[], []⟩
    (∀ e ∈ s.opened, ∃ x, .use (.moment x) ∈ l ∧ x.τ = e.1 ∧ x.m = some e.2) ∧ ∀ τ ∈ s.locked, ∃ y, .use (.lock y) ∈ l ∧ y.τ = τ := by
  induction l with
  | nil => exact ⟨nofun, nofun⟩
  | cons z l ih =>
    have a e (h : e ∈ _) := (ih.1 e h).imp fun _ u => And.intro (List.mem_cons_of_mem z u.1) u.2
    have b e (h : e ∈ _) := (ih.2 e h).imp fun _ u => And.intro (List.mem_cons_of_mem z u.1) u.2
    rcases z with _ | _ | x | x
    exacts [⟨a, b⟩, ⟨a, b⟩, ⟨fun e h => (List.mem_append.1 h).elim (fun v => by
      obtain ⟨m, p, rfl⟩ := List.mem_map.1 v
      exact ⟨x, List.mem_cons_self .., rfl, Option.mem_toList.1 p⟩) (a e), b⟩,
      ⟨a, fun e h => (List.mem_cons.1 h).elim (fun v => ⟨x, List.mem_cons_self .., v.symm⟩) (b e)⟩]
theorem quiet_of {p : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Output}
    (h : Stays (exactInner g pk) (listed _) (fun o l => SparedUse g pk o fun u => .use u ∈ l) p []) :
    Keeps (exactInner g pk) Record.note (Spared g pk) p ⟨[], []⟩ := by
  refine h.keeps (n := Record.note) (s₀ := ⟨[], []⟩) fun o l u f hf e p q => ?_
  obtain ⟨x, a, b, d⟩ := (recorded l).1 e p
  obtain ⟨y, v, w⟩ := (recorded l).2 _ q
  exact u f hf x e.2 y a d v (w.trans b.symm)
attribute [local irreducible] Stays Keeps Layer.run
theorem silenced : Silenced := fun C H E S R N X g i => by
  let pk := key i.1 i.2.2
  have a (j : Two.Up.Given S) (e : (key j.1.rho j.1.T).encode = pk.encode) := quiet_watch (g := g) R X j e
  have b (j : Up.Table E × (Party → S.Share)) (e : j.1.pk.encode = pk.encode) :=
    quiet_control R N (B := (watch R C).run X) j (a _ e) e
  have c (j : Two.Up.Given S) (e : (key j.1.rho j.1.T).encode = pk.encode) :=
    quiet_handed R N (B := (Reductions.control R N C Output).run ((watch R C).run X)) j fun _ _ _ => b _ e
  have d (j : Public E) (e : (key j.rho j.T).encode = pk.encode) := quiet_sign R C H j (quiet_held R
    (B := (toHanded R N C Output).run ((Reductions.control R N C Output).run ((watch R C).run X)))
      j fun y => c (j, y) e)
  have e := quiet_inner i (quiet_core (B := caller R C H ((toHanded R N C Output).run
    ((Reductions.control R N C Output).run ((watch R C).run X)))) i fun x y z => d ⟨i.1, i.2.2, x, y, z⟩ rfl)
  exact quiet_of e
end Graupel.LastMessage
