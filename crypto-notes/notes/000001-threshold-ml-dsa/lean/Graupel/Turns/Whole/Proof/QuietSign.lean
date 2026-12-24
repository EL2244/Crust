import Graupel.Proof.LastMessage.QuietSign
import Graupel.Proof.Top.KeyChain
import Graupel.Turns.Whole.Proof.QuietHanded
import Graupel.Turns.Whole.Proof.SignPlan
import Graupel.Turns.Whole.Statement.Layers.Masks
/-! Graupel with tokens: the remaining layers pass moments and locks on, so each caller below the layer watch is quiet. -/
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Tokens
open Classical Finset Function Graupel.Proof.Games Common
open Graupel.Proof.Two.Up.Tokens
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Sign (Caps Top)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Sign (Public)
open Graupel.Reductions (toCore toInner)
open Graupel.Proof.Two.Up.Tokens.Held (Rosters Ask Under State toHeld toSign calling keeping caller stored added)
open Graupel.LastMessage (Stays Keeps Does Quiet sideOk onLeft listed exactTop exactSign SparedUse key quiet_core quiet_inner quiet_of)
variable {E : Two.Sign.Engine} {S : Setup E} (R : Rosters S) (C : Caps) (H : ℕ) (g : Bytes → Out) (pk : PK)

/-! ## Handovers -/
def exactHeld : (x : Held.Call S) → x.Reply → Prop | .sum x .., o => exactSum g pk x o | _, _ => True
/-- Moments and closes are calls that were made. -/
def Passed (made : Up.Tokens.Sums.Call → Prop) : Up.Tokens.Sums.Call → Prop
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
theorem quiet_held {B : Up.Given S → Prog (Ask S) Ask.Reply Sign.Output} (i : Public E)
    (h : ∀ y, Stays (exactAsk g pk) (listed _) (fun o l => SparedSum g pk o fun x => ∃ r n, Ask.sum x r n ∈ l) (B (i, y)) []) :
    Stays (exactHeld g pk) (listed _) (fun o l => SparedSum g pk o fun x => ∃ r n, Held.Call.sum (S := S) x r n ∈ l)
      ((toHeld R Sign.Output).run B i) [] := by
  have ora (z : Sign.Top) : Does (sideOk (exactHeld g pk)) (onLeft (Relayed ([] : List (Ask S)))) (fun _ => True)
    (Held.asked (.sum (.ora z) 0 0)) := .ask trivial
  refine Stays.lift (toHeld R Sign.Output) (fun _ _ => True) (fun l _ => Relayed l) (c₀ := Relayed [])
    ((ora _).then fun _ => (ora _).then fun _ => (ora _).then fun _ => (Does.sample _).then fun _ => ⟨h _, trivial, fun _ => id⟩)
    (fun x l s _ => ⟨Relayed (x :: l), .mono (P := fun r => exactAsk g pk x r.1) ?_ fun r u =>
      ⟨u, trivial, fun z hz => hz.elim (fun v => ?_) id⟩⟩)
    fun o l s u _ => ⟨_, rfl, fun l' hl f hf x m v ⟨_, _, p⟩ e ⟨_, _, q⟩ => u f hf x m v (hl _ p) e (hl _ q)⟩
  · cases x with
    | add e => exact .over (.ask (x := Sum.inl (Held.Call.add e)) trivial) fun _ => trivial
    | sum y r n =>
      have go : Does (sideOk (exactHeld g pk)) (onLeft (Relayed (Ask.sum y r n :: l))) (fun r => exactSum g pk y r.1)
          ((·, s) <$> Held.asked (.sum y r (stored s.d r n))) :=
        .map (.call (x := Sum.inl (Held.Call.sum y r _)) (by cases y <;> first | trivial | exact ⟨_, _, List.mem_cons_self ..⟩))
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
      exacts [.over (.ask (x := Sum.inl (Held.Call.list ρ)) trivial) fun _ => trivial, .pure trivial]
    | token r i n => exact .over (.sample _) fun _ => trivial
  · rcases z with _ | ⟨_ | _ | _ | _ | _ | _ | _, _, _⟩ | _ <;> first
      | trivial | exact let ⟨r, n, m⟩ := v; ⟨r, n, List.mem_cons_of_mem _ m⟩

/-! ## Sums -/
/-- A try that waits for its lock keeps the name of its moment. -/
def Named {Y : Type} (t : Tries Y) : Prop := ∀ τ h, t.stage τ = .picked h ∨ t.stage τ = .told h → h.x.τ = τ
theorem Named.put {Y : Type} {t t' : Tries Y} (h : Named t) {τ y} (e : t'.stage = update t.stage τ y)
    (u : ∀ k, y = .picked k ∨ y = .told k → k.x.τ = τ) : Named t' := fun τ' k v => by
  rw [e] at v
  by_cases w : τ' = τ
  · subst w; rw [update_self] at v; exact u k v
  · rw [update_of_ne w] at v; exact h τ' k v
theorem does_serve {Q Y : Type} {V : Q → Type} {ok : (x : Q) → V x → Prop} {c : Q → Prop} (k : Up.Tokens.Code V E Y)
    (S : Up.Setup E) (T) (x : Up.Tokens.Sums.Call) {t : Tries Y} (n : Named t)
    (up : ∀ z, Does ok c (exactTop g pk z) (k.up z)) (piece : ∀ y, Does ok c (fun _ => True) (k.piece y))
    (shown : ∀ y α, x = .moment y → Does ok c (fun _ => True) (k.shown y α)) (drawn : ∀ y, Does ok c (fun _ => True) (k.drawn y))
    (told : ∀ h, Does ok c (fun _ => True) (k.told h))
    (closed : ∀ h l', x = .close h.x.τ l' → Does ok c (fun _ => True) (k.closed h l'))
    (tests : ∀ τ e y, Does ok c (fun _ => True) (k.tests τ e y)) (responds : ∀ h z, Does ok c (fun _ => True) (k.responds h z)) :
    Does ok c (fun r => exactSum g pk x r.1 ∧ Named r.2) (k.serve C S T x t) := by
  have any (z) : Does ok c (fun _ => True) (k.up z) := (up z).mono fun _ _ => trivial
  have hash (y) : Does ok c (fun _ => True) (hashing k.up y) := any (.inl (.inl (.inl (.h y))))
  cases x with
  | ora z => exact .map (up z) fun _ u => ⟨u, n⟩
  | more y =>
    simp only [Up.Tokens.Code.serve]; split_ifs
    · exact (piece y).then fun _ => (any (.inl (.inr (.tau _)))).then fun _ => .over (.each fun _ =>
        (any (.inl (.inr (.name _ _)))).then fun y => any (.inl (.inr (.gen y)))) fun _ => ⟨trivial, n⟩
    · exact ⟨trivial, n⟩
  | moment y =>
    simp only [Up.Tokens.Code.serve]; split
    · split_ifs
      · refine (shown y _ rfl).then fun r => (drawn y).then fun tk => ?_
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
    simp only [Up.Tokens.Code.serve]; split
    · next h e => exact .over (told h) fun _ => ⟨trivial, n.put rfl (by rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩); exact n _ _ (.inl e))⟩
    · exact ⟨trivial, n⟩
  | close τ l' =>
    simp only [Up.Tokens.Code.serve]; split
    · next h e => exact .over (closed h l' (by rw [n _ _ (.inr e)])) fun _ => ⟨trivial, n.put rfl (by rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩))⟩
    · exact ⟨trivial, n⟩
  | verdict τ j y =>
    simp only [Up.Tokens.Code.serve]; split
    · exact .ite (fun _ => .ite (fun _ => .over (tests ..) fun _ => ⟨trivial, n⟩) fun _ => ⟨trivial, n⟩) fun _ => ⟨trivial, n⟩
    · exact ⟨trivial, n⟩
  | respond τ =>
    simp only [Up.Tokens.Code.serve]; split
    · exact .over (responds ..) fun _ => ⟨trivial, n.put rfl (by rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩))⟩
    · exact .over (responds ..) fun _ => ⟨trivial, n.put rfl (by rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩))⟩
    · exact .over (responds ..) fun _ => ⟨trivial, n.put rfl (by rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩))⟩
    · exact ⟨trivial, n⟩
variable (g pk) in
def exactTokens : (x : Sign.Tokens.Call) → x.Reply E → Prop | .ora z, o => exactTop g pk z o | _, _ => True
variable (g pk) in
/-- The forged message does not have the μ of a moment whose lock was asked for. -/
def SparedTokens (o : Sign.Output) (l : List Sign.Tokens.Call) : Prop :=
  ∀ f ∈ o, ∀ x A j m y, .moment x A j ∈ l → x.m = some m → .lock y ∈ l → y.τ = x.τ → muOf g pk f.1 ≠ muOf g pk m
def Called (made : Up.Tokens.Sums.Call → Prop) : Sign.Tokens.Call → Prop
  | .moment y .. => ∃ x, made (.moment x) ∧ y.τ = x.τ ∧ y.m = x.m
  | .lock y => ∃ l', made (.close y.τ l')
  | _ => True
theorem does_calling (S : Setup E) (T off) {made : Up.Tokens.Sums.Call → Prop} : let k := calling S T off
    let D {α : Type} (p : Up.Tokens.Below E α) := Does (sideOk (exactTokens g pk)) (onLeft (Called made)) (fun _ => True) p
    (∀ y α, made (.moment y) → D (k.shown y α)) ∧ (∀ y, D (k.drawn y)) ∧ (∀ h, D (k.told h)) ∧
      (∀ h l', made (.close h.x.τ l') → D (k.closed h l')) ∧ (∀ τ e y, D (k.tests τ e y)) ∧ ∀ h z, D (k.responds h z) := by
  have ora (z : Sign.Top) : Does (sideOk (exactTokens (E := E) g pk)) (onLeft (Called made)) (fun _ => True) (below (.ora z)) :=
    .ask trivial
  refine ⟨fun y α u => ?_, fun y => .each fun _ => .ite (fun _ => .sample _) fun _ => .pure trivial,
    fun h => .over (.sample _) fun _ => trivial, fun h l' u => ?_,
    fun τ _ y => .over (.ask (x := Sum.inl (Sign.Tokens.Call.test τ y)) trivial) fun _ => trivial,
    fun h z => .ite (fun _ => .pure trivial) fun _ => .over (.sample _) fun _ => trivial⟩
  all_goals simp only [calling]; split_ifs
  · exact (Does.sample _).then fun _ => .over (.ask (x := Sum.inl (Sign.Tokens.Call.moment ..)) ⟨y, u, rfl, rfl⟩) fun _ => trivial
  · trivial
  · exact Does.then (.each fun _ => ora _) fun _ => (Does.sample _).then fun _ =>
      (Does.ask (x := Sum.inl (Sign.Tokens.Call.lock _)) ⟨l', u⟩).then fun _ => trivial
  · trivial
theorem quiet_sign {B : Public E → Prog (Held.Call S) Held.Call.Reply Sign.Output} (i : Public E)
    (h : Stays (exactHeld g pk) (listed _) (fun o l => SparedSum g pk o fun x => ∃ r n, Held.Call.sum (S := S) x r n ∈ l) (B i) []) :
    Stays (exactTokens g pk) (listed _) (SparedTokens g pk) ((toSign R C H Sign.Output).run B i) [] := by
  let J (l : List (Held.Call S)) := Called fun x => ∃ r n, Held.Call.sum (S := S) x r n ∈ l
  have ora (l) (z : Sign.Top) : Does (sideOk (exactTokens (E := E) g pk)) (onLeft (J l)) (exactTop g pk z) (below (.ora z)) :=
    .call (x := Sum.inl (Sign.Tokens.Call.ora z)) trivial
  have any (z : Sign.Top) := (ora [] z).mono (P₁ := fun _ => True) fun _ _ => trivial
  refine Stays.lift (toSign R C H Sign.Output) (fun _ s => Named s.2.t) (fun l _ => J l) (c₀ := J [])
    ((any _).then fun _ => (any _).then fun _ => (any _).then fun _ => ⟨h, by rintro _ _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩), fun _ => id⟩)
    (fun x l s n => ⟨J (x :: l), .map (P := fun r => exactHeld g pk x r.1 ∧ Named r.2.t) ?_ fun r u =>
      ⟨u.1, u.2, fun z hz => hz.elim (fun v => ?_) id⟩⟩)
    fun o l s u _ => ⟨_, rfl, fun l' hl f hf x A j m y p e q τ => ?_⟩
  · cases x with
    | add e => refine ⟨trivial, ?_⟩; unfold State.add; split_ifs <;> exact n
    | sum y r off =>
      have k (r' f) := does_calling (g := g) (pk := pk) (R.at r') (added s.1 s.2.e) f
        (made := fun x => ∃ m n, Held.Call.sum (S := S) x m n ∈ Held.Call.sum y r off :: l)
      have mem {y'} (e : y = y') : ∃ r' n, Held.Call.sum (S := S) y' r' n ∈ Held.Call.sum y r off :: l :=
        ⟨r, off, e ▸ List.mem_cons_self ..⟩
      exact .map (does_serve C (keeping (fun r f => calling (R.at r) (added s.1 s.2.e) f) r off) _ _ y n (ora _)
        (fun x => .over (.ask (x := Sum.inl (Sign.Tokens.Call.more x)) trivial) fun _ => trivial)
        (fun x α e => .over ((k r off).1 x α (mem e)) fun _ => trivial) (k r off).2.1
        (fun h => (k h.y.2.1 h.y.2.2).2.2.1 ⟨h.x, h.α, h.name, h.c, h.tk, h.y.1⟩)
        (fun h l' e => (k h.y.2.1 h.y.2.2).2.2.2.1 ⟨h.x, h.α, h.name, h.c, h.tk, h.y.1⟩ l' (mem e)) (k r off).2.2.2.2.1
        fun h => (k h.y.2.1 h.y.2.2).2.2.2.2.2 ⟨h.x, h.α, h.name, h.c, h.tk, h.y.1⟩) fun _ u => u
    | list ρ => exact .ite (fun _ => .over (.sample _) fun _ => ⟨trivial, n⟩) fun _ => ⟨trivial, n⟩
  · rcases z with _ | _ | _ | _ | _ <;> try trivial
    · exact let ⟨x, ⟨r, n, m⟩, w⟩ := v; ⟨x, ⟨r, n, List.mem_cons_of_mem _ m⟩, w⟩
    · exact let ⟨x, r, n, m⟩ := v; ⟨x, r, n, List.mem_cons_of_mem _ m⟩
  · obtain ⟨x', a, b, d⟩ := hl _ p
    obtain ⟨v, w⟩ := hl _ q
    exact u f hf x' m v a (d ▸ e) (b ▸ τ ▸ w)

/-! ## The signer with tokens -/
theorem quiet_masks {B : Sign.Tokens.Caller E} (i : Public E)
    (h : Stays (exactTokens g pk) (listed _) (SparedTokens g pk) (B i) []) :
    Stays (exactTokens g pk) (listed _) (SparedTokens g pk) ((Sign.Tokens.ownMasks E).run B i) [] := by
  refine Stays.lift (Sign.Tokens.ownMasks E) (fun _ _ => True) (fun l _ z => z ∈ l) (c₀ := fun _ => False) ⟨h, trivial, nofun⟩
    (fun x l s _ => ⟨(· = x), .mono (P := fun r => exactTokens g pk x r.1) ?_ fun r u =>
      ⟨u, trivial, fun z hz => hz.elim (List.mem_cons_of_mem _) fun e => e ▸ List.mem_cons_self ..⟩⟩)
    fun o l s u _ => ⟨_, rfl, fun l' hl f hf x A j m y p e q => u f hf x A j m y (hl _ p) e (hl _ q)⟩
  rcases x with ((((_ | _) | _) | _) | _) | _ | _ | _ | _ <;> first | exact ⟨rfl, fun _ v => v⟩ | exact ⟨trivial, fun _ _ => trivial⟩
/-- A moment or a lock below names the attempt and the message of a call above. -/
def Asked (l : List Sign.Tokens.Call) : Sign.Call Sign.Top Sign.Batch → Prop
  | .use (.moment y) => ∃ A j, .moment y A j ∈ l
  | .use (.lock y) => ∃ x, .lock x ∈ l ∧ x.τ = y.τ
  | _ => True
theorem quiet_tokens {B : Sign.Tokens.Caller E} (i : Public E)
    (h : Stays (exactTokens g pk) (listed _) (SparedTokens g pk) (B i) []) :
    Stays (exactSign g pk) (listed _) (fun o l => SparedUse g pk o fun u => .use u ∈ l)
      ((Sign.Tokens.toTokens E none).run B i) [] := by
  refine Stays.lift (Sign.Tokens.toTokens E none) (fun _ _ => True) (fun l _ => Asked l) (c₀ := fun _ => False)
    ⟨h, trivial, nofun⟩
    (fun x l s _ => ⟨Asked (x :: l), .mono (P := fun r => exactTokens g pk x r.1) ?_ fun r u =>
      ⟨u, trivial, fun z hz => hz.elim (fun v => ?_) id⟩⟩)
    fun o l s u _ => ⟨_, rfl, fun l' hl f hf x m y p e q τ => ?_⟩
  · obtain ⟨e, up⟩ := s
    rcases x with z | x | ⟨x, A, j⟩ | x | ⟨τ, x⟩
    · exact ⟨trivial, fun _ v => v⟩
    · exact ⟨trivial, fun _ _ => trivial⟩
    · refine ⟨⟨A, j, List.mem_cons_self ..⟩, fun r _ => ?_⟩
      cases r
      exacts [trivial, .over (.sample _) fun _ => trivial]
    · simp only [Sign.Tokens.toTokens]; split
      · split_ifs
        exacts [⟨⟨x, List.mem_cons_self .., rfl⟩, fun _ _ => trivial⟩, trivial]
      · trivial
    · simp only [Sign.Tokens.toTokens]; split
      · next o _ =>
        refine .ite (fun _ => trivial) fun _ => .ite (fun _ => trivial) fun _ => ?_
        cases o.y
        exacts [trivial, ⟨trivial, fun _ _ => trivial⟩]
      · trivial
  · rcases z with _ | _ | _ | _ <;> try trivial
    · exact let ⟨A, j, m⟩ := v; ⟨A, j, List.mem_cons_of_mem _ m⟩
    · exact let ⟨y, m, w⟩ := v; ⟨y, List.mem_cons_of_mem _ m, w⟩
  · obtain ⟨A, j, a⟩ := hl _ p
    obtain ⟨y', b, d⟩ := hl _ q
    refine u f ?_ x A j m y' a e b (d.trans τ)
    split_ifs at hf
    exacts [(nomatch hf), (nomatch hf), hf]
/-- Each caller that the layers from watch down to toInner make is quiet. -/
def Silenced : Prop := ∀ (C : Caps) H (E : Two.Sign.Engine) (S : Setup E) (R : Rosters S) (N : Links S)
  (X : Up.Given S → Prog (Call C S) Call.Reply Sign.Output),
  Quiet (Sign.Tokens.fresh E none ((Sign.Tokens.ownMasks E).run
    (caller R C H ((toHanded R N C _).run ((control R N C _).run ((watch R C).run X))))))
attribute [local irreducible] Stays Keeps Layer.run
theorem silenced : Silenced := fun C H E S R N X g i => by
  let pk := key i.1 i.2.2
  have a (j : Up.Given S) (e : (key j.1.rho j.1.T).encode = pk.encode) := quiet_watch (g := g) R X j e
  have b (j : Up.Table E × (Graupel.Party → S.Share)) (e : j.1.pk.encode = pk.encode) :=
    quiet_control R N (B := (watch R C).run X) j (a _ e) e
  have c (j : Up.Given S) (e : (key j.1.rho j.1.T).encode = pk.encode) :=
    quiet_handed R N (B := (control R N C Sign.Output).run ((watch R C).run X)) j fun _ _ _ => b _ e
  have d (j : Public E) (e : (key j.rho j.T).encode = pk.encode) := quiet_tokens j (quiet_masks j (quiet_sign R C H j (quiet_held R
    (B := (toHanded R N C Sign.Output).run ((control R N C Sign.Output).run ((watch R C).run X)))
      j fun y => c (j, y) e)))
  have e := quiet_inner i (quiet_core (B := (Sign.Tokens.toTokens E none).run ((Sign.Tokens.ownMasks E).run (caller R C H
    ((toHanded R N C Sign.Output).run ((control R N C Sign.Output).run ((watch R C).run X)))))) i fun x y z => d ⟨i.1, i.2.2, x, y, z⟩ rfl)
  exact quiet_of e

/-! ## Hints -/
variable (N : Links S)
theorem hinted_watch {X} (few : ∀ i, Leaves Key.Hinted (X i)) (i) : Leaves Key.Hinted ((watch R C).run X i) := by
  refine Key.leaves_run _ few (fun o s h => ?_) i
  cases o with
  | none => exact h
  | some f => exact Hop.leaves_map _ fun _ => by split_ifs; exacts [nofun, h]
theorem hinted_handed {X} (few : ∀ i, Leaves Key.Hinted (X i)) (i) :
    Leaves Key.Hinted ((toHanded R N C _).run ((control R N C _).run X) i) := by
  have b (i) : Leaves (fun o : Sign.Output × _ => Key.Hinted o.1) ((control R N C _).run X i) := by
    refine Key.leaves_run _ few (fun _ _ h => ?_) i; exact h
  refine Key.leaves_run _ b (fun _ _ h => ?_) i; exact h
theorem hinted_caller {X} (few : ∀ i, Leaves Key.Hinted (X i)) (i) : Leaves Key.Hinted (caller R C H X i) :=
  Key.leaves_run (P := Key.Hinted) (toSign R C H _) (Key.leaves_run (toHeld R _) few fun _ _ h => h) (fun _ _ h => h) i
theorem hinted_tokens {X} (few : ∀ i, Leaves Key.Hinted (X i)) (i) :
    Leaves Key.Hinted ((Sign.Tokens.toTokens E none).run X i) := by
  refine Key.leaves_run _ few (fun o s h => ?_) i
  show Key.Hinted (if _ then _ else if _ then _ else _)
  split_ifs
  exacts [nofun, nofun, h]
theorem hinted_fresh {X} (few : ∀ i, Leaves Key.Hinted (X i)) (i) :
    Leaves Key.Hinted (Sign.Tokens.fresh E none ((Sign.Tokens.ownMasks E).run X) i) :=
  Key.leaves_run (P := Key.Hinted) toInner (Key.leaves_run (toCore _)
    (hinted_tokens (Key.leaves_run (Sign.Tokens.ownMasks E) few fun _ _ h => h)) fun _ _ h => h) (fun _ _ h => h) i
end Graupel.Proof.Two.Whole.Wide.Tokens
