import Glaze.Game.Proof.Keys.Plan
import MoulinUnaided.Proof.EngineWire.Twin
/-! # The code of a party ends well only if the responses pass -/
noncomputable section
namespace Glaze.Game.OnKeys
open Common Classical Finset
open Moulin.Engine (Setup Crs O Body PartyProg Steps Got Sent Port)
open MoulinUnaided.EngineWire (Quiet)
variable {G : Setup} {β γ : Type} {s : Crs G} {t : Moulin.Engine.Task G} {l : List (Body G)} {j : Fin G.n}

/-- The program sends neither the echo of toss 3 nor the last one, and its result meets `Q` with the replies so far. -/
inductive Pre (Q : List (Body G) → β → Prop) : List (Body G) → PartyProg G β → Prop
  | ret {l : List (Body G)} {a} : l ≠ [] → Q l a → Pre Q l (.ret a)
  | coin {l : List (Body G)} (n f) : l ≠ [] → (∀ i, Pre Q l (f i)) → Pre Q l (.coin n f)
  | draw {l : List (Body G)} (x f) : l ≠ [] → (∀ z, Pre Q l (f z)) → Pre Q l (.ask (.draw x) f)
  | send {l : List (Body G)} (m : Sent G) (f) : m.echo ≠ some .three → m.echo ≠ some .final → (∀ g : Got G, Pre Q (g.body :: l) (f g)) → Pre Q l (.ask (.send m) f)
variable {Q : List (Body G) → β → Prop} {Q' : List (Body G) → γ → Prop}
theorem Pre.bind {p : PartyProg G β} {f : β → PartyProg G γ} (h : Pre Q l p) (hf : ∀ l a, l ≠ [] → Q l a → Pre Q' l (f a)) : Pre Q' l (p >>= f) := by
  induction h with
  | ret a q => exact hf _ _ a q
  | coin n g a _ ih => exact .coin n _ a ih
  | draw x g a _ ih => exact .draw x _ a ih
  | send m g a b _ ih => exact .send m _ a b ih
theorem Pre.before {p : PartyProg G β} {f : β → PartyProg G (Option (Moulin.Engine.Kept G))} (h : Pre Q l p)
    (hf : ∀ l a, l ≠ [] → Q l a → Before s t l (f a)) : Before s t l (p >>= f) := by
  induction h with
  | ret a q => exact hf _ _ a q
  | coin n g a _ ih => exact .coin _ n _ a ih
  | draw x g a _ ih => exact .draw _ x _ a ih
  | send m g a b _ ih => exact .send _ m _ a b ih
/-- The same for steps that may fail. -/
def Pres (Q : List (Body G) → β → Prop) (l : List (Body G)) (p : Steps G β) : Prop := Pre (fun l a => ∀ b ∈ a, Q l b) l p.run
theorem Pres.bind {p : Steps G β} {f : β → Steps G γ} (h : Pres Q l p) (hf : ∀ l a, l ≠ [] → Q l a → Pres Q' l (f a)) : Pres Q' l (p >>= f) :=
  Pre.bind h fun l a n q => match a, q with
    | some a, q => hf l a n (q a rfl) | none, _ => .ret n nofun
theorem Pres.before {p : Steps G β} {f : β → Steps G (Moulin.Engine.Kept G)} (h : Pres Q l p)
    (hf : ∀ l a, l ≠ [] → Q l a → Before s t l (f a).run) : Before s t l (p >>= f).run :=
  Pre.before h fun l a n q => match a, q with
    | some a, q => hf l a n (q a rfl) | none, _ => .ret l n
theorem Pres.pure {a : β} (n : l ≠ []) (h : Q l a) : Pres Q l (pure a) := .ret n fun _ e => by cases e; exact h
theorem Pres.fail (n : l ≠ []) : Pres Q l (Alternative.failure : Steps G β) := .ret n nofun
theorem Pres.guard {p : Prop} {i : Decidable p} {f : Unit → Steps G γ} (n : l ≠ []) (h : p → Pres Q' l (f ())) :
    Pres Q' l (@guard _ _ p i >>= f) := by
  cases i with
  | isFalse _ => exact .ret n nofun
  | isTrue c => exact h c
theorem Pres.quiet {p : PartyProg G β} {f : β → Steps G γ} (h : Quiet p) (n : l ≠ []) (hf : ∀ a, Pres Q' l (f a)) :
    Pres Q' l (OptionT.lift p >>= f) := by
  induction h with
  | ret a => exact hf a
  | coin m g _ ih => exact .coin m _ n ih
  | draw x g _ ih => exact .draw x _ n ih
theorem Pres.send {m : Sent G} {f : Got G → Steps G γ} (a : m.echo ≠ some .three) (b : m.echo ≠ some .final)
    (h : ∀ r : Got G, Pres Q' (r.body :: l) (f r)) : Pres Q' l (OptionT.lift (Coin.call (Port.send m)) >>= f) := Pre.send m _ a b h
variable {D : Moulin.Engine.Scene G}
theorem pres_exchange {n : ℕ} {m : Sent G} {f : Got G × Moulin.Engine.Scene G → Steps G γ} (a : m.echo ≠ some .three) (b : m.echo ≠ some .final)
    (h : ∀ r : Got G, Pres Q' (r.body :: l) (f (r, { D with V := fun x => if x.step = n then r.body.ring x else D.V x }))) :
    Pres Q' l (D.exchange j n m >>= f) := by
  simp only [Moulin.Engine.Scene.exchange, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine Pres.send a b fun r => ?_
  refine Pres.guard (List.cons_ne_nil _ _) fun _ => ?_
  exact h r
/-- The scene holds the string, the task and the fields of the first reply. -/
def Holds (s : Crs G) (t : Moulin.Engine.Task G) (l : List (Body G)) (D : Moulin.Engine.Scene G) : Prop :=
  D.s.Ae = s.Ae ∧ D.s.ca = s.ca ∧ D.t = t ∧ ∀ x : Moulin.Engine.Field G, x.step = 1 → D.V x = (l.getLast?.getD {}).ring x
theorem last_cons (n : l ≠ []) (b : Body G) : (b :: l).getLast? = l.getLast? := by
  cases l; exacts [absurd rfl n, List.getLast?_cons_cons]
theorem Holds.took (h : Holds s t l D) (n : l ≠ []) (b : Body G) {k : ℕ} (hk : k ≠ 1) :
    Holds s t (b :: l) { D with V := fun x => if x.step = k then b.ring x else D.V x } :=
  ⟨h.1, h.2.1, h.2.2.1, fun x e => by rw [last_cons n]; exact (if_neg (by omega)).trans (h.2.2.2 x e)⟩
theorem pres_shows {v y} (p : Moulin.Engine.Rounds G β) (h seen) (n : l ≠ []) :
    Pres (fun l' _ => l'.getLast? = l.getLast?) l (D.shows j v y p h seen) := by
  induction p generalizing h seen l with
  | done b => exact .pure n rfl
  | step toss say u k ih =>
    rw [Moulin.Engine.Scene.shows]
    refine Pres.send (by dsimp only; split_ifs <;> simp) (by dsimp only; split_ifs <;> simp) fun r => .guard (List.cons_ne_nil _ _) fun _ => ?_
    rw [← last_cons n r.body]
    exact ih _ _ _ (List.cons_ne_nil _ _)
theorem pres_middle {v y lo} {r : Got G} (n : l ≠ []) (h : Holds s t l D) : Pres (fun l a => Holds s t l a.2) l (D.middle j v y lo r) := by
  unfold Moulin.Engine.Scene.middle
  refine (pres_shows _ _ _ n).bind ?_
  rintro l' ⟨_ | out, g, seen⟩ n' e
  · exact .fail n'
  refine Pre.coin _ _ n' fun c => Pre.send _ _ nofun nofun fun r => .ret (List.cons_ne_nil _ _) fun _ e' => ?_
  cases e'
  exact ⟨h.1, h.2.1, h.2.2.1, fun x c => by rw [last_cons n', e]; exact h.2.2.2 x c⟩
theorem pres_front (x m) (e₁ : D.s.Ae = s.Ae) (e₂ : D.s.ca = s.ca) (e₃ : D.t = t) : Pres (fun l F => Holds s t l F.D) [] (D.front j x m) := by
  unfold Moulin.Engine.Scene.front
  refine pres_exchange nofun nofun fun r1 => ?_
  have n1 : [r1.body] ≠ [] := List.cons_ne_nil _ _
  have h1 : Holds s t [r1.body] { D with V := fun x => if x.step = 1 then r1.body.ring x else D.V x } := ⟨e₁, e₂, e₃, fun x e => if_pos e⟩
  dsimp only
  refine .quiet (.family fun _ => .family fun _ => .elt (.drawn _)) n1 fun ga => .quiet .unif n1 fun c => pres_exchange nofun nofun fun r2 => ?_
  have n2 := List.cons_ne_nil r2.body [r1.body]
  have h2 := h1.took n1 r2.body (k := 2) nofun
  refine .guard n2 fun _ => .quiet .unif n2 fun u => .quiet (.family fun _ => .elt (.drawn _)) n2 fun pm => ?_
  refine Pres.bind (Q := fun l a => Holds s t l a.2) (.guard n2 fun _ => pres_exchange ?_ ?_ fun r3 => .guard (List.cons_ne_nil _ _) fun _ =>
    .pure (List.cons_ne_nil _ _) (h2.took n2 r3.body (k := 3) nofun)) ?_
  · dsimp only; split_ifs <;> simp
  · dsimp only; split_ifs <;> simp
  rintro l ⟨r3, D3⟩ n h
  refine (pres_middle n h).bind ?_
  rintro l ⟨k, D4⟩ n h
  exact .pure n h
theorem before_quiet {p : PartyProg G β} {f : β → Steps G (Moulin.Engine.Kept G)} (h : Quiet p) (n : l ≠ []) (hf : ∀ a, Before s t l (f a).run) :
    Before s t l (OptionT.lift p >>= f).run := by
  induction h with
  | ret a => exact hf a
  | coin m g _ ih => exact .coin _ m _ n ih
  | draw x g _ ih => exact .draw _ x _ n ih
theorem before_guard {p : Prop} {i : Decidable p} {f : Unit → Steps G (Moulin.Engine.Kept G)} (n : l ≠ []) (h : p → Before s t l (f ()).run) :
    Before s t l (@guard _ _ p i >>= f).run := by
  cases i with
  | isFalse _ => exact .ret l n
  | isTrue c => exact h c
theorem responds_guard {c : O} {p : Prop} {i : Decidable p} {f : Unit → Steps G (Moulin.Engine.Kept G)} (h : p → Responds s t l c (f ()).run) :
    Responds s t l c (@guard _ _ p i >>= f).run := by
  cases i with
  | isFalse _ => exact .ret
  | isTrue e => exact h e
theorem ends_guard {ok p : Prop} {i : Decidable p} {f : Unit → Steps G (Moulin.Engine.Kept G)} (h : p → Ends ok (f ()).run) :
    Ends ok (@guard _ _ p i >>= f).run := by
  cases i with
  | isFalse _ => exact .ret _ nofun
  | isTrue e => exact h e
/-- Test E5 on the scene after the last reply gives its part on the replies. -/
theorem tight (h : Holds s t l D) (n : l ≠ []) (b b' : Body G) (c : O) (hin : ∀ i e, Moulin.Engine.In 16 (b'.ring (.z (.rk i e))))
    (e5 : Moulin.Engine.Scene.E5 { D with V := fun x => if x.step = 8 then b'.ring x else if x.step = 6 then b.ring x else D.V x } c) :
    Tight s t (b :: l) c (fun j e => b'.ring (.z (.rk j e))) (b'.ring (.z .ck)) := by
  obtain ⟨e₁, e₂, rfl, e₄⟩ := h
  obtain ⟨h1, -, -, h2, h3, -⟩ := e5.1
  have line (x : Moulin.Engine.Field G) (e : x.step = 1) : fields (b :: l) x = D.V x := by
    rw [fields, if_neg (by omega), last_cons n, e₄ x e]
  refine ⟨fun i hi e => ⟨hin i e, (h1 i hi e).1, le_of_eq_of_le ?_ (h1 i hi e).2⟩, h2, le_of_eq_of_le ?_ h3⟩
  · simp only [Moulin.Engine.Scene.err, Moulin.Engine.Scene.b, Moulin.Engine.Scene.map, Moulin.Engine.Scene.plain, line (.line (.ua i e)) rfl, e₁]
    rfl
  · simp only [Moulin.Engine.Scene.err, Moulin.Engine.Scene.b, Moulin.Engine.Scene.map, Moulin.Engine.Scene.plain, line (.line .ca) rfl, e₂]
    rfl
theorem before_back {F : Moulin.Engine.Front G} {x m mw me} (n : l ≠ []) (h : Holds s t l F.D) :
    Before s t l (F.back j x m mw me Moulin.Engine.toss).run := by
  unfold Moulin.Engine.Front.back
  refine before_guard n fun _ => before_quiet (.family fun _ => .family fun _ => .elt (.interval _)) n fun cu =>
    before_quiet (.family fun _ => .family fun _ => .elt (.drawn _)) n fun ga => ?_
  simp only [Moulin.Engine.Scene.exchange, Moulin.Engine.Scene.finish, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine Before.send _ _ _ nofun nofun fun r6 => before_guard (List.cons_ne_nil _ _) fun _ => ?_
  refine Before.coin _ _ _ (List.cons_ne_nil _ _) fun c => Before.three _ _ _ rfl (List.cons_ne_nil _ _) fun r7 => ?_
  refine responds_guard fun _ => responds_guard fun _ => Responds.send _ _ rfl fun r8 => ends_guard fun g => ends_guard fun e => .ret _ fun _ => ?_
  exact tight h n _ _ _ (fun i e => (g (.z (.rk i e)) rfl).1) e.1
theorem shaped : Shaped := fun _ _ _ _ _ _ x _ _ _ =>
  (pres_front x _ rfl rfl rfl).before fun _ _ n h => before_quiet (.secrets ..) n fun _ => before_back n h

end Glaze.Game.OnKeys
