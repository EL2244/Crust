import Graupel.Adaptive.Keygen.Proof.NetBack.Plan
import Graupel.Adaptive.Keygen.Proof.Net.Transport
/-! # Reading the rows: what the code of a party keeps, along its replies -/
noncomputable section
namespace Moulin.Engine.Reading
open Classical Finset Function _root_.Common
open Graupel.Keygen.Program (layout steps listed form)
variable {G : Setup} {α β : Type}

/-! ## A relation along the replies -/
/-- Each end of p meets I on the bodies of all replies, newest first, if no reply opens a fourth toss. -/
def Holds (I : List (Body G) → α → Prop) : PartyProg G α → List (Body G) → Prop
  | .ret a, l => I l a
  | .coin _ k, l => ∀ i, Holds I (k i) l
  | .ask (.draw _) k, l => ∀ z, Holds I (k z) l
  | .ask (.send _) k, l => ∀ r : Got G, r.g = 0 → Holds I (k r) (r.body :: l)
/-- The same for the end or the next message of a step. -/
def Next (I : List (Body G) → α → Prop) (l : List (Body G)) : α ⊕ Sent G × (Got G → PartyProg G α) → Prop
  | .inl a => I l a
  | .inr y => ∀ r : Got G, r.g = 0 → Holds I (y.2 r) (r.body :: l)
variable {I I' : List (Body G) → α → Prop} {J : List (Body G) → β → Prop} {p : PartyProg G α} {l : List (Body G)}
theorem Holds.advance (e : Holds I p l) (t : List ℕ) : ∀ y ∈ (Graupel.Adaptive.Keygen.NetBack.advance p t).support, Next I l y.1 := by
  induction p generalizing t with
  | ret a => intro y hy; rw [(PMF.mem_support_pure_iff ..).1 hy]; exact e
  | coin n k ih => intro y hy; obtain ⟨i, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy; exact ih i (e i) _ y hy
  | ask x k ih =>
    intro y hy
    cases x with
    | draw d =>
      obtain ⟨z, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      obtain ⟨u, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      exact ih z (e z) _ y hy
    | send m => rw [(PMF.mem_support_pure_iff ..).1 hy]; exact e
theorem Holds.bind {f : α → PartyProg G β} (e : Holds I p l) (h : ∀ l a, I l a → Holds J (f a) l) : Holds J (p >>= f) l := by
  induction p generalizing l with
  | ret a => exact h _ _ e
  | coin n k ih => exact fun i => ih i (e i)
  | ask x k ih =>
    cases x with
    | draw d => exact fun z => ih z (e z)
    | send m => exact fun r g => ih r (e r g)
/-- A program adds replies to the list. -/
theorem Holds.grows (p : PartyProg G α) (l : List (Body G)) : Holds (fun l' _ => l <:+ l') p l := by
  suffices ∀ l', l <:+ l' → Holds (fun l' _ => l <:+ l') p l' from this l List.suffix_rfl
  induction p with
  | ret a => exact fun _ => id
  | coin n k ih => exact fun l' e i => ih i l' e
  | ask x k ih =>
    cases x with
    | draw d => exact fun l' e z => ih z l' e
    | send m => exact fun l' e r _ => ih r _ (e.trans (List.suffix_cons ..))
theorem Holds.quiet (q : Quiet p) (l : List (Body G)) : Holds (fun l' _ => l' = l) p l := by
  induction p with
  | ret a => exact rfl
  | coin n k ih => exact fun i => ih i (q i)
  | ask x k ih =>
    cases x with
    | draw d => exact fun z => ih z (q.2 z)
    | send m => exact absurd q.1 (by simp)
/-- The same for code that may stop. -/
def Keeps (I : List (Body G) → α → Prop) (p : Steps G α) (l : List (Body G)) : Prop := Holds (fun l o => ∀ a ∈ o, I l a) p.run l
namespace Keeps
theorem pure {a : α} (e : I l a) : Keeps I (pure a) l := fun _ m => Option.some.inj (Option.mem_def.1 m) ▸ e
theorem failure : Keeps I failure l := fun _ m => nomatch m
theorem bind {p : Steps G α} {f : α → Steps G β} (e : Keeps I p l) (h : ∀ l a, I l a → Keeps J (f a) l) : Keeps J (p >>= f) l :=
  Holds.bind e fun l o m => by
    cases o with
    | none => exact fun _ m => nomatch m
    | some a => exact h l a (m a rfl)
theorem lift (e : Holds I p l) : Keeps I (OptionT.lift p) l := e.bind fun _ _ m => pure m
theorem still {f : α → Steps G β} (q : Quiet p) (h : ∀ a, Keeps J (f a) l) : Keeps J (OptionT.lift p >>= f) l :=
  (lift (.quiet q l)).bind fun _ a e => e ▸ h a
theorem grows (p : Steps G α) (l) : Keeps (fun l' _ => l <:+ l') p l := by
  have := (Holds.grows p.run l).bind (J := fun l' (o : Option α) => ∀ a ∈ o, l <:+ l') (f := Pure.pure) fun _ _ m _ _ => m
  rwa [bind_pure] at this
theorem guard {P : Prop} {_ : Decidable P} {f : Unit → Steps G β} (h : Keeps J (f ()) l) : Keeps J (guard P >>= f) l := by
  refine bind (I := fun l' _ => l' = l) ?_ fun _ _ e => e ▸ h
  unfold _root_.guard
  split
  exacts [pure rfl, failure]
theorem send (m : Sent G) {f : Got G → Steps G β} (h : ∀ r : Got G, r.g = 0 → Keeps J (f r) (r.body :: l)) :
    Keeps J (OptionT.lift (Coin.call (Port.send m) : PartyProg G _) >>= f) l := h
theorem exchange (D : Scene G) (j n m) {f : Got G × Scene G → Steps G β}
    (h : ∀ (r : Got G) V, r.g = 0 → Keeps J (f (r, { D with V := V })) (r.body :: l)) : Keeps J (D.exchange j n m >>= f) l := by
  unfold Scene.exchange
  rw [LawfulMonad.bind_assoc]
  refine send m fun r g => ?_
  rw [LawfulMonad.bind_assoc]
  exact guard (by rw [pure_bind]; exact h r _ g)
end Keeps

/-! ## The output as a function of the replies -/
/-- The result of a program on the bodies of its replies, oldest first. -/
def follow : Rounds G β → Heard G → List (Body G) → Option β
  | .done b, _, _ => some b
  | .step .., _, [] => none
  | .step toss say _ k, h, r :: l => let h' : Heard G := ⟨if toss then 0 else h.g, if say then r.y else h.y, r.vals⟩; follow (k h') h' l
/-- The output of a session on the layout L, from the bodies of all replies, newest first. -/
def outOf (L : Layout G) (l : List (Body G)) : Option Results :=
  (l.reverse[2]?.bind fun r => follow (program L r.cells 0) ⟨0, 0, []⟩ (l.reverse.drop 3)).join
theorem shows (D : Scene G) (j σ given) (q : Rounds G β) (h seen l) :
    Keeps (fun l' x => ∃ u, l' = u ++ l ∧ ∀ v, follow q h (u.reverse ++ v) = some x.1) (D.shows j σ given q h seen) l := by
  induction q generalizing h seen l with
  | done b => exact .pure ⟨[], rfl, fun v => by cases v <;> rfl⟩
  | step toss say v k ih =>
    refine .send _ fun r g => .guard ?_
    rw [← bind_pure (D.shows ..)]
    refine (ih ..).bind fun _ x ⟨u, e, f⟩ => .pure ⟨u ++ [r.body], by rw [e, List.append_assoc]; rfl, fun w => ?_⟩
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append, follow, ← g]
    exact f w
/-- What a party keeps: its shares of the cells of ciphertexts, and the output of the session. -/
def Keepsake (D : Scene G) (x : FirstDraws G) (l : List (Body G)) (k : Kept G) : Prop :=
  (∀ v, k.σ (.inl v) = cell (D.phase x v.1) v.2) ∧ k.out = outOf D.L l
attribute [local irreducible] Scene.shows family elt cen pos cut padOf near uncell cell rounded strand low Keeps
theorem Keeps.skip {p : Steps G α} {f : α → Steps G β} {l₀} (e : l₀ <:+ l) (h : ∀ l a, l₀ <:+ l → Keeps J (f a) l) : Keeps J (p >>= f) l :=
  (Keeps.grows p l).bind fun l' a s => h l' a (e.trans s)
theorem Keeps.products (D : Scene G) (j y pr) {f : Got G × Scene G → Steps G β}
    (h : ∀ (r : Got G) V, r.g = 0 → Keeps J (f (r, { D with V := V })) (r.body :: l)) : Keeps J (D.products j y pr >>= f) l := by
  refine Keeps.bind (I := fun l' x => ∃ V, x.1.g = 0 ∧ x.2 = { D with V := V } ∧ l' = x.1.body :: l) ?_ ?_
  · exact .guard (.exchange D j 3 _ fun r V g => .guard (.pure ⟨V, g, rfl, rfl⟩))
  · rintro _ ⟨r, _⟩ ⟨V, g, rfl, rfl⟩
    exact h r V g
theorem middle (D : Scene G) (j σ given lo r l) : Keeps (fun l' x => x.1.σ = σ ∧ ∃ u, l' = u ++ l ∧
    ∀ v, follow (program D.L r.body.cells r.g) ⟨r.g, 0, []⟩ (u.reverse ++ v) = some x.1.out) (D.middle j σ given lo r) l := by
  unfold Scene.middle
  refine (shows ..).bind ?_
  rintro _ ⟨_ | out, h, seen⟩ ⟨w, rfl, f⟩
  · exact .failure
  refine .skip List.suffix_rfl fun _ _ e => .skip e ?_
  rintro _ c ⟨z, rfl⟩
  exact .pure ⟨rfl, z ++ w, (List.append_assoc ..).symm, fun v => by rw [List.reverse_append, List.append_assoc]; exact f _⟩
theorem elim_inl {A B C : Type} (f : A → C) (g g' : B → C) (y) : Sum.elim (Sum.elim f g ∘ .inl) g' (.inl y) = f y := rfl
theorem front (D : Scene G) (j x m) : Keeps (fun l F => ∀ v, Keepsake D x (v ++ l) F.kept) (D.front j x m) [] := by
  unfold Scene.front
  refine .exchange D j 1 _ fun r1 V1 _ => .still (.family fun _ => .family fun _ => .elt _ (.draw _)) fun ga => ?_
  refine .still (.unif _) fun c => .exchange _ j 2 _ fun r2 V2 _ => .guard ?_
  refine .still (.unif _) fun u => .still (.family fun _ => .elt _ (.draw _)) fun pm => ?_
  refine .products _ j _ _ fun r3 V3 g => (middle ..).bind ?_
  rintro _ ⟨kept, D'⟩ ⟨e, w, rfl, f⟩
  refine .pure fun v => ⟨fun y => (congrFun e (.inl y)).trans (elim_inl ..), ?_⟩
  rw [g] at f
  simp only [outOf, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some, List.drop_succ_cons, List.drop_zero]
  exact (congrArg Option.join (f _)).symm
theorem back (F : Front G) (j x m mw me c l) : Keeps (fun l' k => l <:+ l' ∧ k = F.kept) (F.back j x m mw me c) l := by
  unfold Front.back
  refine .skip List.suffix_rfl fun _ _ e => .skip e fun _ _ e => .skip e fun _ _ e => ?_
  extract_lets
  refine .skip e ?_
  rintro _ ⟨_, _⟩ e
  exact .skip e fun _ _ e => .skip e fun _ _ e => .skip e fun _ _ e => .skip e fun _ _ e => .pure ⟨e, rfl⟩
/-- **The code of a party** ends with its shares and with the output of the session. -/
theorem party (D : Scene G) (j x) : Keeps (Keepsake D x) (D.party j x) [] := by
  unfold Scene.party
  refine (front D j x _).bind fun l F e => .skip List.suffix_rfl ?_
  rintro _ ⟨mw, me⟩ ⟨u, rfl⟩
  dsimp only
  rw [← bind_pure (F.back ..)]
  refine (back ..).bind ?_
  rintro _ _ ⟨⟨v, rfl⟩, rfl⟩
  exact .pure (List.append_assoc .. ▸ e (v ++ u))

/-! ## The forms of the output -/
theorem done_eq {b : β} {h : Heard G} {l} : follow (.done b) h l = some b := by cases l <;> rfl
attribute [local irreducible] listed form Graupel.Keygen.Program.kept in
theorem steps_forms (f n say y h l) {out : Results} (e : follow (steps (G := G) f n say y) h l = some (some out)) :
    ∃ g, out.held = listed (form ∘ g) := by
  induction f generalizing n say y h l with
  | zero =>
    rw [steps, done_eq, Option.some.injEq, Option.some.injEq] at e
    subst e
    exact ⟨Graupel.Keygen.Program.kept (y.getD · 0), by simp only⟩
  | succ f ih =>
    rcases l with _ | ⟨r, l⟩
    · cases e
    rw [steps, follow] at e
    generalize (⟨_, _, r.vals⟩ : Heard G) = h' at e
    dsimp only at e
    split at e
    · exact ih _ _ _ _ _ e
    · cases done_eq.symm.trans e
/-- The output of key generation lists forms, and these read cells of the 95 ciphertexts and of the 108 pairs alone. -/
theorem out_forms (t : Task G) (l) {out : Results} (e : outOf (layout t) l = some out) : ∃ g, out.held = listed (form ∘ g) := by
  obtain ⟨r, -, q⟩ := Option.bind_eq_some_iff.1 (Option.join_eq_some_iff.1 e)
  simp only [program, layout] at q
  split_ifs at q
  · exact steps_forms _ _ _ _ _ _ q
  · cases done_eq.symm.trans q
end Moulin.Engine.Reading
