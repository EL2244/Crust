import Refine.MoulinMajorityFull.Proof.JoinPoints
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β γ : Type} (X : Tables)

def SafeQ : Query → Prop
  | .fn f => ¬ Risky (.inr f)
  | .ora z => ¬ Risky (.inl z)
  | _ => True

inductive SafeThen (P : α → Prop) : Prog Query Query.Ans α → Prop
  | ret {a : α} : P a → SafeThen P (.ret a)
  | draw {β : Type} {p : PMF β} {k : β → Prog Query Query.Ans α} : (∀ b, SafeThen P (k b)) → SafeThen P (.draw p k)
  | trade {m : Option Bytes} {k : Got → Prog Query Query.Ans α} : SafeThen P (.ask (.trade m) k)
  | ask {q : Query} {k : q.Ans → Prog Query Query.Ans α} : SafeQ q → (∀ a, SafeThen P (k a)) → SafeThen P (.ask q k)

theorem SafeThen.bind {P : α → Prop} {Q : β → Prop} {p : Prog Query Query.Ans α} (hp : SafeThen P p)
    {f : α → Prog Query Query.Ans β} (hf : ∀ a, P a → SafeThen Q (f a)) : SafeThen Q (p >>= f) := by
  induction hp with
  | ret ha => exact hf _ ha
  | draw _ ih => exact .draw fun b => ih b
  | trade => exact .trade
  | ask hq _ ih => exact .ask hq fun a => ih a

theorem SafeThen.weaken {P Q : α → Prop} {p : Prog Query Query.Ans α} (hp : SafeThen P p) (h : ∀ a, P a → Q a) :
    SafeThen Q p := by
  induction hp with
  | ret ha => exact .ret (h _ ha)
  | draw _ ih => exact .draw fun b => ih b
  | trade => exact .trade
  | ask hq _ ih => exact .ask hq fun a => ih a

theorem SafeThen.noRisky {P : α → Prop} {p : Prog Query Query.Ans α} (hp : SafeThen P p) :
    ∀ l : Line, l.past = [] → ∀ z ∈ pointsAsked X p l, ¬ Risky z := by
  induction hp with
  | ret _ => intro l _ z hz; simp [pointsAsked] at hz
  | draw _ ih => intro l hl z hz; exact ih _ l hl z hz
  | trade =>
    intro l hl z hz
    simp only [pointsAsked, Line.trade, hl] at hz
    split_ifs at hz <;> simp at hz
  | @ask q k hq _ ih =>
    intro l hl z hz
    cases q with
    | fn f =>
      simp only [pointsAsked, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hq
      · exact ih _ l hl z hz
    | ora o =>
      simp only [pointsAsked, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hq
      · exact ih _ l hl z hz
    | trade m =>
      simp only [pointsAsked, Line.trade, hl] at hz
      split_ifs at hz <;> simp at hz
    | leave m => exact ih () _ (by simp [Line.leave, hl]; split_ifs <;> simp [hl]) z hz
    | spent => simp [pointsAsked] at hz
    | fresh pu =>
      simp only [pointsAsked] at hz
      split at hz
      · next y l' e => exact ih _ l' (by have := e; simp only [Line.fresh, Line.onHost, hl] at this; split_ifs at this <;> (try split at this) <;> simp at this <;> (obtain ⟨-, rfl⟩ := this; rfl)) z hz
      · simp at hz
    | lacks a =>
      simp only [pointsAsked] at hz
      split at hz
      · next y l' e => exact ih _ l' (by have := e; simp only [Line.lacks, Line.onHost, hl] at this; split_ifs at this <;> (try split at this) <;> simp at this <;> (obtain ⟨-, rfl⟩ := this; rfl)) z hz
      · simp at hz
    | create a x =>
      simp only [pointsAsked] at hz
      split at hz
      · next y l' e => exact ih _ l' (by have := e; simp only [Line.create, Line.onHost, hl] at this; split_ifs at this <;> (try split at this) <;> simp at this <;> (obtain ⟨-, rfl⟩ := this; rfl)) z hz
      · simp at hz
    | filled e =>
      simp only [pointsAsked] at hz
      split at hz
      · next y l' e' => exact ih _ l' (by have := e'; simp only [Line.filled, Line.onHost, hl] at this; split_ifs at this <;> (try split at this) <;> simp at this <;> (obtain ⟨-, rfl⟩ := this; rfl)) z hz
      · simp at hz
    | dec ct =>
      simp only [pointsAsked] at hz
      split at hz
      · next y l' e => exact ih _ l' (by have := e; simp only [Line.dec, Line.onHost, hl] at this; split_ifs at this <;> (try split at this) <;> simp at this <;> (obtain ⟨-, rfl⟩ := this; rfl)) z hz
      · simp at hz

theorem SafeThen.pointsIn {P : α → Prop} {p : Prog Query Query.Ans α} (hp : SafeThen P p) (l : Line) (hl : l.past = [])
    (pts : List Point) : PointsIn X p l pts := fun z hz hr => absurd hr (hp.noRisky X l hl z hz)
def SafeP (P : α → Prop) (p : Prg α) : Prop := SafeThen (fun r : Except Halt α => ∀ a, r = .ok a → P a) p.run

theorem safeP_pure {P : α → Prop} {a : α} (h : P a) : SafeP P (pure a : Prg α) := .ret fun _ e => by cases e; exact h
theorem safeP_halt {P : α → Prop} (h : Halt) : SafeP P (halt h : Prg α) := .ret fun _ e => by cases e
theorem safeP_query {q : Query} (hq : SafeQ q) : SafeP (fun _ => True) (query q) :=
  .ask hq fun _ => .ret fun _ _ => trivial
theorem safeP_bind {P : α → Prop} {Q : β → Prop} {x : Prg α} (hx : SafeP P x) {f : α → Prg β}
    (hf : ∀ a, P a → SafeP Q (f a)) : SafeP Q (x >>= f) := by
  unfold SafeP at *
  rw [ExceptT.run_bind]
  refine hx.bind fun x hr => ?_
  rcases x with e | a
  · exact .ret fun _ h => by cases h
  · exact hf a (hr a rfl)
theorem safeP_weaken {P Q : α → Prop} {x : Prg α} (hx : SafeP P x) (h : ∀ a, P a → Q a) : SafeP Q x :=
  SafeThen.weaken hx fun r hr a e => h a (hr a e)
theorem safeP_map {P : α → Prop} {x : Prg α} (hx : SafeP P x) (f : α → β) : SafeP (fun b => ∃ a, P a ∧ f a = b) (f <$> x) := by
  rw [← bind_pure_comp]
  exact safeP_bind hx fun a ha => safeP_pure ⟨a, ha, rfl⟩
theorem safeP_need (p : Prop) [Decidable p] (h : Halt) : SafeP (fun _ => True) (need p h) := by
  unfold need; split_ifs
  · exact safeP_pure trivial
  · exact .ret fun _ e => by cases e
theorem safeP_mapM {l : List α} {g : α → Prg β} (hg : ∀ x ∈ l, SafeP (fun _ => True) (g x)) :
    SafeP (fun _ => True) (l.mapM g) := by
  induction l with
  | nil => exact safeP_pure trivial
  | cons x l ih =>
    rw [List.mapM_cons]
    exact safeP_bind (hg x (by simp)) fun _ _ => safeP_bind (ih fun y hy => hg y (by simp [hy])) fun _ _ => safeP_pure trivial

def SafeR (P : α → Here G → Prop) (x : Run G α) (H : Here G) : Prop := SafeP (fun r => P r.1 r.2) (x.run H)

theorem safeR_bind {P : α → Here G → Prop} {Q : β → Here G → Prop} {x : Run G α} {H : Here G} (hx : SafeR P x H)
    {f : α → Run G β} (hf : ∀ a H', P a H' → SafeR Q (f a) H') : SafeR Q (x >>= f) H := by
  unfold SafeR at *
  rw [StateT.run_bind]
  exact safeP_bind hx fun p hp => hf p.1 p.2 hp
theorem safeR_pure {P : α → Here G → Prop} {a : α} {H : Here G} (h : P a H) : SafeR P (pure a) H := safeP_pure h
theorem safeR_get {P : Here G → Here G → Prop} {H : Here G} (h : P H H) : SafeR P get H := safeP_pure h
theorem safeR_set {P : PUnit → Here G → Prop} {H H' : Here G} (h : P ⟨⟩ H') : SafeR P (set H') H := safeP_pure h
theorem safeR_lift {P : α → Here G → Prop} {Q : α → Prop} {p : Prg α} {H : Here G} (hp : SafeP Q p)
    (h : ∀ a, Q a → P a H) : SafeR P (lift p) H := by
  unfold SafeR lift
  rw [StateT.run_lift]
  exact safeP_bind hp fun a ha => safeP_pure (h a ha)
theorem SafeR.pointsIn {P : α → Here G → Prop} {x : Run G α} {H : Here G} (hx : SafeR P x H) (l : Line) (hl : l.past = [])
    (pts : List Point) : PointsIn X (Run.prog x H) l pts := SafeThen.pointsIn X hx l hl pts
theorem safeP_map' {x : Prg α} (hx : SafeP (fun _ => True) x) (f : α → β) : SafeP (fun _ => True) (f <$> x) :=
  safeP_weaken (safeP_map hx f) fun _ _ => trivial
theorem safeP_foldlM {l : List β} {f : γ → β → Prg γ} (hf : ∀ c x, SafeP (fun _ => True) (f c x)) (c : γ) :
    SafeP (fun _ => True) (l.foldlM f c) := by
  induction l generalizing c with
  | nil => exact safeP_pure trivial
  | cons x l ih => rw [List.foldlM_cons]; exact safeP_bind (hf c x) fun c' _ => ih c'
theorem safeR_halt {P : α → Here G → Prop} {H : Here G} (h : Halt) : SafeR P (lift (halt h)) H :=
  safeR_lift (Q := fun _ => False) (safeP_halt h) fun _ f => f.elim
theorem safeR_trade {P : β → Here G → Prop} {H : Here G} (m : Option Bytes) (f : Got → Run G β) :
    SafeR P (lift (query (.trade m)) >>= f) H := by
  unfold SafeR SafeP
  exact .trade

theorem safeQ_g {w : String} (hw : label w ∈ [label "tie", label "seed", label "key", label "source"]) (y : Bytes) :
    SafeQ (.fn (.g (label w) y)) := by simp only [SafeQ, Risky, hw, not_true_eq_false, not_false_eq_true, not_not]
theorem safeQ_prf {w : String} (hw : label w ∈ [label "echo", label "run", label "pair"]) (k y : Bytes) :
    SafeQ (.fn (.prf k (label w) y)) := by simp only [SafeQ, Risky, hw, not_true_eq_false, not_false_eq_true, not_not]
theorem safeQ_hash (y : Bytes) : SafeQ (.fn (.hash y)) := by simp [SafeQ, Risky]

theorem entry_safe (H : Here G) (b : Message G) (f : MoulinMajority.Field G) : SafeP (fun _ => True) (H.entry b f) := by
  cases f with
  | octets by' =>
    simp only [Here.entry]
    split
    · exact safeP_map' (safeP_mapM fun x _ => by
        rcases x with ⟨x, c⟩; exact safeP_map' (safeP_query (safeQ_g (by simp) _)) _) _
    · exact safeP_map' (safeP_mapM fun _ _ => safeP_map' (safeP_query (safeQ_g (by simp) _)) _) _
    · exact safeP_pure trivial
  | _ => simp only [Here.entry]; exact safeP_pure trivial
theorem tag_safe (H : Here G) (o : Party G) (w : String) (i j : Party G) (x : Bytes) :
    SafeP (fun _ => True) (H.tag o w i j x) := safeP_map' (safeP_query (safeQ_prf (by simp) _ _)) _
theorem message_safe (H : Here G) (b : Message G) : SafeP (fun _ => True) (H.message b) := by
  unfold Here.message
  refine safeP_map' (safeP_mapM fun f _ => safeP_bind (entry_safe H b f) fun x _ => ?_) _
  cases f <;> (try split_ifs) <;> first
    | exact safeP_pure trivial
    | exact safeP_map' (safeP_mapM fun _ _ => tag_safe H _ _ _ _ _) _
end Refine.MoulinMajorityFull
