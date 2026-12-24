import Model.TR.BxD
set_option linter.unusedSimpArgs false
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {α β : Type} {x : SB K}
attribute [local irreducible] unifT

def AllQ (p : BQ K → Prop) : BP K α → Prop
  | .ret _ => True
  | .ask q k => p q ∧ ∀ a, AllQ p (k a)
  | .coin _ k => ∀ b, AllQ p (k b)
namespace AllQ
variable {p p' : BQ K → Prop} {T : BP K α} {q : BQ K}
theorem bind {k : α → BP K β} (h : AllQ p T) (hk : ∀ a, AllQ p (k a)) : AllQ p (T.bind k) := by
  induction T with
  | ret a => exact hk a
  | ask q u ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d u ih => exact fun b => ih b (h b)
theorem map (h : AllQ p T) (g : α → β) : AllQ p (T.map g) := h.bind fun _ => trivial
theorem each {f : α → BP K β} {l : List α} (h : ∀ a ∈ l, AllQ p (f a)) : AllQ p (each f l) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact (h a List.mem_cons_self).bind fun _ => (ih fun b hb => h b (List.mem_cons_of_mem _ hb)).map _
theorem mono (h : AllQ p T) (H : ∀ q, p q → p' q) : AllQ p' T := by
  induction T with
  | ret a => trivial
  | ask q u ih => exact ⟨H q h.1, fun a => ih a (h.2 a)⟩
  | coin d u ih => exact fun b => ih b (h b)
theorem fail : AllQ p (Prog.fail : BP K α) := fun b => b.elim
theorem getY (h : p q) : AllQ p (getY q) := ⟨h, fun a => by cases a <;> first | trivial | exact fail⟩
theorem getBig (h : p q) : AllQ p (getBig q) := ⟨h, fun a => by cases a <;> first | trivial | exact fail⟩
theorem getH (h : p q) : AllQ p (getH q) := ⟨h, fun a => by cases a <;> first | trivial | exact fail⟩
theorem getBit (h : p q) : AllQ p (getBit q) := ⟨h, fun a => by cases a <;> first | trivial | exact fail⟩
theorem getBytes (h : p q) : AllQ p (getBytes q) := ⟨h, fun a => by cases a <;> first | trivial | exact fail⟩
theorem getCt (h : p q) : AllQ p (getCt q) := ⟨h, fun a => by cases a <;> first | trivial | exact fail⟩
theorem getEk {u : Party} (h : p (.ek u)) : AllQ p (getEk u) := ⟨h, fun a => by cases a <;> first | trivial | exact fail⟩
theorem note {y : Y} (h : p (.mention y)) : AllQ p (note y) := ⟨h, fun _ => trivial⟩
theorem hashP {u : PCall} (h : p (.ro (.pub u))) : AllQ p (hashP u) := (getBig h).map _
theorem liftB (h : ∀ b, p (.hash b)) (T : Prog Bytes Y α) : AllQ p (liftB T) := by
  induction T with
  | ret a => trivial
  | ask b u ih => exact (getY (h b)).bind ih
  | coin d u ih => exact ih
end AllQ

theorem supp_bind_intro {d : Dist α} {k : α → Dist β} {a : α} {b : β} (ha : d.Supp a) (hb : (k a).Supp b) : (d.bind k).Supp b := by
  obtain ⟨u, ha, pa⟩ := ha; obtain ⟨v, hb, pb⟩ := hb
  exact ⟨u * v, List.mem_flatMap.2 ⟨_, ha, List.mem_map.2 ⟨_, hb, rfl⟩⟩, Rat.mul_pos pa pb⟩
theorem supp_run_bind {Q A σ : Type} {st : Step σ Q A} {T : Prog Q A α} {k : α → Prog Q A β} {s : σ} {r : β × σ}
    (h : ((T.bind k).run st s).Supp r) : ∃ u, (T.run st s).Supp u ∧ ((k u.1).run st u.2).Supp r := by
  induction T generalizing s with
  | ret a => exact ⟨(a, s), ⟨1, List.mem_cons_self, by decide⟩, h⟩
  | ask q u ih =>
    obtain ⟨a, ha, h⟩ := supp_bind h
    obtain ⟨b, hb, h⟩ := ih a.1 h
    exact ⟨b, supp_bind_intro ha hb, h⟩
  | coin d u ih =>
    obtain ⟨a, ha, h⟩ := supp_bind h
    obtain ⟨b, hb, h⟩ := ih a h
    exact ⟨b, supp_bind_intro ha hb, h⟩
namespace Post
variable {T : BP K α} {P Q : α → SB K → Prop}
theorem and (h : Post c T x P) (h' : Post c T x Q) : Post c T x fun a y => P a y ∧ Q a y := fun r hr => ⟨h r hr, h' r hr⟩
theorem mono (h : Post c T x P) (H : ∀ a y, P a y → Q a y) : Post c T x Q := fun r hr => H _ _ (h r hr)
theorem ret {a : α} (h : Q a x) : Post c (.ret a) x Q := fun r hr => by rw [supp_pure hr]; exact h
theorem fail : Post c (Prog.fail : BP K α) x Q := fun r hr => by obtain ⟨b, _⟩ := supp_bind hr; exact b.elim
theorem ask {q : BQ K} {k : BA K → BP K α} (hq : Easy q) (H : ∀ a y, Out x q a y → Post c (k a) y Q) : Post c (.ask q k) x Q :=
  fun r hr => by obtain ⟨u, hu, h⟩ := supp_bind hr; exact H u.1 u.2 (kst_out hq hu) r h
theorem triv (T : BP K α) : Post c T x fun _ _ => True := fun _ _ => trivial
theorem coin {d : Dist β} {k : β → BP K α} (H : ∀ b, Post c (k b) x Q) : Post c (.coin d k) x Q := fun r hr => by
  obtain ⟨u, _, h⟩ := supp_bind hr; exact H u r h
theorem bind {k : α → BP K β} {S : β → SB K → Prop} (h : Post c T x P) (H : ∀ a y, P a y → Post c (k a) y S) :
    Post c (T.bind k) x S := fun r hr => by
  obtain ⟨u, hu, h'⟩ := supp_run_bind hr; exact H u.1 u.2 (h u hu) r h'
theorem map {g : α → β} {S : β → SB K → Prop} (h : Post c T x P) (H : ∀ a y, P a y → S (g a) y) : Post c (T.map g) x S :=
  h.bind fun a y p => ret (H a y p)
theorem inv {p : BQ K → Prop} (hT : AllQ p T) (hp : ∀ q, p q → Easy q) (I : SB K → Prop) (h0 : I x)
    (hI : ∀ s q a t, I s → p q → Out s q a t → I t) : Post c T x fun _ y => I y := by
  induction T generalizing x with
  | ret a => exact ret h0
  | ask q k ih => exact ask (hp q hT.1) fun a y o => ih a (hT.2 a) (hI _ _ _ _ h0 hT.1 o)
  | coin d k ih => exact coin fun b => ih b (hT b) h0
theorem ev (hT : AllQ Easy T) : Post c T x fun _ y => Ev x y := inv hT (fun _ h => h) _ (.refl x) fun _ _ _ _ h _ o => h.trans o.1
theorem grow (hT : AllQ Easy T) (so : Sound x) : Post c T x fun _ y => Grow x y ∧ Sound y := (ev hT).mono fun _ _ h => ⟨h.1, h.2 so⟩
theorem bindG {k : α → BP K β} {S : β → SB K → Prop} (so : Sound x) (hT : AllQ Easy T) (h : Post c T x P)
    (H : ∀ a y, P a y → Grow x y → Sound y → Post c (k a) y S) : Post c (T.bind k) x S :=
  (h.and (grow hT so)).bind fun a y p => H a y p.1 p.2.1 p.2.2
theorem each {f : α → BP K β} {I : α → β → SB K → Prop} (hf : ∀ a, AllQ Easy (f a)) (hI : ∀ a b y y', I a b y → Grow y y' → I a b y')
    (J : SB K → Prop) (hJ : ∀ y y', J y → Grow y y' → J y') (l : List α) (so : Sound x) (hx : J x)
    (h : ∀ a ∈ l, ∀ y, Sound y → J y → Post c (f a) y (I a)) :
    Post c (each f l) x fun bs y => bs.length = l.length ∧ ∀ e ∈ l.zip bs, I e.1 e.2 y := by
  induction l generalizing x with
  | nil => exact ret ⟨rfl, fun _ h => by cases h⟩
  | cons a l ih =>
    refine bindG so (hf a) (h a List.mem_cons_self x so hx) fun b y p g s => ?_
    refine ((ih s (hJ _ _ hx g) fun a' ha => h a' (List.mem_cons_of_mem _ ha)).and (grow (AllQ.each fun a _ => hf a) s)).map
      fun bs y' q => ⟨by simp [q.1.1], fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact hI _ _ _ _ p q.2.1
    · exact q.1.2 e he
end Post
def Dry : BQ K → Prop
  | .eval .. => False | .vkey .. => False | .seal .. => False | .ro (.key _ u) => noOwn u = true | .derive _ u => noOwn u = true
  | .check _ u _ _ => noOwn u = true | _ => True
theorem Dry.easy {q : BQ K} (h : Dry q) : Easy q := by cases q <;> first | trivial | exact h.elim
theorem Out.priv {y : SB K} {q : BQ K} {a : BA K} (o : Out x q a y) (h : Dry q) : y.1.priv = x.1.priv := by
  obtain ⟨_, o⟩ := o
  cases q with
  | eval => exact h.elim | vkey => exact h.elim | «seal» => exact h.elim
  | hash b => obtain ⟨_, _, _, e⟩ := o; rw [e]
  | ek p => rw [o.1]
  | ro u => obtain ⟨_, _, _, _, o⟩ := o; cases u with | pub => exact o.2 | key => exact o.2.2 rfl h
  | mention _ => exact o.2.2.2
  | check u =>
    rcases val_or (x.1.name u) with ⟨_, e⟩ | e
    · exact o.2.2.1.2 (by rw [e]; rfl) h
    · exact o.2.2.2.1 e
  | hedge _ => exact o.2.2
  | sum => rw [o.1]
  | tell => rw [o.1]
  | derive => obtain ⟨_, _, _, _, _, g⟩ := o; exact (g h).1
  | dec => obtain ⟨_, _, _, _, g⟩ := o; exact g
  | pair => obtain ⟨_, _, _, _, g⟩ := o; exact g
  | enc => obtain ⟨_, _, _, _, _, g⟩ := o; exact g
  | encTo => obtain ⟨_, _, _, _, _, g⟩ := o; exact g
theorem Post.dry {T : BP K α} (hT : AllQ Dry T) : Post c T x fun _ y => y.1.priv = x.1.priv :=
  Post.inv hT (fun _ => Dry.easy) _ rfl fun _ _ _ _ h p o => (o.priv p).trans h
def DryOr (A : KCall K → Prop) (q : BQ K) : Prop := Dry q ∨ (Easy q ∧ ∃ h k, q = .eval h k ∧ A k)
theorem Post.newP {T : BP K α} {A : KCall K → Prop} (hT : AllQ (DryOr A) T) : Post c T x fun _ y => NewP x y fun k => A k.2 :=
  Post.inv hT (fun _ h => h.elim Dry.easy (·.1)) _ (fun _ _ h => .inl h) fun s q a t h p o => h.trans (by
    rcases p with p | ⟨_, u, k, rfl, p⟩
    · exact .of_eq (o.priv p) _
    · obtain ⟨_, _, _, _, _, _, N⟩ := o
      exact N.1.mono fun _ e => by rw [e.1, gkey_snd]; exact p)
theorem Post.evals {T : BP K α} {A : Nat → KCall K → Prop} (hT : AllQ (fun q => Easy q ∧ ∃ h k, q = .eval h k ∧ A h k) T) :
    Post c T x fun _ y => (y.1.names = x.1.names ∧ y.1.opened = x.1.opened) ∧
      NewP x y fun k => ∃ h u, k = gkey x.1 (x.1.name h) u ∧ A h u :=
  Post.inv hT (fun _ h => h.1) _ ⟨⟨rfl, rfl⟩, fun _ _ h => .inl h⟩ fun s q a t h ⟨_, u, k, e, p⟩ o => by
    subst e
    obtain ⟨_, kp, n, _, _, _, N⟩ := o
    exact ⟨⟨n.trans h.1.1, kp.2.2.1.trans h.1.2⟩, h.2.trans (N.1.mono fun _ e =>
      ⟨u, k, by rw [e.1, gkey_eq h.1.2]; simp only [ISt.name, h.1.1], p⟩)⟩
theorem Post.getBig {q : BQ K} {Q : Big → SB K → Prop} (hq : Easy q) (h : ∀ b y, Out x q (.big b) y → Q b y) : Post c (getBig q) x Q :=
  Post.ask hq fun a y o => by cases a <;> first | exact Post.fail | exact Post.ret (h _ _ o)
theorem Post.getH {q : BQ K} {Q : Nat → SB K → Prop} (hq : Easy q) (h : ∀ b y, Out x q (.h b) y → Q b y) : Post c (getH q) x Q :=
  Post.ask hq fun a y o => by cases a <;> first | exact Post.fail | exact Post.ret (h _ _ o)
theorem Post.getBit {q : BQ K} {Q : Bool → SB K → Prop} (hq : Easy q) (h : ∀ b y, Out x q (.bit b) y → Q b y) : Post c (getBit q) x Q :=
  Post.ask hq fun a y o => by cases a <;> first | exact Post.fail | exact Post.ret (h _ _ o)
theorem Post.getCt {q : BQ K} {Q : K.CT × Nat → SB K → Prop} (hq : Easy q) (h : ∀ b u y, Out x q (.ct b u) y → Q (b, u) y) :
    Post c (getCt q) x Q := Post.ask hq fun a y o => by cases a <;> first | exact Post.fail | exact Post.ret (h _ _ _ o)
theorem Post.getEk {p : Party} : Post c (getEk p) x fun e y => y.1 = x.1 ∧ ∃ k, y.2.keys p = some k ∧ e = k.1 :=
  Post.ask trivial fun a y o => by
    obtain ⟨_, h1, k, h2, rfl⟩ := o; exact Post.ret ⟨h1, k, h2, rfl⟩
theorem Post.roPub (q : PCall) : Post c (RO.getBig (.ro (.pub q))) x fun a y => look y.1.ro (.pub q) = some a :=
  Post.getBig trivial fun _ _ o => by obtain ⟨_, _, _, u, e, h⟩ := o; cases e; exact h.1
theorem Post.roKey (v : Bytes) {q : KCall K} (hq : noOwn q = true) (ha : apart (.key v q) = true := by rfl) :
    Post c (RO.getBig (.ro (.key v q))) x fun a y => look y.1.ro (.key v q) = some a :=
  Post.getBig trivial fun _ _ o => by obtain ⟨_, _, _, u, e, h⟩ := o; cases e; exact (ans_no _ _ hq).symm.trans (h.1 ha)
theorem Post.hashP (q : PCall) : Post c (hashP (K := K) q) x fun a y => Hs y q a := (Post.roPub _).map fun a _ h => ⟨a, h, rfl⟩
theorem Post.sum (sk : Nat) (b : Bytes) : Post c (RO.getBit (.sum sk b)) x fun t y => y = x ∧ (t = true ↔ x.1.bytes (x.1.name sk) = some b) :=
  Post.getBit trivial fun _ _ o => by obtain ⟨_, e, t, q, h⟩ := o; cases q; exact ⟨e, h⟩

end E2E.TR
