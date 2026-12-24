import MoulinUnaided.Proof.EngineWitness.EnterObey
import MoulinUnaided.Proof.EngineWitness.EnterReply
import MoulinUnaided.Witness.EngineTold
/-! # A party of a batch ends with the public values that the replies tell -/
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Enter
open Classical Finset
variable {G : Setup} {α β : Type} {bs : List (Body G)}

/-- After the replies `bs`, oldest first, the program opens no toss that tests a dealing, and each of its ends meets `Post` on all replies. -/
def Heeds (Post : List (Body G) → α → Prop) : List (Body G) → PartyProg G (Option α) → Prop
  | bs, .ret a => ∀ x ∈ a, Post bs x
  | bs, .coin _ k => ∀ i, Heeds Post bs (k i)
  | bs, .ask (.draw _) k => ∀ z, Heeds Post bs (k z)
  | bs, .ask (.send m) k => m.echo ≠ some .four ∧ ∀ x : Got G, x.g = 0 → Heeds Post (bs ++ [x.body]) (k x)
def Stop.Heeds (Post : List (Body G) → α → Prop) (bs : List (Body G)) : Stop G (Option α) → Prop
  | .inl a => ∀ x ∈ a, Post bs x
  | .inr (m, k) => m.echo ≠ some .four ∧ ∀ x : Got G, x.g = 0 → Enter.Heeds Post (bs ++ [x.body]) (k x)
/-- The public values that the party keeps are those that the replies tell. -/
def Says (L : Layout G) (bs : List (Body G)) (k : Kept G) : Prop := ∀ out ∈ k.out, toldAfter L bs = some out.told
abbrev Tells (L : Layout G) := Heeds (Says L)
abbrev Stop.Tells (L : Layout G) := Stop.Heeds (Says L)
variable {P : List (Body G) → α → Prop} {Q : List (Body G) → β → Prop}
theorem Heeds.hops {p : PartyProg G (Option α)} {r} (h : Hops p r) (hp : Heeds P bs p) : r.Heeds P bs := by
  induction h with
  | ret a => exact hp
  | coin i _ ih => exact ih (hp i)
  | draw z _ _ ih => exact ih (hp z)
  | fly m k => exact hp
/-- Each end of the program meets `E`, whatever the coins and the answers. -/
def Every {X : Type} {R : X → Type} (E : α → Prop) : Coin.Prog X R α → Prop
  | .ret a => E a
  | .coin _ k => ∀ i, Every E (k i)
  | .ask _ k => ∀ r, Every E (k r)
theorem Heeds.advance {F : Face G} (exact : Bool) {p : PartyProg G (Option α)} (hp : Heeds P bs p) :
    Every (Stop.Heeds P bs) (advance (F := F) exact p) := by
  induction p with
  | ret a => exact hp
  | coin n k ih => exact fun i => ih i (hp i)
  | ask x k ih =>
    cases x with
    | draw l => exact fun z => ih z (hp z)
    | send m => exact hp
theorem Heeds.bind_mem {p : PartyProg G (Option α)} {F : Option α → PartyProg G (Option β)} (hn : F none = pure none)
    (hp : Heeds P bs p) (hf : ∀ l a, P (bs ++ l) a → Heeds Q (bs ++ l) (F (some a))) : Heeds Q bs (p >>= F) := by
  induction p generalizing bs with
  | ret a =>
    cases a with
    | none => show Heeds Q bs (F none); rw [hn]; exact fun _ h => nomatch h
    | some a => have := hf [] a (by rw [List.append_nil]; exact hp a rfl); rwa [List.append_nil] at this
  | coin n k ih => exact fun i => ih i (hp i) hf
  | ask x k ih =>
    cases x with
    | draw l => exact fun z => ih z (hp z) hf
    | send m => exact ⟨hp.1, fun x hx => ih x (hp.2 x hx) fun l a h => by rw [List.append_assoc] at h ⊢; exact hf _ a h⟩
theorem Heeds.bind {p : Steps G α} {f : α → Steps G β} (hp : Heeds P bs p.run) (hf : ∀ l a, P (bs ++ l) a → Heeds Q (bs ++ l) (f a).run) :
    Heeds Q bs (p >>= f).run := Heeds.bind_mem (F := fun | some a => (f a).run | none => pure none) rfl hp hf
theorem heeds_pure {a : α} (h : P bs a) : Heeds P bs (pure a : Steps G α).run := fun _ e => Option.some.inj e ▸ h
theorem heeds_lift {q : PartyProg G β} (hq : Quiet q) {f : β → Steps G α} (hf : ∀ x, Heeds P bs (f x).run) :
    Heeds P bs (OptionT.lift q >>= f).run := by
  rw [run_lift_bind]
  induction q with
  | ret a => exact hf a
  | coin n k ih => exact fun i => ih i (hq i)
  | ask x k ih =>
    cases x with
    | draw l => exact fun z => ih z (hq.2 z)
    | send m => exact absurd hq.1 (by simp)
theorem heeds_guard {c : Prop} [Decidable c] {f : Unit → Steps G α} (hf : Heeds P bs (f ()).run) : Heeds P bs (guard c >>= f).run := by
  unfold guard
  split
  · exact hf
  · exact fun _ h => nomatch h
theorem heeds_call {m : Sent G} {f : Got G → Steps G α} (hm : m.echo ≠ some .four) (hf : ∀ x : Got G, x.g = 0 → Heeds P (bs ++ [x.body]) (f x).run) :
    Heeds P bs (OptionT.lift (Coin.call (Port.send m) : PartyProg G _) >>= f).run := ⟨hm, hf⟩
theorem heeds_fly {D : Scene G} {j n} {m : Sent G} {f : Got G × Scene G → Steps G α} (hm : m.echo ≠ some .four)
    (hf : ∀ (x : Got G) V, x.g = 0 → Heeds P (bs ++ [x.body]) (f (x, { D with V := V })).run) : Heeds P bs (D.exchange j n m >>= f).run := by
  unfold Scene.exchange
  simp only [bind_assoc, pure_bind]
  exact heeds_call hm fun x hx => heeds_guard (hf x _ hx)
theorem heeds_opening {e : Echo} (h4 : e ≠ .four) {c} {f : Coins G → Steps G α} (hf : ∀ b c, Heeds P (bs ++ [b]) (f c).run) :
    Heeds P bs (opening e c >>= f).run := ⟨fun q => h4 (Option.some.inj q), fun x _ => hf x.body x.coin⟩
theorem heeds_toss {f : Coins G → Steps G α} (hf : ∀ x, Heeds P bs (f x).run) : Heeds P bs (toss >>= f).run := heeds_lift (Quiet.unif _) hf
theorem heeds_shows (D : Scene G) (j σ given) (R : Rounds G (Option β)) {say} (h seen) (hL : R.Lists say)
    {f : Option β × Heard G × List (Form × Moulin.Fp) → Steps G α} (hn : ∀ h s, f (none, h, s) = failure)
    (hf : ∀ b h' s l, replayed R h l = some (some b) → Heeds P (bs ++ l) (f (some b, h', s)).run) :
    Heeds P bs (D.shows j σ given R h seen >>= f).run := by
  induction R generalizing say h seen bs with
  | done b =>
    rw [Scene.shows, pure_bind]
    cases b with
    | none => rw [hn]; exact fun _ h => nomatch h
    | some b => have := hf b h seen [] rfl; rwa [List.append_nil] at this
  | step toss y v k ih =>
    obtain ⟨rfl, -, hL⟩ := hL
    rw [Scene.shows]
    simp only [bind_assoc]
    refine heeds_call nofun fun x _ => heeds_guard (ih _ _ _ (hL _) fun b h' s l e => ?_)
    rw [List.append_assoc]; exact hf b h' s (x.body :: l) e
theorem replayed_append {R : Rounds G β} {h l b} (e : replayed R h l = some b) (l') : replayed R h (l ++ l') = some b := by
  induction R generalizing h l with
  | done c => exact e
  | step toss y v k ih =>
    cases l with
    | nil => cases e
    | cons r l => exact ih _ e
theorem toldAfter_append {L : Layout G} {x} (e : toldAfter L bs = some x) (l) : toldAfter L (bs ++ l) = some x := by
  match bs, e with
  | _ :: _ :: r :: bs, e =>
    obtain ⟨out, e', rfl⟩ := Option.map_eq_some_iff.1 e
    show Option.map _ (Option.join (replayed _ _ (bs ++ l))) = _
    rw [replayed_append (Option.join_eq_some_iff.1 e')]; rfl
theorem Says.append {L : Layout G} {k} (h : Says L bs k) (l) : Says L (bs ++ l) k := fun out e => toldAfter_append (h out e) l

attribute [local irreducible] Heeds family elt Quiet
theorem heeds_middle (D : Scene G) (hL : D.L.Fits D.t) (j σ given lo) (r : Got G) (hr : r.g = 0) (a b : Body G) :
    Heeds (fun bs x => Says D.L bs x.1) [a, b, r.body] (D.middle j σ given lo r).run := by
  unfold Scene.middle
  refine heeds_shows D j σ given _ _ _ (hL.lists _ _) (fun _ _ => rfl) fun out h' s l e =>
    heeds_toss fun c => heeds_opening (by simp) fun r' c => heeds_pure (Says.append (fun out' e' => ?_) _)
  obtain rfl : out = out' := Option.some.inj e'
  rw [hr] at e
  show Option.map _ (Option.join (replayed (D.L.run _ _) _ l)) = _
  rw [e]; rfl
theorem heeds_front (D : Scene G) (hL : D.L.Fits D.t) (ht : D.t.to = none) (j x m) :
    Heeds (fun bs F => Says D.L bs F.kept) [] (D.front j x m).run := by
  unfold Scene.front
  refine heeds_fly nofun fun r1 V _ => ?_
  dsimp only [liftM_eq]
  refine heeds_lift (quiet_six (Quiet.draw _)) fun ga => heeds_toss fun c => heeds_fly nofun fun r2 V _ => ?_
  dsimp only [liftM_eq]
  refine heeds_guard (heeds_lift (Quiet.unif _) fun u => heeds_lift (Quiet.family fun _ => Quiet.elt _ (Quiet.draw _)) fun pm => ?_)
  unfold Scene.products
  simp only [bind_assoc, pure_bind]
  refine heeds_guard (heeds_fly (by simp [ht]) fun r3 V h3 => heeds_guard ?_)
  exact (heeds_middle _ (by exact hL) j _ _ _ r3 h3 r1.body r2.body).bind fun l a h => heeds_pure h
theorem heeds_back {L : Layout G} (F : Front G) (h : Says L bs F.kept) (j x m mw me) : Tells L bs (F.back j x m mw me toss).run := by
  unfold Front.back Scene.finish
  simp only [bind_assoc, liftM_eq]
  refine heeds_guard (heeds_lift (quiet_six (Quiet.cube _)) fun cu => heeds_lift (quiet_six (Quiet.draw _)) fun ga => ?_)
  refine heeds_fly nofun fun r V _ => heeds_toss fun c => heeds_opening (by simp) fun r c => heeds_guard (heeds_guard ?_)
  exact heeds_fly nofun fun r V _ => heeds_guard (heeds_pure (((h.append _).append _).append _))
theorem tells_party (D : Scene G) (hL : D.L.Fits D.t) (ht : D.t.to = none) (j x) : Tells D.L [] (D.party j x).run := by
  unfold Scene.party
  exact (heeds_front D hL ht j x _).bind fun l F h => heeds_lift (.secrets _ _) fun ⟨mw, me⟩ => heeds_back F h ..
theorem tells_crew {D : Scene G} (hL : D.L.Fits D.t) (ht : D.t.to = none) {j} (hj : j ∈ D.t.old) : Tells D.L [] (crew D j) := by
  rw [crew, if_pos hj, liftM_eq]
  exact heeds_lift (Quiet.drawn j) (tells_party D hL ht j)
/-- One more reply in a digest. -/
theorem bodies_cons (r : Common G) (cs : List (Common G)) : (r :: cs).reverse.map (·.body) = cs.reverse.map (·.body) ++ [r.body] := by simp
end MoulinUnaided.Engine.Witness.Enter
