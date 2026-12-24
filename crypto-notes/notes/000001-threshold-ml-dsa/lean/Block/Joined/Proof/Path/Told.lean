import Block.Engine.Proof.Witness.EnterObey
import Block.Engine.Proof.Witness.EnterReply
import Block.Joined.Witness.Told
/-! # A party ends with the outputs that its replies tell -/
open _root_.Common MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine.Witness.Enter
open Classical Finset
variable {G : Setup} {α β : Type} {bs : List (Got G)}

/-- After the replies `bs`, oldest first, each end of the program meets `Post` on all replies. -/
def Heeds (Post : List (Got G) → α → Prop) : List (Got G) → PartyProg G (Option α) → Prop
  | bs, .ret a => ∀ x ∈ a, Post bs x
  | bs, .coin _ k => ∀ i, Heeds Post bs (k i)
  | bs, .ask (.draw _) k => ∀ z, Heeds Post bs (k z)
  | bs, .ask (.send _) k => ∀ x : Got G, Heeds Post (bs ++ [x]) (k x)
def Stop.Heeds (Post : List (Got G) → α → Prop) (bs : List (Got G)) : Stop G (Option α) → Prop
  | .inl a => ∀ x ∈ a, Post bs x
  | .inr (_, k) => ∀ x : Got G, Enter.Heeds Post (bs ++ [x]) (k x)
/-- The outputs that the party keeps are those of the program on the replies. -/
def Says (L : Layout G) (bs : List (Got G)) (k : Kept G) : Prop := ∃ r1 r2 r3 l, bs = r1 :: r2 :: r3 :: l ∧
  ∀ out ∈ k.out, replayed (program L r3.body.cells r3.g r2.coin.1.2) ⟨r3.g, 0, []⟩ (l.map (·.body)) = some (some out)
variable {P : List (Got G) → α → Prop} {Q : List (Got G) → β → Prop}
theorem Heeds.hops {p : PartyProg G (Option α)} {r} (h : Hops p r) (hp : Heeds P bs p) : r.Heeds P bs := by
  induction h with
  | ret a => exact hp
  | coin i _ ih => exact ih (hp i)
  | draw z _ _ ih => exact ih (hp z)
  | fly m k => exact hp
theorem heeds_true (p : PartyProg G (Option α)) : ∀ bs, Heeds (fun _ _ => True) bs p := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | coin n k ih => exact fun _ i => ih i _
  | ask x k ih => cases x <;> exact fun _ z => ih z _
theorem Heeds.mono {P' : List (Got G) → α → Prop} (h : ∀ l a, P l a → P' l a) {p : PartyProg G (Option α)} (hp : Heeds P bs p) : Heeds P' bs p := by
  induction p generalizing bs with
  | ret a => exact fun x e => h _ _ (hp x e)
  | coin n k ih => exact fun i => ih i (hp i)
  | ask x k ih => cases x <;> exact fun z => ih z (hp z)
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
    | send m => exact fun x => ih x (hp x) fun l a h => by rw [List.append_assoc] at h ⊢; exact hf _ a h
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
theorem heeds_call {m : Sent G} {f : Got G → Steps G α} (hf : ∀ x : Got G, Heeds P (bs ++ [x]) (f x).run) :
    Heeds P bs (OptionT.lift (Coin.call (Port.send m) : PartyProg G _) >>= f).run := hf
theorem heeds_fly {D : Scene G} {j n} {m : Sent G} {f : Got G × Scene G → Steps G α}
    (hf : ∀ (x : Got G) V, Heeds P (bs ++ [x]) (f (x, { D with V := V })).run) : Heeds P bs (D.exchange j n m >>= f).run := by
  unfold Scene.exchange
  simp only [bind_assoc, pure_bind]
  exact heeds_call fun x => heeds_guard (hf x _)
theorem heeds_opening {e : Echo} {c} {f : Coins G → Steps G α} (hf : ∀ b c, Heeds P (bs ++ [b]) (f c).run) :
    Heeds P bs (opening e c >>= f).run := fun x => hf x x.coin
theorem heeds_toss {f : Coins G → Steps G α} (hf : ∀ x, Heeds P bs (f x).run) : Heeds P bs (toss >>= f).run := heeds_lift (Quiet.unif _) hf
theorem heeds_shows (D : Scene G) (j σ given) (R : Rounds G (Option β)) {say} (h seen) (hL : R.Lists say)
    {f : Option β × Heard G × List (Form × Moulin.Fp) → Steps G α} (hn : ∀ h s, f (none, h, s) = failure)
    (hf : ∀ b h' s (l : List (Got G)), replayed R h (l.map (·.body)) = some (some b) → Heeds P (bs ++ l) (f (some b, h', s)).run) :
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
    refine heeds_call fun x => heeds_guard (ih _ _ _ (hL _) fun b h' s l e => ?_)
    rw [List.append_assoc]; exact hf b h' s (x :: l) e
theorem replayed_append {R : Rounds G β} {h l b} (e : replayed R h l = some b) (l') : replayed R h (l ++ l') = some b := by
  induction R generalizing h l with
  | done c => exact e
  | step toss y v k ih =>
    cases l with
    | nil => cases e
    | cons r l => exact ih _ e
theorem Says.append {L : Layout G} {k} (h : Says L bs k) (l) : Says L (bs ++ l) k :=
  let ⟨r1, r2, r3, l', e, h⟩ := h
  ⟨r1, r2, r3, l' ++ l, e ▸ rfl, fun out ho => List.map_append ▸ replayed_append (h out ho) _⟩

attribute [local irreducible] Heeds family elt Quiet
theorem heeds_middle (D : Scene G) (hL : D.L.Fits D.t) (j σ given lo) (a b r : Got G) (hb : D.c1 = b.coin.1) :
    Heeds (fun bs x => Says D.L bs x.1) [a, b, r] (D.middle j σ given lo r).run := by
  unfold Scene.middle
  refine heeds_shows D j σ given _ _ _ (hL.lists _ _ _) (fun _ _ => rfl) fun out h' s l e =>
    heeds_toss fun c => heeds_opening fun r' c => heeds_pure (Says.append ⟨a, b, r, l, rfl, fun out' e' => ?_⟩ _)
  obtain rfl : out = out' := Option.some.inj e'
  rwa [hb] at e
theorem heeds_front (D : Scene G) (hL : D.L.Fits D.t) (j x m) : Heeds (fun bs F => Says D.L bs F.kept) [] (D.front j x m).run := by
  unfold Scene.front
  refine heeds_fly fun r1 V => ?_
  dsimp only [liftM_eq]
  refine heeds_lift (quiet_six (Quiet.draw _)) fun ga => heeds_toss fun c => heeds_fly fun r2 V => ?_
  dsimp only [liftM_eq]
  refine heeds_guard (heeds_lift (Quiet.unif _) fun u => heeds_lift (Quiet.family fun _ => Quiet.elt _ (Quiet.draw _)) fun pm => ?_)
  unfold Scene.products
  simp only [bind_assoc, pure_bind]
  refine heeds_guard (heeds_fly fun r3 V => heeds_guard ?_)
  exact (heeds_middle _ (by exact hL) j _ _ _ r1 r2 r3 rfl).bind fun l a h => heeds_pure h
theorem heeds_back {L : Layout G} (F : Front G) (h : Says L bs F.kept) (j x m mw me) : Heeds (Says L) bs (F.back j x m mw me toss).run := by
  unfold Front.back Scene.finish
  simp only [bind_assoc, liftM_eq]
  refine heeds_guard (heeds_lift (quiet_six (Quiet.cube _)) fun cu => heeds_lift (quiet_six (Quiet.draw _)) fun ga => ?_)
  refine heeds_fly fun r V => heeds_toss fun c => heeds_opening fun r c => heeds_guard (heeds_guard ?_)
  exact heeds_fly fun r V => heeds_guard (heeds_pure (((h.append _).append _).append _))
theorem tells_crew {D : Scene G} (hL : D.L.Fits D.t) (j) : Heeds (fun bs k => j ∈ D.t.old → Says D.L bs k) [] (crew D j) := by
  by_cases hj : j ∈ D.t.old
  · rw [crew, if_pos hj, liftM_eq]
    refine Heeds.mono (fun _ _ h _ => h) (heeds_lift (Quiet.drawn j) fun x => ?_)
    unfold Scene.party
    exact (heeds_front D hL j x _).bind fun l F h => heeds_lift (.secrets _ _) fun ⟨mw, me⟩ => heeds_back F h ..
  · exact (heeds_true _ _).mono fun _ _ _ h => absurd h hj
end MoulinBlock.Engine.Witness.Enter
