import MoulinUnaided.Proof.Active.EngineRuns
/-! # The outputs of a run that deals nothing are a function of the task and the bodies of its replies -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Probed
open Common Moulin.Engine Classical Finset Function
variable {G : Setup} {β γ : Type}

/-- The outputs as a function of the replies to come, oldest first. -/
abbrev Future (G : Setup) := List (Body G) → Option Results
def follow : Rounds G (Option Results) → Heard G → Future G
  | .done b, _, _ => b
  | .step .., _, [] => none
  | .step toss say _ k, h, r :: l => let h' : Heard G := ⟨if toss then 0 else h.g, if say then r.y else h.y, r.vals⟩; follow (k h') h' l
def told (L : Layout G) : Future G
  | _ :: _ :: r :: l => follow (program L r.cells 0) ⟨0, 0, []⟩ l
  | _ => none
/-- The program never opens toss 4, and its result meets Q with what is left of the future. -/
inductive Tell (Q : Future G → β → Prop) : Future G → PartyProg G β → Prop
  | ret {φ a} : Q φ a → Tell Q φ (.ret a)
  | coin {φ} (m f) : (∀ i, Tell Q φ (f i)) → Tell Q φ (.coin m f)
  | draw {φ} (l f) : (∀ z, Tell Q φ (f z)) → Tell Q φ (.ask (.draw l) f)
  | send {φ} (m : Sent G) (f) : m.echo ≠ some .four → (∀ r, r.g = 0 → Tell Q (fun l => φ (r.body :: l)) (f r)) → Tell Q φ (.ask (.send m) f)
variable {Q : Future G → β → Prop} {Q' : Future G → γ → Prop} {φ : Future G} {D : Scene G} {j : Party G}
theorem Tell.bind {p : PartyProg G β} {f : β → PartyProg G γ} (h : Tell Q φ p) (hf : ∀ φ a, Q φ a → Tell Q' φ (f a)) : Tell Q' φ (p >>= f) := by
  induction h with
  | ret q => exact hf _ _ q
  | coin m g _ ih => exact .coin m _ ih
  | draw l g _ ih => exact .draw l _ ih
  | send m g a _ ih => exact .send m _ a ih
def Tells (Q : Future G → β → Prop) (φ : Future G) (p : Steps G β) : Prop := Tell (fun φ a => ∀ b ∈ a, Q φ b) φ p.run
theorem Tells.bind {p : Steps G β} {f : β → Steps G γ} (h : Tells Q φ p) (hf : ∀ φ a, Q φ a → Tells Q' φ (f a)) : Tells Q' φ (p >>= f) :=
  Tell.bind h fun φ a q => match a, q with
    | some a, q => hf φ a (q a rfl) | none, _ => .ret nofun
theorem Tells.pure {a : β} (h : Q φ a) : Tells Q φ (pure a) := .ret fun _ e => by cases e; exact h
theorem Tells.fail : Tells Q φ failure := .ret nofun
theorem Tells.guard {p : Prop} {i : Decidable p} {f : Unit → Steps G γ} (h : Tells Q' φ (f ())) : Tells Q' φ (@guard _ _ p i >>= f) := by
  cases i
  exacts [.ret nofun, h]
theorem Tells.last {p : Prop} {i : Decidable p} {Q : Future G → Unit → Prop} (h : Q φ ()) : Tells Q φ (@_root_.guard _ _ p i) := by
  cases i
  exacts [.ret nofun, .ret fun _ _ => h]
theorem Tells.quiet {p : PartyProg G β} {f : β → Steps G γ} (h : Quiet p) (hf : ∀ a, Tells Q' φ (f a)) : Tells Q' φ (OptionT.lift p >>= f) := by
  induction h with
  | ret a => exact hf a
  | coin m g _ ih => exact .coin m _ ih
  | draw l g _ ih => exact .draw l _ ih
theorem Tells.send {m : Sent G} {f : Got G → Steps G γ} (a : m.echo ≠ some .four)
    (h : ∀ r, r.g = 0 → Tells Q' (fun l => φ (r.body :: l)) (f r)) : Tells Q' φ (OptionT.lift (Coin.call (Port.send m)) >>= f) :=
  Tell.send m _ a h
theorem tells_exchange {n : ℕ} {m : Sent G} {f : Got G × Scene G → Steps G γ} (a : m.echo ≠ some .four)
    (h : ∀ r V, r.g = 0 → Tells Q' (fun l => φ (r.body :: l)) (f (r, { D with V := V }))) : Tells Q' φ (D.exchange j n m >>= f) := by
  simp only [Scene.exchange, bind_assoc, pure_bind]
  exact Tells.send a fun r e => .guard (h r _ e)
theorem tells_opening {e : Echo} {o} {f : Coins G → Steps G γ} (a : e ≠ .four) (h : ∀ c, Tells Q' (fun _ => o) (f c)) :
    Tells Q' (fun _ => o) (toss >>= fun c => opening e c >>= f) :=
  Tells.quiet .unif fun c => Tell.send { echo := some e, coin := some c } (fun r => (f r.coin).run) (by simpa using a) fun r _ => h _
theorem tells_shows {v y} (p : Rounds G (Option Results)) {say} (hp : p.Lists say) (h seen) :
    Tells (fun φ a => φ = fun _ => a.1) (follow p h) (D.shows j v y p h seen) := by
  induction p generalizing say h seen with
  | done b => exact .pure rfl
  | step toss s u k ih =>
    obtain ⟨rfl, -, hk⟩ := hp
    rw [Scene.shows]
    exact Tells.send (m := ⟨_, none, 0, none⟩) nofun fun r _ => .guard (ih _ (hk _) _ _)
/-- The future is fixed at the outputs that the party keeps. -/
def Fixed (φ : Future G) (k : Kept G) : Prop := k.out.isSome ∧ φ = fun _ => k.out
theorem tells_middle {v y lo} {r : Got G} (e : r.g = 0) (hL : ∀ cells g, (D.L.run cells g).Lists D.t.to.isSome) :
    Tells (fun φ a => Fixed φ a.1) (follow (program D.L r.body.cells 0) ⟨0, 0, []⟩) (D.middle j v y lo r) := by
  unfold Scene.middle
  rw [e]
  refine (tells_shows _ (hL ..) _ _).bind ?_
  rintro φ ⟨_ | out, h, seen⟩ rfl
  · exact .fail
  exact tells_opening nofun fun c => .pure ⟨rfl, rfl⟩
theorem tells_back {F : Front G} {x m mw me} (k : Fixed φ F.kept) : Tells Fixed φ (F.back j x m mw me toss) := by
  obtain ⟨k, rfl⟩ := k
  unfold Front.back
  refine .guard (.quiet (.family fun _ => .family fun _ => .elt (.interval _)) fun cu =>
    .quiet (.family fun _ => .family fun _ => .elt (.drawn _)) fun ga => ?_)
  refine tells_exchange nofun fun r V _ => tells_opening nofun fun c => .guard ?_
  refine Tells.bind (Q := fun φ _ => φ = fun _ => F.kept.out) (.guard ?_) fun φ _ h => .pure ⟨k, h⟩
  exact tells_exchange nofun fun r V _ => .last rfl
theorem tells_party (x) (ht : D.t.to = none) (hL : ∀ cells g, (D.L.run cells g).Lists D.t.to.isSome) : Tells Fixed (told D.L) (D.party j x) := by
  refine Tells.bind (Q := fun φ F => Fixed φ F.kept) ?_ fun φ F h => .quiet (.secrets ..) fun y => tells_back h
  unfold Scene.front
  refine tells_exchange nofun fun r V _ => ?_
  refine .quiet (.family fun _ => .family fun _ => .elt (.drawn _)) fun ga => .quiet .unif fun c => ?_
  refine tells_exchange (by simp) fun r2 V2 _ => .guard ?_
  refine .quiet .unif fun u => .quiet (.family fun _ => .elt (.drawn _)) fun pm => ?_
  refine Tells.bind (Q := fun φ a => a.1.g = 0 ∧ φ = follow (program D.L a.1.body.cells 0) ⟨0, 0, []⟩ ∧ a.2.t = D.t ∧ a.2.L = D.L)
    (.guard (tells_exchange (by simp [ht]) fun r3 V3 h3 => .guard (.pure ⟨h3, rfl, rfl, rfl⟩))) ?_
  rintro φ ⟨r3, D3⟩ ⟨h3, rfl, e, hl⟩
  dsimp only at e hl h3 ⊢
  rw [← hl]
  exact (tells_middle h3 (by rw [hl, e]; exact hL)).bind fun φ a h => .pure h
/-- The facts on the end of a program, or on its next message. -/
def Next (Q : Future G → β → Prop) (φ : Future G) : β ⊕ Sent G × (Got G → PartyProg G β) → Prop
  | .inl a => Q φ a
  | .inr (m, f) => m.echo ≠ some .four ∧ ∀ r, r.g = 0 → Tell Q (fun l => φ (r.body :: l)) (f r)
theorem Tell.leaves {F : Face G} {p : PartyProg G β} (h : Tell Q φ p) (x : Bool) : Leaves (Next Q φ) (ofCoins (advance (F := F) x p)) := by
  induction h with
  | ret q => exact q
  | coin m f _ ih => exact ih
  | draw l f _ ih => exact ih
  | send m f a b => exact ⟨a, b⟩
end MoulinUnaided.EngineWire.Probed
