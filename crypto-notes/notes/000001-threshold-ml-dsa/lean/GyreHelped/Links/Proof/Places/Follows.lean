import GyreHelped.Links.Proof.Places.Kem
/-! # The simulator on the fine table -/
noncomputable section
namespace GyreHelped.Links.Places
open Classical Function Common Common.Channels GyreHelped.Engine
open Common.Channels.Fixed (pinH)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key}

section Generic
variable {N : Net} {S : ℕ} (z : Kem.Seeds κ (N.Pair S) (N.Link S))
/-- A read of a value under a key, in the public or the private table. -/
def atCell : N.Cell κ → Bool | .inl (.use ..) | .inr (.use ..) => true | _ => false
theorem ideal_quiet (a : N.Ask κ) (ha : (a matches .use .. | .raw _) = false) (b) : (Net.ideal z a b).Calls atCell 0 := by
  have e (y) (k : κ.EK) : (Net.enclose z y k).Calls atCell 0 := by
    cases y; exacts [.sample _ _, trivial]
  have kw (f r σ a q m c) : (Net.keyWith z f r σ a q m c).Calls atCell 0 :=
    .ite trivial (.ite (.call_zero rfl 0) (.call_zero rfl 0))
  have pe {β : Type} (a : N.P) {f : N.P → Net.Tables N κ β} (h : ∀ b, (f b).Calls atCell 0) : (Net.peers a f).Calls atCell 0 :=
    calls_eachOf fun _ => .ite (h _).map trivial
  cases a with
  | raw | use => cases ha
  | tag r me q t =>
    simp only [Net.ideal]
    cases b.ends.key r me q (.inr t)
    exacts [trivial, .ite (.map (.call_zero rfl 0)) (.map (.call_zero rfl 0))]
  | test r me T t τ =>
    refine .ite (calls_before (calls_eachOf fun q => .ite ?_ trivial) fun _ => trivial) trivial
    cases b.ends.key r me q (.inr (t q))
    exacts [trivial, .ite (.ite (.call_zero rfl 0) trivial) (.call_zero rfl 0)]
  | nonce => exact .ite (.map (.call_zero rfl 0)) trivial
  | _ =>
    simp only [Net.ideal]
    split
    all_goals
      repeat' first
        | exact trivial | exact e _ _ | exact kw .. | exact Prog.Calls.call_zero rfl 0 | refine .ite ?_ ?_
        | refine pe _ fun _ => ?_ | refine .map ?_ | refine calls_before ?_ fun _ => ?_
theorem ideal_use {G : Type} {RG : G → Type} {g g' : (x : N.Cell κ) → x.Out} {r me q out y} {c : N.Out y → N.Out y} (h₀ : c default = default)
    (h₁ : ∀ k a b, g' (.inl (.use k a b y)) = c (g (.inl (.use k a b y)))) (h₂ : ∀ r a b, g' (.inr (.use r a b y)) = c (g (.inr (.use r a b y))))
    (b) : ((Net.ideal z (.use r me q out y) b).via fun w => (pure (g' w) : Prog G RG _)) =
      (fun r => (c r.1, r.2)) <$> (Net.ideal z (.use r me q out y) b).via fun w => pure (g w) := by
  simp only [Net.ideal]
  cases b.ends.key r me q (.inl y) with
  | none => exact congrArg (fun v => Prog.ret (v, b)) h₀.symm
  | some k =>
    simp only [Option.elim_some]
    split_ifs
    all_goals refine congrArg Prog.ret (Prod.ext ?_ rfl)
    exacts [h₂ .., h₂ .., h₁ .., h₁ ..]
end Generic

/-- The simulator's tables with their streams cut. -/
def cutOwn (g : (x : Own p L κ) → x.Out) : (x : Own p L κ) → x.Out := fun x => cutOut ofOwn x (g x)
theorem ideal_cut {S : ℕ} (z : Kem.Seeds κ ((net p L).Pair S) ((net p L).Link S)) (g : (x : Own p L κ) → x.Out) (a b) :
    ((Net.ideal z a b).via fun w => (pure (cutOwn g (.inr w)) : Prog (Engine.Move p L) Engine.Move.Reply _)) =
      (fun r => (cutAsk a r.1, r.2)) <$> (Net.ideal z a b).via fun w => pure (g (.inr w)) := by
  have other (ha) := via_congr_calls (ideal_quiet z a ha b) (h := fun w => (pure (cutOwn g (.inr w)) : Prog (Engine.Move p L) Engine.Move.Reply _))
    (h' := fun w => pure (g (.inr w))) fun x hx => by rcases x with x | x <;> cases x <;> first | rfl | cases hx
  cases a with
  | raw x => rfl
  | use r me q out y => exact ideal_use z (cutValue_default y) (fun _ _ _ => rfl) (fun _ _ _ => rfl) b
  | _ => exact (other rfl).trans (id_map _).symm
theorem own_streams (x : Own p L κ) (e) (h : ofOwn x = some e) : (unif (Fin p.len → Fq)).map e.symm = x.law := by
  rcases x with x | x | x
  · cases h
  · exact raw_streams x e h
  · cases x with
    | use k a b y => cases y <;> first | (cases h; exact PMF.map_id _) | cases h
    | _ => cases h
instance (x : Own p L κ) : Countable x.Out := by
  rcases x with x | x | x <;> cases x <;> infer_instance

variable (cap : Cap p) {S : ℕ} (z : Kem.Seeds κ ((net p L).Pair S) ((net p L).Link S))
/-- Off the links, the simulator reads no stream. -/
theorem respond_quiet (x : In p L ⊕ Signal p L) (u) :
    (Lazy.respond cap z (.inr x) u).Calls (fun | .inr (.inr _) => true | _ => false) 0 := by
  obtain ⟨u, l⟩ := u
  rcases x with (x | ⟨d, t⟩ | ⟨d, j, g⟩) | x
  · exact .map (.call_zero rfl 0)
  · refine .map (.map (.map ?_))
    cases u.2.coin d t <;> exact .call_zero rfl 0
  · refine .map (.map (.map ?_))
    cases u.2.lock d j g <;> exact .call_zero rfl 0
  · refine .map (.map ?_)
    cases x <;> simp only [hear, done]
    all_goals repeat' first | exact trivial | exact Prog.Calls.call_zero rfl 0 | refine .map ?_ | split | (unfold Option.elim; split)
theorem respond_pin (g : (x : Own p L κ) → x.Out) (x : Call p L κ ⊕ Peek p L κ) (u) :
    (respond cap z x u).via (pinH (parts ofOwn g)) = ((expand x).serve (Lazy.respond cap z) u).via (pinH g) := by
  have t : (fun y => (thin (RG := Engine.Move.Reply (p := p) (L := L)) ofOwn y).via (pinH (parts ofOwn g))) = pinH (cutOwn g) :=
    funext fun y => thin_pin ofOwn g y
  rcases x with (a | x) | x
  · obtain ⟨u, l⟩ := u
    refine (via_via _ _ _).trans ((congrArg (Prog.via · _) t).trans (.symm ?_))
    refine (congrArg (Prog.via _) (serve_map_call (Lazy.respond cap z) (.inl a) _ _)).trans ?_
    simp only [Lazy.respond, Links.respond, via_map, via_via, table, via_call, pinH, ideal_cut, Functor.map_map]
  · refine (via_via _ _ _).trans ((congrArg (Prog.via · _) t).trans (.trans ?_ (congrArg (Prog.via _) (serve_call (Lazy.respond cap z) (.inr x) u)).symm))
    refine via_congr_calls (respond_quiet cap z x u) fun y hy => ?_
    rcases y with y | y | y
    exacts [rfl, rfl, nomatch hy]
  · rfl
theorem respond_signal (x : Call p L κ) (u) :
    (cutSignal x).serve (Lazy.respond cap z) u = (Lazy.respond cap z x u).via (beside cutMove) := by
  obtain ⟨u, l⟩ := u
  have m (mv : Engine.Move p L) : (move mv : Links.Outer p L κ _).via (beside cutMove) =
      (cutMove mv).via fun a => call (R := Two Engine.Move.Reply Own.Out) (.inl a) := via_call _ _
  have tb (y : Own p L κ) : (table y).via (beside cutMove) = table y := via_call _ _
  rcases x with a | (x | ⟨d, t⟩ | ⟨d, j, g⟩) | x
  · simp only [cutSignal, serve_call, Lazy.respond, Links.respond, via_map, via_via, tb]
  · rfl
  · simp only [cutSignal, serve_call, Lazy.respond, Links.respond, look, via_map]
    cases u.2.coin d t <;> rfl
  · simp only [cutSignal, serve_call, Lazy.respond, Links.respond, look, via_map]
    cases u.2.lock d j g <;> rfl
  · cases x <;> simp only [cutSignal, signal, serve_call, Lazy.respond, Links.respond, via_map, hear, done, Lazy.named, Core.after]
    all_goals first
      | rfl
      | (split <;> rfl)
      | (generalize u.2.label _ = o; cases o <;> rfl)
      | (generalize u.2.kids _ = o; cases o <;> rfl)

variable (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L)
theorem simulator_same (hp : p.Ok) (hs : L.ℓ * sl.d ≤ 3124) (hC : PartiesCut) (hN : PartiesNeat) (𝒜 : Adversary p L κ) :
    (simulator cap H E sl 𝒜).Same ((Lazy.simulator cap H E sl (lift 𝒜)).via cutMove) := by
  unfold simulator Lazy.simulator
  rw [via_bind, via_sample]
  refine .right _ fun z => ?_
  rw [aside_via]
  refine same_fine ofOwn Own.law own_streams fun g => ?_
  unfold run Lazy.run
  have e := congrArg (fun c => (·.1.1) <$> Prog.serve (Lazy.respond cap z) c ((.empty, .empty), []))
    (served_cut cap H E sl hp hs Role.Bad 𝒜 (fun a => (z.keys (none, a)).1) hC hN)
  simp only [serve_map, Functor.map_map, serve_via, respond_signal] at e
  rw [via_map (beside cutMove), via_serve (g := beside cutMove)]
  refine .trans ?_ (congrArg (Prog.via _) e).symm
  rw [via_map, via_map, via_serve, via_serve]
  simp only [respond_pin]
theorem follows_pr (hp : p.Ok) (hs : L.ℓ * sl.d ≤ 3124) (hE : EngineCut) (hC : PartiesCut) (hN : PartiesNeat) (𝒜 : Adversary p L κ) (count n : ℕ) :
    (Layer.W H E).Pr (Engine.game H E sl count n (simulator cap H E sl 𝒜)) =
      (Layer.W H E).Pr (Engine.game H E sl count n (Lazy.simulator cap H E sl (lift 𝒜))) := by
  rw [← hE p L sl H E (Lazy.simulator cap H E sl (lift 𝒜)) count n hp hs]
  refine Prog.Same.pr ?_ _
  unfold Engine.game play
  exact .left (.right _ fun ω => .left (Engine.Lazy.same_aside _ ((simulator_same cap H E sl hp hs hC hN 𝒜).serve _ _)) _) _
end GyreHelped.Links.Places
