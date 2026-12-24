import MoulinUnaided.Tries.Second.Proof.Control
/-! # With one try the forger never wins -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active.Tries.Second
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined MoulinUnaided.Played
open OneKey (Tools closed keyFor seat)
open OneKey.Played (G₃ trio caps limits made Moves Net inEngine resource oracle go need)
open EngineWire.Played (nonces crowd turn)
open EngineWire.Apart (leaves_state leaves_map leaves_mono)
open EngineWire.Apart.Witness (walk_leaves walk_unvia)
open IdealSigner (Oracle)
open Keyed (Known any Table sided Heard screen screened members lost_stays gate_keeps gate_fine sided_fine calm seated session_tail turn_fine)
open Screen
variable {β K₀ X : Type} {κ : Capsule K₀} {σ : Slots} {T : Tools G₃} {party : Fin σ.U → Fin 3}
abbrev lifted (p : Moves T β) : Prog (Keyed.Asked caps T twice 4 κ σ X) Keyed.Asked.Ans β := p.via recast
attribute [local irreducible] EngineWire.Played.round EngineWire.Played.turn in
theorem attempt_fine {num} (c : Codes T num) (s o) : Keyed.Fine (inPlay (κ := κ) (σ := σ) (X := X) T (o = 0)) any (fun r => ∀ x ∈ r, T.name x.1 = (made, nonces made o))
      (lifted (attempt T num s o).run) ∧ Keyed.Fine (fun _ => True) (silent (κ := κ) (σ := σ) (X := X)) (· = none) (lifted (attempt T num s o).run) := by
  constructor
  · refine Keyed.Fine.via (ok := fun x => ∃ y, x = .ideal none (.inl (.engine y)) ∧ inPlay (κ := κ) (σ := σ) (X := X) T (o = 0) (.inl (.ideal none (.inl (.engine y))))) (may := any)
      (by rintro _ ⟨y, rfl, h⟩; exact ⟨h, fun _ _ => trivial⟩) (Keyed.Fine.bind (P := fun _ => True) (Keyed.Fine.bind (P := fun _ => True) (Keyed.Fine.via
        (ok := fun y => inPlay (κ := κ) (σ := σ) (X := X) T (o = 0) (.inl (.ideal none (.inl (.engine y))))) (may := any) (fun y h => ?_) ?_)
          fun _ _ => trivial) ?_)
    · refine ⟨⟨y, rfl, h⟩, fun r _ => ?_⟩
      show Keyed.Fine _ _ _ (Option.elim _ _ _)
      cases r.join; exacts [fun _ => trivial, trivial]
    · obtain ⟨f, e, h⟩ := session_tail (T := T) made o s 21 fun d => ⟨num (made, nonces made o) d, keyOf 0 0, 0, 0⟩
      rw [e]
      refine Keyed.Fine.bind (turn_fine fun _ j _ => by exact ⟨⟨rfl, rfl⟩, fun _ _ => trivial⟩) fun _ _ => (h _).weaken ?_
      rintro ((_ | _ | _ | _ | _ | _ | _) | _) q <;> first | exact ⟨rfl, trivial⟩ | exact q.elim | skip
      obtain ⟨-, d, rfl⟩ := q
      exact ⟨rfl, fun e => e ▸ c ..⟩
    · rintro (_ | ⟨_ | _, k, d, _⟩) -
      exacts [nofun, nofun, by rintro _ ⟨⟩; exact c ..]
  · let may : (x : Move (Real (closed caps T limits 4) T.suite)) → x.Reply → Prop
      | .ideal _ (.inl (.engine (.inl (.pass ..)))), r => r = some (some none) | _, _ => True
    let may' : (y : OneKey.Played.Asked T) → EngineWire.Asking _ T.engine y → Prop | .inl (.pass ..), r => r = none | _, _ => True
    refine Keyed.Fine.via (ok := fun _ => True) (may := may) (fun x _ => ?_) (Keyed.Fine.bind (P := fun r => ∃ x, r = some x ∧ x.1 = none) (Keyed.Fine.bind (P := (·.1 = none))
      (Keyed.Fine.via (ok := fun _ => True) (may := may') (fun y _ => ?_) ?_) fun _ h => by exact ⟨_, rfl, h⟩) ?_)
    · rcases x with _ | _ | _ | ⟨_, (_ | _ | _ | (_ | _ | _ | _ | _ | _ | _) | _) | _⟩ <;> first | exact ⟨trivial, fun _ => id⟩ | trivial
    · refine ⟨trivial, fun r m => ?_⟩
      show Keyed.Fine _ _ _ (Option.elim _ _ _)
      rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact (Keyed.Fine.all (fun _ => trivial) _).mono fun _ _ => trivial | skip
      cases m; rfl
    · refine (Keyed.Fine.all (fun _ => trivial) _).bind fun _ _ => (Keyed.Fine.all (fun _ => trivial) _).bind fun _ _ => (Keyed.Fine.all (fun _ => trivial) _).bind fun _ _ =>
        (Keyed.Fine.all (fun _ => trivial) _).bind fun _ _ => Keyed.Fine.bind (P := (· = none)) ?_ fun _ h => by exact h
      cases (Engine.honest made.old).head?; exacts [rfl, ⟨trivial, fun _ => id⟩]
    · rintro _ ⟨⟨_, _⟩, rfl, rfl⟩; rfl
theorem keygen_fine (sid me) : Keyed.Fine (outer (κ := κ) (σ := σ) (X := X) T True sid) any (fun _ => True) (lifted (OneKey.Played.keygen sid me).run) := by
  let ok : Move (Real (closed caps T limits 4) T.suite) → Prop
    | .oracle _ | .ideal _ (.inr (.G ..)) => True | .step _ _ x => x.isRight ∨ ∃ c, x = .inl (.keygen c (.keygen sid)) | _ => False
  let M {β : Type} (p : Net T β) := Keyed.Fine ok any (fun _ => True) p.run
  have bd {β γ : Type} {p : Net T β} {f : β → Net T γ} (h : M p) (h' : ∀ x, M (f x)) : M (p >>= f) := Keyed.Fine.bind h fun | some x, _ => h' x | none, _ => trivial
  have nd {β γ : Type} {x : Option β} {f : β → Net T γ} (h : ∀ x, M (f x)) : M (need x >>= f) := by cases x; exacts [trivial, h _]
  have o (z) : M (OptionT.lift (oracle (T := T) z)) := ⟨trivial, fun _ _ => trivial⟩
  have g (i n x e) : M (go (T := T) i n (.inr x) e) := Keyed.Fine.map ⟨.inl rfl, fun _ _ => trivial⟩
  have g' (i n e) : M (go (T := T) i n (.inl (.keygen OneKey.Played.com (.keygen sid))) e) := Keyed.Fine.map ⟨.inr ⟨_, rfl⟩, fun _ _ => trivial⟩
  have r (n x e u) : M (OneKey.Played.round n (.inr x) e u) := bd (g ..) fun _ => bd (g ..) fun _ => nd fun _ => nd fun _ => trivial
  have v (n x p u) : M (OneKey.Played.vow n x p u) := bd (g ..) fun _ => bd (g ..) fun _ => nd fun _ => nd fun _ =>
    bd (p := .mk (resource _)) (by exact ⟨trivial, fun _ _ => trivial⟩) fun _ => bd (g ..) fun _ => bd (g ..) fun _ => nd fun _ => nd fun _ => trivial
  refine Keyed.Fine.via (ok := ok) (may := any) (fun x h => ?_) (bd (bd (g' ..) fun _ => bd (g' ..) fun _ => nd fun _ => nd fun _ => trivial) fun _ => bd (r ..) fun _ =>
    bd (v ..) fun _ => bd (o _) fun _ => bd (o _) fun _ => bd (r ..) fun _ => bd (v ..) fun _ => nd fun _ => nd fun _ =>
      bd (bd (g ..) fun _ => bd (g ..) fun _ => trivial) fun _ => trivial)
  rcases x with _ | ⟨_, _, x⟩ | _ | ⟨_, _ | _ | _ | _⟩ <;> first | exact h.elim | exact ⟨trivial, fun _ _ => trivial⟩ | exact ⟨⟨trivial, h⟩, fun _ _ => trivial⟩
/-- Whatever the store holds, nothing is noted. -/
theorem Kept.any {I} {u : Whole T κ σ} (h : Kept I u) : Kept (fun _ => True) u := ⟨⟨h.1.inv, h.1.runs, h.1.idle, h.1.mute, trivial⟩, h.2⟩
attribute [local irreducible] OneKey.Played.keygen attempt digest moved in
theorem forger_mute {num} (c : Codes T num) (msg) {u : Whole T κ σ} (K : Kept Bare u) :
    Leaves (Kept (fun _ => True) ·.2) ((lifted (X := X) (forger T num msg)).serve (moved party) u) := by
  have sq {β γ : Type} (p : Moves T β) (f : β → Moves T γ) (u : Whole T κ σ) : (lifted (X := X) (p >>= f)).serve (moved party) u =
    (lifted p).serve (moved party) u >>= fun r => (lifted (f r.1)).serve (moved party) r.2 := by rw [lifted, via_bind, serve_seq]
  have full (y) (u : Whole T κ σ) {f} (o : inPlay (X := X) T f y) (K : Kept (Full T) u) : Leaves (Kept (Full T) ·.2) (moved party y u) :=
    leaves_mono (engine_move (I := Full T) (J := Full T) (fun y z o h => leaves_mono (store_full y z o h) fun _ => .inr) store_full y u o K) fun _ q => q.elim (·.2) id
  rw [forger, sq]
  refine EngineWire.Apart.leaves_bind (P := (Kept (fun _ => True) ·.2)) ?_ fun r K => leaves_mono (lasting (outer_move (st := False) (sid := 0) nofun) (P := fun _ => True) ?_ K)
    fun _ q => q.2
  swap
  · refine Keyed.Fine.via (ok := (· matches .oracle _)) (may := any) (fun x h => by cases x <;> first | exact ⟨trivial, fun _ _ => trivial⟩ | cases h) ⟨rfl, fun _ _ => ?_⟩
    show Keyed.Fine _ _ _ (Prog.via _ (digest _ _ _) >>= _)
    exact Keyed.Fine.bind (P := fun _ => True) (Keyed.Fine.via (ok := fun _ => True) (may := any) (fun _ _ => by exact ⟨rfl, fun _ _ => trivial⟩)
      (Keyed.Fine.all (fun _ => trivial) _)) fun _ _ => ⟨rfl, fun _ _ => trivial⟩
  erw [sq]
  refine EngineWire.Apart.leaves_bind (lasting (outer_move (st := False) (sid := 0) nofun) (P := fun _ => True) (p := lifted (resource (.inl .crs))) (by exact ⟨trivial, fun _ _ => trivial⟩) K) ?_
  rintro ⟨_ | s, u⟩ ⟨-, K⟩; · exact K.any
  erw [sq]
  refine EngineWire.Apart.leaves_bind (either (engine_move store_bare store_full) (fun y u => full y u) (((attempt_fine c s 0).1.mono fun _ _ => trivial).weaken
    fun y h => by simpa using h) (attempt_fine c s 0).2 K) ?_
  rintro ⟨_ | x, u⟩ K; · exact K.elim (·.2.any) (·.any)
  replace K := K.resolve_left fun q => nomatch q.1
  erw [sq]
  refine EngineWire.Apart.leaves_bind (lasting (fun y u => full y u) (attempt_fine c s 2).1 K) ?_
  rintro ⟨_ | ⟨sid, me⟩, u⟩ ⟨h, K⟩; · exact K.any
  refine leaves_mono (lasting (outer_move fun _ b F => by_contra fun n => apart ?_) (keygen_fine sid me) K) fun _ q => q.2.any
  exact (Prod.mk.inj ((h _ rfl).symm.trans (F.2 _ n))).2
theorem unvoided_zero {O K Y Z X' : Type} {RO : O → Type} {π : KeyChain.Plan} {party : Fin σ.U → π.Id} [Inhabited Y] [AddCommGroup K]
    {F₀ : K₀ → Half κ σ (KeyChain.Context π κ σ Z) → K} {F : K → X' ⊕ π.Lab → Y × K} {hashed : π.H → X'} {D : Crossed.Reader π κ σ O RO Z K Y} {E : Env O RO}
    (h : Leaves (¬ ·.1) (D.serve (Crossed.gate party) (fun _ => none, False))) : E.Pr (Crossed.unvoided party F₀ F hashed D) = 0 :=
  Common.Threshold.Witness.Idle.pr_zero _ _ fun _ => EngineWire.Apart.leaves_via (leaves_map h) _
section
variable {G : ℕ} {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits} {n : ℕ} (party : Fin σ.U → Fin Z.n)
attribute [local irreducible] EngineWire.constants Engine.crs in
theorem start_bare (t : Table T κ σ × Prop) : Leaves (fun r => r.1.2.1 = (fun _ => (.init, ∅)) ∧ r.1.2.2.2.1.1 = .empty)
    (Keyed.beside (Q := Q) (X := X) party (heard G Q T L n).setup t) := by
  unfold Keyed.beside
  refine EngineWire.Apart.leaves_serve (P := fun r : Start G Q T L n => r.2.1 = (fun _ => (.init, ∅)) ∧ r.2.2.2.1.1 = .empty)
    (EngineWire.Apart.leaves_via (EngineWire.Apart.leaves_via ?_ _) _) _ _
  show Leaves _ (EngineWire.constants >>= _)
  exact EngineWire.Apart.leaves_bind (EngineWire.Apart.leaves_all (P := fun _ => True) _ fun _ => trivial) fun _ _ => ⟨rfl, rfl⟩
theorem unborn (a : Forgery τ) {g : Screen.Cfg G Q T L n} (h : ∀ i n y, ¬ g.log.Noted i n y) (t : Table T κ σ × Prop) :
    Leaves (¬ ·.1) (Keyed.beside (Q := Q) (X := X) party (logged ((board G Q T L n).bearing.unanswered 4) a (plain g.log)) t) := by
  unfold Keyed.beside
  refine EngineWire.Apart.leaves_serve (P := (¬ ·)) (EngineWire.Apart.leaves_via (EngineWire.Apart.leaves_via ?_ _) _) _ _
  refine EngineWire.Apart.leaves_bind (P := (¬ ·)) (EngineWire.Apart.leaves_bind (EngineWire.Apart.leaves_all (P := fun _ => True) _ fun _ => trivial) fun _ _ q => ?_)
    fun _ n q => n q.1
  obtain f | ⟨j, -, i, -, n, t, -, x, o, l, m, e⟩ := q.2.1
  · exact f
  obtain ⟨y, m, q⟩ := List.mem_map.1 m
  cases y <;> cases q
  exact h _ _ _ ⟨_, _, _, m, e⟩
attribute [local irreducible] played game Keyed.beside in
theorem zero_of [AddCommGroup (Octets 32)] (F₀ Ψ) (A : Player Q T L n κ σ X (Forgery τ)) (h : ∀ x (s : Start G Q T L n), Screen.Inv (σ := σ) ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩ (start s) →
    s.2.1 = (fun _ => (.init, ∅)) → s.2.2.2.1.1 = .empty → Leaves (fun r => ∀ i n y, ¬ r.1.2.log.Noted i n y)
      (played party ((A x).serve (screen party) ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩) (start s) (fun _ => none, False))) : forgery G party F₀ Ψ A = 0 := by
  refine unvoided_zero ?_
  rw [game_split]
  refine EngineWire.Apart.leaves_bind (leaves_and (start_inv party) (start_bare party _)) ?_
  rintro ⟨s, _⟩ ⟨⟨I, rfl⟩, e, e'⟩
  refine EngineWire.Apart.leaves_bind (P := fun r => ∀ i n y, ¬ r.1.2.log.Noted i n y) ?_ fun r h => unborn party _ h _
  dsimp only [screened]
  rw [played_fst]
  exact leaves_map (h _ s I e e')
end
theorem handing_mute {p : Moves T β} {I} (h : ∀ u : Whole T κ σ, Kept Bare u → Leaves (Kept I ·.2) ((lifted (X := X) p).serve (moved party) u)) (a b a' b' x) {u : Whole T κ σ}
    (K : Kept Bare u) : Leaves (Kept I ·.2) ((handing (X := X) a b a' b' p x).serve (moved party) u) := by
  have hd (o a b u) (K : Kept Bare u) : Leaves (Kept Bare ·.2) ((hand (T := T) (X := X) (κ := κ) o a b).serve (moved party) u) :=
    leaves_mono (lasting (outer_move (st := False) (sid := 0) nofun) (P := fun _ => True) (by exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩) K) fun _ q => q.2
  rw [handing, serve_seq]
  refine EngineWire.Apart.leaves_bind (hd _ _ _ _ K) fun _ K => ?_
  rw [serve_seq]
  exact EngineWire.Apart.leaves_bind (hd _ _ _ _ K) fun _ K => h _ K
attribute [local irreducible] played forger handing in
theorem loses : Loses := fun T num msg K₀ X κ σ _ party F₀ Ψ a b a' b' c => zero_of (Z := trio) party F₀ Ψ _ fun x s I e e' => by
  have K : Kept Bare (κ := κ) (⟨fun _ => none, [], fun _ => none, ∅, ∅⟩, start s, fun _ => none, False) :=
    ⟨⟨I, nofun, fun i n => by simp only [start, e]; rfl, fun _ _ _ => by simp [start, Log.Noted], by
      rw [show (start s).shared.1.2.1.1 = .empty from e']; exact ⟨rfl, rfl⟩⟩, fun _ => rfl, rfl⟩
  exact Eq.mpr (congrArg (Leaves _) (played_serve _ (⟨fun _ => none, [], fun _ => none, ∅, ∅⟩, start s, fun _ => none, False)))
    (leaves_map (leaves_mono (handing_mute (fun _ => forger_mute c msg) a b a' b' x K) fun _ q => q.1.mute))
end MoulinUnaided.Active.Tries.Second
