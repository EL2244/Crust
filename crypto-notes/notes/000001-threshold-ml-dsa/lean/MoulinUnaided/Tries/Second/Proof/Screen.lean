import MoulinUnaided.Tries.Second.Statement
import MoulinUnaided.Tries.Proof.Top
import MoulinUnaided.Refused.Keyed.Proof.Path
/-! # A path of the forger stays a path behind the screen -/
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
variable {α β K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
section
variable {G : ℕ} {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits} {n : ℕ} {party : Fin σ.U → Fin Z.n}
  {w : Known T σ} {g : Screen.Cfg G Q T L n}
theorem played_lost (p : Prog (Keyed.Asked Q T L n κ σ X) Keyed.Asked.Ans β) (t : Table T κ σ × Prop) (h : t.2) : Leaves (·.2.2) (played party p g t) := lost_stays _ t h
theorem read_fine {x : Move (Real (heard G Q T L n) T.suite)} {P} (h : Keyed.Fine (fun _ => True) any P ((carry x).serve (wired (board G Q T L n)).answer g)) :
    Keyed.Fine (fun | .inl (.inr _) => False | _ => True) any P (reading (RX := Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) (board G Q T L n) (.inl x) g) :=
  Keyed.Fine.via (fun y o => by cases y <;> exact ⟨o, fun _ _ => trivial⟩) h
theorem ideal_keeps {c x P} (h : Keyed.Fine (fun _ => True) any P (Screen.answer (.ideal c x) g)) (t : Table T κ σ × Prop) :
    Leaves (fun r => P r.1 ∧ r.2.1 = t.1) (played (X := X) party (call (.inl (.ideal c x))) g t) := by
  rw [played, Screen.raised, via_call]
  simp only [up, Prog.via, Prog.bind, Prog.serve]
  exact gate_keeps (Keyed.Fine.bind (read_fine (P := P) (x := .ideal c x) (Keyed.Fine.bind h fun _ => id)) fun _ => id) t
theorem engine_reads (c : Option ℕ) (hc : ∀ i ∈ c, g.log.Corrupt i) (y) (hy : JoinedWhole.isBase Q T.engine y = false) {a}
    (h : Keyed.Fine (·.isRight) any (· = (a, g.shared.1.1.2)) (EngineWire.Named.lines T.wider (rules n) L g.shared.1.1.1 y g.shared.1.1.2)) :
    Keyed.Fine (fun _ => True) any (fun r => r.1 = some (some a) ∧ r.2 = g) (Screen.answer (.ideal c (.inl (.engine y))) g) := by
  have op {γ : Type} {P : γ → Prop} {p : Prog (Ora (Z.setup C R)) (Ora.Ans _) γ} (h : Keyed.Fine (fun _ => True) any P p) :
      Keyed.Fine (fun _ => True) any P (p.via (oraL (τ := τ) (Γ := T.suite))) := Keyed.Fine.via (fun _ _ => by exact ⟨trivial, fun _ _ => trivial⟩) h
  refine .ite (fun _ => Keyed.Fine.map (Keyed.Fine.map (op (.ite (fun b => ?_) fun _ => Keyed.Fine.map ?_)))) fun c => absurd hc c
  · rw [hy] at b; cases b
  refine (Keyed.Fine.serve (I := (· = g.shared.1.2)) ?_ h rfl).mono ?_
  · rintro (_ | y) _ o rfl
    · cases o
    · exact ⟨trivial, fun _ _ => ⟨trivial, rfl⟩⟩
  · rintro ⟨_, _⟩ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
attribute [local irreducible] EngineWire.Named.lines played in
theorem idle_leaves (I : Screen.Inv w g) {k} (m : k ∉ w.moved) (v tags) (t : Table T κ σ × Prop) :
    Leaves (fun r => (r.1.1 = some (some none) ∧ r.1.2 = g) ∧ r.2.1 = t.1)
      (played (X := X) party (call (R := Keyed.Asked.Ans) (Sum.inl (.ideal none (.inl (.engine (.inl (.pass k v tags))))))) g t) :=
  ideal_keeps (engine_reads none (fun _ e => by cases e) (.inl (.pass k v tags)) rfl (a := none) (EngineWire.Keyed.lines_idle I.eng m v tags)) t
variable (party)
abbrev Start (G : ℕ) (Q : Caps) (T : Tools (Z.setup C R)) (L : EngineWire.Limits) (n : ℕ) := Unit × (ℕ → (heard G Q T L n).State) × (heard G Q T L n).Shared
def start (s : Start G Q T L n) : Screen.Cfg G Q T L n := ⟨⟨s.1, C.toList.map .corrupt⟩, fun i => (s.2.1 i, .init _), s.2.2, .init _, ()⟩
attribute [local irreducible] EngineWire.constants Engine.crs in
theorem game_split (win : Goal (heard G Q T L n).onBoard α) (A : Player Q T L n κ σ X α) (t) : (game win A).serve (Crossed.gate party) t =
    Keyed.beside (Q := Q) (X := X) party (heard G Q T L n).setup t >>= fun s =>
      played party (A (s.1.1, fun i => if i ∈ C then some (s.1.2.1 i, .init _) else none)) (start s.1) s.2 >>= fun r =>
        Keyed.beside (Q := Q) (X := X) party (logged win r.1.1 (plain r.1.2.log)) r.2 := by
  show (sided (Q := Q) (named win A)).serve _ _ = _
  have sq {γ δ : Type} (p : Heard Q T κ σ X γ) (f : γ → Heard Q T κ σ X δ) : sided (p >>= f) = sided p >>= fun a => sided (f a) := via_bind ..
  unfold named readGame
  rw [sq, serve_seq]
  refine congrArg (_ >>= ·) (funext fun s => ?_)
  dsimp only
  rw [sq, serve_seq, show ∀ x, upward G A x = Screen.raised G (A x) from fun _ => congrArg (Prog.via · _) (funext fun y => by cases y <;> rfl)]; rfl
attribute [local irreducible] EngineWire.constants Engine.crs in
theorem start_inv : Leaves (fun r => Screen.Inv (σ := σ) ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩ (start (G := G) (Q := Q) (T := T) (L := L) (n := n) r.1) ∧ r.2 = (fun _ => none, False))
    (Keyed.beside (Q := Q) (X := X) (κ := κ) (T := T) party (heard G Q T L n).setup (fun _ => none, False)) := by
  unfold Keyed.beside
  refine gate_fine (P := fun s => Screen.Inv (σ := σ) ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩ (start (G := G) (Q := Q) (T := T) (L := L) (n := n) s)) (sided_fine (w := ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩) (t := fun _ => none) (fun _ => rfl) (Keyed.Fine.via (ok := fun _ => False) (may := any) nofun ?_))
  show Keyed.Fine _ _ _ (EngineWire.constants >>= _)
  exact Keyed.Fine.bind (P := fun _ => True) (Keyed.Fine.calls (EngineWire.Apart.constants_free fun _ => true) nofun) fun _ _ =>
    ⟨fun i => by simp [start, Log.Corrupt], ⟨rfl, nofun, rfl, rfl, nofun, fun _ h => absurd rfl h, nofun⟩, nofun,
      fun _ => ⟨⟨fun _ => trivial, nofun⟩, fun _ h => absurd rfl h⟩, nofun⟩
theorem played_fst {γ : Type} (p : Prog (Keyed.Asked Q T L n κ σ X) Keyed.Asked.Ans (α × γ)) (g : Screen.Cfg G Q T L n) (t) : played party (Prod.fst <$> p) g t =
    (fun r => ((r.1.1.1, r.1.2), r.2)) <$> played party p g t := by simp only [played, Screen.raised, sided, via_map, Common.serve_map]
variable {party}
omit w g
attribute [local irreducible] played in
theorem ask_lift {B : Host _ Unit} {w : Known T σ} {g : Screen.Cfg G Q T L n} {t} {y : Keyed.Asked Q T L n κ σ X} {k : y.Ans → Prog _ _ β} {f : y.Ans → Known T σ}
    (e : screen party y w = .ask y fun r => .ret (r, f r))
    (I : Screen.Inv w g) (A : Keyed.Agree w t) {a g' t'} (r : Walk B (played party (.ask y k) g (t, False)) () ((a, g'), t') ())
    (next : ∀ c g₁ t₁, Screen.Inv (f c) g₁ → Keyed.Agree (f c) t₁ → Walk B (played party (k c) g₁ (t₁, False)) () ((a, g'), t') () →
      ∃ w', Walk B (played party ((k c).serve (screen party) (f c)) g₁ (t₁, False)) () (((a, w'), g'), t') ()) :
    ∃ w', Walk B (played party ((Prog.ask y k).serve (screen party) w) g (t, False)) () (((a, w'), g'), t') () := by
  rw [Prog.ask_eq, played_bind] at r
  rw [Prog.ask_eq, serve_seq, serve_call, played_bind]
  obtain ⟨⟨⟨c, g₁⟩, t₁, l₁⟩, _, r₁, r₂⟩ := r.split
  have q : Walk B (played party (screen party y w) g (t, False)) () (((c, f c), g₁), t₁, l₁) () := by
    rw [e, Prog.ask_eq, played_bind]; refine r₁.bind ?_
    unfold played; exact .ret _ _
  obtain ⟨I₁, A₁, rfl⟩ := walk_leaves q (screen_leaves I A y)
  exact (next c g₁ t₁ I₁ A₁ r₂).imp fun _ u => q.bind u
end
variable {T : Tools G₃} {party : Fin σ.U → Fin 3} {w : Known T σ} {g : Screen.Cfg 2 caps T twice 4}
abbrev side (T : Tools G₃) (o : ℕ) : (plan T).S := ((made, nonces made o), 0, 1)
def Ours (s : EngineWire.Name G₃) : Prop := ∃ o, (o = 0 ∨ o = 2) ∧ s = (made, nonces made o)
def engineOk (T : Tools G₃) : OneKey.Played.Asked T → Prop
  | .inl (.start j t) => j ≠ (2 : Fin 3) ∧ t = made
  | .inl (.begin _ ns) => Ours (made, ns)
  | .inl (.pass _ v _) => Ours (T.name v.sid)
  | _ => True
def moveOk (T : Tools G₃) {L : EngineWire.Limits} : Move (Real (closed caps T L 4) T.suite) → Prop
  | .ideal c (.inl (.engine y)) => c = none ∧ engineOk T y
  | .step _ _ (.inr (_, .passed ..)) => False
  | _ => True
structure Seen (w : Known T σ) : Prop where
  keyed : ∀ o, o = 0 ∨ o = 2 → ∀ c, (w.keyed (side T o, c)).isSome
  runs : ∀ y ∈ w.runs, y.1 ≠ (2 : Fin 3) ∧ y.2 = made
  nonces : ∀ k, ∀ ns ∈ w.nonces k, Ours (made, ns)
theorem Seen.ready (h : Seen w) (k) : w.Ready k := fun y e ns n j m o => by
  obtain ⟨i, t⟩ := y
  obtain ⟨i₂, rfl⟩ : i ≠ 2 ∧ t = made := h.runs _ (List.mem_of_getElem? e)
  have j₂ : j ≠ 2 := fun x => o (by rw [x]; exact Finset.mem_singleton_self _)
  have mm : min i j = 0 ∧ max i j = 1 := by
    have := (Finset.mem_erase.1 m).1
    exact (by decide : ∀ i j : Fin 3, i ≠ 2 → j ≠ 2 → j ≠ i → min i j = 0 ∧ max i j = 1) i j i₂ j₂ this
  obtain ⟨u, hu, q⟩ := h.nonces k ns n
  cases q
  refine ⟨(side T u, decide (i = 1)), h.keyed u hu _, ?_⟩
  rw [mm.1, mm.2]; exact ⟨_, rfl, rfl⟩
theorem Seen.serves (h : Seen w) {k : ℕ} {v : Entry} (o : Ours (T.name v.sid)) : ∀ y ∈ w.runs[k]?, w.Serves (v.sid, taskOf v.key y.2) := by
  intro y e i hi j hj ci cj ne
  obtain ⟨y, t⟩ := y
  obtain ⟨-, rfl⟩ : y ≠ 2 ∧ t = made := h.runs _ (List.mem_of_getElem? e)
  obtain ⟨u, hu, q⟩ := o
  have all (S : Finset (Fin 3)) : S.image trio.card ⊆ {0, 1, 2} := fun x m => by
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 m
    exact (by decide : ∀ z : Fin 3, z.val ∈ ({0, 1, 2} : Finset ℕ)) z
  have sub : members (taskOf v.key made) ⊆ {0, 1, 2} := Finset.union_subset (all _) (all _)
  have : min i j = 0 ∧ max i j = 1 := by
    have a := sub hi; have b := sub hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at a b ci cj; omega
  have root : (MadeKeys.plan T).root (keyFor T ((v.sid, taskOf v.key made), min 0 1, max 0 1)) = some (side T u, false) := by
    rw [OneKey.keyFor_of (T := T) (t := taskOf v.key made) (a := 0) (b := 1) (seated 0) (seated 1)]
    show some ((T.name v.sid, _), false) = _
    rw [q]; rfl
  rw [this.1, this.2]; exact ⟨_, h.keyed u hu _, _, root, rfl⟩
def askOk (T : Tools G₃) : Keyed.Asked caps T twice 4 κ σ X → Prop | .inl x => moveOk T x | .inr _ => False
theorem played_ret (a : β) (t) : played (X := X) (κ := κ) party (.ret a) g t = .ret ((a, g), t) := rfl
theorem played_draw {γ : Type} (d : PMF γ) (k : γ → Prog (Keyed.Asked caps T twice 4 κ σ X) Keyed.Asked.Ans β) (t) :
    played party (.draw d k) g t = .draw d fun b => played party (k b) g t := rfl
attribute [local irreducible] Keyed.Known.Ready Keyed.Known.Serves played in
theorem lift {B : Host _ Unit} (p : Prog (Keyed.Asked caps T twice 4 κ σ X) Keyed.Asked.Ans β) (ok : Keyed.Fine (askOk T) any (fun _ => True) p) {t : Table T κ σ}
    (I : Screen.Inv w g) (A : Keyed.Agree w t) (S : Seen w) {a g' t'} (l : ¬ t'.2) (r : Walk B (played party p g (t, False)) () ((a, g'), t') ()) :
    ∃ w', Walk B (played party (p.serve (screen party) w) g (t, False)) () (((a, w'), g'), t') () := by
  induction p generalizing w g t with
  | ret x =>
    erw [played_ret] at r
    cases r; exact ⟨w, by erw [played_ret]; exact .ret _ _⟩
  | draw d k ih =>
    erw [played_draw] at r
    cases r with | draw c hc r => exact (ih c (ok c) I A S r).imp fun _ q => by erw [played_draw]; exact .draw c hc q
  | ask x k ih =>
    rw [Prog.ask_eq, played_bind] at r
    rw [Prog.ask_eq, serve_seq, played_bind, serve_call]
    obtain ⟨⟨⟨y, g₁⟩, t₁, l₁⟩, _, r₁, r₂⟩ := r.split
    have nl : ¬ l₁ := fun q => l (walk_leaves r₂ (played_lost _ _ q))
    suffices ∃ w₁, Walk B (played (X := X) party (screen party x w) g (t, False)) () (((y, w₁), g₁), t₁, l₁) () ∧ Seen w₁ by
      obtain ⟨w₁, q, S₁⟩ := this
      obtain ⟨I₁, A₁, rfl⟩ := walk_leaves q (screen_leaves I A _)
      exact (ih y (ok.2 y trivial) I₁ A₁ S₁ r₂).imp fun _ u => q.bind u
    have pass (f : x.Ans → Known T σ) : Walk B (played (X := X) party (.ask x fun r => .ret (r, f r)) g (t, False)) () (((y, f y), g₁), t₁, l₁) () := by
      rw [Prog.ask_eq, played_bind]; exact r₁.bind (by erw [played_ret]; exact .ret _ _)
    have o := ok.1
    rcases x with (z | ⟨i, n, x | ⟨x, _ | _ | _ | _⟩⟩ | _ | ⟨c, (_ | _ | _ | (_ | ⟨j, u⟩ | ⟨n, ns⟩ | ⟨n, r, held, sum, tags⟩ | ⟨n, v, tags⟩ | _ | _) | _) | _⟩) | _
    any_goals first | exact ⟨w, pass fun _ => w, S⟩ | exact o.elim
    · refine ⟨_, pass _, ?_⟩
      split_ifs
      swap; · exact S
      exact ⟨S.keyed, fun y e => (List.mem_append.1 e).elim (S.runs y) fun e => by cases List.mem_singleton.1 e; exact o.2, S.nonces⟩
    · refine ⟨_, pass _, ?_⟩
      split_ifs
      swap; · exact S
      refine ⟨S.keyed, S.runs, fun k ns' e => ?_⟩
      by_cases x : k = n
      · subst x; cases (update_self ..).symm.trans e; exact o.2
      · exact S.nonces k ns' ((update_of_ne x ..).symm.trans e)
    · simp only [screen, if_pos (S.ready n)]
      refine ⟨_, pass _, ?_⟩
      split_ifs; exacts [⟨S.keyed, S.runs, S.nonces⟩, S]
    · have sv := S.serves (k := n) (v := v) o.2
      have rd := S.ready n
      by_cases nm : n ∈ w.moved
      · simp only [screen]
        rw [if_pos ⟨rd, nm, sv⟩]
        exact ⟨_, pass _, S.keyed, S.runs, S.nonces⟩
      simp only [screen, nm, false_and, and_false, if_false]
      obtain rfl := o.1
      obtain ⟨⟨e, e₁⟩, e₂⟩ := walk_leaves r₁ (idle_leaves I nm v tags (t, False))
      cases e; cases e₁; cases e₂; cases eq_false nl
      exact ⟨w, by erw [played_ret]; exact .ret _ _, S⟩

/-! ## The moves of the forger -/
theorem session_fine {o} (ho : o = 0 ∨ o = 2) (s n) {v : Engine.Piece → Entry} (hv : ∀ d, T.name (v d).sid = (made, nonces made o)) :
    Keyed.Fine (engineOk T) any (fun _ => True) (EngineWire.Played.session (F := (rest caps trio {2} 256).face) T.wider made o s (rules 4) n v) := by
  obtain ⟨f, e, h⟩ := session_tail (T := T) made o s n v
  rw [e]
  refine Keyed.Fine.bind (turn_fine fun _ j m => ?_) fun _ _ => (h _).weaken ?_
  · refine ⟨⟨?_, rfl⟩, fun _ _ => trivial⟩
    rintro rfl; exact (Finset.mem_sdiff.1 (EngineWire.Played.mem_crowd.1 m)).2 (by decide)
  · rintro ((_ | _ | _ | _ | _ | _ | _) | _) q <;> first | trivial | exact q.elim | skip
    · exact ⟨o, ho, by rw [q.2]⟩
    · obtain ⟨rfl, d, rfl⟩ := q; exact ⟨_, ho, hv d⟩
/-- A relay that may stop makes moves of this kind alone. -/
def Mild (p : Net T β) : Prop := Keyed.Fine (moveOk T) any (fun _ => True) p.run
theorem Mild.bind {γ : Type} {p : Net T β} {f : β → Net T γ} (hp : Mild p) (hf : ∀ x, Mild (f x)) : Mild (p >>= f) :=
  Keyed.Fine.bind hp fun | some x, _ => hf x | none, _ => trivial
theorem Mild.need {γ : Type} {x : Option β} {f : β → Net T γ} (hf : ∀ x, Mild (f x)) : Mild (need x >>= f) := by cases x; exacts [trivial, hf _]
theorem mild_go (i n x) {e : T.suite.Proof} (h : calm e) : Mild (go i n x e) := by
  refine Keyed.Fine.map ⟨?_, fun _ _ => trivial⟩
  rcases x with _ | _; · trivial
  cases e <;> first | trivial | exact h
theorem mild_round (n x) {e} (h : Keyed.Plain (T := T) e) (u) : Mild (OneKey.Played.round n x e u) :=
  (mild_go _ _ _ (h 0)).bind fun _ => (mild_go _ _ _ (h 1)).bind fun _ => .need fun _ => .need fun _ => trivial
theorem mild_both (n x) {e} (h : Keyed.Plain (T := T) e) : Mild (OneKey.Played.both n x e) :=
  (mild_go _ _ _ (h 0)).bind fun _ => (mild_go _ _ _ (h 1)).bind fun _ => trivial
def Gives (P : β → Prop) (p : Net T β) : Prop := Keyed.Fine (moveOk T) any (fun r => ∀ x ∈ r, P x) p.run
theorem Mild.gives {γ : Type} {p : Net T β} {f : β → Net T γ} {P} (hp : Mild p) (hf : ∀ x, Gives P (f x)) : Gives P (p >>= f) :=
  Keyed.Fine.bind hp fun | some x, _ => hf x | none, _ => nofun
theorem Gives.need {γ : Type} {x : Option β} {f : β → Net T γ} {P} (hf : ∀ x, Gives P (f x)) : Gives P (need x >>= f) := by cases x; exacts [nofun, hf _]
theorem mild_vow {γ : Type} (n x v u) {f : _ → Net T γ} (hf : ∀ y, Keyed.Plain y.1 → Mild (f y)) : Mild (OneKey.Played.vow n x v u >>= f) := by
  have : Gives (Keyed.Plain ·.1) (OneKey.Played.vow (T := T) n x v u) :=
    Mild.gives (mild_go _ _ _ (by trivial)) fun _ => Mild.gives (mild_go _ _ _ (by trivial)) fun _ => .need fun _ => .need fun _ =>
      Mild.gives (p := .mk (resource _)) (by exact ⟨trivial, fun _ _ => trivial⟩) fun _ => Mild.gives (mild_go _ _ _ (by trivial)) fun _ =>
        Mild.gives (mild_go _ _ _ (by trivial)) fun _ => .need fun _ => .need fun _ => by rintro _ ⟨⟩ _; trivial
  exact Keyed.Fine.bind this fun | some x, h => hf x (h x rfl) | none, _ => trivial
theorem mild_engine {p : EngineWire.Played.Player (rest caps trio {2} 256).face T.engine β} (h : Keyed.Fine (engineOk T) any (fun _ => True) p) :
    Mild (OptionT.lift (p.via inEngine)) := Keyed.Fine.bind (P := fun _ => True) (Keyed.Fine.via (fun y o => by
  refine ⟨⟨rfl, o⟩, fun r _ => ?_⟩
  show Keyed.Fine _ _ _ (Option.elim _ _ _)
  cases r.join; exacts [fun _ => trivial, trivial]) h) fun _ _ => trivial
theorem mild_keygen (sid me) : Mild (OneKey.Played.keygen (T := T) sid me) :=
  have o (z) : Mild (OptionT.lift (oracle (T := T) z)) := ⟨trivial, fun _ _ => trivial⟩
  Mild.bind (mild_round _ _ (fun _ => by trivial) _) fun _ => Mild.bind (mild_round _ _ (fun _ => by trivial) _) fun _ => mild_vow _ _ _ _ fun _ h => (o _).bind fun _ => (o _).bind fun _ =>
    (mild_round _ _ h _).bind fun _ => mild_vow _ _ _ _ fun _ h => .need fun _ => .need fun _ => (mild_both _ _ h).bind fun _ => trivial
attribute [local irreducible] OneKey.Played.keygen EngineWire.Played.session digest in
theorem forger_fine {num} (c : Codes T num) (msg) : Keyed.Fine (askOk (κ := κ) (σ := σ) (X := X) T) any (fun _ => True) ((forger T num msg).via recast) := by
  have one (s o) (ho : o = 0 ∨ o = 2) : Mild (attempt T num s o) := (mild_engine (session_fine ho _ _ fun _ => c ..)).bind fun _ => .need fun _ => trivial
  have op : Mild (opening T num) := Mild.bind (p := .mk (resource _)) (by exact ⟨trivial, fun _ _ => trivial⟩) fun s =>
    (one s 0 (.inl rfl)).bind fun _ => (one s 2 (.inr rfl)).bind fun _ => mild_keygen ..
  refine Keyed.Fine.via (ok := moveOk T) (may := any) (fun x o => ?_) (Keyed.Fine.bind op fun _ _ => ⟨trivial, fun _ _ => ?_⟩)
  · rcases x with _ | ⟨_, _, _ | ⟨_, _ | _ | _ | _⟩⟩ | _ | ⟨_, (_ | _ | _ | _) | _⟩ <;> first | exact ⟨o, fun _ _ => trivial⟩ | trivial
  · show Keyed.Fine _ _ _ (Prog.via _ (digest _ _ _) >>= _)
    exact Keyed.Fine.bind (P := fun _ => True) (Keyed.Fine.via (ok := fun _ => True) (may := any) (fun _ _ => by exact ⟨trivial, fun _ _ => trivial⟩)
      (Keyed.Fine.all (fun _ => trivial) _)) fun _ _ => ⟨trivial, fun _ _ => trivial⟩
end MoulinUnaided.Active.Tries.Second
