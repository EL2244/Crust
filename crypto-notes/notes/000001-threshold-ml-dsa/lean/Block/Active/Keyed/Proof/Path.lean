import Block.Active.Keyed.Proof.Played
import Block.Active.Keyed.Proof.Walk
import MoulinUnaided.Refused.Keyed.Proof.Path
/-! # Both runs pass behind the screen -/
set_option maxRecDepth 8000
set_option linter.all false
noncomputable section
namespace MoulinBlock.Active.Keyed
open MoulinUnaided.Active.Keyed (Fine any map_congr)
open MoulinUnaided (Octets Bits)
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined MoulinUnaided.Played
open Block.Active.Played (G₃ trio caps limits made loaded Moves Codes relay forger opening signing paths fine0 origin0)
open MoulinBlock.EngineWire.Played (nonces)
open MoulinUnaided.EngineWire.Apart.Witness (walk_leaves walk_unvia)
open IdealSigner (Oracle)
variable [Params] {α β K₀ X : Type} {κ : Capsule K₀} {σ : Slots}

section
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits} {n : ℕ} (party : Fin σ.U → Fin Z.n)
abbrev Start (Q : Caps) (T : Tools (Z.setup C R)) (L : EngineWire.Limits) (n : ℕ) := Unit × (ℕ → (heard Q T L n).State) × (heard Q T L n).Shared
def start (s : Start Q T L n) : Cfg Q T L n := ⟨⟨s.1, C.toList.map .corrupt⟩, fun i => (s.2.1 i, .init _), s.2.2, .init _, ()⟩
def beside {γ : Type} (p : Prog (Ora (Z.setup C R)) (Ora.Ans _) γ) (t : Table T κ σ × Prop) :=
  (sided (Q := Q) (X := X) (p.via fun y => .ask (.inl (.inl y)) .ret)).serve (MoulinUnaided.Crossed.gate (O := Oracle) (RO := Oracle.Answer) (K := Octets 32) party) t
attribute [local irreducible] EngineWire.constants Engine.crs in
theorem game_split (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) (t) : (game win A).serve (MoulinUnaided.Crossed.gate party) t =
    beside (Q := Q) (X := X) party (heard Q T L n).setup t >>= fun s =>
      played party (A (s.1.1, fun i => if i ∈ C then some (s.1.2.1 i, .init _) else none)) (start s.1) s.2 >>= fun r =>
        beside (Q := Q) (X := X) party (logged win r.1.1 (plain r.1.2.log)) r.2 := by
  show (sided (Q := Q) (readers win A)).serve _ _ = _
  have sq {γ δ : Type} (p : Heard Q T κ σ X γ) (f : γ → Heard Q T κ σ X δ) : sided (p >>= f) = sided p >>= fun a => sided (f a) := via_bind ..
  unfold readers readGame
  rw [sq, serve_seq]
  refine congrArg (_ >>= ·) (funext fun s => ?_)
  dsimp only
  rw [sq, serve_seq]; rfl
attribute [local irreducible] EngineWire.constants Engine.crs in
theorem start_inv : Leaves (fun r => Inv (σ := σ) ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩ (start (Q := Q) (T := T) (L := L) (n := n) r.1) ∧ r.2 = (fun _ => none, False))
    (beside (Q := Q) (X := X) (κ := κ) (T := T) party (heard Q T L n).setup (fun _ => none, False)) := by
  unfold beside
  refine gate_fine (P := fun s => Inv (σ := σ) ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩ (start (Q := Q) (T := T) (L := L) (n := n) s)) (sided_fine (w := ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩) (t := fun _ => none) (fun _ => rfl) (Fine.via (ok := fun _ => False) (may := any) nofun ?_))
  show MoulinUnaided.Active.Keyed.Fine _ _ _ (EngineWire.constants >>= _)
  exact Fine.bind (P := fun _ => True) (Fine.calls (EngineWire.Apart.constants_free fun _ => true) nofun) fun _ _ =>
    ⟨fun i => by simp [start, Log.Corrupt], ⟨rfl, nofun, rfl, rfl, nofun, fun _ h => absurd rfl h, nofun⟩, nofun,
      fun _ => ⟨⟨fun _ => trivial, nofun⟩, fun _ h => absurd rfl h⟩, nofun⟩
theorem played_fst {γ : Type} (p : Prog (Moved Q T L n κ σ X) Moved.Ans (α × γ)) (g t) : played party (Prod.fst <$> p) g t =
    (fun r => ((r.1.1.1, r.1.2), r.2)) <$> played party p g t := by simp only [played, raised, sided, via_map, Common.serve_map]
variable {party}
attribute [local irreducible] played in
theorem ask_lift {B : Host _ Unit} {w : Known T σ} {g t} {y : Moved Q T L n κ σ X} {k : y.Ans → Prog _ _ β} {f : y.Ans → Known T σ}
    (e : screen party y w = .ask y fun r => .ret (r, f r))
    (I : Inv w g) (A : Agree w t) {a g' t'} (r : Walk B (played party (.ask y k) g (t, False)) () ((a, g'), t') ())
    (next : ∀ c g₁ t₁, Inv (f c) g₁ → Agree (f c) t₁ → Walk B (played party (k c) g₁ (t₁, False)) () ((a, g'), t') () →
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
variable {T : Tools G₃} {party : Fin σ.U → Fin 3}
attribute [local irreducible] played game beside in
theorem screened_pos [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (F₀ : K₀ → Half κ σ (MoulinUnaided.KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ) {a b}
    (ha : party (σ.host a) = 1) (hb : party (σ.host b) = 0) (hf : κ.failure < 1 / 2) {win : Goal (heard caps T limits 4).onBoard α} {win'}
    (e : ∀ a w, (logged win a w).via (forget T) = Flat.logged win' a (across w)) {γ : Type} (p : Moves T γ) (f : γ → Moves T α) {P : γ → Prop}
    (ok : Fine (moveOk T true) any P p) (few : p.Calls starts 2) (ok' : ∀ x, P x → Fine (moveOk T false) any (fun _ => True) (f x))
    (h : Block.Active.Played.Reaches Block.Witness.table (Flat.logged win').onWire (p >>= f)) :
    0 < chance party F₀ Ψ win (Block.Active.Played.handing a b (p >>= f)) := by
  obtain ⟨u, hu, da, db⟩ := MoulinUnaided.Crossed.right_of a b hf
  have ne : σ.host a ≠ σ.host b := fun q => by rw [q, hb] at ha; cases ha
  have r := walk_unvia (MoulinUnaided.Crossed.walk_at (π := plan T) (party := party) (s := first T) F₀ Ψ.prf ha hb ne u da db fun ct G =>
    ⟨2, Block.Active.Played.active_walk MoulinBlock.EngineWire.Join.forgets named_readers e h ct G⟩)
  obtain ⟨⟨v, t'⟩, _, r, q⟩ := Walk.split (f := fun r : Prop × Table T κ σ × Prop => pure (r.1 ∧ ¬ r.2.2)) r
  have q : v ∧ ¬ t'.2 := by generalize hx : True = x at q; cases q; exact hx ▸ trivial
  obtain rfl := eq_true q.1
  refine MoulinUnaided.Active.Keyed.unvoided_pos (t := t') (o := Block.Witness.table) (fun z => by cases z <;> exact Block.Witness.mem_unif _) hu ?_
  replace r := Eq.mp (congrArg (Walk _ · _ _ _) (game_split (Z := trio) party _ _ _)) r
  refine Eq.mpr (congrArg (Walk _ · _ _ _) (game_split (Z := trio) party _ _ _)) ?_
  obtain ⟨⟨s, _⟩, _, r₀, r⟩ := r.split
  obtain ⟨I, rfl⟩ := walk_leaves r₀ (start_inv (Q := caps) (Z := trio) (T := T) (L := limits) (n := 4) (X := X) (κ := κ) party)
  obtain ⟨⟨⟨x, g'⟩, t₁⟩, _, r₁, r₂⟩ := r.split
  have nl : ¬ t₁.2 := fun l => q.2 (by unfold beside at r₂; exact walk_leaves r₂ (lost_stays _ _ l))
  refine r₀.bind (Walk.bind (a := ((x, g'), t₁)) ?_ r₂)
  dsimp only [screened]
  rw [played_fst]
  refine (?_ : ∃ w', Walk _ _ () (((x, w'), g'), t₁) ()).elim fun _ m => m.map _
  refine ask_lift rfl I (fun _ => rfl) r₁ fun c g₁ t₁ I A r => ask_lift rfl I A r fun c' g₁ t₁ I A r => ask_lift rfl I A r fun _ g₁ t₁ I A r =>
    ask_lift rfl I A r fun _ g₁ t₁ I A r => lift_two p f ok few ok' I A ?_ nl r
  have f₀ : (⟨fun _ => none, [], fun _ => none, ∅, ∅⟩ : Known T σ).Free party (first T, false) a (σ.host b) := ⟨rfl, hb, ha, ne, nofun⟩
  rw [if_pos f₀, if_pos]
  · refine ⟨fun c => ?_, nofun, nofun, fun _ => le_rfl⟩
    cases c <;> simp
  · refine ⟨by simp, ha, hb, ne.symm, fun s' => ?_⟩
    by_cases x : s' = (first T, false)
    · subst x; simp only [update_self, ne_eq, Option.some.injEq]; exact fun q => ne (congrArg _ q)
    · simp [update_of_ne x]
attribute [local irreducible] Block.Active.Played.keygen Block.Active.Played.sign MoulinBlock.EngineWire.Played.session opening chance digest in
theorem plays (hA : Accepts MoulinTracked.Signer.row (2 ^ 41) 0) : Plays := fun T num msg K₀ X κ σ _ _ _ party F₀ Ψ a b c ha hb hf => by
  have ok := Fine.leaves (mild_opening c) (opening_name c)
  have path := paths MoulinBlock.EngineWire.Played.plays c (fine0 hA msg) (Block.Active.Played.values hA) origin0
  have bd := (Block.Active.Played.meets).2.2.2.2.2 T num msg K₀ X κ σ a b
  rw [unchanged _ _ _ _ _ _ _ _ _ _ _ _ _ bd.1.order bd.1.blocks, unchanged _ _ _ _ _ _ _ _ _ _ _ _ _ bd.2.order bd.2.blocks]
  constructor
  · have e : ∃ f, relay T num msg = (opening T num).run >>= f ∧ ∀ x, (True ∧ ∀ y ∈ x, T.name y.2.1 = (first T).1) →
        Fine (moveOk T false) any (fun _ => True) (f x) := by
      refine ⟨_, Prog.bind_assoc .., ?_⟩
      rintro (_ | ⟨key, old, s⟩) h
      · trivial
      exact Fine.bind (Mild.bind (Mild.bind (mild_go _ _ _ (by trivial)) fun _ => Mild.bind (mild_go _ _ _ (by trivial)) fun _ => by trivial) fun _ =>
        Mild.bind (mild_engine (session_fine (b := false) (o := 2) ⟨old, rfl, h.2 _ rfl⟩ nofun _ _ fun _ => nofun)) fun _ => .need fun _ =>
        .need fun _ => (mild_sign ..).bind fun _ => by trivial) fun _ _ => trivial
    obtain ⟨f, e, h⟩ := e
    have p := path.1
    rw [e] at p ⊢
    exact screened_pos F₀ Ψ ha hb hf Block.Active.Played.signed_eq _ f ok opening_few h p
  · refine screened_pos (party := party) F₀ Ψ ha hb hf (fun a w => unanswered_eq w a) _ _ ok opening_few (fun _ _ => ?_) path.2
    refine ⟨trivial, fun _ _ => ?_⟩
    show MoulinUnaided.Active.Keyed.Fine _ _ _ (Prog.via _ (digest _ _ _) >>= _)
    exact Fine.bind (P := fun _ => True) (Fine.via (ok := fun _ => True) (may := any) (fun _ _ => by exact ⟨trivial, fun _ _ => trivial⟩)
      (Fine.all (fun _ => trivial) _)) fun _ _ => ⟨trivial, fun _ _ => trivial⟩
omit [Params] in
theorem passes : Passes := ⟨@plays .small (@Joined.Path.admitted .small).1, @plays .large (@Joined.Path.admitted .small).2⟩
end MoulinBlock.Active.Keyed
