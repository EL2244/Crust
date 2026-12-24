import MoulinUnaided.Refused.Keyed.Proof.Played
import MoulinUnaided.Refused.Active.Main
import MoulinUnaided.Refused.Keyed.First.Proof
/-! # Both runs pass behind the screen -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active.Keyed
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined MoulinUnaided.Played
open OneKey (Tools)
open OneKey.Played (G₃ trio caps limits made loaded Moves Codes relay forger opening signing paths fine0 origin0)
open EngineWire.Played (nonces)
open EngineWire.Apart.Witness (walk_leaves walk_unvia)
open IdealSigner (Oracle)
variable {α β K₀ X : Type} {κ : Capsule K₀} {σ : Slots}

theorem unvoided_pos {O K Y Z X' : Type} {RO : O → Type} {π : KeyChain.Plan} {party : Fin σ.U → π.Id} [Inhabited Y] [AddCommGroup K]
    {F₀ : K₀ → Half κ σ (KeyChain.Context π κ σ Z) → K} {F : K → X' ⊕ π.Lab → Y × K} {hashed : π.H → X'} {D : Crossed.Reader π κ σ O RO Z K Y}
    {o : (z : O) → RO z} {ν : (z : O) → PMF (RO z)} (ho : ∀ z, o z ∈ (ν z).support) {u} (hu : u ∈ (drawAll (κ := κ) (σ := σ)).support) {t}
    (r : Walk (fun x s y s' => Walk (still o) (Crossed.keyed F hashed F₀ u (fun _ p => (u.2 p.slot).2) x) s y s')
      (D.serve (Crossed.gate party) (fun _ => none, False)) () (True, t) ()) : 0 < (Env.random ν).Pr (Crossed.unvoided party F₀ F hashed D) := by
  refine Walk.pos ho (.draw u hu (Eq.mp (congrArg (fun g => Walk _ (Prog.via g _) _ _ _) (funext fun y => ?_)) (r.map Prod.fst).via))
  rcases y with (_ | _ | _ | _) | ⟨⟨_, _⟩, _, _, _⟩ <;> rfl
theorem first_pos {O K Y Z Z' X' : Type} {RO : O → Type} {P : KeysFirst.Plans (KeysFirst.Publics κ σ)} {tag : KeysFirst.Publics κ σ → Z → Z'} {party : Fin σ.U → P.Id}
    [Inhabited Y] [AddCommGroup K] {F₀ : K₀ → Half κ σ (KeyChain.Context P.all κ σ Z') → K} {F : K → X' ⊕ P.Lab → Y × K} {hashed : ∀ e, P.H e → X'}
    {D : ∀ e, Crossed.Reader (P.at e) κ σ O RO Z K Y} {o : (z : O) → RO z} {ν : (z : O) → PMF (RO z)} (ho : ∀ z, o z ∈ (ν z).support) {u : KeysFirst.Drawn κ σ}
    (hu : u ∈ (drawAll (κ := κ) (σ := σ)).support) {t}
    (r : Walk (fun x s y s' => Walk (still o) (Crossed.keyed (π := P.at u.keys) F (hashed u.keys) (fun k x => F₀ k (KeysFirst.carry tag u.keys x)) u
      (fun _ p => (u.2 p.slot).2) x) s y s') ((D u.keys).serve (Crossed.gate (π := P.at u.keys) party) (fun _ => none, False)) () (True, t) ()) :
    0 < (Env.random ν).Pr (KeysFirst.Keyed.unvoided tag party F₀ F hashed D) := by
  refine Walk.pos ho (.draw u hu (Eq.mp (congrArg (fun g => Walk _ (Prog.via g _) _ _ _) (funext fun y => ?_)) (r.map Prod.fst).via))
  rcases y with (_ | _ | _ | _) | ⟨⟨_, _⟩, _, _, _⟩ <;> rfl
section
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits} {n : ℕ} (party : Fin σ.U → Fin Z.n)
abbrev Start (Q : Caps) (T : Tools (Z.setup C R)) (L : EngineWire.Limits) (n : ℕ) := Unit × (ℕ → (heard Q T L n).State) × (heard Q T L n).Shared
def start (s : Start Q T L n) : Cfg Q T L n := ⟨⟨s.1, C.toList.map .corrupt⟩, fun i => (s.2.1 i, .init _), s.2.2, .init _, ()⟩
def beside {γ : Type} (p : Prog (Ora (Z.setup C R)) (Ora.Ans _) γ) (t : Table T κ σ × Prop) :=
  (sided (Q := Q) (X := X) (p.via fun y => .ask (.inl (.inl y)) .ret)).serve (Crossed.gate (O := Oracle) (RO := Oracle.Answer) (K := Octets 32) party) t
attribute [local irreducible] EngineWire.constants Engine.crs in
theorem game_split (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) (t) : (game win A).serve (Crossed.gate party) t =
    beside (Q := Q) (X := X) party (heard Q T L n).setup t >>= fun s =>
      played party (A (s.1.1, fun i => if i ∈ C then some (s.1.2.1 i, .init _) else none)) (start s.1) s.2 >>= fun r =>
        beside (Q := Q) (X := X) party (logged win r.1.1 (plain r.1.2.log)) r.2 := by
  show (sided (Q := Q) (named win A)).serve _ _ = _
  have sq {γ δ : Type} (p : Heard Q T κ σ X γ) (f : γ → Heard Q T κ σ X δ) : sided (p >>= f) = sided p >>= fun a => sided (f a) := via_bind ..
  unfold named readGame
  rw [sq, serve_seq]
  refine congrArg (_ >>= ·) (funext fun s => ?_)
  dsimp only
  rw [sq, serve_seq]; rfl
attribute [local irreducible] EngineWire.constants Engine.crs in
theorem start_inv : Leaves (fun r => Inv (σ := σ) ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩ (start (Q := Q) (T := T) (L := L) (n := n) r.1) ∧ r.2 = (fun _ => none, False))
    (beside (Q := Q) (X := X) (κ := κ) (T := T) party (heard Q T L n).setup (fun _ => none, False)) := by
  unfold beside
  refine gate_fine (P := fun s => Inv (σ := σ) ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩ (start (Q := Q) (T := T) (L := L) (n := n) s)) (sided_fine (w := ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩) (t := fun _ => none) (fun _ => rfl) (Fine.via (ok := fun _ => False) (may := any) nofun ?_))
  show Fine _ _ _ (EngineWire.constants >>= _)
  exact Fine.bind (P := fun _ => True) (Fine.calls (EngineWire.Apart.constants_free fun _ => true) nofun) fun _ _ =>
    ⟨fun i => by simp [start, Log.Corrupt], ⟨rfl, nofun, rfl, rfl, nofun, fun _ h => absurd rfl h, nofun⟩, nofun,
      fun _ => ⟨⟨fun _ => trivial, nofun⟩, fun _ h => absurd rfl h⟩, nofun⟩
theorem played_fst {γ : Type} (p : Prog (Asked Q T L n κ σ X) Asked.Ans (α × γ)) (g t) : played party (Prod.fst <$> p) g t =
    (fun r => ((r.1.1.1, r.1.2), r.2)) <$> played party p g t := by simp only [played, raised, sided, via_map, Common.serve_map]
variable {party}
attribute [local irreducible] played in
theorem ask_lift {B : Host _ Unit} {w : Known T σ} {g t} {y : Asked Q T L n κ σ X} {k : y.Ans → Prog _ _ β} {f : y.Ans → Known T σ}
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
theorem screened_walk [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (F) {a b}
    (ha : party (σ.host a) = 1) (hb : party (σ.host b) = 0) (u : KeysFirst.Drawn κ σ) (da : κ.decaps (u.1 (σ.host a)).2 (u.2 a).1 = (u.2 a).2)
    (db : κ.decaps (u.1 (σ.host b)).2 (u.2 b).1 = (u.2 b).2) {win : Goal (heard caps T limits 4).onBoard α} {win'}
    (e : ∀ a w, (logged win a w).via (forget T) = OneKey.logged win' a (across w)) {γ : Type} (p : Moves T γ) (f : γ → Moves T α) {P : γ → Prop}
    (ok : Fine (moveOk T true) any P p) (few : p.Calls starts 2) (ok' : ∀ x, P x → Fine (moveOk T false) any (fun _ => True) (f x))
    (h : OneKey.Played.Reaches MoulinUnaided.Witness.table (OneKey.logged win').onWire (p >>= f)) :
    ∃ t', Walk (fun x s y s' => Walk (still MoulinUnaided.Witness.table) (Crossed.keyed (π := plan T) F (flat T) F₀ u (fun _ p => (u.2 p.slot).2) x) s y s')
      ((game win (screened party (Played.handing a b (p >>= f)))).serve (Crossed.gate party) (fun _ => none, False)) () (True, t') () := by
  have ne : σ.host a ≠ σ.host b := fun q => by rw [q, hb] at ha; cases ha
  have r := walk_unvia (Crossed.walk_at (π := plan T) (party := party) (s := first T) F₀ F ha hb ne u da db fun ct G =>
    ⟨2, Played.active_walk engine_forgets named_readers e h ct G⟩)
  obtain ⟨⟨v, t'⟩, _, r, q⟩ := Walk.split (f := fun r : Prop × Table T κ σ × Prop => pure (r.1 ∧ ¬ r.2.2)) r
  have q : v ∧ ¬ t'.2 := by generalize hx : True = x at q; cases q; exact hx ▸ trivial
  obtain rfl := eq_true q.1
  refine ⟨t', ?_⟩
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
attribute [local irreducible] game in
theorem screened_pos [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ) {a b}
    (ha : party (σ.host a) = 1) (hb : party (σ.host b) = 0) (hf : κ.failure < 1 / 2) {win : Goal (heard caps T limits 4).onBoard α} {win'}
    (e : ∀ a w, (logged win a w).via (forget T) = OneKey.logged win' a (across w)) {γ : Type} (p : Moves T γ) (f : γ → Moves T α) {P : γ → Prop}
    (ok : Fine (moveOk T true) any P p) (few : p.Calls starts 2) (ok' : ∀ x, P x → Fine (moveOk T false) any (fun _ => True) (f x))
    (h : OneKey.Played.Reaches MoulinUnaided.Witness.table (OneKey.logged win').onWire (p >>= f)) :
    0 < chance party F₀ Ψ win (Played.handing a b (p >>= f)) := by
  obtain ⟨u, hu, da, db⟩ := Crossed.right_of a b hf
  obtain ⟨t', r⟩ := screened_walk F₀ Ψ.prf ha hb u da db e p f ok few ok' h
  exact unvoided_pos (fun z => by cases z <;> exact MoulinUnaided.Witness.mem_unif _) hu r
attribute [local irreducible] digest in
theorem guess_fine (msg) (x : Option (Key × ℕ × Engine.Crs G₃)) : Fine (moveOk T false) any (fun _ => True) (do
    let key := x.elim (keyOf 0 0) (·.1)
    let A ← OneKey.Played.oracle (.expandA key.1)
    let mu ← Prog.via OneKey.Played.oracle (digest (fun y => call (Oracle.hash y)) ⟨key.1, A, key.2⟩ msg)
    let y ← OneKey.Played.oracle (.hash (mu ++ w1Encode (highBits (A.app (offsetVec 0)))))
    pure (⟨⟨key, OneKey.Played.com⟩, msg, take 48 y, offsetVec 0, fun _ => false⟩ : Forgery τ) : Moves T _) := by
  refine ⟨trivial, fun _ _ => ?_⟩
  show Fine _ _ _ (Prog.via _ (digest _ _ _) >>= _)
  exact Fine.bind (P := fun _ => True) (Fine.via (ok := fun _ => True) (may := any) (fun _ _ => by exact ⟨trivial, fun _ _ => trivial⟩)
    (Fine.all (fun _ => trivial) _)) fun _ _ => ⟨trivial, fun _ _ => trivial⟩
attribute [local irreducible] OneKey.Played.keygen OneKey.Played.sign EngineWire.Played.session opening chance digest in
theorem passes : Passes := fun T num msg _ _ _ _ _ _ _ party F₀ Ψ a b c ha hb hf => by
  have ok := Fine.leaves (mild_opening c) (opening_name c)
  have path := paths EngineWire.Played.plays c (fine0 msg) OneKey.Played.values origin0
  constructor
  · have e : ∃ f, relay T num msg = (opening T num).run >>= f ∧ ∀ x, (True ∧ ∀ y ∈ x, T.name y.2.1 = (first T).1) →
        Fine (moveOk T false) any (fun _ => True) (f x) := by
      refine ⟨_, Prog.bind_assoc .., ?_⟩
      rintro (_ | ⟨key, old, s⟩) h
      · trivial
      exact Fine.bind (Mild.bind (mild_engine (session_fine (b := false) (o := 2) ⟨old, rfl, h.2 _ rfl⟩ nofun _ _ fun _ => nofun)) fun _ => .need fun _ =>
        .need fun _ => (mild_sign ..).bind fun _ => by trivial) fun _ _ => trivial
    obtain ⟨f, e, h⟩ := e
    have p := path.1.2.1
    rw [e] at p ⊢
    exact screened_pos F₀ Ψ ha hb hf (fun a w => delivered_eq w a) _ f ok opening_few h p
  · have one := screened_pos (party := party) F₀ Ψ ha hb hf (fun a w => unanswered_eq w a) _ _ ok opening_few (fun x _ => guess_fine msg x) (path.2 rfl)
    rw [kept _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (goal_calls _)] at one
    rw [forgery_eq]
    exact one.trans_le (Refused.Active.larger.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
attribute [local irreducible] OneKey.Played.keygen EngineWire.Played.session opening digest game screened KeysFirst.Keyed.unvoided KeysFirst.real Env.Pr in
theorem passes_first : PassesFirst := by
  intro K₀ X X' κ σ _ _ _ T num msg party tag F₀ Ψ a b c ha hb hf
  obtain ⟨u, hu, da, db⟩ := Crossed.right_of a b hf
  obtain ⟨t', r⟩ := screened_walk (T := T (KeysFirst.Drawn.keys u)) (party := party) (fun k x => F₀ k (KeysFirst.carry (P := KeysFirst.plans T) tag (KeysFirst.Drawn.keys u) x))
    Ψ.prf ha hb u da db (fun a w => unanswered_eq w a) _ _ (Fine.leaves (mild_opening (c _)) (opening_name (c _))) opening_few (fun x _ => guess_fine msg x)
    ((paths EngineWire.Played.plays (c _) (fine0 msg) OneKey.Played.values origin0).2 rfl)
  let B (e) := screened party (Played.handing (κ := κ) (X := X) a b (forger (T e) (num e) msg))
  have one := first_pos (P := KeysFirst.plans T) (tag := tag) (F₀ := F₀) (hashed := fun e => flat (T e)) (D := KeysFirst.games B) (ν := Oracle.law)
    (fun z => by cases z <;> exact MoulinUnaided.Witness.mem_unif _) hu r
  rw [KeysFirst.Keyed.unvoided_eq (P := KeysFirst.plans T) _ _ _ _ _ (KeysFirst.games B) fun e => never_lost _ (fun a _ => goal_calls _ a _) _] at one
  exact (one.trans_le (Refused.Active.larger.2 _ _ _ _ _ _ _ _ _ _ _ _ party T tag F₀ Ψ B)).trans_eq KeysFirst.Keyed.forgery_eq.symm
end MoulinUnaided.Active.Keyed
