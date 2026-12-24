import Graupel.Turns.Crew.Proof.Pass.Held
import Graupel.Turns.Keys.Proof.Run
import Graupel.Turns.Keys.Statement.FormZero
import Graupel.Turns.Request.Proof.Release
/-! # After key generation: the relay plays the form on request exactly -/
noncomputable section
namespace Graupel.Turns.Keys
open Classical Function Common Common.Threshold
open Graupel.OnRequest (Rule InStep)
open Graupel.Tamper (mm mb bm)
variable {Aux Mark O D N α β : Type} {RO : O → Type} {S : Scheme (terms Aux Mark) O RO} {K : Dealt S D} {o : Origin} {W : Rule S}
  {M : Model S} {note : Noting S N} {win : List N → Goal S α}

variable (W M note win) in
/-- The model, the record and the goal do not read the part that is held back, and only answered messages add entries. -/
structure Blind : Prop where
  allows : ∀ w, M.allows (W.cut w) = M.allows w
  corruptible : ∀ w, M.corruptible (W.cut w) = M.corruptible w
  goal : ∀ l a g, win l a { g with log := W.cut g.log } = win l a g
  read : ∀ κ g i run x y, note κ { g with log := W.cut g.log } (.step i run (.inr x)) (y.map fun y => (W.read (W.sent y.1), y.2)) =
    note κ g (.step i run (.inr x)) y
  refused : ∀ κ g i run x, note κ g (.step i run (.inr x)) none = []
  other : ∀ κ g x r, (∀ i run m, x ≠ .step i run (.inr m)) → note κ g x r = []
theorem Blind.host (b : Blind W M note win) {g' k g} (t : W.Tied g' (k, g)) (x κ l) :
    (W.host x k).serve (Dealt.kept (Dealt.plain M) note) ((κ, g, ()), l) =
      (fun r => (r.1, (κ, r.2, ()), Noting.held W note κ g' x r.1.1 ++ l)) <$> (W.host x k).serve M.answer g := by
  have one (y) : Dealt.kept (Dealt.plain M) note y ((κ, g, ()), l) =
    (fun r => (r.1, (κ, r.2, ()), note κ g y r.1 ++ l)) <$> M.answer y g := mm ..
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · refine (serve_map ..).trans (Eq.trans ?_ (congrArg _ (serve_map ..)).symm)
    simp only [serve_call, one, mm, b.other _ _ (.oracle z) _ nofun]; rfl
  · rcases e : k i with _ | s
    · rw [Rule.host_bad e]
      rcases x with c | x | a
      exacts [rfl, congrArg (fun y => Prog.ret (_, _, y ++ l)) (b.refused ..).symm, rfl]
    rcases x with c | x | a
    · erw [Rule.host_whole e run (.inl c)]
      simp only [serve_map, serve_call, one, mm, b.other _ _ (.step i run (.inl c)) _ nofun]; rfl
    · erw [Rule.host_whole e run (.inr x)]
      simp only [serve_map, serve_call, one, mm]
      refine congrArg (· <$> _) (funext fun r => congrArg (fun y => (_, _, y ++ l)) ((b.read κ g i run x r.1).symm.trans ?_))
      rw [Noting.held, t.log, funext t.state, t.shared]
      cases r.1 <;> rfl
    · rw [Rule.host_ask e]; rfl
  · rcases e : k i with _ | s
    · rw [Rule.host_bad' e]; rfl
    · rw [Rule.host_corrupt e]
      simp only [serve_map, serve_call, one, mm, b.other _ _ (.corrupt i) _ nofun]; rfl
  · rw [Rule.host_ideal]
    simp only [serve_map, serve_call, one, mm, b.other _ _ (.ideal c x) _ nofun]; rfl

/-- The two flags of the game at each stage of the relay. -/
def Stage.At : Stage → Option Unit → Option Bool → Prop
  | .choosing, t, b => t = some () ∧ b = none
  | .changing, t, b => t = none ∧ b = none
  | .signing, t, b => t = none ∧ b.isSome
variable (W) in
/-- The state of the game on request, beside the state of the relay and that of the whole game. -/
def Ties (s : Staged (Dealt.Held W.scheme Unit N)) (u : (Stage × (Party → Option W.Store)) × Staged (Dealt.Held S Unit N)) : Prop :=
  u.1.1.At u.2.1 u.2.2.1 ∧ s.1 = u.2.1 ∧ s.2.1 = u.2.2.1 ∧ s.2.2.1.1 = u.2.2.2.1.1 ∧ s.2.2.2 = u.2.2.2.2 ∧
    W.Tied s.2.2.1.2.1 (u.1.2, u.2.2.2.1.2.1)
variable (K o W α) in
/-- The relay's answers. -/
def relaying (x : (Move W.scheme ⊕ D) ⊕ o.Choice) (s : Stage × (Party → Option W.Store)) :
    Prog _ (Reply o (Move.Reply (S := S)) D) (Reply o Move.Reply D x × Stage × (Party → Option W.Store)) :=
  (relay K o W (α := α)).host x s
theorem relaying_change (d s k) : relaying α K o W (.inl (.inr d)) (s, k) =
    (fun _ => ((), s.casesOn .choosing .signing .signing, k)) <$> call (Sum.inl (Sum.inr d)) := by
  cases s <;> exact congrArg (fun s => (fun _ => ((), s)) <$> call (Sum.inl (Sum.inr d))) (by simp; rfl)
theorem serve_live {H : (x : Move S) → Dealt.Held S Unit N → Prog O RO _} {t b} (x k s) (u : (t.isNone ∧ b.isSome) ∨ x.isOracle) :
    ((W.host x k).via fun x => call (Sum.inl (Sum.inl x))).serve
      (staged Move.isOracle K.refusal H (Dealt.law o) K.put (K.moved fun _ u => u)) (t, b, s) =
      (fun r => (r.1, t, b, r.2)) <$> (W.host x k).serve H s := by
  rcases u with u | u
  · generalize W.host x k = p
    induction p generalizing s with
    | ret a => rfl
    | draw q k ih => exact congrArg _ (funext fun b => ih b s)
    | ask y k ih =>
      refine (serve_via ..).trans ((congrArg (· >>= _) ((serve_call ..).trans (staged_live (s := (t, b, s)) (.inl u)))).trans
        ((bm ..).trans (Eq.trans ?_ (mb ..).symm)))
      exact bind_congr fun r => (serve_via ..).symm.trans (ih r.1 r.2)
  · cases x with
    | oracle z =>
      rw [show W.host (.oracle z) k = (·, k) <$> call (Move.oracle z) from rfl, via_map, via_call, serve_map, serve_map, serve_call,
        serve_call, staged_live (s := (t, b, s)) (.inr rfl), mm, mm]
    | _ => cases u
theorem Blind.inStep (b : Blind W M note win) : InStep ((K.held W).answering o (W.model M) (Noting.held W note))
    (fun x (u : (Stage × (Party → Option W.Store)) × _) => (fun r => (r.1.1, r.1.2, r.2)) <$>
      (relaying α K o W x u.1).serve (K.answering o M note) u.2) β (Ties W) := by
  rintro x ⟨t, f, ⟨κ, g', ⟨⟩⟩, l⟩ ⟨⟨st, k⟩, _, _, ⟨_, g, ⟨⟩⟩, _⟩ φ φ' ⟨a, rfl, rfl, rfl, rfl, tied⟩ u
  dsimp only at a tied ⊢
  rcases x with (x | d) | c
  · have same : st = .signing ↔ t.isNone ∧ f.isSome := by cases st <;> simp_all [Stage.At]
    by_cases live : (t.isNone ∧ f.isSome) ∨ x.isOracle
    · have e : relaying α K o W (.inl (.inl x)) (st, k) = (fun r => (r.1, st, r.2)) <$>
          (W.host x k).via fun x => call (Sum.inl (Sum.inl x)) := if_pos (live.imp_left same.2)
      rw [e, serve_map, serve_live x k _ live, b.host tied, Dealt.answering, Dealt.hosted, staged_live (s := (t, f, _)) live,
        Dealt.kept, Dealt.plain]
      simp only [bm]
      have := Rule.inStep (W := W) (M := M) b.allows b.corruptible x g' (k, g)
        (fun r => φ (r.1, t, f, (κ, r.2, ()), Noting.held W note κ g' x r.1 ++ l))
        (fun r => φ' (r.1, (st, r.2.1), t, f, (κ, r.2.2, ()), Noting.held W note κ g' x r.1 ++ l)) tied
        fun r _ _ tied => u r _ _ ⟨a, rfl, rfl, rfl, rfl, tied⟩
      rwa [Rule.joined, bm] at this
    · have e : relaying α K o W (.inl (.inl x)) (st, k) = pure ((K.held W).refusal x, st, k) :=
        if_neg fun v => live (v.imp_left same.1)
      rw [e, Dealt.answering, Dealt.hosted, staged_refused (s := (t, f, _)) live]
      exact u _ _ _ ⟨a, rfl, rfl, rfl, rfl, tied⟩
  · rw [relaying_change]
    cases st <;> obtain ⟨rfl, a⟩ := a
    · subst a; exact u () _ ((.choosing, k), _) ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, tied⟩
    · subst a
      exact u () _ ((.signing, k), _) ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, congrArg (K.base d).table tied.pub, tied.events,
        fun i => congrArg (K.change d κ i) (tied.state i), tied.shared, tied.store⟩
    · obtain ⟨f, rfl⟩ := Option.isSome_iff_exists.1 a
      exact u () _ ((.signing, k), _) ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, tied⟩
  · cases st <;> obtain ⟨rfl, a⟩ := a
    · subst a
      exact .right (sample (o.draw c κ)) fun κ => u _ _ ((.changing, k), _) ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl,
        congrArg (IdealKeygen.fill _) tied.pub, tied.events, fun i => congrArg (K.secrets _) (tied.state i), tied.shared, tied.store⟩
    · exact u none _ ((.changing, k), _) ⟨⟨rfl, a⟩, rfl, rfl, rfl, rfl, tied⟩
    · exact u none _ ((.signing, k), _) ⟨⟨rfl, a⟩, rfl, rfl, rfl, rfl, tied⟩
/-- The relay has the chance of the adversary on request. -/
theorem Blind.relayed (b : Blind W M note win) (C A) :
    (K.held W).chance o C (W.model M) (Noting.held W note) (fun l => W.goal (win l)) A = K.chance o C M note win ((relay K o W).run A) := by
  rw [Dealt.chance_eq, Dealt.chance_eq]
  refine Prog.Same.pr ?_ _
  simp only [Hop.play, Dealt.begun, Dealt.opening, Dealt.held, via_self, bm]
  refine .right _ fun d => ?_
  have run : (relay K o W).run A (K.hide (d.1.table, fun i => if i ∈ C then some (d.2.1 i) else none)) = Prod.fst <$>
      (A ((K.held W).hide (d.1.table, fun i => if i ∈ C then some (d.2.1 i, W.empty) else none))).serve (relaying α K o W)
        (.choosing, fun i => if i ∈ C then none else some W.empty) := by
    refine congrArg₂ (fun x y => Prod.fst <$> (A (IdealKeygen.fill 0 d.1.table, x)).serve (relaying α K o W) (.choosing, y)) (funext fun i => ?_)
      (funext fun i => ?_) <;> by_cases m : i ∈ C <;> simp only [Dealt.hide, m, if_true, if_false] <;> rfl
  rw [run, serve_map, serve_serve_pair, bm, bm]
  refine b.inStep.serve (s' := ((.choosing, _), _)) _ ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, Rule.matches_start _, fun _ => rfl, rfl,
    fun i => if_congr (by simp [Log.Corrupt]) rfl rfl⟩ ?_
  rintro a ⟨_, f, ⟨_, g', _⟩, l⟩ ⟨⟨st, k⟩, t, _, ⟨κ, g, _⟩, _⟩ ⟨-, -, rfl, -, rfl, tied⟩
  refine .of_eq (congrArg ((fun w => f = some true ∧ w) <$> ·) (show W.goal (win l) a g' = win l a g from ?_))
  rw [← b.goal l a g, Rule.goal, Rule.Tied.log tied, funext tied.state, tied.shared]

/-! ## Counts -/
theorem calls_relay {m : Move S → Bool} {m' : (Move S ⊕ D) ⊕ o.Choice → Bool} {n} (e : ∀ x, m' (.inl (.inl x)) = m x) (x s)
    (u : Law.Calls m (W.host x s.2) n) : Law.Calls m' ((relay K o W (α := α)).host (.inl (.inl x)) s) n := by
  by_cases live : s.1 = .signing ∨ x.isOracle
  · exact (congrArg (Law.Calls _ · _) (if_pos live)).mpr (Law.calls_map.2 (one_mul n ▸ Hop.calls_via (k := 1) u fun x =>
      Hop.calls_call _ (by rw [e, one_mul])))
  · exact (congrArg (Law.Calls _ · _) (if_neg live)).mpr trivial
theorem relay_passes : Passes (isOracle o) (isOracle o) (relay K o W (α := α)) := by
  refine ⟨fun _ => ⟨_, rfl⟩, rfl, ?_, ?_⟩
  · rintro (((z | _ | _ | _) | _) | _) s u <;> cases u
    exact ⟨call (Sum.inl (Sum.inl (Move.oracle z))), ⟨rfl, one_pos, fun _ => trivial⟩, if_pos (.inr rfl)⟩
  · rintro ((x | d) | c) s
    exacts [calls_relay (fun _ => rfl) x s ((Rule.passes (α := Unit)).calls x _), ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩]
theorem relay_sends {A : Player o W.scheme D α} {n}
    (u : ∀ x, Law.Calls (Sum.elim (Sum.elim W.isMessage fun _ => true) fun _ => true) (A x) n) (y) :
    Law.Calls (!isOracle o ·) ((relay K o W).run A y) n := by
  refine relay_passes.calls ?_ u y
  rintro ((x | d) | c) s
  refine calls_relay (m := (!Move.isOracle ·)) (fun _ => rfl) x s ?_
  rotate_left; exact ⟨le_rfl, fun _ => trivial⟩; exact ⟨le_rfl, fun _ => trivial⟩
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · rcases x with c | x | a
    iterate 2 exact Rule.few (α := Unit) _ _ rfl
    cases e : s.2 i
    · rw [Rule.host_bad e]; trivial
    · rw [Rule.host_ask e]; trivial
  all_goals exact Rule.few (α := Unit) _ _ rfl
theorem BoundedHeld.relay {A : Player o W.scheme D α} {qH n} (u : BoundedHeld o W A qH n) : Bounded o ((relay K o W).run A) qH n :=
  fun y => ⟨relay_passes.calls relay_passes.quiet (fun x => (u x).1) y, relay_sends (fun x => (u x).2) y⟩

/-! ## The two schemes -/
theorem OnRequest.relays : OnRequest.Relays := fun _ F T N _ C A => ⟨fun test => Blind.relayed (win := Release.goal F T N)
  ⟨Graupel.OnRequest.cut_allows, fun _ => rfl, Graupel.OnRequest.goal_cut,
    fun κ g i run x y => by
      rcases x with _ | _ | _ | _ | _ | _ | v' <;> rcases y with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> rfl,
    fun κ g i run x => by rcases x with _ | _ | _ | _ | _ | _ | _ <;> rfl,
    fun κ g x r n => by rcases x with _ | ⟨_, _, _ | _⟩ | _ | _ <;> first | exact (n _ _ _ rfl).elim | rfl⟩ C A,
  fun _ _ => BoundedHeld.relay⟩
theorem FormZero.relays : FormZero.Relays := fun _ F Z _ C A => ⟨fun test => Blind.relayed (win := Crew.Pass.goal F Z)
  ⟨Crew.Held.cut_allows, fun _ => rfl, Crew.Pass.goal_cut, fun κ g i run x y => Crew.Pass.meeting_read _ _ i run (.inr x) y,
    fun κ g i run x => by rcases x with _ | _ | _ | _ | _ | _ | _ <;> rfl,
    fun κ g x r n => by rcases x with _ | ⟨_, _, _ | _⟩ | _ | _ <;> first | exact (n _ _ _ rfl).elim | rfl⟩ C A,
  fun _ _ => BoundedHeld.relay⟩
end Graupel.Turns.Keys
