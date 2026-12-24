import MoulinUnaided.Refused.Keyed.Proof.Path
import MoulinUnaided.Proof.Active.Reshared
/-! # The path of the resharing, behind the screen -/
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinUnaided.Crossed
open Classical Function Common Common.Channels MoulinUnaided.Played
open KeyChain (Plan Context InnerAns)
variable {O K₀ K X Y Z : Type} {RO : O → Type} {π : Plan} {κ : Capsule K₀} {σ : Slots} [Fintype K] [Fintype Y] [Inhabited Y] [AddCommGroup K] [Fintype K₀] [Inhabited K₀]
  {party : Fin σ.U → π.Id} {F₀ : K₀ → Half κ σ (Context π κ σ Z) → K} {F : K → X ⊕ π.Lab → Y × K} {hashed : π.H → X} {o : (z : O) → RO z}
  {w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)}
theorem gate_walk {D : Reader π κ σ O RO Z K Y} {T'} (r : Walk (onKeys party F₀ F hashed o w) D (fun _ => none) True T') :
    ∃ t, ¬ t.2 ∧ Walk (fun y t r t' => Walk (still o) (keyed F hashed F₀ w (fun _ p => (w.2 p.slot).2) y) t r t')
      (D.serve (gate party) (fun _ => none, False)) () (True, t) () := by
  let below : Host (InnerAns κ σ RO Z K (Use π κ σ) Y) Unit := fun y t r t' =>
    Walk (still o) (keyed F hashed F₀ w (fun _ p => (w.2 p.slot).2) y) t r t'
  obtain ⟨⟨T, _⟩, r, l, -⟩ := r.sim (h' := atop below (gate party)) (I := fun u T => ¬ T.1.2 ∧ T.1.1 = u)
    (fun y u r u₁ ⟨⟨T, lost⟩, _⟩ ⟨l, sl⟩ m => by
      dsimp only at l sl; subst sl
      rcases y with (z | (_ | t | _) | ⟨s, a, v, c⟩) | ⟨c, x⟩
      · obtain ⟨rfl, rfl⟩ := m
        exact ⟨(_, ()), .ask _ () (.call rfl) (.ret _ _), l, rfl⟩
      · exact m.elim
      · obtain ⟨rfl, rfl⟩ := m
        exact ⟨(_, ()), .ask _ () (.ret _ _) (.ret _ _), l, rfl⟩
      · exact m.elim
      · obtain ⟨f, rfl⟩ := m
        exact ⟨((_, lost), ()), by simp only [atop, gate, if_pos f]; exact .ask _ () (.ret _ _) (.ret _ _), l, rfl⟩
      · obtain ⟨rfl, k, p, root, e, rfl⟩ := m
        refine ⟨((_, lost), ()), ?_, l, rfl⟩
        simp only [atop, gate, root, e, Option.bind_some, Option.map_some]
        exact Walk.ask (h := below) _ () (.ret _ _) (.ret _ _)) ((fun _ => none, False), ()) ⟨id, rfl⟩
  exact ⟨T, l, Walk.serve r⟩
end MoulinUnaided.Crossed

namespace MoulinUnaided.Active.Reshared
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined MoulinUnaided.Played
open OneKey (Tools keyFor)
open OneKey.Reshared (reaches quad_ok com_zero com_one)
open EngineWire.Played (nonces Plays)
open MoulinUnaided.Witness (table mem_unif)
open Played (unvia only no_extra read_walk bare)
open Crossed (met onKeys sideKey)
attribute [local irreducible] Engine.crs EngineWire.matrix Common.each relay in
theorem walk (hF : EngineWire.Forgets) (hR : Readers) (hP : Plays) (T : Tools G₅) (old sid : ℕ) (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)]
    [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin 5) (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : MadeKeys.Storing T)
    (a : Fin 6 → Fin σ.n) (N : Names T old sid) (laid : Laid party a) (hf : κ.failure < 1 / 6) : ∃ w ∈ (drawAll (κ := κ) (σ := σ)).support, ∃ U,
    Walk (onKeys (Z := X) party F₀ Ψ.prf (flat T) table w) (game (fun r _ => pure r) (moving old sid (exchanges old sid a))) (fun _ => none) True U := by
  obtain ⟨inj, home⟩ := laid
  obtain ⟨w, hw, right⟩ := Crossed.right_all (κ := κ) a (by push_cast; linarith)
  let s₀ : (plan T).S := (T.name old, 0, 1); let s₁ : (plan T).S := (T.name sid, 0, 4); let s₂ : (plan T).S := (T.name sid, 1, 4)
  let U₁ := met w (fun _ => none) s₀ (a 0) (a 1); let U₂ := met w U₁ s₁ (a 2) (a 3); let U := met w U₂ s₂ (a 4) (a 5)
  let Good (s : (plan T).S) := ∃ k, ∀ d, ∃ p, U (s, d) = some p ∧ sideKey F₀ w (s, d) p = k
  let K (s : (plan T).S) : Octets 32 := if h : Good s then h.choose else 0
  have apart {x y : EngineWire.Name G₅} {p q : Fin 5 × Fin 5} (h : p ≠ q) : ((x, p) : (plan T).S) ≠ (y, q) := fun e => h (congrArg Prod.snd e)
  have n₀₁ : s₀ ≠ s₁ := apart (by decide)
  have n₀₂ : s₀ ≠ s₂ := apart (by decide)
  have n₁₂ : s₁ ≠ s₂ := apart (by decide)
  have g₀ : Good s₀ := by
    simp only [Good, U, U₂, Crossed.met_ne n₀₂, Crossed.met_ne n₀₁]
    exact Crossed.met_key (right 0) (right 1)
  have g₁ : Good s₁ := by
    simp only [Good, U, Crossed.met_ne n₁₂]
    exact Crossed.met_key (right 2) (right 3)
  have g₂ : Good s₂ := Crossed.met_key (right 4) (right 5)
  let G (k : OneKey.PairKey T) (x : OneKey.Early G₅ ⊕ OneKey.Late) : OneKey.Stream := ((MadeKeys.plan T).root k).elim default fun r =>
    (Ψ.prf (if r.2 then (Ψ.prf (K r.1) (.inr ((plan T).label r.1))).2 else K r.1) (.inl x)).1
  let ok (k : OneKey.PairKey T) := ∃ r ∈ (MadeKeys.plan T).root k, Good r.1
  let h := onKeys (Z := X) party F₀ Ψ.prf (flat T) table w
  have use (b x) (q : ok (pairKey T x)) : h (.inr (b, x)) U (G (pairKey T x) (flat T x)) U := by
    obtain ⟨r, root, q⟩ := q
    obtain ⟨p, e, e'⟩ := q.choose_spec b
    refine ⟨rfl, r, p, root, e, ?_⟩
    rw [e', ← show K r.1 = _ from dif_pos q]
    exact congrArg (Option.elim · _ _) root
  have path := reaches (σ := ⟨table, fun y => (G (.inl y.1) (.inl y.2)).1, fun k => ok (.inl k),
    fun y => (G (keyFor T y.1) (.inr (T.suite.hashed y.2))).2, fun k => ok (keyFor T k)⟩) hP N ⟨_, rfl, g₀⟩ ⟨_, rfl, g₀⟩ ⟨_, rfl, g₁⟩ ⟨_, rfl, g₂⟩
    fun k _ e q => show ok (keyFor T k) from e ▸ q
  let g : (y : Crossed.Asks (plan T) κ σ X) → y.Ans (plan T) κ σ X (Octets 32)
    | .inl .keys => fun _ => κ.keygen.support_nonempty.some.1 | .inl (.send t) => (w.2 t).1 | .inl (.half ..) => 0 | .inr _ => ()
  have eq := read_forget (C := {2}) (win := logged fun r _ => pure r) (win' := OneKey.logged fun r _ => pure r) hF hR (fun _ _ => rfl) g
    fun _ => relay T old sid
  replace path := only (only (unvia (Eq.mpr (congrArg (fun D => Walk _ D () True ()) eq) path))
    ((hR τ _ _ _ _ _ rounds _ T.suite (board caps T limits 5) {2} _).2 _)) no_extra
  refine ⟨w, hw, U, Walk.via ?_⟩
  refine Eq.mpr (congrArg (fun A => Walk _ (readGame (τ := τ) (board caps T limits 5) {2} _ A) _ True U) (funext fun i => ?_))
    (read_walk (τ := τ) (A := fun _ => (relay T old sid).via up) (q := exchanges old sid a) (b := ()) (s₁ := U) ?_ ?_ ?_)
  · rw [upward, moving, via_bind, via_via]
    refine congrArg₂ _ rfl (funext fun _ => ?_)
    rw [via_via, via_via]
    exact congrArg (relay T old sid).via (funext fun x => via_call ..)
  · refine Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ _ => trivial) fun _ => trivial
    exact Prog.Calls.via (o := fun _ => false) (k := 0) (fun x => by cases x <;> first | trivial | exact fun _ => trivial) (.none _ 0)
  · have one {V : Crossed.Holds (plan T) κ σ} {s : (plan T).S} {i j : Fin 6} (ha : party (σ.host (a i)) = s.2.2) (hb : party (σ.host (a j)) = s.2.1)
        (ne : s.2.2 ≠ s.2.1) (no : ∀ d, V (s, d) = none) (new : ∀ t, ∀ p ∈ V t, ∃ k, p.slot = a k ∧ k ≠ i ∧ k ≠ j) :
        Walk (fun y V r V' => h (.inl (.inr y)) V r V') (exchange s (a i) (a j)) V () (met w V s (a i) (a j)) := by
      obtain ⟨f, f'⟩ := Crossed.met_free (π := plan T) (w := w) ha hb (fun e => ne (by rw [← ha, ← hb, e])) no fun t p e =>
        let ⟨_, q, n, n'⟩ := new t p e; ⟨fun c => n (inj (q ▸ c)), fun c => n' (inj (q ▸ c))⟩
      exact .ask _ V ⟨rfl, rfl⟩ (.ask _ V ⟨rfl, rfl⟩ (.ask () _ ⟨f, rfl⟩ (.ask () _ ⟨f', rfl⟩ (.ret _ _))))
    have u₁ (t p) (e : U₁ t = some p) : p.slot = a 0 ∨ p.slot = a 1 := (Crossed.met_get e).elim (·.2) nofun
    refine Walk.via (Walk.mono (fun y V r V' m => Walk.call (Walk.call (h := h) (x := .inl (.inr y)) m)) ((one (s := s₀) (home 0) (home 1) (show (1 : Fin 5) ≠ 0 by decide) (fun _ => rfl) fun _ _ e => by cases e).bind
      ((one (s := s₁) (home 2) (home 3) (show (4 : Fin 5) ≠ 0 by decide) (fun d => Crossed.met_ne n₀₁.symm d) fun t p e => ?_).bind
        (one (s := s₂) (home 4) (home 5) (show (4 : Fin 5) ≠ 1 by decide) (fun d => (Crossed.met_ne n₁₂.symm d).trans
          (Crossed.met_ne n₀₂.symm d)) fun t p e => ?_))))
    · rcases u₁ t p e with q | q <;> exact ⟨_, q, by decide, by decide⟩
    · rcases Crossed.met_get e with ⟨-, q | q⟩ | e
      exacts [⟨_, q, by decide, by decide⟩, ⟨_, q, by decide, by decide⟩, by rcases u₁ t p e with q | q <;> exact ⟨_, q, by decide, by decide⟩]
  suffices ∃ u, Walk _ _ U True u ∧ u = U by obtain ⟨_, m, rfl⟩ := this; exact m
  refine path.sim (I := fun _ u => u = U) ?_ U rfl
  rintro (((z | (_ | _) | y) | y) | ⟨i, k, x⟩) _ r _ _ rfl ⟨extra, fits, m⟩ <;> refine ⟨U, ?_, rfl⟩
  · cases m with | ask y _ hy m => cases m; exact .ask _ U ⟨hy, rfl⟩ (.ret _ _)
  · exact .ret _ _
  · cases m; exact .ret _ _
  · cases m with | ask y' _ hy m =>
      cases m; obtain ⟨q, rfl⟩ := hy
      exact .ask _ U (use _ (.inl y.2) q) (.ret _ _)
  · cases extra
  · obtain rfl : k = T.suite.handle x.2.1 x.2.2.1 x := (not_not.1 (of_decide_eq_false fits)).1
    cases m with | ask y' _ hy m =>
      cases m; obtain ⟨q, rfl⟩ := hy
      exact .ask _ U (use _ (.inr x) q) (.ret _ _)
end MoulinUnaided.Active.Reshared

namespace MoulinUnaided.Active.Keyed
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined MoulinUnaided.Played
open OneKey (Tools closed keyFor seat)
open EngineWire.Apart.Witness (walk_leaves)
variable {β γ K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
section
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits} {n : ℕ} (party : Fin σ.U → Fin Z.n)
abbrev Steps (Q : Caps) (T : Tools (Z.setup C R)) (L : EngineWire.Limits) (n : ℕ) := Prog (Move (Real (closed Q T L n) T.suite)) Move.Reply
def lifted (p : Steps Q T L n β) : Prog (Asked Q T L n κ σ X) Asked.Ans β := p.via fun y => .ask (.inl y) .ret
variable (κ X) in
/-- A path of `p` that is not lost is a path behind the screen, from a state that meets `J` to one that meets `J'`. -/
def Lifts (J : Known T σ → Prop) (J' : β → Known T σ → Prop) (p : Steps Q T L n β) : Prop := ∀ (B : Host _ Unit) w g (t : Table T κ σ) a g' t',
  Inv w g → Agree w t → J w → ¬ t'.2 → Walk B (played (X := X) party (lifted p) g (t, False)) () ((a, g'), t') () →
  ∃ w', Walk B (played (X := X) party ((lifted p).serve (screen party) w) g (t, False)) () (((a, w'), g'), t') () ∧ Inv w' g' ∧ Agree w' t'.1 ∧ t'.2 = False ∧ J' a w'
variable {party}
theorem Lifts.bind {J J' J''} {p : Steps Q T L n β} {f : β → Steps Q T L n γ} (h : Lifts X κ party J J' p) (h' : ∀ a, Lifts X κ party (J' a) J'' (f a)) :
    Lifts X κ party J J'' (p >>= f) := fun B w g t a g' t' I A S l r => by
  rw [lifted, via_bind, played_bind] at r
  rw [lifted, via_bind, serve_seq, played_bind]
  obtain ⟨⟨⟨y, g₁⟩, t₁, l₁⟩, _, r₁, r₂⟩ := r.split
  obtain ⟨w₁, q, I₁, A₁, rfl, S₁⟩ := h B w g t y g₁ (t₁, l₁) I A S (fun q => l (walk_leaves r₂ (played_lost _ _ q))) r₁
  exact (h' y B w₁ g₁ t₁ a g' t' I₁ A₁ S₁ l r₂).imp fun _ u => ⟨q.bind u.1, u.2⟩
theorem Lifts.pure {J} (a : β) : Lifts (Q := Q) (T := T) (L := L) (n := n) X κ party J (fun _ _ => True) (pure a) := fun _ w _ _ _ _ _ I A _ _ r => by
  cases r; exact ⟨w, .ret _ _, I, A, rfl, trivial⟩
theorem Lifts.also {J J' J''} {p : Steps Q T L n β} (h : Lifts X κ party J J' p) {P : β × Known T σ → Prop}
    (hP : ∀ w, Leaves P ((lifted (κ := κ) (X := X) p).serve (screen party) w)) (i : ∀ a w (g : Cfg Q T L n), Inv w g → J' a w → P (a, w) → J'' a w) :
    Lifts X κ party J J'' p := fun B w g t a g' t' I A S l r => by
  obtain ⟨w', q, I', A', e, S'⟩ := h B w g t a g' t' I A S l r
  exact ⟨w', q, I', A', e, i a w' g' I' S' (walk_leaves q (EngineWire.Apart.leaves_serve (P := fun r : (β × _) × _ => P r.1)
    (EngineWire.Apart.leaves_via (EngineWire.Apart.leaves_serve (EngineWire.Apart.leaves_via (hP w) _) _ _) _) _ _))⟩
def Stalls (w : Known T σ) : Move (Real (closed Q T L n) T.suite) → Prop | .ideal none (.inl (.engine (.inl (.pass k ..)))) => k ∉ w.moved | _ => False
theorem played_ret' (a : β) (g : Cfg Q T L n) (t) : played (X := X) (κ := κ) party (.ret a) g t = .ret ((a, g), t) := rfl
theorem played_draw' (d : PMF γ) (k : γ → Prog (Asked Q T L n κ σ X) Asked.Ans β) (g t) : played party (.draw d k) g t = .draw d fun b => played party (k b) g t := rfl
attribute [local irreducible] Known.Ready Known.Serves played in
theorem Lifts.of {J : ℕ → Known T σ → Prop} {ok : Move (Real (closed Q T L n) T.suite) → Prop} {s : Move (Real (closed Q T L n) T.suite) → Bool}
    (down : ∀ m w, J m w → J 0 w) (quiet : ∀ (w : Known T σ) x, Stalls w x → s x = false)
    (lets : ∀ m w x, J m w → ok x → (s x).toNat ≤ m → ¬ Stalls w x → ∃ f : x.Reply → Known T σ, screen (κ := κ) (X := X) party (.inl x) w = .ask (.inl x) (fun r => .ret (r, f r)) ∧
      ∀ r, J (m - (s x).toNat) (f r)) (p : Steps Q T L n β) {m} (hp : Fine ok any (fun _ => True) p) (few : p.Calls s m) :
    Lifts X κ party (J m) (fun _ => J 0) p := by
  intro B w g t a g' t' I A S l r
  unfold lifted at r ⊢
  induction p generalizing w g t m with
  | ret x =>
    erw [played_ret'] at r
    cases r; exact ⟨w, by erw [played_ret']; exact .ret _ _, I, A, rfl, down _ _ S⟩
  | draw d k ih =>
    erw [played_draw'] at r
    cases r with | draw c hc r => exact (ih c (hp c) (few c) w g t I A S r).imp fun _ q => ⟨by erw [played_draw']; exact .draw c hc q.1, q.2⟩
  | ask x k ih =>
    rw [Prog.ask_eq, via_bind, via_call, played_bind, show (Prog.ask (.inl x) .ret : Prog (Asked Q T L n κ σ X) Asked.Ans _) =
      call (R := Asked.Ans) (Sum.inl x) from rfl] at r
    rw [Prog.ask_eq, via_bind, via_call, serve_seq, played_bind, show (Prog.ask (.inl x) .ret : Prog (Asked Q T L n κ σ X) Asked.Ans _) =
      call (R := Asked.Ans) (Sum.inl x) from rfl, serve_call]
    obtain ⟨⟨⟨y, g₁⟩, t₁, l₁⟩, _, r₁, r₂⟩ := r.split
    have nl : ¬ l₁ := fun q => l (walk_leaves r₂ (played_lost _ _ q))
    suffices ∃ w₁, Walk B (played (X := X) party (screen party (.inl x) w) g (t, False)) () (((y, w₁), g₁), t₁, l₁) () ∧ J (m - (s x).toNat) w₁ by
      obtain ⟨w₁, q, S₁⟩ := this
      obtain ⟨I₁, A₁, rfl⟩ := walk_leaves q (screen_leaves I A _)
      exact (ih y (hp.2 y trivial) (few.2 y) w₁ g₁ t₁ I₁ A₁ S₁ r₂).imp fun _ u => ⟨q.bind u.1, u.2⟩
    by_cases st : Stalls w x
    · rw [quiet w x st]
      rcases x with _ | _ | _ | ⟨_ | _, (_ | _ | _ | (_ | _ | _ | _ | ⟨c, v, tags⟩ | _ | _) | _) | _⟩ <;> first | exact st.elim | skip
      have nm : c ∉ w.moved := st
      simp only [screen, nm, false_and, and_false, if_false]
      obtain ⟨⟨e, e₁⟩, e₂⟩ := walk_leaves r₁ (idle_leaves I nm v tags (t, False))
      cases e; cases e₁; cases e₂; cases eq_false nl
      exact ⟨w, by erw [played_ret']; exact .ret _ _, S⟩
    · obtain ⟨f, e, h⟩ := lets m w x S hp.1 few.1 st
      refine ⟨f y, ?_, h y⟩
      rw [e, Prog.ask_eq, played_bind]; exact r₁.bind (by erw [played_ret']; exact .ret _ _)
end
end MoulinUnaided.Active.Keyed
