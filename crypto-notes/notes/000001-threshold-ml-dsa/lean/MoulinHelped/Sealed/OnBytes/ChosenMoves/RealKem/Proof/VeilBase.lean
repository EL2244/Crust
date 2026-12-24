import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Data
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.Plan
import MoulinHelped.Sealed.OnBytes.Proof.VeilTop
/-! # From pads to strings under names of keys: tools, and the host between the two games -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Veil.Wider
set_option linter.unusedSectionVars false
variable [RealKem.Data]
open Classical Finset Function Common Common.Hop MoulinMajority MoulinMajority.Linking.Guess
open MoulinHelped.Sessions hiding Room Given
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
open MoulinHelped.Sealed.OnBytes.Veil (Known Agree Grew alike counted' rest sgn nth_zero' sgn_zero nth_at known_padOf pair_swap' pair_inj pair_eq sum_pads tr avg_padded trade
  avg_swapped leaves_congr only_mono dropped avg_pair guess swap swap_swap filter_owns calls_neither rest_eq)
section Tools
variable {α β Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {P : Z → Prop} {T T' : Tab V} {p : Prog Z V α} {a : α} {d : ℝ≥0∞}
/-- At the table T the program draws nothing, reads filled cells alone and gives a. -/
def Reads (T : Tab V) : Prog Z V α → α → Prop
  | .ret b, a => b = a | .draw .., _ => False | .ask z k, a => ∃ v, T z = some v ∧ Reads T (k v) a
def Still : Prog Z V α → Prop | .ret _ => True | .draw .. => False | .ask _ k => ∀ v, Still (k v)
theorem Still.bind {f : α → Prog Z V β} (h : Still p) (h' : ∀ a, Still (f a)) : Still (p >>= f) := by
  show Still (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact h
  | ask z k ih => exact fun v => ih v (h v)
theorem Reads.known (h : Reads T p a) : Known ν T p a := by
  induction p with
  | ret b => cases h; exact .pure
  | draw q k ih => exact h.elim
  | ask z k ih =>
    obtain ⟨v, e, h⟩ := h
    exact fun W => (congrArg (· true) (lazy_ask_some (fun v => k v >>= W) e)).trans (ih v h W)
theorem Reads.agree (h : Reads T p a) (o : Only P p) (g : Agree P T T') : Reads T' p a := by
  induction p with
  | ret b => exact h
  | draw q k ih => exact h
  | ask z k ih => obtain ⟨v, e, h⟩ := h; exact ⟨v, (g z o.1).symm.trans e, ih v h (o.2 v)⟩
theorem Reads.keep (h : Reads T p a) (g : ∀ z v, T z = some v → T' z = some v) : Reads T' p a := by
  induction p with
  | ret b => exact h
  | draw q k ih => exact h
  | ask z k ih => obtain ⟨v, e, h⟩ := h; exact ⟨v, g z v e, ih v h⟩
/-- The cells that a program reads can be taken as filled on both sides. -/
theorem settle {q q' : Prog Z V Bool} (o : Only P p) (st : Still p) : ∀ {T T' : Tab V}, Agree P T T' →
    (∀ a U U', Agree P U U' → Grew P T U → Grew P T' U' → (∀ z v, T z = some v → U z = some v) → Reads U p a → lazy ν q U true ≤ lazy ν q' U' true + d) →
    lazy ν q T true ≤ lazy ν q' T' true + d := by
  induction p with
  | ret a => exact fun g h => h a _ _ g (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ e => e) rfl
  | draw r k ih => exact st.elim
  | ask z k ih =>
    intro T T' g h
    rcases e : T z with _ | v
    · rw [← fill_true q e, ← fill_true q' ((g z o.1).symm.trans e), ← avg_plus]
      refine avg_le_avg fun v _ => ih v (o.2 v) (st v) (g.put z v) fun a U U' x y y' kp r => h a U U' x ((Grew.put o.1 v).trans y) ((Grew.put o.1 v).trans y')
        (fun c w u => kp c w ?_) ⟨v, kp z v (put_self ..), r⟩
      rw [put_ne _ _ (by rintro rfl; rw [e] at u; cases u)]; exact u
    · exact ih v (o.2 v) (st v) g fun a U U' x y y' kp r => h a U U' x y y' kp ⟨v, kp z v e, r⟩
theorem settle_all {A : Type} {f : A → Prog Z V α} [Inhabited α] {q q' : Prog Z V Bool} (o : ∀ j, Only P (f j)) (st : ∀ j, Still (f j)) :
    ∀ (l : List A) {T T' : Tab V}, Agree P T T' →
    (∀ (e : A → α) U U', Agree P U U' → Grew P T U → Grew P T' U' → (∀ z v, T z = some v → U z = some v) → (∀ j ∈ l, Reads U (f j) (e j)) →
      lazy ν q U true ≤ lazy ν q' U' true + d) → lazy ν q T true ≤ lazy ν q' T' true + d
  | [], _, _, g, h => h (fun _ => default) _ _ g (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ e => e) nofun
  | j :: l, T, T', g, h => settle_all o st l g fun e U U' x y y' kp r => settle (o j) (st j) x fun a U₁ U₁' x₁ y₁ y₁' kp₁ r₁ =>
      h (update e j a) U₁ U₁' x₁ (y.trans y₁) (y'.trans y₁') (fun z v u => kp₁ z v (kp z v u)) fun k m => by
        by_cases c : k = j
        · subst c; rw [update_self]; exact r₁
        · rw [update_of_ne c]; exact (r k ((List.mem_cons.1 m).resolve_left c)).keep kp₁
end Tools

variable {G : Setup}
/-! ## The host between the two games -/
def closing (s : Mid G) (v : Dig) (S : Finset (Party G)) (n : ℕ × ℕ) (own : Bool) (i : Party G) (y : Vals) (h : Party G → Lane) : Vals := fun c =>
  (((y + s.owed v S i) c).1, ((y + s.owed v S i) c).2 +
    if own then ∑ j ∈ rest S i with Owns S n j c, ((((s.spoke.lookup (v, j)).elim 0 (·.2)) c).2 - (nth (h j) c).2) else 0)
def halfPadded (s : Mid G) (i : Party G) (κ : Ring G) (v : Dig) (S : Finset (Party G)) (n : ℕ × ℕ) (own : Bool) (m : Vals) : Low G (Vals × Mid G) :=
  if s.spoke.lookup (v, i) = none ∧ s.Closed v (S.erase i) then do
    let y := m + (← padOf i S (s.lane true true none i κ v))
    let w := closing s v S n own i y (← each G.n fun k => if k ∈ rest S i then look (.spare v k k) else pure 0)
    pure (leaves S n own i w, { s with uses := (v, .inr (S, n, own)) :: s.uses, spoke := ((v, i), y, w) :: s.spoke })
  else s.padded true true i κ v S n own m
/-- The test of a verdict on true pads, or on what the others owe. -/
def tested (loose : Bool) (s : Mid G) (i : Party G) (κ : Ring G) (v : Dig) (S : Finset (Party G)) (n : ℕ × ℕ) (m y : Vals) : Low G (Bool × Mid G) :=
  (fun w => (decide (∀ k, Owns S n i k → (y k).2 + ((m + w + if loose then s.owed v S i else 0 : Vals) k).2 = 0), s)) <$> padOf i S (s.lane true loose none i κ v)
def halfVerdict (s : Mid G) (i : Party G) (κ : Ring G) (v : Dig) (S : Finset (Party G)) (n : ℕ × ℕ) (m y : Vals) : Low G (Bool × Mid G) :=
  if ¬ s.Closed v S then do
    let w ← padOf i S (s.lane true true none i κ v); let h ← look (.spare v i i)
    pure (decide (∀ k, Owns S n i k → (y k).2 + (((m + w - (s.spoke.lookup (v, i)).elim 0 (·.1) : Vals) k).2 + (nth h k).2) = 0), s)
  else tested true s i κ v S n m y
def half : (x : Svc G) → Mid G → Low G (x.Ans × Mid G)
  | .wish i (.old κ (.padded v S n own m)), s => if s.Serves v (.inr (S, n, own)) ∧ κ.new = ∅ then halfPadded (s.lay i κ v S) i κ v S n own m else pure (0, s)
  | .wish i (.old κ (.verdict v S n m y)), s => if (s.Serves v (.inr (S, n, true)) ∧ (s.spoke.lookup (v, i)).isSome) ∧ κ.new = ∅ then
      halfVerdict (s.lay i κ v S) i κ v S n m y else pure (false, s)
  | x, s => mid true true true true x s
def between (G : Setup) : Game Unit (Svc.Ans (G := G)) Bool :=
  .on (RealKem.belowLaw G) ((fun K => ((), { keys := K, learnt := RealKem.known G })) <$> sample (unif (Keys G))) half fun b s => pure (b && decide (true → s.Apart))
def bad : Svc G → Bool
  | .wish i (.old _ (.padded _ S n ..)) => i ∈ G.corrupt ∨ i ∉ S ∨ 2 ^ 21 < n.1 ∨ 2 ^ 21 < n.2
  | .wish i (.old _ (.verdict _ S n ..)) => i ∈ G.corrupt ∨ i ∉ S ∨ 2 ^ 21 < n.2 ∨ n.2 < 8 * #S
  | _ => false
def OnPads : Svc G → Prop | .wish _ (.old _ (.deposit ..)) | .wish _ (.old _ (.padded ..)) | .wish _ (.old _ (.verdict ..)) => True | _ => False
abbrev Spot (G : Setup) := (Cell G ⊕ Extra G) ⊕ Ora
def Plain : Spot G → Prop | .inl (.inl (.pad ..)) | .inl (.inl (.lane ..)) | .inl (.inl (.string ..)) | .inl (.inl (.spare ..)) => False | _ => True
def StepA : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))), Law.Calls bad (B ()) 0 → (RealKem.shut G).chance B ≤ (between G).chance B
def StepB : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))) M, Law.Calls bad (B ()) 0 →
  Law.Calls (· matches .wish _ (.old _ (.verdict ..))) (B ()) M → (between G).chance B ≤ (RealKem.veiled G).chance B + M / 2 ^ 183
theorem mid_padded (l i κ v S n own m) (s : Mid G) : mid true true true l (.wish i (.old κ (.padded v S n own m))) s =
    if s.Serves v (.inr (S, n, own)) ∧ κ.new = ∅ then (s.lay i κ v S).padded true l i κ v S n own m else pure (0, s) := by
  simp only [mid, Mid.wish, Mid.want, true_and, ne_eq, ← not_and_or, ite_not]
theorem mid_verdict (l i κ v S n m y) (s : Mid G) : mid true true true l (.wish i (.old κ (.verdict v S n m y))) s =
    if (s.Serves v (.inr (S, n, true)) ∧ (s.spoke.lookup (v, i)).isSome) ∧ κ.new = ∅ then
      (if l ∧ ¬ (s.lay i κ v S).Closed v S then pure (false, s.lay i κ v S) else tested l (s.lay i κ v S) i κ v S n m y) else pure (false, s) := by
  simp only [mid, Mid.wish, Mid.want, true_and, ne_eq, ← not_and_or, ite_not]; rfl

theorem only_look {c : Cell G} (h : Plain (.inl (.inl c))) : Only Plain (look c) := ⟨h, fun _ => trivial⟩
theorem only_peek {c : Extra G} : Only Plain (peek c) := ⟨trivial, fun _ => trivial⟩
theorem only_key (s : Mid G) (i j h) : Only Plain (s.key i j h) := by
  cases h; exacts [trivial, only_peek.bind fun _ => only_peek.bind fun _ => trivial]
theorem only_mark (s : Mid G) (i κ l j o v) : Only Plain (s.mark i κ l j o v) := by
  unfold Mid.mark; dsimp only; split_ifs <;> first | exact only_peek | exact (only_key ..).bind fun _ => only_look trivial
theorem only_echo (s : Mid G) (i κ j o v e) : Only Plain (s.echo i κ j o v e) := by
  unfold Mid.echo; dsimp only; split_ifs <;> first | exact only_peek | exact (only_key ..).bind fun _ => only_look trivial
theorem only_runKey (s : Mid G) (i j h rid R) : Only Plain (s.runKey i j h rid R) := by
  unfold Mid.runKey; dsimp only; split_ifs; exacts [(only_key ..).bind fun _ => only_look trivial, only_peek]
theorem only_late (s : Mid G) (i j h rid x R) : Only Plain (s.pad i j h rid x R) := by
  unfold Mid.pad; dsimp only; split_ifs; exacts [(only_key ..).bind fun _ => only_look trivial, only_peek]
theorem only_ask (s : Mid G) (b x) : Only Plain (s.ask b x) := by
  unfold Mid.ask; split
  · split
    · split_ifs
      exacts [trivial, only_look trivial]
    · exact only_look trivial
  · split
    · dsimp only; split_ifs
      · exact (only_mark ..).bind fun _ => by split_ifs <;> exact only_look trivial
      · exact only_look trivial
    · exact only_look trivial
  · exact only_look trivial
theorem only_close (s : Mid G) (b i κ l v S last m) : Only Plain (s.close b i κ l v S last m) := by
  have pad (s : Mid G) (y) : Only Plain ((s.held.lookup (l, v, i)).elim (look (.base (.cover l y v (number κ.new i)))) (pure ·.2) : Low G Stream) := by
    cases s.held.lookup (l, v, i); exacts [only_look trivial, trivial]
  have hash (s : Mid G) (due : List Mark) : Only Plain (((others S i).zip due).mapM fun y =>
      if b ∧ (v, y.1, i) ∈ s.fresh then look (.markHash v y.1 i) else look (.base (.markHash v (number κ.new y.1) (number κ.new i) y.2)) : Low G (List Dig)) :=
    OnBytes.Veil.Only.mapM fun _ _ => by split_ifs <;> exact ⟨trivial, fun _ => trivial⟩
  refine (OnBytes.Veil.Only.mapM fun _ _ => only_mark ..).bind fun give => (OnBytes.Veil.Only.mapM fun _ _ => only_mark ..).bind fun due => ?_
  dsimp only
  split_ifs
  · exact (hash s due).bind fun _ => (pad s _).bind fun _ => trivial
  · exact (pad s _).bind fun _ => trivial
  · exact ⟨trivial, fun _ => (hash _ due).bind fun _ => (pad _ _).bind fun _ => trivial⟩
  · exact ⟨trivial, fun _ => (pad _ _).bind fun _ => trivial⟩
  · exact (hash _ due).bind fun _ => (pad _ _).bind fun _ => trivial
  · exact (pad _ _).bind fun _ => trivial
theorem only_mid {x : Svc G} (h : ¬ OnPads x) (l) (s : Mid G) : Only Plain (mid true true true l x s) := by
  rcases x with z | x | x | z | p | i | ⟨c, x⟩ | ⟨i, ⟨κ, x⟩ | c | ⟨u, t, j⟩ | ⟨j, h', rid, out, R⟩ | ⟨u, th⟩ | ⟨parts, ρ, ρ'⟩ | ⟨y, ρ⟩⟩
  · exact ⟨trivial, fun _ => trivial⟩
  · exact (only_ask ..).map _
  · refine Only.map _ ?_
    cases x <;> simp only [Mid.more] <;> first | exact only_peek | (split_ifs <;> exact only_peek)
  · exact ⟨trivial, fun _ => trivial⟩
  · trivial
  · trivial
  · cases x <;> simp only [mid, Mid.kem]
    · exact only_peek.map _
    · split_ifs; exacts [only_peek.map _, trivial]
  · cases x <;> simp only [mid, Mid.wish, Mid.want]
    case ora => exact ⟨trivial, fun _ => trivial⟩
    case hash | nonce => exact ⟨trivial, fun _ => trivial⟩
    case seeds => split_ifs; exacts [trivial, ⟨trivial, fun _ => trivial⟩]
    case pub => exact (only_ask ..).map _
    case runKey => split_ifs; exacts [trivial, ⟨trivial, fun _ => trivial⟩, (only_runKey ..).map _]
    case tag => exact (only_echo ..).map _
    case check => split_ifs; exacts [(only_echo ..).map _, trivial]
    case close => split_ifs; exacts [trivial, only_close ..]
    case due => split_ifs; exacts [trivial, (OnBytes.Veil.Only.mapM fun _ _ => only_mark ..).map _]
    case expects => split_ifs; exacts [trivial, (only_mark ..).map _]
    all_goals exact (h trivial).elim
  · exact ⟨trivial, fun _ => trivial⟩
  · exact only_peek.map _
  · simp only [mid, Mid.wish]
    split_ifs <;> first | trivial | exact only_peek.map _ | exact only_peek.bind fun _ => only_peek.bind fun _ => trivial |
      exact (only_runKey ..).bind fun _ => Only.bind (only_look (c := .base _) trivial) fun _ => (only_late ..).bind fun _ => trivial
  · simp only [mid, Mid.wish]
    split_ifs <;> first | trivial | exact only_peek.map _ | contradiction
  · exact only_peek.map _
  · exact only_peek.map _
theorem half_eq {x : Svc G} (h : ¬ OnPads x) (s : Mid G) : half x s = mid true true true true x s := by
  rcases x with z | x | x | z | p | i | ⟨c, x⟩ | ⟨i, ⟨κ, x⟩ | c | ⟨u, t, j⟩ | ⟨j, h', rid, out, R⟩ | ⟨u, th⟩ | ⟨parts, ρ, ρ'⟩ | ⟨y, ρ⟩⟩
  iterate 7 rfl
  · cases x <;> first | rfl | exact (h trivial).elim
  all_goals rfl
/-- The state with other records on pads. -/
def reset (u : Mid G) (s : Mid G) : Mid G := { s with uses := u.uses, named := u.named, spoke := u.spoke }
theorem frame_close (u s : Mid G) (b i κ l v S last m) :
    (reset u s).close b i κ l v S last m = (fun r => (r.1, reset u r.2)) <$> s.close b i κ l v S last m := by
  simp only [Mid.close, _root_.map_bind]
  refine congrArg _ (funext fun give => congrArg _ (funext fun due => ?_))
  by_cases h : s.Gave l v i
  · rw [if_pos h, if_pos (show (reset u s).Gave l v i from h)]
    cases last <;> simp only [_root_.map_bind, pure_bind, map_pure, if_true, if_false, Bool.false_eq_true] <;> rfl
  · rw [if_neg h, if_neg (show ¬ (reset u s).Gave l v i from h)]
    by_cases c : b = true ∧ ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ s.Met l v j i (κ j)).map (v, ·, i) ≠ []
    · rw [if_pos c, if_pos (show b = true ∧ ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ (reset u s).Met l v j i (κ j)).map (v, ·, i) ≠ [] from c)]
      cases last <;> simp only [_root_.map_bind, pure_bind, map_pure, if_true, if_false, Bool.false_eq_true] <;> rfl
    · rw [if_neg c, if_neg (show ¬ (b = true ∧ ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ (reset u s).Met l v j i (κ j)).map (v, ·, i) ≠ []) from c)]
      cases last <;> simp only [_root_.map_bind, pure_bind, map_pure, if_true, if_false, Bool.false_eq_true] <;> rfl
theorem ite_frame {α β : Type} {c c' : Prop} [Decidable c] [Decidable c'] (e : c ↔ c') {f : α → β} {p q : Low G β} {p' q' : Low G α}
    (h : p = f <$> p') (h' : q = f <$> q') : (if c then p else q) = f <$> if c' then p' else q' := by
  by_cases x : c
  · rw [if_pos x, if_pos (e.1 x), h]
  · rw [if_neg x, if_neg (e.not.1 x), h']
theorem frame {x : Svc G} (h : ¬ OnPads x) (l l') (u s : Mid G) :
    mid true true true l x (reset u s) = (fun r => (r.1, reset u r.2)) <$> mid true true true l' x s := by
  rcases x with z | x | x | z | p | i | ⟨c, x⟩ | ⟨i, ⟨κ, x⟩ | c | ⟨u, t, j⟩ | ⟨j, h', rid, out, R⟩ | ⟨u, th⟩ | ⟨parts, ρ, ρ'⟩ | ⟨y, ρ⟩⟩
  · rfl
  · simp only [mid]; rw [Functor.map_map]; rfl
  · simp only [mid]; rw [Functor.map_map]; rfl
  · rfl
  · rfl
  · rfl
  · cases x <;> simp only [mid, Mid.kem]
    · rfl
    · exact ite_frame .rfl rfl rfl
  · cases x <;> simp only [mid, Mid.wish, Mid.want]
    case ora => rfl
    case hash | nonce => rfl
    case seeds => exact ite_frame .rfl rfl rfl
    case pub | tag => rw [Functor.map_map]; rfl
    case runKey => exact ite_frame .rfl rfl (by rw [Functor.map_map]; rfl)
    case check => exact ite_frame .rfl (by rw [Functor.map_map]; rfl) rfl
    case close => exact ite_frame .rfl rfl (frame_close ..)
    case due | expects => exact ite_frame .rfl rfl (by rw [Functor.map_map]; rfl)
    all_goals exact (h trivial).elim
  · rfl
  · rfl
  · simp only [mid, Mid.wish]
    exact ite_frame .rfl rfl (ite_frame .rfl (ite_frame .rfl rfl rfl) (by simp only [_root_.map_bind]; rfl))
  · simp only [mid, Mid.wish]
    exact ite_frame .rfl rfl (by rw [Functor.map_map]; rfl)
  · rfl
  · rfl
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Veil.Wider
