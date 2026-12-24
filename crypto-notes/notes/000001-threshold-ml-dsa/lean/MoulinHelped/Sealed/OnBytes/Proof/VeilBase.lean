import MoulinHelped.Sealed.OnBytes.Proof.Plan
import MoulinHelped.Sealed.Proof.Inner.Fill
import Moulin.Proof.Uniform
import Common.Tools.Mean
/-! # From pads to strings: tools, and the host between the two games -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Veil
open Classical Finset Function Common Common.Hop MoulinMajority MoulinMajority.Linking.Guess MoulinHelped.Sessions
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
section Tools
variable {Q α β A Z σ τ : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}

/-- At the table T the program gives a and reads nothing new. -/
def Known (ν : (z : Z) → PMF (V z)) (T : Tab V) (p : Prog Z V α) (a : α) : Prop :=
  ∀ W : α → Prog Z V Bool, lazy ν (p >>= W) T true = lazy ν (W a) T true
variable {T T' : Tab V} {p : Prog Z V α} {a : α}
theorem Known.pure : Known ν T (Pure.pure a) a := fun _ => rfl
theorem Known.bind {f : α → Prog Z V β} {b} (h : Known ν T p a) (h' : Known ν T (f a) b) : Known ν T (p >>= f) b := fun W => by
  rw [then_assoc, h, h']
theorem Known.map (f : α → β) (h : Known ν T p a) : Known ν T (f <$> p) (f a) := h.bind .pure
theorem Known.ask {z v} (e : T z = some v) : Known ν T (.ask z .ret) v := fun W => congrArg (· true) (lazy_ask_some (fun v => W v) e)
theorem Known.mapM {f : A → Prog Z V α} {g : A → α} : ∀ {l : List A}, (∀ j ∈ l, Known ν T (f j) (g j)) → Known ν T (l.mapM f) (l.map g)
  | [], _ => .pure
  | j :: l, h => by
    rw [List.mapM_cons]; exact (h j (.head _)).bind ((Known.mapM fun k m => h k (.tail _ m)).bind .pure)
theorem Known.each {n : ℕ} {f : Fin n → Prog Z V α} {g : Fin n → α} (h : ∀ j, Known ν T (f j) (g j)) : Known ν T (Common.each n f) g := by
  induction n with
  | zero => exact (show g = Fin.elim0 from funext (·.elim0)) ▸ .pure
  | succ n ih =>
    have := (h 0).bind (f := fun a => Common.each n (fun j => f j.succ) >>= fun r => Pure.pure (Fin.cons a r : Fin (n + 1) → α))
      ((ih fun j => h j.succ).bind .pure)
    rwa [show (Fin.cons (g 0) fun j => g j.succ : Fin (n + 1) → α) = g from Fin.cons_self_tail g] at this
/-- The tables agree where P holds. -/
def Agree (P : Z → Prop) (T T' : Tab V) : Prop := ∀ z, P z → T z = T' z
/-- The table U grew from T where P holds alone. -/
def Grew (P : Z → Prop) (T U : Tab V) : Prop := ∀ z, ¬ P z → U z = T z
variable {P : Z → Prop} {d : ℝ≥0∞}
theorem Agree.put (h : Agree P T T') (z v) : Agree P (put T z v) (put T' z v) := fun y u => by
  by_cases e : y = z
  · subst e; rw [put_self, put_self]
  · rw [put_ne _ _ e, put_ne _ _ e]; exact h y u
theorem Grew.put {z} (u : P z) (v) : Grew P T (put T z v) := fun _ n => put_ne _ _ fun e => n (e ▸ u)
theorem Grew.trans {U U' : Tab V} (h : Grew P T U) (h' : Grew P U U') : Grew P T U' := fun z n => (h' z n).trans (h z n)
/-- One program on tables that agree on all that it reads. -/
theorem alike (o : Only P p) {W W' : α → Prog Z V Bool} : ∀ {T T' : Tab V}, Agree P T T' →
    (∀ a U U', Agree P U U' → Grew P T U → Grew P T' U' → lazy ν (W a) U true ≤ lazy ν (W' a) U' true + d) →
    lazy ν (p >>= W) T true ≤ lazy ν (p >>= W') T' true + d := by
  induction p with
  | ret a => exact fun g h => h a _ _ g (fun _ _ => rfl) fun _ _ => rfl
  | draw q k ih =>
    intro T T' g h
    refine (lazy_drawn q _ T).trans_le (le_trans ?_ (add_le_add (lazy_drawn q _ T').ge le_rfl))
    rw [← avg_plus]; exact avg_le_avg fun b _ => ih b (o b) g h
  | ask z k ih =>
    intro T T' g h
    exact both_ask (ν := ν) (ν' := ν) (k := fun v => k v >>= W) (k' := fun v => k v >>= W') (fun v => v) (PMF.map_id _) (Option.map_id'.trans (g z o.1))
      fun v => ih v (o.2 v) (g.put z v) fun a U U' x y y' => h a U U' x ((Grew.put o.1 v).trans y) ((Grew.put o.1 v).trans y')
/-- Cells that both sides may read can be taken as filled. -/
theorem filled {p p' : Prog Z V Bool} : ∀ (l : List Z), (∀ z ∈ l, P z) → ∀ {T T' : Tab V}, Agree P T T' →
    (∀ U U', Agree P U U' → Grew P T U → Grew P T' U' → (∀ z ∈ l, (U z).isSome) → lazy ν p U true ≤ lazy ν p' U' true + d) →
    lazy ν p T true ≤ lazy ν p' T' true + d
  | [], _, _, _, g, h => h _ _ g (fun _ _ => rfl) (fun _ _ => rfl) nofun
  | z :: l, u, T, T', g, h => by
    refine filled l (fun y m => u y (.tail _ m)) g fun U U' x y y' s => ?_
    have pz := u z (.head _)
    rcases e : U z with _ | v
    · rw [← fill_true p e, ← fill_true p' ((x z pz).symm.trans e), ← avg_plus]
      refine avg_le_avg fun v _ => h _ _ (x.put z v) (y.trans (Grew.put pz v)) (y'.trans (Grew.put pz v)) fun c m => ?_
      by_cases c' : c = z
      · subst c'; rw [put_self]; rfl
      · rw [put_ne _ _ c']; exact s c ((List.mem_cons.1 m).resolve_left c')
    · exact h _ _ x y y' fun c m => (List.mem_cons.1 m).elim (fun c' => by rw [c', e]; rfl) (s c)
/-- A bound for each call that is not marked bad gives a bound for each caller with no such call. -/
theorem counted' {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} {bad o : Q → Bool} {ε : ℝ≥0∞}
    {Rel : σ → Tab V → τ → Tab V → Prop}
    (step : ∀ x s T t T' (W : R x × σ → Prog Z V Bool) (W' : R x × τ → Prog Z V Bool) (d : ℝ≥0∞), bad x = false → Rel s T t T' →
      (∀ r s T t T', Rel s T t T' → lazy ν (W (r, s)) T true ≤ lazy ν (W' (r, t)) T' true + d) →
      lazy ν (h x s >>= W) T true ≤ lazy ν (h' x t >>= W') T' true + (d + (o x).toNat * ε))
    {l : α → σ → Bool} {l' : α → τ → Bool} (last : ∀ a s T t T', Rel s T t T' → l a s = l' a t) (p : Prog Q R α) :
    ∀ (n : ℕ) s T t T', Law.Calls bad p 0 → Law.Calls o p n → Rel s T t T' →
    lazy ν (p.serve h s >>= fun r => pure (l r.1 r.2)) T true ≤ lazy ν (p.serve h' t >>= fun r => pure (l' r.1 r.2)) T' true + n * ε := by
  induction p with
  | ret a =>
    intro n s T t T' _ _ r
    exact le_add_right (le_of_eq (congrArg (fun b => (PMF.pure b : PMF Bool) true) (last a s T t T' r)))
  | draw q k ih =>
    intro n s T t T' b c r
    refine (lazy_drawn q _ T).trans_le (le_trans ?_ (add_le_add (lazy_drawn q _ T').ge le_rfl))
    rw [← avg_plus]; exact avg_le_avg fun y hy => ih y n s T t T' (b y hy) (c y hy) r
  | ask x k ih =>
    intro n s T t T' b c r
    have nb : bad x = false := by simpa using b.1
    have e : (n : ℝ≥0∞) * ε = (n - (o x).toNat : ℕ) * ε + (o x).toNat * ε := by
      rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel c.1]
    refine (congrArg (fun u => lazy ν u T true) (Law.bind_assoc (h x s) _ _)).trans_le (le_trans ?_
      (add_le_add (congrArg (fun u => lazy ν u T' true) (Law.bind_assoc (h' x t) _ _)).ge e.ge))
    exact step x s T t T' _ _ _ nb r fun y s T t T' r => ih y _ s T t T' (by simpa [nb] using b.2 y) (c.2 y) r
theorem Only.mapM {f : A → Prog Z V α} : ∀ {l : List A}, (∀ j ∈ l, Only P (f j)) → Only P (l.mapM f)
  | [], _ => trivial
  | j :: l, h => by rw [List.mapM_cons]; exact (h j (.head _)).bind fun _ => (Only.mapM fun k m => h k (.tail _ m)).bind fun _ => trivial
end Tools

variable {G : Setup}
/-! ## The host between the two games -/
/-- The honest parties of S but i. -/
def rest (S : Finset (Party G)) (i : Party G) : Finset (Party G) := (S \ G.corrupt).erase i
/-- What the last honest sender sends, where h holds the values of the others at their own places. -/
def closing (s : Mid G) (v : Dig) (S : Finset (Party G)) (n : ℕ × ℕ) (own : Bool) (i : Party G) (y : Vals) (h : Party G → Lane) : Vals := fun c =>
  (((y + s.owed v S i) c).1, ((y + s.owed v S i) c).2 +
    if own then ∑ j ∈ rest S i with Owns S n j c, ((((s.spoke.lookup (v, j)).elim 0 (·.2)) c).2 - (nth (h j) c).2) else 0)
/-- The values of a sender at its own places lie in a cell of their own, which a test before the context is closed reads, and the last
sender. -/
def half : (x : Svc G) → Mid G → Low G (x.Ans × Mid G)
  | .want i (.padded v S n own m), s => if s.Serves v (.inr (S, n, own)) ∧ s.spoke.lookup (v, i) = none ∧ s.Closed v (S.erase i) then do
      let y := m + (← padOf i S (s.lane true none i v))
      let w := closing s v S n own i y (← each G.n fun k => if k ∈ rest S i then look (.spare v k k) else pure 0)
      pure (leaves S n own i w, { s with uses := (v, .inr (S, n, own)) :: s.uses, spoke := ((v, i), y, w) :: s.spoke })
    else mid true true true (.want i (.padded v S n own m)) s
  | .want i (.verdict v S n m y), s => if (s.Serves v (.inr (S, n, true)) ∧ (s.spoke.lookup (v, i)).isSome) ∧ ¬ s.Closed v S then do
      let w ← padOf i S (s.lane true none i v); let h ← look (.spare v i i)
      pure (decide (∀ k, Owns S n i k → (y k).2 + (((m + w - (s.spoke.lookup (v, i)).elim 0 (·.1) : Vals) k).2 + (nth h k).2) = 0), s)
    else mid true true true (.want i (.verdict v S n m y)) s
  | x, s => mid true true true x s
def between (G : Setup) : Game Unit (Svc.Ans (G := G)) Bool :=
  .on (belowLaw G) ((fun K => ((), { keys := K })) <$> sample (unif (Keys G))) half fun b s => pure (b && decide (true → s.Apart))
/-- The calls that Tame rules out. -/
def bad : Svc G → Bool
  | .want i (.deposit ..) => i ∈ G.corrupt
  | .want i (.padded _ S n ..) => i ∈ G.corrupt ∨ i ∉ S ∨ 2 ^ 21 < n.1 ∨ 2 ^ 21 < n.2
  | .want i (.verdict _ S n ..) => i ∈ G.corrupt ∨ i ∉ S ∨ 2 ^ 21 < n.2 ∨ n.2 < 8 * #S
  | _ => false
/-- The calls on pads. -/
def OnPads : Svc G → Prop | .want _ (.deposit ..) | .want _ (.padded ..) | .want _ (.verdict ..) => True | _ => False
/-- The cells that no call on pads owns. -/
def Plain : Cell G ⊕ Ora → Prop | .inl (.pad ..) | .inl (.lane ..) | .inl (.string ..) | .inl (.spare ..) => False | _ => True
def StepA : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))), Law.Calls bad (B ()) 0 → (shut G).chance B ≤ (between G).chance B
def StepB : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))) M, Law.Calls bad (B ()) 0 → Law.Calls (· matches .want _ (.verdict ..)) (B ()) M →
  (between G).chance B ≤ (veiled G).chance B + M / 2 ^ 183

theorem only_look {c : Cell G} (h : Plain (.inl c)) : Only Plain (look c) := ⟨h, fun _ => trivial⟩
theorem only_mark (s : Mid G) (l i j v) : Only Plain (s.mark l i j v) := by unfold Mid.mark; split_ifs <;> exact only_look trivial
theorem only_echo (s : Mid G) (i j v e) : Only Plain (s.echo i j v e) := by unfold Mid.echo; split_ifs <;> exact only_look trivial
theorem only_ask (s : Mid G) (b x) : Only Plain (s.ask b x) := by
  unfold Mid.ask; split
  · split
    · split_ifs
      exacts [trivial, only_look trivial]
    · exact only_look trivial
  · split
    · split_ifs
      · exact (only_mark ..).bind fun _ => by split_ifs <;> exact only_look trivial
      · exact only_look trivial
    · exact only_look trivial
  · exact only_look trivial
theorem only_close (s : Mid G) (b i l v S last m) : Only Plain (s.close b i l v S last m) := by
  have pad (s : Mid G) (y) : Only Plain ((s.held.lookup (l, v, i)).elim (look (.base (.cover l y v i))) (pure ·.2) : Low G Stream) := by
    cases s.held.lookup (l, v, i); exacts [only_look trivial, trivial]
  have hash (s : Mid G) (due : List Mark) : Only Plain (((others S i).zip due).mapM fun y =>
      if b ∧ (v, y.1, i) ∈ s.fresh then look (.markHash v y.1 i) else look (.base (.markHash v y.1 i y.2)) : Low G (List Dig)) :=
    Only.mapM fun _ _ => by split_ifs <;> exact ⟨trivial, fun _ => trivial⟩
  refine (Only.mapM fun _ _ => only_mark ..).bind fun give => (Only.mapM fun _ _ => only_mark ..).bind fun due => ?_
  dsimp only
  split_ifs
  · exact (hash s due).bind fun _ => (pad s _).bind fun _ => trivial
  · exact (pad s _).bind fun _ => trivial
  · exact ⟨trivial, fun _ => (hash _ due).bind fun _ => (pad _ _).bind fun _ => trivial⟩
  · exact ⟨trivial, fun _ => (pad _ _).bind fun _ => trivial⟩
  · exact (hash _ due).bind fun _ => (pad _ _).bind fun _ => trivial
  · exact (pad _ _).bind fun _ => trivial
theorem only_mid {x : Svc G} (h : ¬ OnPads x) (g b l) (s : Mid G) : Only Plain (mid g b l x s) := by
  rcases x with z | x | z | p | i | ⟨i, x⟩
  · exact ⟨trivial, fun _ => trivial⟩
  · exact (only_ask ..).map _
  · exact ⟨trivial, fun _ => trivial⟩
  · trivial
  · trivial
  cases x <;> simp only [mid, Mid.want]
  case ora => exact ⟨trivial, fun _ => trivial⟩
  case hash | nonce | seeds => exact ⟨trivial, fun _ => trivial⟩
  case pub => exact (only_ask ..).map _
  case runKey => exact Only.map _ (by split_ifs <;> exact only_look trivial)
  case tag => exact (only_echo ..).map _
  case check => split_ifs; exacts [(only_echo ..).map _, trivial]
  case close => split_ifs; exacts [trivial, only_close ..]
  case due => split_ifs; exacts [trivial, (Only.mapM fun _ _ => only_mark ..).map _]
  case expects => split_ifs; exacts [trivial, (only_mark ..).map _]
  all_goals exact (h trivial).elim
theorem half_eq {x : Svc G} (h : ¬ OnPads x) (s : Mid G) : half x s = mid true true true x s := by
  rcases x with z | x | z | p | i | ⟨i, x⟩
  iterate 5 rfl
  cases x <;> first | rfl | exact (h trivial).elim
/-- The state with other records on pads. -/
def reset (u : Mid G) (s : Mid G) : Mid G := { s with uses := u.uses, named := u.named, spoke := u.spoke }
theorem frame_close (u s : Mid G) (b i l v S last m) :
    (reset u s).close b i l v S last m = (fun r => (r.1, reset u r.2)) <$> s.close b i l v S last m := by
  simp only [Mid.close, _root_.map_bind]
  refine congrArg _ (funext fun give => congrArg _ (funext fun due => ?_))
  by_cases h : s.Gave l v i
  · rw [if_pos h, if_pos (show (reset u s).Gave l v i from h)]
    cases last <;> simp only [_root_.map_bind, pure_bind, map_pure, if_true, if_false, Bool.false_eq_true] <;> rfl
  · rw [if_neg h, if_neg (show ¬ (reset u s).Gave l v i from h)]
    by_cases c : b = true ∧ ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ s.Gave l v j).map (v, ·, i) ≠ []
    · rw [if_pos c, if_pos (show b = true ∧ ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ (reset u s).Gave l v j).map (v, ·, i) ≠ [] from c)]
      cases last <;> simp only [_root_.map_bind, pure_bind, map_pure, if_true, if_false, Bool.false_eq_true] <;> rfl
    · rw [if_neg c, if_neg (show ¬ (b = true ∧ ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ (reset u s).Gave l v j).map (v, ·, i) ≠ []) from c)]
      cases last <;> simp only [_root_.map_bind, pure_bind, map_pure, if_true, if_false, Bool.false_eq_true] <;> rfl
theorem frame {x : Svc G} (h : ¬ OnPads x) (g b l l') (u s : Mid G) :
    mid g b l x (reset u s) = (fun r => (r.1, reset u r.2)) <$> mid g b l' x s := by
  rcases x with z | x | z | p | i | ⟨i, x⟩
  · rfl
  · simp only [mid]; rw [Functor.map_map]; rfl
  · rfl
  · rfl
  · rfl
  cases x <;> simp only [mid, Mid.want]
  case ora => rfl
  case hash | nonce | seeds => rfl
  case pub | runKey | tag => rw [Functor.map_map]; rfl
  case check j v e y =>
    by_cases c : j ∈ G.corrupt ∨ (j, i, v, e) ∈ s.made
    · rw [if_pos c, if_pos (show j ∈ G.corrupt ∨ (j, i, v, e) ∈ (reset u s).made from c)]; rw [Functor.map_map]; rfl
    · rw [if_neg c, if_neg (show ¬ (j ∈ G.corrupt ∨ (j, i, v, e) ∈ (reset u s).made) from c)]; rfl
  case close l v S last m =>
    by_cases c : g = true ∧ ¬ s.Agrees l v S
    · rw [if_pos c, if_pos (show g = true ∧ ¬ (reset u s).Agrees l v S from c)]; rfl
    · rw [if_neg c, if_neg (show ¬ (g = true ∧ ¬ (reset u s).Agrees l v S) from c)]; exact frame_close ..
  case due v S y =>
    by_cases c : g = true ∧ s.formed.lookup (.view, v, i) ≠ some S ∨ b = true ∧ ¬ s.Whole .view v (S.erase i)
    · rw [if_pos c, if_pos (show g = true ∧ (reset u s).formed.lookup (.view, v, i) ≠ some S ∨ b = true ∧ ¬ (reset u s).Whole .view v (S.erase i) from c)]; rfl
    · rw [if_neg c, if_neg (show ¬ (g = true ∧ (reset u s).formed.lookup (.view, v, i) ≠ some S ∨ b = true ∧ ¬ (reset u s).Whole .view v (S.erase i)) from c)]
      rw [Functor.map_map]; rfl
  case expects v j y =>
    by_cases c : g = true ∧ ¬ (∃ S ∈ s.formed.lookup (.view, v, i), j ∈ S.erase i) ∨ b = true ∧ j ∉ G.corrupt ∧ ¬ s.Gave .view v j
    · rw [if_pos c, if_pos (show g = true ∧ ¬ (∃ S ∈ (reset u s).formed.lookup (.view, v, i), j ∈ S.erase i) ∨ b = true ∧ j ∉ G.corrupt ∧ ¬ (reset u s).Gave .view v j from c)]; rfl
    · rw [if_neg c, if_neg (show ¬ (g = true ∧ ¬ (∃ S ∈ (reset u s).formed.lookup (.view, v, i), j ∈ S.erase i) ∨ b = true ∧ j ∉ G.corrupt ∧ ¬ (reset u s).Gave .view v j) from c)]
      rw [Functor.map_map]; rfl
  all_goals exact (h trivial).elim
end MoulinHelped.Sealed.OnBytes.Veil
