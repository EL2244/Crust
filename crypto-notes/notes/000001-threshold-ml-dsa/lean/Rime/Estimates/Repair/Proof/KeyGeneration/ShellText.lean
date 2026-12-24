import Rime.Estimates.Repair.Proof.KeyGeneration.ShellCorr
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β : Type} (g : (z : Ora T ⊕ Cell G) → Below T z) (C' : PieceSet G) (ld : Party G)

def run (p : Mid T α) (b : Box' T) : α × Box' T := Hop.eval g (p.serve (answer C' ld 0) b)
@[simp] theorem run_pure (a : α) (b : Box' T) : run g C' ld (pure a) b = (a, b) := rfl
@[simp] theorem run_bind (p : Mid T α) (f : α → Mid T β) (b : Box' T) :
    run g C' ld (p >>= f) b = run g C' ld (f (run g C' ld p b).1) (run g C' ld p b).2 := by
  unfold run; exact (congrArg (Hop.eval g) (Law.serve_bind ..)).trans (eval_bind ..)
@[simp] theorem run_map (f : α → β) (p : Mid T α) (b : Box' T) :
    run g C' ld (f <$> p) b = (f (run g C' ld p b).1, (run g C' ld p b).2) := run_bind g C' ld p _ b
theorem run_call (x : Op T) (b : Box' T) : run g C' ld (call x) b = Hop.eval g (answer C' ld 0 x b) := by
  unfold run; exact eval_bind g (answer C' ld 0 x b) pure
theorem run_then {p : W T α} {f : α → W T β} {b b' : Box' T} {a : α} (h : run g C' ld p.run b = (some a, b')) :
    run g C' ld (p >>= f).run b = run g C' ld (f a).run b' := by
  refine (run_bind g C' ld p.run _ b).trans ?_; rw [h]; rfl
theorem run_stop {p : W T α} {f : α → W T β} {b b' : Box' T} (h : run g C' ld p.run b = (none, b')) :
    run g C' ld (p >>= f).run b = (none, b') := by
  refine (run_bind g C' ld p.run _ b).trans ?_; rw [h]; rfl
@[simp] theorem run_wpure (a : α) (b : Box' T) : run g C' ld (pure a : W T α).run b = (some a, b) := rfl
@[simp] theorem run_wfail (b : Box' T) : run g C' ld (failure : W T α).run b = (none, b) := rfl
theorem run_wmap {p : W T α} (f : α → β) (b : Box' T) :
    run g C' ld (f <$> p).run b = ((run g C' ld p.run b).1.map f, (run g C' ld p.run b).2) := by
  refine (run_bind g C' ld p.run _ b).trans ?_
  cases (run g C' ld p.run b).1 <;> rfl
theorem run_getD [Zero α] {p : Mid T (Option α)} {v : α} {b b' : Box' T} (e : run g C' ld p b = (some v, b')) :
    run g C' ld ((·.getD 0) <$> p) b = (v, b') := by rw [run_map, e]; rfl
theorem run_keep {P : Prop} (h : P) (b : Box' T) : run g C' ld (keep (T := T) P).run b = (some (), b) := by
  unfold keep; rw [if_pos h]; rfl

@[simp] theorem eval_elimM {Z : Type} {V : Z → Type} (o : (z : Z) → V z) (p : Prog Z V (Option α)) (f : α → Prog Z V (Option β)) :
    Hop.eval o (Option.elimM p (pure none) f) = (Hop.eval o p).bind fun a => Hop.eval o (f a) := by
  refine (eval_bind o p _).trans ?_
  cases Hop.eval o p <;> rfl
@[simp] theorem eval_base (z : Ora T) : Hop.eval g (base z) = g (.inl z) := rfl
@[simp] theorem eval_cell (c : Cell G) : Hop.eval g (cell (T := T) c) = g (.inr c) := rfl
@[simp] theorem eval_up (p : Low T α) : Hop.eval g (up p).run = some (Hop.eval g p) := eval_optionLift g p
@[simp] theorem eval_got (o : Option α) : Hop.eval g (got (T := T) o).run = o := rfl
@[simp] theorem eval_must (P : Prop) : Hop.eval g (must (T := T) P).run = if P then some () else none := by
  unfold must; split_ifs <;> rfl
theorem read_zero (b : Box' T) (x : Point G) : read ld 0 b x = base (.h x) := by
  cases x <;> simp only [read, readImage] <;> (repeat' split) <;> first | rfl | omega
theorem ask_zero (b : Box' T) (z : Ora T) : ask ld 0 b z = base z := by
  cases z <;> simp [ask, read_zero]
theorem run_pub (z : Ora T) (b : Box' T) : run g C' ld (pub z) b = (g (.inl z), b) := by
  rw [pub, run_call]; simp [answer, ask_zero]
theorem refuse_some {x : Op T} {b b' : Box' T} {v : x.Value} (l : ¬ b.lost) (w : ¬ b.won)
    (h : Hop.eval g (act C' ld 0 b x).run = some (v, b')) : Hop.eval g (refuse C' ld 0 b x) = (some v, b') := by
  simp [refuse, l, w, h]
def Made (b : Box' T) (m : ℕ) (σ rs : Dig) : Prop := ∃ i x pid, b.made m = some (i, x) ∧ b.pid = some pid ∧
  σ = g (.inr (.seed i (.run pid x))) ∧ rs = at' g (.draw σ pid .role)
variable {g} in
theorem Made.draw {b : Box' T} {m σ rs} (h : Made g b m σ rs) (V : Dig) (x : DrawName G) :
    Hop.eval g (drawOf 0 b m V x).run = some (at' g (.draw σ V x)) := by
  obtain ⟨i, y, pid, h1, h2, rfl, -⟩ := h
  simp [drawOf, h1, h2, at']; rfl
variable {g} in
theorem Made.deal {b : Box' T} {m σ rs} (h : Made g b m σ rs) (x : Deal G) :
    Hop.eval g (dealOf 0 b m x).run = some (at' g (.dealDraw rs x)) := by
  have d := h.draw
  obtain ⟨i, y, pid, h1, h2, e, rfl⟩ := h
  simp [dealOf, h2, d, at']; rfl

theorem places_key (sid : Dig) (a j : Party G) : (Stem.key (G := G) sid {a, j}).places = common a j := by
  simp only [Stem.places, common, held, List.filter_filter]
  congr 1; funext C
  rw [Bool.eq_iff_iff]; simp [and_comm]
variable {g C'} in
theorem seedsOf_zero {b : Box' T} {l : List (PieceSet G)} {m : PieceSet G → ℕ} {rest : PieceSet G → Key} (σ rs : PieceSet G → Dig)
    (h : ∀ C ∈ l, C ∈ cover C' → Made g b (m C) (σ C) (rs C)) :
    Hop.eval g (seedsOf C' 0 b l m rest).run = some (l.map fun C => if C ∈ cover C' then at' g (.dealDraw (rs C) (.seed C)) else rest C) := by
  unfold seedsOf
  rw [eval_optionMapM]
  induction l with
  | nil => rfl
  | cons D l ih =>
    have ih' := ih fun E hE => h E (List.mem_cons_of_mem _ hE)
    by_cases hc : D ∈ cover C'
    · simp [ih', hc, (h D (by simp) hc).deal]
    · simp [ih', hc]
theorem hidAt_zero (b : Box' T) (st : Stem G) (m : PieceSet G → ℕ) (rest : PieceSet G → Key) :
    hidAt C' 0 b st m rest = seedsOf C' 0 b st.places m rest >>= fun x => up (st.plain x) := by
  unfold hidAt; exact if_neg fun h => absurd h.1 (by norm_num)
theorem seedAt_append (b : Box' T) (l : List (PieceSet G × Key)) (C : PieceSet G) : seedAt { b with seeds := b.seeds ++ l } C =
    if ∃ z ∈ b.seeds, z.1 = C then seedAt b C else ((l.find? (·.1 = C)).map (·.2)).getD 0 := by
  simp only [seedAt, List.find?_append]
  split_ifs with hz
  · obtain ⟨z, hz, e⟩ := hz
    have : (b.seeds.find? (·.1 = C)).isSome := List.find?_isSome.2 ⟨z, hz, by simp [e]⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 this
    rw [hy]; rfl
  · have : b.seeds.find? (·.1 = C) = none := List.find?_eq_none.2 fun z hz' e => hz ⟨z, hz', by simpa using e⟩
    rw [this]; rfl
def shifted (i : Party G) (σ rs : Dig) : (z : Ora T) → z.Ans
  | .h (.draw _ V .sig) => at' g (.draw σ V .sig) | .h (.draw _ V (.m j ek)) => at' g (.draw σ V (.m j ek))
  | .h (.dealDraw _ x) => at' g (.dealDraw rs x) | z => reads g i z
def Pass (b : Box' T) (i : Party G) (m : ℕ) (σ rs : Dig) : Ora T → Prop
  | .h (.run _ V _) => b.pid ≠ some V
  | .h (.mac _ gid ..) => ∀ c ∈ b.closed, (c.1, c.2.1) ≠ (i, gid)
  | .h (.box _ x) => ∀ c ∈ b.closed, (c.1, c.2.2) ≠ (i, x)
  | .h (.draw _ _ .sig) => Made g b m σ rs
  | .h (.draw _ _ (.m j _)) => Made g b m σ rs ∧ ∀ ms ∈ b.star, ∀ a c : Party G, Honest a → Honest c → ms a = m → number c ≠ j
  | .h (.dealDraw _ x) => Made g b m σ rs ∧ (x = .coin → b.mine ≠ some m) ∧
    ∀ ms ∈ b.star, ∀ a, Honest a → ms a = m → Late C' x → a ≠ ld ∧ (x matches .opening _)
  | _ => True
def Marks : Ora T → Prop | .h (.draw _ _ (.m ..)) => True | .h (.dealDraw _ x) => Late C' x | _ => False
structure Grow (i : Party G) (m : ℕ) (l : List (Ora T)) (b b' : Box' T) : Prop where
  eq : b' = { b with roots := b'.roots, macs := b'.macs, pads := b'.pads, past := b'.past, shown := b'.shown }
  roots : ∀ V ∈ b'.roots, V ∈ b.roots ∨ ∃ k x, .h (.run k V x) ∈ l
  macs : ∀ c ∈ b'.macs, c ∈ b.macs ∨ c.1 = i ∧ ∃ k j x, .h (.mac k c.2 j x) ∈ l
  pads : ∀ c ∈ b'.pads, c ∈ b.pads ∨ c.1 = i ∧ ∃ k, .h (.box k c.2) ∈ l
  past : ∀ n ∈ b'.past, n ∈ b.past ∨ n = m ∧ ∃ z ∈ l, Marks C' z
variable {C'} in
theorem Grow.refl (i m l) (b : Box' T) : Grow C' i m l b b := ⟨rfl, fun _ => .inl, fun _ => .inl, fun _ => .inl, fun _ => .inl⟩
variable {C'} in
theorem Grow.trans {i m l l' l''} {b b' b'' : Box' T} (h : Grow C' i m l b b') (h' : Grow C' i m l' b' b'') (s : l ⊆ l'') (s' : l' ⊆ l'') :
    Grow C' i m l'' b b'' := by
  refine ⟨by rw [h'.eq, h.eq], fun V v => ?_, fun V v => ?_, fun V v => ?_, fun V v => ?_⟩
  · rcases h'.roots V v with v | ⟨k, x, v⟩
    · exact (h.roots V v).imp_right fun ⟨k, x, v⟩ => ⟨k, x, s v⟩
    · exact .inr ⟨k, x, s' v⟩
  · rcases h'.macs V v with v | ⟨e, k, j, x, v⟩
    · exact (h.macs V v).imp_right fun ⟨e, k, j, x, v⟩ => ⟨e, k, j, x, s v⟩
    · exact .inr ⟨e, k, j, x, s' v⟩
  · rcases h'.pads V v with v | ⟨e, k, v⟩
    · exact (h.pads V v).imp_right fun ⟨e, k, v⟩ => ⟨e, k, s v⟩
    · exact .inr ⟨e, k, s' v⟩
  · rcases h'.past V v with v | ⟨e, k, v, w⟩
    · exact (h.past V v).imp_right fun ⟨e, k, v, w⟩ => ⟨e, k, s v, w⟩
    · exact .inr ⟨e, k, s' v, w⟩
variable {g C' ld} in
theorem Pass.grow {b b' : Box' T} {i m σ rs z i' m' l} (h : Pass g C' ld b i m σ rs z) (e : Grow C' i' m' l b b') :
    Pass g C' ld b' i m σ rs z := by
  rw [e.eq]; exact h
theorem route_run {b : Box' T} {i m σ rs} (l : ¬ b.lost) (w : ¬ b.won) (z : Ora T) (h : Pass g C' ld b i m σ rs z) :
    ∃ b', run g C' ld (route i m z) b = (shifted g i σ rs z, b') ∧ Grow C' i m [z] b b' := by
  have op {x : Op T} {v : x.Value} {b' : Box' T} (e : Hop.eval g (act C' ld 0 b x).run = some (v, b')) := refuse_some g C' ld l w e
  have deal (k : Dig) (x : Deal G) (h : Pass g C' ld b i m σ rs (.h (.dealDraw k x))) :
      ∃ b', Hop.eval g (refuse C' ld 0 b (.deal m x)) = (some (at' g (.dealDraw rs x)), b') ∧ Grow C' i m [.h (.dealDraw k x)] b b' := by
    obtain ⟨h1, h2⟩ := h
    have d (l s) y : Hop.eval g (dealOf 0 { b with past := l, shown := s } m y).run = some (at' g (.dealDraw rs y)) := Made.deal (b := { b with past := l, shown := s }) h1 y
    have d1 (l) y : Hop.eval g (dealOf 0 { b with past := l } m y).run = some (at' g (.dealDraw rs y)) := d l _ y
    have d2 (s) y : Hop.eval g (dealOf 0 { b with shown := s } m y).run = some (at' g (.dealDraw rs y)) := d _ s y
    by_cases c : Late C' x
    · by_cases c' : ∃ C, x = .seed C ∧ C ∈ cover C' ∧ ∀ z ∈ b.shown, (z.1, z.2.1) ≠ (m, C)
      · obtain ⟨C, rfl, c'⟩ := c'
        exact ⟨{ b with past := m :: b.past, shown := b.shown ++ [(m, C, at' g (.dealDraw rs (.seed C)))] },
          op (by simp only [act, if_pos c, eval_optionBind, eval_must, if_pos h2, if_pos c', eval_optionMap, d1, Option.bind_some, Option.map_some, d]),
          rfl, fun _ => .inl, fun _ => .inl, fun _ => .inl, by simp +contextual [Marks, c, or_comm]⟩
      · refine ⟨{ b with past := m :: b.past }, op ?_, rfl, fun _ => .inl, fun _ => .inl, fun _ => .inl, by simp +contextual [Marks, c, or_comm]⟩
        cases x with
        | seed C => simp only [act, if_pos c, eval_optionBind, eval_must, if_pos h2, if_neg (fun e => c' ⟨C, rfl, e⟩), eval_optionMap, d1, eval_optionPure, Option.bind_some]; rfl
        | coin => exact c.elim
        | _ => try simp only at h2
               simp only [act, if_pos c, eval_optionBind, eval_must, if_pos h2, eval_optionMap, d1, eval_optionPure, Option.bind_some]; rfl
    · refine ⟨b, op ?_, .refl ..⟩
      cases x with
      | seed C => simp only [act, if_neg c, eval_optionBind, eval_must, if_pos h2, if_neg (show ¬ (C ∈ cover C' ∧ ∀ z ∈ b.shown, (z.1, z.2.1) ≠ (m, C)) from fun e => c e.1), eval_optionMap, h1.deal, eval_optionPure, Option.bind_some]; rfl
      | coin => try simp only at h2
                simp only [act, if_neg c, eval_optionBind, eval_must, if_pos h2, eval_optionMap, h1.deal, eval_optionPure, Option.bind_some]; rfl
      | _ => exact (c trivial).elim
  rcases z with x | _ | _ | _
  any_goals exact ⟨b, run_pub .., .refl ..⟩
  cases x
  case identity => exact ⟨b, run_getD g C' ld ((run_call g C' ld (.own i .host) b).trans (op (x := .own i .host) (by simp [act]; rfl))), .refl ..⟩
  case run k V x =>
    exact ⟨{ b with roots := V :: b.roots }, run_getD g C' ld ((run_call g C' ld (.own i (.run V x)) b).trans
      (op (x := .own i (.run V x)) (by simp only [act, eval_optionBind, eval_must, if_pos (show b.pid ≠ some V from h)]; rfl))),
      rfl, by simp +contextual [or_comm], fun _ => .inl, fun _ => .inl, fun _ => .inl⟩
  case mac k V j x =>
    have h : ∀ c ∈ b.closed, (c.1, c.2.1) ≠ (i, V) := h
    exact ⟨{ b with macs := (i, V) :: b.macs }, run_getD g C' ld ((run_call g C' ld (.own i (.mac V j x)) b).trans
      (op (x := .own i (.mac V j x)) (by simp only [act, eval_optionBind, eval_must, if_pos h]; rfl))),
      rfl, fun _ => .inl, by rintro c (_ | ⟨_, hc⟩); exacts [.inr ⟨rfl, k, j, x, .head _⟩, .inl hc], fun _ => .inl, fun _ => .inl⟩
  case box k V =>
    have h : ∀ c ∈ b.closed, (c.1, c.2.2) ≠ (i, V) := h
    exact ⟨{ b with pads := (i, V) :: b.pads }, run_getD g C' ld ((run_call g C' ld (.own i (.box V)) b).trans
      (op (x := .own i (.box V)) (by simp only [act, eval_optionBind, eval_must, if_pos h]; rfl))),
      rfl, fun _ => .inl, fun _ => .inl, by rintro c (_ | ⟨_, hc⟩); exacts [.inr ⟨rfl, k, .head _⟩, .inl hc], fun _ => .inl⟩
  case draw k V x =>
    cases x
    case sig =>
      exact ⟨b, run_getD g C' ld ((run_call g C' ld (.draw m V .sig) b).trans (op (x := .draw m V .sig)
        (by simp only [act, eval_optionBind, eval_optionPure, Option.bind_some, eval_optionMap, Made.draw h]; rfl))), .refl ..⟩
    case m j ek =>
      have d := Made.draw (b := { b with past := m :: b.past }) h.1 V (.m j ek)
      exact ⟨{ b with past := m :: b.past }, run_getD g C' ld ((run_call g C' ld (.draw m V (.m j ek)) b).trans (op (x := .draw m V (.m j ek))
          (by simp only [act, eval_optionBind, eval_must, if_pos h.2, eval_optionPure, Option.bind_some, eval_optionMap, d]; rfl))),
        rfl, fun _ => .inl, fun _ => .inl, fun _ => .inl, by simp +contextual [Marks, or_comm]⟩
    all_goals exact ⟨b, run_pub .., .refl ..⟩
  case dealDraw k x =>
    obtain ⟨b', e, r⟩ := deal k x h
    refine ⟨b', ?_, r⟩
    cases x <;> exact run_getD g C' ld ((run_call g C' ld (.deal m _) b).trans e)
  all_goals exact ⟨b, run_pub .., .refl ..⟩
theorem via_run {i m σ rs} (p : X T α) (n : NoDraw p) {b : Box' T} (l : ¬ b.lost) (w : ¬ b.won)
    (h : ∀ z ∈ asked (shifted g i σ rs) p, Pass g C' ld b i m σ rs z) :
    ∃ b', run g C' ld (p.via (route i m)) b = (Hop.eval (shifted g i σ rs) p, b') ∧ Grow C' i m (asked (shifted g i σ rs) p) b b' := by
  induction p generalizing b with
  | ret a => exact ⟨b, rfl, .refl ..⟩
  | draw => exact n.elim
  | ask z k ih =>
    have a : asked (shifted g i σ rs) (.ask z k) = asked (shifted g i σ rs) (k (shifted g i σ rs z)) ++ [z] := rfl
    obtain ⟨b₁, e₁, g₁⟩ := route_run g C' ld l w z (h z (by simp [a]))
    obtain ⟨b₂, e₂, g₂⟩ := ih (shifted g i σ rs z) (n _) (b := b₁) (by rw [g₁.eq]; exact l) (by rw [g₁.eq]; exact w)
      fun y hy => (h y (by simp [a, hy])).grow g₁
    refine ⟨b₂, ?_, g₁.trans g₂ (by simp [a]) (by simp [a])⟩
    refine (run_bind g C' ld (route i m z) _ b).trans ?_
    rw [e₁]; exact e₂
theorem text_run {i m σ rs} (p : Y T α) (n : NoDraw p.run) {b : Box' T} (l : ¬ b.lost) (w : ¬ b.won)
    (h : ∀ z ∈ asked (shifted g i σ rs) p.run, Pass g C' ld b i m σ rs z) :
    ∃ b', run g C' ld (text i m p).run b = (Hop.eval (shifted g i σ rs) p.run, b') ∧ Grow C' i m (asked (shifted g i σ rs) p.run) b b' :=
  via_run g C' ld p.run n l w h

theorem eval_right (r : ℕ) (x : Call T) (t : Right T) : Hop.eval g (right C' ld r x t) =
    ((run g C' ld (Keygen.serve C' ld r x t.1) t.2).1.1, (run g C' ld (Keygen.serve C' ld r x t.1) t.2).1.2,
      (run g C' ld (Keygen.serve C' ld r x t.1) t.2).2) := eval_map ..
end Rime.Estimates.Repair.Still.Keygen.Shell
