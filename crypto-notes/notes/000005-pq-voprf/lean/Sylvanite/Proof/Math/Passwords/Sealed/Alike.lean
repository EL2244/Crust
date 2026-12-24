import Sylvanite.Spec.Math.Passwords.Sealed.Alike
import Sylvanite.Proof.Math.Passwords.Sealed.Flat
import Sylvanite.Proof.Math.Passwords.WebRaid.Hall
/-!
Lemmas on `ev`, `Certain` and `Till` for layers over games; `Alike`, calls that agree up to the order of draws and
keys; the raid `calm` behind `quiet`, which plays as the raid.
-/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Harden Privacy Web
open Sylvanite.Comp hiding pure
variable {Leak G G' K St SK α β γ δ ι : Type} {RG : G → Type} {RG' : G' → Type} {M : Model Bytes H}
  {T : Scheme Bytes H Leak} {hard : Stretch → Bytes → Bytes → Bytes}

theorem ev_bind (c : Hushed T.CK T.St T.SK α) (k : α → Hushed T.CK T.St T.SK β) (O l) :
    ev T hard (c >>= k) O l = (ev T hard c O l).bind fun o => ev T hard (k o.1) O o.2 := by
  simp only [ev, sim_bind, eval_bind]
theorem ev_map (c : Hushed T.CK T.St T.SK α) (f : α → β) (O l) :
    ev T hard (f <$> c) O l = (ev T hard c O l).map (Prod.map f id) := by
  simp only [ev, sim_map, eval_map]; rfl

theorem Certain.map {P : β → Prop} {f : α → β} {c} (h : Certain T hard (fun a => P (f a)) c) : Certain T hard P (f <$> c) := by
  intro O l o ho
  rw [ev_map] at ho
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
  exact h O l x hx
theorem Certain.of_bis {P : α → Prop} {c : Hushed T.CK T.St T.SK α} {c' : Hushed T.CK T.St T.SK β}
    (h : Bis (fun a _ => P a) c c') : Certain T hard P c := fun O l o ho => by
  rw [ev, eval_sim] at ho; exact bis_support h _ l o ho

/-- A property of the game's state that its steps keep holds after any program of a layer. -/
theorem Certain.over {g : Game G RG ι} {P : g.σ T.CK T.St T.SK → Prop}
    (keep : ∀ q s, P s → Bis (fun o _ => P o.2) (g.step q s) (g.step q s)) (p : Acts G RG T.CK T.St T.SK α) {s} (h : P s) :
    Certain T hard (P ·.2) (p.sim (Act.over g) s) := by
  refine .of_bis (c' := p.sim (Act.over g) s) ((Bis.sim (fun s t => s = t ∧ P s) ?_ p ⟨rfl, h⟩).mono fun _ _ x => x.2.2)
  rintro (q | c | ⟨_, _⟩) s _ ⟨rfl, h⟩
  · have k : ∀ {c c' : Hon T.CK T.St T.SK (RG q × _)} (_ : Bis (fun o _ => P o.2) c c') (_ : c = c') n,
        Bis (fun a b => a = b ∧ P a.1.2) (c.sim tally n) (c'.sim tally n) := fun x e n => by
      induction x generalizing n with
      | pure y => cases e; exact .pure ⟨rfl, y⟩
      | query q _ ih => cases e; exact .query _ fun r => ih r rfl _
      | sample p _ ih => cases e; exact .sample p fun r => ih r rfl _
    exact ((k (keep q s h) rfl 0).subst _).map (by rintro _ _ ⟨rfl, y⟩; exact ⟨rfl, rfl, y⟩)
  all_goals exact Bis.both _ fun _ => ⟨rfl, rfl, h⟩

theorem Till.of_echo {B B'} {Φ : α → β → Prop} {c c'} (hd : Steady T) (h : Echo Φ c c') : Till T hard B B' Φ (aloud c) c' :=
  fun O l => by rw [ev, hush_aloud]; exact (h.lift T hard hd O l).mono (fun _ _ x => .inr (.inr x)) le_rfl

theorem Till.map {B B' Φ} {f : α → γ} {f' : β → δ} {c c'}
    (h : Till T hard (fun a => B (f a)) (fun a => B' (f' a)) (fun a b => Φ (f a) (f' b)) c c') :
    Till T hard B B' Φ (f <$> c) (f' <$> c') := fun O l => by
  rw [ev_map, ev_map]; exact Lift.map_iff (h O l)

theorem Till.mono {B B' Φ C C'} {Ψ : α → β → Prop} {c c'} (h : Till T hard B B' Φ c c')
    (b : ∀ a, B a → C a) (b' : ∀ a, B' a → C' a) (e : ∀ a b, Φ a b → C a ∨ C' b ∨ Ψ a b) : Till T hard C C' Ψ c c' :=
  fun O l => (h O l).mono (by
    rintro _ _ (x | x | x)
    exacts [.inl (b _ x), .inr (.inl (b' _ x)), (e _ _ x.1).imp_right (.imp_right (⟨·, x.2⟩))]) le_rfl

/-- One layer over two games. -/
theorem Till.over {g : Game G RG ι} {g' : Game G RG δ} {Φ : g.σ T.CK T.St T.SK → g'.σ T.CK T.St T.SK → Prop}
    {B : g.σ T.CK T.St T.SK → Prop} {B' : g'.σ T.CK T.St T.SK → Prop} (keep : ∀ q s, B s → Bis (fun o _ => B o.2) (g.step q s) (g.step q s))
    (keep' : ∀ q s, B' s → Bis (fun o _ => B' o.2) (g'.step q s) (g'.step q s))
    (step : ∀ q s t, Φ s t → Bis (fun o o' => B o.2 ∨ B' o'.2 ∨ o.1 = o'.1 ∧ Φ o.2 o'.2) (g.step q s) (g'.step q t))
    (p : Acts G RG T.CK T.St T.SK α) {s t} (h : Φ s t) :
    Till T hard (B ·.2) (B' ·.2) (fun o o' => o.1 = o'.1 ∧ Φ o.2 o'.2) (p.sim (Act.over g) s) (p.sim (Act.over g') t) := by
  intro O l
  induction p generalizing s t l with
  | pure a => exact Lift.pure (.inr (.inr ⟨⟨rfl, h⟩, rfl⟩))
  | sample p k ih => exact Lift.bind_same _ fun x _ => ih x h l
  | query a k ih =>
    rw [sim_query, sim_query, ev_bind, ev_bind]
    have first : Bis (fun o o' => B o.2 ∨ B' o'.2 ∨ o.1 = o'.1 ∧ Φ o.2 o'.2) (Act.over g a s) (Act.over g' a t) := by
      rcases a with q | c | ⟨_, _⟩
      · have k : ∀ {ε ε'} {Ψ : ε → ε' → Prop} {c : Hon T.CK T.St T.SK ε} {c'} (_ : Bis Ψ c c') n,
            Bis (fun a b => Ψ a.1 b.1 ∧ a.2 = b.2) (c.sim tally n) (c'.sim tally n) := fun x n => by
          induction x generalizing n with
          | pure y => exact .pure ⟨y, rfl⟩
          | query q _ ih => exact .query _ fun r => ih r _
          | sample p _ ih => exact .sample p fun r => ih r _
        exact ((k (step q s t h) 0).subst _).map fun _ _ y => y.1.imp_right (.imp_right fun z => ⟨Prod.ext z.1 y.2, z.2⟩)
      all_goals exact Bis.both _ fun _ => .inr (.inr ⟨rfl, h⟩)
    have := bis_lift first (fun q s => (hush T hard q s).eval O) l
    rw [← eval_sim, ← eval_sim] at this
    rw [← add_zero (0 : ℝ≥0∞)]
    refine Lift.bind this fun u _ v _ z => ?_
    obtain ⟨⟨a, s⟩, l⟩ := u
    obtain ⟨⟨a', t⟩, l'⟩ := v
    obtain ⟨x | x | ⟨e, x⟩, e'⟩ := z
    · exact Lift.of_forall fun o ho _ _ => .inl (Certain.over keep _ x O _ o ho)
    · exact Lift.of_forall fun _ _ o ho => .inr (.inl (Certain.over keep' _ x O _ o ho))
    · cases e; cases e'; exact ih a x l

theorem play_full (F : Front G RG G' RG') (g : Game G RG (α × F.ω)) (A : Adv M Leak G' RG' α) :
    (⟨(g.through F).σ, (g.through F).init, (g.through F).step, (g.through F).tick, fun a s => g.judge (a, s.1) s.2⟩ :
      Game G' RG' α).play T hard A = g.play T hard (F.full A) := by
  simp only [Game.play, Game.through, Front.full, sim_map, hon, subst_map, bind_map_left, Functor.map_map]
  congr 1
  refine bind_congr fun ⟨s, l⟩ => ?_
  dsimp only
  refine (congrArg _ (sim_layer _ _ _ (fun w (s : _ × List Leak) => ((w, s.1), s.2)) ?_ A F.init (s, l))).trans
    (Functor.map_map ..)
  rintro (q | q | q) w s
  · simp only [sim_map, sim_ask, Functor.map_map]
  · simp only [sim_subst, sim_ask, sim_sim, subst_sim, subst_map, Functor.map_map]
  · simp only [sim_map, sim_ask, map_pure]

/-! ### Two layers over the raid -/

/-- The same calls, but for the order of two draws, the second key of an enrolment, and the keys that a look expects. -/
inductive Alike (Φ : α → β → Prop) : Acts Loud Loud.Ans K St SK α → Acts Loud Loud.Ans K St SK β → Prop
  | pure {a b} : Φ a b → Alike Φ (.pure a) (.pure b)
  | sample {ι : Type} (p : PMF ι) {k k'} : (∀ r ∈ p.support, Alike Φ (k r) (k' r)) → Alike Φ (.sample p k) (.sample p k')
  | query (c) {k k'} : (∀ r, c.fit r → Alike Φ (k r) (k' r)) → Alike Φ (.query c k) (.query c k')
  | swap {k k' : Bytes → Bytes → _} : (∀ x y, x.length = 32 → y.length = 32 → Alike Φ (k x y) (k' y x)) →
      Alike Φ (.query (.own (.rand 32)) fun x => .query (.own (.rand 32)) (k x))
        (.query (.own (.rand 32)) fun x => .query (.own (.rand 32)) (k' x))
  | enrol (c a) {x y k k'} : y.length = x.length → (∀ r, Alike Φ (k r) (k' r)) →
      Alike Φ (.query (.game (.call (.enrol c a x x))) k) (.query (.game (.call (.enrol c a x y))) k')
  | look (x y) {k k'} : Alike Φ (k (x, 0)) (k' (y, 0)) →
      Alike Φ (.query (.game (.look (some x))) k) (.query (.game (.look (some y))) k')
  | stop {k k'} : Alike Φ (.query (.game (.look none)) k) (.query (.game (.look none)) k')

namespace Alike
variable {Φ : α → β → Prop} {Ψ : γ → δ → Prop} {c : Acts Loud Loud.Ans K St SK α} {c' : Acts Loud Loud.Ans K St SK β}
theorem bind (h : Alike Φ c c') {f f'} (hf : ∀ a b, Φ a b → Alike Ψ (f a) (f' b)) : Alike Ψ (c >>= f) (c' >>= f') := by
  induction h with
  | pure h => exact hf _ _ h
  | sample p _ ih => exact .sample p ih
  | query q _ ih => exact .query q ih
  | swap _ ih => exact .swap (k := fun _ _ => _ >>= f) (k' := fun _ _ => _ >>= f') ih
  | enrol c a e _ ih => exact .enrol c a e ih
  | look x y _ ih => exact .look x y ih
  | stop => exact .stop
theorem map (h : Alike Φ c c') {f : α → γ} {f' : β → δ} (hf : ∀ a b, Φ a b → Ψ (f a) (f' b)) :
    Alike Ψ (f <$> c) (f' <$> c') := h.bind fun a b e => .pure (hf a b e)
theorem mono {Φ' : α → β → Prop} (h : Alike Φ c c') (e : ∀ a b, Φ a b → Φ' a b) : Alike Φ' c c' := by
  simpa using h.map (Ψ := Φ') (f := id) (f' := id) e
theorem self {P : α → Prop} {w n} (h : SP w Act.fit P c n) : Alike (fun a b => a = b ∧ P a) c c := by
  induction c generalizing n with
  | pure a => exact .pure ⟨rfl, h⟩
  | query q k ih => exact .query q fun r e => ih r (h.2 r e)
  | sample p k ih => exact .sample p fun r e => ih r (h r e)
end Alike

variable [Raid.Channel] (shape : Bytes → Option Shape) (rates : Rate × Rate)
  (win : ∀ {K St SK}, ι × Bool → Raid.Site K St SK → Prop)

noncomputable def calmStep (b : Bool) : ∀ q : Loud, Bool × Raid.Site K St SK → Hon K St SK (q.Ans × Bool × Raid.Site K St SK)
  | .call q, s => if s.1 then pure (mute q, s) else Prod.map id (s.1, ·) <$> Raid.Site.step shape rates b q s.2
  | .look x, s => pure (x.getD zeros, s.1 || x.isNone, s.2)
  | .keep c a x, s => if s.1 then pure (.error .malformed, s) else (fun o => (o.1, o.1.isOk && x.isNone, o.2)) <$>
      Raid.Site.step shape rates b (.enrol c a (pad (x.getD zeros)) (pad (x.getD zeros))) s.2

/-- The raid behind `quiet`; the verdict reads whether a forgery has stopped it. -/
noncomputable def calm (b : Bool) : Game Loud Loud.Ans ι where
  σ K St SK := Bool × Raid.Site K St SK
  init := pure (false, {})
  step := calmStep shape rates b
  tick _ s := s
  judge a s := (Raid.raid shape rates b @win).judge (a, s.1) s.2

theorem calm_step {ε} (w : ∀ {K St SK}, ε → Raid.Site K St SK → Prop) (b q) (s : Bool × Raid.Site K St SK) :
    ((Raid.raid shape rates b @w).still.through quiet).step q s = calmStep shape rates b q s := by
  obtain ⟨_ | _, t⟩ := s <;> rcases q with q | y | ⟨c, a, y⟩ <;> first | rfl | skip
  all_goals
    simp only [Game.through, quiet, calmStep, Bool.false_eq_true, if_false]
    erw [sim_map, sim_ask, Functor.map_map]
    rfl

theorem calm_frozen (b q) (s : Bool × Raid.Site K St SK) (h : s.1 = true) :
    Bis (fun o _ => o.2.1 = true) ((calm shape rates @win b).step q s) ((calm shape rates @win b).step q s) := by
  obtain ⟨_, t⟩ := s; cases h
  rcases q with q | y | ⟨c, a, y⟩ <;> exact .pure rfl

theorem calm_enrol (b c a) {x y : Bytes} (e : y.length = x.length) (s : Bool × Raid.Site K St SK) :
    calmStep shape rates b (.call (.enrol c a x y)) s =
      calmStep shape rates false (.call (.enrol c a (if b then y else x) (if b then y else x))) s := by
  cases b <;> simp only [calmStep, Raid.Site.step, e, if_true, if_false, Bool.false_eq_true, mute]

theorem Alike.till {Φ : α → β → Prop} {c : Acts Loud Loud.Ans T.CK T.St T.SK α} {c'} (h : Alike Φ c c') (s O l) :
    Lift (fun o o' => (o.1.2.1 = true ∧ o'.1.2.1 = true) ∨ Φ o.1.1 o'.1.1 ∧ o.1.2 = o'.1.2 ∧ o.2 = o'.2) 0
      (ev T hard (c.sim (Act.over (calm shape rates @win false)) s) O l)
      (ev T hard (c'.sim (Act.over (calm shape rates @win false)) s) O l) := by
  induction h generalizing s l with
  | pure h => exact Lift.pure (.inr ⟨h, rfl, rfl⟩)
  | sample p _ ih => exact Lift.bind_same _ fun x e => ih x e _ _
  | query q _ ih =>
    rw [sim_query, sim_query, ev_bind, ev_bind]
    refine Lift.bind_same _ fun o e => ih _ ?_ _ _
    rcases q with q | c | ⟨_, _⟩
    · trivial
    · erw [ev_map, PMF.mem_support_map_iff] at e
      obtain ⟨x, e, rfl⟩ := e
      erw [ev, sim_ask] at e
      exact world_fit T hard O c l x e
    · trivial
  | @swap k k' _ ih =>
    have r {ε} (k : Bytes → Acts Loud Loud.Ans T.CK T.St T.SK ε) (s l) :
        ev T hard ((Comp.query (Act.own (.rand 32)) k).sim (Act.over (calm shape rates @win false)) s) O l =
          (bytes 32).bind fun x => ev T hard ((k x).sim (Act.over (calm shape rates @win false)) s) O l := by
      rw [sim_query, ev_bind]
      erw [ev_map, ev, sim_ask]
      simp only [hush, world, eval_map, eval_coin, PMF.bind_map, PMF.map_comp]; rfl
    simp only [r]
    rw [PMF.bind_comm]
    exact Lift.bind_same _ fun y e => Lift.bind_same _ fun x e' => ih x y (length_bytes e') (length_bytes e) _ _
  | @enrol c a x y _ _ e _ ih =>
    have : Act.over (calm shape rates @win false) (.game (.call (.enrol c a x y))) s =
        Act.over (calm shape rates @win false) (.game (.call (.enrol c a x x))) s := by
      have := calm_enrol shape rates false c a e s
      simp only [Act.over]
      exact congrArg (fun p => (fun o : (Except Err Bytes × Bool × Raid.Site ..) × ℕ => ((o.1.1, o.2), o.1.2)) <$>
        aloud (Comp.sim tally p 0)) this
    rw [sim_query, sim_query, ev_bind, ev_bind, this]
    exact Lift.bind_same _ fun o _ => ih _ _ _
  | look x y _ ih =>
    have := ih s l
    obtain ⟨_ | _, t⟩ := s <;> exact this
  | @stop k k' =>
    exact Lift.of_forall fun o ho o' ho' => .inl
      ⟨Certain.over (g := calm shape rates @win false) (P := fun s : Bool × _ => s.1 = true) (calm_frozen shape rates @win false) (k (zeros, 0)) (s := (true, s.2)) rfl O l o
        (by obtain ⟨_ | _, t⟩ := s <;> exact ho),
      Certain.over (g := calm shape rates @win false) (P := fun s : Bool × _ => s.1 = true) (calm_frozen shape rates @win false) (k' (zeros, 0)) (s := (true, s.2)) rfl O l o'
        (by obtain ⟨_ | _, t⟩ := s <;> exact ho')⟩

omit [Raid.Channel] in
theorem quietly_bounds {A : Adv M Leak _ _ ι} {b} (hb : Loud.weights.Bounds A b) : Raid.Op.weights.Bounds (quiet.full A) b := by
  have h : Raid.Op.weights.Bounds (Prod.fst <$> quiet.full A) b := quiet_bounds hb
  exact ⟨cost_unmap h.hash, cost_unmap h.keys, cost_unmap h.thefts, cost_unmap h.own, cost_unmap h.calls, h.pos⟩

theorem calm_play (b) (A : Adv M Leak Loud Loud.Ans ι) :
    (calm shape rates @win b).still.play T hard A = (Raid.raid shape rates b @win).still.play T hard (quiet.full A) := by
  refine Eq.trans (congrArg (Game.play T hard · A) ?_) (play_full quiet (Raid.raid shape rates b @win).still A)
  simp only [calm, Game.still]
  congr 1
  funext K St SK q s
  exact (calm_step shape rates @win b q s).symm

end Sylvanite.Pw
