import Sylvanite.Spec.Math.Passwords.Sealed.Defs
import Sylvanite.Proof.Math.Passwords.Sealed.Alike
/-! Veils: other names of keys; what every step of the layers keeps; the world that shows the keys. -/
open ENNReal
namespace Sylvanite.Pw.Yard
open Final Final.Model Harden Web
open Sylvanite.Comp hiding pure
variable {K St SK α β γ ι ι' : Type}

namespace Veil
variable (v : Veil)
def swap : Veil := { v with pairs := v.pairs.map Prod.swap }
def Sized : Prop := ∀ e ∈ v.pairs, e.1.length = 32 ∧ e.2.length = 32
def Known (k : Bytes) : Prop := (k ∈ v.plain ∧ k.length ≤ 32) ∨ k ∈ v.pairs.map Prod.fst ∨ k.length < 32
def Grows (v' : Veil) : Prop := v.pairs <+: v'.pairs ∧ v.plain ⊆ v'.plain

theorem both_swap : v.swap.both.Perm v.both := by
  simp only [both, swap, List.flatMap_map]
  exact List.Perm.flatMap_left _ fun _ _ => .swap ..
theorem whole_swap : v.swap.Whole ↔ v.Whole :=
  and_congr v.both_swap.nodup_iff (forall₂_congr fun _ _ => not_congr v.both_swap.mem_iff)
theorem mem_both {k} : k ∈ v.both ↔ ∃ e ∈ v.pairs, k = e.1 ∨ k = e.2 := by simp [both]

variable {v} {v' : Veil} {k : Bytes}
theorem Grows.refl : v.Grows v := ⟨List.prefix_rfl, fun _ => id⟩
theorem Grows.whole (g : v.Grows v') (h : v'.Whole) : v.Whole := by
  obtain ⟨⟨l, e⟩, s⟩ := g
  have : v'.both = v.both ++ l.flatMap fun e => [e.1, e.2] := by rw [both, ← e, List.flatMap_append]; rfl
  exact ⟨(this ▸ h.1).of_append_left, fun k c x => h.2 k (s c) (this ▸ List.mem_append_left _ x)⟩
theorem Known.grows (h : v.Known k) (g : v.Grows v') : v'.Known k :=
  h.imp (.imp_left (g.2 ·)) (.imp_left ((g.1.map _).subset ·))

theorem other_of (h : k ∉ v.pairs.map Prod.fst) : v.other k = k := by
  rw [other, List.lookup_eq_none_iff.2 fun p c => by simpa using fun e : k = p.1 => h (e ▸ List.mem_map_of_mem c)]; rfl
theorem other_plain (w : v.Whole) (h : k ∈ v.plain) : v.other k = k := other_of fun c => by
  obtain ⟨e, x, rfl⟩ := List.mem_map.1 c; exact w.2 _ h (v.mem_both.2 ⟨e, x, .inl rfl⟩)
theorem other_mem (h : k ∈ v.pairs.map Prod.fst) : (k, v.other k) ∈ v.pairs := by
  rcases e : v.pairs.lookup k with _ | x
  · obtain ⟨p, c, rfl⟩ := List.mem_map.1 h; simpa using List.lookup_eq_none_iff.1 e p c
  · rw [other, e]; obtain ⟨_, _, z, -⟩ := List.lookup_eq_some_iff.1 e; simp [z]
theorem other_length (s : v.Sized) (k) : (v.other k).length = k.length := by
  by_cases h : k ∈ v.pairs.map Prod.fst
  exacts [(s _ (other_mem h)).2.trans (s _ (other_mem h)).1.symm, by rw [other_of h]]
theorem other_pair (w : v.Whole) {x} (h : (k, x) ∈ v.pairs) : v.other k = x := by
  have n : (v.pairs.map Prod.fst).Nodup := w.1.sublist (by
    unfold both; induction v.pairs with
    | nil => exact .slnil
    | cons a l ih => exact .cons_cons _ (.cons _ ih))
  exact congrArg Prod.snd (List.inj_on_of_nodup_map n (other_mem (List.mem_map_of_mem h)) h rfl)
theorem Known.le (h : v.Known k) (s : v.Sized) : k.length ≤ 32 := by
  rcases h with h | h | h
  exacts [h.2, (s _ (other_mem h)).1.le, h.le]
theorem Known.back (h : v.Known k) (s : v.Sized) (w : v.Whole) : v.swap.other (v.other k) = k := by
  rcases h with h | h | h
  · rw [other_plain w h.1]; exact other_plain (v.whole_swap.2 w) h.1
  · exact other_pair (v.whole_swap.2 w) (List.mem_map.2 ⟨_, other_mem h, rfl⟩)
  · rw [other_of (v := v) fun c => h.ne (s _ (other_mem c)).1]
    refine other_of fun c => ?_
    obtain ⟨e, x, rfl⟩ := List.mem_map.1 c
    obtain ⟨e', y, rfl⟩ := List.mem_map.1 (show e ∈ v.pairs.map Prod.swap from x)
    exact h.ne (s e' y).2
theorem Known.same (h : v.Known k) (g : v.Grows v') (s : v'.Sized) (w : v'.Whole) : v'.other k = v.other k := by
  rcases h with h | h | h
  · rw [other_plain w (g.2 h.1), other_plain (g.whole w) h.1]
  · exact other_pair w (g.1.subset (other_mem h))
  · have n : k ∉ v'.pairs.map Prod.fst := fun c => h.ne (s _ (other_mem c)).1
    rw [other_of n, other_of fun c => n ((g.1.map _).subset c)]
end Veil

/-! ### Programs of the layer -/

theorem steer_bind (b g) (p : Acts Loud Loud.Ans K St SK α) (k : α → Acts Loud Loud.Ans K St SK β) :
    steer b g (p >>= k) = steer b g p >>= fun a => steer b g (k a) := by cases b; exacts [rfl, subst_bind ..]
theorem steer_map (b g) (p : Acts Loud Loud.Ans K St SK α) (f : α → β) : steer b g (f <$> p) = f <$> steer b g p := by
  cases b; exacts [rfl, subst_map ..]
theorem steer_false (g) (p : Acts Loud Loud.Ans K St SK α) : steer false g p = p := rfl
theorem steer_pure (b g) (a : α) : steer b g (pure a : Acts Loud Loud.Ans K St SK α) = pure a := by cases b <;> rfl
theorem steer_own (b g) (p : Hon K St SK α) : steer b g (Acts.own p) = Acts.own p := by
  cases b; · rfl
  induction p with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query _) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

def Loud.even : Loud → Prop | .call (.enrol _ _ k k') => k = k' | _ => True

/-- Every enrolment names one key twice. -/
inductive Evenly : Acts Loud Loud.Ans K St SK α → Prop
  | pure (a) : Evenly (.pure a)
  | sample {ι : Type} (p : PMF ι) {k} : (∀ r, Evenly (k r)) → Evenly (.sample p k)
  | query (c) {k} : (∀ q, c = .game q → Loud.even q) → (∀ r, Evenly (k r)) → Evenly (.query c k)

namespace Evenly
theorem bind {p : Acts Loud Loud.Ans K St SK α} {k : α → Acts Loud Loud.Ans K St SK β} (h : Evenly p) (f : ∀ a, Evenly (k a)) :
    Evenly (p >>= k) := by
  induction h with
  | pure a => exact f a
  | sample p _ ih => exact .sample p ih
  | query c e _ ih => exact .query c e ih
theorem map {p : Acts Loud Loud.Ans K St SK α} {f : α → β} (h : Evenly p) : Evenly (f <$> p) := h.bind fun _ => .pure _
theorem own (p : Hon K St SK α) : Evenly (Acts.own p) := by
  induction p with
  | pure a => exact .pure _
  | query q k ih => exact .query _ nofun ih
  | sample p k ih => exact .sample p ih
theorem game {q} (h : Loud.even q) : Evenly (Acts.game q : Acts Loud Loud.Ans K St SK _) :=
  .query _ (by rintro _ ⟨⟩; exact h) fun _ => .pure _
theorem again (a b) : Evenly (Acts.again a b : Acts Loud Loud.Ans K St SK _) := .query _ nofun fun _ => .pure _
end Evenly

structure Ew (p : Way K St SK α) : Prop where
  run : ∀ s, Evenly (p.run s)

theorem tw_bind (p : Way K St SK α) (k : α → Way K St SK β) (s) : (p >>= k).run s = p.run s >>= fun o =>
    match o.1 with | .ok a => (k a).run o.2 | .error e => pure (.error e, o.2) := by
  show (p.run >>= _) s = _
  show p.run s >>= _ = _
  congr 1; funext ⟨r, _⟩; cases r <;> rfl
theorem tw_lift (p : Way K St SK α) (s) : (ExceptT.lift p.run : Way K St SK _).run s = (fun o => (.ok o.1, o.2)) <$> p.run s := by
  show p.run s >>= _ = _
  rw [map_eq_pure_bind]

namespace Ew
theorem pure (a : α) : Ew (pure a : Way K St SK α) := ⟨fun _ => .pure _⟩
theorem throw (e) : Ew (throw e : Way K St SK α) := ⟨fun _ => .pure _⟩
theorem mk' (r : Except Why α) : Ew (ExceptT.mk (Pure.pure r) : Way K St SK α) := ⟨fun _ => .pure _⟩
theorem bind {p : Way K St SK α} {k : α → Way K St SK β} (h : Ew p) (f : ∀ a, Ew (k a)) : Ew (p >>= k) := ⟨fun s => by
  rw [tw_bind]; exact (h.run s).bind fun ⟨r, s⟩ => by cases r; exacts [.pure _, (f _).run s]⟩
theorem map {p : Way K St SK α} {f : α → β} (h : Ew p) : Ew (f <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ => pure _
theorem lift {p : Way K St SK α} (h : Ew p) : Ew (ExceptT.lift p.run : Way K St SK _) := ⟨fun s => by
  rw [tw_lift]; exact (h.run s).map⟩
theorem own (p : Web.Act K St SK α) : Ew (Way.own p) := ⟨fun _ => (Evenly.own _).map⟩
theorem ask {q} (h : Loud.even q) : Ew (Way.ask q : Way K St SK _) := ⟨fun _ => (Evenly.game h).map⟩
theorem luck : Ew (Way.luck : Way K St SK _) := ⟨fun _ => .pure _⟩
theorem get : Ew (get : Way K St SK _) := ⟨fun _ => .pure _⟩
theorem set (s : Desk × Ways K St) : Ew (MonadStateOf.set s : Way K St SK _) := ⟨fun _ => .pure _⟩
theorem modify (f) : Ew (modify f : Way K St SK _) := ⟨fun _ => .pure _⟩
theorem opens {q h} (e : Loud.even q) : Ew (Way.opens q h : Way K St SK _) :=
  (ask e).bind fun _ => Ew.bind ⟨fun _ => .pure _⟩ fun _ => (mk' _).map
theorem lucks (l : List Unit) : Ew (l.mapM fun _ => Way.luck : Way K St SK _) := by
  induction l with
  | nil => exact pure _
  | cons _ _ ih => rw [List.mapM_cons]; exact luck.bind fun _ => ih.bind fun _ => pure _
theorem discard {p : Way K St SK α} (h : Ew p) : Ew (discard p) := h.map
end Ew

variable [Raid.Channel] (shape : Bytes → Option Shape) (tenant : Bytes)

theorem even_step (q) (w : Ways K St) : Evenly (w.step (SK := SK) shape tenant q) := by
  have ⟨cl, sw, sl, st, mv, ag, sz⟩ : (∀ a n r, Ew (Way.closed a n r : Way K St SK _)) ∧ (∀ a c n, Ew (Way.swap a c n : Way K St SK _)) ∧
      (∀ c n, Ew (Way.still c n : Way K St SK _)) ∧ (∀ c W a pw k, Ew (Way.set shape c W a pw k : Way K St SK _)) ∧
      (∀ c W a k m, Ew (Way.move shape c W a k m : Way K St SK _)) ∧
      (∀ c W a pw y k r n m, Ew (Way.against shape c W a pw y k r n m : Way K St SK _)) ∧ ∀ l, Ew (Ways.sized l : Way K St SK _) := by
    unfold Way.closed Way.swap Way.still Way.set Way.move Way.against Ways.sized
    refine ⟨?_, ?_, ?_, fun _ _ _ _ k => k.casesOn ?_ ?_, ?_, ?_, ?_⟩
    all_goals
      intros; try dsimp only [Option.elim_none, Option.elim_some]
      repeat' first
        | with_reducible first
          | refine Ew.bind ?_ fun _ => ?_ | refine Ew.map ?_ | refine Ew.discard ?_ | refine Ew.lift ?_ | exact Ew.pure _
          | exact Ew.throw _ | exact Ew.mk' _ | exact Ew.own _ | exact Ew.luck | exact Ew.get | exact Ew.set _ | exact Ew.modify _
          | exact Ew.lucks _
        | ((with_reducible refine Ew.opens ?_); first | trivial | rfl) | ((with_reducible refine Ew.ask ?_); trivial) | split
  have ⟨te, ro, rr, door⟩ : (∀ c W a pw n, Ew (Way.test shape c W a pw n : Way K St SK _)) ∧
      (∀ e r c, Ew (Way.resumeOwn e r c : Way K St SK _)) ∧ (∀ e r a c, Ew (Way.resumeRaid e r a c : Way K St SK _)) ∧
      ∀ l (p : Way K St SK (Way.Next St)), Ew p → Ew (Ways.sized l >>= fun _ => Way.own ready >>= fun _ => p) := by
    unfold Way.test Way.resumeOwn Way.resumeRaid
    refine ⟨?_, ?_, ?_, fun _ _ h => (sz _).bind fun _ => (Ew.own _).bind fun _ => h⟩
    all_goals
      intros; try dsimp only
      repeat' first
        | with_reducible first
          | refine Ew.bind ?_ fun _ => ?_ | refine Ew.map ?_ | refine Ew.discard ?_ | refine Ew.lift ?_ | exact Ew.pure _
          | exact Ew.throw _ | exact Ew.mk' _ | exact Ew.own _ | exact Ew.luck | exact Ew.get | exact Ew.set _ | exact Ew.modify _
          | exact Ew.lucks _
        | ((with_reducible refine Ew.opens ?_); first | trivial | rfl) | ((with_reducible refine Ew.ask ?_); trivial) | split
      all_goals first | exact ag .. | exact sl .. | exact sw .. | exact cl ..
  have start (w : Ways K St) (c d p) (h : ∀ c W, Ew (p c W)) : Evenly (w.start (SK := SK) tenant c d p) :=
    (Evenly.own _).bind fun r => by cases r; exacts [.pure _, ((h _ _).run _).map]
  have g (q : Raid.Op) (h : Loud.even (.call q)) : Evenly (Ways.game q : Acts Loud Loud.Ans K St SK _) := (Evenly.game h).map
  cases q <;> dsimp only [Ways.step]
  case key => exact (g _ (by trivial)).bind fun r => by cases r; exacts [.pure _, (Evenly.again ..).map]
  case load => exact (g _ (by trivial)).bind fun r => (Evenly.again ..).map
  case corrupt | send => exact (g _ (by trivial)).map
  case draw => split; exacts [(g _ (by trivial)).map, .pure _]
  case enrol | check | change =>
    split; · exact .pure _
    refine start _ _ _ _ fun c W => door _ _ ?_
    first | exact te .. | (split <;> [refine (Ew.throw _).bind fun _ => ?_; skip] <;> split <;> first | exact .throw _ | exact st ..)
  case renew c d i =>
    rcases w.renewals[i]?.join with _ | n; · exact .pure _
    dsimp only [Option.elim_some]
    refine start _ _ _ _ fun c W => (Ew.own _).bind fun _ => ?_
    cases n.2.2.2; exacts [st .., mv ..]
  case answer d j src clash =>
    cases w.jobs[j]?.join; · exact .pure _
    dsimp only [Option.elim_some]
    refine iteInduction (motive := Evenly) (fun _ => .pure _) fun _ => ?_
    unfold Ways.answer
    extract_lets rest
    have r (y z) {γ} {f : Out → γ} : Evenly (Prod.map f id <$> rest y z) :=
      Evenly.map (Evenly.map (Ew.run (by split; exacts [ro .., rr ..]) _))
    split
    · exact (g _ (by trivial)).bind fun o => by split <;> exact r ..
    · exact (g _ (by trivial)).bind fun o => r ..
    · split; exacts [(g _ (by trivial)).bind fun o => r .., r ..]
    all_goals exact r ..
  case steal => split; exacts [(g _ (by trivial)).map, .pure _]
  case plant | restore => exact .pure _

variable (rates : Rate × Rate)

noncomputable def onCalm (b : Bool) : ∀ a : Act Loud K St SK, Bool × Raid.Site K St SK →
    Hushed K St SK (a.Ans Loud.Ans × Bool × Raid.Site K St SK)
  | .game q, s => (fun o => ((o.1.1, o.2), o.1.2)) <$> aloud ((calmStep shape rates b q s).sim tally 0)
  | .own c, s => (·, s) <$> Comp.ask (R := SumR Call.Ans fun _ => Option K) (.inl c)
  | .again pk kref, s => (·, s) <$> Comp.ask (R := SumR Call.Ans fun _ => Option K) (.inr (pk, kref))

noncomputable def calmFlat (C : Cast Loud Loud.Ans Op Op.Ans) (b : Bool) : Flat Op Op.Ans K St SK :=
  ⟨C.ω K St SK × Bool × Raid.Site K St SK, (C.init, false, {}),
    fun q s => (fun o => (o.1.1, o.1.2, o.2)) <$> (C.step q s.1).sim (onCalm shape rates b) s.2⟩

theorem over_calm (win : ∀ {K St SK}, ι × Bool → Raid.Site K St SK → Prop) (b) :
    Act.over (K := K) (St := St) (SK := SK) (calm shape rates @win b) = onCalm shape rates b := by
  funext a s; cases a <;> rfl
theorem flat_calm (win : ∀ {K St SK}, ι × Bool → Raid.Site K St SK → Prop) (C b) :
    Cast.flat (K := K) (St := St) (SK := SK) C (calm shape rates @win b) (false, {}) = calmFlat shape rates C b := by
  unfold Cast.flat calmFlat; rw [over_calm]; rfl

variable {shape rates}

omit [Raid.Channel] in
theorem Evenly.sim {Q σ} {R : Q → Type} {h h' : ∀ a : Act Loud K St SK, σ → Comp Q R (a.Ans Loud.Ans × σ)} {b g}
    (e : ∀ c s, (∀ q, c = .game q → Loud.even q) → (steer b g (Comp.ask c)).sim h s = h' c s)
    {p : Acts Loud Loud.Ans K St SK α} (x : Evenly p) (s) : (steer b g p).sim h s = p.sim h' s := by
  induction x generalizing s with
  | pure a => cases b <;> rfl
  | sample p _ ih => cases b <;> exact congrArg (Comp.sample p) (funext fun r => ih r s)
  | @query c k y _ ih =>
    rw [show Comp.query c k = Comp.ask c >>= k from rfl, steer_bind, sim_bind, sim_bind, e c s y, sim_ask]
    exact bind_congr fun o => ih _ _

theorem calm_even (q) (e : Loud.even q) (s : Bool × Raid.Site K St SK) :
    calmStep shape rates true q s = calmStep shape rates false q s := by
  rcases q with q | _ | _
  · cases q
    case enrol => cases e; exact calm_enrol shape rates true _ _ rfl s
    all_goals simp only [calmStep, Raid.Site.step]
  · rfl
  · simp only [calmStep, Raid.Site.step, ite_self]

theorem Evenly.over {p : Acts Loud Loud.Ans K St SK α} (h : Evenly p) (b g s) :
    (steer b g p).sim (onCalm shape rates true) s = p.sim (onCalm shape rates false) s := by
  refine h.sim (fun c s e => ?_) s
  have off : (Comp.ask c).sim (onCalm shape rates true) s = onCalm shape rates false c s := by
    rw [sim_ask]
    rcases c with q | _ | _
    exacts [by simp only [onCalm, calm_even q (e q rfl)], rfl, rfl]
  cases b; · exact off
  rcases c with (q | _ | _) | _ | _
  · cases q
    case enrol c a x y =>
      cases e _ rfl
      refine (sim_ask (onCalm shape rates true) (.game (.call (.enrol c a (if (g x).length = x.length then g x else x) x))) s).trans ?_
      exact congrArg (fun p => (fun o : (Except Err Bytes × Bool × Raid.Site ..) × ℕ => ((o.1.1, o.2), o.1.2)) <$>
        aloud (Comp.sim tally p 0)) (calm_enrol shape rates true c a (by split <;> simp [*]) s)
    all_goals exact off
  all_goals exact off

variable (tested : Bytes → Bool)

theorem true_step (q x s) :
    (Ways.veiled (K := K) (St := St) (SK := SK) shape tenant tested true true q x).sim (onCalm shape rates true) s =
      (Ways.veiled shape tenant tested true false q x).sim (onCalm shape rates false) s := by
  have e {α} (p : Acts Loud Loud.Ans K St SK α) (h : Evenly p) (b g s) := h.over (shape := shape) (rates := rates) b g s
  generalize onCalm (K := K) (St := St) (SK := SK) shape rates true = h, onCalm (K := K) (St := St) (SK := SK) shape rates false = h' at e
  have e₀ {α} (p : Acts Loud Loud.Ans K St SK α) (x : Evenly p) (s) : p.sim h s = p.sim h' s := by
    rw [← e p x false id s, steer_false]
  have e₁ (q w g s) := e _ (even_step (K := K) (St := St) (SK := SK) shape tenant q w) true g s
  have e₂ (q w s) := e₀ _ (even_step (K := K) (St := St) (SK := SK) shape tenant q w) s
  obtain ⟨w, v⟩ := x
  cases q
  case enrol => simp only [Ways.veiled, sim_bind, e₀ _ (.own _), e₁, steer_false, pure_def, sim_pure]
  all_goals simp only [Ways.veiled, sim_map, e₁, e₂, steer_false]

/-- The veil only grows. -/
theorem veiled_grows (r t q) (x : Ways K St × Veil) : Bis (fun o _ => x.2.Grows o.2.2)
    (Ways.veiled (SK := SK) shape tenant tested r t q x) (Ways.veiled shape tenant tested r t q x) := by
  obtain ⟨w, v⟩ := x
  cases q
  case enrol =>
    refine (Bis.refl _).bind fun _ _ e => e ▸ (Bis.refl _).bind fun ⟨_, _⟩ _ e => e ▸ .pure ?_
    dsimp only; split
    exacts [⟨List.prefix_append .., fun _ => id⟩, ⟨List.prefix_rfl, List.subset_append_right ..⟩]
  case renew | answer => exact Bis.both _ fun _ => ⟨List.prefix_rfl, List.subset_append_right ..⟩
  all_goals exact Bis.both _ fun _ => .refl

variable {Leak G : Type} {RG : G → Type} {M : Model Bytes H} {T : Scheme Bytes H Leak} {hard}

theorem certain_over {P : α → Prop} {p : Acts G RG T.CK T.St T.SK α} (h : Bis (fun a _ => P a) p p) (g : Game G RG ι) (s) :
    Certain T hard (P ·.1) (p.sim (Act.over g) s) :=
  .of_bis (c' := p.sim (Act.over g) s) (by
    generalize e : p = p' at h ⊢
    have : ∀ {p p' : Acts G RG T.CK T.St T.SK α}, Bis (fun a _ => P a) p p' → ∀ s,
        Bis (fun a _ => P a.1) (p.sim (Act.over g) s) (p'.sim (Act.over g) s) := fun h s => by
      induction h generalizing s with
      | pure y => exact .pure y
      | query q _ ih => exact (Bis.refl _).bind fun a _ e => e ▸ ih _ _
      | sample p _ ih => exact .sample p fun r => ih r _
    exact this h s)

theorem true_pr (win : ∀ {K St SK}, ι × Bool → Raid.Site K St SK → Prop) (win' : ∀ {K St SK}, ι' × Bool → Raid.Site K St SK → Prop)
    (A : Adv M Leak Op Op.Ans α) (E : α → (Ways T.CK T.St × Veil) × Bool × Raid.Site T.CK T.St T.SK → Prop) :
    ((veiling shape tenant tested true false).flat (calm shape rates @win false) (false, {})).pr T hard A E =
      ((veiling shape tenant tested true true).flat (calm shape rates @win' true) (false, {})).pr T hard A E := by
  have e : calmFlat (K := T.CK) (St := T.St) (SK := T.SK) shape rates (veiling shape tenant tested true false) false =
      calmFlat shape rates (veiling shape tenant tested true true) true := by
    exact congrArg (Flat.mk _ _) (funext fun q => funext fun s =>
      congrArg (Functor.map _) (true_step tenant tested q s.1 s.2).symm)
  have k {F F' : Flat Op Op.Ans T.CK T.St T.SK} (h : F = F') {E E'} (x : HEq E E') : F.pr T hard A E = F'.pr T hard A E' := by
    subst h; cases x; rfl
  exact k ((flat_calm shape rates @win _ _).trans (e.trans (flat_calm shape rates @win' _ _).symm)) .rfl

end Sylvanite.Pw.Yard
