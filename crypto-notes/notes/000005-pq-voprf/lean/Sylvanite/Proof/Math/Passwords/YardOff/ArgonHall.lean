import Sylvanite.Proof.Math.Passwords.YardOff.ArgonKit
import Sylvanite.Proof.Math.Passwords.YardOff.Defs
/-! The hall when calls of Argon2id count. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Harden
open Sylvanite.Comp hiding pure
variable [Raid.Channel] {K St SK α Leak : Type} {M : Model Bytes H} (shape : Bytes → Option Shape) (rates : Rate × Rate)

namespace Raid
/-- `u` is `v` with counts that are larger by `d` or more. -/
def Ahead (d : ℕ) (u v : Site K St SK) : Prop :=
  ∃ c, u = { v with corrupt := c } ∧ List.Forall₂ (fun x y => x.1 = y.1 ∧ y.2 + d ≤ x.2) c v.corrupt

omit [Channel] in
theorem Ahead.refl (s : Site K St SK) : Ahead 0 s s := ⟨_, rfl, List.forall₂_same.2 fun _ _ => ⟨rfl, le_rfl⟩⟩

omit [Channel] in
theorem Ahead.move {d d' m n} {u v : Site K St SK} (h : Ahead d u v) (e : d' + n ≤ d + m) : Ahead d' (u.ticked m) (v.ticked n) := by
  obtain ⟨c, rfl, h⟩ := h
  exact ⟨_, rfl, List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (h.imp fun _ _ x => ⟨x.1, by
    have := x.2; dsimp only [Prod.map]; omega⟩))⟩

omit [Channel] in
theorem Ahead.fair {d} {u v : Site K St SK} (h : Ahead d u v) {off g g' p} (f : u.Fair off g g' p) : v.Fair off g g' p := by
  obtain ⟨c, rfl, h⟩ := h
  refine ⟨le_trans ?_ f.1, f.2⟩
  simp only [Site.guesses, Site.online]
  split
  · rfl
  gcongr
  clear f
  generalize v.corrupt = l at h
  induction h with
  | nil => rfl
  | @cons a b _ _ x _ ih =>
    rw [List.filter_cons, List.filter_cons, x.1]
    cases decide (∃ e ∈ v.exposed, e.1 = b.1)
    · exact ih
    · refine max_le_max ?_ ih
      dsimp only
      split
      exacts [by exact_mod_cast le_self_add.trans x.2, le_rfl]

theorem Ahead.step {d} {u v : Site K St SK} (h : Ahead d u v) (b q) (hc : d = 0 ∨ ∀ i, q ≠ .corrupt i) :
    Bis (fun o o' => o.1 = o'.1 ∧ Ahead d o.2 o'.2) (Site.step shape rates b q u) (Site.step shape rates b q v) := by
  obtain ⟨c, rfl, h⟩ := h
  have e : c.map Prod.fst = v.corrupt.map Prod.fst := by
    generalize v.corrupt = l at h
    induction h with
    | nil => rfl
    | cons x _ ih => simp [x.1, ih]
  have ap {δ} {s : Site K St SK} (y : s.corrupt = v.corrupt) {o o' : δ × Site K St SK}
      (z : Site.Apart { s with corrupt := c } s o o') : o'.1 = o.1 ∧ Ahead d o'.2 o.2 :=
    ⟨z.1.symm, c, by rw [z.2.1, ← z.2.2]; rfl, by rw [← z.2.2]; exact y ▸ h⟩
  have sd t m net : Bis (fun o o' => o.1 = o'.1 ∧ o.2 = { o'.2 with corrupt := c } ∧ o'.2.corrupt = v.corrupt)
      (Site.send shape rates { v with corrupt := c } t m net) (Site.send shape rates v t m net) := by
    refine (Bis.refl _).bind ?_
    rintro ⟨_ | _, _⟩ _ rfl <;> exact .pure ⟨rfl, rfl, rfl⟩
  by_cases hq : q.client
  · exact bis_symm ((Site.client_share shape { v with corrupt := c } v rfl _ _ b q hq).mono fun _ _ => ap rfl)
  cases q <;> try exact (hq trivial).elim
  case key =>
    refine .query _ ?_
    rintro (_ | ⟨_, _, _⟩)
    exacts [.pure ⟨rfl, c, rfl, h⟩, .query _ fun _ => .pure ⟨rfl, c, rfl, h⟩]
  case load => exact .query _ fun _ => .pure ⟨rfl, c, rfl, h⟩
  case corrupt i =>
    obtain rfl := hc.resolve_right (· i rfl)
    simp only [Site.step]
    rcases v.secrets[i]? with _ | x
    exacts [.pure ⟨rfl, c, rfl, h⟩, .query _ fun _ => .pure ⟨rfl, (x.1, 0) :: c, rfl, .cons ⟨rfl, le_rfl⟩ h⟩]
  case send => exact (sd ..).mono fun _ _ z => ⟨z.1, c, z.2.1, z.2.2 ▸ h⟩
  case deliver i net =>
    simp only [Site.step]
    rcases v.jobs[i]?.join with _ | job
    · exact .pure ⟨rfl, c, rfl, h⟩
    refine (sd ..).bind ?_
    rintro ⟨_, _⟩ ⟨_ | r, s'⟩ ⟨x, z, y⟩ <;> dsimp only at x y z <;> subst x z
    · exact .pure ⟨rfl, c, rfl, y ▸ h⟩
    · exact (bis_symm (Site.finish_share { s'.close i with corrupt := c } (s'.close i) ..)).map fun _ _ z =>
        ⟨congrArg (fun x => Except.ok (r, x)) (ap (s := s'.close i) y z).1, (ap (s := s'.close i) y z).2⟩
  case reply i resp =>
    have k : Site.holds { v with corrupt := c } = v.holds := by funext x; simp only [Site.holds, e]
    simp only [Site.step, Site.bends, k]
    rcases v.jobs[i]?.join with _ | job
    · exact .pure ⟨rfl, c, rfl, h⟩
    simp only [Option.elim_some]
    split
    · refine (bis_symm (Site.finish_share { v.close i with corrupt := c } (v.close i) ..)).map fun _ _ z => ?_
      obtain ⟨x, c', y, w⟩ := ap (s := v.close i) rfl z
      exact ⟨x, c', by dsimp only [Prod.map]; rw [y], w⟩
    · exact .pure ⟨rfl, c, rfl, h⟩
end Raid

namespace Web
open Raid (Ahead)

structure Trail (d : ℕ) (s t : Hall K St SK) : Prop where
  site : Ahead d s.site t.site
  slipped : s.slipped = t.slipped
  stop : Option.Rel (Option.Rel (Ahead 0)) s.stop t.stop

omit [Raid.Channel] in
theorem Trail.note {d} {s t : Hall K St SK} (h : Trail d s t) (x) : Trail d (s.note x) (t.note x) := by
  have e : s.truth = t.truth := by obtain ⟨c, e, -⟩ := h.site; simp only [Hall.truth, e]
  refine ⟨h.site, h.slipped, ?_⟩
  have := h.stop
  simp only [Hall.note, e]
  generalize s.stop = a, t.stop = b at this
  cases this with
  | some y => exact .some y
  | none =>
    rcases x with _ | k
    · exact .some (.some (by simpa only [Raid.Site.ticked_zero] using h.site.move (m := 0) (n := 0) (d' := 0) (by omega)))
    · simp only [Option.none_or, Option.elim_some]; split
      exacts [.none, .some .none]

theorem Trail.step {d} {s t : Hall K St SK} (h : Trail d s t) (q : Loud) (hq : d = 0 ∨ q.mild) :
    Bis (fun o o' => o.1 = o'.1 ∧ Trail d o.2 o'.2) (s.step shape rates true q) (t.step shape rates true q) := by
  obtain ⟨c, e, -⟩ := h.site
  have tr : s.truth = t.truth := by simp only [Hall.truth, e]
  rcases q with q | x | ⟨k, a, x⟩
  · refine (h.site.step shape rates false q (hq.imp_right fun m i z => by subst z; exact m)).map fun o o' ⟨x, y⟩ =>
      ⟨x, y, ?_, h.stop⟩
    obtain ⟨_, z, -⟩ := y
    have : s.checked q = t.checked q := by cases q <;> simp only [Hall.checked, e]
    dsimp only
    rw [this, h.slipped, z, e]
  · exact .pure ⟨tr, h.note x⟩
  · have : s.told true x = t.told true x := tr
    simp only [Hall.step]
    erw [this]
    refine Bis.map (h.site.step shape rates false (.enrol ..) (.inr nofun)) ?_
    rintro o o' ⟨x, y⟩
    refine ⟨x, ?_⟩
    dsimp only
    rw [x]
    split
    exacts [Trail.note (s := { s with site := o.2 }) (t := { t with site := o'.2 }) ⟨y, h.slipped, h.stop⟩ _, ⟨y, h.slipped, h.stop⟩]

noncomputable def trails (win : ∀ {K St SK}, α → Hall K St SK → Prop)
    (hw : ∀ a (s t : Hall K St SK), Trail 0 s t → win a s → win a t) : (hallOff shape rates win).Trails Loud.mild K St SK where
  E := Trail
  refl s := ⟨.refl _, rfl, by
    rcases s.stop with _ | _ | _
    exacts [.none, .some .none, .some (.some (.refl _))]⟩
  charge n h := ⟨by have := h.site.move (m := n) (n := 0) (d' := n) (by omega); rwa [Raid.Site.ticked_zero] at this, h.slipped, h.stop⟩
  pay h := ⟨by have := h.site.move (m := 0) (n := 1) le_rfl; rwa [Raid.Site.ticked_zero] at this, h.slipped, h.stop⟩
  drop h := ⟨by simpa only [Raid.Site.ticked_zero] using h.site.move (m := 0) (n := 0) (by omega), h.slipped, h.stop⟩
  step q hq h := h.step shape rates q hq
  judge a h x := by classical exact decide_eq_true (hw a _ _ h (of_decide_eq_true x))

omit [Raid.Channel] in
theorem Trail.guessed {s t : Hall K St SK} (h : Trail 0 s t) {off g p x} (y : s.slipped ∨ guessedOff off g p x s) :
    t.slipped ∨ guessedOff off g p x t := y.imp (h.slipped ▸ ·) fun ⟨a, b, c⟩ =>
  ⟨by obtain ⟨_, e, -⟩ := h.site; rwa [e] at a, h.site.fair b, by have := h.stop; rw [c] at this; generalize t.stop = z at this; cases this; rfl⟩

omit [Raid.Channel] in
theorem Trail.caught {s t : Hall K St SK} (h : Trail 0 s t) {off g p x} (y : s.slipped ∨ caughtOff off g p x s) :
    t.slipped ∨ caughtOff off g p x t := y.imp (h.slipped ▸ ·) fun ⟨u, a, b, c⟩ => by
  have := h.stop
  rw [a] at this
  generalize e : t.stop = z at this
  cases this with | some y => cases y with | some y =>
  exact ⟨_, e, by obtain ⟨_, e, -⟩ := y; rwa [e] at b, y.fair c⟩

variable (T : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes)

theorem quietA_le (win : ∀ {K St SK}, α → Raid.Site K St SK → Prop) (win' : ∀ {K St SK}, α → Hall K St SK → Prop)
    (lost : Option (Option (Raid.Site T.CK T.St T.SK)) → Prop) (won : Raid.Site T.CK T.St T.SK → Prop)
    (l₀ : ¬ lost none) (l₁ : lost (some none)) (l₂ : ∀ u v, Alike u v → lost (some (some u)) ∨ won v)
    (judge : ∀ a (s : Hall T.CK T.St T.SK), win' a s → ¬ lost s.stop ∧ (s.stop = none → win a s.site))
    (won_win : ∀ a s, won s → win a s) (B : Adv M Leak _ _ α) :
    (hallOff shape rates win').exposed.play T hard B true ≤
      (Raid.raid shape rates false win).exposed.play T hard (quietA.adv B) true := by
  have e (q w) (s : Raid.Site T.CK T.St T.SK) : ((Raid.raid shape rates false win).exposed.through quietA).step (.inl q) (w, s) =
      ((Raid.raid shape rates false win).still.through quiet).step q (w, s) := by
    simp only [Game.through, quietA]
    erw [sim_subst]
    simp only [sim_ask]; rfl
  rw [← play_through]
  refine Game.play_until T hard (g := (hallOff shape rates win').exposed)
    (g' := (Raid.raid shape rates false win).exposed.through quietA)
    (fun (s : Hall ..) (t : Bool × _) => t = (false, s.site) ∧ s.stop = none) (fun s : Hall .. => lost s.stop)
    (fun t : Bool × Raid.Site .. => t.1 = true ∧ won t.2) (fun _ _ => rfl) (fun _ _ => rfl) (.pure ⟨rfl, rfl⟩) ?_ ?_ ?_ ?_ B
  · rintro (q | a) s h
    · rcases z : s.stop with _ | z
      · exact (l₀ (z ▸ h)).elim
      · exact (Hall.stop_keeps shape rates true q s z).mono fun _ _ y => by rw [y, ← z]; exact h
    · exact Bis.both _ fun _ => h
  · rintro (q | a) ⟨_, t⟩ ⟨rfl, h⟩
    · erw [e]; exact frozen shape rates _ q t (P := fun t => t.1 = true ∧ won t.2) ⟨rfl, h⟩
    · exact .pure ⟨rfl, h⟩
  · rintro (q | a) s _ ⟨rfl, h⟩
    · erw [e]
      refine (quiet_step shape rates win q s h).mono ?_
      rintro o o' (y | ⟨u, y, z, w⟩ | y)
      exacts [.inl (y ▸ l₁), (l₂ u _ w).imp (y ▸ ·) fun v => .inl ⟨z, v⟩, .inr (.inr y)]
    · exact .query _ fun _ => .pure (.inr (.inr ⟨rfl, rfl, h⟩))
  · intro a s a' t h j
    have j := judge _ _ (@of_decide_eq_true _ (Classical.propDecidable _) j)
    refine @decide_eq_true _ (Classical.propDecidable _) ?_
    rcases h with h | h | ⟨rfl, rfl, z⟩
    exacts [(j.1 h).elim, won_win _ _ h.2, j.2 z]

theorem exposed_or (w w' : ∀ {K St SK}, α → Hall K St SK → Prop) (A : Adv M Leak _ _ _) :
    (hallOff shape rates fun x s => w' x s ∨ w x s).exposed.play T hard A true ≤
    (hallOff shape rates w).exposed.play T hard A true + (hallOff shape rates w').exposed.play T hard A true := by
  have e (v : ∀ {K St SK}, α → Hall K St SK → Prop) : (hallOff shape rates v).exposed.whole T hard A =
      (hallOff shape rates w).exposed.whole T hard A := by
    rw [Game.whole, Game.whole]; congr 2; funext q s; rcases q with _ | (_ | _) | _ <;> rfl
  simp only [Game.play_whole, run_map', ← pr_true_eq]
  rw [e, e w']
  simp only [Pr, PMF.toOuterMeasure_map_apply]
  refine le_trans (MeasureTheory.measure_mono fun o h => ?_) (MeasureTheory.measure_union_le _ _)
  rcases (@of_decide_eq_true _ (Classical.propDecidable _) h : w' o.1 o.2.1 ∨ w o.1 o.2.1) with x | x
  exacts [.inr (@decide_eq_true _ (Classical.propDecidable _) x), .inl (@decide_eq_true _ (Classical.propDecidable _) x)]

/-- Computes Argon2id itself. -/
def stretcher : Cast Loud Loud.Ans (Loud ⊕ Arg) (ArgAns Loud.Ans) where
  ω _ _ _ := Unit
  init := ()
  step
    | .inl q, w => (fun o => (o.1, w)) <$> Acts.game q
    | .inr a, w => (·, w) <$> Comp.ask (R := Act.Ans Loud.Ans) (.own (.hard a.1 a.2.1 a.2.2))

def stretcher_costs (a : Price) (h : a.hard = 0) (x : Loud → ℕ) :
    stretcher.Costs a x (Sum.elim x fun _ => 0) K St SK where
  I _ := True
  init := trivial
  step
    | .inl _, _, _ => (Spa.game ..).map (fun _ _ => trivial) le_rfl
    | .inr _, _, _ => (SP.ask _).map (fun _ _ => trivial) h.le

theorem exposed_slip {Γ : Played M Leak} (st : Stand T hard Γ) {work δ} (h : Binding Γ shape work δ)
    (A : Adv M Leak _ _ α) {b} (hb : Loud.weights.stretched.Bounds A b) :
    let b' := { b.playing (2 ^ 41 * b.keys + 2 ^ 25 * b.calls) with own := b.calls }
    (hallOff shape rates fun _ s => s.slipped).exposed.play T hard A true ≤ δ b'.calls (work b') := by
  let L := trails (K := T.CK) (St := T.St) (SK := T.SK) shape rates (fun (_ : α) s => s.slipped) fun _ _ _ h x => h.slipped ▸ x
  let P : stretcher.Echoes (hallOff shape rates fun (_ : α) s => s.slipped).exposed (hall shape rates true fun _ s => s.slipped)
      T.CK T.St T.SK :=
    { R s _ t := Trail 0 s t
      init := ⟨_, _, rfl, rfl, L.refl _⟩
      tick _ _ := rfl
      judge a _ _ _ := L.judge a
      step := by
        rintro (q | a) s w t r
        · exact Over.mapR (g := hall shape rates true fun _ s => s.slipped) (Φ := fun (o : q.Ans × Hall ..) (o' : q.Ans × Unit) u => o.1 = o'.1 ∧ Trail 0 o.2 u)
            (Over.game ((Pad.of_bis (r.step shape rates q (.inl rfl))).mono fun _ _ x _ => x))
        · exact .query (.hard ..) fun _ _ => .pure ⟨rfl, L.drop (L.charge 1 r)⟩ }
  refine (P.play T hard st.steady st.point.choose_spec A).trans (slipped_le shape rates T hard st h _ ⟨?_,
    (stretcher_costs _ rfl _).calls hb.keys, (stretcher_costs _ rfl _).calls hb.thefts,
    (stretcher_costs _ rfl _).calls hb.own, (stretcher_costs _ rfl _).calls hb.calls, hb.pos⟩)
  exact (stretcher_costs _ rfl _).hashes (m := 0) st.affords hb.hash
    ((Cost.zero _).mono_weight (by rintro (_ | (_ | _) | _) <;> exact le_rfl))

omit [Raid.Channel] in
theorem quietA_bounds {A : Adv M Leak _ _ α} {b k} (hb : Loud.weights.stretched.Bounds A b) (hk : Raid.Stretching A k) :
    Raid.Op.weights.stretched.Bounds (quietA.adv A) b ∧ Raid.Stretching (quietA.adv A) k := by
  have c (f : Raid.Op → ℕ) (k z) (hk : ∀ c a x y, f (.enrol c a x y) ≤ k) (q w) :
      (quietA.step q w).Cost (Sum.elim f fun _ => z)
        (Sum.elim (fun | .call q => f q | .look _ => 0 | .keep .. => k) (fun _ => z) q) := by
    rcases q with (q | y | ⟨c, a, y⟩) | a <;> dsimp only [quietA, quiet]
    case look => exact .pure ..
    case inr => split; exacts [.pure .., (Cost.ask _).map _]
    all_goals refine Cost.subst (fun x => show Cost _ _ (f x) from Cost.ask (w := Sum.elim f fun _ => z) (.inl x)) ?_; split
    exacts [.pure .., (Cost.ask _).map _, .pure .., ((Cost.ask _).map _).mono (hk ..)]
  refine ⟨(Front.bounds (F := quietA) ⟨rfl, rfl, rfl, rfl, rfl, fun q w => ⟨c _ 0 0 (fun _ _ _ _ => le_rfl) q w,
    c _ 0 0 (fun _ _ _ _ => le_rfl) q w, c _ 1 0 (fun _ _ _ _ => le_rfl) q w, c _ 1 0 (fun _ _ _ _ => le_rfl) q w⟩⟩ hb).1,
    Front.cost (c (fun _ => 0) 0 1 fun _ _ _ _ => le_rfl) (Cost.mono_weight ?_ hk)⟩
  rintro (_ | ((_ | _ | _) | _) | _) <;> exact le_rfl

end Web
end Sylvanite.Pw
