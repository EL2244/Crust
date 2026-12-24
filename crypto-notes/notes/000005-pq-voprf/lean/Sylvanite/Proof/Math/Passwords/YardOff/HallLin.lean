import Sylvanite.Proof.Math.Passwords.YardOff.Defs
/-! The hall with counted hash queries: linear use of sessions, late counts, and the idle load. -/
open ENNReal
namespace Sylvanite.Pw
open Final Harden
open Sylvanite.Comp hiding pure
variable [Raid.Channel] {K S St SK K' St' SK' α : Type} (shape : Bytes → Option Shape) (rates : Rate × Rate)

namespace Raid
/-- Only a corruption touches the counts. -/
theorem step_ticked (b q) (hc : ∀ i, q ≠ .corrupt i) (d) (s : Site K St SK) :
    Bis (fun o o' => o.1 = o'.1 ∧ o.2 = o'.2.ticked d) (Site.step shape rates b q (s.ticked d)) (Site.step shape rates b q s) := by
  have e (s : Site K St SK) : (s.ticked d).corrupt.map Prod.fst = s.corrupt.map Prod.fst := by
    simp [Site.ticked, Function.comp_def]
  have ap {δ} {s : Site K St SK} {o o' : δ × Site K St SK} (z : Site.Apart (s.ticked d) s o o') :
      o'.1 = o.1 ∧ o'.2 = o.2.ticked d := ⟨z.1.symm, by rw [z.2.1, ← z.2.2]; rfl⟩
  have sd t m net : Bis (fun o o' => o.1 = o'.1 ∧ o.2 = o'.2.ticked d) (Site.send shape rates (s.ticked d) t m net)
      (Site.send shape rates s t m net) := by
    refine (Bis.refl _).bind ?_
    rintro ⟨_ | _, _⟩ _ rfl <;> exact .pure ⟨rfl, rfl⟩
  by_cases hq : q.client
  · exact bis_symm ((Site.client_share shape (s.ticked d) s rfl _ _ b q hq).mono fun _ _ => ap)
  cases q <;> try exact (hq trivial).elim
  case key =>
    refine .query _ ?_
    rintro (_ | ⟨_, _, _⟩)
    exacts [.pure ⟨rfl, rfl⟩, .query _ fun _ => .pure ⟨rfl, rfl⟩]
  case load => exact .query _ fun _ => .pure ⟨rfl, rfl⟩
  case corrupt i => exact (hc i rfl).elim
  case send => exact sd ..
  case deliver i net =>
    simp only [Site.step, show (s.ticked d).jobs = s.jobs from rfl]
    rcases s.jobs[i]?.join with _ | job
    · exact .pure ⟨rfl, rfl⟩
    refine (sd ..).bind ?_
    rintro ⟨_, _⟩ ⟨_ | r, s'⟩ ⟨x, z⟩ <;> dsimp only at x z <;> subst x z
    · exact .pure ⟨rfl, rfl⟩
    · exact (bis_symm (Site.finish_share ((s'.close i).ticked d) (s'.close i) ..)).map fun _ _ z =>
        ⟨congrArg (fun x => Except.ok (r, x)) (ap z).1, (ap z).2⟩
  case reply i resp =>
    have h : (s.ticked d).holds = s.holds := by funext x; simp only [Site.holds, e]; rfl
    simp only [Site.step, Site.bends, h, show (s.ticked d).jobs = s.jobs from rfl]
    rcases s.jobs[i]?.join with _ | job
    · exact .pure ⟨rfl, rfl⟩
    simp only [Option.elim_some]
    split
    · exact (bis_symm (Site.finish_share ((s.close i).ticked d) (s.close i) ..)).map fun _ _ z =>
        ⟨(ap z).1, by dsimp only [Prod.map]; rw [(ap z).2]; rfl⟩
    · exact .pure ⟨rfl, rfl⟩

omit [Channel] in
theorem Site.Fair.unticked {s : Site K St SK} {d off g g' p} (h : (s.ticked d).Fair off g g' p) : s.Fair off g g' p := by
  refine ⟨le_trans ?_ h.1, h.2⟩
  simp only [Site.guesses, Site.online, Site.ticked]
  by_cases c : s.lost ∨ ∃ e ∈ s.exposed, e.1 ∉ s.secrets.map Prod.fst
  · erw [if_pos c, if_pos c]
  erw [if_neg c, if_neg c, List.filter_map, List.map_map]
  refine add_le_add le_rfl ?_
  change _ ≤ List.foldr max 0 (List.map _ (List.filter (fun c => decide (∃ e ∈ s.exposed, e.1 = c.1)) s.corrupt))
  induction List.filter (fun c => decide (∃ e ∈ s.exposed, e.1 = c.1)) s.corrupt with
  | nil => exact le_rfl
  | cons c l ih =>
    refine max_le_max ?_ ih
    cases off
    exacts [le_rfl, Nat.cast_le.2 (Nat.le_add_right ..)]
end Raid

namespace Web

def Hall.map (f : K → K') (g : St → St') (h : SK → SK') (s : Hall K St SK) : Hall K' St' SK' :=
  ⟨s.site.map f g h, s.stop.map (Option.map (Raid.Site.map f g h)), s.slipped⟩
abbrev Hall.by (F : Maps K St SK K' St' SK') (s : Hall K St SK) := s.map F.k F.st F.sk

omit [Raid.Channel] in
theorem Hall.note_map (F : Maps K St SK K' St' SK') (s : Hall K St SK) (x) : (s.by F).note x = (s.note x).by F := by
  obtain ⟨u, _ | z, sl⟩ := s
  swap
  · rfl
  rcases x with _ | k
  · rfl
  simp only [Hall.note, Hall.map, Option.elim, Option.map_none, Option.none_or]
  change Hall.mk _ (if k = Hall.truth ⟨u, none, sl⟩ then _ else _) _ = _
  split <;> rfl

theorem Hall.checked_map (F : Maps K St SK K' St' SK') (s : Hall K St SK) (q) : (s.by F).checked q = s.checked q := by
  cases q <;> try rfl
  all_goals
    rename_i j _
    change ((s.site.by F).jobs[j]?.join).bind _ = s.site.jobs[j]?.join.bind _
    rw [Raid.Site.job_map]
    cases s.site.jobs[j]?.join <;> rfl

def Loud.plain : Loud → Prop | .call q => q.plain | _ => True

theorem nat_hall {F : Maps K St SK K' St' SK'} (q : Loud) (hq : q.plain) (s : Hall K St SK) :
    Nat' F (Prod.map id (Hall.by F)) (s.step shape rates true q) ((s.by F).step shape rates true q) := by
  rcases q with q | x | ⟨c, a, x⟩
  · exact (Raid.nat_step shape rates false q hq s.site).map fun _ => by rw [Hall.checked_map]; rfl
  · exact .pure' (congrArg (_, ·) (Hall.note_map ..))
  · refine (Raid.nat_step shape rates false (.enrol c a _ _) trivial s.site).map fun o => ?_
    dsimp only [Prod.map, id]
    split
    exacts [congrArg (_, ·) (Hall.note_map F { s with site := o.2 } x), rfl]

theorem tr_hall (q : Loud) (hq : q.plain) (s : Hall K (S × ℕ) SK) :
    Tr s.site.held (s.step shape rates true q) fun o => o.2.site.held := by
  rcases q with q | x | ⟨c, a, x⟩
  · exact .map [] (Raid.tr_step shape rates false q hq s.site) (by simp [List.Subperm.refl]) fun _ => by simp [List.Subperm.refl]
  · exact .pure' (.refl _)
  · refine .map [] (Raid.tr_step shape rates false (.enrol c a _ _) trivial s.site) (by simp [List.Subperm.refl]) fun _ => ?_
    dsimp only
    split <;> simp [List.Subperm.refl, Hall.note]

theorem hallOff_linear (win : ∀ {K St SK}, α → Hall K St SK → Prop)
    (hw : ∀ {K St SK K' St' SK'} (f : K → K') (g : St → St') (h : SK → SK') a s, win a (s.map f g h) ↔ win a s) :
    (hallOff shape rates win).Linear := by
  let Z : Shaped (hallOff shape rates win) := ⟨fun F s => s.by F, (·.site.held)⟩
  refine Z.linear (.pure ⟨{}, rfl, rfl, by simp [Z, Own, Raid.Site.held]⟩) ?_ (fun _ _ _ => rfl)
    (fun _ _ => rfl) fun F a s => by classical exact decide_eq_decide.2 (hw ..)
  intro K S SK q s s' T h
  by_cases hq : q.plain
  · exact Z.step _ (fun F s => nat_hall shape rates q hq s) (fun s => tr_hall shape rates q hq s) h
  obtain ⟨s₀, rfl, rfl, o⟩ := h
  have up : ∀ (l : List (Option K)) (l' : List (Option SK)) (a : List (Key _)) (a' : List (Key _)), Z.Rel
      { Z.map (toReal _ _) s₀ with
        site.secrets := (Z.map (toReal _ _) s₀).site.secrets ++ a.map (Prod.map id (toReal (T.ks ++ l) (T.sks ++ l')).sk)
        site.keys := (Z.map (toReal _ _) s₀).site.keys ++ a'.map (Prod.map id (toReal (T.ks ++ l) (T.sks ++ l')).k) }
      { Z.map (toNum _ _) s₀ with
        site.secrets := (Z.map (toNum _ _) s₀).site.secrets ++ a.map (Prod.map id (toNum (T.ks ++ l) (T.sks ++ l')).sk)
        site.keys := (Z.map (toNum _ _) s₀).site.keys ++ a'.map (Prod.map id (toNum (T.ks ++ l) (T.sks ++ l')).k) }
      ⟨T.sks ++ l', T.ks ++ l, T.sts⟩ := fun l l' a a' => by
    let u (x : Raid.Site (In T.ks) (S × ℕ) (In T.sks)) : Raid.Site (In (T.ks ++ l)) (S × ℕ) (In (T.sks ++ l')) :=
      { x with secrets := x.secrets.map (Prod.map id (In.up l')), keys := x.keys.map (Prod.map id (In.up l)) }
    refine ⟨⟨{ u s₀.site with secrets := (u s₀.site).secrets ++ a, keys := (u s₀.site).keys ++ a' },
      s₀.stop.map (Option.map u), s₀.slipped⟩, ?_, ?_, o⟩ <;>
    · simp only [Z, u, Hall.map, Raid.Site.map, List.map_map, List.map_append, Option.map_map]
      congr 1
      refine congrArg (Option.map · s₀.stop) (funext fun x => ?_)
      simp only [Function.comp_apply, Option.map_map]
      refine congrArg (Option.map · x) (funext fun x => ?_)
      simp only [Function.comp_apply, Raid.Site.map, List.map_map]; rfl
  rcases q with q | _ | _
  rotate_left
  · exact (hq trivial).elim
  · exact (hq trivial).elim
  cases q
  case key =>
    refine .gen fun r => ?_
    rcases r with _ | ⟨sk, pk, kref⟩
    · exact .pure ⟨rfl, by simpa [Tab.addSK] using up [] [none] [] []⟩
    refine .validate _ _ fun r => .pure ⟨rfl, ?_⟩
    rcases r with _ | k
    all_goals simp only [List.drop_length, List.any_nil, Bool.or_false]
    · exact up [none] [some sk] [(kref, In.new _ sk)] []
    · exact up [some k] [some sk] [(kref, In.new _ sk)] [(kref, In.new _ k)]
  case load pk kref =>
    refine .validate _ _ fun r => .pure ⟨by cases r <;> rfl, ?_⟩
    rcases r with _ | k
    · simpa [Tab.addK] using up [none] [] [] []
    · have := up [some k] [] [] [(kref, In.new _ k)]
      simp only [List.map_nil, List.append_nil] at this
      simp only [List.drop_length, List.any_nil, Bool.or_false]
      exact this
  all_goals exact (hq trivial).elim

theorem guessedOff_map (off g p) (f : K → K') (g' : St → St') (h : SK → SK') (x) (s : Hall K St SK) :
    guessedOff off g p x (s.map f g' h) ↔ guessedOff off g p x s :=
  and_congr .rfl (and_congr (Raid.Site.fair_map ..) Option.map_eq_none_iff)
theorem caughtOff_map (off g p) (f : K → K') (g' : St → St') (h : SK → SK') (x) (s : Hall K St SK) :
    caughtOff off g p x (s.map f g' h) ↔ caughtOff off g p x s := by
  obtain ⟨_, _ | _ | u, _⟩ := s <;> simp [caughtOff, Hall.map, Raid.Site.fair_map]
  exact fun _ => rfl

theorem guessedOff_linear (off g p) : (hallOff shape rates fun x s => s.slipped ∨ guessedOff off g p x s).Linear :=
  hallOff_linear shape rates _ fun _ _ _ _ _ => or_congr .rfl (guessedOff_map ..)
theorem caughtOff_linear (off g p) : (hallOff shape rates fun x s => s.slipped ∨ caughtOff off g p x s).Linear :=
  hallOff_linear shape rates _ fun _ _ _ _ _ => or_congr .rfl (caughtOff_map ..)
theorem slipped_linear : (hallOff shape rates fun (_ : α) s => s.slipped).Linear :=
  hallOff_linear shape rates _ fun _ _ _ _ _ => .rfl

/-- `t` lacks `d` counts now, and lacked some when it stopped. -/
structure Late (d : ℕ) (s t : Hall K St SK) : Prop where
  site : s.site = t.site.ticked d
  slipped : s.slipped = t.slipped
  stop : ∃ e, s.stop = t.stop.map (Option.map (·.ticked e))

omit [Raid.Channel] in
theorem Late.note {d} {s t : Hall K St SK} (h : Late d s t) (x) : Late d (s.note x) (t.note x) := by
  obtain ⟨_, _, _⟩ := s
  obtain ⟨u, z, _⟩ := t
  obtain ⟨h₁, h₂, e, h₃⟩ := h
  dsimp only at h₁ h₂ h₃
  subst h₁ h₂ h₃
  refine ⟨rfl, rfl, ?_⟩
  rcases z with _ | z
  swap
  · exact ⟨e, rfl⟩
  refine ⟨d, ?_⟩
  rcases x with _ | k
  · rfl
  simp only [Hall.note, Option.elim, Option.map_none, Option.none_or]
  change (if k = Hall.truth ⟨u, none, ‹_›⟩ then _ else _) = _
  split <;> rfl

theorem Late.step {d} {s t : Hall K St SK} (h : Late d s t) (q) (hq : d = 0 ∨ q.mild) :
    Bis (fun o o' => o.1 = o'.1 ∧ Late d o.2 o'.2) (s.step shape rates true q) (t.step shape rates true q) := by
  have go (q : Raid.Op) (hq : d = 0 ∨ ∀ i, q ≠ .corrupt i) : Bis (fun o o' => o.1 = o'.1 ∧ o.2 = o'.2.ticked d)
      (Raid.Site.step shape rates false q s.site) (Raid.Site.step shape rates false q t.site) := by
    rw [h.site]
    rcases hq with rfl | hq
    · rw [Raid.Site.ticked_zero]
      exact (Bis.refl _).mono fun _ _ e => ⟨congrArg _ e, e ▸ (Raid.Site.ticked_zero _).symm⟩
    · exact Raid.step_ticked shape rates false q hq d _
  have tr (x) : s.told true x = t.told true x := by simp only [Hall.told, Hall.truth, h.site]; rfl
  rcases q with q | x | ⟨c, a, x⟩
  · refine (go q (hq.imp_right fun m i e => by subst e; exact m)).map fun o o' e => ⟨e.1, e.2, ?_, h.stop⟩
    have : s.checked q = t.checked q := by cases q <;> simp only [Hall.checked, h.site] <;> rfl
    dsimp only
    rw [this, e.2, h.slipped, h.site]; rfl
  · exact .pure ⟨tr x, h.note x⟩
  · simp only [Hall.step]
    rw [tr x]
    refine (go (.enrol c a _ _) (.inr fun _ h => nomatch h)).map fun o o' e => ⟨e.1, ?_⟩
    have l : Late d { s with site := o.2 } { t with site := o'.2 } := ⟨e.2, h.slipped, h.stop⟩
    dsimp only
    rw [e.1]
    split
    exacts [l.note x, l]

noncomputable def lagOf (win : ∀ {K St SK}, α → Hall K St SK → Prop) (r : Bool → Bool → Prop)
    (hw : ∀ a (s t : Hall ℕ Tagged ℕ), Late 0 s t →
      r ((hallOff shape rates win).judge a s) ((hallOff shape rates win).judge a t)) :
    (hallOff shape rates win).Lag Loud.mild r where
  E := Late
  init := ⟨(Raid.Site.ticked_zero _).symm, rfl, 0, rfl⟩
  charge n e := ⟨(congrArg (·.ticked n) e.site).trans (Raid.Site.ticked_add ..), e.slipped, e.stop⟩
  pay n e := ⟨e.site.trans (by rw [add_comm]; exact (Raid.Site.ticked_add ..).symm), e.slipped, e.stop⟩
  step q hq e := e.step shape rates q hq
  judge a e := hw a _ _ e

noncomputable def hallOff_lag (win : ∀ {K St SK}, α → Hall K St SK → Prop)
    (hw : ∀ a (s t : Hall ℕ Tagged ℕ), Late 0 s t → win a s → win a t) :
    (hallOff shape rates win).Lag Loud.mild fun x y => x → y :=
  lagOf shape rates win _ fun a s t e x => @decide_eq_true _ (Classical.propDecidable _)
    (hw a s t e (@of_decide_eq_true _ (Classical.propDecidable _) x))

noncomputable def guessedOff_lag (off g p) :
    (hallOff shape rates fun x s => s.slipped ∨ guessedOff off g p x s).Lag Loud.mild fun x y => x → y :=
  hallOff_lag shape rates _ fun _ s t e => Or.imp (e.slipped ▸ id) fun h => by
    obtain ⟨_, x⟩ := e.stop
    unfold guessedOff at h
    rw [e.site, Raid.Site.ticked_zero, x, Option.map_eq_none_iff] at h
    exact h

noncomputable def caughtOff_lag (off g p) :
    (hallOff shape rates fun x s => s.slipped ∨ caughtOff off g p x s).Lag Loud.mild fun x y => x → y :=
  hallOff_lag shape rates _ fun _ s t e => Or.imp (e.slipped ▸ id) fun ⟨u, a, b, c⟩ => by
    obtain ⟨_, x⟩ := e.stop
    obtain ⟨_, y, z⟩ := Option.map_eq_some_iff.1 (x.symm.trans a)
    obtain ⟨v, rfl, rfl⟩ := Option.map_eq_some_iff.1 z
    exact ⟨v, y, b, c.unticked⟩

noncomputable def hallOff_junk (win : ∀ {K St SK}, α → Hall K St SK → Prop) : (hallOff shape rates win).Junk junkLoud where
  J _ := True
  init := trivial
  step _ _ _ := (SP.of_cost (Cost.zero _)).mono_weight fun q => by rcases q with _ | _ | _ | (_ | _ | _ | _ | _ | _) <;> rfl
  tick _ _ _ := trivial
  zero s _ := congrArg (fun x => { s with site := x }) s.site.ticked_zero
  idle s _ := .load _ _ (by
    have e : ∀ s : Hall ℕ Tagged ℕ, Hall.mk { s.site with keys := s.site.keys ++ [] } s.stop (s.slipped ||
        (s.site.opened.drop s.site.opened.length).any fun y => s.site.made.any fun m =>
          s.checked Raid.junkOp = some m.record ∧ m.secret ≠ y.secret) = s := fun s => by simp
    exact (congrArg (fun x => Idle s true (Comp.pure (false, x))) (e s)).mpr (.done _))

end Web
end Sylvanite.Pw
