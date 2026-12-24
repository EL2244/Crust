import MoulinHelped.Adaptive.OnBytes.Proof.RingPlan
import Common.Hops.Proof.On
import Common.Hops.Proof.Table
import Common.Hops.Proof.HiddenBase
import Moulin.Proof.Layer.Prim.PairTop
import Moulin.Proof.Layer.Prim.Law
/-! # The solver for one pair in the real world finds as the watched ring does -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Rg
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val val_ret val_draw val_ask avg_le_avg fixed_bind fixed_map fixed_pure indB second)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open scoped ENNReal
namespace Plant
variable {G : Setup} (k : Kit G) (p : Party G × Party G)

abbrev Chal := (Unit → Dig) × List (Unit × Bytes)
abbrev Sol (G : Setup) := (Ring G × Bytes × List PairPoint × Bool) × Chal
abbrev Fix := (z : PairPoint ⊕ Empty) → Two (fun _ : PairPoint => Stream) Nothing z
def chalHost {ι : Type} : (x : ManyKeys.Ask ι) → (ι → Dig) × List (ι × Bytes) → Prog Empty Nothing (x.Reply × (ι → Dig) × List (ι × Bytes))
  | .enc i, s => if s.2.length < k.r then (fun c : MoulinMajority.Coins × MoulinMajority.Coins => let y := k.K.enc (k.K.gen (s.1 i)).1 c.1
      (some (y.1, y.2), s.1, s.2 ++ [(i, y.1)])) <$> sample (unif _) else pure (none, s)
  | .dec i ct, s => pure (if (i, ct) ∈ s.2 then none else some (k.K.dec (k.K.gen (s.1 i)).2 ct), s)
def chalFirst (ι : Type) [Fintype ι] : Prog Empty Nothing ((ι → Bytes) × (ι → Dig) × List (ι × Bytes)) :=
  (fun x : ι → Dig => (fun i => (k.K.gen (x i)).1, x, [])) <$> sample (unif _)
theorem game_eq (ι : Type) [Fintype ι] : ManyKeys.game k.K ι k.r true =
    .on (Z := Empty) (V := Nothing) (fun e => e.elim) (chalFirst k ι) (chalHost k) fun b _ => pure b := by
  unfold ManyKeys.game chalFirst
  exact congrArg (fun h => Game.on (Z := Empty) (V := Nothing) (fun e => e.elim) _ h fun b _ => pure b) (funext fun x => funext fun s => by cases x <;> rfl)
variable (g : Fix)
def cellOf : PairPoint → Stream := fun z => g (.inl z)
def solve (x : RingCall G) (z : Sol G) : PMF (x.Reply × Sol G) := fixed g (Law.nest (toKem k p).host (Hop.under (toKem k p).V (chalHost k)) x z)
def look (x : RingCall G) (σ : Seen G) : PMF (x.Reply × Seen G) :=
  fixed (cellOf g) ((fun r => (r.1, σ.after k x r.2)) <$> Ring.answer k true x σ.s)

variable {k p g} {s : Ring G} {y : Bytes} {l : List PairPoint} {t : Chal}
theorem solve_stop {x : RingCall G} {b : Bool} (h : b ∨ x = .fall p.1 ∨ x = .fall p.2) :
    solve k p g x ((s, y, l, b), t) = .pure (x.idle, (s, y, l, true), t) := by
  unfold solve Law.nest; dsimp only [toKem]; rw [if_pos h]; rfl
theorem solve_ask (key z : Bytes) : solve k p g (.ask key z) ((s, y, l, false), t) =
    .pure (cellOf g (s.point true key z), (s, y, s.point true key z :: l, false), t) := by
  unfold solve Law.nest; dsimp only [toKem]; rw [if_neg (by simp)]; rfl
theorem solve_mine (n : ℕ) (z : Bytes) : solve k p g (.mine n z) ((s, y, l, false), t) =
    .pure (cellOf g (s.under true n z), (s, y, s.under true n z :: l, false), t) := by
  unfold solve Law.nest; dsimp only [toKem]; rw [if_neg (by simp)]; rfl
theorem solve_table {h : Party G} {ct z : Bytes} {n : ℕ} (e : (s.made.findIdx? fun c => (true : Bool) ∧ c.host = h ∧ c.ct = ct) = some n) :
    solve k p g (.theirs h ct z) ((s, y, l, false), t) = .pure (cellOf g (s.under true n z), (s, y, s.under true n z :: l, false), t) := by
  unfold solve Law.nest; dsimp only [toKem]; rw [if_neg (by simp)]; dsimp only [Ring.step]; rw [e]; rfl
def tries (s : Ring G) (h : Party G) (ct : Bytes) : Ring G := { s with tried := s.tried ++ [(h, ct)] }
theorem solve_other {h : Party G} {ct z : Bytes} (e : (s.made.findIdx? fun c => (true : Bool) ∧ c.host = h ∧ c.ct = ct) = none) (ne : h ≠ p.2) :
    solve k p g (.theirs h ct z) ((s, y, l, false), t) =
      .pure (cellOf g (s.point true (s.decaps k h ct) z), (tries s h ct, y, s.point true (s.decaps k h ct) z :: l, false), t) := by
  unfold solve Law.nest; dsimp only [toKem]; rw [if_neg (by simp)]; dsimp only [Ring.step]; rw [e]; dsimp only; rw [if_neg ne]; rfl
theorem solve_dec {ct z : Bytes} (e : (s.made.findIdx? fun c => (true : Bool) ∧ c.host = p.2 ∧ c.ct = ct) = none) (new : ((), ct) ∉ t.2) :
    let key := List.ofFn (k.K.dec (k.K.gen (t.1 ())).2 ct)
    solve k p g (.theirs p.2 ct z) ((s, y, l, false), t) = .pure (cellOf g (s.point true key z), (tries s p.2 ct, y, s.point true key z :: l, false), t) := by
  unfold solve Law.nest; dsimp only [toKem]; rw [if_neg (by simp)]; dsimp only [Ring.step]; rw [e]; dsimp only; rw [if_pos rfl]
  have c : chalHost k (.dec () ct) t = pure (some (k.K.dec (k.K.gen (t.1 ())).2 ct), t) := by dsimp only [chalHost]; rw [if_neg new]
  show fixed g (Prog.bind (Prog.bind (second (chalHost k (.dec () ct) t)) _) _) = _
  rw [c]; rfl
def fell (s : Ring G) (h : Party G) : Ring G := { s with
  down := s.down ++ [h]
  shown := s.shown ++ (List.range s.made.length).filter fun n => n ∉ s.shown ∧ ∃ c ∈ s.made[n]?, c.sender = h ∨ c.host = h }
theorem solve_fall {h : Party G} (a : h ≠ p.1) (b : h ≠ p.2) : solve k p g (.fall h) ((s, y, l, false), t) =
    .pure ((s.seeds h, fun n => (s.made[n]?.filter (·.sender = h)).elim [] (·.coins)), (fell s h, y, l, false), t) := by
  unfold solve Law.nest; dsimp only [toKem]; rw [if_neg (by simp [a, b])]; rfl
theorem solve_shut {a h : Party G} {c} (e : ¬ s.May k a h) : solve k p g (.enc a h c) ((s, y, l, false), t) = .pure (none, (s, y, l, false), t) := by
  unfold solve Law.nest; dsimp only [toKem]; rw [if_neg (by simp)]; dsimp only [Ring.step]; rw [if_neg e]; rfl
theorem solve_own {a h : Party G} (e : s.May k a h) (ne : (a, h) ≠ p) : solve k p g (.enc a h none) ((s, y, l, false), t) =
    (unif MoulinMajority.Coins).bind fun m => let v := k.K.enc (if h = p.2 then y else (k.K.gen (s.seeds h)).1) m
      .pure (some (v.1, s.made.length), ({ s with made := s.made ++ [⟨a, h, v.1, List.ofFn v.2, List.ofFn m⟩] }, y, l, false), t) := by
  unfold solve Law.nest; dsimp only [toKem]; rw [if_neg (by simp)]; dsimp only [Ring.step]; rw [if_pos e, if_neg ne]; rfl
theorem solve_plant (e : s.May k p.1 p.2) (room : t.2.length < k.r) : solve k p g (.enc p.1 p.2 none) ((s, y, l, false), t) =
    (unif (MoulinMajority.Coins × MoulinMajority.Coins)).bind fun m => let v := k.K.enc (k.K.gen (t.1 ())).1 m.1
      .pure (some (v.1, s.made.length), ({ s with made := s.made ++ [⟨p.1, p.2, v.1, List.ofFn v.2, []⟩] }, y, l, false), t.1, t.2 ++ [((), v.1)]) := by
  unfold solve Law.nest; dsimp only [toKem]; rw [if_neg (by simp)]; dsimp only [Ring.step]; rw [if_pos e, if_pos rfl]
  show fixed g (Prog.bind (Prog.bind (second (chalHost k (.enc ()) t)) _) _) = _
  dsimp only [chalHost]; rw [if_pos room]; rfl


variable {σ : Seen G}
theorem look_ask (key z : Bytes) : look k g (.ask key z) σ = .pure (cellOf g (σ.s.point true key z), σ.after k (.ask key z) σ.s) := rfl
theorem look_mine (n : ℕ) (z : Bytes) : look k g (.mine n z) σ = .pure (cellOf g (σ.s.under true n z), σ.after k (.mine n z) σ.s) := rfl
theorem look_table {h : Party G} {ct z : Bytes} {n : ℕ} (e : (σ.s.made.findIdx? fun c => (true : Bool) ∧ c.host = h ∧ c.ct = ct) = some n) :
    look k g (.theirs h ct z) σ = .pure (cellOf g (σ.s.under true n z), σ.after k (.theirs h ct z) σ.s) := by
  unfold look Ring.answer; dsimp only [Ring.step]; rw [e]; rfl
theorem look_dec {h : Party G} {ct z : Bytes} (e : (σ.s.made.findIdx? fun c => (true : Bool) ∧ c.host = h ∧ c.ct = ct) = none) :
    look k g (.theirs h ct z) σ = .pure (cellOf g (σ.s.point true (σ.s.decaps k h ct) z), σ.after k (.theirs h ct z) (tries σ.s h ct)) := by
  unfold look Ring.answer; dsimp only [Ring.step]; rw [e]; rfl
theorem look_fall (h : Party G) : look k g (.fall h) σ =
    .pure ((σ.s.seeds h, fun n => (σ.s.made[n]?.filter (·.sender = h)).elim [] (·.coins)), σ.after k (.fall h) (fell σ.s h)) := rfl
theorem look_shut {a h : Party G} {c} (e : ¬ σ.s.May k a h) : look k g (.enc a h c) σ = .pure (none, σ.after k (.enc a h c) σ.s) := by
  unfold look Ring.answer; dsimp only [Ring.step]; rw [if_neg e]; rfl
theorem look_enc {a h : Party G} (e : σ.s.May k a h) : look k g (.enc a h none) σ =
    (unif MoulinMajority.Coins).bind fun m => let v := k.K.enc (k.K.gen (σ.s.seeds h)).1 m
      .pure (some (v.1, σ.s.made.length), σ.after k (.enc a h none) { σ.s with made := σ.s.made ++ [⟨a, h, v.1, List.ofFn v.2, List.ofFn m⟩] }) := by
  unfold look Ring.answer; dsimp only [Ring.step]; rw [if_pos e]; rfl

/-- The capsule with no coins, if it belongs to the pair. -/
def blank (p : Party G × Party G) (c : Capsule G) : Capsule G := if (c.sender, c.host) = p then { c with coins := [] } else c
@[simp] theorem blank_key (c : Capsule G) : (blank p c).key = c.key := by unfold blank; split_ifs <;> rfl
@[simp] theorem blank_ct (c : Capsule G) : (blank p c).ct = c.ct := by unfold blank; split_ifs <;> rfl
@[simp] theorem blank_sender (c : Capsule G) : (blank p c).sender = c.sender := by unfold blank; split_ifs <;> rfl
@[simp] theorem blank_host (c : Capsule G) : (blank p c).host = c.host := by unfold blank; split_ifs <;> rfl
/-- The ring as the solver holds it. -/
def strip (p : Party G × Party G) (w : Party G → Dig) (s : Ring G) : Ring G := { s with seeds := w, made := s.made.map (blank p) }
variable {w : Party G → Dig}
theorem ex_blank {n : ℕ} {P : Capsule G → Prop} (h : ∀ c, P (blank p c) ↔ P c) :
    (∃ c ∈ (strip p w s).made[n]?, P c) ↔ ∃ c ∈ s.made[n]?, P c := by
  simp only [strip, List.getElem?_map]
  cases s.made[n]? <;> simp [h]
theorem strip_key (n : ℕ) : (strip p w s).made[n]?.elim [] (·.key) = s.made[n]?.elim [] (·.key) := by
  simp only [strip, List.getElem?_map]
  cases s.made[n]? <;> simp
theorem strip_point (key z : Bytes) : (strip p w s).point true key z = s.point true key z := by
  unfold Ring.point
  congr 4; funext n
  exact decide_eq_decide.2 (and_congr_right fun _ => ex_blank fun c => by simp)
theorem strip_under (n : ℕ) (z : Bytes) : (strip p w s).under true n z = s.under true n z := by
  unfold Ring.under; rw [strip_point, strip_key]; rfl
theorem strip_find (h : Party G) (ct : Bytes) : ((strip p w s).made.findIdx? fun c => (true : Bool) ∧ c.host = h ∧ c.ct = ct) =
    s.made.findIdx? fun c => (true : Bool) ∧ c.host = h ∧ c.ct = ct := by
  simp only [strip, List.findIdx?_map, comp_def, blank_host, blank_ct]
theorem strip_may (a h : Party G) : (strip p w s).May k a h ↔ s.May k a h := by
  simp only [Ring.May, strip, List.countP_map, comp_def, blank_host, blank_sender]
theorem strip_length : (strip p w s).made.length = s.made.length := List.length_map ..
theorem strip_fell (h : Party G) : fell (strip p w s) h = strip p w (fell s h) := by
  have e (n : ℕ) : (∃ c ∈ (strip p w s).made[n]?, c.sender = h ∨ c.host = h) ↔ ∃ c ∈ s.made[n]?, c.sender = h ∨ c.host = h :=
    ex_blank fun c => by simp
  unfold fell; simp only [e, strip_length]; rfl
theorem strip_coins {h : Party G} (a : h ≠ p.1) : (fun n : ℕ => ((strip p w s).made[n]?.filter (·.sender = h)).elim [] (·.coins)) =
    fun n : ℕ => (s.made[n]?.filter (·.sender = h)).elim [] (·.coins) := by
  funext n
  simp only [strip, List.getElem?_map]
  cases s.made[n]? with
  | none => rfl
  | some c =>
    by_cases e : c.sender = h
    · have : blank p c = c := if_neg fun u => a (e ▸ congrArg Prod.fst u)
      rw [Option.map_some, this]
    · simp [Option.filter_some, e]
theorem strip_found : Found p (strip p w s, l) ↔ Found p (s, l) := by
  unfold Found Spread Ring.Met
  refine and_congr (by simp only [strip, List.map_map, comp_def, blank_ct]) (exists_congr fun n => and_congr (ex_blank fun c => by simp) ?_)
  have e (n' : ℕ) (z key : Bytes) : (∃ c' ∈ (strip p w s).made[n']?, c'.ct ∈ tails z ∧ c'.key = key) ↔ ∃ c' ∈ s.made[n']?, c'.ct ∈ tails z ∧ c'.key = key :=
    ex_blank fun c => by simp
  simp only [e, strip_key]
  exact ex_blank fun c => by simp

def finL (p : Party G × Party G) (_ : Bool) (σ : Seen G) : ℝ≥0∞ := indB (decide (Found p (σ.snap p)))
def finR (p : Party G × Party G) (_ : Bool) (z : Sol G) : ℝ≥0∞ := indB (decide (Found p (z.1.1, z.1.2.2.1)))
theorem answer_down {x : RingCall G} {c : PairPoint → Stream} {r} (m : r ∈ (fixed c (Ring.answer k true x s)).support) : s.down ⊆ r.2.down := by
  have one {β : Type} {q : Prog PairPoint (fun _ => Stream) β} {f : β → x.Reply × Ring G} (h : ∀ b, s.down ⊆ (f b).2.down)
      (m : r ∈ (fixed c (f <$> q)).support) : s.down ⊆ r.2.down := by
    rw [fixed_map] at m; obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact h b
  unfold Ring.answer at m
  cases x <;> dsimp only [Ring.step] at m
  · exact one (fun _ => List.Subset.refl _) m
  · split_ifs at m
    · exact one (fun _ => List.Subset.refl _) m
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact List.Subset.refl _
  · exact one (fun _ => List.Subset.refl _) m
  · split at m
    · exact one (fun _ => List.Subset.refl _) m
    · exact one (fun _ => List.Subset.refl _) m
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact List.subset_append_left ..
theorem frozen_look (q : Prog (RingCall G) RingCall.Reply Bool) : ∀ σ : Seen G, p.1 ∈ σ.s.down ∨ p.2 ∈ σ.s.down →
    val (look k g) (finL p) q σ ≤ finL p true σ := by
  induction q with
  | ret a => exact fun σ _ => (val_ret ..).le
  | draw d f ih => exact fun σ h => by rw [val_draw]; exact (avg_mono _ fun b => ih b σ h).trans (avg_const ..).le
  | ask x f ih =>
    intro σ h; rw [val_ask]
    refine (avg_le_avg fun r m => ?_).trans (avg_const _ (finL p true σ)).le
    unfold look at m; rw [fixed_map] at m
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    have d : p.1 ∈ u.2.down ∨ p.2 ∈ u.2.down := h.imp (answer_down hu ·) (answer_down hu ·)
    refine (ih _ _ d).trans_eq ?_
    exact congrArg (fun z => indB (decide (Found p z))) (if_pos d)
theorem frozen_solve (q : Prog (RingCall G) RingCall.Reply Bool) :
    val (solve k p g) (finR p) q ((s, y, l, true), t) = indB (decide (Found p (s, l))) := by
  induction q with
  | ret a => exact val_ret ..
  | draw d f ih => rw [val_draw, funext ih]; exact avg_const ..
  | ask x f ih => rw [val_ask, solve_stop (.inl rfl), avg_pure]; exact ih _

/-- The watched ring and the solver, before the stop. -/
structure Rel (k : Kit G) (p : Party G × Party G) (w : Party G → Dig) (σ : Seen G) (t : Chal) : Prop where
  seeds : σ.s.seeds = update w p.2 (t.1 ())
  up : ¬ (p.1 ∈ σ.s.down ∨ p.2 ∈ σ.s.down)
  snap : σ.snap p = (σ.s, σ.l.map (·.1))
  count : t.2.length = σ.s.made.countP fun c => c.sender = p.1 ∧ c.host = p.2
  listed : ∀ ct, ((), ct) ∈ t.2 → ∃ c ∈ σ.s.made, c.host = p.2 ∧ c.ct = ct
def held (k : Kit G) (p : Party G × Party G) (w : Party G → Dig) (σ : Seen G) (t : Chal) : Sol G :=
  ((strip p w σ.s, (k.K.gen (t.1 ())).1, σ.l.map (·.1), false), t)
theorem Rel.after (r : Rel k p w σ t) (x : RingCall G) {s' : Ring G} {t' : Chal} (a : s'.seeds = σ.s.seeds) (b : ¬ (p.1 ∈ s'.down ∨ p.2 ∈ s'.down))
    (c : t'.1 = t.1) (d : t'.2.length = s'.made.countP fun c => c.sender = p.1 ∧ c.host = p.2)
    (e : ∀ ct, ((), ct) ∈ t'.2 → ∃ c ∈ s'.made, c.host = p.2 ∧ c.ct = ct) : Rel k p w (σ.after k x s') t' :=
  ⟨by rw [c]; exact a.trans r.seeds, b, if_neg b, d, e⟩
theorem follow (sz : ∀ y m, (k.K.enc y m).1.length = 1568) (q : Prog (RingCall G) RingCall.Reply Bool) : ∀ L σ t, RingFair L q → Rel k p w σ t →
    val (look k g) (finL p) q σ ≤ val (solve k p g) (finR p) q (held k p w σ t) := by
  induction q with
  | ret a =>
    intro L σ t _ r; rw [val_ret, val_ret]; unfold finL finR held; dsimp only
    rw [r.snap, decide_eq_decide.2 strip_found]
  | draw d f ih => intro L σ t fair r; rw [val_draw, val_draw]; exact avg_le_avg fun b m => ih b L σ t (fair b m) r
  | ask x f ih =>
    intro L σ t fair r
    rw [val_ask, val_ask]; unfold held
    cases x with
    | ask key z =>
      rw [look_ask, solve_ask, avg_pure, avg_pure, strip_point]
      exact ih _ _ _ _ (fair.2 _ trivial) (r.after _ rfl r.up rfl r.count r.listed)
    | mine n z =>
      rw [look_mine, solve_mine, avg_pure, avg_pure, strip_under]
      exact ih _ _ _ _ (fair.2 _ trivial) (r.after _ rfl r.up rfl r.count r.listed)
    | theirs h ct z =>
      cases e : σ.s.made.findIdx? fun c => (true : Bool) ∧ c.host = h ∧ c.ct = ct with
      | some n =>
        rw [look_table e, solve_table ((strip_find h ct).trans e), avg_pure, avg_pure, strip_under]
        refine (ih _ _ _ _ (fair.2 _ trivial) (r.after _ rfl r.up rfl r.count r.listed)).trans_eq ?_
        unfold held Seen.after pointOf; dsimp only; rw [e]; rfl
      | none =>
        have back : val (solve k p g) (finR p) (f (cellOf g (σ.s.point true (σ.s.decaps k h ct) z)))
            (held k p w (σ.after k (.theirs h ct z) (tries σ.s h ct)) t) = val (solve k p g) (finR p) (f (cellOf g (σ.s.point true (σ.s.decaps k h ct) z)))
            ((tries (strip p w σ.s) h ct, (k.K.gen (t.1 ())).1, σ.s.point true (σ.s.decaps k h ct) z :: σ.l.map (·.1), false), t) := by
          unfold held Seen.after pointOf; dsimp only; rw [e]; rfl
        have go := (ih _ _ _ _ (fair.2 (cellOf g (σ.s.point true (σ.s.decaps k h ct) z)) trivial)
          (r.after (.theirs h ct z) (s' := tries σ.s h ct) rfl r.up rfl r.count r.listed)).trans_eq back
        rw [look_dec e, avg_pure]
        by_cases hh : h = p.2
        · subst hh
          have new : ((), ct) ∉ t.2 := fun m => by
            obtain ⟨c, hc, u⟩ := r.listed ct m
            simpa [u] using List.findIdx?_eq_none_iff.1 e c hc
          have key : σ.s.decaps k p.2 ct = List.ofFn (k.K.dec (k.K.gen (t.1 ())).2 ct) := by unfold Ring.decaps; rw [r.seeds, update_self]
          rw [solve_dec ((strip_find _ ct).trans e) new, avg_pure, strip_point, ← key]
          exact go
        · have key : (strip p w σ.s).decaps k h ct = σ.s.decaps k h ct := by unfold Ring.decaps; rw [r.seeds, update_of_ne hh]; rfl
          rw [solve_other ((strip_find _ ct).trans e) hh, avg_pure, strip_point, key]
          exact go
    | fall h =>
      rw [look_fall, avg_pure]
      by_cases hh : h = p.1 ∨ h = p.2
      · have d : p.1 ∈ (fell σ.s h).down ∨ p.2 ∈ (fell σ.s h).down := hh.imp (fun u => by simp [fell, u]) fun u => by simp [fell, u]
        rw [solve_stop (.inr (hh.imp (congrArg _) (congrArg _))), avg_pure, frozen_solve, decide_eq_decide.2 strip_found]
        refine (frozen_look _ _ d).trans_eq ?_
        exact congrArg (fun z => indB (decide (Found p z))) ((if_pos d).trans r.snap)
      · obtain ⟨a, b⟩ := not_or.1 hh
        have sd : (strip p w σ.s).seeds h = σ.s.seeds h := by rw [r.seeds, update_of_ne b]; rfl
        rw [solve_fall a b, avg_pure, strip_coins a, strip_fell, sd]
        refine ih _ _ _ _ (fair.2 _ trivial) (r.after _ rfl ?_ rfl r.count r.listed)
        have := r.up
        simp only [fell, List.mem_append, List.mem_singleton, not_or] at this ⊢
        exact ⟨⟨this.1, Ne.symm a⟩, this.2, Ne.symm b⟩
    | enc a h c =>
      obtain rfl : c = none := fair.1
      by_cases may : σ.s.May k a h
      swap
      · rw [look_shut may, solve_shut (mt (strip_may a h).1 may), avg_pure, avg_pure]
        exact ih _ _ _ _ (fair.2 _ nofun) (r.after _ rfl r.up rfl r.count r.listed)
      rw [look_enc may, avg_bind']
      by_cases hp : (a, h) = p
      · obtain ⟨rfl, rfl⟩ : a = p.1 ∧ h = p.2 := Prod.mk.inj hp
        rw [solve_plant ((strip_may _ _).2 may) (r.count ▸ may.2.2.2.2), avg_bind', Shared.Gauss.Tool.Hyb.avg_prod]
        refine avg_mono _ fun m => ?_
        have sd : σ.s.seeds p.2 = t.1 () := by rw [r.seeds, update_self]
        dsimp only
        rw [avg_const, avg_pure, avg_pure, sd, strip_length]
        refine (ih _ _ _ (t.1, t.2 ++ [((), (k.K.enc (k.K.gen (t.1 ())).1 m).1)]) (fair.2 (some ((k.K.enc (k.K.gen (t.1 ())).1 m).1, σ.s.made.length)) fun y hy => by cases hy; exact sz ..)
          (r.after (.enc p.1 p.2 none) (s' := { σ.s with made := σ.s.made ++ [⟨p.1, p.2, _, List.ofFn (k.K.enc (k.K.gen (t.1 ())).1 m).2, List.ofFn m⟩] })
            rfl r.up rfl (by simp [r.count]) fun ct u => ?_)).trans_eq ?_
        · rcases List.mem_append.1 u with u | u
          · obtain ⟨c, hc, v⟩ := r.listed ct u; exact ⟨c, List.mem_append_left _ hc, v⟩
          · cases List.mem_singleton.1 u; exact ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), rfl, rfl⟩
        · unfold held Seen.after strip; dsimp only [pointOf]; simp [blank]
      · rw [solve_own ((strip_may _ _).2 may) hp, avg_bind']
        refine avg_mono _ fun m => ?_
        have pk : (if h = p.2 then (k.K.gen (t.1 ())).1 else (k.K.gen ((strip p w σ.s).seeds h)).1) = (k.K.gen (σ.s.seeds h)).1 := by
          rw [r.seeds]; split_ifs with u
          · rw [u, update_self]
          · rw [update_of_ne u]; rfl
        dsimp only
        rw [avg_pure, avg_pure, pk, strip_length]
        have ne : ¬ (a = p.1 ∧ h = p.2) := fun u => hp (Prod.ext u.1 u.2)
        refine (ih _ _ _ t (fair.2 (some ((k.K.enc (k.K.gen (σ.s.seeds h)).1 m).1, σ.s.made.length)) fun y hy => by cases hy; exact sz ..)
          (r.after (.enc a h none) (s' := { σ.s with made := σ.s.made ++ [⟨a, h, _, List.ofFn (k.K.enc (k.K.gen (σ.s.seeds h)).1 m).2, List.ofFn m⟩] })
            rfl r.up rfl (by simp [r.count, ne]) fun ct u => ?_)).trans_eq ?_
        · obtain ⟨c, hc, v⟩ := r.listed ct u; exact ⟨c, List.mem_append_left _ hc, v⟩
        · unfold held Seen.after strip; dsimp only [pointOf]; simp [blank, hp]

theorem fixed_inl {β : Type} (q : Prog PairPoint (fun _ => Stream) β) :
    fixed g (q.via fun z => (id <$> call (Sum.inl z : PairPoint ⊕ Empty) : Prog _ (Two (fun _ : PairPoint => Stream) Nothing) Stream)) =
      fixed (cellOf g) q := by
  induction q with
  | ret a => rfl
  | draw d f ih => exact congrArg _ (funext ih)
  | ask z f ih => exact ih _
theorem pure_true (b : Bool) : (PMF.pure b : PMF Bool) true = indB b := by cases b <;> simp [indB]
theorem avg_unit {i : Fintype (Unit → Dig)} (F : Dig → ℝ≥0∞) : avg (@unif (Unit → Dig) i _) (fun x => F (x ())) = avg (unif Dig) F := by
  obtain rfl : i = Pi.instFintype := Subsingleton.elim ..
  refine (Shared.Gauss.Tool.Hyb.avg_update (d := inferInstance) () _).symm.trans ?_
  exact congrArg _ (funext fun d => by simp only [update_self]; exact avg_const ..)
theorem lazy_le_of {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {q q' : Prog Z V Bool}
    (h : ∀ g, fixed g q true ≤ fixed g q' true) : lazy ν q (fun _ => none) true ≤ lazy ν q' (fun _ => none) true := by
  simpa [lazy_pure] using Hop.lazy_le ν q q' (pure false) 1 0 fun g => (h g).trans (by rw [one_mul, add_zero]; exact le_self_add)
theorem fixed_play {I Q α Z σ : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (l : α → σ → Prog Z V Bool) (A : I → Prog Q R α) : fixed g (Hop.play f h l A) true = avg (fixed g f) fun y =>
      val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) (A y.1) y.2 := by
  rw [Hop.play, fixed_bind, Hop.bind_true]; exact congrArg _ (funext fun y => Hop.fixed_run ..)
end Plant
open Plant in
theorem planted : Planted := fun G k B sz fair p => by
  have : ∀ z : PairPoint ⊕ Empty, Countable (Two (fun _ : PairPoint => Stream) Nothing z) := fun z => by cases z <;> infer_instance
  rw [game_eq, Hop.comp_on, Hop.chance_on, watch, Hop.chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← Hop.Moment.tables.1 PairPoint (PairPoint ⊕ Empty) Bool (fun _ => Stream) (Two (fun _ => Stream) Nothing) (fun _ => unif _)
    (laws (toKem k p).ν fun e => e.elim) Sum.inl (fun _ => id) _ Sum.inl_injective fun _ => PMF.map_id _]
  refine lazy_le_of _ fun g => ?_
  rw [fixed_inl, fixed_play]
  refine le_trans ?_ (fixed_play (Z := PairPoint ⊕ Empty) (V := Two (fun _ => Stream) Nothing) g ..).ge
  have l : (fun (a : Bool) (σ : Seen G) => fixed (cellOf g) (pure (decide (Found p (σ.snap p))) : Prog PairPoint (fun _ => Stream) Bool) true) = finL p :=
    funext fun _ => funext fun _ => pure_true _
  have r : (fun (a : Bool) (s : Sol G) => fixed g ((((toKem k p).last a s.1).serve (Hop.under (toKem k p).V (chalHost k)) s.2) >>= fun r =>
      second (pure r.1)) true) = finR p := funext fun _ => funext fun _ => (pure_true _).trans (congrArg indB (decide_eq_decide.2 Iff.rfl))
  have e : ∃ μ : PMF (Unit → Dig), (∀ F : Dig → ℝ≥0∞, avg μ (fun x => F (x ())) = avg (unif Dig) F) ∧
      fixed g (second (chalFirst k Unit) >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$>
        ((toKem k p).first y.1).serve (Hop.under (toKem k p).V (chalHost k)) y.2) = μ.bind fun d => (unif (Party G → Dig)).bind fun w =>
        .pure (update (fun h => (k.K.gen (w h)).1) p.2 (k.K.gen (d ())).1, (({ seeds := w }, (k.K.gen (d ())).1, [], false), d, [])) :=
    ⟨_, avg_unit, rfl⟩
  obtain ⟨μ, unit, e⟩ := e
  let start (x : Party G → Dig) : Seen G := ⟨{ seeds := x }, [], fun _ => ({ seeds := x }, [])⟩
  let V (x : Party G → Dig) := val (look k g) (finL p) (B fun h => (k.K.gen (x h)).1) (start x)
  refine le_trans (b := avg (unif (Party G → Dig)) V) (le_of_eq ?_) ?_
  · rw [l]; exact (avg_bind' ..).trans (congrArg _ (funext fun x => avg_pure ..))
  refine le_trans ?_ (le_of_eq (congrArg₂ (fun (μ : PMF ((Party G → Bytes) × Sol G)) (fin : Bool → Sol G → ℝ≥0∞) => avg μ fun y => val (solve k p g) fin (B y.1) y.2) e r).symm)
  rw [avg_bind', ← Shared.Gauss.Tool.Hyb.avg_update (d := inferInstance) p.2, ← unit]
  refine avg_mono _ fun d => ?_
  rw [avg_bind']
  refine avg_mono _ fun w => ?_
  rw [avg_pure]
  have keys : (fun h => (k.K.gen (update w p.2 (d ()) h)).1) = update (fun h => (k.K.gen (w h)).1) p.2 (k.K.gen (d ())).1 := by
    funext j
    by_cases u : j = p.2
    · subst u; simp
    · simp [update_of_ne u]
  unfold V; rw [keys]
  exact follow (w := w) sz _ [] (start (update w p.2 (d ()))) (d, []) (fair _) ⟨rfl, by simp [start], rfl, rfl, nofun⟩
end MoulinHelped.Adaptive.OnBytes.Linking.Rg
