import Seed.Proof.PhaseLift
import Seed.Proof.PhaseKemLocal
import Seed.Proof.PhaseBlame

/-! # A round under other digests, which agree where the round reads them -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Wrap
open Classical Finset _root_.Seed _root_.Seed.Phase
variable {F : Type} [Field F] {τ : Types}

/-- The plan q with the digests and the KEM of o. -/
abbrev mix (q o : Plan F τ) : Plan F τ := { q with
  run := o.run, part := o.part, id := o.id, junk := o.junk, junky := o.junky, counted := o.counted, slice := o.slice
  read := o.read, go := o.go, kem := o.kem }

variable {q o : Plan F τ} {H H' : Tables F τ} {e e' : Env F τ} {m : Member F τ} {a : F → Shares F τ} {b : τ.V → F}

/-- What a round before the replay reads of the digests. -/
structure Steady (q o : Plan F τ) (H H' : Tables F τ) (e e' : Env F τ) (m : Member F τ)
    (x : Step → F → Option (Got F τ)) : Prop where
  me : e'.me = e.me
  run : runOf (mix q o) m = runOf q m
  id : ∀ i, ∀ d ∈ m.held i, o.id (runOf q m) i d = q.id (runOf q m) i d
  counted : countedOf (mix q o) m = countedOf q m
  go : o.go (countedOf q m) (m.squares.getD 0) = q.go (countedOf q m) (m.squares.getD 0)
  go' : o.go (countedOf q m) ((m.squares <|> decoded q m x).getD 0) =
    q.go (countedOf q m) ((m.squares <|> decoded q m x).getD 0)
  key : m.last = some .join → myKey (mix q o) H' e' m = myKey q H e m
  part : ∀ s ∈ m.last, ∀ i d y u, x s i = some (.deal d, y, u) → o.part y = q.part y
  slice : ∀ s ∈ m.last, ∀ i d y u, x s i = some (.spread d, y, u) → o.slice u = q.slice u
  junky : o.junky = q.junky
  keys : m.last = some .spreadKeys → ∀ i d y z, x .spreadKeys i = some (.spreadKeys d, y, some z) →
    o.slice (some z) = q.slice (some z)

theorem context_mix (h1 : runOf (mix q o) m = runOf q m) (h2 : countedOf (mix q o) m = countedOf q m)
    (h3 : o.go (countedOf q m) (m.squares.getD 0) = q.go (countedOf q m) (m.squares.getD 0)) (s : Step) :
    context (mix q o) m s = context q m s := by
  cases s <;> simp only [context, h1, h2, h3] <;> rfl
theorem Steady.noted {y} (h : Steady q o H H' e e' m y) (x : Inbox F τ) : Steady q o H H' e e' (noted q m x) y := by
  obtain ⟨s, t, k⟩ := noted_is (q := q) (m := m) x
  rw [k]
  exact ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11⟩

/-- The state with the points that its statement names. -/
def mend (m : Member F τ) : Option (Post F τ) → Member F τ
  | some (_, .state x, _) => { m with shares := fun l => if ∃ d, x l = some (true, d) then some 0 else none }
  | _ => m
/-- The second side moves, and its state with the points that the first side's post names differs in points alone. -/
def Beside (u v : Out F τ) : Prop :=
  ∀ n y, u = some (n, y) → ∃ n' y', v = some (n', y') ∧ ∃ a b, mend n' y = lift a b n

theorem follow_mix {x} (h : Steady q o H H' e e' m x) : Beside (follow q e m x) (follow (mix q o) e' (lift a b m) x) := by
  intro n y k
  unfold follow at k ⊢
  rw [show votes (mix q o) (lift a b m) x none = votes q m x none from rfl,
    show ((lift a b m).squares <|> decoded (mix q o) (lift a b m) x) = (m.squares <|> decoded q m x) from rfl]
  have g := h.go'
  split_ifs at k ⊢
  · cases k; exact ⟨_, _, rfl, a, b, rfl⟩
  generalize (m.squares <|> decoded q m x) = u at k g ⊢
  rw [show (lift a b m).values = m.values.map (· + b) from rfl]
  rcases hv : m.values with _ | v <;> rw [hv] at k
  · cases k; exact ⟨_, _, rfl, a, b, rfl⟩
  rcases u with _ | u
  · cases k; exact ⟨_, _, rfl, a, b, rfl⟩
  dsimp only [Option.map_some] at k ⊢
  rw [show countedOf (mix q o) (lift a b m) = countedOf q m from h.counted,
    show (mix q o).go (countedOf q m) u = q.go (countedOf q m) u from g,
    show ∀ g, votes (mix q o) (lift a b m) x g = votes q m x g from fun _ => rfl]
  split_ifs at k ⊢ <;> cases k
  · exact ⟨_, _, rfl, a, b, by simp only [mend, lift, hv, Option.map_some]⟩
  · exact ⟨_, _, rfl, a, b, by simp only [mend, lift, hv, Option.map_some]⟩

theorem lacking_mix {x s} (h : Steady q o H H' e e' m x) (hl : m.last = some s) :
    Lacking (mix q o) e' (lift a b m) x s ↔ Lacking q e m x s := by
  refine exists_congr fun j => and_congr_right fun _ => ?_
  rcases k : x s j with _ | ⟨u, y, c⟩
  · rfl
  cases u <;> try rfl
  · dsimp only; rw [h.part s hl _ _ _ _ k, h.me]
  · dsimp only [Came]; rw [h.slice s hl _ _ _ _ k, h.me, h.junky]

theorem round_mix {x : Inbox F τ} (h : Steady q o H H' e e' m (view q m x).1) (hr : m.last ≠ some .reveal) :
    Beside (round q H e m x) (round (mix q o) H' e' (lift a b m) x) := by
  intro n y k
  have cx : context (mix q o) (lift a b m) = context q m := funext (context_mix (m := m) h.run h.counted h.go)
  rcases hl : m.last with _ | s
  · unfold Phase.round at k ⊢
    rw [show (lift a b m).last = none from hl]
    rw [hl] at k
    unfold join at k ⊢
    dsimp only at k ⊢
    split_ifs at k with c
    cases k
    rw [if_pos (by rw [h.me]; exact c)]
    exact ⟨_, _, rfl, a, b, rfl⟩
  have en : noted (mix q o) (lift a b m) x = lift a b (noted q m x) := by
    unfold Phase.noted
    rw [show (lift a b m).last = some s from hl, hl, cx]
    dsimp only
    rw [apply_ite (lift a b)]
    rfl
  have ev : view (mix q o) (lift a b m) x = view q m x := by unfold view; rw [cx]
  rw [round_core hl] at k
  rw [round_core (m := lift a b m) hl, en, ev]
  replace hl : (noted q m x).last = some s := by
    obtain ⟨_, _, k⟩ := noted_is (q := q) (m := m) x
    rw [k]; exact hl
  replace hr : s ≠ .reveal := fun c => hr (by
    obtain ⟨_, _, k⟩ := noted_is (q := q) (m := m) x
    rw [k] at hl; rw [← c]; exact hl)
  replace h := h.noted x
  generalize (view q m x).1 = X at h k ⊢
  generalize noted q m x = m at h hl k ⊢
  unfold core at k ⊢
  rw [show (mix q o).timely = q.timely from rfl]
  simp only [lacking_mix h hl]
  split_ifs at k ⊢
  · exact follow_mix h n y k
  cases s <;> dsimp only at k ⊢
  case reveal => exact absurd rfl hr
  case «show» => cases k
  case decide => exact follow_mix h n y k
  case gather =>
    unfold Phase.decide at k ⊢
    rw [show decoded (mix q o) (lift a b m) X = decoded q m X from rfl]
    split at k
    · cases k; exact ⟨_, _, rfl, a, b, rfl⟩
    · split_ifs at k with c
      · rw [if_pos (by exact c)]; exact follow_mix h n y k
      · rw [if_neg (by exact c)]; cases k; exact ⟨_, _, rfl, a, b, rfl⟩
  case join =>
    unfold Phase.deal at k ⊢
    have hk : (keyPair (mix q o) H' (nameOf (mix q o) (lift a b m)) e'.me (seedOf (mix q o) e' (lift a b m))).1 =
      (keyPair q H (nameOf q m) e.me (seedOf q e m)).1 := h.key hl
    rw [hk, h.me, show joinsIn (mix q o) (lift a b m) X = joinsIn q m X from rfl]
    split_ifs at k with c d <;> cases k
    · rw [if_pos (by exact c)]; exact ⟨_, _, rfl, a, b, rfl⟩
    · rw [if_neg (by exact c), if_pos d]; exact ⟨_, _, rfl, a, b, rfl⟩
    · rw [if_neg (by exact c), if_neg d]; exact ⟨_, _, rfl, a, b, rfl⟩
  case deal =>
    cases k
    refine ⟨_, _, rfl, fun i => - ((receive q H e m X i).bind (·.2.1)).getD 0, b, ?_⟩
    have e1 : ∀ i, (receive (mix q o) H' e' (lift a b m) X i).map (·.1) = (receive q H e m X i).map (·.1) := fun i => by
      unfold receive
      rw [show active (mix q o) (lift a b m) = active q m from rfl]
      by_cases c : i ∉ active q m
      · rw [if_pos c, if_pos c]
      rw [if_neg c, if_neg c]
      split
      · split_ifs <;> rfl
      · rfl
    have e2 : ∀ i, ∀ r ∈ receive q H e m X i, r.2.2 = false → r.2.1 = none := fun i r hr c => by
      unfold receive at hr
      by_cases k : i ∉ active q m
      · rw [if_pos k] at hr; cases hr
      rw [if_neg k] at hr
      split at hr
      · split_ifs at hr <;> cases hr <;> first | rfl | cases c
      · cases hr
    simp only [mend, e1]
    unfold lift
    congr 1
    funext i
    dsimp only
    have t : ∀ r : Option (Dealing F τ × Option (Shares F τ) × Bool), (∀ u ∈ r, u.2.2 = false → u.2.1 = none) →
        ((∃ d, (r.bind fun r => if r.2.2 = true then some (r.2.1.isSome, q.id (runOf q m) i r.1) else none) =
          some (true, d)) ↔ (r.bind (·.2.1)).isSome) := by
      rintro (_ | ⟨d, p, c⟩) k
      · simp
      have := k _ rfl
      cases c <;> cases p <;> simp_all
    rw [if_congr (t _ (e2 i)) rfl rfl]
    cases (receive q H e m X i).bind (·.2.1) <;> simp
  case state =>
    unfold Phase.spread at k ⊢
    have : AllSaid (mix q o) (lift a b m) X ↔ AllSaid q m X := by
      refine forall₂_congr fun i _ => and_congr (by simp only [lift, Option.isSome_map]) (exists_congr fun d =>
        and_congr_right fun hd => ?_)
      rw [show runOf (mix q o) (lift a b m) = runOf q m from h.run, show (mix q o).id (runOf q m) i d = _ from h.id i d hd]
      rfl
    by_cases c : AllSaid q m X
    · rw [if_pos (by exact this.2 c)]
      rw [if_pos (by exact c)] at k
      cases k
      refine ⟨_, _, rfl, a, valuesOf q (active q m) (lift a b m).shares - valuesOf q (active q m) m.shares, ?_⟩
      simp only [mend, lift, Option.map_some, add_sub_cancel]
      rfl
    · rw [if_neg (by exact fun d => c (this.1 d))]
      rw [if_neg (by exact c)] at k
      cases k; exact ⟨_, _, rfl, a, b, rfl⟩
  case spread => cases k; exact ⟨_, _, rfl, a, b, rfl⟩
  case digits =>
    unfold spreadKeys at k ⊢
    obtain ⟨W, h1, k⟩ := Option.bind_eq_some_iff.1 k
    obtain ⟨v, h2, k⟩ := Option.bind_eq_some_iff.1 k
    obtain ⟨u, h3, k⟩ := Option.bind_eq_some_iff.1 k
    cases k
    rw [show active (mix q o) (lift a b m) = active q m from rfl, show (mix q o).decDigits _ = some W from h1, show (lift a b m).values = some (v + b) by simp [lift, h2],
      show (lift a b m).squares = some u from h3]
    exact ⟨_, _, rfl, a, b, by simp only [mend, lift, h2, h3, Option.map_some]⟩
  case spreadKeys =>
    have : keySlicesIn (mix q o) e' (lift a b m) X = keySlicesIn q e m X := funext fun j => by
      unfold keySlicesIn
      refine ite_congr rfl (fun _ => ?_) fun _ => rfl
      split
      · rename_i d p c k
        rcases c with _ | z
        · rfl
        · simp only [Option.filter_some, h.keys hl _ _ _ _ k, h.me]
      · rfl
    change (if ¬ q.timely ∧ q.decCol m.squares (keySlicesIn q e m X) = none then _ else _) = _ at k
    change ∃ n' y', (if ¬ q.timely ∧ q.decCol m.squares (keySlicesIn (mix q o) e' (lift a b m) X) = none then _ else _) = _ ∧ _
    rw [this]
    split_ifs at k ⊢
    cases k
    exact ⟨_, _, rfl, a, b, rfl⟩
  case gatherKeys =>
    unfold «show» at k ⊢
    obtain ⟨W, h1, k⟩ := Option.bind_eq_some_iff.1 k
    obtain ⟨u, h2, k⟩ := Option.bind_eq_some_iff.1 k
    obtain ⟨w, h3, k⟩ := Option.bind_eq_some_iff.1 k
    cases k
    rw [show active (mix q o) (lift a b m) = active q m from rfl, show (lift a b m).squares = m.squares from rfl,
      show (mix q o).decCol _ _ = some W from h1, h2,
      show (lift a b m).digits = some w from h3]
    exact ⟨_, _, rfl, a, b, by simp only [mend, lift, h2, h3]⟩

/-! ## Late posts -/

variable {x x' : Inbox F τ}
theorem note_seen (c s) {t} (h : t ≠ s) : (note q m x c s).seen t = m.seen t := Function.update_of_ne h ..
theorem late_seen (c s) {t} (h : t ≠ s) : (late q m x c s).seen t = m.seen t := by
  unfold late
  split_ifs
  exacts [note_seen c s h, rfl]
theorem under_fst {s} (h : x'.1 s = x.1 s) (c) : (under x' c).1 s = (under x c).1 s := by simp only [under, h]
theorem late_seen_congr {n n' : Member F τ} (h1 : n'.out = n.out) {s} (h2 : n'.seen s = n.seen s) (h : x'.1 s = x.1 s) (c) :
    (late (mix q o) n' x' c s).seen s = (late q n x c s).seen s := by
  have ha : active (mix q o) n' = active q n := by unfold active; rw [h1]
  unfold late
  rw [ha, under_fst h, h2]
  split_ifs
  · simp only [note, Function.update_self, ha, under_fst h, h2]
  · exact h2
theorem early_is (q : Plan F τ) (m : Member F τ) (x : Inbox F τ) :
    ∃ s t, early q m x = { m with seen := s, twice := t } ∧ s .deal = m.seen .deal := by
  obtain ⟨s, t, k⟩ := late_eq q m x (.name (nameOf q m)) .join
  refine ⟨_, _, by rw [early, k]; rfl, ?_⟩
  have := (note_seen (q := q) (m := late q m x (.name (nameOf q m)) .join) (x := x) (.name (nameOf q m)) .decide
    (t := .deal) nofun).trans (late_seen _ _ nofun)
  rw [k] at this
  exact this
theorem rest_is (q : Plan F τ) (m : Member F τ) (x : Inbox F τ) : ∃ s t, rest q m x = { m with seen := s, twice := t } ∧
    s .deal = (late q m x (.run (runOf q m)) .deal).seen .deal := by
  have k : (rest q m x).seen .deal = (late q m x (.run (runOf q m)) .deal).seen .deal := by
    unfold rest
    dsimp only
    rw [note_seen _ .gather (t := .deal) nofun, late_seen _ .spread (t := .deal) nofun,
      late_seen _ .state (t := .deal) nofun]
  refine ⟨_, (rest q m x).twice, ?_, k⟩
  unfold rest
  obtain ⟨a3, b3, e3⟩ := late_eq q m x (.run (runOf q m)) .deal
  obtain ⟨a4, b4, e4⟩ := late_eq q (late q m x (.run (runOf q m)) .deal) x (.run (runOf q m)) .state
  rw [e4, e3]
  dsimp only
  generalize hp : ({ m with seen := a4, twice := b4 } : Member F τ) = p
  obtain ⟨a5, b5, e5⟩ := late_eq q p x (.counted (recorded q p)) .spread
  rw [e5, ← hp]
  rfl
/-- The joins after the late posts follow from the joins that came. -/
def lateJoins (q : Plan F τ) (m : Member F τ) (x : Inbox F τ) : Option (F → Option τ.EK) :=
  let J := joinsIn q m (under x (.name (nameOf q m))).1
  if m.joins = none ∧ (q.timely ∨ ∃ j ∈ active q m, J j = none) then none else m.joins <|> some J
theorem caught (q : Plan F τ) (m : Member F τ) (x : Inbox F τ) : ∃ s t,
    catchUp q m x = { m with joins := lateJoins q m x, seen := s, twice := t } ∧
    s .deal = if lateJoins q m x = none then m.seen .deal else
      (late q m x (.run (runOf q { m with joins := lateJoins q m x })) .deal).seen .deal := by
  obtain ⟨s, t, k, k'⟩ := early_is q m x
  rw [catchUp_is, k]
  unfold lateJoins
  dsimp only
  change ∃ s' t', (if m.joins = none ∧ (q.timely ∨ ∃ j ∈ active q m, joinsIn q m (under x (.name (nameOf q m))).1 j = none)
    then _ else rest q { m with seen := s, twice := t, joins := m.joins <|> some (joinsIn q m (under x (.name (nameOf q m))).1) } x)
      = _ ∧ _
  split_ifs with c d d
  · exact ⟨s, t, by rw [c.1], k'⟩
  · exact absurd rfl d
  · cases h : m.joins <;> rw [h] at d <;> cases d
  · obtain ⟨s', t', e, e'⟩ := rest_is q
      { m with seen := s, twice := t, joins := m.joins <|> some (joinsIn q m (under x (.name (nameOf q m))).1) } x
    refine ⟨s', t', e, e'.trans ?_⟩
    refine late_seen_congr (q := q) (o := q) (n := m) (s := .deal) ?_ ?_ rfl _
    exacts [rfl, k']
theorem lateJoins_congr (h : x'.1 .join = x.1 .join) : lateJoins (mix q o) m x' = lateJoins q m x := by
  have : joinsIn (mix q o) m (under x' (.name (nameOf (mix q o) m))).1 = joinsIn q m (under x (.name (nameOf q m))).1 := by
    unfold joinsIn
    rw [under_fst h]
    rfl
  unfold lateJoins
  rw [this]
  rfl
theorem frame_caught (h : x'.1 .join = x.1 .join) :
    frameOf (mix q o) (catchUp (mix q o) m x') = frameOf q (catchUp q m x) := by
  obtain ⟨_, _, k, -⟩ := caught q m x
  obtain ⟨_, _, k', -⟩ := caught (mix q o) m x'
  rw [k, k', lateJoins_congr h]
  rfl
theorem deals_caught (h : x'.1 .join = x.1 .join) (h' : x'.1 .deal = x.1 .deal)
    (hr : o.run (nameOf q m) (frameOf q (catchUp q m x)).joins = runOf q (catchUp q m x)) :
    (catchUp (mix q o) m x').seen .deal = (catchUp q m x).seen .deal := by
  obtain ⟨_, _, k, e⟩ := caught q m x
  obtain ⟨_, _, k', e'⟩ := caught (mix q o) m x'
  rw [k] at hr
  rw [k, k']
  dsimp only
  rw [e, e', lateJoins_congr h,
    show runOf (mix q o) { m with joins := lateJoins q m x } = runOf q { m with joins := lateJoins q m x } from hr]
  exact ite_congr rfl (fun _ => rfl) fun _ => late_seen_congr rfl rfl h' _
theorem recorded_same {n n' : Member F τ} (h1 : frameOf q n' = frameOf q n) (h2 : n'.seen .deal = n.seen .deal) :
    recorded q n' = recorded q n := by
  unfold recorded runOf
  rw [h1, h2, show active q n' = active q n from congrArg (·.active) h1]
theorem catchUp_mix (hr : runOf (mix q o) (catchUp q m x) = runOf q (catchUp q m x))
    (hc : recorded (mix q o) (catchUp q m x) = recorded q (catchUp q m x)) : catchUp (mix q o) m x = catchUp q m x := by
  rw [catchUp_is, catchUp_is] at *
  rw [show early (mix q o) m x = early q m x from rfl]
  generalize early q m x = k at *
  dsimp only at *
  rw [show joinsIn (mix q o) k (under x (.name (nameOf (mix q o) k))).1 = joinsIn q k (under x (.name (nameOf q k))).1 from rfl]
  split_ifs at hr hc ⊢ with c d d
  · rfl
  · exact absurd c d
  · exact absurd d c
  generalize ({ k with joins := _ } : Member F τ) = n at *
  obtain ⟨s, t, e, e'⟩ := rest_is q n x
  have e1 : runOf (mix q o) n = runOf q n := by rw [e] at hr; exact hr
  have p : ∀ w : Plan F τ, recorded (mix q w) (late q (late q n x (.run (runOf q n)) .deal) x (.run (runOf q n)) .state) =
      recorded (mix q w) (rest q n x) := fun w => recorded_same (by
        obtain ⟨a3, b3, e3⟩ := late_eq q n x (.run (runOf q n)) .deal
        obtain ⟨a4, b4, e4⟩ := late_eq q (late q n x (.run (runOf q n)) .deal) x (.run (runOf q n)) .state
        rw [e4, e3, e]; rfl) ((late_seen _ .state (t := .deal) nofun).trans (by rw [e]; exact e'.symm))
  have e2 := (p o).trans (hc.trans (p q).symm)
  unfold rest
  rw [e1]
  dsimp only
  rw [show late (mix q o) = late q from rfl, e2]
  rfl

/-! ## The replay -/

section Replay
variable {fr : Frame F τ} {i j : F} {s : τ.Bs} {sd : F → Option τ.Bs}
/-- Party i deals alike from the seed s. -/
structure Same (q o : Plan F τ) (H H' : Tables F τ) (fr : Frame F τ) (i : F) (s : τ.Bs) : Prop where
  run : fr.run (mix q o) = fr.run q
  capsule : ∀ j, capsule (mix q o) H' fr i s j = capsule q H fr i s j
  stream : ∀ κ j, ∀ c ∈ Phase.capsule q H fr i s j, H'.stream (fr.run q) κ i j c.2 = H.stream (fr.run q) κ i j c.2
  values : H'.values (fr.run q) i s = H.values (fr.run q) i s
  blind : H'.blind (fr.run q) i s = H.blind (fr.run q) i s
theorem Same.streamTo (h : Same q o H H' fr i s) : streamTo (mix q o) H' fr i s = streamTo q H fr i s := by
  funext κ j
  unfold Phase.streamTo
  rw [h.capsule, h.run]
  rcases e : Phase.capsule q H fr i s j with _ | c
  · rfl
  · exact h.stream κ j c e
theorem Same.sharing (h : Same q o H H' fr i s) : sharing (mix q o) H' fr i s = sharing q H fr i s := by
  funext κ x
  unfold Phase.sharing
  rw [h.streamTo, h.run, h.values, h.blind]
  rfl
theorem Same.parts (h : Same q o H H' fr i s) : parts (mix q o) H' fr i s = parts q H fr i s := by
  funext j
  unfold Phase.parts
  rw [h.streamTo, h.sharing, h.capsule]
  rfl
theorem Same.digests (h : Same q o H H' fr i s) (hp : ∀ j, o.part (Phase.parts q H fr i s j) = q.part (Phase.parts q H fr i s j)) :
    (dealing (mix q o) H' fr i s).1 = (dealing q H fr i s).1 := by
  unfold dealing
  rw [h.parts]
  exact funext hp
theorem Same.dealing (h : Same q o H H' fr i s) (hp : ∀ j, o.part (Phase.parts q H fr i s j) = q.part (Phase.parts q H fr i s j))
    (hw : ∀ κ, H'.weigh (fr.run q) κ i (dealing q H fr i s).1 = H.weigh (fr.run q) κ i (dealing q H fr i s).1) :
    dealing (mix q o) H' fr i s = dealing q H fr i s := by
  have e := h.digests hp
  unfold Phase.dealing at e hw ⊢
  dsimp only at e hw ⊢
  rw [e, h.sharing, h.run]
  simp only [hw]
  rfl
theorem trueShare_mix (h : ∀ i, ∀ s ∈ sd i, Same q o H H' (frameOf q m) i s)
    (hd : trueDeal (mix q o) H' m sd = trueDeal q H m sd)
    (hw : ∀ i, ∀ d ∈ trueDeal q H m sd i, ∀ κ, H'.weigh (runOf q m) κ i d.1 = H.weigh (runOf q m) κ i d.1)
    (ho : ∀ i, ∀ s ∈ sd i, ∀ j, ∀ s' ∈ sd j, ∀ c ∈ capsule q H (frameOf q m) i s j, ∀ κ,
      H'.stream (runOf q m) κ i j (o.kem.decaps (keyPair (mix q o) H' (nameOf q m) j s').2 c.1) =
        H.stream (runOf q m) κ i j (q.kem.decaps (keyPair q H (nameOf q m) j s').2 c.1)) :
    trueShare (mix q o) H' m sd = trueShare q H m sd := by
  funext j i
  unfold trueShare
  rcases e : sd i with _ | s
  · rfl
  rcases e' : sd j with _ | s'
  · rfl
  have k := h i s e
  have d : dealing (mix q o) H' (frameOf q m) i s = dealing q H (frameOf q m) i s := by
    have := congrFun hd i
    unfold trueDeal at this
    rw [e] at this
    exact Option.some.inj this
  change (if i = j then some fun κ => (sharing (mix q o) H' (frameOf q m) i s κ i).1 else
    (parts (mix q o) H' (frameOf q m) i s j).bind (checked (mix q o) H' (frameOf q m) i
      (dealing (mix q o) H' (frameOf q m) i s) j s')) = _
  rw [k.sharing, k.parts, d]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  rcases p : parts q H (frameOf q m) i s j with _ | y
  · rfl
  obtain ⟨-, p⟩ := Option.ite_none_right_eq_some.1 p
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 p
  have w := hw i (dealing q H (frameOf q m) i s) (by unfold trueDeal; rw [e]; rfl)
  have t := ho i s e j s' e' c hc
  simp only [Option.bind_some, checked, k.run]
  simp only [show (frameOf q m).run q = runOf q m from rfl, show (frameOf q m).name = nameOf q m from rfl, w, t]
  rfl
theorem replay_mix (hr : runOf (mix q o) m = runOf q m) (hc : recorded (mix q o) m = recorded q m)
    (hk : ∀ i, ∀ s ∈ sd i, (keyPair (mix q o) H' (nameOf q m) i s).1 = (keyPair q H (nameOf q m) i s).1)
    (hd : trueDeal (mix q o) H' m sd = trueDeal q H m sd) (hs : trueShare (mix q o) H' m sd = trueShare q H m sd)
    (hi : ∀ i, ∀ d ∈ trueDeal q H m sd i, o.id (runOf q m) i d = q.id (runOf q m) i d)
    (hl : ∀ j, (sd j).isSome → ∀ r, o.slice (trueSlices q H m sd j r) = q.slice (trueSlices q H m sd j r))
    (hp : o.read (recorded q m) (fun j => if j ∈ active q m then some fun r => q.slice (trueSlices q H m sd j r) else none) =
      trueRead q H m sd) (two) : replay (mix q o) H' m sd two = replay q H m sd two := by
  have e3 : (fun j => (sd j).map fun s => Body.join (F := F) (keyPair (mix q o) H' (nameOf q m) j s).1) =
      fun j => (sd j).map fun s => .join (keyPair q H (nameOf q m) j s).1 := funext fun j => by
    rcases e : sd j with _ | s
    · rfl
    · exact congrArg (fun a => some (Body.join a)) (hk j s e)
  have e4 : trueSlices (mix q o) H' m sd = trueSlices q H m sd := by unfold trueSlices; rw [hs]; rfl
  have e5 : trueId (mix q o) H' m sd = trueId q H m sd := funext fun i => by
    unfold trueId
    rw [hd, hr]
    rcases e : trueDeal q H m sd i with _ | d
    · rfl
    · exact congrArg some (hi i d e)
  have e7 : statements (mix q o) H' m sd = statements q H m sd := by unfold statements; rw [hs, e5]; rfl
  unfold Phase.replay
  rw [hd, hs, e4, e7, hr, hc, show nameOf (mix q o) m = nameOf q m from rfl, e3,
    show active (mix q o) m = active q m from rfl]
  dsimp only
  by_cases w : ∀ j ∈ active q m, ∀ i ∈ active q m, (trueShare q H m sd j i).isSome
  swap
  · rw [if_pos w, if_pos w]; rfl
  have sl : ∀ j ∈ active q m, (fun r => o.slice (trueSlices q H m sd j r)) = fun r => q.slice (trueSlices q H m sd j r) :=
    fun j hj => funext (hl j (by
      have := w j hj j hj
      unfold trueShare at this
      cases e : sd j <;> simp_all))
  have e6 : trueRead (mix q o) H' m sd = trueRead q H m sd := by
    rw [← hp]
    unfold trueRead
    rw [e4, hc]
    exact congrArg _ (funext fun j => ite_congr rfl (fun hj => congrArg some (sl j hj)) fun _ => rfl)
  have e8 : results (mix q o) H' m sd = results q H m sd := by unfold results; rw [e4, e6]; rfl
  have e9 : compare (mix q o) m .spread (.counted (recorded q m)) (fun j =>
      some (.spread fun r => o.slice (trueSlices q H m sd j r))) = compare q m .spread (.counted (recorded q m)) fun j =>
      some (.spread fun r => q.slice (trueSlices q H m sd j r)) := by
    unfold Phase.compare
    refine Prod.ext (filter_congr fun j hj => ?_) (by simp only [reduceCtorEq]; rfl)
    dsimp only
    rw [sl j hj]
  rw [if_neg (not_not.2 w), if_neg (not_not.2 w), e8, e9]
  rfl
theorem blame_mix (hl : m.last = some .reveal) (hc : catchUp (mix q o) m x = catchUp q m x)
    (h : ∀ two, replay (mix q o) H' (catchUp q m x) (seedsIn q m (view q m x).1) two =
      replay q H (catchUp q m x) (seedsIn q m (view q m x).1) two) :
    Beside (round q H e m x) (round (mix q o) H' e' (lift a b m) x) := by
  intro n y k
  have r : ∀ (q : Plan F τ) H e (m : Member F τ), m.last = some .reveal → round q H e m x = blame q H m x :=
    fun q H e m l => by rw [round_core l, core, if_neg (by simp [Step.early]), noted, l]; rfl
  rw [r _ _ _ _ hl] at k
  rw [r _ _ _ (lift a b m) hl]
  have v : verdictOf (mix q o) H' (lift a b m) x = verdictOf q H m x := by
    unfold verdictOf
    rw [catchUp_lift, hc]
    exact h _
  change (if ¬ q.timely ∧ ¬ (verdictOf q H m x).2.2 ⊆ (verdictOf q H m x).1 then pause (catchUp q m x) else
    some (next q m (verdictOf q H m x), none)) = _ at k
  change ∃ n' y', (if ¬ q.timely ∧ ¬ (verdictOf (mix q o) H' (lift a b m) x).2.2 ⊆ (verdictOf (mix q o) H' (lift a b m) x).1
    then pause (catchUp (mix q o) (lift a b m) x) else some (next q m (verdictOf (mix q o) H' (lift a b m) x), none)) = _ ∧ _
  rw [v, catchUp_lift, hc]
  split_ifs at k ⊢ <;> cases k <;> exact ⟨_, _, rfl, a, b, rfl⟩
end Replay

end Refine.Seed.BatchTop.Proof.Wrap
