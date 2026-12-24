import Seed.Proof.PhaseMove
import Seed.Proof.UniqueAlg
/-! # A round reads the KEM, the seeds and the tables at a few places alone -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase
open Classical Finset
variable {F : Type} [Field F] {τ : Types} (q : Plan F τ) (κ : Kem τ.Sd τ.Cn τ.EK τ.DK τ.Ct τ.Key) (H H' : Tables F τ)

abbrev Plan.on : Plan F τ := { q with kem := κ }
/-- Party i streams to j, or j is another party. -/
def Sends (A : Finset F) (i j : F) : Prop := j ≠ i ∨ ∃ b, i ∈ q.streamed A (degree τ b) i
/-- Party i deals alike from the seed s on the first side and from s' on the second. -/
structure Makes (fr : Frame F τ) (i : F) (s s' : τ.Bs) : Prop where
  enc : ∀ j ek, Sends q fr.active i j → fr.joins j = some ek →
    (κ.encaps ek (H'.coins (fr.run q) i s' j)).1 = (q.kem.encaps ek (H.coins (fr.run q) i s j)).1 ∧ ∀ b,
      H'.stream (fr.run q) b i j (κ.encaps ek (H'.coins (fr.run q) i s' j)).2 =
        H.stream (fr.run q) b i j (q.kem.encaps ek (H.coins (fr.run q) i s j)).2
  values : H'.values (fr.run q) i s' = H.values (fr.run q) i s
  blind : H'.blind (fr.run q) i s' = H.blind (fr.run q) i s
/-- Party j takes the same streams from the ciphertext c. -/
def Takes' (fr : Frame F τ) (j : F) (s s' : τ.Bs) (c : τ.Ct) : Prop := ∀ b i,
  H'.stream (fr.run q) b i j (κ.decaps (keyPair (q.on κ) H' fr.name j s').2 c) =
    H.stream (fr.run q) b i j (q.kem.decaps (keyPair q H fr.name j s).2 c)

variable {q κ H H'} {fr : Frame F τ} {i j : F} {s s' : τ.Bs}
theorem Makes.streamTo (h : Makes q κ H H' fr i s s') (b) (hj : Sends q fr.active i j) :
    streamTo (q.on κ) H' fr i s' b j = streamTo q H fr i s b j := by
  unfold Phase.streamTo capsule
  cases e : fr.joins j with
  | none => rfl
  | some ek => exact (h.enc j ek hj e).2 b
theorem Makes.sharing (h : Makes q κ H H' fr i s s') : sharing (q.on κ) H' fr i s' = sharing q H fr i s := by
  funext b x
  refine Uq.through_congr (fun j hj => ite_congr rfl (fun _ => ite_congr rfl (fun _ => rfl) fun _ =>
    Prod.ext h.values h.blind) fun c => h.streamTo b ?_) x
  exact (_root_.em (j = i)).symm.imp_right fun e : j = i => ⟨b, e ▸ (mem_insert.1 hj).resolve_left c⟩
theorem Makes.parts (h : Makes q κ H H' fr i s s') : parts (q.on κ) H' fr i s' = parts q H fr i s := by
  funext j
  unfold Phase.parts
  refine ite_congr rfl (fun c => ?_) fun _ => rfl
  have hj : Sends q fr.active i j := .inl (mem_erase.1 c).1
  simp only [h.streamTo _ hj, h.sharing]
  unfold capsule
  cases e : fr.joins j with
  | none => rfl
  | some ek => exact congrArg some (Prod.ext (h.enc j ek hj e).1 rfl)
theorem Makes.dealing (h : Makes q κ H H' fr i s s') (hw : H'.weigh = H.weigh) :
    dealing (q.on κ) H' fr i s' = dealing q H fr i s := by
  unfold Phase.dealing
  rw [h.parts, h.sharing, hw]
  rfl
theorem Takes'.checked {y : Part F τ} (h : Takes' q κ H H' fr j s s' y.1) (hw : H'.weigh = H.weigh) (d) :
    checked (q.on κ) H' fr i d j s' y = checked q H fr i d j s y := by
  unfold Phase.checked
  have : (fun b => H'.stream (fr.run q) b i j (κ.decaps (keyPair (q.on κ) H' fr.name j s').2 y.1)) =
    fun b => H.stream (fr.run q) b i j (q.kem.decaps (keyPair q H fr.name j s).2 y.1) := funext fun b => h b i
  simp only [hw, show Frame.run (q.on κ) fr = fr.run q from rfl, fun b => congrFun this b]
  rfl

variable {m : Member F τ} {e e' : Env F τ} {x : Inbox F τ}
/-- Both sides replay alike on the seeds sd. -/
def Replays (q : Plan F τ) (κ : Kem τ.Sd τ.Cn τ.EK τ.DK τ.Ct τ.Key) (H H' : Tables F τ) (m : Member F τ)
    (sd : F → Option τ.Bs) : Prop := ∀ i s, sd i = some s →
  (keyPair (q.on κ) H' (nameOf q m) i s).1 = (keyPair q H (nameOf q m) i s).1 ∧ Makes q κ H H' (frameOf q m) i s s ∧
    ∀ j s' c, sd j = some s' → capsule q H (frameOf q m) i s j = some c → Takes' q κ H H' (frameOf q m) j s' s' c.1
theorem Replays.replay {sd} (h : Replays q κ H H' m sd) (hw : H'.weigh = H.weigh) (two) :
    replay (q.on κ) H' m sd two = replay q H m sd two := by
  have e1 : trueDeal (q.on κ) H' m sd = trueDeal q H m sd := funext fun i => by
    unfold trueDeal
    cases e : sd i with
    | none => rfl
    | some s => exact congrArg some ((h i s e).2.1.dealing hw)
  have e2 : trueShare (q.on κ) H' m sd = trueShare q H m sd := funext₂ fun j i => by
    unfold trueShare
    cases e : sd i with
    | none => rfl
    | some s =>
      cases e' : sd j with
      | none => rfl
      | some s' =>
        have k := (h i s e).2.1
        change (if i = j then some fun b => (Phase.sharing (q.on κ) H' (frameOf q m) i s b i).1 else
          (Phase.parts (q.on κ) H' (frameOf q m) i s j).bind (checked (q.on κ) H' (frameOf q m) i
            (Phase.dealing (q.on κ) H' (frameOf q m) i s) j s')) = _
        rw [k.sharing, k.parts, k.dealing hw]
        refine ite_congr rfl (fun _ => rfl) fun _ => ?_
        cases p : Phase.parts q H (frameOf q m) i s j with
        | none => rfl
        | some y =>
          obtain ⟨-, p⟩ := Option.ite_none_right_eq_some.1 p
          obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 p
          exact Takes'.checked (y := (c.1, _)) ((h i s e).2.2 j s' c e' hc) hw _
  have e3 : (fun j => (sd j).map fun s => Body.join (F := F) (keyPair (q.on κ) H' (nameOf q m) j s).1) =
      fun j => (sd j).map fun s => .join (keyPair q H (nameOf q m) j s).1 := funext fun j => by
    cases e : sd j with
    | none => rfl
    | some s => exact congrArg (fun a => some (Body.join a)) (h j s e).1
  have e4 : trueSlices (q.on κ) H' m sd = trueSlices q H m sd := by unfold trueSlices; rw [e2]; rfl
  have e5 : trueId (q.on κ) H' m sd = trueId q H m sd := by unfold trueId; rw [e1]; rfl
  have e6 : trueRead (q.on κ) H' m sd = trueRead q H m sd := by unfold trueRead; rw [e4]; rfl
  have e7 : statements (q.on κ) H' m sd = statements q H m sd := by unfold statements; rw [e2, e5]; rfl
  have e8 : results (q.on κ) H' m sd = results q H m sd := by unfold results; rw [e4, e6]; rfl
  unfold Phase.replay
  rw [e1, e2, e4, e7, e8]
  exact congrArg (fun t : F → Option (Body F τ) => (([(_ ∪ (compare q m .join _ t).1, (compare q m .join _ t).2)] ++
    _).find? (· ≠ (∅, ∅, ∅))).getD (∅, ∅, ∅)) e3

/-! ## The shape of a round -/
def Step.ord : Step → ℕ
  | .join => 1 | .deal => 2 | .state => 3 | .spread => 4 | .gather => 5 | .decide => 6 | .digits => 7
  | .spreadKeys => 8 | .gatherKeys => 9 | .show => 10 | .reveal => 11
def Member.ord (m : Member F τ) : ℕ := (m.last.map Step.ord).getD 0
theorem noted_eq (q : Plan F τ) (m : Member F τ) (x : Inbox F τ) :
    ∃ a b, noted q m x = { m with seen := a, twice := b } := by
  unfold noted
  split
  · split_ifs
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
theorem late_eq (q : Plan F τ) (m : Member F τ) (x : Inbox F τ) (c s) :
    ∃ a b, late q m x c s = { m with seen := a, twice := b } := by
  unfold late
  split_ifs <;> exact ⟨_, _, rfl⟩
theorem note_eq (q : Plan F τ) (m : Member F τ) (x : Inbox F τ) (c s) :
    ∃ a b, note q m x c s = { m with seen := a, twice := b } := ⟨_, _, rfl⟩
theorem joinsIn_mem {y : Step → F → Option (Got F τ)} {i ek} (h : joinsIn q m y i = some ek) :
    i ∈ active q m ∧ ∃ a, y .join i = some (.join ek, a) := by
  unfold joinsIn at h
  split_ifs at h with c
  split at h
  · cases h; exact ⟨c, _, ‹_›⟩
  · cases h
theorem catchUp_eq (q : Plan F τ) (m : Member F τ) (x : Inbox F τ) : ∃ J a b,
    catchUp q m x = { m with joins := J, seen := a, twice := b } ∧
      (J = m.joins ∨ ∃ J', J = some J' ∧ ∀ i, (J' i).isSome → i ∈ active q m) := by
  unfold catchUp
  obtain ⟨a1, b1, e1⟩ := late_eq q m x (.name (nameOf q m)) .join
  obtain ⟨a2, b2, e2⟩ := note_eq q (late q m x (.name (nameOf q m)) .join) x (.name (nameOf q m)) .decide
  rw [e2, e1]
  dsimp only
  split_ifs
  · exact ⟨_, _, _, rfl, .inl rfl⟩
  · generalize hn : ({ m with joins := _, seen := a2, twice := b2 } : Member F τ) = n
    obtain ⟨a3, b3, e3⟩ := late_eq q n x (.run (runOf q n)) .deal
    obtain ⟨a4, b4, e4⟩ := late_eq q (late q n x (.run (runOf q n)) .deal) x (.run (runOf q n)) .state
    rw [e4, e3]
    generalize hp : ({ n with seen := a4, twice := b4 } : Member F τ) = p
    obtain ⟨a5, b5, e5⟩ := late_eq q p x (.counted (recorded q p)) .spread
    obtain ⟨a6, b6, e6⟩ := note_eq q (late q p x (.counted (recorded q p)) .spread) x (.counted (recorded q p)) .gather
    rw [e6, e5, ← hp, ← hn]
    refine ⟨_, _, _, rfl, ?_⟩
    cases m.joins with
    | some J => exact .inl rfl
    | none => exact .inr ⟨_, rfl, fun i hi => (joinsIn_mem (Option.isSome_iff_exists.1 hi).choose_spec).1⟩
theorem late_on : late (q.on κ) = late q := rfl
theorem note_on : note (q.on κ) = note q := rfl
attribute [local irreducible] late note in
theorem catchUp_on : catchUp (q.on κ) m x = catchUp q m x := by
  unfold catchUp
  rw [late_on, note_on]
  rfl
theorem Move.shape {y n s b ps sl} (h : Move q H e m y n s b ps sl) :
    n.batch = m.batch ∧ n.out = m.out ∧ b.step = s ∧ m.ord < s.ord ∧ (s ≠ .deal → n.joins = m.joins) ∧
      (s = .deal → n.joins.isSome) ∧ (m.last = none → s = .join) ∧ ∀ t u, b ≠ .malformed t u := by
  cases h
  case reveal t a b _ _ =>
    refine ⟨rfl, rfl, rfl, ?_, fun _ => rfl, nofun, fun e => (by rw [e] at a; cases a), nofun⟩
    rw [Member.ord, a]; cases t <;> first | decide | cases b
  case digits t _ _ a b _ _ _ _ =>
    refine ⟨rfl, rfl, rfl, ?_, fun _ => rfl, nofun, fun e => (by rw [e] at a; cases a), nofun⟩
    rw [Member.ord, a]; cases t <;> first | decide | cases b
  case deal a _ _ e =>
    subst e
    exact ⟨rfl, rfl, rfl, by rw [Member.ord, a]; decide, fun e => absurd rfl e, fun _ => rfl,
      fun e => (by rw [e] at a; cases a), nofun⟩
  case join a _ _ _ => exact ⟨rfl, rfl, rfl, by rw [Member.ord, a]; decide, fun _ => rfl, nofun, fun _ => rfl, nofun⟩
  all_goals exact ⟨rfl, rfl, rfl, by rw [Member.ord, ‹m.last = _›]; decide, fun _ => rfl, nofun,
    fun e => (by rw [‹m.last = some _›] at e; cases e), nofun⟩

def core (q : Plan F τ) (H : Tables F τ) (e : Env F τ) (m : Member F τ) (y : Step → F → Option (Got F τ))
    (x : Inbox F τ) (s : Step) : Out F τ :=
  if ¬ q.timely ∧ s.early ∧ Lacking q e m y s then follow q e m y else match s with
    | .join => deal q H e m y | .deal => state q H e m y | .state => spread q m y | .spread => gather q e m y
    | .gather => decide q e m y | .decide => follow q e m y | .reveal => blame q H m x
    | .digits => spreadKeys q e m y | .spreadKeys => gatherKeys q e m y | .gatherKeys => «show» q m y
    | .show => none
theorem round_core {s} (h : m.last = some s) : round q H e m x = core q H e (noted q m x) (view q m x).1 x s := by
  unfold round noted
  rw [h]
  rfl
/-- The round shows the member's seed. -/
def Reveals (q : Plan F τ) (e : Env F τ) (m : Member F τ) (x : Inbox F τ) : Prop :=
  let n := noted q m x; let y := (view q m x).1
  q.T ≤ votes q n y none ∧ ∃ s ∈ m.last, (¬ q.timely ∧ s.early ∧ Lacking q e n y s) ∨ s = .decide ∨
    (s = .gather ∧ decoded q n y = none ∧ ¬ q.timely ∧ ∃ j ∈ active q n, y .gather j = none)
/-- The round deals. -/
def Deals (q : Plan F τ) (H : Tables F τ) (e : Env F τ) (m : Member F τ) (x : Step → F → Option (Got F τ)) : Prop :=
  m.last = some .join ∧ (∀ j ∈ active q m, joinsIn q m x j ≠ none) ∧ joinsIn q m x e.me = some (myKey q H e m)

theorem round_reveals (h : Reveals q e m x) : round q H e m x = reveal q e (noted q m x) := by
  obtain ⟨h1, s, h2, h3⟩ := h
  rw [round_core h2]
  unfold core
  split_ifs with c
  · exact if_pos h1
  rcases h3 with h3 | rfl | ⟨rfl, h3, h4⟩
  · exact absurd h3 c
  · exact if_pos h1
  · dsimp only
    rw [decide, h3]
    exact (if_pos h4).trans (if_pos h1)
theorem round_deals (h : Deals q H e m (view q m x).1) :
    ∃ n, n = { noted q m x with joins := some (joinsIn q m (view q m x).1) } ∧
    round q H e m x = post q n .deal (.deal (dealing q H (frameOf q n) e.me (seedOf q e n)))
      (parts q H (frameOf q n) e.me (seedOf q e n)) := by
  obtain ⟨h1, h3, h4⟩ := h
  refine ⟨_, rfl, ?_⟩
  rw [round_core h1, core]
  obtain ⟨a, b, e⟩ := noted_eq q m x
  rw [e, if_neg fun ⟨_, _, j, hj, a⟩ => by
    obtain ⟨ek, c⟩ := Option.ne_none_iff_exists'.1 (h3 j hj)
    obtain ⟨-, t, c⟩ := joinsIn_mem c
    rw [c] at a
    exact a]
  exact (if_neg fun ⟨j, hj, a⟩ => h3 j hj a).trans (if_neg fun a => a h4)
theorem reveals_of {n o c s a} (h : round q H e m x = some (n, o)) (ho : o = some (c, .reveal s, a)) :
    Reveals q e m x := by
  subst ho
  have fo : ∀ {n' y}, follow q e n' y = some (n, some (c, .reveal s, a)) → q.T ≤ votes q n' y none := fun h => by
    unfold follow at h
    split_ifs at h with d
    · exact d
    split at h
    · split_ifs at h <;> cases h
    · cases h
  cases hl : m.last with
  | none =>
    unfold round join at h
    rw [hl] at h
    dsimp only at h
    split_ifs at h
    cases h
  | some t =>
    rw [round_core hl] at h
    unfold core at h
    split_ifs at h with c1
    · exact ⟨fo h, t, hl, .inl c1⟩
    cases t <;> dsimp only at h
    case decide => exact ⟨fo h, _, hl, .inr (.inl rfl)⟩
    case gather =>
      unfold decide at h
      split at h
      · cases h
      · split_ifs at h with d
        · exact ⟨fo h, _, hl, .inr (.inr ⟨rfl, ‹_›, d⟩)⟩
        · cases h
    case join => unfold deal at h; split_ifs at h <;> cases h
    case state => unfold spread at h; split_ifs at h <;> cases h
    case reveal => unfold blame at h; dsimp only at h; split_ifs at h <;> cases h
    case digits =>
      obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
    case spreadKeys => unfold gatherKeys at h; dsimp only at h; split_ifs at h; cases h
    case gatherKeys =>
      obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
    all_goals cases h

attribute [local irreducible] catchUp in
theorem round_on (hw : H'.weigh = H.weigh) (h1 : e'.me = e.me) (h2 : e'.tails = e.tails)
    (pk : (m.last = none ∧ m.batch.val ≤ τ.f ∧ #m.out ≤ τ.f ∧ e.me ∈ active q m) ∨ m.last = some .join →
      myKey (q.on κ) H' e' m = myKey q H e m)
    (sd : Reveals q e m x → seedOf q e' m = seedOf q e m)
    (mk : Deals q H e m (view q m x).1 →
      Makes q κ H H' ⟨nameOf q m, active q m, joinsIn q m (view q m x).1⟩ e.me (seedOf q e m) (seedOf q e' m))
    (tk : m.last = some .deal → Makes q κ H H' (frameOf q m) e.me (seedOf q e m) (seedOf q e' m) ∧
      ∀ i ∈ active q m, ∀ b y c, (view q m x).1 .deal i = some (b, some y, c) →
        Takes' q κ H H' (frameOf q m) e.me (seedOf q e m) (seedOf q e' m) y.1)
    (rp : m.last = some .reveal → Replays q κ H H' (catchUp q m x) (seedsIn q m (view q m x).1)) :
    round (q.on κ) H' e' m x = round q H e m x := by
  obtain ⟨me, sa, tl⟩ := e
  obtain ⟨me', sb, tl'⟩ := e'
  obtain rfl : me' = me := h1
  obtain rfl : tl' = tl := h2
  obtain ⟨na, nb, hn⟩ := noted_eq q m x
  by_cases hr : Reveals q ⟨me', sa, tl'⟩ m x
  · rw [round_reveals hr, round_reveals (q := q.on κ) (e := ⟨me', sb, tl'⟩) hr]
    change reveal q _ (noted q m x) = _
    rw [hn]
    exact congrArg (fun s => post q _ .reveal (.reveal s)) (sd hr)
  by_cases hd : Deals q H ⟨me', sa, tl'⟩ m (view q m x).1
  · obtain ⟨n, rfl, a⟩ := round_deals hd
    obtain ⟨n, e, b⟩ := round_deals (q := q.on κ) (H := H') (e := ⟨me', sb, tl'⟩) (x := x)
      ⟨hd.1, hd.2.1, (pk (.inr hd.1)).symm ▸ hd.2.2⟩
    change n = { noted q m x with joins := some (joinsIn q m (view q m x).1) } at e
    rw [a, b, e, hn]
    exact congrArg₂ (fun d p => post q _ .deal (.deal d) p) ((mk hd).dealing hw) (mk hd).parts
  cases hl : m.last with
  | none =>
    unfold round
    rw [hl]
    exact ite_congr rfl (fun c => congrArg (fun k => post q m .join (.join k)) (pk (.inl ⟨hl, c⟩))) fun _ => rfl
  | some s =>
    have fo : ((¬ q.timely ∧ s.early ∧ Lacking q ⟨me', sa, tl'⟩ (noted q m x) (view q m x).1 s) ∨ s = .decide ∨
        (s = .gather ∧ decoded q (noted q m x) (view q m x).1 = none ∧ ¬ q.timely ∧
          ∃ j ∈ active q (noted q m x), (view q m x).1 .gather j = none)) →
        follow q ⟨me', sb, tl'⟩ (noted q m x) (view q m x).1 = follow q ⟨me', sa, tl'⟩ (noted q m x) (view q m x).1 :=
      fun a => (if_neg fun b => hr ⟨b, s, hl, a⟩).trans (if_neg fun b => hr ⟨b, s, hl, a⟩).symm
    rw [round_core hl, round_core hl]
    change core (q.on κ) H' _ (noted q m x) (view q m x).1 x s = _
    refine ite_congr rfl (fun c => fo (.inl c)) fun _ => ?_
    cases s with
    | join =>
      rw [hn]
      refine ite_congr rfl (fun _ => rfl) fun c2 => ?_
      have c3 : joinsIn q m (view q m x).1 me' ≠ some (myKey q H ⟨me', sa, tl'⟩ m) :=
        fun a => hd ⟨hl, fun j hj b => c2 ⟨j, hj, b⟩, a⟩
      exact (if_pos (show joinsIn q m (view q m x).1 me' ≠ some (myKey (q.on κ) H' ⟨me', sb, tl'⟩ m) from
        (pk (.inr hl)).symm ▸ c3)).trans (if_pos c3).symm
    | deal =>
      rw [hn]
      generalize (view q m x).1 = y at tk
      have : receive (q.on κ) H' ⟨me', sb, tl'⟩ { m with seen := na, twice := nb } y =
          receive q H ⟨me', sa, tl'⟩ { m with seen := na, twice := nb } y := funext fun i => by
        unfold receive
        refine ite_congr rfl (fun _ => rfl) fun hi => ?_
        rcases hx : y .deal i with _ | ⟨b, p, c⟩
        · rfl
        cases b <;> try rfl
        refine ite_congr rfl (fun a => ?_) fun _ => ite_congr rfl (fun _ => ?_) fun _ => rfl
        · subst a
          exact congrArg (fun t : Bool → F → Point F τ => some (_, some fun b => (t b i).1, true)) (tk hl).1.sharing
        · cases p with
          | none => rfl
          | some p =>
            exact congrArg (fun t => some (_, t, true)) (((tk hl).2 i (not_not.1 hi) _ p c hx).checked hw _)
      exact congrArg (fun r : F → Option (Dealing F τ × Option (Shares F τ) × Bool) => post q
        { m with seen := na, twice := nb, held := fun i => (r i).map (·.1), shares := fun i => (r i).bind (·.2.1) }
        .state (.state fun i => (r i).bind fun a => if a.2.2 then some (a.2.1.isSome, q.id (runOf q m) i a.1) else
            none))
        this
    | gather =>
      change decide q _ _ _ = decide q _ _ _
      unfold decide
      split
      · rfl
      · exact ite_congr rfl (fun c => fo (.inr (.inr ⟨rfl, ‹_›, c⟩))) fun _ => rfl
    | decide => exact fo (.inr (.inl rfl))
    | reveal =>
      have : noted q m x = m := by simp only [noted, hl]; rfl
      rw [this]
      change blame (q.on κ) H' m x = blame q H m x
      unfold blame
      rw [catchUp_on]
      exact congrArg (fun y : Found F => if ¬ q.timely ∧ ¬ y.2.2 ⊆ y.1 then pause (catchUp q m x) else
        some (next q m y, (none : Option (Post F τ)))) ((rp hl).replay hw _)
    | _ => rfl
end Seed.Phase
