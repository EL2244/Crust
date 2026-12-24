import Refine.Seed.Proof.SessionTop.Machine.Sim

/-! # The steps of the two machines -/

noncomputable section
namespace Refine.Seed.SessionTop.Proof.Machine

open Aeneas Aeneas.Std varve Classical Finset Refine.Seed Refine.Seed.Session Refine.Seed.SessionTop
open _root_.Seed (through)
open _root_.Seed.Session (Plan Env Member Body Ctx Step Inbox Post Part Point Joins Dealing File dom members dealers missing
  nodes runOf pairs capsule streamTo sharing parts dealing checked receive said reopens share Whole column countedCtx
  echoCtx fileOf entries slices shownOf tableOf plain settle)
open Refine.Seed.Session.Proof
attribute [local irreducible] rising ofBlock toBlock List.ofFn

section Generic
variable {F S U V P : Type} [Field F] {p : _root_.Seed.Setup F S U V P} {τ : _root_.Seed.Session.Types} (q : Plan p τ)
  (e : Env p τ) (m : Member p τ)
def joinOf : Body p τ → Option (τ.EK × τ.Vk) | .join a b => some (a, b) | _ => none
def fileIn : Body p τ → Option (File p τ) | .file y => some y | _ => none
def joinsIn (s : S) (x : Inbox p τ) : Joins (F := F) τ :=
  fun j => if j ∈ p.committee s then (x j).bind (joinOf ·.1) else none
def dealWith (J : Joins (F := F) τ) : _root_.Seed.Session.Out p τ :=
  let m := { m with last := some .deal, joins := J }
  if p.T e.s ≤ #(members e m) ∧ m.joins e.me = some ((q.kem.keygen e.seed).1, e.vk) then
    some (m, .run (runOf q e m), .deal (dealing q e m), parts q e m, fun _ => none) else none
theorem deal_eq (x : Inbox p τ) : _root_.Seed.Session.deal q e m x = dealWith q e m (joinsIn e.s x) := by
  refine congrArg (dealWith q e m) (funext fun j => ?_)
  unfold joinsIn
  rcases x j with _ | ⟨y, a⟩
  · simp
  · cases y <;> simp [joinOf]
def wholeIn (x : Inbox p τ) (h : F) : Option (File p τ) :=
  ((x h).bind (fileIn ·.1)).filter fun y => h ∈ members e m ∧ dom (p := p) e.s y = missing e m
def pick {α : Type} (L : Finset F) (x : F → Option α) : F → Option α := fun h => if h ∈ L then x h else none
theorem pick_map {α β : Type} (L : Finset F) (x : F → Option α) (g : α → β) :
    pick L (fun h => (x h).map g) = fun h => (pick L x h).map g := funext fun h => by
  unfold pick
  split_ifs <;> rfl
theorem pick_some {α : Type} {L : Finset F} {x : F → Option α} {h a} (k : a ∈ pick L x h) : x h = some a := by
  unfold pick at k
  split_ifs at k
  · exact k
  · cases k
def echoWith (whole : F → Option (File p τ)) : _root_.Seed.Session.Out p τ :=
  let listed := q.low (2 * p.f e.s + 1) (dom (p := p) e.s whole)
  let m := { m with last := some .echo, files := pick listed whole }
  if #(dom (p := p) e.s whole) < 2 * p.f e.s + 1 then none else plain m (.echoed (echoCtx q e m)) .echo
theorem echo_eq (x : Inbox p τ) : _root_.Seed.Session.echo q e m x = echoWith q e m (wholeIn e m x) := by
  refine congrArg (echoWith q e m) (funext fun j => ?_)
  unfold wholeIn
  rcases x j with _ | ⟨y, a⟩
  · simp
  · cases y <;> simp [fileIn, Option.filter_some]
theorem receive_some {x : Inbox p τ} {i r} (h : receive q e m x i = some r) :
    i ∈ members e m ∧ ∃ a c, x i = some (.deal r.1.1, a, c) := by
  unfold receive at h
  split at h
  · rename_i d a c k
    split_ifs at h with h1 h2
    · cases h; exact ⟨h1, _, _, k⟩
    · split at h <;> cases h <;> exact ⟨h1, _, _, k⟩
  · cases h
def countedIn (i : F) : Option (Dealing (F := F) τ) :=
  ((m.held i).map (·.1)).filter fun _ => p.T e.s ≤ (m.tally i).1 ∧ (m.tally i).2 = ∅
def settleOn : _root_.Seed.Session.Out p τ :=
  if #(dealers e m) < p.T e.s then none
  else if missing e m = ∅ then plain { m with last := some .echo } (.echoed (echoCtx q e m)) .echo
  else plain { m with last := some .file } (.counted (countedCtx q e m)) (.file (fileOf q e m))
theorem settle_eq : settle q e m = settleOn q e { m with counted := countedIn e m } := rfl
def tallyIn (x : Inbox p τ) (i : F) : ℕ × Finset F :=
  ((m.held i).map fun d => (#(said q e m x i d.1 true), (said q e m x i d.1 false).erase i)).getD (0, ∅)
def answerOn : _root_.Seed.Session.Out p τ :=
  if ∀ i, (m.tally i).2 = ∅ then settle q e m else
  plain { m with last := some .answer } (.run (runOf q e m)) (.answer fun j =>
    if j ∈ (m.tally e.me).2 ∧ #(m.tally e.me).2 ≤ p.f e.s then
      (parts q e m j).map fun y => (e.dealCoins (runOf q e m) j, y.2) else none)
theorem answer_eq (x : Inbox p τ) :
    _root_.Seed.Session.answer q e m x = answerOn q e { m with tally := tallyIn q e m x } := by
  refine congrArg (fun t => answerOn q e { m with tally := t }) (funext fun i => ?_)
  unfold tallyIn
  cases m.held i <;> rfl
def fileTally (x : Inbox p τ) (i : F) : ℕ × Finset F :=
  ((m.tally i).1, {j ∈ (m.tally i).2 | ¬ ∃ d ∈ m.held i, reopens q e m x i j d.1})
theorem file_eq (x : Inbox p τ) : _root_.Seed.Session.file q e m x = settle q e { m with tally := fileTally q e m x } := rfl
def shownIn (x : Inbox p τ) (h : F) : Option (_root_.Seed.Session.Shown p) :=
  (x h).bind fun y => match y.1 with | .spread a => a.map (·.2) | _ => none
def slicesIn (x : Inbox p τ) (h : F) : Option (_root_.Seed.Session.Slice (F := F) τ) :=
  (x h).bind fun y => match y.1 with
    | .spread a => a.bind fun a => y.2.2.filter fun z => q.slice (some z) = a.1 e.me | _ => none
def gatherWith (a : F → Option (_root_.Seed.Session.Shown p)) (b : F → Option (_root_.Seed.Session.Slice (F := F) τ)) :
    _root_.Seed.Session.Out p τ :=
  (if missing e m = ∅ then some 0 else q.decShown e.s (missing e m) a).bind fun W =>
  plain { m with last := some .gather, shown := W } (.echoed (echoCtx q e m))
    (.gather ((q.decCol e.s (dealers e m) b).map (· 0)))
theorem gather_eq (x : Inbox p τ) : _root_.Seed.Session.gather q e m x = gatherWith q e m (shownIn x) (slicesIn q e x) := by
  refine congrArg₂ (gatherWith q e m) (funext fun j => ?_) (funext fun j => ?_)
  · unfold shownIn
    rcases x j with _ | ⟨y, a⟩
    · rfl
    · cases y <;> rfl
  · unfold slicesIn
    rcases x j with _ | ⟨y, a, c⟩
    · rfl
    · cases y <;> first | rfl | skip
      rename_i u
      cases u <;> rfl
def gatheredIn (x : Inbox p τ) (h : F) : Option (_root_.Seed.Session.Slice (F := F) τ) :=
  (x h).bind fun y => match y.1 with | .gather a => a | _ => none
def showWith (a : F → Option (_root_.Seed.Session.Slice (F := F) τ)) : _root_.Seed.Session.Out p τ :=
  (q.decCol e.s (dealers e m) a).bind fun W => m.coin.bind fun g =>
    let t := tableOf q e m g (q.unflat e.s (dealers e m) fun l => W (-((l.val : F) + 1)))
    plain { m with last := some .show, table := some t } (.sid e.s) (.show (q.root t))
theorem show_eq (x : Inbox p τ) : _root_.Seed.Session.show q e m x = showWith q e m (gatheredIn x) := by
  refine congrArg (showWith q e m) (funext fun j => ?_)
  unfold gatheredIn
  rcases x j with _ | ⟨y, a⟩
  · rfl
  · cases y <;> rfl
theorem settle_keeps {m' o} (h : settle q e m = some (m', o)) : m'.joins = m.joins ∧ m'.held = m.held ∧ m'.files = m.files ∧
    (m'.last = some .file ∨ m'.last = some .echo) ∧ ∀ s, o.1 ≠ .sid s := by
  rw [settle_eq, settleOn] at h
  split_ifs at h <;> cases h <;> simp
/-- What a round changes. -/
theorem round_keeps {x m' o} (h : _root_.Seed.Session.round q e m x = some (m', o)) : m'.last ≠ none ∧
    m'.joins = (if m.last = some .join then joinsIn e.s x else m.joins) ∧
    m'.held = (if m.last = some .deal then fun j => (receive q e m x j).map (·.1) else m.held) ∧
    (m'.files = m.files ∨ ∃ L, m'.files = pick L (wholeIn e m x)) ∧
    ((∃ s, o.1 = .sid s) ↔ number m'.last = 1 ∨ number m'.last = 10) := by
  unfold _root_.Seed.Session.round at h
  rcases hl : m.last with _ | s
  · rw [hl] at h
    cases h
    simp [number]
  cases s <;> rw [hl] at h <;> dsimp only at h
  · rw [deal_eq, dealWith] at h
    split_ifs at h <;> cases h
    simp [number]
  · cases h
    simp [number]
  · rw [answer_eq, answerOn] at h
    split_ifs at h
    · obtain ⟨a, b, c, d, f⟩ := settle_keeps _ _ _ h
      rcases d with d | d <;> simp [a, b, c, d, f, number]
    · cases h
      simp [number]
  · obtain ⟨a, b, c, d, f⟩ := settle_keeps _ _ _ h
    rcases d with d | d <;> simp [a, b, c, d, f, number]
  · rw [echo_eq, echoWith] at h
    split_ifs at h <;> cases h
    exact ⟨nofun, by simp, by simp, .inr ⟨_, rfl⟩, by simp [number]⟩
  · unfold _root_.Seed.Session.coin at h
    split_ifs at h <;> cases h <;> simp [number]
  · obtain ⟨W, -, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    simp [number]
  · obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    simp [number]
  · obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    simp [number]
  · cases h
end Generic

variable {Pr : Type} {st : setup.Setup} {G : Given Pr} {vk : Pr ⊕ Party → Vk} {z : Z st G}
  {qA : Plan (model st) (types st)} {eA : Env (model st) (types st)} {qB : Plan (model st) (τ st G)}
  {eB : Env (model st) (τ st G)} {m : Member (model st) (τ st G)} {X : Inbox (model st) (types st)}

theorem of_dec {p : Prop} {i : Decidable p} (h : @decide p i = true) : p := of_decide_eq_true h
theorem missing_eq : missing eB m = (model st).committee () \ dealers eB m := by
  ext j; exact in_sdiff.trans in_sdiff.symm
theorem flat_zero {M : Finset F} {c : Columns st} (h : width st #M ≤ c.val) (y l) : flat st M y l c = 0 := by
  show (if c.val < width st #M then _ else (0 : _ →ₗ[F] F)) y = 0
  rw [if_neg (not_lt.2 h)]
  rfl

theorem Facts.canon (K : Facts z m) (i) (d) (h : d ∈ m.counted i) :
    i ∈ (model st).committee () ∧ Canon z (members eB m) i d := by
  obtain ⟨y, hy⟩ := K.counted i d h
  exact K.held i _ hy

theorem join_sim (hk : (qA.kem.keygen eA.seed).1 = ofBlock (qB.kem.keygen eB.seed).1) (hv : eA.vk = unname st G vk eB.vk) :
    _root_.Seed.Session.join qA eA (down vk z m) = outDown vk z eB.me (_root_.Seed.Session.join qB eB m) := by
  unfold _root_.Seed.Session.join plain outDown
  rw [hk, hv]
  rfl

theorem joins_up (hx : ∀ j ek u a, X j = some (.join ek u, a) →
      Bytes ek ∧ ek.length = 1568 ∧ G.base.kemValid ek ∧ unname st G vk (nameOf st G vk u) = u) (M) (j) :
    (joinsIn () (up vk z M X) j = none ∧ joinsIn () X j = none) ∨ ∃ ek u, j ∈ (model st).committee () ∧
      joinsIn () X j = some (ek, u) ∧ joinsIn () (up vk z M X) j = some (toBlock _ ek, nameOf st G vk u) ∧
      ofBlock (toBlock 1568 ek) = ek ∧ G.base.kemValid ek ∧ unname st G vk (nameOf st G vk u) = u := by
  unfold joinsIn up
  split_ifs with c
  swap
  · exact .inl ⟨rfl, rfl⟩
  rcases e : X j with _ | ⟨y, a⟩
  · exact .inl ⟨rfl, rfl⟩
  cases y <;> first | exact .inl ⟨rfl, rfl⟩ | skip
  obtain ⟨k1, k2, k3, k4⟩ := hx j _ _ a e
  exact .inr ⟨_, _, c, rfl, rfl, ofBlock_toBlock k1 k2, k3, k4⟩

theorem deal_sim (me : eA.me = eB.me) (hk : (qA.kem.keygen eA.seed).1 = ofBlock (qB.kem.keygen eB.seed).1)
    (hv : ∀ u, nameOf st G vk u = eB.vk ↔ u = eA.vk)
    (hx : ∀ j ek u a, X j = some (.join ek u, a) →
      Bytes ek ∧ ek.length = 1568 ∧ G.base.kemValid ek ∧ unname st G vk (nameOf st G vk u) = u)
    (h1 : m.held = fun _ => none) (h2 : m.counted = fun _ => none) (h3 : m.table = none) (M)
    (S : ∀ o ∈ _root_.Seed.Session.deal qB eB m (up vk z M X), Sim vk z o.1.joins qA eA qB eB ∧ PartsAre z qA ∧
      ∀ j, ∀ y ∈ o.2.2.2.1 j, y.1.isSome → Clean z y) :
    _root_.Seed.Session.deal qA eA (down vk z m) X =
      outDown vk z eB.me (_root_.Seed.Session.deal qB eB m (up vk z M X)) := by
  rw [deal_eq] at S
  rw [deal_eq, deal_eq]
  have hj := joins_up (z := z) hx M
  change ∀ o ∈ dealWith qB eB m (joinsIn () (up vk z M X)), _ at S
  change dealWith qA eA _ (joinsIn () X) = outDown vk z eB.me (dealWith qB eB m (joinsIn () (up vk z M X)))
  generalize joinsIn () (up vk z M X) = J at hj S ⊢
  have e : joinsIn () X = joinsDown vk J := funext fun j => by
    unfold joinsDown
    rcases hj j with ⟨a, b⟩ | ⟨ek, u, -, a, b, c, -, d⟩
    · rw [a, b]; rfl
    · rw [a, b, Option.map_some, c, d]
  have e2 : ({ down vk z m with last := some .deal, joins := joinsDown vk J } : Member (model st) (types st)) =
      down vk z { m with last := some .deal, joins := J } := by
    unfold down
    simp only [h1, h2, h3, Option.map_none]
  have v : ∀ j, ∀ x ∈ J j, G.base.kemValid (ofBlock x.1) := fun j x h => by
    rcases hj j with ⟨a, -⟩ | ⟨ek, u, -, -, b, c, d, -⟩
    · rw [a] at h; cases h
    · rw [b] at h
      cases h
      rwa [c]
  have c : joinsDown vk J eB.me = some ((qA.kem.keygen eA.seed).1, eA.vk) ↔ J eB.me = some ((qB.kem.keygen eB.seed).1, eB.vk) := by
    unfold joinsDown
    rcases hj eB.me with ⟨a, -⟩ | ⟨ek, u, -, -, b, -, -, d⟩
    · rw [a]; simp
    · rw [b, hk]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, d, hv]
      exact and_congr_left fun _ => ⟨ofBlock_inj, congrArg _⟩
  rw [e]
  unfold dealWith at S ⊢
  dsimp only at S ⊢
  simp only [e2, members_down (eB := eB), me]
  split_ifs at S ⊢ with a b b
  · obtain ⟨S, P, cl⟩ := S _ rfl
    unfold outDown postDown
    rw [Option.map_some, S.run_down, S.dealing_down v P fun j y hy => cl j y hy (S.parts_some v hy), funext (S.parts_down v)]
    rfl
  · exact absurd ⟨a.1, c.1 a.2⟩ b
  · exact absurd ⟨b.1, c.2 b.2⟩ a
  · rfl

variable (S : Sim vk z m.joins qA eA qB eB) (K : Facts z m)
include S K

theorem Sim.receive_down (P : PartsAre z qA) (hm : eB.me ∈ members eB m) (h0 : eB.me ≠ 0) (i : F)
    (hx : ∀ d a c, X i = some (.deal d, some a, c) → (∃ b, Bytes b ∧ a = partOf st (eB.me ∈ 0 :: following st.f.val (members eB m) i) b) ∧
      ((partUp (G := G) a).1.isSome → Clean z (partUp a))) :
    receive qA eA (down vk z m) X i = (receive qB eB m (up vk z (members eB m) X) i).map fun r =>
      (((turn z (members eB m) i r.1.1.1, r.1.1.2), r.1.2), r.2) := by
  unfold receive up
  rcases e : X i with _ | ⟨y, a, c⟩
  · rfl
  cases y <;> first | rfl | skip
  rename_i d
  simp only [Option.map_some, bodyUp, members_down (eB := eB), S.me]
  by_cases h1 : i ∈ members eB m
  swap
  · rw [if_pos h1, if_pos h1]; rfl
  rw [if_neg (not_not.2 h1), if_neg (not_not.2 h1)]
  by_cases h2 : i = eB.me
  · rw [if_pos h2, if_pos h2, S.sharing_down K.valid, Option.map_some, turn_turn]
  rw [if_neg h2, if_neg h2]
  have hi : eB.me ∈ (members eB m).erase i := in_erase.2 ⟨fun k => h2 k.symm, hm⟩
  rcases a with _ | a
  · simp only [Option.map_none, Option.filter_none, Option.map_some, turn_turn]
  obtain ⟨⟨b, hb, ha⟩, cl⟩ := hx d a c e
  have hd : d = (turn z (members eB m) i (turn z (members eB m) i d.1, d.2).1, (turn z (members eB m) i d.1, d.2).2) := by
    rw [turn_turn]
  have ck : ∀ κ r, checked qA eA (down vk z m) i eB.me d κ r = checked qB eB m i eB.me (turn z (members eB m) i d.1, d.2) κ r :=
    fun κ r => by rw [← S.checked_down, ← hd]
  simp only [Option.map_some, Option.filter_some, S.part, ck, decide_eq_true_eq]
  have key : (qA.part (some a) = d.1 eB.me ↔ z.hash (.part (some (partUp (G := G) a))) = turn z (members eB m) i d.1 eB.me) ∧
      checked qB eB m i eB.me (turn z (members eB m) i d.1, d.2) (qA.kem.decaps (qA.kem.keygen eA.seed).2 a.1) a.2 =
      checked qB eB m i eB.me (turn z (members eB m) i d.1, d.2)
        (qB.kem.decaps (qB.kem.keygen eB.seed).2 (partUp (G := G) a).1) (partUp (G := G) a).2 := by
    rw [turn, if_pos hi]
    rcases w : (if 1568 ≤ b.length then restOf st (b.drop 1568) else none) with _ | r
    · have hl : b.length ≠ 1568 := fun k => by
        rw [if_pos k.ge, List.drop_of_length_le k.le] at w
        cases w
      have e1 := P.broken (eB.me ∈ 0 :: following st.f.val (members eB m) i) b w
      rw [← ha] at e1
      rw [partOf, w] at ha
      have e2 : (eB.me ∈ 0 :: following st.f.val (members eB m) i) = (eB.me ∈ following st.f.val (members eB m) i) := by
        rw [List.mem_cons, eq_false h0, false_or]
      have e3 : z.hash (.part (some (partUp (G := G) a))) = failing z (eB.me ∈ following st.f.val (members eB m) i) := by
        rw [ha, partUp, ctOf, if_neg hl, failing, e2]
      refine ⟨?_, ?_⟩
      · rw [e1, e3, ← Equiv.symm_apply_eq, Equiv.symm_swap, Equiv.swap_apply_right]
      · have : ¬ (a.2 = none ↔ eB.me ∈ nodes qB eB m i) := by
          rw [S.mem_nodes, ha]
          dsimp only
          split_ifs with k <;> simp [k]
        unfold checked
        exact (if_neg fun k => this k.1).trans (if_neg fun k => this k.1).symm
    · have hl : 1568 ≤ b.length := by by_contra k; rw [if_neg k] at w; cases w
      rw [partOf, w] at ha
      have l : a.1.length = 1568 := by rw [ha]; exact List.length_take_of_le hl
      have hb' : Bytes a.1 := by rw [ha]; exact fun x hx => hb x (List.mem_of_mem_take hx)
      refine ⟨?_, by rw [S.decaps _ l hb']; rfl⟩
      rw [(cl (by rw [partUp, ctOf, if_pos l]; rfl)).turn, P.whole a.1 a.2 l]
      rfl
  simp only [key.1]
  split_ifs
  · simp only [key.2, Option.map_some, turn_turn]
  · simp only [Option.map_some, turn_turn]

omit S K in
theorem up_deal {M i d a c} (h : up vk z M X i = some (.deal d, a, c)) :
    ∃ d' a', X i = some (.deal d', a', c) ∧ d = (turn z M i d'.1, d'.2) := by
  obtain ⟨⟨b, a', c'⟩, h5, h6⟩ := Option.map_eq_some_iff.1 h
  cases b <;> cases h6
  exact ⟨_, _, h5, rfl⟩

theorem state_sim (P : PartsAre z qA) (hm : eB.me ∈ members eB m) (h0 : eB.me ≠ 0)
    (hx : ∀ i d a c, X i = some (.deal d, some a, c) →
      (∃ b, Bytes b ∧ a = partOf st (eB.me ∈ 0 :: following st.f.val (members eB m) i) b) ∧
      ((partUp (G := G) a).1.isSome → Clean z (partUp a)))
    (hc : ∀ i d a c, X i = some (.deal d, a, c) → Canon z (members eB m) i (turn z (members eB m) i d.1, d.2)) :
    _root_.Seed.Session.state qA eA (down vk z m) X =
      outDown vk z eB.me (_root_.Seed.Session.state qB eB m (up vk z (members eB m) X)) := by
  have e := fun i => S.receive_down K P hm h0 i (hx i)
  have e1 : (fun i => (receive qA eA (down vk z m) X i).map (·.1)) = fun i =>
      ((receive qB eB m (up vk z (members eB m) X) i).map (·.1)).map fun x => ((turn z (members eB m) i x.1.1, x.1.2), x.2) :=
    funext fun i => by rw [e]; cases receive qB eB m (up vk z (members eB m) X) i <;> rfl
  have e2 : (fun i => (receive qA eA (down vk z m) X i).bind fun r => r.2.map (·, qA.id (runOf qA eA (down vk z m)) i r.1.1)) =
      fun i => (receive qB eB m (up vk z (members eB m) X) i).bind fun r => r.2.map (·, qB.id (runOf qB eB m) i r.1.1) :=
    funext fun i => by
      rw [e, S.run_down]
      rcases k : receive qB eB m (up vk z (members eB m) X) i with _ | r
      · rfl
      obtain ⟨-, a, c, k⟩ := receive_some _ _ _ k
      obtain ⟨d, a, k, hd⟩ := up_deal k
      have := S.id (runOf qB eB m) i r.1.1 (hd ▸ hc i d a c k)
      exact congrArg (fun u => r.2.map (·, u)) this
  unfold _root_.Seed.Session.state
  rw [e1, e2, S.run_down]
  rfl

omit K in
theorem settleOn_sim (h : ∀ i, ∀ d ∈ m.counted i, i ∈ (model st).committee () ∧ Canon z (members eB m) i d)
    (hf : m.files = fun _ => none) : settleOn qA eA (down vk z m) = outDown vk z eB.me (settleOn qB eB m) := by
  unfold settleOn
  simp only [dealers_down (eB := eB), missing_down (eB := eB)]
  split_ifs
  · rfl
  · rw [S.echo_down h (by simp [hf])]; rfl
  · rw [S.counted_down h, S.fileOf_down]; rfl

omit K in
theorem settle_sim (h : ∀ i, ∀ d ∈ m.held i, i ∈ (model st).committee () ∧ Canon z (members eB m) i d.1)
    (hf : m.files = fun _ => none) : settle qA eA (down vk z m) = outDown vk z eB.me (settle qB eB m) := by
  have e : countedIn eA (down vk z m) = fun i => (countedIn eB m i).map fun d => (turn z (members eB m) i d.1, d.2) :=
    funext fun i => by
      unfold countedIn down
      dsimp only
      rcases m.held i with _ | d
      · rfl
      · simp only [Option.map_some, Option.filter_some]
        split_ifs <;> rfl
  rw [settle_eq, settle_eq, e]
  refine settleOn_sim (m := { m with counted := countedIn eB m }) S (fun i d hd => ?_) hf
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 (Option.filter_eq_some_iff.1 hd).1
  exact h i y hy

theorem answer_sim (hf : m.files = fun _ => none) : _root_.Seed.Session.answer qA eA (down vk z m) X =
    outDown vk z eB.me (_root_.Seed.Session.answer qB eB m (up vk z (members eB m) X)) := by
  have e : tallyIn qA eA (down vk z m) X = tallyIn qB eB m (up vk z (members eB m) X) := funext fun i => by
    unfold tallyIn
    show (((m.held i).map _).map _).getD _ = _
    rcases k : m.held i with _ | d
    · rfl
    · simp only [Option.map_some, Option.getD_some]
      erw [S.said_down X (K.held i d k).2, S.said_down X (K.held i d k).2]
  rw [answer_eq, answer_eq, e]
  generalize tallyIn qB eB m (up vk z (members eB m) X) = t
  have S' : Sim vk z ({ m with tally := t } : Member (model st) (τ st G)).joins qA eA qB eB := S
  show answerOn qA eA (down vk z { m with tally := t }) = _
  unfold answerOn
  by_cases c : ∀ i, (t i).2 = ∅
  · exact (if_pos c).trans ((settle_sim S' K.held hf).trans (congrArg _ (if_pos c).symm))
  refine (if_neg c).trans (.trans ?_ (congrArg _ (if_neg c).symm))
  rw [S'.run_down]
  simp only [S'.parts_down K.valid, S'.me, S'.dealCoins, Option.map_map]
  refine congrArg some (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))
  exact congrArg Body.answer (funext fun j => ite_same Iff.rfl (fun _ => rfl) fun _ => rfl)

theorem file_sim (P : PartsAre z qA) (hf : m.files = fun _ => none)
    (cl : ∀ i j y a c r k, X i = some (.answer y, a, c) → y j = some r → m.joins j = some k →
      Clean z ((qB.kem.encaps k.1 r.1).1, r.2)) :
    _root_.Seed.Session.file qA eA (down vk z m) X =
      outDown vk z eB.me (_root_.Seed.Session.file qB eB m (up vk z (members eB m) X)) := by
  have e : fileTally qA eA (down vk z m) X = fileTally qB eB m (up vk z (members eB m) X) := funext fun i => by
    refine Prod.ext rfl (filter_same fun j hj => not_congr ?_)
    show (∃ d ∈ (m.held i).map _, _) ↔ _
    rcases k : m.held i with _ | d
    · simp
    · simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']
      exact S.reopens_down K.valid P X (K.told i j hj) d.1 (cl i j)
  rw [file_eq, file_eq, e]
  exact settle_sim (m := { m with tally := _ }) S K.held hf

omit S K in
theorem whole_ok (hx : ∀ h y a, X h = some (.file y, a) →
      (∀ j, ∀ p ∈ y j, Bytes p.1 ∧ p.1.length = 1568) ∧ ∀ j ∉ (model st).committee (), y j = none) (M) {h x}
    (k : wholeIn eB m (up vk z M X) h = some x) : h ∈ members eB m ∧ FileOk (missing eB m) x := by
  obtain ⟨k1, k0⟩ := Option.filter_eq_some_iff.1 k
  obtain ⟨k2, k3⟩ := of_dec k0
  obtain ⟨_, k4, k5⟩ := Option.bind_eq_some_iff.1 k1
  obtain ⟨⟨b, a⟩, k6, rfl⟩ := Option.map_eq_some_iff.1 k4
  cases b <;> cases k5
  obtain ⟨h1, h2⟩ := hx h _ a k6
  refine ⟨k2, fun j => ?_, fun j p hp => ?_⟩
  · rw [← k3]
    refine ⟨fun k => mem_dom.2 ⟨?_, k⟩, fun k => (mem_dom.1 k).2⟩
    by_contra c
    rw [fileUp, h2 j c] at k
    cases k
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hp
    rw [ctOf, if_pos (h1 j u hu).2]
    rfl

theorem echo_sim (hF : FilesAre (dealers eB m) qA qB) (hx : ∀ h y a, X h = some (.file y, a) →
      (∀ j, ∀ p ∈ y j, Bytes p.1 ∧ p.1.length = 1568) ∧ ∀ j ∉ (model st).committee (), y j = none) :
    _root_.Seed.Session.echo qA eA (down vk z m) X =
      outDown vk z eB.me (_root_.Seed.Session.echo qB eB m (up vk z (members eB m) X)) := by
  have e : wholeIn eA (down vk z m) X = fun h => (wholeIn eB m (up vk z (members eB m) X) h).map fileDown := funext fun h => by
    unfold wholeIn up
    rcases k : X h with _ | ⟨b, a⟩
    · rfl
    cases b <;> first | rfl | skip
    rename_i y
    have e1 : fileDown (G := G) (fileUp y) = y := funext fun j => by
      unfold fileDown fileUp
      rcases w : y j with _ | p
      · rfl
      · obtain ⟨h1, h2⟩ := (hx h y a k).1 j p w
        simp only [Option.map_some, ctBytes_ctOf h1 h2]
    have e2 : dom (p := model st) eB.s (fileUp (G := G) y) = dom (p := model st) eA.s y := dom_map _ _
    simp only [Option.map_some, Option.bind_some, bodyUp, fileIn, Option.filter_some, members_down (eB := eB),
      missing_down (eB := eB), e2, decide_eq_true_eq]
    split_ifs
    · rw [Option.map_some, e1]
    · rfl
  have ok := fun h x => whole_ok (vk := vk) (z := z) (eB := eB) (m := m) hx (members eB m) (h := h) (x := x)
  rw [echo_eq, echo_eq, e]
  generalize wholeIn eB m (up vk z (members eB m) X) = W at ok
  unfold echoWith
  have e3 : dom (p := model st) eA.s (fun h => (W h).map fileDown) = dom (p := model st) eB.s W := dom_map _ _
  simp only [e3, S.low]
  split_ifs
  · rfl
  generalize qB.low _ _ = L
  have e5 := Sim.echo_down (m := { m with last := some .echo, files := pick L W }) S K.canon fun h x hx =>
    ⟨dom_sub _ (ok h x (pick_some hx)).1, fun c => hF c h x (missing_eq (eB := eB) ▸ (ok h x (pick_some hx)).2)⟩
  rw [pick_map]
  erw [e5]
  rfl

theorem Sim.echo_facts (hF : FilesAre (dealers eB m) qA qB) : echoCtx qA eA (down vk z m) = echoCtx qB eB m :=
  S.echo_down K.canon fun h x hx => ⟨(K.files h x hx).1, fun c => hF c h x (K.files h x hx).2⟩

theorem coin_sim (hF : FilesAre (dealers eB m) qA qB) : _root_.Seed.Session.coin qA eA (down vk z m) X =
    outDown vk z eB.me (_root_.Seed.Session.coin qB eB m (up vk z (members eB m) X)) := by
  have e : ∀ j, (∃ a, X j = some (.echo, a)) ↔ ∃ a, up vk z (members eB m) X j = some (.echo, a) := fun j => by
    unfold up
    rcases X j with _ | ⟨b, a⟩
    · simp
    · cases b <;> simp [bodyUp]
  unfold _root_.Seed.Session.coin
  rw [S.echo_facts K hF]
  simp only [members_down (eB := eB), e, whole_down (eB := eB), dealers_down (eB := eB), share_down]
  split_ifs <;> rfl

omit S K in
theorem slices_zero (hf : qB.flat () = flat st) (g j) : ∀ a ∈ slices qB eB m g j, ∀ c : Columns st, width st #(dealers eB m) ≤ c.val → a c = 0 := by
  intro a ha c hc
  unfold slices at ha
  split_ifs at ha
  · cases ha
    erw [hf]
    refine (Finset.sum_apply _ _ _).trans (Finset.sum_eq_zero fun l _ => ?_)
    exact (congrArg (_ * ·) (flat_zero hc _ l)).trans (mul_zero _)
  · cases ha

theorem spread_sim (hF : FilesAre (dealers eB m) qA qB) (hS : SlicesAre (dealers eB m) qA qB) :
    _root_.Seed.Session.spread qA eA (down vk z m) X =
      outDown vk z eB.me (_root_.Seed.Session.spread qB eB m (up vk z (members eB m) X)) := by
  unfold _root_.Seed.Session.spread outDown
  rw [S.echo_facts K hF, Option.map_map]
  erw [S.decCoin]
  congr 1
  · funext W
    simp only [whole_down (eB := eB), S.slices_down, S.shownOf_down, fun g j => hS _ (slices_zero (eB := eB) (m := m) S.flat g j)]
    by_cases c : Whole eB m <;> simp only [c, if_true, if_false] <;> rfl
  · congr 1
    funext h
    unfold up
    rcases X h with _ | ⟨b, a⟩
    · rfl
    · cases b <;> rfl

theorem gather_sim (hF : FilesAre (dealers eB m) qA qB) (hS : SlicesAre (dealers eB m) qA qB)
    (hx : ∀ h x a s, X h = some (.spread x, a, some s) → ∀ c : Columns st, width st #(dealers eB m) ≤ c.val → s c = 0) :
    _root_.Seed.Session.gather qA eA (down vk z m) X =
      outDown vk z eB.me (_root_.Seed.Session.gather qB eB m (up vk z (members eB m) X)) := by
  have e1 : shownIn X = shownIn (up vk z (members eB m) X) := funext fun h => by
    unfold shownIn up
    rcases X h with _ | ⟨b, a⟩
    · rfl
    · cases b <;> rfl
  have e2 : slicesIn qA eA X = slicesIn qB eB (up vk z (members eB m) X) := funext fun h => by
    unfold slicesIn up
    rcases k : X h with _ | ⟨b, a, c⟩
    · rfl
    cases b <;> first | rfl | skip
    rename_i u
    rcases u with _ | u
    · rfl
    rcases c with _ | s
    · rfl
    simp only [Option.map_some, Option.bind_some, bodyUp, Option.filter_some, S.me, decide_eq_true_eq]
    rw [hS (some s) fun a ha => by cases ha; exact hx h _ a s k]
  rw [gather_eq, gather_eq, e1, e2]
  unfold gatherWith outDown
  rw [S.echo_facts K hF, missing_down (eB := eB), dealers_down (eB := eB), Option.map_bind]
  erw [S.decShown, S.decCol]
  rfl

theorem show_sim (hr : ∀ o ∈ _root_.Seed.Session.show qB eB m (up vk z (members eB m) X), ∀ t ∈ o.1.table, ∀ u, qA.root u = qB.root t) :
    _root_.Seed.Session.show qA eA (down vk z m) X =
      outDown vk z eB.me (_root_.Seed.Session.show qB eB m (up vk z (members eB m) X)) := by
  have e1 : gatheredIn X = gatheredIn (up vk z (members eB m) X) := funext fun h => by
    unfold gatheredIn up
    rcases X h with _ | ⟨b, a⟩
    · rfl
    · cases b <;> rfl
  rw [show_eq] at hr
  rw [show_eq, show_eq, e1]
  unfold showWith at hr ⊢
  rw [dealers_down (eB := eB)]
  erw [S.decCol, S.unflat]
  generalize qB.decCol _ _ _ = o at hr ⊢
  rcases o with _ | W
  · rfl
  show m.coin.bind _ = outDown vk z eB.me (m.coin.bind _)
  change ∀ o ∈ m.coin.bind _, _ at hr
  rcases k : m.coin with _ | g
  · rfl
  rw [k] at hr
  have e2 : ∀ y, tableOf qA eA (down vk z m) g y = (fun t => ⟨t.s, (t.run, members eB m), t.dealers, t.listed, t.coin,
      fun j h => (t.capsule j h).map ctBytes, t.entry⟩) (tableOf qB eB m g y) := fun y => by
    unfold tableOf
    rw [S.run_down, dealers_down (eB := eB)]
    have e3 : dom (p := model st) eA.s (down vk z m).files = dom (p := model st) eB.s m.files := dom_map _ _
    have e4 : ∀ h j, ((down vk z m).files h).bind (· j) = ((m.files h).bind (· j)).map fun y => (ctBytes y.1, y.2) := fun h j => by
      show ((m.files h).map _).bind _ = _
      cases m.files h <;> rfl
    simp only [e3, e4, Option.map_map]
    rfl
  simp only [Option.bind_some]
  rw [hr _ rfl _ rfl, e2, show (down vk z m).coin = some g from k]
  rfl

end Refine.Seed.SessionTop.Proof.Machine
