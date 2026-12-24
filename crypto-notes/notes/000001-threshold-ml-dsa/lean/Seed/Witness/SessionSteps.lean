import Seed.Witness.SessionForms
import Seed.Witness.SessionFrame
/-! # Honest rounds in closed form: each step on honest posts -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Session
open Classical Finset Common Seed.Uq Seed.Session Seed.Session.Frame
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  (z : w.Draws Y) (r : w.τ.Run)

/-- The points of a member at j that got the posts of the dealers in A. -/
def heldOf (A : Finset F) (j : F) : F → Option (Dealing (F := F) w.τ × Option p.Row) :=
  fun i => if i ∈ A then some (hdealing z r i, some (hshare z r i j).1) else none
def countedOf (D : Finset F) : F → Option (Dealing (F := F) w.τ) :=
  fun i => if i ∈ D then some (hdealing z r i) else none
def goodsOf (A : Finset F) : F → Option (Bool × w.τ.Id) :=
  fun i => if i ∈ A then some (true, r, i, hdealing z r i) else none
def countedAt (D : Finset F) : w.τ.Counted := (r, fun i => (countedOf z r D i).map fun d => (r, i, d))
def echoedAt (D : Finset F) (L : F → Option (File p w.τ)) : w.τ.Echoed :=
  (countedAt z r D, fun h => (L h).map fun y => (countedAt z r D, h, y))
/-- The point at j of the sharings of P(j') and its mask. -/
def columnAt (D : Finset F) (j' j : F) : Pairs p :=
  through (w.base.low (p.T r.1) D) (fun i => (hshare z r i j).1.1) j'
def fileAt (D : Finset F) (j : F) : File p w.τ := fun j' => if j' ∈ p.committee r.1 \ D then
  some ((w.filed r j j').1, columnAt z r D j' j - truePairs z r j' j) else none

variable {z r} {π : Pr} {m : Member p w.τ} {x : Inbox p w.τ} {As D : Finset F}
/-- The member of process π is in the run r, which has T or more members. -/
structure In (π : Pr) (m : Member p w.τ) (r : w.τ.Run) : Prop where
  run : (w.attempt π, m.joins) = r
  me : w.point π ∈ w.membersOf r
  many : p.T r.1 ≤ #(w.membersOf r)
  own : m.joins (w.point π) = some (w.keys π)
/-- It holds the points of the dealers in As and counts those in D. -/
structure Has (z : w.Draws Y) (π : Pr) (m : Member p w.τ) (r : w.τ.Run) (As D : Finset F) : Prop extends In π m r where
  held : m.held = heldOf z r As (w.point π)
  counted : m.counted = countedOf z r D
  sub : D ⊆ As
  sub' : As ⊆ w.membersOf r
  many' : p.T r.1 ≤ #D

theorem deal_step {J : Joins (F := F) w.τ} (hl : m.last = some .join)
    (hx : ∀ j, (x j).map (·.1) = (J j).map fun y => .join y.1 y.2)
    (hJ : ∀ j, (J j).isSome → j ∈ p.committee (w.attempt π)) (hme : J (w.point π) = some (w.keys π))
    (hT : p.T (w.attempt π) ≤ #(w.membersOf (w.attempt π, J))) :
    round w.plan (w.env z π) m x = some ({ m with last := some .deal, joins := J }, .run (w.attempt π, J),
      .deal (hdealing z (w.attempt π, J) (w.point π)), hparts z (w.attempt π, J) (w.point π), fun _ => none) := by
  simp only [Session.round, hl]
  rw [deal_form (q := w.plan) (e := w.env z π) hx hJ hme hT, dealing_eq, funext (parts_eq π _)]
  rfl

theorem state_step (hw : w.Ok N B ε η) (h : In π m r) (hl : m.last = some .deal) (hA : As ⊆ w.membersOf r)
    (hx : ∀ i, x i = if i ∈ As then some (.deal (hdealing z r i), hparts z r i (w.point π), none) else none) :
    round w.plan (w.env z π) m x = some ({ m with last := some .state, held := heldOf z r As (w.point π) }, .run r,
      .state (goodsOf z r As), fun _ => none, fun _ => none) := by
  obtain ⟨rfl, h2, h3, h4⟩ := h
  have e : ∀ i, receive w.plan (w.env z π) m x i = if i ∈ As then
      some ((hdealing z (w.attempt π, m.joins) i, some (hshare z (w.attempt π, m.joins) i (w.point π)).1), some true)
      else none := fun i => by
    have hxi := hx i
    split_ifs at hxi ⊢ with hi
    · by_cases e : i = w.point π
      · subst e
        rw [← sharing_eq]
        exact receive_own (e := w.env z π) hxi h2
      · have hj : w.point π ∈ (w.membersOf (w.attempt π, m.joins)).erase i := mem_erase.2 ⟨Ne.symm e, h2⟩
        have ha := accepted_honest (z := z) hw ⟨hA hi, h3⟩ hj rfl rfl h4
        obtain ⟨y, hy⟩ : ∃ y, hparts z (w.attempt π, m.joins) i (w.point π) = some y :=
          ⟨_, (if_pos hj).trans (by rw [dealt, show (w.attempt π, m.joins).2 _ = _ from h4]; rfl)⟩
        rw [accepted, show (hdealing z (w.attempt π, m.joins) i).1 (w.point π) = some y from hy,
          Option.bind_some, keyAt_keys _ h4] at ha
        exact receive_other (e := w.env z π) (hy ▸ hxi) (hA hi) e hy.symm ha
    · exact receive_none hxi
  simp only [Session.round, hl, state, plain, e]
  congr 3
  · funext i; simp only [heldOf]; split_ifs <;> rfl
  · congr 2; funext i; simp only [goodsOf]; split_ifs <;> rfl

theorem Has.dealers (h : Has z π m r As D) : dealers (w.env z π) m = D := by
  ext i
  obtain ⟨⟨rfl, -, -, -⟩, -, h2, h3, h4, -⟩ := h
  rw [Session.dealers, mem_dom, h2, countedOf]
  exact ⟨fun a => by by_contra b; simp [b] at a, fun a => ⟨membersOf_subset (h4 (h3 a)), by simp [a]⟩⟩
theorem Has.missing (h : Has z π m r As D) : missing (w.env z π) m = p.committee r.1 \ D := by
  rw [Session.missing, h.dealers, ← h.run]; rfl
theorem Has.share (h : Has z π m r As D) {i : F} (hi : i ∈ D) :
    Session.share m i = some (hshare z r i (w.point π)).1 := by
  simp [Session.share, h.held, heldOf, h.sub hi]
theorem Has.whole (h : Has z π m r As D) : Whole (w.env z π) m := fun i hi => by
  rw [h.share (h.dealers ▸ hi)]; rfl
theorem Has.column (hw : w.Ok N B ε η) (h : Has z π m r As D) (j : F) :
    column w.plan (w.env z π) m j = columnAt z r D j (w.point π) := by
  rw [Session.column, h.dealers, columnAt]
  have e : (w.env z π).s = r.1 := congrArg Prod.fst h.run
  rw [e]
  exact through_congr (fun i hi => by rw [h.share ((hw.low _ _ h.many').1 hi)]; rfl) j
theorem Has.countedCtx (h : Has z π m r As D) : countedCtx w.plan (w.env z π) m = countedAt z r D := by
  rw [Session.countedCtx, h.counted, countedAt, ← h.run]; rfl
theorem Has.echoCtx (h : Has z π m r As D) : echoCtx w.plan (w.env z π) m = echoedAt z r D m.files := by
  rw [Session.echoCtx, h.countedCtx]; rfl
theorem Has.fileOf (hw : w.Ok N B ε η) (h : Has z π m r As D) :
    fileOf w.plan (w.env z π) m = fileAt z r D (w.point π) := by
  funext j
  have h0 : w.point π ≠ 0 := fun e => hw.zero _ (e ▸ hw.point π)
  have hp := pairs_file (z := z) π m h0 j
  simp only [Session.fileOf, fileAt, h.missing, h.whole, and_true, h.column hw]
  split_ifs
  · rw [← h.run, ← hp]; rfl
  · rfl

/-- The tally from the statements of the members in Bs, where the member b got the posts of the dealers in a b. -/
def tallyOf (As Bs : Finset F) (a : F → Finset F) : F → ℕ × Finset F :=
  fun i => if i ∈ As then (#{b ∈ Bs | i ∈ a b}, ∅) else (0, ∅)
theorem answer_step (hw : w.Ok N B ε η) (h : In π m r) (hl : m.last = some .state)
    (hh : m.held = heldOf z r As (w.point π)) (hf : m.files = fun _ => none) (hA : As ⊆ w.membersOf r) {Bs : Finset F}
    {a : F → Finset F} (hB : Bs ⊆ w.membersOf r)
    (hx : ∀ b, (x b).map (·.1) = if b ∈ Bs then some (.state (goodsOf z r (a b))) else none)
    (hD : ∀ i, i ∈ D ↔ i ∈ As ∧ p.T r.1 ≤ #{b ∈ Bs | i ∈ a b}) (hT : p.T r.1 ≤ #D) :
    let m' := { m with tally := tallyOf As Bs a, counted := countedOf z r D }
    Has z π m' r As D ∧ round w.plan (w.env z π) m x = if p.committee r.1 \ D = ∅ then
      some ({ m' with last := some .echo }, .echoed (echoedAt z r D fun _ => none), .echo, fun _ => none,
        fun _ => none)
    else some ({ m' with last := some .file }, .counted (countedAt z r D), .file (fileAt z r D (w.point π)),
      fun _ => none, fun _ => none) := by
  intro m'
  have hm : Has z π m' r As D := ⟨⟨h.run, h.me, h.many, h.own⟩, hh, rfl, fun i hi => ((hD i).1 hi).1, hA, hT⟩
  refine ⟨hm, ?_⟩
  have hs : ∀ i c, said w.plan (w.env z π) m x i (hdealing z r i) c = if c then {b ∈ Bs | i ∈ a b} else ∅ := by
    intro i c
    ext b
    have hr : runOf w.plan (w.env z π) m = r := h.run
    have hM : members (w.env z π) m = w.membersOf r := by rw [← h.run]; rfl
    rw [said, mem_filter, hr, hM]
    have hb := hx b
    constructor
    · rintro ⟨-, y, a', c', e1, e2⟩
      rw [e1] at hb
      by_cases hb' : b ∈ Bs <;> simp only [hb', if_true, if_false, Option.map_some, Option.some.injEq,
        reduceCtorEq, Body.state.injEq] at hb
      subst hb
      by_cases hi : i ∈ a b <;> simp [goodsOf, hi] at e2
      simp [e2.1, hb', hi]
    · intro hb'
      cases c <;> simp only [Bool.false_eq_true, if_false, notMem_empty, if_true, mem_filter] at hb'
      rw [if_pos hb'.1] at hb
      obtain ⟨⟨b', a', c'⟩, e1, e2⟩ := Option.map_eq_some_iff.1 hb
      exact ⟨hB hb'.1, _, a', c', by rw [e1, ← e2], if_pos hb'.2⟩
  have e : (w.env z π).s = r.1 := congrArg Prod.fst h.run
  simp only [Session.round, hl]
  rw [answer_form (t := tallyOf As Bs a) (fun i => by simp only [hh, heldOf, tallyOf]; split_ifs <;> simp [hs])
      (fun i => by simp only [tallyOf]; split_ifs <;> rfl),
    settle_form (c := countedOf z r D) (fun i => by
      simp only [hh, heldOf, countedOf, tallyOf, e]
      by_cases hi : i ∈ As <;> simp [hi, hD]) (hm.dealers.symm ▸ e ▸ hT)]
  change (if missing (w.env z π) m' = ∅ then plain _ (.echoed (echoCtx w.plan (w.env z π) m')) _ else
    plain _ (.counted (countedCtx w.plan (w.env z π) m')) (.file (fileOf w.plan (w.env z π) m'))) = _
  rw [hm.missing, hm.echoCtx, hm.countedCtx, hm.fileOf hw, show m'.files = fun _ => none from hf]
  rfl

/-- An honest dealer's answer to a complaint of j passes at each process in the run, for any KEM, so a complaint on it
is closed. -/
theorem answer_passes (h0 : (0 : F) ∉ p.committee r.1) (h : (w.attempt π, m.joins) = r) {i j : F}
    (hj : j ∈ (w.membersOf r).erase i) {y a c} (hx : x i = some (.answer y, a, c))
    (hy : y j = (hparts z r i j).map fun o => (w.coins r i j false, o.2)) :
    reopens w.plan (w.env z π) m x i j (hdealing z r i) := by
  subst h
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 (mem_dom.1 (mem_of_mem_erase hj)).2
  obtain ⟨o, ho, ha⟩ := hchecked_honest (z := z) h0 hj (by rw [dealt, hκ]; rfl)
  exact ⟨y, a, c, (w.coins (w.attempt π, m.joins) i j false, o), κ, hx, hy.trans (by rw [ho]; rfl), hκ, ho.symm,
    Option.isSome_iff_exists.2 ⟨_, ha⟩⟩
/-- The frame of 25 parties with f = 8 and T = 17, with a KEM that decapsulates each ciphertext to another key. -/
def lossy (row : U → V) (keyed : V → Prop) :=
  let w := sizedFrame 25 8 17 1 row keyed
  { w with base := { w.base with kem := ⟨fun _ => ((), ()), fun _ c => (c, c), fun _ c => c + 1⟩ } }
/-- The run that lists all 25 parties with their own keys. -/
def lossyRun (row : U → V) (keyed : V → Prop) : (lossy row keyed).τ.Run :=
  ((), fun l => if h : l ∈ pts 25 then some ((lossy row keyed).keys (⟨l, h⟩, 0)) else none)
/-- Where each dealt ciphertext fails, the session's premises do not hold, and the answers still pass. -/
theorem answer_passes_lossy (row : U → V) (keyed : V → Prop) (z : (lossy row keyed).Draws Y) (π ρ σ : pts 25 × Fin 1)
    (hne : σ ≠ ρ) : let w := lossy row keyed; let r := lossyRun row keyed; let i := w.point ρ; let j := w.point σ
    (∃ c ∈ w.dealt r i j, w.decaps (.inl σ) c.1 ≠ c.2) ∧ (∀ N B ε η, ¬ w.Ok N B ε η) ∧
    reopens w.plan (w.env z π) { joins := r.2 } (fun l => some (.answer fun l' =>
      (hparts z r l l').map fun o => (w.coins r l l' false, o.2), none, none)) i j (hdealing z r i) := by
  intro w r i j
  have e : r.2 j = some (w.keys σ) :=
    (dif_pos σ.1.2).trans (congrArg (some <| w.keys ·) (Prod.ext rfl (Subsingleton.elim ..)))
  have ne : ∀ c : Key, c + 1 ≠ c := fun c a => absurd (add_eq_left.1 a) (by decide)
  refine ⟨⟨(w.coins r i j false, w.coins r i j false), by rw [dealt, e]; rfl, ne _⟩,
    fun _ _ _ _ hw => ne _ (hw.exact r i j).2,
    answer_passes (fun h => zero_notMem_pts h) rfl
      ((@mem_erase _ (_) ..).2 ⟨fun a => hne ?_, mem_dom.2 ⟨σ.1.2, by rw [e]; rfl⟩⟩) rfl rfl⟩
  exact Prod.ext (Subtype.ext a) (Subsingleton.elim ..)

/-- The files that a member lists when it gets those of the members in Bs. -/
def listedOf (z : w.Draws Y) (r : w.τ.Run) (D Bs : Finset F) : F → Option (File p w.τ) :=
  fun h => if h ∈ w.base.low (2 * p.f r.1 + 1) Bs then some (fileAt z r D h) else none
theorem echo_step (hw : w.Ok N B ε η) (h : Has z π m r As D) (hl : m.last = some .file) {Bs : Finset F}
    (hB : Bs ⊆ w.membersOf r) (hT : 2 * p.f r.1 + 1 ≤ #Bs)
    (hx : ∀ b, (x b).map (·.1) = if b ∈ Bs then some (.file (fileAt z r D b)) else none) :
    round w.plan (w.env z π) m x = some ({ m with last := some .echo, files := listedOf z r D Bs },
      .echoed (echoedAt z r D (listedOf z r D Bs)), .echo, fun _ => none, fun _ => none) := by
  have e : (w.env z π).s = r.1 := congrArg Prod.fst h.run
  have hM : members (w.env z π) m = w.membersOf r := by rw [← h.run]; rfl
  have hL : (fun b => if b ∈ w.plan.low (2 * p.f (w.env z π).s + 1) Bs then
      (if b ∈ Bs then some (fileAt z r D b) else none) else none) = listedOf z r D Bs := by
    funext b
    rw [e, listedOf]
    by_cases hb : b ∈ w.base.low (2 * p.f r.1 + 1) Bs
    · rw [if_pos hb, if_pos (show b ∈ w.plan.low _ _ from hb), if_pos ((hw.low _ _ hT).1 hb)]
    · rw [if_neg hb, if_neg (show b ∉ w.plan.low _ _ from hb)]
  have h' : Has z π { m with last := some .echo, files := listedOf z r D Bs } r As D :=
    ⟨⟨h.run, h.me, h.many, h.own⟩, h.held, h.counted, h.sub, h.sub', h.many'⟩
  simp only [Session.round, hl]
  rw [echo_form (hM ▸ hB) (e ▸ hT) (fun b => ?_) hx, hL, h'.echoCtx]
  · rfl
  · ext j
    rw [mem_dom, h.missing, e, fileAt]
    by_cases hj : j ∈ p.committee r.1 \ D
    · simp [hj, (mem_sdiff.1 hj).1]
    · simp only [hj]; simp

variable (z r D) in
def coinAt (j : F) : p.Coin := ∑ i ∈ D, (hshare z r i j).1.2
variable (z r D) in
def entriesAt (g : p.Coin) (j : F) : Entries p := fun v j' => if j' ∈ D then
  ((columnAt z r D j' j v - (hshare z r j' j).1.1 v).1, tag g ((hshare z r j' j).1.1 v)) else 0
variable (z r D) in
/-- The slice from the member at j to the member at j'. -/
def sliceAt (g : p.Coin) (j j' : F) : Col → F :=
  ∑ l, (Dealing.basis (p.f r.1) l).eval j' • w.base.flat r.1 D (entriesAt z r D g j) l
variable (z r D) in
def slicesAt (g : p.Coin) (j j' : F) : Option (Col → F) :=
  if j' ∈ w.membersOf r then some (sliceAt z r D g j j') else none
variable (z r D) in
def shownAt (g : p.Coin) (j : F) : Shown p :=
  fun y => if y.2.1 ∈ p.committee r.1 \ D then tag g (columnAt z r D y.2.1 j y.1) y.2.2 else 0
variable (r D) in
def tableAt (L : F → Option (File p w.τ)) (W : F → Shown p) (g : p.Coin) (y : Entries p) : w.τ.Root where
  s := r.1
  run := r
  dealers := D
  listed := dom (p := p) r.1 L
  coin := g
  capsule j h := ((L h).bind (· j)).map (·.1)
  entry v j h := if h = 0 then y v j else
    let o := (((L h).bind (· j)).map (·.2 v)).getD 0
    (o.1, (fun l => W h (v, j, l)) - tag g o)

variable {Bs : Finset F}
theorem coin_step (h : Has z π m r As D) (hl : m.last = some .echo) (hB : Bs ⊆ w.membersOf r) (hT : p.T r.1 ≤ #Bs)
    (hx : ∀ b ∈ Bs, (x b).map (·.1) = some .echo) :
    round w.plan (w.env z π) m x = some ({ m with last := some .coin, passed := true },
      .echoed (echoedAt z r D m.files), .coin (some (coinAt z r D (w.point π))), fun _ => none, fun _ => none) := by
  have e : (w.env z π).s = r.1 := congrArg Prod.fst h.run
  have hM : members (w.env z π) m = w.membersOf r := by rw [← h.run]; rfl
  simp only [Session.round, hl]
  rw [coin_form (hM ▸ hB) (e ▸ hT) hx, if_pos h.whole, h.echoCtx, h.dealers, coinAt,
    sum_congr rfl fun i hi => by rw [h.share hi]]
  rfl
theorem Has.entries (hw : w.Ok N B ε η) (h : Has z π m r As D) (g : p.Coin) :
    entries w.plan (w.env z π) m g = entriesAt z r D g (w.point π) := by
  funext v j
  simp only [Session.entries, entriesAt, h.dealers, h.column hw]
  split_ifs with hj
  · rw [h.share hj]; rfl
  · rfl
theorem Has.slices (hw : w.Ok N B ε η) (h : Has z π m r As D) (g : p.Coin) :
    slices w.plan (w.env z π) m g = slicesAt z r D g (w.point π) := by
  funext j
  rw [Session.slices, h.entries hw, h.dealers]
  obtain rfl := h.run
  rfl
theorem spread_step (hw : w.Ok N B ε η) (h : Has z π m r As D) (hl : m.last = some .coin) {W}
    (hx : ∀ b, (x b).map (·.1) = if b ∈ Bs then some (.coin (some (coinAt z r D b))) else none)
    (hW : w.base.decCoin r.1 (fun b => if b ∈ Bs then some (coinAt z r D b) else none) = some W) :
    round w.plan (w.env z π) m x = some ({ m with last := some .spread, coin := some (W 0) },
      .echoed (echoedAt z r D m.files),
      .spread (some (slicesAt z r D (W 0) (w.point π), shownAt z r D (W 0) (w.point π))), fun _ => none,
      slicesAt z r D (W 0) (w.point π)) := by
  have e : (w.env z π).s = r.1 := congrArg Prod.fst h.run
  have hs : shownOf w.plan (w.env z π) m (W 0) = shownAt z r D (W 0) (w.point π) := by
    funext y
    simp only [shownOf, shownAt, h.missing, h.column hw]
  simp only [Session.round, hl]
  rw [spread_form hx (W := W) (e ▸ hW) h.whole, h.echoCtx, h.slices hw, hs]
  rfl
theorem gather_step (h : Has z π m r As D) (hl : m.last = some .spread) {g W W'}
    (hx : ∀ b, x b = if b ∈ Bs then
      some (.spread (some (slicesAt z r D g b, shownAt z r D g b)), none, slicesAt z r D g b (w.point π)) else none)
    (hW : (if p.committee r.1 \ D = ∅ then some 0 else w.base.decShown r.1 (p.committee r.1 \ D)
      fun b => if b ∈ Bs then some (shownAt z r D g b) else none) = some W)
    (hW' : w.base.decCol r.1 D (fun b => if b ∈ Bs then some (sliceAt z r D g b (w.point π)) else none) = some W') :
    round w.plan (w.env z π) m x = some ({ m with last := some .gather, shown := W },
      .echoed (echoedAt z r D m.files), .gather (some (W' 0)), fun _ => none, fun _ => none) := by
  have e : (w.env z π).s = r.1 := congrArg Prod.fst h.run
  have hs : ∀ b, slicesAt z r D g b (w.point π) = some (sliceAt z r D g b (w.point π)) := fun b => if_pos h.me
  simp only [Session.round, hl]
  rw [gather_form (d := slicesAt z r D g) (c := fun b => sliceAt z r D g b (w.point π)) (W := W) (W' := W')
    (by simpa only [hs] using hx) (fun b => (hs b).symm) (by rw [h.missing, e]; exact hW)
    (by rw [h.dealers, e]; exact hW'), h.echoCtx]
  rfl
theorem show_step (h : Has z π m r As D) (hl : m.last = some .gather) {y : F → Col → F} {g W}
    (hx : ∀ b, (x b).map (·.1) = if b ∈ Bs then some (.gather (some (y b))) else none) (hg : m.coin = some g)
    (hW : w.base.decCol r.1 D (fun b => if b ∈ Bs then some (y b) else none) = some W) :
    let t := tableAt r D m.files m.shown g (w.base.unflat r.1 D fun l => W (-((l.val : F) + 1)))
    round w.plan (w.env z π) m x = some ({ m with last := some .show, table := some t }, .sid r.1, .show t,
      fun _ => none, fun _ => none) := by
  have e : (w.env z π).s = r.1 := congrArg Prod.fst h.run
  simp only [Session.round, hl]
  rw [show_form hx (W := W) (by rw [h.dealers, e]; exact hW) hg]
  unfold tableOf tableAt
  rw [h.dealers]
  obtain rfl := h.run
  rfl

/-! ## Honest posts lie on polynomials, so decoders that find accept them -/
theorem poly_pi {I M : Type} [AddCommGroup M] [Module F M] {n : ℕ} {g : F → I → M} (h : ∀ i, Poly n (g · i)) :
    Poly n g := by
  choose c hc using h
  exact ⟨fun k i => c i k, fun x => funext fun i => by simp [hc]⟩
theorem poly_at {I M : Type} [AddCommGroup M] [Module F M] {n : ℕ} {g : F → I → M} (h : Poly n g) (i : I) :
    Poly n (g · i) := h.map (LinearMap.proj i)
theorem finds {I : Type} {f : ℕ} {dec} (hd : Finds (F := F) (I := I) f dec) {y : F → I → F} (hy : Poly (f + 1) y)
    (hB : 2 * f + 1 ≤ #Bs) : ∃ W, dec (fun b => if b ∈ Bs then some (y b) else none) = some W :=
  Option.isSome_iff_exists.1 (hd y Bs (poly_at hy) hB)
theorem sound_eq {I : Type} {f : ℕ} {dec} (hd : Sound (F := F) (I := I) f dec) {y W : F → I → F}
    (hy : Poly (f + 1) y) (hW : dec (fun b => if b ∈ Bs then some (y b) else none) = some W) : W = y := by
  funext a i
  obtain ⟨h1, J, h2, h3⟩ := hd _ W hW i
  rw [← through_poly (m := f + 1) (g := (W · i)) h1 (J := J) (by omega) a,
    ← through_poly (poly_at hy i) (J := J) (by omega) a]
  refine through_congr (fun b hb => ?_) a
  obtain ⟨c, e1, e2⟩ := h3 b hb
  split_ifs at e1
  · exact e2.symm.trans (congrFun (Option.some.inj e1).symm i)
  · cases e1

variable (hw : w.Ok N B ε η) (hD : D ⊆ w.membersOf r) (hT : p.T r.1 ≤ #D)
include hw hD hT
theorem poly_row {i : F} (hi : i ∈ D) : Poly (p.f r.1 + 1) fun j => (hshare z r i j).1 :=
  (poly_hshare hw ⟨hD hi, hT.trans (card_le_card hD)⟩).map (LinearMap.fst F _ _)
theorem poly_coinAt : Poly (p.f r.1 + 1) (coinAt z r D) :=
  Poly.sum D fun _ hi => (poly_row hw hD hT hi).map (LinearMap.snd F _ _)
theorem poly_columnAt (j : F) : Poly (p.f r.1 + 1) (columnAt z r D j) :=
  Poly.sum _ fun _ hi => ((poly_row hw hD hT ((hw.low _ _ hT).1 hi)).map (LinearMap.fst F _ _)).smul _
omit hw hD hT in
theorem poly_tag {n : ℕ} (g : p.Coin) {v : V} {y : F → p.Pair v} (h : Poly n y) : Poly n fun j => tag g (y j) :=
  (h.map (LinearMap.snd F _ _)).add ((h.map (LinearMap.fst F _ _)).map (p.mac v g))
omit hw hD hT in
theorem poly_zero {M : Type} [AddCommGroup M] [Module F M] {n : ℕ} : Poly n fun _ : F => (0 : M) :=
  ⟨0, fun _ => by simp⟩
theorem poly_entriesAt (g : p.Coin) : Poly (p.f r.1 + 1) (entriesAt z r D g) := by
  have key : ∀ v j', Poly (p.f r.1 + 1) fun j => entriesAt z r D g j v j' := fun v j' => by
    simp only [entriesAt]
    split_ifs with hj
    · have h1 : Poly (p.f r.1 + 1) fun j => (hshare z r j' j).1.1 v :=
        ((poly_row (z := z) hw hD hT hj).map (LinearMap.fst F _ _)).map (LinearMap.proj v)
      have h2 : Poly (p.f r.1 + 1) fun j => columnAt z r D j' j v :=
        (poly_columnAt (z := z) hw hD hT j').map (LinearMap.proj v)
      simpa using (((h2.sub h1).map (LinearMap.fst F _ _)).map (LinearMap.inl F _ p.Tag)).add
        ((poly_tag g h1).map (LinearMap.inr F (p.Pad v) _))
    · exact poly_zero
  choose c hc using key
  exact ⟨fun k v j' => c v j' k, fun x => funext fun v => funext fun j' => by simp [hc]⟩
theorem poly_shownAt (g : p.Coin) : Poly (p.f r.1 + 1) (shownAt z r D g) := poly_pi fun y => by
  simp only [shownAt]
  split_ifs
  · exact poly_at (poly_tag g ((poly_columnAt (z := z) hw hD hT y.2.1).map (LinearMap.proj y.1))) y.2.2
  · exact poly_zero
theorem poly_sliceAt (g : p.Coin) (j' : F) : Poly (p.f r.1 + 1) (sliceAt z r D g · j') :=
  Poly.sum _ fun l _ => (poly_at ((poly_entriesAt hw hD hT g).map (w.base.flat r.1 D)) l).smul _
omit hw hD hT in
theorem poly_sliceAt' (g : p.Coin) (j : F) : Poly (p.f r.1 + 1) (sliceAt z r D g j) :=
  Poly.sum _ fun l _ => by
    have hd : (Dealing.basis (F := F) (p.f r.1) l).natDegree < p.f r.1 + 1 := by
      refine Nat.lt_succ_of_le ((Polynomial.natDegree_prod_le _ _).trans ?_)
      refine (sum_le_sum (g := fun _ => 1) fun m _ => ?_).trans (by simp)
      exact (Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_X_add_C _).le
    exact ⟨fun k => (Dealing.basis (p.f r.1) l).coeff k • w.base.flat r.1 D (entriesAt z r D g j) l, fun x => by
      dsimp only
      rw [Polynomial.eval_eq_sum_range' hd, sum_smul]
      exact sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]⟩
end Seed.Witness.Session
