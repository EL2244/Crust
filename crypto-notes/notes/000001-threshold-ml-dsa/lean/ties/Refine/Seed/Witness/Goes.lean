import Seed.Witness.PhaseSteps

/-! # An honest batch of the machine, in closed form

All active parties join, deal and go, and each post reaches each member. This holds for any plan whose sizes, orders and
decoders are as Fits says. -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.Witness

open Classical Finset _root_.Seed _root_.Seed.Phase

/-- A plan with the tables of H, the batch's number and the parties left out, what each party reads, the points of the
tails, and the digest of slices once T go signatures came. -/
structure Goes (F : Type) [Field F] (τ : Types) where
  q : Plan F τ
  H : Tables F τ
  b : Fin (τ.f + 2)
  X : Finset F
  e : F → Env F τ
  T : F → τ.Tl → F
  sl : Option (Slice F τ) → τ.SliceD

namespace Goes
variable {F : Type} [Field F] {τ : Types} (w : Goes F τ)

def n : τ.Name := w.q.name w.b w.X
def A : Finset F := w.q.committee \ w.X
def seed (j : F) : τ.Bs := (w.e j).seed w.n
def on {β : Type} (g : F → β) (i : F) : Option β := if i ∈ w.A then some (g i) else none
def ek (j : F) : τ.EK := (keyPair w.q w.H w.n j (w.seed j)).1
def fr : Frame F τ := ⟨w.n, w.A, w.on w.ek⟩
def run : τ.Run := w.fr.run w.q
def dl (i : F) : Dealing F τ := dealing w.q w.H w.fr i (w.seed i)
def share (i : F) (κ : Bool) (j : F) : τ.I → F := (sharing w.q w.H w.fr i (w.seed i) κ j).1
def shares (j : F) : F → Option (Shares F τ) := w.on fun i κ => w.share i κ j
def counted : τ.Counted := w.q.counted w.run fun i => (w.on w.dl i).map (w.q.id w.run i)
def values (j : F) : τ.V → F := valuesOf w.q w.A (w.shares j)
def masked (j : F) : Slot τ → F := maskedOf w.q w.A (w.shares j)
/-- The squares, the digits, the points of the keys and offsets, the opened list and its root. -/
def y : Slot τ → F := trim w.q (colAt (w.masked 0))
def ω (l : τ.Dg) : F := w.values 0 (w.q.digit l)
def keys (j : F) : Slot τ → F := w.q.lin w.y w.ω (w.values j, w.T j) + w.q.const w.y w.ω
def opened : Slot τ → F := listOf (colAt (w.keys 0))
def root : τ.Root := w.q.root w.y w.ω w.opened
def go : τ.Go := w.q.go w.counted w.y
/-- The plan of the round after k rounds. -/
def planAt (k : ℕ) : Plan F τ := if k ≤ 6 then w.q else { w.q with slice := w.sl }
def stepAt : ℕ → Step
  | 0 => .join | 1 => .deal | 2 => .state | 3 => .spread | 4 => .gather | 5 => .decide | 6 => .digits | 7 => .spreadKeys
  | 8 => .gatherKeys | _ => .show
/-- The post of the member at j in round k + 1. -/
def postAt : ℕ → F → Post F τ
  | 0, j => (.name w.n, .join (w.ek j), fun _ => none, fun _ => none)
  | 1, j => (.run w.run, .deal (w.dl j), parts w.q w.H w.fr j (w.seed j), fun _ => none)
  | 2, _ => (.run w.run, .state (w.on fun i => (true, w.q.id w.run i (w.dl i))), fun _ => none, fun _ => none)
  | 3, j => (.counted w.counted, .spread fun i => w.q.slice (slices w.A (w.masked j) i), fun _ => none,
      slices w.A (w.masked j))
  | 4, j => (.counted w.counted, .gather (some (w.q.read w.counted
      (w.on fun i r => w.q.slice (slices w.A (w.masked i) r)), some (colAt (w.masked 0) j))), fun _ => none, fun _ => none)
  | 5, _ => (.name w.n, .decide (some w.go), fun _ => none, fun _ => none)
  | 6, j => (.go w.go, .digits fun l => w.values j (w.q.digit l), fun _ => none, fun _ => none)
  | 7, j => (.go w.go, .spreadKeys (some fun i => w.sl (slices w.A (w.keys j) i)), fun _ => none, slices w.A (w.keys j))
  | 8, j => (.go w.go, .gatherKeys (some (colAt (w.keys 0) j)), fun _ => none, fun _ => none)
  | _, _ => (.sid, .show w.root, fun _ => none, fun _ => none)

/-- The state of the member at j after k rounds. -/
structure Has (k : ℕ) (j : F) (m : Member F τ) : Prop where
  batch : m.batch = w.b
  out : m.out = w.X
  last : m.last = if k = 0 then none else some (stepAt (k - 1))
  joins : 2 ≤ k → m.joins = some (w.on w.ek)
  held : 3 ≤ k → m.held = w.on w.dl
  shares : k = 3 → m.shares = w.shares j
  values : 4 ≤ k → m.values = some (w.values j)
  squares : 6 ≤ k → m.squares = some w.y
  digits : 8 ≤ k → m.digits = some w.ω
  opened : 10 ≤ k → m.opened = some w.opened
  went : m.went = true ↔ 7 ≤ k
  seen : ∀ s, k ≤ s.rank → ∀ i, m.seen s i = none
  idle : k ≤ 5 → m.squares = none

/-- The member at j reads the post of each active party in round k + 1, with the slice for j, and in a dealing with the
part for j. -/
def Gets (k : ℕ) (j : F) (v : Step → F → Option (Got F τ)) : Prop := ∀ i ∈ w.A,
  ∃ a, v (stepAt k) i = some ((w.postAt k i).2.1, a, (w.postAt k i).2.2.2 j) ∧ (k = 1 → a = (w.postAt k i).2.2.1 j)
/-- Each ciphertext of the dealings decapsulates to its key. -/
def Exact : Prop := ∀ i ∈ w.A, ∀ j ∈ w.A, i ≠ j →
  let c := w.q.kem.encaps (w.ek j) (w.H.coins w.run i (w.seed i) j)
  w.q.kem.decaps (keyPair w.q w.H w.n j (w.seed j)).2 c.1 = c.2
/-- The sizes, orders and decoders serve a batch of all active parties. Z holds the slices of the keys. -/
structure Fits (Z : Set (Slice F τ)) : Prop where
  batch : w.b.val ≤ τ.f
  out : #w.X ≤ τ.f
  wide : 2 * τ.f < #w.A
  many : 0 < w.q.T ∧ w.q.T ≤ #w.A
  zero : (0 : F) ∉ w.A
  me : ∀ j ∈ w.A, (w.e j).me = j
  tails : ∀ j ∈ w.A, (w.e j).tails = some (w.T j)
  low : Low τ.f w.T
  streamed : ∀ d, ∀ i ∈ w.A, #(w.q.streamed w.A d i) ≤ d
  digits : ∀ W, Low τ.f W → w.q.decDigits (w.on W) = some W
  squares : ∀ W, Low τ.f W → w.q.decCol none (w.on W) = some W
  col : ∀ W, Low τ.f W → (∀ j, W j ∈ Z) → w.q.decCol (some w.y) (w.on W) = some W
  slice : ∀ i j, colAt (w.keys i) j ∈ Z

variable {w} {Z : Set (Slice F τ)} {k : ℕ} {j : F} {m : Member F τ} {x : Inbox F τ}
theorem on_pos {β : Type} (g : F → β) {i : F} (h : i ∈ w.A) : w.on g i = some (g i) := if_pos h
theorem on_neg {β : Type} (g : F → β) {i : F} (h : i ∉ w.A) : w.on g i = none := if_neg h
theorem Has.name (h : w.Has k j m) : nameOf w.q m = w.n := by rw [nameOf, h.batch, h.out]; rfl
theorem Has.act (h : w.Has k j m) : active w.q m = w.A := by rw [active, h.out]; rfl
theorem Has.frame (h : w.Has k j m) (hk : 2 ≤ k) : frameOf w.q m = w.fr := by
  rw [frameOf, h.name, h.act, h.joins hk]; rfl
theorem Has.run (h : w.Has k j m) (hk : 2 ≤ k) : runOf w.q m = w.run := by rw [runOf, h.frame hk]; rfl
theorem Has.counted (h : w.Has k j m) (hk : 3 ≤ k) : countedOf w.q m = w.counted := by
  rw [countedOf, h.run (by omega), h.held hk]; rfl
theorem Has.seed (h : w.Has k j m) : seedOf w.q (w.e j) m = w.seed j := by rw [seedOf, h.name]; rfl
theorem in_eq {β : Type} {g : F → β} {u : F → Option β} {M : Finset F} (h : M = w.A) (hu : ∀ i ∈ w.A, u i = some (g i)) :
    (fun i => if i ∈ M then u i else none) = w.on g := funext fun i => by
  rw [h, on]
  split_ifs with c
  · exact hu i c
  · rfl
theorem slices_on (u : Slot τ → F) (hj : j ∈ w.A) : slices w.A u j = some (colAt u j) := if_pos hj
theorem seen_note (h : w.Has k j m) (q : Plan F τ) (c : Ctx τ) {s : Step} (hs : s.rank ≤ k) :
    ∀ s', k + 1 ≤ s'.rank → ∀ i, (note q m x c s).seen s' i = none := fun s' hs' i => by
  show Function.update m.seen s _ s' i = none
  rw [Function.update_of_ne (by rintro rfl; omega)]
  exact h.seen s' (by omega) i

variable (hf : w.Fits Z)
include hf
theorem part_true {i : F} (hj : j ∈ w.A) (κ : Bool) (c : τ.Key)
    (hc : streamTo w.q w.H w.fr i (w.seed i) κ j = w.H.stream w.run κ i j c) :
    w.H.stream w.run κ i j c + (if j ∈ nodes w.q w.fr κ i then none else
        some (sharing w.q w.H w.fr i (w.seed i) κ j - streamTo w.q w.H w.fr i (w.seed i) κ j)).getD 0 =
      sharing w.q w.H w.fr i (w.seed i) κ j := by
  have h0 : j ≠ 0 := fun e => hf.zero (e ▸ hj)
  split_ifs with c
  · rw [sharing, Uq.through_node c, if_neg h0, hc, Option.getD_none, add_zero]
  · rw [Option.getD_some, hc, add_sub_cancel]
/-- An honest dealer's part passes the check of each other member, with the dealer's points. -/
theorem passes (hx : w.Exact) {i : F} (hi : i ∈ w.A) (hne : i ≠ j) (hj : j ∈ w.A) :
    (parts w.q w.H w.fr i (w.seed i) j).bind (checked w.q w.H w.fr i (w.dl i) j (w.seed j)) =
      some fun κ => w.share i κ j := by
  let c := w.q.kem.encaps (w.ek j) (w.H.coins w.run i (w.seed i) j)
  have hc : capsule w.q w.H w.fr i (w.seed i) j = some c := congrArg (Option.map _) (on_pos _ hj)
  have hs : ∀ κ, streamTo w.q w.H w.fr i (w.seed i) κ j =
      w.H.stream w.run κ i j (w.q.kem.decaps (keyPair w.q w.H w.n j (w.seed j)).2 c.1) := fun κ => by
    rw [streamTo, hc]; exact congrArg _ (hx i hi j hj hne).symm
  have pt := fun κ => part_true hf hj κ _ (hs κ)
  rw [parts, if_pos (by exact mem_erase.2 ⟨hne.symm, hj⟩), hc, Option.map_some, Option.bind_some, checked]
  refine (if_pos fun κ => ⟨by simp, ?_⟩).trans ?_
  swap
  · let g : Point F τ →ₗ[F] Blind F τ := LinearMap.snd F _ _ + w.q.check w.A κ
      (w.H.weigh w.run κ i (w.dl i).1) ∘ₗ LinearMap.fst F _ _
    refine Eq.trans ?_ (congrArg g (pt κ)).symm
    rw [sharing, ← Uq.through_map]
    refine Uq.through_congr (fun x hx => ?_) j
    split_ifs with c1 c2 c3
    · exact (map_zero g).symm
    · exact absurd c1.1 c3
    · exact absurd c1.2 c2
    all_goals
      refine (if_pos hx).trans (congrArg g ?_)
      rw [sharing, Uq.through_node hx]
      simp_all
  · exact congrArg some (funext fun κ => congrArg Prod.fst (pt κ))

theorem low_share {i : F} (hi : i ∈ w.A) (κ : Bool) : Low (degree τ κ) (w.share i κ) :=
  Uq.Poly.map (LinearMap.fst F (τ.I → F) (Blind F τ)) (low_through ((card_insert_le _ _).trans
    (Nat.succ_le_succ (hf.streamed _ i hi))) _)
theorem low_extract (κ pl) : Low (degree τ κ) fun x => extract w.A (w.shares x) κ pl := by
  refine Uq.Poly.sum _ fun i hi => ?_
  simp only [shares, on_pos _ hi, Option.map_some, Option.getD_some]
  exact ((low_share hf hi κ).apply pl.1).poly.smul (i ^ pl.2)
theorem low_values : Low τ.f w.values := low_pi fun _ => low_extract hf false _
theorem low_masked : Low (2 * τ.f) w.masked := low_pi fun s => by
  unfold masked maskedOf
  cases w.q.square s with
  | none => exact low_const _
  | some v => exact Uq.Poly.add ((low_values hf).apply v).sq (low_extract hf true _)
theorem low_keys : Low τ.f w.keys := by
  have h : Uq.Poly (τ.f + 1) fun x => (w.values x, w.T x) := by
    simpa using Uq.Poly.add (Uq.Poly.map (LinearMap.inl F (τ.V → F) (τ.Tl → F)) (low_values hf).poly)
      (Uq.Poly.map (LinearMap.inr F (τ.V → F) (τ.Tl → F)) hf.low.poly)
  exact Uq.Poly.add (Uq.Poly.map (w.q.lin w.y w.ω) h) (low_const _)

/-- One round that ends in the post o and a state with Q. -/
def Turns (w : Goes F τ) (k : ℕ) (j : F) (m : Member F τ) (x : Inbox F τ) : Prop :=
  ∃ m', Phase.round (w.planAt k) w.H (w.e j) m x = some (m', some (w.postAt k j)) ∧ w.Has (k + 1) j m'
omit hf in
theorem Turns.intro {n' s' b ps sl} (h : Phase.round (w.planAt k) w.H (w.e j) m x = post (w.planAt k) n' s' b ps sl)
    (e : (context (w.planAt k) n' s', b, ps, sl) = w.postAt k j) (hQ : w.Has (k + 1) j { n' with last := some s' }) :
    w.Turns k j m x := ⟨_, h.trans (by rw [← e]; rfl), hQ⟩

variable (hj : j ∈ w.A)
include hj
theorem goes_join (h : w.Has 0 j m) : w.Turns 0 j m x := by
  have r : Phase.round w.q w.H (w.e j) m x = join w.q w.H (w.e j) m := by unfold Phase.round; rw [h.last]; rfl
  refine .intro (n' := m) (s' := .join) (r.trans (if_pos ⟨h.batch ▸ hf.batch, h.out ▸ hf.out, by rw [h.act, hf.me j hj]; exact hj⟩)) ?_
    ⟨h.batch, h.out, rfl, nofun, nofun, nofun, nofun, nofun, nofun, nofun, h.went.trans (by decide),
      fun s _ => h.seen s (Nat.zero_le _), fun _ => h.idle (by decide)⟩
  rw [h.seed, h.name, hf.me j hj]
  exact Prod.ext (congrArg Ctx.name h.name) rfl
theorem goes_deal (h : w.Has 1 j m) (g : w.Gets 0 j (view w.q m x).1) : w.Turns 1 j m x := by
  have e : joinsIn w.q m (view w.q m x).1 = w.on w.ek :=
    in_eq h.act fun i hi => by obtain ⟨a, ea, -⟩ := g i hi; rw [show (view w.q m x).1 .join i = _ from ea]; rfl
  have h' : w.Has 2 j { noteAt w.q m x .join with joins := some (w.on w.ek), last := some .deal } :=
    ⟨h.batch, h.out, rfl, fun _ => rfl, nofun, nofun, nofun, nofun, nofun, nofun, h.went.trans (by decide),
      seen_note h _ _ le_rfl, fun _ => h.idle (by decide)⟩
  refine .intro (round_deal (q := w.q) rfl h.last
    (.inr fun ⟨i, hi, a⟩ => by
      obtain ⟨_, ea, -⟩ := g i (h.act ▸ hi); rw [show (view w.q m x).1 .join i = _ from ea] at a; exact a)
    (by rw [e, h.act]; exact fun ⟨i, hi, a⟩ => by simp [on_pos _ hi] at a)
    (by rw [e, hf.me j hj, on_pos _ hj, myKey, h.seed, h.name, hf.me j hj]; rfl) (by rw [e])) ?_ h'
  rw [h.seed, hf.me j hj, show frameOf w.q { noteAt w.q m x .join with joins := some (w.on w.ek) } = w.fr from h'.frame le_rfl]
  exact Prod.ext (congrArg Ctx.run (h'.run le_rfl)) rfl
theorem goes_state (hx : w.Exact) (h : w.Has 2 j m) (g : w.Gets 1 j (view w.q m x).1) : w.Turns 2 j m x := by
  have e : receive w.q w.H (w.e j) m (view w.q m x).1 =
      w.on fun i => (w.dl i, some fun κ => w.share i κ j, true) := funext fun i => by
    unfold receive
    rw [h.act, h.frame le_rfl, h.seed, hf.me j hj]
    by_cases hi : i ∈ w.A
    · obtain ⟨a, ea, ha⟩ := g i hi
      rw [if_neg (not_not.2 hi), on_pos _ hi, show (view w.q m x).1 .deal i = _ from ea, ha rfl]
      simp only [postAt]
      by_cases c : i = j
      · rw [if_pos c, c]; rfl
      · rw [if_neg c, if_pos (by rfl)]
        exact congrArg (fun u => some (_, u, true)) (passes hf hx hi c hj)
    · rw [if_pos hi, on_neg _ hi]
  refine .intro (round_state (q := w.q) rfl h.last (.inr fun ⟨i, hi, a⟩ => by
      obtain ⟨_, ea, ha⟩ := g i (h.act ▸ hi)
      rw [show (view w.q m x).1 .deal i = _ from ea, ha rfl, hf.me j hj] at a; exact a rfl))
    (Prod.ext (congrArg Ctx.run (h.run le_rfl)) (Prod.ext (congrArg Body.state (funext fun i => ?_)) rfl))
    ⟨h.batch, h.out, rfl, fun _ => h.joins le_rfl, fun _ => funext fun i => ?_, fun _ => funext fun i => ?_, nofun,
      nofun, nofun, nofun, h.went.trans (by decide), seen_note h _ _ le_rfl, fun _ => h.idle (by decide)⟩
  · rw [statement, e, h.run le_rfl]
    unfold on
    split_ifs <;> rfl
  · refine (congrArg (Option.map _) (congrFun e i)).trans ?_
    unfold on
    split_ifs <;> rfl
  · refine (congrArg (Option.bind · _) (congrFun e i)).trans ?_
    unfold shares on
    split_ifs <;> rfl
theorem goes_spread (h : w.Has 3 j m) (g : w.Gets 2 j (view w.q m x).1) : w.Turns 3 j m x := by
  refine .intro (round_spread (q := w.q) rfl h.last fun i hi => ?_) ?_ ⟨h.batch, h.out, rfl, fun _ => h.joins (by decide),
    fun _ => h.held le_rfl, nofun, fun _ => ?_, nofun, nofun, nofun, h.went.trans (by decide), seen_note h _ _ le_rfl,
    fun _ => h.idle (by decide)⟩
  · rw [h.act] at hi ⊢
    rw [h.shares rfl, h.held le_rfl, h.run (by decide), shares, on_pos _ hi, on_pos _ hi]
    exact ⟨rfl, _, rfl, fun i' hi' => by obtain ⟨a, ea, -⟩ := g i' hi'; exact ⟨_, _, ea, on_pos _ hi⟩⟩
  · rw [h.act, h.shares rfl]
    exact Prod.ext (congrArg Ctx.counted (h.counted le_rfl)) rfl
  · exact congrArg some (by rw [h.act, h.shares rfl]; rfl)
theorem goes_gather (h : w.Has 4 j m) (g : w.Gets 3 j (view w.q m x).1) : w.Turns 4 j m x := by
  refine .intro (round_gather (q := w.q) rfl h.last fun i hi => ?_) ?_ ⟨h.batch, h.out, rfl, fun _ => h.joins (by decide),
    fun _ => h.held (by decide), nofun, fun _ => h.values le_rfl, nofun, nofun, nofun, h.went.trans (by decide),
    seen_note h _ _ le_rfl, fun _ => h.idle (by decide)⟩
  · obtain ⟨a, ea, -⟩ := g i (h.act ▸ hi)
    exact ⟨_, _, _, ea, .inl (by rw [hf.me j hj]; rfl)⟩
  refine Prod.ext (congrArg Ctx.counted (h.counted (by decide))) (Prod.ext
    (congrArg (fun u => Body.gather (some u)) (Prod.ext ?_ ?_)) rfl)
  · show w.q.read _ _ = w.q.read _ _
    rw [h.counted (by decide)]
    exact congrArg _ (in_eq h.act fun i hi => by
      obtain ⟨a, ea, -⟩ := g i hi; rw [show (view w.q m x).1 .spread i = _ from ea]; rfl)
  · change result (active w.q m) _ = _
    rw [h.act]
    exact result_eq hf.wide ((low_masked hf).colAt j) fun i hi => by
      obtain ⟨a, ea, -⟩ := g i hi; rw [show (view w.q m x).1 .spread i = _ from ea]; exact slices_on _ hj
theorem goes_go (h : w.Has 5 j m) (g : w.Gets 4 j (view w.q m x).1) : w.Turns 5 j m x := by
  refine .intro (round_go (q := w.q) rfl h.last (W := colAt (w.masked 0)) ((congrArg _ (in_eq h.act fun i hi => by
      obtain ⟨a, ea, -⟩ := g i hi; rw [show (view w.q m x).1 .gather i = _ from ea]; rfl)).trans
    (hf.squares _ (low_colAt _)))) ?_ ⟨h.batch, h.out, rfl, fun _ => h.joins (by decide),
    fun _ => h.held (by decide), nofun, fun _ => h.values (by decide), fun _ => rfl, nofun, nofun,
    h.went.trans (by decide), seen_note h _ _ le_rfl, nofun⟩
  rw [h.counted (by decide)]
  exact Prod.ext (congrArg Ctx.name h.name) rfl
theorem goes_digits (h : w.Has 6 j m) (g : w.Gets 5 j (view w.q m x).1) : w.Turns 6 j m x := by
  refine .intro (round_digits (q := w.q) rfl h.last ?_ (h.values (by decide)) (h.squares le_rfl) ?_) ?_
    ⟨h.batch, h.out, rfl, fun _ => h.joins (by decide), fun _ => h.held (by decide), nofun, fun _ => h.values (by decide),
    fun _ => rfl, nofun, nofun, by simp, seen_note h _ _ le_rfl, nofun⟩
  · rw [votes, h.act, card_eq_zero.2 (filter_false_of_mem fun i hi ⟨a, e⟩ => by
      obtain ⟨_, ea, -⟩ := g i hi
      cases (show (view w.q m x).1 .decide i = _ from ea).symm.trans e)]
    exact not_le.2 hf.many.1
  · rw [votes, h.act, h.counted (by decide), filter_true_of_mem fun i hi => by obtain ⟨_, ea, -⟩ := g i hi; exact ⟨_, ea⟩]
    exact hf.many.2
  · exact Prod.ext (congrArg (fun c => Ctx.go (w.q.go c w.y)) (h.counted (by decide))) rfl
omit hf hj in
theorem Has.go (h : w.Has k j m) (hk : 6 ≤ k) (q : Plan F τ) (hq : q = w.planAt 7) : context q m .digits = .go w.go := by
  subst hq
  show Ctx.go (w.q.go (countedOf w.q m) (m.squares.getD 0)) = _
  rw [h.counted (by omega), h.squares hk]; rfl
theorem goes_keys (h : w.Has 7 j m) (g : w.Gets 6 j (view (w.planAt 7) m x).1) : w.Turns 7 j m x := by
  have lo : Low τ.f fun x l => w.values x (w.q.digit l) := low_pi fun l => (low_values hf).apply _
  refine .intro (round_keys rfl h.last ((congrArg w.q.decDigits (in_eq h.act fun i hi => by
      obtain ⟨a, ea, -⟩ := g i hi; rw [show (view (w.planAt 7) m x).1 .digits i = _ from ea]; rfl)).trans (hf.digits _ lo))
    (h.values (by decide)) (h.squares (by decide))) ?_
    ⟨h.batch, h.out, rfl, fun _ => h.joins (by decide), fun _ => h.held (by decide), nofun, fun _ => h.values (by decide),
    fun _ => h.squares (by decide), fun _ => rfl, nofun, h.went.trans (by decide), fun s hs => h.seen s (by omega), nofun⟩
  refine Prod.ext (h.go (by decide) _ rfl :) ?_
  simp only [keyList, hf.tails j hj, show active (w.planAt 7) m = w.A from h.act]
  rfl
theorem goes_result (h : w.Has 8 j m) (g : w.Gets 7 j (view (w.planAt 8) m x).1) : w.Turns 8 j m x := by
  refine .intro (round_result rfl h.last (W := fun i => colAt (w.keys i) j) ?_) (Prod.ext (h.go (by decide) _ rfl :) rfl)
    ⟨h.batch, h.out, rfl, fun _ => h.joins (by decide), fun _ => h.held (by decide), nofun, fun _ => h.values (by decide),
    fun _ => h.squares (by decide), fun _ => h.digits le_rfl, nofun, h.went.trans (by decide), fun s hs => h.seen s (by omega), nofun⟩
  rw [h.squares (by decide)]
  refine (congrArg (w.q.decCol _) (in_eq h.act fun i hi => ?_)).trans
    (hf.col _ ((low_keys hf).colAt j) fun i => hf.slice i j)
  obtain ⟨a, ea, -⟩ := g i hi
  rw [show (view (w.planAt 8) m x).1 .spreadKeys i = _ from ea]
  simp only [postAt, slices_on _ hj, hf.me j hj]
  exact Option.filter_eq_some_iff.2 ⟨rfl, @decide_eq_true _ (propDecidable _) rfl⟩
theorem goes_show (h : w.Has 9 j m) (g : w.Gets 8 j (view (w.planAt 9) m x).1) : w.Turns 9 j m x := by
  refine .intro (round_show rfl h.last (W := colAt (w.keys 0)) ?_ (h.squares (by decide)) (h.digits (by decide))) rfl
    ⟨h.batch, h.out, rfl, fun _ => h.joins (by decide), fun _ => h.held (by decide), nofun, fun _ => h.values (by decide),
    fun _ => h.squares (by decide), fun _ => h.digits (by decide), fun _ => rfl, h.went.trans (by decide),
    fun s hs => h.seen s (by omega), nofun⟩
  rw [h.squares (by decide)]
  exact (congrArg (w.q.decCol _) (in_eq h.act fun i hi => by
    obtain ⟨a, ea, -⟩ := g i hi; rw [show (view (w.planAt 9) m x).1 .gatherKeys i = _ from ea]; rfl)).trans
    (hf.col _ (low_colAt _) (hf.slice 0))

/-- Each round of the batch: on the posts of the round before, each member takes its next state and post. -/
theorem rounds (hx : w.Exact) : ∀ k < 10, w.Has k j m → (k ≠ 0 → w.Gets (k - 1) j (view (w.planAt k) m x).1) →
    w.Turns k j m x
  | 0, _, h, _ => goes_join hf hj h
  | 1, _, h, g => goes_deal hf hj h (g (by simp))
  | 2, _, h, g => goes_state hf hj hx h (g (by simp))
  | 3, _, h, g => goes_spread hf hj h (g (by simp))
  | 4, _, h, g => goes_gather hf hj h (g (by simp))
  | 5, _, h, g => goes_go hf hj h (g (by simp))
  | 6, _, h, g => goes_digits hf hj h (g (by simp))
  | 7, _, h, g => goes_keys hf hj h (g (by simp))
  | 8, _, h, g => goes_result hf hj h (g (by simp))
  | 9, _, h, g => goes_show hf hj h (g (by simp))

omit hf hj
/-- A member reads the posts of its last step under their context. -/
theorem Has.under (h : w.Has (k + 1) j m) (hk : k < 10) (i : F) (l : ℕ) :
    context (w.planAt l) m (stepAt k) = (w.postAt k i).1 := by
  have q : ∀ s, context (w.planAt l) m s = context w.q m s := fun s => by
    unfold planAt; split_ifs
    · rfl
    · cases s <;> rfl
  rw [q]
  have g : 6 ≤ k + 1 → context w.q m .digits = .go w.go := fun c => (h.go c (w.planAt 7) rfl :)
  interval_cases k
  · exact congrArg Ctx.name h.name
  · exact congrArg Ctx.run (h.run le_rfl)
  · exact congrArg Ctx.run (h.run (by decide))
  · exact congrArg Ctx.counted (h.counted (by decide))
  · exact congrArg Ctx.counted (h.counted (by decide))
  · exact congrArg Ctx.name h.name
  · exact g (by decide)
  · exact g (by decide)
  · exact g (by decide)
  · rfl
theorem context_eq (hk : k < 10) (i j : F) : (w.postAt k i).1 = (w.postAt k j).1 := by
  interval_cases k <;> simp only [postAt]
theorem rank_at (hk : k < 10) : (stepAt k).rank = k + 1 := by interval_cases k <;> rfl

/-! ## What opens -/

theorem values_zero (v : τ.V) : w.values 0 v =
    ∑ i ∈ w.A, i ^ (w.q.place w.A v).2 * w.H.values w.run i (w.seed i) (w.q.place w.A v).1 := by
  refine sum_congr rfl fun i hi => ?_
  have : w.share i false 0 = w.H.values w.run i (w.seed i) := by
    unfold share sharing
    rw [Uq.through_node (show (0 : F) ∈ nodes w.q w.fr false i from mem_insert_self _ _)]
    simp [run]
  simp [shares, on_pos _ hi, this]
theorem masked_zero (s : Slot τ) : w.masked 0 s = ((w.q.square s).map fun v => w.values 0 v ^ 2).getD 0 := by
  unfold masked maskedOf
  cases w.q.square s with
  | none => rfl
  | some v =>
    refine add_eq_left.2 (sum_eq_zero fun i hi => ?_)
    have : w.share i true 0 = 0 := by
      unfold share sharing
      rw [Uq.through_node (show (0 : F) ∈ nodes w.q w.fr true i from mem_insert_self _ _)]
      simp
    simp [shares, on_pos _ hi, this]
variable (slots : ∀ l l' : Fin (τ.f + 1), (l.val : F) = l'.val → l = l')
include slots
theorem list_col (u : Slot τ → F) : listOf (colAt u) = u := by
  funext ⟨l, c⟩
  simp only [listOf, colAt, Dealing.basis_eval τ.f slots]
  simp
/-- The squares that open are those of the shared values, and the list that opens is that of the keys at 0. -/
theorem y_eq (s : Slot τ) : w.y s = ((w.q.square s).map fun v => w.values 0 v ^ 2).getD 0 := by
  rw [y, trim, list_col slots, masked_zero]
  cases w.q.square s <;> rfl
theorem opened_eq : w.opened = w.keys 0 := list_col slots _

end Goes
end Refine.Seed.Witness
