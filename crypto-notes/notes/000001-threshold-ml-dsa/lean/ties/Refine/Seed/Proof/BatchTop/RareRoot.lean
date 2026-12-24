import Refine.Seed.Proof.BatchTop.RareBack
import Refine.Seed.Proof.BatchTop.RareHost
import Refine.Seed.Proof.BatchTop.TwinsRead
import Refine.Seed.Proof.SessionTop.RareMet

/-! # Contexts and heads by their cells -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Cells

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed.Phase (Plan Member Body Ctx Step Inbox Got Post Part Dealing Host Scene Ranks active nameOf runOf frameOf
  countedOf context view catchUp recorded seedsIn keyPair trueDeal trueSlices)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (parties present packF unpackF)
open _root_.Refine.Seed.SessionTop (Posts Vk Msg Head ofBlock toBlock tabled)
open _root_.Refine.Seed.SessionTop.Proof.Cells (Dec Hit withVals)

variable {st : setup.Setup} {G : Given st}
open _root_.Seed.Phase (Slot split_catchUp)
open _root_.Refine.Seed.Batch.Proof (Formed Noted postOf_noted mem_committee')

variable {h : In (frame G).toCore Dig → Dig} {T : Posts} {Nm : Names st} {L M : List (Cell G)}
theorem cell_inj (hit : ¬ Hit 0 (valOf h T Nm) L) {a b} (ha : a ∈ L) (hb : b ∈ L) (e : valOf h T Nm a = valOf h T Nm b) :
    a = b := by_contra fun k => hit (.inr ⟨a, ha, b, hb, k, e⟩)
theorem number_inj {s t : Step} (e : number s = number t) : s = t := by
  cases s <;> cases t <;> first | rfl | cases e
theorem step_mem (s : Step) : s ∈ steps := by cases s <;> simp [steps]

/-! ## Contexts -/
variable (h L) in
def RunIn (n : Fin (st.f.val + 2) × Finset F) (r : Dig) : Prop := ∃ J, .inl (.run (n, J)) ∈ L ∧ r = h (.run (n, J))
variable (h L) in
def CountedIn (n : Fin (st.f.val + 2) × Finset F) (c : Dig) : Prop :=
  ∃ r u, RunIn h L n r ∧ .inl (.counted (r, u)) ∈ L ∧ c = h (.counted (r, u))
variable (h L) in
/-- The context k of the step s goes back to the batch n, and to the squares sq, through cells of L. -/
def Rooted (n : Fin (st.f.val + 2) × Finset F) (sq : Slot (τ G) → F) (s : Step) (k : Ctx (τ G)) : Prop := match s with
  | .join | .decide | .reveal => k = .name n ∧ .inr (.inr n) ∈ L
  | .deal | .state => ∃ r, k = .run r ∧ RunIn h L n r
  | .spread | .gather => ∃ c, k = .counted c ∧ CountedIn h L n c
  | .digits | .spreadKeys | .gatherKeys => ∃ c, k = .go (h (.go (c, sq))) ∧ CountedIn h L n c ∧ .inl (.go (c, sq)) ∈ L
  | .show => k = .sid
variable {n n' : Fin (st.f.val + 2) × Finset F} {sq sq' : Slot (τ G) → F} {s s' : Step} {k k' : Ctx (τ G)}
theorem RunIn.mono {r} (a : RunIn h L n r) (e : ∀ a ∈ L, a ∈ M) : RunIn h M n r := let ⟨J, b, c⟩ := a; ⟨J, e _ b, c⟩
theorem CountedIn.mono {c} (a : CountedIn h L n c) (e : ∀ a ∈ L, a ∈ M) : CountedIn h M n c :=
  let ⟨r, u, b, c, d⟩ := a; ⟨r, u, b.mono e, e _ c, d⟩
theorem Rooted.mono (a : Rooted h L n sq s k) (e : ∀ a ∈ L, a ∈ M) : Rooted h M n sq s k := by
  cases s
  case join | decide | reveal => exact ⟨a.1, e _ a.2⟩
  case deal | state | spread | gather => exact a.imp fun _ b => ⟨b.1, b.2.mono e⟩
  case digits | spreadKeys | gatherKeys => exact a.imp fun _ b => ⟨b.1, b.2.1.mono e, e _ b.2.2⟩
  exact a
theorem Rooted.noted (a : Rooted h L n sq s k) (hs : s.noted) : Rooted h L n sq' s k := by
  cases s <;> first | exact a | cases hs
theorem RunIn.inj (hit : ¬ Hit 0 (valOf h T Nm) L) {r} (a : RunIn h L n r) (b : RunIn h L n' r) : n = n' := by
  obtain ⟨J, a1, rfl⟩ := a
  obtain ⟨J', b1, b2⟩ := b
  exact (Prod.mk.inj (In.run.inj (Sum.inl.inj (cell_inj hit a1 b1 b2)))).1
theorem CountedIn.inj (hit : ¬ Hit 0 (valOf h T Nm) L) {c} (a : CountedIn h L n c) (b : CountedIn h L n' c) : n = n' := by
  obtain ⟨r, u, a1, a2, rfl⟩ := a
  obtain ⟨r', u', b1, b2, b3⟩ := b
  obtain ⟨rfl, -⟩ := Prod.mk.inj (In.counted.inj (Sum.inl.inj (cell_inj hit a2 b2 b3)))
  exact a1.inj hit b1
theorem Rooted.inj (hit : ¬ Hit 0 (valOf h T Nm) L) (a : Rooted h L n sq s k) (b : Rooted h L n' sq' s k')
    (e : ctxDig Nm k = ctxDig Nm k') : k = k' ∧ (s ≠ .show → n = n') ∧ (s = .gatherKeys → sq = sq') := by
  have N (a : k = .name n ∧ .inr (.inr n) ∈ L) (b : k' = .name n' ∧ .inr (.inr n') ∈ L) : k = k' ∧ n = n' := by
    rw [a.1, b.1] at e ⊢
    have := Sum.inr.inj (Sum.inr.inj (cell_inj hit a.2 b.2 e))
    exact ⟨congrArg _ this, this⟩
  have R (a : ∃ r, k = .run r ∧ RunIn h L n r) (b : ∃ r, k' = .run r ∧ RunIn h L n' r) : k = k' ∧ n = n' := by
    obtain ⟨r, a1, a2⟩ := a
    obtain ⟨r', b1, b2⟩ := b
    rw [a1, b1] at e ⊢
    obtain rfl : r = r' := e
    exact ⟨rfl, a2.inj hit b2⟩
  have C (a : ∃ r, k = .counted r ∧ CountedIn h L n r) (b : ∃ r, k' = .counted r ∧ CountedIn h L n' r) :
      k = k' ∧ n = n' := by
    obtain ⟨r, a1, a2⟩ := a
    obtain ⟨r', b1, b2⟩ := b
    rw [a1, b1] at e ⊢
    obtain rfl : r = r' := e
    exact ⟨rfl, a2.inj hit b2⟩
  have Q (a : ∃ c, k = .go (h (.go (c, sq))) ∧ CountedIn h L n c ∧ .inl (.go (c, sq)) ∈ L)
      (b : ∃ c, k' = .go (h (.go (c, sq'))) ∧ CountedIn h L n' c ∧ .inl (.go (c, sq')) ∈ L) :
      k = k' ∧ n = n' ∧ sq = sq' := by
    obtain ⟨r, a1, a2, a3⟩ := a
    obtain ⟨r', b1, b2, b3⟩ := b
    rw [a1, b1] at e ⊢
    obtain ⟨rfl, c⟩ := Prod.mk.inj (In.go.inj (Sum.inl.inj (cell_inj hit a3 b3 e)))
    exact ⟨congrArg _ e, a2.inj hit b2, c⟩
  cases s
  case join | decide | reveal => exact ⟨(N a b).1, fun _ => (N a b).2, nofun⟩
  case deal | state => exact ⟨(R a b).1, fun _ => (R a b).2, nofun⟩
  case spread | gather => exact ⟨(C a b).1, fun _ => (C a b).2, nofun⟩
  case digits | spreadKeys | gatherKeys => exact ⟨(Q a b).1, fun _ => (Q a b).2.1, fun _ => (Q a b).2.2⟩
  exact ⟨(show k = _ from a).trans (show k' = _ from b).symm, fun c => absurd rfl c, nofun⟩

variable {y : Y G} {m m' : Member F (τ G)} {vk : Holder → Vk} {known : List (Part F (τ G))} {t : Trail} {j : F} {b : List ℕ}
theorem rooted_context (e : ∀ a ∈ ctxCells y m, a ∈ L) (s : Step) :
    Rooted y.2.2.1 L (m.batch, m.out) (m.squares.getD 0) s (context (host y).plan m s) := by
  simp only [ctxCells, List.forall_mem_cons] at e
  obtain ⟨e1, e2, e3, e4, -⟩ := e
  have R : RunIn y.2.2.1 L (m.batch, m.out) (runOf (host y).plan m) := ⟨_, e2, rfl⟩
  have C : CountedIn y.2.2.1 L (m.batch, m.out) (countedOf (host y).plan m) := ⟨_, _, R, e3, rfl⟩
  cases s
  case join | decide | reveal => exact ⟨rfl, e1⟩
  case deal | state => exact ⟨_, rfl, R⟩
  case spread | gather => exact ⟨_, rfl, C⟩
  case digits | spreadKeys | gatherKeys => exact ⟨_, rfl, C, e4⟩
  rfl
theorem recorded_is : recorded (host y).plan m = y.2.2.1 (.counted (runOf (host y).plan m, notedIds y m)) := by
  refine congrArg (fun u => y.2.2.1 (.counted (runOf (host y).plan m, u))) (funext fun i => ?_)
  unfold notedIds
  dsimp only
  by_cases c : i ∈ active (host y).plan m
  · rw [if_pos c, if_pos c]
    rcases m.seen .deal i with _ | ⟨_, u⟩
    · rfl
    · cases u <;> rfl
  · rw [if_neg c, if_neg c]
theorem rooted_contexts (e0 : ∀ a ∈ ctxCells y m, a ∈ L) (e1 : ∀ a ∈ ctxCells y (first T Nm vk y known m t j b), a ∈ L)
    (e2 : ∀ a ∈ recCells y (second T Nm vk y known m t j b), a ∈ L) (s : Step) :
    Rooted y.2.2.1 L (m.batch, m.out) (m.squares.getD 0) s (contexts T Nm vk known m t j b y s) := by
  unfold contexts
  dsimp only
  split_ifs with c1 c2
  · exact rooted_context e0 s
  · simp only [recCells, List.forall_mem_cons] at e2
    obtain ⟨J, sn, tw, e, -⟩ := split_catchUp (host y).plan m
      (inboxAt y.2.2.1 T Nm vk known m t j b (context (host y).plan (first T Nm vk y known m t j b)))
    have C : CountedIn y.2.2.1 L (m.batch, m.out) (recorded (host y).plan (second T Nm vk y known m t j b)) := by
      have en : nameOf (host y).plan (second T Nm vk y known m t j b) = (m.batch, m.out) := by rw [second, e]; rfl
      exact ⟨_, _, ⟨_, en ▸ e2.1, en ▸ rfl⟩, e2.2.1, recorded_is⟩
    rcases c2 with rfl | rfl <;> exact ⟨_, rfl, C⟩
  · have := rooted_context e1 s
    obtain ⟨J, sn, tw, e, -⟩ := split_catchUp (host y).plan m
      (inboxAt y.2.2.1 T Nm vk known m t j b (context (host y).plan m))
    rwa [show (first T Nm vk y known m t j b).batch = m.batch by rw [first, e],
      show (first T Nm vk y known m t j b).out = m.out by rw [first, e],
      show (first T Nm vk y known m t j b).squares = m.squares by rw [first, e]] at this

/-! ## Heads -/
theorem postCell_out (e : m.out = m'.out) : postCell h m = postCell h m' := by
  funext c i u
  simp only [postCell, postIn, Batch.Proof.bodyOf_congr (m := bare m) (m' := bare m') e (s := .deal) rfl]
theorem bodyAt_out (e : m.out = m'.out) (hs : s.noted) : bodyAt h m s = bodyAt h m' s := by
  funext i x
  rw [bodyAt, bodyAt, Batch.Proof.bodyOf_congr (m := bare m) (m' := bare m') e hs]
theorem bodyAt_congr {i x x'} (h1 : x.id = x'.id) (h2 : x.parts = x'.parts) (h3 : x.body = x'.body) :
    bodyAt h m s i x = bodyAt h m s i x' := by
  rw [bodyAt, bodyAt, Batch.Proof.body_congr h1 h2 h3, h1]

variable (h T Nm L m s) in
/-- δ is the digest of the head u of party i for the step s under the digest d, at a cell of L. -/
def CellAt (d : Dig) (i : F) (u : List ℕ) (δ : Dig) : Prop :=
  (∀ v ∈ u, v < 256) ∧ u.head? = some (number s) ∧ ∃ a ∈ postCell h m d i.val u, a ∈ L ∧ δ = valOf h T Nm a
variable (h T Nm L m s) in
/-- The post x follows from such a head. -/
def HeadOf (d : Dig) (i : F) (x : Log.Message) : Prop := ∃ u, CellAt h T Nm L s m d i u x.id ∧
  x.parts = (if Formed st.n.val u then Log.digestsIn u (u.getD 1 0) else [0]) ∧
  x.body = if Formed st.n.val u ∧ (number s ∈ [18, 20, 25] ∨ u.getD 1 0 = 0) then u.drop (2 + 48 * u.getD 1 0) else []
variable {d d' : Dig} {i i' : F} {u u' : List ℕ} {δ : Dig} {x x' : Log.Message}
theorem CellAt.mono (a : CellAt h T Nm L s m d i u δ) (e : ∀ a ∈ L, a ∈ M) (o : m.out = m'.out) :
    CellAt h T Nm M s m' d i u δ := let ⟨a1, a2, c, a3, a4, a5⟩ := a; ⟨a1, a2, c, postCell_out (h := h) o ▸ a3, e c a4, a5⟩
theorem HeadOf.mono (a : HeadOf h T Nm L s m d i x) (e : ∀ a ∈ L, a ∈ M) (o : m.out = m'.out) :
    HeadOf h T Nm M s m' d i x := let ⟨u, a1, a2⟩ := a; ⟨u, a1.mono e o, a2⟩
theorem head_getD {a : ℕ} (e : u.head? = some a) : u.getD 0 0 = a := by
  cases u with
  | nil => cases e
  | cons => exact Option.some.inj e
theorem CellAt.same (hs : SetupOk st) (hit : ¬ Hit 0 (valOf h T Nm) L) (hi : i ∈ committee st) (hi' : i' ∈ committee st)
    (a : CellAt h T Nm L s m d i u δ) (b : CellAt h T Nm L s' m' d' i' u' δ) :
    d = d' ∧ i = i' ∧ s = s' ∧ (m.out = m'.out → m.out.card ≤ st.f.val → i ∉ m.out → u = u') := by
  obtain ⟨a1, a2, c, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, c', b3, b4, b5⟩ := b
  obtain rfl := cell_inj hit a4 b4 (a5.symm.trans b5)
  obtain ⟨e1, e2, e3, e4⟩ := postCell_same hs a1 b1 hi hi' a3 b3
  exact ⟨e1, e2, number_inj (by rw [← head_getD a2, ← head_getD b2, e3]), e4⟩
/-- A head of another step than the dealing has its cell in the table of H(post; ·). -/
theorem CellAt.table (a : CellAt h T Nm L s m d i u δ) (e : postIn h m d i.val u = none) :
    ∃ c, .inr c ∈ L ∧ δ = valOf h T Nm (.inr c) := by
  obtain ⟨-, -, c, a3, a4, a5⟩ := a
  rw [postCell, e, tabCell] at a3
  split at a3 <;> cases a3
  exact ⟨_, a4, a5⟩
theorem CellAt.other (a : CellAt h T Nm L s m d i u δ) (hs : s ≠ .deal) : postIn h m d i.val u = none := by
  rcases e : postIn h m d i.val u with _ | c
  · rfl
  · exact absurd (number_inj (t := .deal) ((head_getD a.2.1).symm.trans (postIn_some e).1)) hs

/-- An entry of the delivery gives a cell among the heads. -/
theorem cellAt_entry {K : Step → Ctx (τ G)} (hb : ∀ v ∈ b, v < 256) (hl : b.length < 2 ^ 64)
    (hc : ∀ a ∈ headCells h Nm m b K, a ∈ L) {es e} (he : Log.entriesFrom b 0 = some es) (hm : e ∈ es)
    (hi : e.sender = i.val) (hs : (Log.within b e.head).head? = some (number s)) :
    CellAt h T Nm L s m (ctxDig Nm (K s)) i (Log.within b e.head)
      ((reading h T known m).S.post (ctxDig Nm (K s)) i.val (Log.within b e.head)) := by
  have lt := Nat.mod_eq_of_lt (Log.Proof.entries_sender hb he e hm)
  obtain ⟨a, ha⟩ := postCell_some (h := h) (m := m) (ctxDig Nm (K s)) i.val (u := Log.within b e.head) (by
    simp only [Log.within, List.length_drop, List.length_take]; omega)
  refine ⟨Log.Proof.within_lt hb _, hs, a, ha, hc a (List.mem_flatMap.2 ⟨s, step_mem s, List.mem_filterMap.2
    ⟨e, by rw [he]; exact hm, by rw [lt, hi]; exact ha⟩⟩), ?_⟩
  rw [post_eq h T Nm, ha]; rfl
theorem headOf_post {K : Step → Ctx (τ G)} (hb : ∀ v ∈ b, v < 256) (hl : b.length < 2 ^ 64)
    (hc : ∀ a ∈ headCells h Nm m b K, a ∈ L) {H : Calls} (hp : H.S.post = (reading h T known m).S.post) {π r c kk}
    (hk : contextOf st kk = ctxDig Nm (K s)) (e : postOf H st π r c b kk s i = some x) :
    i ∈ activeOf st r ∧ HeadOf h T Nm L s m (ctxDig Nm (K s)) i x := by
  obtain ⟨a, u, ⟨b', hb', es, he, e, hm, e1, rfl⟩, -, a2, a3, a4⟩ := postOf_noted hb e
  obtain rfl := List.mem_singleton.1 hb'
  refine ⟨a, _, ?_, a4⟩
  rw [a3, hp, hk]
  exact cellAt_entry hb hl hc he hm e1 a2

/-- The posts that a round reads have signatures that passed, and a marked one has a second. -/
theorem passed_of (hb : ∀ v ∈ b, v < 256) (hl : b.length < 2 ^ 64)
    (hc : ∀ a ∈ headCells y.2.2.1 Nm m b (contexts T Nm vk known m t j b y), a ∈ L)
    (e : postAt y.2.2.1 T Nm vk known m j b (contexts T Nm vk known m t j b y s) s i = some x) :
    (∃ g, ((i, false), (Log.context, Log.bytesOf x.id), g) ∈ passed T Nm vk known m t j b y) ∧ (x.twice → ∃ δ g u,
      δ ≠ x.id ∧ ((i, false), (Log.context, Log.bytesOf δ), g) ∈ passed T Nm vk known m t j b y ∧
      CellAt y.2.2.1 T Nm L s m (ctxDig Nm (contexts T Nm vk known m t j b y s)) i u δ) := by
  obtain ⟨rd, e⟩ := Option.ite_none_right_eq_some.1 e
  obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
  obtain ⟨x0, h0, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨ps, hp, h1⟩ := Option.bind_eq_some_iff.1 h0
  obtain ⟨es, he, rfl⟩ := Option.map_eq_some_iff.1 hp
  obtain ⟨p, h2, rfl⟩ := Option.map_eq_some_iff.1 h1
  have ej : (p.sender : F) = i := by simpa using List.find?_some h2
  obtain ⟨-, -, lt, fo⟩ := Log.Proof.posts_mem hb he (List.mem_of_find?_eq_some h2)
  have iv : i.val = p.sender := by rw [← ej]; exact Session.Proof.val_cast (by omega)
  have one {q} (hq : q ∈ es.filterMap (Log.accept (reading y.2.2.1 T known m).S.toCalls st.n.val (carryOf G vk j).keys
      (contextOf st (ctxDown Nm m (contexts T Nm vk known m t j b y s))) (number s) (proc G j).me b))
      (sq : q.sender = p.sender) : (∃ g, ((i, false), (Log.context, Log.bytesOf q.id), g) ∈ passed T Nm vk known m t j b y) ∧
        ∃ u, CellAt y.2.2.1 T Nm L s m (ctxDig Nm (contexts T Nm vk known m t j b y s)) i u q.id := by
    obtain ⟨w, hw, ha⟩ := List.mem_filterMap.1 hq
    obtain ⟨a1, a2, ⟨a3, a4⟩, -⟩ := Log.Proof.accept_some hb ha
    refine ⟨⟨_, List.mem_flatMap.2 ⟨s, List.mem_filter.2 ⟨step_mem s, decide_eq_true rd⟩, List.mem_filterMap.2
      ⟨w, by rw [he]; exact hw, by rw [show Log.accept _ _ _ _ _ j.val b w = some q from ha, ← a1, sq, ej]; rfl⟩⟩⟩,
      Log.within b w.head, ?_⟩
    rw [a2, ctxDig_eq, ← a1, sq, Nat.mod_eq_of_lt lt, ← iv]
    refine cellAt_entry hb hl hc he hw (by rw [iv, ← sq, a1]) ?_
    rw [← a4]
    cases hh : Log.within b w.head with
    | nil => exact absurd hh a3
    | cons => rfl
  obtain ⟨-, q, hq, fq, pt, -, ep⟩ := Log.Proof.firstOf_some fo
  have eid : p.id = q.id := by rw [ep]
  have sq : q.sender = p.sender := by simpa using List.find?_some fq
  have tw : p.twice = _ := congrArg (·.twice) ep
  refine ⟨?_, fun c => ?_⟩
  · split <;> exact eid ▸ (one hq sq).1
  · replace c : p.twice := by split at c <;> exact c
    rw [tw] at c
    obtain ⟨q', hq', c⟩ := List.any_eq_true.1 c
    obtain ⟨c1, c2⟩ := of_decide_eq_true c
    obtain ⟨⟨g, a⟩, u, a'⟩ := one hq' c1
    refine ⟨q'.id, g, u, ?_, a, a'⟩
    split <;> exact eid ▸ c2

end Refine.Seed.BatchTop.Proof.Cells
