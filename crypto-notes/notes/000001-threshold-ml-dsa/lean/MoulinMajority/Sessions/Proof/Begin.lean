import MoulinMajority.Sessions.Proof.Early
noncomputable section
namespace MoulinMajority.Sessions
open Classical Finset Function Moulin.Proof
open Shared.Games
open Common hiding put put_self put_ne
open MoulinMajority.Approvals (Does)
open MoulinMajority.Approvals.Core (μ₀)
open scoped ENNReal
variable {G : Setup} {V α β : Type} {Y : Type} {D : Form G V Y} {g : Fix G} {did : MoulinMajority.Party G → Threshold.Request (types G V) → Prop} {a : ℕ}
  {recs : Shares G} {mem : MoulinMajority.Party G → ℕ → Memory G} {I : Ideal G} {B : Books D} {z z' : GameState G} {i : MoulinMajority.Party G} {n : ℕ} {t : Task G}
  {root : Root G} {T : Table G}

def starting (t : Task G) (j : MoulinMajority.Party G) : Both G (MoulinMajority.Party G × (ℕ ⊕ ℕ)) := do
  let c ← counts; let _ ← move (.start j t); let c' ← counts
  pure (j, if c.runs < c'.runs then Sum.inl c.runs else .inr 0)
theorem starts (hG : G.Ok) {S key K} (ht : t = .batch S key K) (ok : t.Ok) (l : List (MoulinMajority.Party G)) (nd : l.Nodup) (sub : ∀ j ∈ l, j ∈ t.parties) (gd : Good z)
    (room : z.1.runs.length + l.length ≤ G.maxRuns ∧ ((∃ j ∈ l, t.IsLeader j) → leads z.1 < G.maxBatches)) : ∃ res new,
    rights g (l.mapM (starting t)) z = .pure (res, { z.1 with runs := z.1.runs ++ new }, z.2) ∧ Good ({ z.1 with runs := z.1.runs ++ new }, z.2) ∧
    (new.length ≤ l.length ∧ leads { z.1 with runs := z.1.runs ++ new } ≤ leads z.1 + if ∃ j ∈ l, t.IsLeader j then 1 else 0) ∧ (∀ j c, res.lookup j = some (.inl c) → z.1.runs.length ≤ c ∧ (z.1.runs ++ new)[c]? = some (freshRun j t)) ∧
    (∀ j ∈ l, j ∉ G.corrupt → (z.2.share t j).isSome → ∃ c, res.lookup j = some (.inl c)) := by
  induction l generalizing z with
  | nil => exact ⟨[], [], by rw [List.append_nil]; rfl, by rwa [List.append_nil], ⟨le_rfl, by simp⟩, nofun, nofun⟩
  | cons j l ih =>
    rw [List.length_cons] at room
    have m : fixed (ora g) (core (.start j t) z) = .pure (if z.1.Starts j t (z.2.share t j).isSome then (.sent {}, z.1.begun Task.plan j t, z.2)
        else (.quiet, z)) := by
      rw [core_eq, answer_start]
      refine (PMF.pure_map ..).trans ?_
      split_ifs <;> rfl
    have st (hj : j ∉ G.corrupt) (sh : (z.2.share t j).isSome) : z.1.Starts j t (z.2.share t j).isSome :=
      ⟨ok, mem_sdiff.2 ⟨mem_union_left _ (sub j (.head _)), hj⟩, by omega, sh, fun u => by
        have := room.2 ⟨j, .head _, u⟩; subst ht; exact this⟩
    have ld : leads (z.1.begun Task.plan j t) = leads z.1 + if t.IsLeader j then 1 else 0 := by
      simp [leads, World.begun, List.countP_append, List.countP_cons, ht, Task.cap]
    have nj := (List.nodup_cons.1 nd).1
    have one {y z₁} (e : fixed (ora g) (core (.start j t) z) = .pure (y, z₁)) : rights g (starting t j) z =
        .pure ((j, if z.1.runs.length < z₁.1.runs.length then Sum.inl z.1.runs.length else .inr 0), z₁) :=
      (rights_then _ rights_counts).trans ((rights_then _ ((rights_move _).trans e)).trans (rights_then _ rights_counts))
    split_ifs at m with s
    · obtain ⟨res, new, e₁, e₂, e₃, e₄, e₅⟩ := ih (z := (z.1.begun Task.plan j t, z.2)) (List.nodup_cons.1 nd).2 (fun k u => sub k (.tail _ u))
        (good_step hG (.start j t) (.inl trivial) gd (does_pure m)).1 ⟨by simp only [World.begun, List.length_append, List.length_singleton]; omega, fun ⟨k, mk', u⟩ => by
          rw [ld, if_neg fun v : t.IsLeader j => nj (by cases u.symm.trans v; exact mk')]; exact room.2 ⟨k, .tail _ mk', u⟩⟩
      simp only [World.begun, List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at e₁ e₂ e₄
      have e₆ := e₃.2
      rw [ld] at e₆
      simp only [World.begun, List.append_assoc, List.singleton_append] at e₆
      refine ⟨(j, .inl z.1.runs.length) :: res, freshRun j t :: new, ?_, e₂, ⟨by simpa using e₃.1, e₆.trans (by
        by_cases v : t.IsLeader j
        · rw [if_pos v, if_neg fun ⟨k, mk', u⟩ => nj (by cases u.symm.trans v; exact mk'), if_pos ⟨j, .head _, v⟩]
        · simp [v])⟩, fun k c u => ?_, fun k u hk sh => ?_⟩
      · rw [List.mapM_cons, rights_then _ (one m), if_pos (by simp [World.begun])]
        exact rights_then _ e₁
      · rw [List.lookup_cons] at u; split at u
        · rename_i v; cases u; cases eq_of_beq v; simp
        · exact ⟨(Nat.le_succ _).trans (e₄ k c u).1, (e₄ k c u).2⟩
      · by_cases v : k = j
        · exact ⟨z.1.runs.length, by simp [v]⟩
        · rw [List.lookup_cons, beq_false_of_ne v]; exact e₅ k ((List.mem_cons.1 u).resolve_left v) hk sh
    · obtain ⟨res, new, e₁, e₂, e₃, e₄, e₅⟩ := ih (z := z) (List.nodup_cons.1 nd).2 (fun k u => sub k (.tail _ u)) gd
        ⟨by omega, fun ⟨k, mk', u⟩ => room.2 ⟨k, .tail _ mk', u⟩⟩
      refine ⟨(j, .inr 0) :: res, new, ?_, e₂, ⟨by rw [List.length_cons]; omega, e₃.2.trans (by
        split_ifs with v w <;> first | omega | exact (w (v.imp fun _ u => ⟨.tail _ u.1, u.2⟩)).elim)⟩, fun k c u => ?_, fun k u hk sh => ?_⟩
      · rw [List.mapM_cons, rights_then _ (one m), if_neg (lt_irrefl _)]
        exact rights_then _ e₁
      · rw [List.lookup_cons] at u; split at u
        · cases u
        · exact e₄ k c u
      · have v : k ≠ j := fun v => s (st (v ▸ hk) (v ▸ sh))
        rw [List.lookup_cons, beq_false_of_ne v]; exact e₅ k ((List.mem_cons.1 u).resolve_left v) hk sh
theorem lookup_new {A C : Type} [BEq A] [LawfulBEq A] {l : List (A × C)} {x y : A} {v w : C} (h : l.lookup x = none) (u : l.lookup y = some w) :
    ((x, v) :: l).lookup y = some w := by rw [List.lookup_cons, beq_false_of_ne fun e => by subst e; rw [h] at u; cases u]; exact u
theorem Rel.rooted (h : Rel did (a + 1) recs mem I B z) (no : B.nonces.lookup (n, t) = none) {new} (gd : Good ({ z.1 with runs := z.1.runs ++ new }, z.2))
    (len : new.length ≤ min G.n 128) (ld : leads { z.1 with runs := z.1.runs ++ new } ≤ leads z.1 + 1) (at' : ∀ j c, root j = .inl c → z.1.runs.length ≤ c ∧ (z.1.runs ++ new)[c]? = some (freshRun j t))
    (all : ∀ j ∈ t.parties, j ∉ G.corrupt → (z.2.share t j).isSome → ∃ c, root j = .inl c) (hi : i ∈ t.parties) {e} (mine : root i = .inl e) (T) :
    Rel did a recs mem { I with tabs := ((n, t), T) :: I.tabs } { B with nonces := ((n, t), root) :: B.nonces }
      ({ z.1 with runs := z.1.runs ++ new, tables := (ridOf t root, T) :: z.1.tables }, z.2) := by
  have nt : I.tabs.lookup (n, t) = none := by rw [h.tabs, no]; rfl
  have lt (j c) (u : root j = .inl c) : c < (z.1.runs ++ new).length := (List.getElem?_eq_some_iff.1 (at' j c u).2).1
  have cases' {x root'} (u : (((n, t), root) :: B.nonces).lookup x = some root') : x = (n, t) ∧ root' = root ∨ B.nonces.lookup x = some root' := by
    rw [List.lookup_cons] at u; split at u
    · rename_i v; cases u; exact .inl ⟨eq_of_beq v, rfl⟩
    · exact .inr u
  have old {c} (u : c < z.1.runs.length) : (z.1.runs ++ new)[c]? = z.1.runs[c]? := List.getElem?_append_left u
  refine ⟨h.shown, h.made, h.kept, h.keep, { gd with
      duty := ⟨gd.duty.1, gd.duty.2, gd.duty.3, gd.duty.4, gd.duty.5, gd.duty.6, gd.duty.7⟩
      base := ⟨gd.base.1, gd.base.2, fun x m => (List.mem_cons.1 m).elim (fun e j c u => ?_) (gd.base.3 x), gd.base.4⟩ },
    by have := h.room; simp only [List.length_append, leads, Nat.mul_succ] at *; omega, fun x => ?_, fun x r u => ?_, fun x r j c u v => ?_,
    fun x r j x' r' j' c u u' v v' => ?_, fun n' t' r u j m hj sh => ?_, fun j n' => (h.party j n').imp_right
      fun ⟨b, e, p₁, p₂, p₃, x, x', r, T', q₁, q₂, q₃, q₄, q₅, q⟩ => ⟨b, e, p₁, p₂, p₃, x, x', r, T', q₁, lookup_new no q₂, lookup_new nt q₃, q₄,
        (old (h.below _ _ _ _ q₂ q₄)).trans q₅, q⟩, fun x m => ?_, h.signed, h.apart⟩
  · subst e; simp only [ridOf] at u; split_ifs at u; exact lt j c (Option.some.inj u)
  · by_cases u : x = (n, t)
    · subst u; simp
    simp only [List.lookup_cons, beq_false_of_ne u]
    rw [h.tabs]
    rcases v : B.nonces.lookup x with _ | r
    · rfl
    have : ridOf x.2 r ≠ ridOf t root := fun w => ?_
    · simp only [Option.bind_some, beq_false_of_ne this]
    have w₁ : x.2 = t := congrArg (·.1) w
    have := congrFun (congrArg (·.2.1) w) i
    simp only [ridOf, w₁, mem_union, hi, true_or, if_true, mine, Option.some.injEq] at this
    exact (h.below _ _ _ _ v this).not_ge (at' i e mine).1
  · rcases cases' u with ⟨rfl, -⟩ | u
    · simp
    · obtain ⟨w, v⟩ := Option.isSome_iff_exists.1 (h.full x r u); rw [lookup_new nt v]; rfl
  · rcases cases' u with ⟨-, rfl⟩ | u'
    exacts [lt j c v, (h.below _ _ _ _ u' v).trans_le (by simp)]
  · rcases cases' u with ⟨rfl, rfl⟩ | w <;> rcases cases' u' with ⟨rfl, rfl⟩ | w'
    · exact ⟨rfl, congrArg (·.party) (Option.some.inj ((at' j c v).2.symm.trans (at' j' c v').2))⟩
    · exact ((h.below _ _ _ _ w' v').not_ge (at' j c v).1).elim
    · exact ((h.below _ _ _ _ w v).not_ge (at' j' c v').1).elim
    · exact h.once _ _ _ _ _ _ _ w w' v v'
  · rcases cases' u with ⟨w, rfl⟩ | u
    · cases w; obtain ⟨c, v⟩ := all j m hj sh; exact ⟨c, v, fun _ => (at' j c v).2⟩
    · obtain ⟨c, v, w⟩ := h.fresh n' t' r u j m hj sh
      exact ⟨c, v, fun x => (old (h.below _ _ _ _ u v)).trans (w x)⟩
  · cases x with
    | stream => trivial
    | tag x l past e => exact fun u => let ⟨r, v, τ⟩ := h.logged _ m u; ⟨r, lookup_new no v, τ⟩

def streamed (g : Fix G) (n : ℕ) (t : Task G) (T : Table G) (i j : MoulinMajority.Party G) : PairStreams × PairStreams :=
  if j ∈ G.corrupt then (val g (.stream ⟨n, t, i, j⟩), val g (.stream ⟨n, t, j, i⟩)) else (T i j, T j i)
def fetch (t : Task G) (j : MoulinMajority.Party G) : Code G (PairStreams × PairStreams) := do pure (← call (Need.stream t j true), ← call (Need.stream t j false))
theorem fetch_open (hi : i ∉ G.corrupt) {j} (hj : j ∈ G.corrupt) : lefts g i n (fetch t j) I = .pure (streamed g n t T i j, I) := by
  show fixed g (ideal (.eval (.stream ⟨n, t, i, j⟩)) I >>= _) = _
  rw [ideal, if_pos (pair_swap i j ▸ (open_pair hi j).2 hj)]
  show fixed g (ideal (.eval (.stream ⟨n, t, j, i⟩)) I >>= _) = _
  rw [ideal, if_pos ((open_pair hi j).2 hj), streamed, if_pos hj]; rfl
theorem fetch_eq (hi : i ∉ G.corrupt) (tb : I.tabs.lookup (n, t) = some T) (j) : lefts g i n (fetch t j) I = .pure (streamed g n t T i j, I) := by
  by_cases hj : j ∈ G.corrupt
  · exact fetch_open hi hj
  show fixed g (ideal (.eval (.stream ⟨n, t, i, j⟩)) I >>= _) = _
  rw [ideal, if_neg (pair_swap i j ▸ mt (open_pair hi j).1 hj), tb]
  show fixed g (ideal (.eval (.stream ⟨n, t, j, i⟩)) I >>= _) = _
  rw [ideal, if_neg (mt (open_pair hi j).1 hj), tb, streamed, if_neg hj]; rfl
theorem fetch_new (hi : i ∉ G.corrupt) (tb : I.tabs.lookup (n, t) = none) {k} (e : Fin k → MoulinMajority.Party G) (u : ∃ j, e j ∉ G.corrupt) :
    lefts g i n (each k fun j => fetch t (e j)) I = (unif (Table G)).bind fun T =>
      .pure (fun j => streamed g n t T i (e j), { I with tabs := ((n, t), T) :: I.tabs }) := by
  induction k with
  | zero => obtain ⟨j, -⟩ := u; exact j.elim0
  | succ k ih =>
    by_cases h₀ : e 0 ∈ G.corrupt
    · obtain ⟨j, hj⟩ := u
      cases j using Fin.cases with
      | zero => exact (hj h₀).elim
      | succ j =>
        refine (lefts_then _ (fetch_open (T := 0) hi h₀)).trans ((lefts_bind ..).trans ?_)
        rw [ih (fun j => e j.succ) ⟨j, hj⟩, PMF.bind_bind]
        refine congrArg _ (funext fun T => (PMF.pure_bind ..).trans (congrArg (fun v => PMF.pure (v, _)) (funext fun j => ?_)))
        cases j using Fin.cases
        exacts [by simp [streamed, h₀], rfl]
    · have : lefts g i n (fetch t (e 0)) I = (unif (Table G)).bind fun T => lefts g i n (fetch t (e 0)) { I with tabs := ((n, t), T) :: I.tabs } := by
        show fixed g (ideal (.eval (.stream ⟨n, t, i, e 0⟩)) I >>= _) = _
        rw [ideal, if_neg (pair_swap i (e 0) ▸ mt (open_pair hi _).1 h₀), tb]
        refine congrArg _ (funext fun T => ?_)
        symm
        show fixed g (ideal (.eval (.stream ⟨n, t, i, e 0⟩)) { I with tabs := ((n, t), T) :: I.tabs } >>= _) = _
        rw [ideal, if_neg (pair_swap i (e 0) ▸ mt (open_pair hi _).1 h₀), List.lookup_cons_self]; rfl
      refine (lefts_bind ..).trans ?_
      rw [this, PMF.bind_bind]
      refine congrArg _ (funext fun T => (lefts_bind ..).symm.trans (lefts_each (f := fun j => fetch t (e j)) fun j => fetch_eq hi (by simp) _))

theorem first_reply (h : Rel did a recs mem I B z) {e} {w : World G} (runs : w.runs = z.1.runs) (tags : w.tags = z.1.tags)
    (x : z.1.runs[e]? = some (freshRun i t)) (mine : root i = .inl e) (lt : ∀ j c, root j = .inl c → c < z.1.runs.length) (named) :
    MoulinMajority.answer Task.plan μ₀ (.reply e { nonces := root } ⟨named, 0, ∅⟩) w = w.drawn μ₀ (up root ⟨t, [{}]⟩) >>= fun w₁ =>
      w₁.settle μ₀ e (heard (freshRun i t) { nonces := root } ⟨named, 0, ∅⟩ 0) (match t.plan.party t i with | .send _ k => k {} 0 | p => p) := by
  rw [answer_reply Task.plan μ₀ w (a := freshRun i t) (k := match t.plan.party t i with | .send _ k => k {} 0 | p => p) (runs ▸ x)]
  · have : ¬ Draws (freshRun i t) := fun u => by cases u.1
    simp only [if_neg this, LawfulMonad.pure_bind]; rfl
  · simp only [World.hears, runs, x, Option.bind_eq_bind, Option.bind_some]
    rw [show (freshRun i t).take w.tags _ { nonces := root } ⟨named, 0, ∅⟩ = some (.inr (match t.plan.party t i with | .send _ k => k {} 0 | p => p)) by
      simp [Run.take, freshRun, Plan.party, PartySteps.cont, exchange, PartySteps.bind]; rfl]
    exact congrArg some (if_neg fun u => u.2 ⟨mine, lt⟩)
theorem begun_sim (hG : G.Ok) (h : Rel did a recs mem I B z) (e : B.book i n = none) (hi : i ∉ G.corrupt) {S key K} (ht : t = .batch S key K) (ok : t.Ok)
    (old : i ∈ t.parties) (mk : (i, key) ∈ B.kept) (rt : B.nonces.lookup (n, t) = some root) (tb : I.tabs.lookup (n, t) = some T) :
    let no := (root i).getLeft?.getD 0
    let named (j : MoulinMajority.Party G) := if j ∈ G.corrupt then some (val g (.stream ⟨n, t, i, j⟩), val g (.stream ⟨n, t, j, i⟩)) else none
    Sim (lefts g i n (send t false ⟨i, ⟨t, [{}]⟩, ⟨streamed g n t T i, 0, 0⟩, [], none, none⟩ (match t.plan.party t i with | .send _ k => k {} 0 | p => p) >>=
        fun y => pure (y.1, { mem i n with batch := some y.2 })) I)
      (((fixed (ora g) (core (.reply no { nonces := root } ⟨named, 0, ∅⟩) z)).bind fun r =>
        rights g (playRest i n t (fun _ _ => (false, [{}])) (countsOf z) r.1) r.2).bind fun y =>
          .pure ((y.1.1, B.set i n ⟨t, ⟨no, [{}], 0, sent y.1.1⟩, fun _ => none⟩ y.1.2.1), y.2)) (Now did a recs mem i n) := by
  intro no named
  have sh : (z.2.share t i).isSome := by
    rw [ht, ← share_eq h mk, share_mine]
    obtain ⟨y, my, u⟩ := List.mem_map.1 (h.kept ▸ mk)
    simp only [share, State.share, if_pos (ht ▸ old : i ∈ (Task.batch S key K).parties), Option.isSome_map, List.find?_isSome]
    cases u; exact ⟨y, by simpa using my, by simp⟩
  obtain ⟨c₀, mine, fr⟩ := h.fresh n t root rt i old hi sh
  have fr := fr (by rw [e]; nofun)
  obtain rfl : c₀ = no := by simp [no, mine]
  have m := first_reply h rfl rfl fr mine (fun j c => h.below _ _ j c rt) named
  have tab : z.1.tables.lookup (ridOf t root) = some T := by have := h.tabs (n, t); rw [rt, tb] at this; exact this.symm
  rw [World.drawn, up_rid] at m
  simp only [tab, Option.isSome_some, if_true, pure_bind] at m
  have mm : mem i n = {} := ((h.party i n).resolve_right fun ⟨_, u, _⟩ => by rw [e] at u; cases u).2
  have lock : (match t.plan.party t i with | .send _ k => k {} 0 | p => p : PreCommit G (PrepResult G)).Locks := by
    have := member_locks t t.plan i
    split
    · rename_i u; rw [u] at this; cases this; solve_by_elim
    · exact this
  obtain ⟨y, x₁, made, w, l, m₂, Tg, now⟩ := send_sim (g := g) (b := ⟨t, ⟨no, [{}], 0, false⟩, fun _ => none⟩)
    (x := ⟨i, ⟨t, [{}]⟩, ⟨streamed g n t T i, 0, 0⟩, [], none, none⟩) (x' := heard (freshRun i t) { nonces := root } ⟨named, 0, ∅⟩ 0) h
    (by rw [e]; nofun) hi ok ⟨S, key, K, ht, mk⟩ rt tb mine (by rw [mm]; exact fun _ => .inl ⟨rfl, rfl⟩) nofun
    (fun κ u => by simp only [Plan.party, exchange, PartySteps.bind_eq, PartySteps.bind] at u; split_ifs at u <;> cases u) lock rfl rfl rfl ⟨[], rfl⟩ rfl (by
      simp only [ownWith, heard, freshRun, List.length_nil, if_true, PartyState.mk.injEq, and_true]
      refine ⟨funext fun j => ?_, ?_⟩
      · by_cases u : j ∈ G.corrupt <;> simp [streamed, named, u, ht, Task.receivers]
      · unfold Task.receives; split_ifs <;> first | rfl | (funext b j x; simp))
    rfl rfl fun y u => (h.moved (g := g) hG (x := .reply _ { nonces := root } ⟨named, 0, ∅⟩) (y := y.1.1) (z' := (y.1.2, y.2)) rfl (by
      unfold Does; rw [core_eq, m]; exact (PMF.mem_support_map_iff ..).2 ⟨y, u, rfl⟩) nofun).imp_right (·.2)
  refine sim_pure (lefts_then _ l) ?_ now
  dsimp only at m₂
  rw [core_eq, m, m₂, PMF.pure_map, PMF.pure_bind, play_rest (z := z) (z' := (w, z.2)) rfl Tg (by simp only [countsOf]; omega), PMF.pure_bind]
theorem begin_sim (hG : G.Ok) (h : Rel did (a + 1) recs mem I B z) (e : B.book i n = none) (hi : i ∉ G.corrupt) {S key K} (ht : t = .batch S key K) :
    Sim (lefts g i n (begin t i (mine recs i) (mem i n)) I) (rights g (if t.Ok ∧ i ∈ t.parties ∧ (i, key) ∈ B.kept then do
        let (b, root) ← startRuns B n t
        let named ← each G.n fun j => if j ∈ G.corrupt then do
          pure (some (← cell (.stream ⟨n, t, i, j⟩), ← cell (.stream ⟨n, t, j, i⟩))) else pure none
        let no := (root i).getLeft?.getD 0
        let (y, made, _) ← play i n t (.reply no { nonces := root } ⟨named, 0, ∅⟩) id fun _ _ => (false, [{}])
        pure (y, b.set i n ⟨t, ⟨no, [{}], 0, sent y⟩, fun _ => none⟩ made)
      else pure ((.quiet, 0), B)) z) (Now did a recs mem i n) := by
  have h' := h.mono (fun _ _ => id) (Nat.le_succ a)
  have mm : mem i n = {} := ((h.party i n).resolve_right fun ⟨_, u, _⟩ => by rw [e] at u; cases u).2
  have kept (old : i ∈ t.parties) : (share (mine recs i) t i).isSome ↔ (i, key) ∈ B.kept := by
    subst ht; rw [share_mine]
    simp only [share, State.share, if_pos old, Option.isSome_map, List.find?_isSome, h.kept, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
    exact ⟨fun ⟨y, u, v⟩ => ⟨y, u.1, v⟩, fun ⟨y, u, v⟩ => ⟨y, ⟨u, v.1⟩, v⟩⟩
  unfold begin
  by_cases u : t.Ok ∧ i ∈ t.parties ∧ (i, key) ∈ B.kept
  swap; · rw [if_neg u, if_neg fun v => u ⟨v.2.1, v.2.2.2.1, (kept v.2.2.2.1).1 v.2.2.2.2⟩]; exact sim_idle h'
  rw [if_pos u, if_pos ⟨by rw [mm], u.1, by rw [ht], u.2.1, (kept u.2.1).2 u.2.2⟩]
  have named (z : GameState G) : rights g (each G.n fun j => if j ∈ G.corrupt then do
      pure (some (← cell (.stream ⟨n, t, i, j⟩), ← cell (.stream ⟨n, t, j, i⟩))) else pure none) z = .pure (fun j =>
        if j ∈ G.corrupt then some (val g (.stream ⟨n, t, i, j⟩), val g (.stream ⟨n, t, j, i⟩)) else none, z) :=
    rights_each fun j => by split_ifs <;> rfl
  rcases rt : B.nonces.lookup (n, t) with _ | root
  swap
  · obtain ⟨T, tb⟩ := Option.isSome_iff_exists.1 (h.full _ _ rt)
    rw [startRuns, rt]
    refine (lefts_then _ (lefts_each (f := fetch t) (fetch_eq hi tb))) ▸ (rights_then _ (rights_pure _)) ▸ (rights_then _ (named z)) ▸ ?_
    rw [rights_bind, play_split]; exact begun_sim hG h' e hi ht u.1 u.2.1 u.2.2 rt tb
  have len : (t.parties.sort (· ≤ ·)).length ≤ min G.n 128 := by
    rw [length_sort]; exact le_min ((card_le_univ _).trans_eq (Fintype.card_fin _)) ((card_le_card u.1.1).trans (Packed.card_on_le hG _))
  obtain ⟨res, new, e₁, gd, ln, at', all⟩ := starts (g := g) hG ht u.1 (t.parties.sort (· ≤ ·)) (sort_nodup ..) (fun j m => (mem_sort _).1 m) h.good
    (by have := h.room; rw [Nat.mul_succ] at this; exact ⟨by omega, fun _ => by omega⟩)
  let root (j : MoulinMajority.Party G) : ℕ ⊕ ℕ := (res.lookup j).getD (.inr 0)
  have at'' (j c) (v : root j = .inl c) := at' j c (by
    simp only [root] at v; rcases w : res.lookup j with _ | _ <;> rw [w] at v <;> cases v; rfl)
  have all' j (m : j ∈ t.parties) hj sh : ∃ c, root j = .inl c := let ⟨c, v⟩ := all j ((mem_sort _).2 m) hj sh; ⟨c, by simp [root, v]⟩
  obtain ⟨c₀, mine⟩ := all' i u.2.1 hi (by rw [ht, ← share_eq h u.2.2, ← ht]; exact (kept u.2.1).2 u.2.2)
  have R T := h.rooted rt gd (ln.1.trans len) (ln.2.trans (by split_ifs <;> omega)) at'' all' u.2.1 mine T
  let z₁ : GameState G := ({ z.1 with runs := z.1.runs ++ new }, z.2)
  have nt : I.tabs.lookup (n, t) = none := by rw [h.tabs, rt]; rfl
  have root' : rights g (startRuns B n t) z = .pure (({ B with nonces := ((n, t), root) :: B.nonces }, root), z₁) := by
    rw [startRuns, rt]; exact rights_then _ e₁
  have absent : z.1.tables.lookup (ridOf t root) = none := by
    rcases w : z.1.tables.lookup (ridOf t root) with _ | T
    · rfl
    obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 w
    exact ((h.good.base.tables (ridOf t root, T) (by rw [e']; simp) i c₀ (by simp [ridOf, u.2.1, mine])).not_ge (at'' i c₀ mine).1).elim
  have draw (nm) : fixed (ora g) (core (.reply ((root i).getLeft?.getD 0) { nonces := root } ⟨nm, 0, ∅⟩) z₁) = (unif (Table G)).bind fun T =>
      fixed (ora g) (core (.reply ((root i).getLeft?.getD 0) { nonces := root } ⟨nm, 0, ∅⟩)
        ({ z₁.1 with tables := (ridOf t root, T) :: z.1.tables }, z.2)) := by
    have f T w (x y) := first_reply (i := i) (t := t) (root := root) (w := w) (R T) x y (at'' i c₀ mine).2 mine
      (fun j c v => (List.getElem?_eq_some_iff.1 (at'' j c v).2).1) nm
    rw [show (root i).getLeft?.getD 0 = c₀ by rw [mine]; rfl, core_eq, f 0 z₁.1 rfl rfl, World.drawn, up_rid]
    simp only [z₁, absent, Option.isSome_none, Bool.false_eq_true, if_false]
    refine (PMF.map_bind ..).trans (congrArg _ (funext fun T => ?_))
    rw [core_eq, f T _ (by rfl) (by rfl), World.drawn, up_rid]
    simp only [List.lookup_cons_self, Option.isSome_some, if_true, pure_bind]; rfl
  rw [rights_then _ root', lefts_bind]
  erw [fetch_new hi nt id ⟨i, hi⟩, rights_then _ (named z₁)]
  rw [rights_bind, play_split, draw, PMF.bind_bind, PMF.bind_bind, PMF.bind_bind]
  refine sim_bind fun T _ => ?_
  have := begun_sim (g := g) hG (R T) e hi ht u.1 u.2.1 u.2.2 List.lookup_cons_self List.lookup_cons_self
  dsimp only at this
  rw [PMF.pure_bind]; rw [PMF.bind_bind] at this; exact this
end MoulinMajority.Sessions
