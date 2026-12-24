import Graupel.Adaptive.Keygen.Proof.ManyRounds.ByRunsSane
/-! # The guess among runs: the game with a test on the last echo has n sessions at most -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds.ByRuns
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Echo)
open Net (Seat Base Far World string)
open Rounds (Joint Nonces Tag Calm emit bottom)
open scoped ENNReal
set_option exponentiation.threshold 512
variable {T N n Q : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {h : Seat N}
  {shown : J.KeyName → Prop}

/-- Each honest peer has a run whose nonces the first reply lists. -/
def Agreed (u : Desk J) (j : Seat N) (i : ℕ) : Prop :=
  ∀ a ∈ (u.front.world.runs j)[i]?, ∀ k : Seat N, k ≠ j → k.party ∉ u.fallen → Made u.front k a.dg
variable (T F n) in
def agreeing (s : Crs (Base N)) (x : Move T J F) (u : Desk J) : Prog (Asked T J F) (Two (Among.Ans T J F) (Rounds.Below.Ans J)) (x.Ans × Desk J) :=
  match x with
  | .pass j i t => if Agreed u j i then ownMoves T J F n s (.pass j i t) u else pure (false, u)
  | x => ownMoves T J F n s x u
def names (y : Low T J F) : List (Nonces N) := y.1.2.2.map (·.1)
/-- Each session holds a run of each honest party. -/
def Few (u : Desk J) (L : List (Nonces N)) : Prop := L.Nodup ∧ ∀ s ∈ L, ∀ k : Seat N, k.party ∉ u.fallen → ∃ i, (u.front.lines k i).nonces = some s
theorem Few.length {u : Desk J} {L} (e : Few u L) (ok : Fine n h u.front) {j : Seat N} (live : j.party ∉ u.fallen) : L.length ≤ n := by
  rw [← List.toFinset_card_of_nodup e.1, ← card_range n]
  refine card_le_card_of_injOn (fun s => (s j).elim id id) (fun s m => ?_) fun s m s' m' q => ?_
  · obtain ⟨i, a⟩ := e.2 s (List.mem_toFinset.1 m) j live
    obtain ⟨b, c⟩ := ok.named j i s a
    exact mem_coe.2 (mem_range.2 (by dsimp only; rw [b]; exact c.trans_le (ok.few j)))
  · obtain ⟨i, a⟩ := e.2 s (List.mem_toFinset.1 m) j live
    obtain ⟨i', a'⟩ := e.2 s' (List.mem_toFinset.1 m') j live
    dsimp only at q
    rw [(ok.named j i s a).1, (ok.named j i' s' a').1] at q
    obtain rfl : i = i' := q
    exact Option.some.inj (a.symm.trans a')
variable (n h shown) in
structure Sane (u : Desk J) (y : Low T J F) : Prop where
  fine : Fine n h u.front
  only : Only (Free shown u.front u.fallen) y.2.1
  few : Few u (names y)
  plain : Plain shown u.front u.fallen
def NoSeat : Asked T J F → Prop | .inl (.seat ..) => False | _ => True
theorem truly_names (x : Asked T J F) (a : NoSeat x) (y : Low T J F) :
    truly T J loads F Q x y = truly T J loads F n x y ∧ ∀ r ∈ (truly T J loads F Q x y).support, names r.2 = names y := by
  obtain ⟨⟨b, L, l⟩, y⟩ := y
  rcases x with (⟨s, x⟩ | i | s | _) | z
  · refine ⟨rfl, fun r m => ?_⟩
    obtain ⟨w, q, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    refine Rounds.leaves_cells (P := fun r => r.2.2.2.map (·.1) = l.map (·.1)) ?_ _ w q
    rw [halls]
    split_ifs
    · exact Hop.leaves_map _ fun _ => rfl
    · generalize Option.filter _ _ = v
      cases v
      · rfl
      refine Hop.leaves_map _ fun _ => ?_
      dsimp only
      rw [List.map_map]
      exact List.map_congr_left fun y _ => by dsimp only [comp]; split_ifs with e; exacts [e.symm, rfl]
  · refine ⟨rfl, fun r m => ?_⟩
    obtain ⟨w, q, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    rw [show w = _ from mem_lawWith_pure.1 q]
    dsimp only [names]
    split_ifs
    · exact List.map_map ..
    · rfl
  · refine ⟨rfl, fun r m => ?_⟩
    obtain ⟨w, q, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    rw [show w = _ from mem_lawWith_pure.1 q]; rfl
  · exact a.elim
  · refine ⟨rfl, fun r m => ?_⟩
    obtain ⟨w, q, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 q; rfl
theorem calm_names {α : Type} {P : α → Prop} {p} (e : Calm (NoSeat (T := T) (J := J) (F := F)) P p) (y : Low T J F) :
    lawWith (truly T J loads F Q) p y = lawWith (truly T J loads F n) p y ∧
      ∀ r ∈ (lawWith (truly T J loads F Q) p y).support, P r.1 ∧ names r.2 = names y := by
  induction p generalizing y with
  | ret a => exact ⟨rfl, fun r m => by rw [mem_lawWith_pure.1 m]; exact ⟨e, rfl⟩⟩
  | draw l k ih =>
    refine ⟨congrArg _ (funext fun b => (ih b (e b) y).1), fun r m => ?_⟩
    obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact (ih b (e b) y).2 r m
  | ask x k ih =>
    obtain ⟨a, b⟩ := truly_names (loads := loads) (Q := Q) (n := n) x e.1 y
    refine ⟨(congrArg (PMF.bind · _) a).trans (congrArg _ (funext fun r => (ih r.1 (e.2 _) r.2).1)), fun r m => ?_⟩
    obtain ⟨w, q, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ((ih w.1 (e.2 _) w.2).2 r m).imp_right (·.trans (b w q))
variable (s : Crs (Base N))
theorem seat_tested (C l i e d x t) : Calm (NoSeat (T := T) (F := F)) (fun _ => True) (Rounds.tested (own T J F s).tag C l i e d x t) :=
  .map (.each fun _ => .ite ⟨trivial, fun _ => trivial⟩ trivial) fun _ => trivial
theorem seat_early (C) (x : Rounds.Move T J F) (u) : Calm (NoSeat (T := T) (F := F)) (fun _ => True) (Rounds.moves n (own T J F s) C x u) := by
  have ask (z) : Calm (NoSeat (T := T) (J := J) (F := F)) (fun _ => True) ((own T J F s).toss z) := ⟨trivial, fun _ => trivial⟩
  rcases x with x | j | ⟨j, i, ns⟩ | ⟨j, i, r, held, t, names⟩ | ⟨j, i, t⟩ | x | z | j | ⟨x, j⟩
  · rcases x with x | x | x | ⟨i, _ | _⟩ | x | x | _
    case order.begin => exact .elim trivial fun _ => trivial
    all_goals trivial
  · exact .ite trivial fun _ => trivial
  · exact .ite trivial ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩
  · refine .elim trivial fun _ => .ite trivial (.bind (.elim trivial fun _ => seat_tested ..) fun _ => .ite trivial
      (.bind (.elim trivial fun _ => ask _) fun _ => .elim trivial fun _ => .bind (fun _ => trivial) fun _ => ?_))
    unfold emit
    exact .bind (.elim trivial fun _ => ⟨trivial, fun _ => trivial⟩) fun _ =>
      .bind (.elim trivial fun _ => .each fun _ => .ite ⟨trivial, fun _ => trivial⟩ trivial) fun _ => trivial
  · exact .elim trivial fun _ => .ite trivial (.bind (seat_tested ..) fun _ => .ite trivial trivial)
  · exact ⟨trivial, fun _ => trivial⟩
  · exact .ite ⟨trivial, fun _ => trivial⟩ trivial
  · trivial
  · exact .ite ⟨trivial, fun _ => trivial⟩ trivial
omit s
theorem placed_names {σ : Type} (l : List (Nonces N × σ)) (a b f) : (placed Q l a b f).map (·.1) =
    if l.lookup a = none ∧ l.length < Q then l.map (·.1) ++ [a] else l.map (·.1) := by
  rw [placed, List.map_map, show ((·.1) ∘ fun y : Nonces N × σ => if y.1 = a then (a, f y.2) else y) = (·.1) from
    funext fun y => by dsimp only [comp]; split_ifs with e; exacts [e.symm, rfl]]
  split_ifs <;> simp
theorem not_named {σ : Type} {l : List (Nonces N × σ)} {a} (e : l.lookup a = none) : a ∉ l.map (·.1) := fun m => by
  obtain ⟨y, q, rfl⟩ := List.mem_map.1 m
  simpa using List.lookup_eq_none_iff.1 e y q
variable (s : Crs (Far N h))
/-- A step of the game with the test keeps the state sane, and it does not read the cap. -/
theorem strict_step (big : n ≤ Q) (x : Move T J F) {u : Desk J} {y : Low T J F} (ok : Sane n h shown u y)
    (look : Fitting T J F shown u.fallen x) :
    lawWith (truly T J loads F Q) (agreeing T n F (string s) x u) y = lawWith (truly T J loads F n) (agreeing T n F (string s) x u) y ∧
    ∀ r ∈ (lawWith (truly T J loads F Q) (agreeing T n F (string s) x u) y).support, Sane n h shown r.1.2 r.2 ∧ r.1.2.fallen = downed T J F x r.1.1 u.fallen := by
  have still {α : Type} (p : Prog _ _ (α × Desk J)) (g : α → Finset Party) (e : Calm (NoSeat (T := T) (J := J) (F := F)) (fun _ => True) p)
      (e' : Calm (Allowed (T := T) (F := F) (Free shown u.front u.fallen)) (fun r => (r.2.front = u.front ∧ u.fallen ⊆ r.2.fallen) ∧ r.2.fallen = g r.1) p) :
      lawWith (truly T J loads F Q) p y = lawWith (truly T J loads F n) p y ∧
      ∀ r ∈ (lawWith (truly T J loads F Q) p y).support, Sane n h shown r.1.2 r.2 ∧ r.1.2.fallen = g r.1.1 := by
    refine ⟨(calm_names e y).1, fun r m => ?_⟩
    obtain ⟨⟨⟨a, b⟩, c⟩, o⟩ := calm_only e' y ok.only r m
    refine ⟨⟨a ▸ ok.fine, by rw [a]; exact o.mono (Free.mono (fun _ _ _ => id) b), ?_,
      a ▸ fun j i k ne l => ok.plain j i k ne fun q => l (b q)⟩, c⟩
    rw [((calm_names (n := n) e y).2 r m).2]
    exact ⟨ok.few.1, fun s m k l => a ▸ ok.few.2 s m k fun q => l (b q)⟩
  rcases x with ⟨a, x⟩ | i | ⟨j, i, t⟩ | x
  · rcases x with x | x | x | ⟨i, _ | _⟩ | x | x | _
    all_goals refine still _ (fun _ => u.fallen) ?_ ?_
    case order.begin.refine_1 => exact .elim trivial fun _ => ⟨trivial, fun _ => trivial⟩
    case order.begin.refine_2 => exact .elim ⟨⟨rfl, Subset.rfl⟩, rfl⟩ fun _ => ⟨trivial, fun _ => ⟨⟨rfl, Subset.rfl⟩, rfl⟩⟩
    all_goals first | exact ⟨trivial, fun _ => trivial⟩ | exact ⟨trivial, fun _ => ⟨⟨rfl, Subset.rfl⟩, rfl⟩⟩
  · refine still _ (fun r => downed T J F (.fall i) r u.fallen) ?_ ?_
    · exact ⟨trivial, fun _ => trivial⟩
    refine ⟨trivial, fun r => ?_⟩
    cases r
    exacts [⟨⟨rfl, Subset.rfl⟩, rfl⟩, ⟨⟨rfl, subset_insert ..⟩, rfl⟩]
  · have stay : lawWith (truly T J loads F Q) (pure (false, u) : Prog _ _ (Bool × Desk J)) y = lawWith (truly T J loads F n) (pure (false, u)) y ∧
        ∀ r ∈ (lawWith (truly T J loads F Q) (pure (false, u) : Prog _ _ (Bool × Desk J)) y).support, Sane n h shown r.1.2 r.2 ∧ r.1.2.fallen = u.fallen :=
      still (pure (false, u)) (fun _ => u.fallen) trivial ⟨⟨rfl, Subset.rfl⟩, rfl⟩
    rw [agreeing]
    split_ifs with agreed
    swap; · exact stay
    simp only [ownMoves, moves, downed]
    rcases run : (u.front.world.runs j)[i]? with _ | a
    · exact stay
    rcases kept : a.kept with _ | k
    · simp only [kept, Option.bind_some, Option.bind_none, Option.elim_none]; exact stay
    rcases q : (u.front.lines j i).nonces with _ | ns
    · simp only [kept, Option.bind_some, Option.map_none, Option.elim_none]; exact stay
    simp only [kept, Option.bind_some, Option.map_some, Option.elim_some]
    split_ifs with live
    · exact stay
    have seen (k : Seat N) (l : k.party ∉ u.fallen) : ∃ i', (u.front.lines k i').nonces = some ns := by
      by_cases e : k = j
      · exact e ▸ ⟨i, q⟩
      obtain ⟨i', s', b, c⟩ := agreed a run k e l
      have ne : a.dg ≠ [] := fun z => by rw [z] at c; cases c
      exact ⟨i', b.trans (c.symm.trans ((ok.fine.first j i a run ne).trans q))⟩
    have one := calm_names (loads := loads) (Q := Q) (n := n) (seat_tested (T := T) (F := F) (string s) u.fallen (u.front.lines j i) j .final a.dg (fun _ => []) t) y
    have two := calm_only (loads := loads) (Q := Q) (calm_tested (T := T) (F := F) (S := Free shown u.front u.fallen) s u.fallen (u.front.lines j i) j .final a.dg
      (fun _ => []) t fun k ne l _ _ => .inr (.inr (.inl (agreed a run k ne l)))) y ok.only
    have grown {w : Low T J F} (e : names w = names y) (new : w.1.2.2.lookup ns = none) : Few u (names w ++ [ns]) :=
      ⟨List.nodup_append.2 ⟨e ▸ ok.few.1, List.nodup_singleton _, fun a m b m' => List.mem_singleton.1 m' ▸ fun z => not_named new (z ▸ m)⟩,
        fun s m k l => (List.mem_append.1 m).elim (fun m => ok.few.2 s (e ▸ m) k l) fun m => List.mem_singleton.1 m ▸ seen k l⟩
    have same {w : Low T J F} (e : names w = names y) (b f) : placed Q w.1.2.2 ns b f = placed n w.1.2.2 ns b f := by
      unfold placed
      refine congrArg _ (if_congr (and_congr_right fun new => ?_) rfl rfl)
      have := (grown e new).length ok.fine fun z => live (.inl z)
      rw [List.length_append, names, List.length_map, List.length_singleton] at this
      exact iff_of_true (by omega) (by omega)
    have seat (Q) (w : Low T J F) (x) : truly T J loads F Q (.inl (.seat ns j.party x)) w = .pure ((), (ns, w.1.2.1,
        placed Q w.1.2.2 ns (fresh T J F w.1.2.1) (seated w.1.2.1 j.party x)), w.2) := PMF.pure_map ..
    rw [lawWith_seq, lawWith_seq, ← one.1]
    refine ⟨bind_congr_support _ fun w m => ?_, fun r m => ?_⟩
    · split_ifs
      · rw [lawWith_map, lawWith_map, lawWith_call, lawWith_call, seat, seat, same (one.2 w m).2]
      · rfl
    obtain ⟨w, m₁, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    split_ifs at m
    swap
    · rw [mem_lawWith_pure.1 m]; exact ⟨⟨ok.fine, (two w m₁).2, (one.2 w m₁).2 ▸ ok.few, ok.plain⟩, rfl⟩
    obtain ⟨v, m₂, rfl⟩ := mem_lawWith_map.1 m
    rw [lawWith_call, seat, PMF.mem_support_pure_iff] at m₂
    subst m₂
    refine ⟨⟨ok.fine, (two w m₁).2, ?_, ok.plain⟩, rfl⟩
    rw [names, placed_names]
    split_ifs with new
    exacts [grown (one.2 w m₁).2 new.1, (show Few u (names w.2) from (one.2 w m₁).2 ▸ ok.few)]
  · have go (late : ∀ z, x ≠ .late z) (pass : ∀ j i t, x ≠ .pass j i t) :
        let p : Prog _ _ (Option (x.Ans T J F) × Desk J) :=
          (fun r : x.Ans T J F × Rounds.Front J => (some r.1, { u with front := r.2 })) <$> Rounds.moves n (own T J F (string s)) u.fallen x u.front
        lawWith (truly T J loads F Q) p y = lawWith (truly T J loads F n) p y ∧
        ∀ r ∈ (lawWith (truly T J loads F Q) p y).support, Sane n h shown r.1.2 r.2 ∧ r.1.2.fallen = u.fallen := by
      have one := calm_names (loads := loads) (Q := Q) (n := n) (seat_early (n := n) (string s) u.fallen x u.front) y
      refine ⟨by rw [lawWith_map, lawWith_map, one.1], fun r m => ?_⟩
      obtain ⟨w, q, rfl⟩ := mem_lawWith_map.1 m
      obtain ⟨a, b, c⟩ := early_sane s x u.front y ok.fine ok.only late pass (by rintro z rfl; exact look) w q
      exact ⟨⟨a, c, (one.2 w q).2 ▸ ⟨ok.few.1, fun s m k l => (ok.few.2 s m k l).imp fun _ => b _ _ _⟩,
        lawWith_leaves (moves_plain _ x ok.plain look) _ w q⟩, rfl⟩
    cases x
    case late => exact still (pure (none, u)) (fun _ => u.fallen) trivial ⟨⟨rfl, Subset.rfl⟩, rfl⟩
    case pass => exact still (pure (none, u)) (fun _ => u.fallen) trivial ⟨⟨rfl, Subset.rfl⟩, rfl⟩
    all_goals exact go nofun nofun
end Graupel.Adaptive.Keygen.ManyRounds.ByRuns
