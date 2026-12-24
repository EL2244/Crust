import ExactSeeds.Joined.Proof.CarriesDefs
import ExactSeeds.Joined.Proof.SignsLeft
/-! # A second batch on a carried part: the coordinator against that of one batch, and facts on all runs -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry
open Classical Finset Function Common Setup Shape
open Shares (Engine)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map)

section One
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}
  {streams : J.State → G.H → G.Streams} {st : J.State} {x : J.Session} {z : J.Second} {k : ℕ}
theorem rounds_eq : ∀ n r g o, x.roundsAt 0 n r g o = x.rounds n r g o
  | 0, _, _, _ => rfl
  | n + 1, _, _, _ => by simp only [Session.roundsAt, Session.rounds, rounds_eq n]
theorem opening_snd : Prod.snd <$> x.opening = x.prepare := by
  simp only [Session.opening, Session.prepare, Session.batchAt, Session.batch, map_bind, Functor.map_map, rounds_eq, id_map']
  rfl
theorem whole_out (pk) : (·.2.2) <$> whole x z H pk = x.signCarried H pk z := by
  simp only [whole, Session.signCarried, map_bind]
  refine congrArg _ (funext fun ⟨rid, g⟩ => congrArg _ (funext fun ⟨o, v⟩ => ?_))
  dsimp only
  split_ifs
  · simp only [map_bind, Functor.map_map, id_map']
  · rfl
theorem only_stepsAt (pk n) : ∀ left (u : G.Sight) y, Only Running (stepsAt (J := J) H pk n left u y)
  | 0, _, _ => trivial
  | left + 1, u, y => by
    unfold stepsAt
    split
    · trivial
    · trivial
    · exact only_bind (only_toAll _ fun _ => trivial) fun _ => only_bind
        (only_closed (ExactSeeds.Proof.challenges_eq (H := H) (hH := fun _ => rfl) ..)) fun _ =>
          only_bind (only_call trivial) fun _ => only_stepsAt pk n left ..
theorem only_runAt (pk n m r) : Only Running (runAt (J := J) H pk n m r) := by
  refine only_bind (only_toAll _ fun _ => trivial) fun o => ?_
  split_ifs
  · trivial
  · exact only_bind (only_call trivial) fun _ => only_bind (only_toAll _ fun _ => trivial) fun _ => only_stepsAt ..
  · exact only_bind (only_call trivial) fun _ => only_stepsAt ..
theorem runs_books {α : Type} {p : J.Caller α} (hp : Only Running p) : Leaves (fun r => ∀ j, (r.2.party j).books = (st.party j).books)
    (p.serve (host H C a s streams) st) :=
  only_leaves (I := fun st' : J.State => ∀ j, (st'.party j).books = (st.party j).books)
    (fun _ _ r h => leaves_mono (books_stay r) fun _ e j => (e j).trans (h j)) hp fun _ => rfl
theorem first_refused (F : x.Fits C k) (V : Γ.Valid) {n : ℕ} (hn : n < k) (pk g)
    (h : ∀ j ∈ x.O, (∃ B, (st.party j).books = [B]) ∧ (st.party j).mind.ready (0, n) ≠ true) :
    Leaves (fun r => r.1 = (none, []) ∧ r.2 = st) ((x.firstRun H pk g).serve (host H C a s streams) st) := by
  have small : n < 2 ^ 16 := by have := F.sizes; omega
  simp only [Session.firstRun, runAt, serve_seq]
  have all : Leaves (fun r : (G.H → J.Answer) × J.State => (∀ j, r.1 j = .refused) ∧ r.2 = st)
      ((toAll x.O (.run · (({ Engine.Mem.start G noRule with reqs := [x.y.r], digest := fun _ => some (J.digest g) } :
        G.Mem noRule).naming x.request))).serve (host H C a s streams) st) := by
    generalize e : Engine.Mem.naming _ x.request = r
    have one (j : G.H) : Leaves (fun y : J.Answer × J.State => y.1 = .refused ∧ y.2 = st)
        ((if j ∈ x.O then call (R := J.Answers) (.inr (.run j r)) else pure .refused : J.Caller _).serve (host H C a s streams) st) := by
      split_ifs with c
      swap
      · exact ⟨rfl, rfl⟩
      rw [serve_call]
      refine refuses fun q hq => ⟨(0, n), ?_, (h j c).2⟩
      obtain ⟨B, hB⟩ := (h j c).1
      simp only [own, hB, Option.bind_eq_bind, Option.mem_def, Option.bind_eq_some_iff] at hq
      obtain ⟨l, hl, _, -, hq⟩ := hq
      cases hq
      have mem : (J.digest g, (n : ZMod (2 ^ 16))) ∈ r.attempts := by
        rw [← e]
        exact List.mem_map.2 ⟨(0, n), List.mem_map.2 ⟨n, List.mem_range.2 (by simpa [F.attempts.1] using hn), rfl⟩, rfl⟩
      have key : ∀ (t : List G.Tag) (l : List Name), t.mapM (fun y => item [B] (y.1, y.2.val)) = some l → ∀ y ∈ t, (0, y.2.val) ∈ l := by
        intro t
        induction t with
        | nil => exact fun _ _ _ h => nomatch h
        | cons w t ih =>
          intro l hl y hy
          simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
          obtain ⟨z, hz, l', hl', rfl⟩ := hl
          rcases List.mem_cons.1 hy with rfl | hy
          · simp only [item, byDigest, List.findIdx?_singleton, Option.map_eq_map, Option.map_eq_some_iff] at hz
            obtain ⟨b, hb, rfl⟩ := hz
            split_ifs at hb
            cases hb
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih l' hl' y hy)
      have := key _ l hl _ mem
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt small] at this
    exact each_refused _ _ one
  refine leaves_bind all ?_
  rintro ⟨o, st'⟩ ⟨ho, rfl⟩
  have : x.O.Nonempty := card_pos.1 (by have := V.online; have := F.sets.2.2.1; omega)
  rw [if_pos (this.imp fun j hj => ⟨hj, ho j⟩)]
  exact ⟨rfl, rfl⟩

/-- The calls after the first batch. -/
def After (c : J.Calls) : Prop := Running c ∨ match c with
  | .inl (.inl _) | .inr (.closeAttempt ..) | .inr (.draw _) | .inr (.start ..) => True
  | .inr (.join _ b _) | .inr (.round _ b _) | .inr (.verdict _ b _) => b = 1
  | _ => False
theorem only_roundsAt : ∀ left r g o, Only After (x.roundsAt 1 left r g o)
  | 0, _, _, _ => only_map _ (only_toAll _ fun _ => .inr rfl)
  | left + 1, _, _, _ => only_bind (only_call (.inr trivial)) fun _ => only_bind (only_toAll _ fun _ => .inr rfl) fun _ =>
    only_roundsAt left ..
theorem only_again (rid g) : Only After (x.again z rid g) :=
  only_bind (only_toAll _ fun _ => .inr trivial) fun _ => only_map _ (only_bind (only_toAll _ fun _ => .inr trivial) fun _ =>
    only_bind (only_call (.inr trivial)) fun _ => only_bind (only_toAll _ fun _ => .inr trivial) fun _ =>
      only_bind (only_toAll _ fun _ => .inr rfl) fun _ => only_map _ (only_roundsAt ..))
/-- Party `j` has not passed its first batch with the last digest `g`. -/
def Missed (j : G.H) (g : J.E.Dg) (st : J.State) : Prop := ∀ B ∈ (st.party j).books[0]?, ∀ o ∈ B.out, o.digest ≠ g
theorem missed_stays {j g} {c : J.Calls} (hc : After c) (m : Missed j g st) :
    Leaves (fun r => Missed j g r.2) (host H C a s streams c st) := by
  have put {i} {p : J.Party} (hp : ∀ B ∈ p.books[0]?, ∀ o ∈ B.out, B ∈ (st.party i).books[0]?) : Missed j g (st.put i p) := by
    intro B hB o ho
    by_cases e : j = i
    · subst e
      rw [State.put] at hB
      exact m B (hp B (by simpa using hB) o ho) o ho
    · exact m B (by simpa [State.put, update_of_ne e] using hB) o ho
  have wait {i} {k : J.Book → J.Code (J.Answer × J.State)} (hk : ∀ B, (st.party i).mind.joined 1 = some true →
      (st.party i).books[1]? = some B → Leaves (fun r => Missed j g r.2) (k B)) : Leaves (fun r => Missed j g r.2)
        (if (st.party i).mind.joined 1 = some true then (st.party i).books[1]?.elim (pure (.refused, st)) k else pure (.refused, st)) := by
    split_ifs with w
    · cases e : (st.party i).books[1]? with
      | none => exact m
      | some B => exact hk B w e
    · exact m
  have fin {i B} (out) (w : (st.party i).mind.joined 1 = some true) (e : (st.party i).books[1]? = some B) :
      Leaves (fun r => Missed j g r.2) (ends H C a s st i 1 B out) := by
    rw [ends_eq out w e]
    exact put fun B hB _ _ => by simpa using hB
  rcases hc with hc | hc
  · exact leaves_mono (books_stay hc) fun _ e B hB => m B (e j ▸ hB)
  rcases c with (y | y) | c
  · exact leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => m
  · exact hc.elim
  cases c with
  | closeAttempt i y =>
    simp only [host]
    cases item (st.party i).books y
    exacts [m, leaves_mono (leaves_acts (by exact rfl)) fun _ ⟨_, _, e, _⟩ => e ▸ put fun _ hB _ _ => hB]
  | draw i =>
    simp only [host]
    refine leaves_then fun o => ?_
    cases o
    exacts [m, put fun _ hB _ _ => hB]
  | start i name =>
    refine leaves_mono (host_start name).2 ?_
    rintro _ (e | ⟨q, rid, -, e⟩)
    · exact e ▸ m
    · refine e ▸ put fun B hB o ho => ?_
      cases e' : (st.party i).books with
      | nil => simp only [e', List.nil_append, List.getElem?_cons_zero, Option.mem_def, Option.some.injEq] at hB; subst hB; cases ho
      | cons B' l => simpa [e'] using hB
  | join i b y =>
    obtain rfl : b = 1 := hc
    refine wait fun B w e => leaves_then fun o => ?_
    cases o
    exacts [fin none w e, m, m]
  | round i b y =>
    obtain rfl : b = 1 := hc
    refine wait fun B w e => leaves_then fun o => ?_
    cases o
    exacts [fin none w e, m, m]
  | verdict i b y =>
    obtain rfl : b = 1 := hc
    exact wait fun B w e => leaves_then fun _ => leaves_then fun o => fin o w e
  | _ => exact hc.elim
theorem missed_leaves {α : Type} {p : J.Caller α} (hp : Only After p) {j g} (m : Missed j g st) :
    Leaves (fun r => Missed j g r.2) (p.serve (host H C a s streams) st) :=
  only_leaves (I := Missed j g) (fun _ _ hc m => missed_stays hc m) hp m
/-- With one input in the books, a first batch that did not pass has a party that missed it. -/
theorem missed_of (usable : ∀ j, (st.party j).books.length ≤ 1) {g} (no : ¬ Passed x g st) :
    ∃ j ∈ J.preparers x.y, Missed j g st := by
  by_contra c
  refine no fun j hj => ?_
  obtain ⟨B, hB, o, ho, e⟩ : ∃ B ∈ (st.party j).books[0]?, ∃ o ∈ B.out, o.digest = g := by
    by_contra d
    exact c ⟨j, hj, fun B hB o ho e => d ⟨B, hB, o, ho, e⟩⟩
  have := usable j
  rcases e' : (st.party j).books with _ | ⟨B', _ | _⟩ <;> rw [e'] at hB this
  · cases hB
  · cases hB; exact ⟨B, rfl, o, ho, e⟩
  · simp at this
theorem attempts_congr {st' : J.State} (e : ∀ j, (st'.party j).books = (st.party j).books) : st'.attempts C = st.attempts C := by
  simp only [State.attempts, e]
theorem attempts_two {l e rid g} (X : x.Fits C 1) (Z : z.Fits x l e) (t : Two x z rid g st) : st.attempts C ≤ 2 := by
  obtain ⟨name, name', order, order', all⟩ := t
  obtain ⟨u, -, att, -⟩ := Z.attempts
  unfold State.attempts
  refine (sum_le_sum_of_subset (t := {name, name'}) fun y hy => ?_).trans ((sum_le_card_nsmul _ _ 1 fun y hy => ?_).trans ?_)
  · simp only [mem_biUnion, List.mem_toFinset, List.mem_map] at hy
    obtain ⟨j, -, B, hB, rfl⟩ := hy
    by_cases c : j ∈ J.preparers x.y
    · obtain ⟨B₀, l, e, -, ex, -, -, -, later⟩ := (all j).2 c
      rcases List.mem_cons.1 (e ▸ hB) with rfl | hB
      exacts [by simp [ex], by simp [(later B hB).1]]
    · rw [(all j).1 c] at hB; cases hB
  · rcases mem_insert.1 hy with rfl | hy
    · rw [order, Option.elim_some]; split_ifs <;> simp [X.attempts.1]
    · rw [mem_singleton.1 hy, order', Option.elim_some]; split_ifs <;> simp [(Z.order rid).1, att]
  · simpa using card_le_two
end One

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {C : Finset G.H}
  {a : Rho × Mat} {s : Pair} {hid : G.Streams} {k' : ℕ}
/-- A mark is set. -/
def Mark (u : Left J h a) : Prop := u.2.2.2.clash ∨ u.2.2.2.missed
theorem mark_of {cap} {u : Left J h a} (b : Bad C cap u) (le : u.1.attempts C ≤ cap) : Mark u :=
  b.elim .inl fun b => b.elim .inr fun b => absurd le b.not_ge
theorem mark_stays (stays : Stays) (S : Set J C a k') {α : Type} (p : (J a.2).Caller α) {u : Left J h a} (m : Mark u) :
    ∀ r ∈ (lawWith (left J h H C a s hid) p u).support, Mark r.2 := fun r hr =>
  mark_of (lawWith_inv (stays Γ G J h H (fun _ => a.2) C (r.2.1.attempts C) a s hid k' S) p (m.imp id .inl) r hr) le_rfl
end ExactSeeds.Joined.Proof.Carry
