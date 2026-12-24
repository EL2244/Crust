import MoulinHelped.Adaptive.Counted.Proof.LawCommit
/-! # Notes against the book: the moves -/
noncomputable section
namespace MoulinHelped.Adaptive.Stored
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open Moulin.Engine (nth)
variable {G : Setup} {α : Type} {T : List (SessionId G × Table G)} {C : List (SessionId G × (Party G → OutputShares))} {n : Notes G} {b : Book G}
  {F : Finset (Party G)} {w : World G} {a a' : PrepRun G} {I : SessionId G} {l : List (Party G × Task G)} {c : ℕ} {S : Side G}

theorem Stays.set (h : Stays S l w n b) (e : w.runs[c]? = some a) (p : a'.party = a.party) (t : a'.transcript.task = a.transcript.task) (tags) :
    Stays S l { w with runs := w.runs.set c a', tags := tags } n b := by
  obtain ⟨x, rfl⟩ := List.getElem?_eq_some_iff.1 e
  refine ⟨h.1, Eq.trans ?_ h.2.1, h.2.2⟩
  rw [List.map_set, p, t]
  exact (congrArg _ (List.getElem_map _ (h := by simpa using x)).symm).trans (List.set_getElem_self _)
theorem Mirrors.from {P P₀ : Notes G → Book G → Prop} {p : Sims G α} {q P'} (h : Mirrors P₀ p q P') (u : ∀ n b, P n b → P₀ n b) : Mirrors P p q P' :=
  fun n b e => h n b (u n b e)
theorem mirrors_run (e : w.runs[c]? = some a) (p : a'.party = a.party) (t : a'.transcript.task = a.transcript.task)
    (u : a'.transcript.sid = some I) (m : I ∈ names w.tables) (k) (s : State G) : letI := Bad.of F
    Mirrors (Stays S l w) (w.settle (Sim.modeAt F F) c a' k s) (w.settle (around I) c a' k s) fun r => Stays S l r.1.2 := by
  cases k with
  | send x k => exact .pure fun _ _ h => h.set e (a' := (a'.send x _ k w.tags).1) p t _
  | done κ =>
    let y : PrepRun G := { a' with result := κ }
    exact (mirrors_commit (w := { w with runs := w.runs.set c y }) (a := y) u m s).from fun _ _ h => Stays.set h e (a' := y) p t _
  | fail => exact .pure fun _ _ h => h.set e p t _
  | ask x k => exact x.elim
theorem Fits.fresh (h : Fits S T C n b) (m : I ∉ names T) (ω : Coins G) :
    Fits S ((I, ω.T) :: T) C { n with coins := n.coins ++ [ω] } { b with coins := (I, { ω with T := 0 }) :: b.coins } := by
  have e : names ((I, ω.T) :: T) = names T ++ [I] := by simp [names]
  have len : (names T).length = n.coins.length := by simp [names, h.count]
  have new : I ∉ C.map (·.1) := fun q => by
    obtain ⟨no, p⟩ := List.mem_iff_getElem?.1 q
    rw [List.getElem?_map, Option.map_eq_some_iff] at p
    obtain ⟨J, p, rfl⟩ := p
    exact m (List.mem_of_getElem? (h.moved no J _ p (List.getElem?_eq_getElem (h.passed ▸ (List.getElem?_eq_some_iff.1 p).1))).1)
  refine ⟨e ▸ (List.nodup_append_comm.1 (List.nodup_cons.2 ⟨m, h.nodup⟩)), by simp [h.count], fun k J x => ?_, h.marks, h.passed, fun no J y p q => ?_,
    h.once, h.clean, h.masks, h.sums, h.sent, h.extra⟩
  · rw [e] at x
    rcases lt_or_ge k (names T).length with q | q
    · rw [List.getElem?_append_left q] at x
      obtain ⟨v, π, p₁, p₂, p₃⟩ := h.coins k J x
      have : (J == I) = false := beq_false_of_ne fun z => m (z ▸ List.mem_of_getElem? x)
      exact ⟨v, π, by rwa [List.lookup_cons, this], by rwa [List.lookup_cons, this], (List.getElem?_append_left (len ▸ q)).trans p₃⟩
    · obtain ⟨p, rfl⟩ := List.getElem?_eq_some_iff.1 ((List.getElem?_append_right q).symm.trans x)
      obtain rfl : k = n.coins.length := by simp only [List.length_singleton] at p; omega
      refine ⟨{ ω with T := 0 }, ω.T, by simp, by simp, List.getElem?_concat_length.trans ?_⟩
      simp only [List.getElem_singleton, List.idxOf_of_notMem new, List.length_map, h.clean _ le_rfl]
      rfl
  · obtain ⟨x, y⟩ := h.moved no J y p q
    exact ⟨e ▸ (List.getElem?_append_left (List.getElem?_eq_some_iff.1 x).1).trans x, y⟩
theorem mirrors_dither (e : a.transcript.sid = some I) (m : I ∈ names w.tables) (s : State G) : letI := Bad.of F
    Mirrors (Stays S l w) ((Sim.modeAt F F).dither w a s) ((around I).dither w a s) fun _ => Stays S l w := fun n b h => by
  obtain ⟨k, ω, π, r, x, y, u, v⟩ := h.1.drawn e m
  simp only [Sim.modeAt, around, dithers, x, u, v, Option.bind_some, Option.elim_some, serve_map, serve_call, Book.answer, map_pure]
  exact .ret ⟨rfl, h⟩
theorem mirrors_reply (r : Broadcast G) (p : Private G) (s : State G) : letI := Bad.of F
    Mirrors (Stays S l w) (Adaptive.answer Task.plan (Sim.modeAt F F) (.reply c r p) w s)
      (Adaptive.answer Task.plan (around (session w (.reply c r p))) (.reply c r p) w s) fun y => Stays S l y.1.2 := by
  let _ := Bad.of F
  simp only [Adaptive.answer, session]
  rcases e : w.runs[c]? with _ | a
  · exact .pure fun _ _ => id
  dsimp only
  rcases a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with _ | y
  · exact .pure fun _ _ => id
  obtain ⟨I, u⟩ : ∃ I, Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩ = some I := Option.isSome_iff_exists.1 (by simp [Transcript.sid])
  simp only [Option.bind_some, u, Option.getD_some]
  generalize (if a.transcript.past.length = 0 ∧ ¬ (r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length) then .inl .quiet else y) = y
  rcases y with y | k
  · exact .pure fun _ _ h => h.set e (a' := { a with wait := none }) rfl rfl _
  let b : PrepRun G := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none }
  have go (w : World G) (e : w.runs[c]? = some a) (m : I ∈ names w.tables) (o : Private G) (q : Prop) [Decidable q] (s) :
      let f {m : Type → Type 1} [Monad m] (μ : Mode G m) := if q then μ.dither w b >>= fun v => w.settle μ c { b with own := (o, v) } k
        else pure a.own.2 >>= fun v => w.settle μ c { b with own := (o, v) } k
      Mirrors (Stays S l w) (f (Sim.modeAt F F) s) (f (around I) s) fun y => Stays S l y.1.2 := by
    dsimp only
    split_ifs
    · exact .seq (mirrors_dither (a := b) u m s) fun v => mirrors_run (a' := { b with own := (o, v.1) }) e rfl rfl u m k _
    · exact mirrors_run (a' := { b with own := (o, _) }) e rfl rfl u m k _
  by_cases m : (w.tables.lookup I).isSome
  · simp only [m, if_true]
    exact go w e (mem_names.2 m) _ _ s
  · simp only [m, Bool.false_eq_true, if_false, bind_map_left]
    refine .seq (P' := fun r => Stays S l { w with tables := (I, r.1) :: w.tables }) (fun n b h => ?_)
      fun r => go { w with tables := (I, r.1) :: w.tables } e (by simp [names]) _ _ _
    simp only [Sim.modeAt, around, serve_map, serve_call, Book.answer, Functor.map_map]
    exact .maps _ fun ω => ⟨rfl, h.1.fresh (mt mem_names.1 m) ω, h.2⟩
/-- The list of runs after an answer. A run has begun if its party answers the start with a message. -/
def grown (l : List (Party G × Task G)) : (x : Act G) → x.Reply → List (Party G × Task G)
  | .move (.start j t), .sent _ => l ++ [(j, t)] | _, _ => l
theorem mirrors_begin (j : Party G) (t : Task G) (s : State G) : letI := Bad.of F
    Mirrors (Stays S l w) (begin (Sim.modeAt F F) j t w s) (begin (around I) j t w s) fun y => Stays S (grown l (.move (.start j t)) y.1.1) y.1.2 := by
  let _ := Bad.of F
  unfold begin
  refine .seq (P' := fun r n b => Stays S l w n b) (.pure fun _ _ => id) fun r => ?_
  split_ifs with q
  · exact .pure fun _ _ h => ⟨h.1, by simp [← h.2.1, Run.send, grown], List.forall_mem_append.2 ⟨h.2.2, List.forall_mem_singleton.2 q.1⟩⟩
  · exact .pure fun _ _ => id
theorem mirrors_move (z : Stand G) (x : Move G) (long : ¬ Rounded x) : letI := Bad.of z.fallen
    Mirrors (Stays S l z.w) (z.move (Sim.hooksAt z.fallen) (Sim.modeAt z.fallen z.fallen) (Sim.roundsAt z.fallen z.fallen) x)
      (z.move hooks (around (session z.w x)) noRounds x) fun r => Stays S (grown l (.move x) r.1) r.2.w := by
  let _ := Bad.of z.fallen
  have online (x : OnlineMove G) (long : ¬ Rounded (.online x)) (I) : Mirrors (Stays S l z.w)
      (host (Sim.modeAt z.fallen z.fallen) (.online x) (z.w, z.s)) (host (around I) (.online x) (z.w, z.s)) fun r => Stays S l r.2.1 :=
    .map _ (.over _ ((mirrors_online z.fallen x long z.s).stays (w' := fun _ => z.w) fun _ => rfl))
  rcases x with ⟨j, t⟩ | ⟨c, r, p⟩ | c | _ | (y | ⟨c, r, p⟩ | ⟨c, ts, msg⟩ | _ | _ | _ | _)
  · exact .map _ (mirrors_begin j t z.s)
  · exact .map _ (.map _ (mirrors_reply r (z.names c p) z.s))
  · refine .map _ (.map _ ?_)
    simp only [Adaptive.answer]
    split
    · next a e => exact .pure fun _ _ h => Stays.set h e (a' := { a with wait := none }) rfl rfl _
    · exact .pure fun _ _ => id
  · exact .pure fun _ _ => id
  · exact .map _ (online _ long _)
  · exact .map _ (online _ long _)
  · exact .map _ ((mirrors_open z.fallen c ts msg z.s).stays (w' := fun _ => z.w) fun _ => rfl)
  · exact .map _ (online _ long _)
  · exact (long trivial).elim
  · exact (long trivial).elim
  · exact .map _ (online _ long _)
end MoulinHelped.Adaptive.Stored
