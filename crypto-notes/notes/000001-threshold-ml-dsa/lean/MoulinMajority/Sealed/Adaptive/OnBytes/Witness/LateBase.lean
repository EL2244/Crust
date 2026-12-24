import MoulinMajority.Sealed.Adaptive.OnBytes.WitnessLate
import MoulinMajority.Sealed.Adaptive.OnBytes.Witness.Seals
import MoulinMajority.Sealed.Adaptive.OnBytes.Witness.Acting
/-! # Steps and falls of several machines, and the opening of recorded words -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Witness
open Classical Finset Common Common.Threshold Common.Hop
open Function hiding eval
open MoulinMajority.Adaptive.Sessions
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {N : Setting G V} {o : Tables G}

theorem mem_then {p : Net N α} {k : α → Net N β} {g r} : r ∈ outcomes o (p >>= k) g ↔ ∃ y ∈ outcomes o p g, r ∈ outcomes o (k y.1) y.2 := by
  rw [outcomes, serve_seq, fixed_bind, PMF.mem_support_bind_iff]; rfl
theorem mem_done {a : α} {g r} : r ∈ outcomes o (pure a : Net N α) g ↔ r = (a, g) := PMF.mem_support_pure_iff ..
theorem mem_hears {g : Config (onBytes N)} {j} {b : Bid} {r} : r ∈ outcomes o (hears N j (.inr b)) g ↔
    r = if g.log.Corrupt j then (none, g) else (some (stepOf N o j (g.state j) (.inr b)).1, stepped o g j 0 (.inr b)) := by
  have : r ∈ outcomes o (hears N j (.inr b)) g ↔ r ∈ (fixed o ((modelOnBytes N).answer (.step j 0 (.inr b)) g >>= fun y => pure (y.1.map (·.1), y.2))).support := Iff.rfl
  rw [this, fixed_bind, fixed_step, PMF.pure_bind]
  by_cases c : g.log.Corrupt j
  · rw [if_neg fun u => u.1 c, if_pos c]; exact PMF.mem_support_pure_iff ..
  · rw [if_pos ⟨c, nofun⟩, if_neg c]; exact PMF.mem_support_pure_iff ..
theorem mem_fall {g : Config (onBytes N)} {j r} : r ∈ outcomes o (fall N j) g ↔
    r = if g.log.Corrupt j then (none, g) else (some (g.state j), { g with log := g.log.add (.corrupt j) }) := by
  have : r ∈ outcomes o (fall N j) g ↔ r ∈ (fixed o ((modelOnBytes N).answer (.corrupt j) g >>= fun y => pure (y.1, y.2))).support := Iff.rfl
  rw [this]
  by_cases c : g.log.Corrupt j
  · rw [Model.answer, if_neg fun u => u.2 c, if_pos c]; exact PMF.mem_support_pure_iff ..
  · rw [answer_fall c, if_neg c]; exact PMF.mem_support_pure_iff ..
/-- From g to g', each standing machine of S has taken its bid, and no other machine has moved. -/
structure Took (o : Tables G) (S : Party G → Prop) (b : Party G → Bid) (g g' : Config (onBytes N)) : Prop where
  bad : ∀ j, g'.log.Corrupt j ↔ g.log.Corrupt j
  state : ∀ j, g'.state j = if S j ∧ ¬ g.log.Corrupt j then (stepOf N o j (g.state j) (.inr (b j))).2 else g.state j
  steps : ∀ j, stepsOf g' j = if S j ∧ ¬ g.log.Corrupt j then (.inr (b j), (stepOf N o j (g.state j) (.inr (b j))).1) :: stepsOf g j else stepsOf g j
theorem hears_each (E : Finset (Party G)) (b : Party G → Bid) {m : ℕ} (e : Fin m → Party G) (inj : Injective e) (g : Config (onBytes N)) :
    ∀ r ∈ outcomes o (each m fun k => if e k ∈ E then hears N (e k) (.inr (b (e k))) else pure none) g,
      (∀ k, r.1 k = if e k ∈ E ∧ ¬ g.log.Corrupt (e k) then some (stepOf N o (e k) (g.state (e k)) (.inr (b (e k)))).1 else none) ∧
      Took o (fun j => j ∈ E ∧ ∃ k, e k = j) b g r.2 := by
  induction m generalizing g with
  | zero => intro r m; cases mem_done.1 m; exact ⟨nofun, fun _ => Iff.rfl, fun _ => by simp, fun _ => by simp⟩
  | succ m ih =>
    intro r mr
    have ne (k : Fin m) : e k.succ ≠ e 0 := fun u => Fin.succ_ne_zero k (inj u)
    rw [each_succ] at mr
    obtain ⟨y, my, mr⟩ := mem_then.1 mr
    obtain ⟨v, mv, mr⟩ := mem_then.1 mr
    cases mem_done.1 mr
    obtain ⟨a, h⟩ := ih (fun k => e k.succ) (fun _ _ u => Fin.succ_injective _ (inj u)) y.2 v mv
    have first : y.1 = (if e 0 ∈ E ∧ ¬ g.log.Corrupt (e 0) then some (stepOf N o (e 0) (g.state (e 0)) (.inr (b (e 0)))).1 else none) ∧
        Took o (fun j => j ∈ E ∧ e 0 = j) b g y.2 := by
      by_cases c : e 0 ∈ E ∧ ¬ g.log.Corrupt (e 0)
      · rw [if_pos c.1, mem_hears, if_neg c.2] at my
        subst my
        refine ⟨(if_pos c).symm, fun j => by simp [stepped, Log.Corrupt, Log.add], fun j => ?_, fun j => ?_⟩ <;> by_cases u : e 0 = j
        · subst u; rw [if_pos ⟨⟨c.1, rfl⟩, c.2⟩]; exact update_self ..
        · rw [if_neg fun w => u w.1.2]; exact update_of_ne (Ne.symm u) ..
        · subst u; rw [if_pos ⟨⟨c.1, rfl⟩, c.2⟩]; simp [stepsOf, stepped, Log.add]
        · rw [if_neg fun w => u w.1.2]; simp [stepsOf, stepped, Log.add, u]
      · have : y = (none, g) := by
          split_ifs at my with u
          · rwa [mem_hears, if_pos (not_not.1 fun w => c ⟨u, w⟩)] at my
          · exact mem_done.1 my
        subst this
        have no (j) : ¬ ((j ∈ E ∧ e 0 = j) ∧ ¬ g.log.Corrupt j) := by rintro ⟨⟨u, rfl⟩, w⟩; exact c ⟨u, w⟩
        exact ⟨(if_neg c).symm, fun _ => Iff.rfl, fun j => (if_neg (no j)).symm, fun j => (if_neg (no j)).symm⟩
    obtain ⟨a₀, h₀⟩ := first
    have off {j} (u : e 0 ≠ j) : y.2.state j = g.state j ∧ stepsOf y.2 j = stepsOf g j := ⟨(h₀.state j).trans (if_neg fun w => u w.1.2), (h₀.steps j).trans (if_neg fun w => u w.1.2)⟩
    refine ⟨Fin.cases a₀ fun k => (a k).trans (by rw [h₀.bad, (off (ne k).symm).1]), fun j => (h.bad j).trans (h₀.bad j), fun j => ?_, fun j => ?_⟩ <;> by_cases u : e 0 = j
    · subst u; rw [h.state, if_neg fun w => let ⟨k, q⟩ := w.1.2; ne k q, h₀.state]; simp
    · rw [h.state, h₀.bad, (off u).1]; simp [Fin.exists_fin_succ, u]
    · subst u; rw [h.steps, if_neg fun w => let ⟨k, q⟩ := w.1.2; ne k q, h₀.steps]; simp
    · rw [h.steps, h₀.bad, (off u).1, (off u).2]; simp [Fin.exists_fin_succ, u]

/-! ## Opening -/
theorem noDraw_opening (l v s) (i : Party G) (last w shown) : NoDraw (opening l v s i last w shown) :=
  noDraw_bind (noDraw_mapM (fun j => by cases shown j; exacts [trivial, fun _ => trivial]) _) fun _ => by exact fun _ => trivial
theorem opens_of {st : Party G → Store G} (keys : ∀ i j, (st i).2.1 j = (st j).2.1 i) {l v} {s E : Finset (Party G)} {last : Bool} {ms w : Party G → Bytes} {shown}
    (hs : s ⊆ G.members N.home) (hE : E ⊆ s) (said : ∀ j ∈ E, fixed o (sealing N j (st j) l v s last (ms j)) = .pure (.octets (w j)))
    (told : ∀ j ∈ s, shown j = if j ∈ E then none else some (st j)) {i} (hi : i ∈ E) : eval o (opening l v s i last w shown) = List.replicate 48 0 ++ ms i := by
  have word (j) (u : j ∈ E) := Word.octets.inj (pure_same ((fixed_sealing (hs (hE u)) hs ..).symm.trans (said j u)))
  have tags : ((others s i).map fun j => eval o ((shown j).elim (pure (block 48 (w j) ((others s j).idxOf i)))
      fun st => markIn (st.2.1 i) l j i v : Octets G Mark)) = (others s i).map fun j => eval o (markIn ((st i).2.1 j) l j i v) :=
    List.map_congr_left fun j u => by
      rw [told j (mem_others.1 u).2]
      split_ifs with c
      swap; · rw [Option.elim_some, keys j i]
      have mi : i ∈ others s j := mem_others.2 ⟨(mem_others.1 u).1.symm, hE hi⟩
      rw [Option.elim_none, eval_pure, ← word j c, List.append_assoc,
        block_at _ _ (by rw [List.length_map]; exact List.idxOf_lt_length_of_mem mi), List.getElem_map, List.getElem_idxOf, keys j i]
  rw [opening, eval_bind, eval_mapM, tags, ← word i hi, List.drop_left' (by
    rw [List.length_append, length_blocks, length_blocks]; cases last <;> simp; ring)]
  exact under_under ..
theorem fixed_unsealed (t rid y shown) : fixed o (unsealed t rid y shown) =
    .pure fun i => eval o (opening .failed rid t.parties i true (fun j => (y j).elim [] (said ·.1)) shown) :=
  (fixed_eval o (noDraw_each fun _ => noDraw_opening ..)).trans (congrArg _ (eval_each ..))

/-! ## A feed -/
variable (N o) in
/-- What the process a of machine i does with the bytes y. -/
def took (i : Party G) (st : Store G) (armed : List (Request (types G V))) (a : Proc G) (y : Feed) : Option (Word G × Proc G) :=
  eval (asks N o i st) (a.take i N.form st.1 armed (eval (asks N o i st) (a.reads i N.form st.1 y)))
theorem feed_eq {i} {s : Store G × Desk G V} {p a} (ha : s.2.procs p = some a) (y) : stepOf N o i s (.inr (.feed p y)) = (took N o i s.1 s.2.armed a y).elim ((.nothing, none), s) fun z =>
    ((printed i N.form (faceOf z.2.memory y.slot) z.1, if z.2.depth = 0 then none else some (z.2.t, z.2.rid, a.age)), s.1,
      { s.2 with procs := update s.2.procs p (some { z.2 with age := if z.2.depth = 0 then 0 else a.age + 1 }) }) := by
  rw [stepOf_eq, show eval o (ordered N s.1.1 (.inr (.feed p y))) = .inr (.feed p y) from rfl, took]
  simp only [Desk.step, Desk.give, ha, Option.elim_some, eval_bind]
  generalize eval _ (a.take ..) = z
  rcases z with _ | ⟨u, b⟩
  · rfl
  · simp only [eval_pure, Desk.face, update_self, Option.elim_some]
/-- The machines of E take End and say bytes under one task and identifier. These open under the pair keys of the other parties. -/
theorem ended_opens {g : Config (onBytes N)} (keys : ∀ i j, (g.state i).1.2.1 j = (g.state j).1.2.1 i) {E p} {t : Task G} {rid} (hE : E ⊆ t.parties) (ht : t.parties ⊆ G.members N.home)
    {y} (my : y ∈ outcomes o (ending N E p) g) (words : ∀ j ∈ E, ∃ m n, y.1 j = some (.octets m, some (t, rid, n))) {shown}
    (told : ∀ j ∈ t.parties, shown j = if j ∈ E then none else some (g.state j).1) {i} (hi : i ∈ E) :
    Discloses N o i (g.state i) (p i) (eval o (opening .failed rid t.parties i true (fun j => (y.1 j).elim [] (said ·.1)) shown)) := by
  have one (j) (u : j ∈ E) : ∃ d, (∃ a ∈ (g.state j).2.procs (p j), fixed o ((disclosed a j).via (answer N j (g.state j).1)) = .pure d) ∧
      fixed o (sealing N j (g.state j).1 .failed rid t.parties true d) = .pure (.octets ((y.1 j).elim [] (said ·.1))) := by
    obtain ⟨m, n, e⟩ := words j u
    have a := (hears_each E (fun j => .feed (p j) .stop) id injective_id g y my).1 j
    rw [e] at a ⊢
    split_ifs at a
    have a : (stepOf N o j (g.state j) (.inr (.feed (p j) .stop))).1 = _ := (Option.some.inj a).symm
    obtain ⟨b, hb⟩ : ∃ b, (g.state j).2.procs (p j) = some b := by
      by_contra c
      have c : (g.state j).2.procs (p j) = none := Option.eq_none_iff_forall_ne_some.2 fun b v => c ⟨b, v⟩
      rw [stepOf_eq, show eval o (ordered N (g.state j).1.1 (.inr (.feed (p j) .stop))) = .inr (.feed (p j) .stop) from rfl] at a
      simp only [Desk.step, Desk.give, c, Option.elim_none, eval_bind] at a
      cases a
    have sl := stop_seals hb ((fixed_machine ..).trans (congrArg PMF.pure (Prod.ext a rfl)))
    have same : b.t = t ∧ b.rid = rid := by
      rw [feed_eq hb, took, Proc.reads, eval_pure] at a
      split_ifs at a <;> rw [Proc.take] at a <;> split_ifs at a <;> try cases a
      rw [Proc.stop, if_neg (by simp_all), eval_bind, eval_bind, eval_bind] at a
      have a := congrArg (·.2) a
      dsimp only [Proc.drop, eval_pure, Option.elim_some] at a
      split_ifs at a
      cases a; exact ⟨rfl, rfl⟩
    have still : MoulinMajority.Sessions.Still (disclosed b j) := (still_want _).bind fun _ => .bind (still_mapM (fun _ => by exact still_want (.runKey ..)) _) fun _ => .ret _
    have fx := fixed_eval o (still.via (still_answer (N := N) j (g.state j).1)).1
    rw [fixed_bind, fx, PMF.pure_bind, same.1, same.2] at sl
    exact ⟨_, ⟨b, hb, fx⟩, sl⟩
  choose! d hd sl using one
  obtain ⟨a, ha, hd⟩ := hd i hi
  exact ⟨a, ha, d i, hd, opens_of (st := fun j => (g.state j).1) keys ht hE sl told hi⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Witness
