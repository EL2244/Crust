import Graupel.Moves.Witness.Claims
/-! # Two moves from one committee, and a move under an entered key -/
noncomputable section
namespace Graupel.Reshare.Moves.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_bind)
open Graupel.Adaptive.After.Control (passes Keyed)
open Graupel.Reshare.AfterKeygen (title)
open Graupel.Reshare.Control (In Matched sure_rings)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {α : Type} {g : (z : Query kem.CT) → z.Ans} {w : Conf F}
attribute [local irreducible] rings Tamper.Short Verdict chance varied ends passes

/-- The old committee still holds its sharing after a move. -/
theorem Ended.still {s : Scene (under F g)} {C D z key name} (e : Ended g s D w z) (r : s.Ready) (h : Holder s.y C key s.q.old name s.m) :
    Holder s.y (C ∪ univ.filter (·.1 = s.q.new)) key s.q.old name (now z w) := by
  have same (i) (o : i ∉ C ∪ univ.filter (·.1 = s.q.new)) : (now z w i).1.seat = (s.m i).1.seat ∧ (now z w i).1.table = (s.m i).1.table ∧
      (now z w i).1.held = (s.m i).1.held ∧ (now z w i).2.dk = (s.m i).2.dk ∧ (now z w i).2.held = (s.m i).2.held := by
    by_cases u : ∃ b, In s.q b ∧ i = s.q.seat b
    swap; · exact e.rest i (fun b v a => u ⟨b, v, a⟩) ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨b, v | v, rfl⟩ := u
    · obtain ⟨ρ, a, k⟩ := (e.old b v).1
      exact a ▸ ⟨rfl, rfl, rfl, k.1, k.2.2⟩
    · exact (o (mem_union_right _ (mem_filter.2 ⟨mem_univ _, if_neg v.1.not_gt⟩))).elim
  have out {i} (o : i ∉ C ∪ univ.filter (·.1 = s.q.new)) : i ∉ C := fun m => o (mem_union_left _ m)
  obtain ⟨f, low, zero, held⟩ := h.shares
  refine ⟨fun i o => ?_, ⟨f, low, zero, fun i v o => (same _ o).2.2.1.trans (held i v (out o))⟩,
    fun i j v v' o o' ne => by rw [(same _ o).2.2.2.2, (same _ o').2.2.2.2]; exact h.pairs i j v v' (out o) (out o') ne,
    fun i o lt => (same i o).2.2.1.trans (h.later i (out o) lt)⟩
  obtain ⟨a, b, -, c, -⟩ := same i o
  exact ⟨a.trans (h.placed i (out o)).1, b.trans (h.placed i (out o)).2.1, c ▸ (h.placed i (out o)).2.2⟩
theorem branches : Branches := fun E L _ F _ c d _ x x' msg sized opened aligned miss path path' ne few => by
  intro p
  let A := fallen ∅ [x, x']
  have run {g k κ a w} (m : Matched k) (short : Short (d.moved κ)) (at' : Changed ∅ d k κ a w) : Plays g (p ((d.moved κ).table, k.1)) w fun u =>
      Fit u.2.log ∧ (∀ i n q, ¬ u.2.log.Started i n (.sign q)) ∧ ∀ l f, let s : Play F := ⟨true, true, d.moved κ, d.handle, u.2, l, f⟩
        Keeps A x.new u.1 s ∧ Keeps A x'.new u.1 s := by
    have key : Opening (d.moved κ).table (ringElement κ.ok) := opening_key E short
    have all : ∅ ∪ univ.sup x.falls ∪ univ.sup x'.falls = A := by simp [A, fallen]
    have first := at'.between (A := A) sized m aligned
    refine (plays_leg first sized key path (by omega) (all ▸ subset_union_left) (few 0 (.inl rfl))).bind fun r ⟨h, _, u, e⟩ => ?_
    have still := e.still (first.holder.ready sized key path.1 path.2.1 path.2.2.1 path.2.2.2.1).1 first.holder
    have ready u := (still.ready (F := under F g) (u := u) (run := runTo x'.new) sized key path'.1 path'.2.1 (fun j _ => by simpa using path.1.2.2.ne)
      fun i => by simpa using ne.symm).1
    refine Plays.map (Sure.mono (plays_moving h.stand (by omega) (ready 0) (fun _ _ => notMem_empty _) ?_) ?_)
    · rintro _ _ ⟨q, -, e, -, v⟩
      rw [← show x'.new = q.new from Fin.ext (Nat.add_right_cancel e)] at v
      exact v.elim path'.1.2.2.ne' ne
    rintro ⟨⟨_, z⟩, w'⟩ ⟨st, grow, u, -, e⟩
    rw [all] at st e
    obtain ⟨j, v, good⟩ : ∃ j ∈ x'.signers, (0, j) ∉ A := by
      by_contra! all
      exact ((few 0 (.inl rfl)).trans_le path'.1.2.1).not_ge (card_le_card fun j m => mem_filter.2 ⟨mem_univ _, all j m⟩)
    obtain ⟨covered, holds⟩ := e.holds (ready u) st v good (.dealt j)
    have held := e.holder (ready u) still.placed fun i o lt => still.later i o (path'.1.2.2.trans lt)
    have same := still.opens path'.1.2.1 fun i v => ⟨path'.1.1 i v, by simpa using path.1.2.2.ne⟩
    have told (i n c) (s : w'.log.Started i n c) : Told ((d.moved κ).table, k.1) (Visits [x, x']) (Fin.last _) i n c := by
      rcases st.started i n c s with ⟨q, a, b, -, v⟩ | ⟨-, rfl, rfl⟩
      exacts [⟨q, a, b, Fin.le_last _, v.imp_right fun v => ⟨x, .head _, v⟩⟩, ⟨_, rfl, rfl, Fin.le_last _, .inr ⟨x', .tail _ (.head _), rfl⟩⟩]
    refine ⟨fit_of st.corrupt (fun _ => visited (.inl rfl) fun i n _ _ _ s => ⟨i, n, told _ _ _ s⟩) few,
      fun _ _ _ s => (told_late (told _ _ _ s)).2 _ rfl, fun _ _ => ⟨⟨covered_mono (st.pub.trans h.stand.pub.symm) grow.1 (h.covered _ (.inr rfl)),
        fun i v o => holds_mono grow.1 (h.holds i v o), fun P many inside => Eq.trans (sum_congr rfl fun i _ => ?_)
          (h.holder.opens many fun i v => ⟨inside i v, notMem_empty _⟩)⟩, covered, holds, fun P many inside =>
          (held.opens many fun i v => ⟨inside i v, by simpa using ne.symm⟩).trans same⟩⟩
    refine congrArg (fun m : Machine _ L _ => lagrange P i • shareOf m.1) (e.rest _ fun b _ a => ?_)
    have := congrArg (·.1) a
    simp only [Request.seat] at this
    split_ifs at this
    exacts [path.1.2.2.ne' this, ne this]
  exact ⟨ends_sure ∅ c d _ (fun _ => sure_rings opened) _ fun _ _ _ _ _ m _ short at' => Sure.mono (run m short at') fun _ u => u.2.2,
    always_won (fun _ => sure_rings opened) miss fun _ _ _ _ _ m key short at' => (run m short at').bind fun _ u =>
      Sure.mono (plays_forger rfl ⟨_, key.opens⟩) fun _ ⟨_, e, v⟩ => ⟨e ▸ u.1, e ▸ fresh_of u.1 fun _ _ _ _ _ _ s => (u.2.1 _ _ _ s).elim, v⟩⟩
/-- The same state with other public values in the log, which no answer reads. -/
def renamed (y : Given L kem) (w : Conf F) : Conf F := { w with log := ⟨y, w.log.events⟩ }
theorem plays_renamed {y} {p : Player F α} {P} (h : Plays g p (renamed y w) P) : Plays g p w fun r => P (r.1, renamed y r.2) := by
  have step (x) (w : Conf F) : (model F).answer x (renamed y w) = (fun r => (r.1, renamed y r.2)) <$> (model F).answer x w := by
    rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
    · rfl
    · erw [Model.answer.eq_2, Model.answer.eq_2]
      by_cases ok : Steps F w.log i run x
      · erw [if_pos ok, if_pos ok]
        exact Eq.symm ((Tamper.mb ..).trans (bind_congr fun _ => Tamper.mb ..))
      · erw [if_neg ok, if_neg ok]; rfl
    · rw [answer_fall, answer_fall]
      by_cases c : w.log.Corrupt i
      · erw [if_pos c, if_pos c]; rfl
      · erw [if_neg c, if_neg c]; rfl
    · erw [Model.answer.eq_4, Model.answer.eq_4]
      by_cases ok : ∀ i ∈ c, w.log.Corrupt i
      · erw [if_pos ok, if_pos ok]; rfl
      · erw [if_neg ok, if_neg ok]; rfl
  unfold Plays at h
  rw [← serve_abs (renamed y) (fun x s => (step x s).symm)] at h
  exact Graupel.Control.sure_map.1 h
theorem plays_pub {p : Player F α} : Plays g p w fun r => r.2.log.pub = w.log.pub := by
  refine sure_of_leaves (Leaves.serve (B := fun v : Conf F => v.log.pub = w.log.pub) _ (fun x v u => ?_) p _ rfl)
  rcases x with z | _ | _ | _
  · exact fun _ => u
  all_goals rw [Model.answer]; split_ifs
  any_goals exact u
  exact skip fun _ => skip fun _ => u
theorem entered : Entered := fun E L kem F _ c d _ x i sized opened aligned path few =>
  ends_sure ∅ c d _ (fun _ => sure_rings opened) _ fun g k κ a w m _ short at' => by
    let s : Seat L := (x.new, i)
    let A := insert s (fallen ∅ [x])
    have first := at'.between (A := A) sized m aligned
    have good : ¬ w.log.Corrupt s := (at'.stand.corrupt _).not.2 (notMem_empty _)
    refine plays_fall (fun u => (good u).elim) fun _ pair m' => sure_bind.2 ?_
    erw [Model.answer.eq_4, if_pos (fun _ => nofun)]
    let y : Given L kem := ((d.moved κ).table, update k.1 s pair.1)
    let z (t : Seat L) := (update (fun _ => none) s (some (w.state s).1) t).map fun m : Machine E L kem => (m.1, { m.2 with dk := pair.2 })
    let w' : Conf F := ⟨w.log.add (.corrupt s), w.state, Roll.after (w.log.add (.corrupt s)).Corrupt w.shared (.inl (s, pair.1))⟩
    have now' (t) : now z (renamed y w') t = if t = s then ((w.state s).1.1, { (w.state s).1.2 with dk := pair.2 }) else (w.state t).1 := by
      unfold now z
      split_ifs with e
      · rw [e, update_self]; rfl
      · rw [update_of_ne e]; rfl
    have apart (j : Party) : ((0, j) : Seat L) ≠ s := fun e => path.1.2.2.ne (congrArg (·.1) e)
    have h : Between y ∅ {s} A 0 (ringElement κ.ok) (· = 0) 0 (F.hash (title d.handle y.1)) (renamed y w') z := by
      obtain ⟨f, low, zero, held⟩ := first.holder.shares
      refine ⟨⟨rfl, at'.stand.short, fun t => corrupt_fall.trans (by simp [at'.stand.corrupt]),
        fun _ _ _ u => (at'.stand.started _ _ _ (started_fall.1 u)).elim, ?_, fun t _ => ?_⟩, ⟨fun t o => ?_, ⟨f, low, zero, fun j v o => ?_⟩,
          fun j j' v v' o o' ne => ?_, fun t o lt => ?_⟩, fun j _ _ => .dealt j, fun _ => .inl⟩
      · exact (congrArg Prod.fst (if_pos ⟨corrupt_fall.2 (.inl rfl), at'.open' ▸ notMem_empty _⟩)).trans
          (congrArg (update · s pair.1) at'.stand.keys)
      · by_cases e : t = s <;> simp [z, e]
      · have p := first.holder.placed t o
        rw [now']
        split_ifs with e
        · subst e; exact ⟨p.1, p.2.1, fun u => by rw [show y.2 s = pair.1 from update_self ..]; exact opened pair m' u⟩
        · exact ⟨p.1, p.2.1, fun u => by rw [show y.2 t = k.1 t from update_of_ne e ..]; exact p.2.2 u⟩
      · rw [now', if_neg (apart j)]; exact held j v o
      · rw [now', now', if_neg (apart j), if_neg (apart j')]; exact first.holder.pairs j j' v v' o o' ne
      · have := first.holder.later t o lt
        rw [now']; split_ifs with e
        exacts [(e ▸ this :), this]
    refine Plays.map (Sure.mono (Sure.and plays_pub (plays_renamed (y := y) (w := w') (plays_leg h sized (opening_key E short :) path (by omega)
      (by simp [A, fallen]) (few.trans_eq' (congrArg card (filter_congr fun j _ => by simp [A, apart j])))))) fun r ⟨pub, u, _⟩ _ _ => ?_)
    exact ⟨(congrFun u.stand.keys s).trans (update_self ..), covered_key (w := (renamed y r.2).log)
      (congrArg (·.1.pk) (pub.trans at'.stand.pub) :) (fun _ => id) (u.covered _ (.inr rfl)), fun j v o => holds_mono (w := (renamed y r.2).log) (w' := r.2.log) (fun _ => id) (u.holds j v o),
      fun P many inside => u.holder.opens many fun j v => ⟨inside j v, notMem_empty _⟩⟩
end Graupel.Reshare.Moves.Control
