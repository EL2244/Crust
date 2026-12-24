import Graupel.Adaptive.Keygen.Proof.RoundsBack.Carries.LinksWorld
/-! # The cell of h is the game that holds the move apart -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Carry.Link
open Classical Finset Function Common Common.Threshold MoulinUnaided.EngineWire
open Common.Channels (Cp)
open Moulin.Engine (Crs Trapdoor)
open Graupel.Keygen.Whole (Padded Halves Public honest)
open Net (Seat Base World)
open Wire (Spare)
open Rounds (Joint Calm moves tracked)
open Back.Gather (Low inCell)
set_option exponentiation.threshold 600
variable {T N : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F} {P : Public}
  {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {e : Spare} {y : Tapes} {h : Seat N} {s : Crs (Base N)} {π : Trapdoor (Base N)}
  {C : Finset Party} {W : Party → Prop} {x : Mark N}

/-! ## The records and the seat -/
theorem first_step (j z) (a : Left J U h) (v : Right J U) (r : Alike h C W x a v) :
    ∃ a' v', left loads U P d b o e y h s π C (.inr (.inr (.inl (j, z)))) a = .pure ((), a') ∧
      right loads U P d b o e y h s π (.inr (.inr (.inl (j, z)))) v = .pure ((), v') ∧
      Alike h C W (if j = h then (x.1 ++ [z], x.2) else x) a' v' := by
  obtain ⟨⟨t, g, f, n⟩, a⟩ := a
  obtain ⟨⟨⟨t', g', f', n'⟩, k⟩, v⟩ := v
  have one : f = f' := r.firsts
  subst one
  refine ⟨_, _, PMF.pure_map .., PMF.pure_map .., ?_⟩
  split_ifs with q
  · subst q; exact { r with firsts := rfl, marks := ⟨(update_self ..).trans (congrArg (· ++ [z]) r.marks.1), r.marks.2⟩ }
  · exact { r with firsts := rfl, marks := ⟨(update_of_ne (Ne.symm q) ..).trans r.marks.1, r.marks.2⟩ }
variable (d h s π) in
/-- The move is the one that h reads. -/
def Known (w : World N) (x : Mark N) : Prop := (x.2.1 = none → x.2.2 = false) ∧ ∀ m ∈ x.2.1, ∃ a, w.runs h = [a] ∧ a.wait = none ∧
  m = d.whole - (reading h s π a x.1).getD 0 ∧ x.2.2 = (reading h s π a x.1).isNone
theorem enter_step (most : N ≤ 128) (safe : h.party ∉ C) {w : World N} {c} (one : w.runs h = [c]) (known : Known d h s π w x)
    (set : ¬ W h.party → x.2.1.isSome) {j : Seat N} (live : j.party ∉ C) (new : W j.party) (i k) (dg : ((w.runs j)[i]?.map (·.dg)).getD [] = c.dg)
    (a : Left J U h) (v : Right J U) (r : Alike h C W x a v) : let z := reading h s π c x.1
    ∃ a' v', lawWith (left loads U P d b o e y h s π C) ((near T F J s w).enter j i k) a = .pure ((), a') ∧
      lawWith (right loads U P d b o e y h s π) ((near T F J s w).enter j i k) v = .pure ((), v') ∧ a'.1.2.2.2 = z ∧
      Alike h C (fun p => W p ∧ p ≠ j.party) (x.1, d.whole - z.getD 0, z.isNone) a' v' := by
  intro z
  obtain ⟨⟨t, g, f, n⟩, u, a⟩ := a
  obtain ⟨⟨⟨t', g', f', l', u'⟩, k'⟩, v⟩ := v
  obtain ⟨H, two, held⟩ := r.stage
  have three : f = f' := r.firsts
  have mark : f' h = x.1 ∧ l' = x.2.2 := r.marks
  have fallen : u.desk.fallen = C := r.fallen
  dsimp only at two held
  subst two three
  have read (D : Finset Party) (q : D = C) : NetBack.total s π (· = h) w f D (((w.runs j)[i]?.map (·.dg)).getD []) = z := by
    rw [q, dg, total_eq one safe, mark.1]
  let m := d.whole - z.getD 0; let rows := Rounds.rows s j k
  have set' : (if (moved u H x.2.1).move.isSome then (l', moved u H x.2.1) else
      let q := NetBack.total s π (· = h) w f (moved u H x.2.1).desk.fallen (((w.runs j)[i]?.map (·.dg)).getD [])
      (q.isNone, { moved u H x.2.1 with move := d.whole - q.getD 0 })) = (z.isNone, moved u H m) := by
    rcases q : x.2.1 with _ | m'
    · rw [if_neg nofun]; dsimp only; rw [read (moved u H none).desk.fallen fallen]; rfl
    · obtain ⟨c', one', -, a₁, a₂⟩ := known.2 m' q
      obtain rfl : c' = c := (List.cons.inj (one'.symm.trans one)).1
      rw [if_pos (by rfl), mark.2, a₁, a₂]
  have up (a : Keygen.Links.Seat J.late) : update (moved u H m).desk.seats j.party { a with held := rows } =
      fun p => { update u.desk.seats j.party a p with held := update H j.party rows p } := funext fun p => by
    by_cases q : p = j.party
    · subst q; rw [update_self, update_self, update_self]
    · rw [update_of_ne q, update_of_ne q, update_of_ne q]; rfl
  have wait := r.waits _ new
  have right' : lawWith (right loads U P d b o e y h s π) ((near T F J s w).enter j i k) (((t', g', f, l', moved u H x.2.1), k'), v) =
      .pure ((), ((t', g', f, z.isNone, { moved u H m with desk.seats := (update (moved u H m).desk.seats j.party
        { (moved u H m).desk.seats j.party with held := rows, round := 22 }) }), k' ∨ Early (T := T) (F := F) (.inl (.seat j.party rows)) (moved u H m)), v) := by
    refine (lawWith_seq ..).trans ?_
    rw [lawWith_call, right, under]
    simp only [decked, deck, set', lawWith_map, lawWith_pure, PMF.pure_map, PMF.pure_bind]
    exact (lawWith_call ..).trans (PMF.pure_map ..)
  have fine : ¬ (k' ∨ Early (T := T) (F := F) (.inl (.seat j.party rows)) (moved u H m)) := fun q => q.elim r.fine fun ⟨_, _, q, q'⟩ => by
    cases q; exact q'.elim nofun (· wait)
  have rest (p) (n : p ≠ j.party) (q : p ≠ h.party ∨ u.desk.named) : H p + (if p = h.party then m else 0) = (u.desk.seats p).held := by
    rw [← held p q]
    split_ifs with c₁
    swap
    · rfl
    obtain ⟨m', q'⟩ := Option.isSome_iff_exists.1 (set fun k => by have := r.named.2 k; simp_all)
    obtain ⟨c', one', -, a₁, -⟩ := known.2 m' q'
    obtain rfl : c' = c := (List.cons.inj (one'.symm.trans one)).1
    rw [q', a₁]; rfl
  have left' (a') (q : lawWith (under (sheets U) (owned h.party loads P d b o e y)) (if j.party = h.party then
        call (R := Asked.Ans) (.inr fun i => if i = none then z.getD 0 - rows else 0) else call (R := Asked.Ans) (.inl (.seat j.party rows))) (u, a) =
        .pure ((), a')) : lawWith (left loads U P d b o e y h s π C) ((near T F J s w).enter j i k) ((t, g, f, n), u, a) =
        .pure ((), (t, g, f, z), a') := by
    refine (lawWith_seq ..).trans ?_
    rw [lawWith_call, left, under]
    simp only [porch, read C rfl, lawWith_pure, PMF.pure_map, PMF.pure_bind]
    refine (lawWith_call ..).trans ?_
    rw [under, porch, lawWith_map, q, PMF.pure_map, PMF.pure_map]
  have waits (a' : Keygen.Links.Seat J.late) (p) (q : W p ∧ p ≠ j.party) : (update u.desk.seats j.party a' p).round = 21 :=
    (congrArg _ (update_of_ne q.2 ..)).trans (r.waits p q.1)
  by_cases q : j.party = h.party
  · have named : u.desk.named = false := r.named.2 (q ▸ new)
    refine ⟨_, _, left' (_, a) ((congrArg (lawWith _ · _) (if_pos q)).trans ((lawWith_call ..).trans ((PMF.pure_map ..).trans
      (congrArg (fun z => PMF.pure ((), z, a)) (if_neg (by rw [named]; nofun)))))), right', rfl, { r with
        firsts := rfl, fine := fine, waits := q ▸ waits _, named := iff_of_false nofun fun k => k.2 q.symm, marks := ⟨mark.1, rfl⟩
        stage := ⟨update H j.party rows, ?_, fun p _ => ?_⟩ }⟩
    · rw [← q]; exact congrArg (fun z => Stage.mk { u.desk with named := false, seats := z } u.read (some m)) (up { u.desk.seats j.party with
        held := Keygen.Whole.handed N (others N j.party) (fun i => if i = none then z.getD 0 - rows else 0) d.whole j.party, round := 22 })
    · dsimp only
      by_cases n : p = h.party
      · subst n
        rw [← q, update_self, update_self, if_pos rfl, Keygen.Whole.handed, if_pos (One.lead_others ((Net.party_val most j).trans_lt j.2)).symm]
        simp only [if_true, reduceCtorEq, if_false, sum_const_zero, Option.getD_some]
        abel
      · rw [update_of_ne (q ▸ n), update_of_ne n]; exact rest p (q ▸ n) (.inl n)
  · have seat : Wire.seated N h.party false u.desk.fallen u.desk.seats j.party rows = _ :=
      if_pos ⟨nofun, Plays.mem_honest.2 ⟨(Net.party_val most j).trans_lt j.2, fallen ▸ live⟩, q, wait⟩
    refine ⟨_, _, left' (_, a) ((congrArg (lawWith _ · _) (if_neg q)).trans ((lawWith_call ..).trans ((PMF.pure_map ..).trans
      (congrArg (fun z => PMF.pure ((), ({ u with desk.seats := z } : Stage J.late), a)) seat)))), right', rfl, { r with
        firsts := rfl, fine := fine, waits := waits _, named := r.named.trans ⟨fun k => ⟨k, Ne.symm q⟩, And.left⟩, marks := ⟨mark.1, rfl⟩
        stage := ⟨update H j.party rows, ?_, fun p k => ?_⟩ }⟩
    · exact congrArg (fun z => Stage.mk { u.desk with named := false, seats := z } u.read (some m)) (up { u.desk.seats j.party with
        held := rows, round := 22 })
    · dsimp only
      by_cases n : p = j.party
      · subst n; rw [update_self, update_self, if_neg q, add_zero]
      · rw [update_of_ne n, update_of_ne n]; exact rest p n k

/-! ## One move -/
variable (J U h) in
abbrev Near := ((Prop × Rounds.Front J × Finset Party) × Porch J h) × Stage J.late × Sheet J U
variable (J U) in
abbrev Far := (Rounds.Front J × Finset Party) × Right J U
variable (h s π) in
/-- A move in native. -/
def hop (z : Rounds.Move T J F) (u : (Prop × Rounds.Front J × Finset Party) × Porch J h) :
    Prog (Asked J.late T N F) Asked.Ans (z.Ans T J F × (Prop × Rounds.Front J × Finset Party) × Porch J h) := (fun r => (r.1.1,
  (u.1.1 ∨ z = .late (.fall h.party) ∧ #u.1.2.2 + 1 < T ∨ u.1.2.1.went h.party = none ∧ r.1.2.1.went h.party ≠ none ∧ r.2.2.2.2 = none,
    r.1.2), r.2)) <$> (agreeing (near T F J s u.1.2.1.world) z u.1.2).serve (porch T J F h true s π u.1.2.2) u.2
variable (d h s π) in
/-- The fronts are equal, the states below are alike, and the marks fit the run of h. -/
def Fits (u : Rounds.Front J × Finset Party) (a : Left J U h) (v : Right J U) : Prop := h.party ∉ u.2 ∧ Sane h u.1.world ∧ ∃ x,
  Alike h u.2 (u.1.went · = none) x a v ∧ Known d h s π u.1.world x ∧ (u.1.went h.party ≠ none → x.2.1.isSome ∧ x.2.2 = false)
theorem inner_step (most : N ≤ 128) (z : Rounds.Move T J F) (u : Rounds.Front J × Finset Party) (a : Left J U h) (v : Right J U)
    (r : Fits d h s π u a v) : Cp (fun q q' => (z = .late (.fall h.party) ∧ #u.2 + 1 < T ∨
      u.1.went h.party = none ∧ q.1.2.1.went h.party ≠ none ∧ q.2.1.2.2.2 = none) ∨ q.1 = q'.1 ∧ Fits d h s π q.1.2 q.2 q'.2)
    (lawWith (left loads U P d b o e y h s π u.2) (agreeing (near T F J s u.1.world) z u) a)
    (lawWith (right loads U P d b o e y h s π) (agreeing (near T F J s u.1.world) z u) v) := by
  obtain ⟨u, C⟩ := u
  obtain ⟨safe, sane, x, r, known, went⟩ := r
  dsimp only at safe sane r known went ⊢
  have stay {α : Type} {R : Prop} (w : α) : R ∨ (w, u, C) = (w, u, C) ∧ Fits d h s π (u, C) a v := .inr ⟨rfl, safe, sane, x, r, known, went⟩
  have inner (m : Inner z) : Cp (fun q q' => q.1 = q'.1 ∧ Fits d h s π (q.1.2, C) q.2 q'.2)
      (lawWith (left loads U P d b o e y h s π C) (moves 1 (near T F J s u.world) C z u) a)
      (lawWith (right loads U P d b o e y h s π) (moves 1 (near T F J s u.world) C z u) v) := by
    refine ((Calm.run aside_step (calm_moves s u.world C z u m) r).left ((ends_moves (h := h) s u.world C z u m).law a)).imp ?_
    rintro q q' ⟨⟨a₁, a₂, a₃⟩, a₄⟩
    refine ⟨a₁, safe, a₄.1 sane, x, a₂ ▸ a₃, ⟨known.1, fun m k => ?_⟩, a₂ ▸ went⟩
    obtain ⟨c, one, dead, k⟩ := known.2 m k
    exact ⟨c, a₄.2 c one dead, dead, k⟩
  have plain {c : Wire.Call J.late T N F} (nf : ∀ i, c ≠ .fall i) (ns : ∀ j w, c ≠ .seat j w) :
      Cp (fun q q' => q.1 = q'.1 ∧ Fits d h s π (q.1.2, C) q.2 q'.2)
        (lawWith (left loads U P d b o e y h s π C) ((·, u) <$> (near T F J s u.world).later c) a)
        (lawWith (right loads U P d b o e y h s π) ((·, u) <$> (near T F J s u.world).later c) v) := by
    rw [lawWith_map, lawWith_map]
    refine Coupled.map ?_
    exact Eq.mpr (congrArg₂ (Coupled _ 1 0) (lawWith_call ..) (lawWith_call ..))
      ((late_step nf ns a v r).imp fun q q' k => ⟨congrArg (·, u) k.1, safe, sane, x, k.2, known, went⟩)
  rcases z with z | j | ⟨j, i, ns⟩ | ⟨j, i, c, held, t, names⟩ | ⟨j, i, t⟩ | z | z | j | ⟨k, j⟩
  case pass =>
    rw [agreeing]
    split_ifs with agreed
    swap
    · exact Coupled.pure (stay _)
    rw [tracked, lawWith_map, lawWith_map]
    refine Coupled.map ?_
    show Cp _ (lawWith _ (Option.elim _ _ _) _) (lawWith _ (Option.elim _ _ _) _)
    obtain ⟨c, run, all⟩ := agreed
    rw [show (u.world.runs j)[i]? = some c from run, Option.bind_some]
    cases c.kept
    · exact Coupled.pure (stay _)
    dsimp only [Option.elim_some, Option.map_some]
    split_ifs with l
    · exact Coupled.pure (stay _)
    refine (Calm.run aside_step (calm_tested s u.world C _ j _ _ _ t) r).seq ?_
    rintro ⟨ok, a⟩ ⟨_, v⟩ ⟨rfl, -, r⟩
    dsimp only at r ⊢
    split_ifs
    swap
    · exact Coupled.pure (.inr ⟨rfl, safe, sane, x, r, known, went⟩)
    obtain ⟨live, new⟩ := not_or.1 l
    obtain ⟨c', mem, dg, kept⟩ := all h safe
    have one : u.world.runs h = [c'] := by
      obtain ⟨l₁, l₂, q⟩ := List.append_of_mem mem
      have := sane.1
      rw [q, List.length_append, List.length_cons] at this
      rw [q, List.length_eq_zero_iff.1 (show l₁.length = 0 by omega), List.length_eq_zero_iff.1 (show l₂.length = 0 by omega)]; rfl
    obtain ⟨a', v', e₁, e₂, e₃, r'⟩ := enter_step (loads := loads) (P := P) (b := b) (o := o) (e := e) (y := y) most safe one known
      (fun k => (went k).1) live (Option.not_isSome_iff_eq_none.1 new) i _ (by rw [show (u.world.runs j)[i]? = some c from run, dg]; rfl) a v r
    rw [lawWith_map, lawWith_map, e₁, e₂, PMF.pure_map, PMF.pure_map]
    refine Coupled.pure ((Classical.em _).imp_right fun lost => ⟨rfl, safe, sane,
      (x.1, some (d.whole - (reading h s π c' x.1).getD 0), (reading h s π c' x.1).isNone), ?_, ⟨fun q => (Option.some_ne_none _ q).elim,
      fun m k => ⟨c', one, sane.2 c' mem kept, (Option.some.inj k).symm, rfl⟩⟩, fun k => ⟨rfl, ?_⟩⟩)
    · convert r' using 2 with p
      by_cases q : p = j.party
      · subst q; simp
      · simp [q]
    · by_cases old : u.went h.party = none
      · exact Option.isNone_eq_false_iff.2 (Option.isSome_iff_ne_none.2 fun q => lost (.inr ⟨old, k, e₃.trans q⟩))
      · obtain ⟨m, q⟩ := Option.isSome_iff_exists.1 (went old).1
        obtain ⟨c'', one', -, -, a₂⟩ := known.2 m q
        obtain rfl : c'' = c' := (List.cons.inj (one'.symm.trans one)).1
        exact a₂.symm.trans (went old).2
  all_goals
    rw [show ∀ P', agreeing P' _ (u, C) = tracked 1 P' _ (u, C) from fun _ => rfl, tracked, lawWith_map, lawWith_map]
    refine Coupled.map ?_
  case late =>
    rcases z with z | z | z | ⟨i, _ | _⟩ | i | z | _
    case fall =>
      show Cp _ (lawWith _ ((·, u) <$> (near T F J s u.world).later (.fall i)) _) (lawWith _ ((·, u) <$> (near T F J s u.world).later (.fall i)) _)
      rw [lawWith_map, lawWith_map]
      refine Coupled.map (Eq.mpr (congrArg₂ (Coupled _ 1 0) (lawWith_call ..) (lawWith_call ..)) ((fall_step i a v r).imp ?_))
      rintro ⟨q, a⟩ ⟨_, v⟩ (⟨rfl, k⟩ | ⟨rfl, k, r⟩)
      · exact .inl (.inl ⟨rfl, k⟩)
      cases q
      · exact .inr ⟨rfl, safe, sane, x, r, known, went⟩
      · exact .inr ⟨rfl, fun m => (mem_insert.1 m).elim (k rfl ·.symm) safe, sane, x, r, known, went⟩
    case seat => exact Coupled.pure (stay _)
    case order.begin =>
      show Cp _ (lawWith _ ((u.went i).elim _ _) _) (lawWith _ ((u.went i).elim _ _) _)
      cases u.went i
      · exact Coupled.pure (stay _)
      · refine (plain (c := .order ..) nofun nofun).imp ?_
        rintro ⟨⟨_, _⟩, _⟩ ⟨_, _⟩ ⟨rfl, q⟩; exact .inr ⟨rfl, q⟩
    all_goals
      first | refine (plain (c := .move _) nofun nofun).imp ?_ | refine (plain (c := .stream _) nofun nofun).imp ?_
            | refine (plain (c := .hash _) nofun nofun).imp ?_ | refine (plain (c := .order ..) nofun nofun).imp ?_
            | refine (plain (c := .look _) nofun nofun).imp ?_
      rintro ⟨⟨_, _⟩, _⟩ ⟨_, _⟩ ⟨rfl, q⟩; exact .inr ⟨rfl, q⟩
  case start =>
    simp only [moves]
    split_ifs with l
    · exact Coupled.pure (stay _)
    have empty : u.world.runs j = [] := List.length_eq_zero_iff.1 (by have := (not_or.1 l).2; omega)
    rw [lawWith_map, lawWith_map, empty]
    refine Coupled.map (Keygen.Whole.Mirror.bind_same _ fun c m => ?_)
    obtain ⟨a', v', e₁, e₂, r'⟩ := first_step (loads := loads) (P := P) (d := d) (b := b) (o := o) (e := e) (y := y) (s := s) (π := π) j c.1 a v r
    obtain ⟨k, good, runs⟩ := begin_runs empty m
    refine Eq.mpr (congrArg₂ (Coupled _ 1 0) ((congrArg (PMF.bind · _) e₁).trans (PMF.pure_bind ..))
      ((congrArg (PMF.bind · _) e₂).trans (PMF.pure_bind ..))) (Coupled.pure (.inr ⟨rfl, safe, ?_, _, r', ?_, ?_⟩))
    · show Sane h c.2.2
      by_cases q : h = j
      · subst q; rw [Sane, runs, update_self]; exact ⟨le_rfl, fun _ m => List.mem_singleton.1 m ▸ good⟩
      · rwa [Sane, runs, update_of_ne q]
    · show Known d h s π c.2.2 _
      split_ifs with q
      · subst q; exact ⟨known.1, fun m k => by obtain ⟨_, one, -⟩ := known.2 m k; rw [empty] at one; cases one⟩
      · rwa [Known, runs, update_of_ne (Ne.symm q)]
    · split_ifs <;> exact went
  all_goals
    refine (inner trivial).imp ?_
    rintro ⟨⟨_, _⟩, _⟩ ⟨_, _⟩ ⟨rfl, q⟩; exact .inr ⟨rfl, q⟩
end Graupel.Adaptive.Keygen.RoundsBack.Carry.Link
namespace Graupel.Adaptive.Keygen.RoundsBack.Carry
open Classical Common Link in
theorem links : Links := fun T N J loads E F h U P d b o e y l s π _ fit _ start A => by
  have run := Keygen.Whole.Mirror.run (h := under (under (sheets U) (owned h.party loads P d b o e y)) (hop h s π))
    (h' := under (right loads U P d b o e y h s π) fun x u => agreeing (near T F J s u.1.world) x u)
    (Lost := fun u : Link.Near J U h => u.1.1.1) (Rel := fun u v => v.1 = u.1.1.2 ∧ Fits d h s π u.1.1.2 (u.1.2, u.2) v.2)
    (fun x u lost r m => by
      obtain ⟨z, q, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 q
      exact .inl lost)
    (fun x ⟨⟨⟨g, u⟩, p⟩, a⟩ ⟨u', v⟩ ⟨same, r⟩ => by
      obtain rfl : u' = u := same
      rw [under, under, hop, lawWith_map, lawWith_serve, PMF.map_comp, PMF.map_comp]
      refine Coupled.map ((inner_step (loads := loads) (P := P) (b := b) (o := o) (e := e) (y := y) fit.2.1 x u' (p, a) v r).imp ?_)
      rintro q q' (k | ⟨k, k'⟩)
      exacts [.inl (.inr k), .inr ⟨congrArg Prod.fst k, (congrArg Prod.snd k).symm, k'⟩]) (A s) (s := (((False, .start J, ∅), .init _, fun _ => none, fun _ => [], none), ⟨.start _, fun _ _ => none, none⟩, fun _ => none, l))
    (t := ((.start J, ∅), (Deck.first J, False), fun _ => none, l))
    ⟨rfl, Finset.notMem_empty _, ⟨Nat.zero_le _, nofun⟩, ([], none, false), ⟨⟨rfl, nofun⟩, rfl, rfl, rfl, id, ⟨0, rfl, fun j _ => by simp [Wire.Desk.start,
      Keygen.Links.Seat.blank]⟩, rfl, rfl, start, fun _ _ => rfl, iff_of_true rfl rfl, rfl, rfl⟩, ⟨fun _ => rfl, nofun⟩, fun q => (q rfl).elim⟩
  refine le_trans (le_of_eq ?_) ((run (fun r => Back.Gather.inCell h.party U (if r.2.1.1.1 ∨ r.2.1.1.2.1.went h.party = none then
    { r.1 with sig := ⟨[], 0, fun _ => false⟩ } else r.1) r.2.2.1.desk.fallen r.2.2.2.2.2) (fun r => ind (¬ r.2.2.1.2 ∧ ¬ r.2.2.1.1.2.2.2.1) *
      Back.Gather.inCell h.party U r.1 r.2.2.1.1.2.2.2.2.desk.fallen r.2.2.2.2.2) (fun _ => mul_le_one' (ind_le_one _) (U.le_one ..)) ?_).trans_eq ?_)
  · exact (mean_lawWith_map ..).trans (mean_lawWith_serve ..)
  · rintro ⟨f, ⟨⟨g, u⟩, p⟩, a⟩ ⟨_, _, v⟩ k
    dsimp only at k ⊢
    split_ifs with q
    · rw [Back.Gather.inCell, U.spoilt, mul_zero]; exact zero_le
    obtain ⟨rfl, -, -, -, x, r, -, went⟩ := k.resolve_left fun z => q (.inl z)
    obtain ⟨H, stage, -⟩ := r.stage
    rw [ind_pos ⟨r.fine, by rw [r.marks.2, (went fun z => q (.inr z)).2]; nofun⟩, one_mul, stage, ← r.sheet]
    rfl
  · rw [one_mul, add_zero]; exact Eq.symm (mean_lawWith_serve ..)
end Graupel.Adaptive.Keygen.RoundsBack.Carry
