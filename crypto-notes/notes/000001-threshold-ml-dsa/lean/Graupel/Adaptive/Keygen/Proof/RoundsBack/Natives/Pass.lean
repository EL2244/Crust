import Graupel.Adaptive.Keygen.Proof.RoundsBack.Natives.All
/-! # Part (b) on real messages: the pass of h, and each move of the cell -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Native
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Trapdoor Echo Coins Body lawD Quiet scene)
open Graupel.Keygen.Links (Hosting)
open Graupel.Keygen.Program (rules)
open Net (Seat Base Far World Heard Cells Opens named heard settled string task party_inj)
open Net.Exact (Linked Noted ahead state)
open NetBack (settle_eq Long Modest)
open Rounds (Line Pot Tidy Toss Same emit tags watched echo moves tracked tracked_eq fell)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Rounds.Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {h : Seat N} {σ : Type}
  {lo : Hosting (Asked.Ans (Λ := J.late) (T := T) (N := N) (F := F)) σ} {C : Finset Party} {s : Crs (Far N h)} {π : Trapdoor (Far N h)}
  {u u' : Rounds.Front J} {τ : Net.Tosses N} {W : Moulin.Engine.World (Far N h)} {ps : List ℕ} {b : Bool} {z z' : Pot J h} {f : Firsts N} {w₀ : World N}
  (hN : N ≤ 128) (e : Fronts s π u u' τ W b z (f h)) (new : b = false → ps = [])

variable (loads c) in
/-- The pass in the static game, once h has gone on. The result says that it was refused. -/
def refusing (u u₂ : Rounds.Front J) : Rounds.Under T J loads F c h Prop := if u.went h.party = none ∧ u₂.went h.party ≠ none then
  (· = none) <$> Rounds.static T J loads F c h (.pass 0 ()) else pure False
variable (s π u) in
/-- The cell is lost, or the results are alike and a pass of h has read a sum. -/
def Served {α : Type} (r : α × Rounds.Front J) (r' : (α × Rounds.Front J) × Prop) (x : Left J h σ) (x' : Right J h σ) : Prop :=
  (r'.2 ∨ Dead h r'.1.2 ∨ Long x'.2.2.1.2) ∨ r.1 = r'.1.1 ∧ (∃ b, Held s π b r.2 r'.1.2 x x') ∧
    (u.went h.party = none ∧ r.2.went h.party ≠ none → x.1.2.2.2 ≠ none)
include e in
theorem served {α : Type} {P p p'} (k : Both loads c lo s π C P (After s π b (α := α)) p p') :
    Both loads c lo s π C P (Served s π u) p (p' >>= fun r => (r, ·) <$> refusing loads c u' r.2) := by
  rw [← bind_pure p]
  refine k.bind fun r r' x x' q => q.elim (fun q => of_right _ fun y m _ => .inl (.inr (.inl ?_))) fun ⟨q, _, _, _, _, _, e', new, link⟩ => ?_
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 m; exact q
  have same : ¬ (u.went h.party = none ∧ r.2.went h.party ≠ none) := fun g => g.2 (Option.not_isSome_iff_eq_none.1 fun m => by
    have := e.gone.symm.trans (e'.gone.trans m); rw [g.1] at this; cases this)
  rw [refusing, e.went, e'.went, if_neg same]
  exact Coupled.pure (.inr ⟨q, ⟨_, _, _, _, _, _, e', new, link⟩, fun g => (same g).elim⟩)
include hN in
theorem handed_row (x y w : Keygen.Whole.Held) : Keygen.Whole.handed N (others N h.party) (fun i => if i = none then y - x else 0) w h.party = x + (w - y) := by
  rw [Keygen.Whole.handed, if_pos (One.lead_others ((Net.party_val hN h).trans_lt h.2)).symm]
  simp only [if_true, reduceCtorEq, if_false, sum_const_zero]
  abel
include hN e new
attribute [local irreducible] NetBack.total in
theorem enter_own {φ} (later : Later h.party lo φ) (safe : h.party ∉ C) {i : ℕ} {a : Net.Run N} {k} (run : (u.world.runs h)[i]? = some a)
    (kept : a.kept = some k) (tag : (h, .final, a.dg) ∈ u.world.tags) (fresh : ¬ (u.went h.party).isSome) (y : Line J × Net.Digest N) :
    Both loads c lo s π C (Link s π { W with passed := ps } z f) (Served s π u)
      ((fun _ => (true, { u with went := update u.went h.party (some y) })) <$> (near T F J (string s) u.world).enter h i k)
      (((true, ⟨u'.world, u.lines, update u.went h.party (some y)⟩), ·) <$> ((· = none) <$> Rounds.static T J loads F c h (.pass 0 ()))) := by
  rintro _ _ ⟨g, v, t, rfl, rfl⟩
  have net := e.net
  obtain rfl : b = false := e.gone.trans (Bool.eq_false_iff.2 fresh)
  obtain rfl := new rfl
  obtain ⟨a', p, run', far', twin⟩ := net.each i a run
  have lt := (List.getElem?_eq_some_iff.1 run).1
  obtain rfl : i = 0 := by have := e.one; omega
  have first {α : Type} {l : List α} {x : α} (r : l[0]? = some x) {t : α → Bool} (u : t x) : l.find? t = some x ∧ l.findIdx t = 0 := by
    rcases l with _ | ⟨_, l⟩ <;> cases r
    exact ⟨List.find?_cons_of_pos u, by rw [List.findIdx_cons, u]; rfl⟩
  have ended := twin.kept k kept
  rcases kept' : p.kept with _ | k' <;> rw [kept'] at ended
  · exact ended.elim
  obtain ⟨out, o⟩ := Option.isSome_iff_exists.1 ended.2.2
  obtain ⟨draws, read⟩ := e.noted.2 0 p far'
  refine Eq.mpr (congrArg (Coupled _ 1 0 _) ((lawWith_map ..).trans (congrArg (PMF.map _) ((lawWith_map ..).trans
    (congrArg (PMF.map _) (law_static ..)))))) ?_
  by_cases modest : Modest p.x
  swap
  · refine of_right _ fun r m _ => .inl (.inr (.inr ?_))
    rw [PMF.map_comp, PMF.map_comp, far_eq, PMF.map_comp] at m
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    have lead : p.Leads := Net.Exact.leads hN twin.party (by rw [twin.digest]; rfl)
    have long : Long { W with passed := [] } := ⟨(p.party, p.dg.1, p.x), List.mem_map_of_mem (List.mem_of_getElem? far'), lead, modest⟩
    exact NetBack.long_stays _ long x hx
  rcases far_pass (loads := loads) (c := c) (n := 1) (lo := lo) hN s π { W with passed := [] } t a.dg far' twin.party twin.digest kept'
    (ended.2.1.symm.trans o) one_pos rfl (net.tag_iff.2 tag) with q | q <;> rw [q]
  · simp only [PMF.pure_map]; exact of_right _ fun r m _ => .inl (.inl (by rw [(PMF.mem_support_pure_iff ..).1 m]; trivial))
  have sums : p.sums ∘ Net.field = Moulin.Engine.Reading.sums a.dg := by
    obtain ⟨r, last⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 (net.tagged _ _ tag).1)
    funext x
    simp only [Moulin.Engine.Run.sums, twin.digest, named, List.getLast?_map, Moulin.Engine.Reading.sums, last, Option.map_some, Option.elim_some, comp_apply]
    exact congrArg r.body.ring ((Net.field_field x).trans (Net.field_self x))
  obtain ⟨short, hand⟩ := Moulin.Engine.Reading.joins (n := 1) hN π { W with passed := [] } p k' out twin.party (by rw [twin.digest]; rfl) read.first read.rest
    (read.sound k' kept') modest (first far' (decide_eq_true ⟨twin.party, rfl⟩)).1 kept'
  rw [sums] at short hand
  have total := Moulin.Engine.Reading.total_own (w := u.world) (f := f) (d := a.dg) (k := k) (out := out)
    ⟨a, by rw [(first run (decide_eq_true rfl)).2]; exact run, kept, by rw [(first run (decide_eq_true rfl)).2]; exact draws, o⟩ safe short
  simp only [near]
  rw [lawWith_map, lawWith_seq, law_record, PMF.pure_bind, lawWith_call]
  rw [show ((u.world.runs h)[0]?.map (·.dg)).getD [] = a.dg by rw [run]; rfl]
  dsimp only
  rw [total]
  simp only [under, porch, if_true, lawWith_map, lawWith_call, PMF.map_comp, Option.getD_some]
  rw [later.names _ _ t fun w => (handed_row hN _ _ w).trans (Eq.trans ?_ (hand w).symm)]
  · exact Keygen.Whole.Mirror.map_same _ fun r _ => .inr ⟨rfl, ⟨true, τ, W, [0], z, f,
      ⟨rfl, rfl, net, e.kept, e.tidy, by simp, e.one, e.noted, fun _ => ⟨_, tag⟩⟩, nofun, g, _, _, rfl, rfl⟩, fun _ => nofun⟩
  · simp only [Rounds.rows, o, Option.elim_some, ended.1]
theorem pass_own {φ} (later : Later h.party lo φ) (safe : h.party ∉ C) (i t) :
    Both loads c lo s π C (Link s π { W with passed := ps } z f) (Served s π u) (moves 1 (near T F J (string s) u.world) C (.pass h i t) u)
      (moves 1 (far T loads F c J h (string s)) C (.pass h i t) u' >>= fun r => (r, ·) <$> refusing loads c u' r.2) := by
  have still := served (loads := loads) (c := c) (lo := lo) (C := C) e (stay e new false)
  simp only [moves, e.lines, e.went]
  rcases run : (u.world.runs h)[i]? with _ | a
  · rw [List.getElem?_eq_none_iff.2 (e.net.len.1 ▸ List.getElem?_eq_none_iff.1 run)]
    exact still
  obtain ⟨a', p, run', -, twin⟩ := e.net.each i a run
  obtain ⟨same, tag⟩ := e.kept i a a' run run'
  simp only [run', Option.bind_some]
  rcases kept : a.kept with _ | k <;> rcases kept' : a'.kept with _ | k' <;> rw [kept, kept'] at same <;> cases same
  · exact still
  simp only [Option.map_some, Option.elim_some, twin.dg]
  split_ifs with l
  · exact still
  rw [LawfulMonad.bind_assoc]
  refine (keeps_tested _ _ _ _ _ _ _).bind fun _ _ => .cases ?_
  rintro rfl
  split_ifs
  swap
  · exact still
  have none : u.went h.party = none := Option.not_isSome_iff_eq_none.1 fun f => l (.inr f)
  have := enter_own (loads := loads) (c := c) hN e new later safe run kept (tag (by rw [kept]; rfl)) (fun f => l (.inr f)) (u.lines h i, a.dg)
  simpa only [far, ne_eq, not_true_eq_false, if_false, map_pure, pure_bind, refusing, e.went, none, update_self, reduceCtorEq,
    not_false_eq_true, and_self, if_true] using this
omit hN new in
theorem agreed (j i) : Agreed u'.world C j i ↔ Agreed u.world C j i := by
  have net := e.net
  have all (k : Seat N) (d) : (∃ b ∈ u'.world.runs k, b.dg = d ∧ b.kept.isSome) ↔ ∃ b ∈ u.world.runs k, b.dg = d ∧ b.kept.isSome := by
    by_cases q : k = h
    swap
    · rw [(net.others k q).1]
    subst q
    simp only [List.mem_iff_getElem?]
    refine ⟨fun ⟨y, ⟨m, run'⟩, d, kept⟩ => ?_, fun ⟨y, ⟨m, run⟩, d, kept⟩ => ?_⟩
    · obtain ⟨x, run⟩ := net.up net.len.1 run'
      obtain ⟨_, _, same, -, twin⟩ := net.each m x run
      cases run'.symm.trans same
      exact ⟨x, ⟨m, run⟩, twin.dg ▸ d, (e.kept m x y run run').1 ▸ kept⟩
    · obtain ⟨x, _, run', -, twin⟩ := net.each m y run
      exact ⟨x, ⟨m, run'⟩, twin.dg.trans d, (e.kept m y x run run').1.trans kept⟩
  simp only [Agreed, all]
  by_cases q : j = h
  swap
  · rw [(net.others j q).1]
  subst q
  refine ⟨fun ⟨y, run', k⟩ => ?_, fun ⟨y, run, k⟩ => ?_⟩
  · obtain ⟨x, run⟩ := net.up net.len.1 run'
    obtain ⟨_, _, same, -, twin⟩ := net.each i x run
    cases (show _ = some y from run').symm.trans same
    exact ⟨x, run, twin.dg ▸ k⟩
  · obtain ⟨x, _, run', -, twin⟩ := net.each i y run
    exact ⟨x, run', twin.dg.symm ▸ k⟩
/-- Each move, with the fallen parties read from the replies. -/
theorem agreeing_both {φ} (later : Later h.party lo φ) (safe : h.party ∉ C) (x) :
    Both loads c lo s π C (Link s π { W with passed := ps } z f)
      (fun r r' y y' => Served s π u (r.1, r.2.1) ((r'.1.1, r'.1.2.1), r'.2) y y' ∧ (r.1 = r'.1.1 → r.2.2 = r'.1.2.2 ∧ h.party ∉ r.2.2))
      (agreeing (near T F J (string s) u.world) x (u, C))
      (agreeing (far T loads F c J h (string s)) x (u', C) >>= fun r => (r, ·) <$> refusing loads c u' r.2.1) := by
  have lift {x} (k : Both loads c lo s π C (Link s π { W with passed := ps } z f) (fun r r' y y' => Served s π u r r' y y' ∧ h.party ∉ fell x r.1 C)
      (moves 1 (near T F J (string s) u.world) C x u) (moves 1 (far T loads F c J h (string s)) C x u' >>= fun r => (r, ·) <$> refusing loads c u' r.2)) :
      Both loads c lo s π C (Link s π { W with passed := ps } z f)
      (fun r r' y y' => Served s π u (r.1, r.2.1) ((r'.1.1, r'.1.2.1), r'.2) y y' ∧ (r.1 = r'.1.1 → r.2.2 = r'.1.2.2 ∧ h.party ∉ r.2.2))
      (tracked 1 (near T F J (string s) u.world) x (u, C))
      (tracked 1 (far T loads F c J h (string s)) x (u', C) >>= fun r => (r, ·) <$> refusing loads c u' r.2.1) := by
    have shape : (tracked 1 (far T loads F c J h (string s)) x (u', C) >>= fun r => (r, ·) <$> refusing loads c u' r.2.1) =
        (fun r => ((r.1.1, r.1.2, fell x r.1.1 C), r.2)) <$>
          (moves 1 (far T loads F c J h (string s)) C x u' >>= fun r => (r, ·) <$> refusing loads c u' r.2) := by
      simp only [tracked_eq, bind_map_left, _root_.map_bind, Functor.map_map]
    rw [shape, tracked_eq]
    exact .map (k.mono (fun _ _ => id) fun r r' _ _ q => ⟨q.1, fun g => ⟨congrArg (fell x · C) g, q.2⟩⟩)
  have plain {x} (ne : x ≠ .late (.fall h.party)) (a) : h.party ∉ fell (T := T) (J := J) (F := F) x a C := by
    dsimp only [fell]
    split
    · exact fun m => (mem_insert.1 m).elim (fun f => ne (f ▸ rfl)) safe
    · exact safe
  by_cases q : x = .late (.fall h.party)
  · subst q
    refine lift ?_
    have k := keeps_later (loads := loads) (c := c) (lo := lo) (s := s) (π := π) (C := C) (W := { W with passed := ps }) (z := z) (f := f)
      (.fall h.party) nofun
    simp only [moves, bind_map_left, refusing, ne_eq, and_not_self, if_false, map_pure, bind_pure_comp]
    refine .map (k.mono (fun _ _ => id) ?_)
    rintro _ _ _ _ ⟨⟨rfl, t, r, m, rfl⟩, link⟩
    rw [later.safe t r m]
    exact ⟨.inr ⟨rfl, ⟨_, _, _, _, _, _, e, new, link⟩, fun g => (g.2 g.1).elim⟩, safe⟩
  by_cases p : ∃ j i t, x = .pass j i t
  · obtain ⟨j, i, t, rfl⟩ := p
    simp only [agreeing, agreed e]
    split_ifs
    · refine lift (Both.mono ?_ (fun _ _ => id) fun _ _ _ _ g => ⟨g, plain q _⟩)
      by_cases o : j = h
      exacts [by subst o; exact pass_own hN e new later safe i t,
        served e (moves_both hN e new safe _ fun _ _ g => o (Rounds.Move.pass.inj g).1)]
    · simp only [pure_bind, refusing, ne_eq, and_not_self, if_false, map_pure]
      exact .pure fun _ _ link => ⟨.inr ⟨rfl, ⟨_, _, _, _, _, _, e, new, link⟩, fun g => (g.2 g.1).elim⟩, fun _ => ⟨rfl, safe⟩⟩
  have shape {Q : Type} {R : Q → Type} (P : Rounds.Parts T J F R) (y) : agreeing P x y = tracked 1 P x y := by
    cases x <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ p
  rw [shape, shape]
  exact lift ((served e (moves_both hN e new safe x fun i t g => p ⟨_, i, t, g⟩)).mono (fun _ _ => id) fun _ _ _ _ g => ⟨g, plain q _⟩)
end Graupel.Adaptive.Keygen.RoundsBack.Native
