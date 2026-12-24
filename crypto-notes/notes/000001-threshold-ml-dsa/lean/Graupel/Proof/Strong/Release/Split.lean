import Graupel.Proof.Strong.Release.Excuse
import Graupel.Statement.Strong.Release.List
import Graupel.Statement.Strong.Release.Points
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel: from the games at a true release to the packed list -/
noncomputable section
namespace Graupel.Release.Marks.Up
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Out Graupel.OneMore.Up
open Common (Tab avg avg_pure lazy_map Nothing)
open Graupel.OneMore (packing packed pack unpack advMsis dealAt)
open Graupel.Proof.Hops.Core (highOf)
open Graupel.Proof.Sign (Yields yields_recompute)
open Graupel.Control.Trace (Whole excused_of)
open Graupel.Proof.Text (map_then then_map then_assoc)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α δ X : Type} (g : (z : Oracle) → z.Ans)

/-! ## The game with the record at a fixed table -/
abbrev host := answer F T N (entries F T N)
theorem success_eq (win : List Mark → Goal (scheme F T N) α) (B : Threshold.Adversary (scheme F T N) α) :
    success F T N win C B = (lazy Oracle.dist ((fun b : Prop => decide b) <$> (play F T N C B >>= fun r => win r.2.2 r.1 r.2.1))
      (fun _ => none) true).toReal := by
  rw [lazy_map, Core.map_decide, ← law_random]; rfl
theorem fixed_success (win : List Mark → Goal (scheme F T N) α) (B : Threshold.Adversary (scheme F T N) α) :
    fixed g ((fun b : Prop => decide b) <$> (play F T N C B >>= fun r => win r.2.2 r.1 r.2.1)) true = avg (unif Key) fun ρ =>
      avg (fixed g (dealAt F T N ρ)) fun d => avg (fixed g ((B (begun F T N C d).1).serve (host F T N) ((begun F T N C d).2, [])))
        fun r => fixed g ((fun b : Prop => decide b) <$> win r.2.2 r.1 r.2.1) true := by
  have e : (fun b : Prop => decide b) <$> (play F T N C B >>= fun r => win r.2.2 r.1 r.2.1) = deal F T N >>= fun d =>
      (B (begun F T N C d).1).serve (host F T N) ((begun F T N C d).2, []) >>= fun r =>
        (fun b : Prop => decide b) <$> win r.2.2 r.1 r.2.1 := by
    simp only [play, scheme, then_map, map_then, then_assoc]; rfl
  rw [e, deal_at, then_assoc]
  refine (bind_true ..).trans (congrArg _ (funext fun ρ => ?_))
  refine (congrArg (· true) (fixed_bind g (dealAt F T N ρ) _)).trans ((bind_true ..).trans (congrArg _ (funext fun d => ?_)))
  exact (congrArg (· true) (fixed_bind ..)).trans (bind_true ..)
/-- The record changes nothing in the rest of the state. -/
theorem unrecorded (p : Prog (Move (scheme F T N)) (Moves F T N) α) (s : Conf F T N) (l) :
    fixed g (p.serve (hosting F T N call (direct F)) (s, ())) =
      (fixed g (p.serve (host F T N) (s, l))).map fun r => (r.1, r.2.1, ()) := by
  rw [serve_answer, ← serve_onto (H := host F T N) (h := (model F T N).answer) Prod.fst
    (fun x s => (Text.map_twice ..).trans (id_map _)) p (s, l), fixed_map, PMF.map_comp]
  rfl
def under : (x : Move (scheme F T N) ⊕ Empty) → Conf F T N × List Mark →
    Prog Oracle Oracle.Ans (Two (Moves F T N) Nothing x × Conf F T N × List Mark)
  | .inl x, s => host F T N x s
theorem serve_aside (ν U) (p : Prog (Move (scheme F T N) ⊕ Empty) (Two (Moves F T N) Nothing) α) (s) :
    (Prod.fst <$> p.serve (keeps ν) U).serve (host F T N) s = p.serve (under F T N) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p f ih => exact congrArg _ (funext fun b => ih b s)
  | ask x f ih =>
    rcases x with x | e
    · exact congrArg (host F T N x s >>= ·) (funext fun r => ih r.1 r.2)
    · exact e.elim
theorem serve_pass (n) (pk : PK) (p : Prog (Move (scheme F T N)) (Moves F T N) α) (s) :
    (p.serve (packing F T N n).host pk).serve (under F T N) s = (fun r => ((r.1, pk), r.2)) <$> p.serve (host F T N) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p f ih => exact congrArg _ (funext fun b => ih b s)
  | ask x f ih =>
    refine Eq.trans ?_ (then_map _ (host F T N x s) _).symm
    exact congrArg (host F T N x s >>= ·) (funext fun r => ih r.1 r.2)
theorem fixed_packed (n) (A : ManyAdversary F T N) (i s) : fixed g ((packed F T N n A i).serve (host F T N) s) =
    (fixed g ((A i).serve (host F T N) s)).map fun r =>
      (boxed r.1 (OneMore.Up.marks (fun y => g (.H y)) i.1.pk r.1.2.1 (r.1.2.2.take n)), r.2) := by
  refine (congrArg _ (serve_aside ..)).trans ?_
  refine (congrArg _ (Law.serve_bind ((A i).serve (packing F T N n).host i.1.pk) _ _)).trans ?_
  refine (congrArg (fun p => fixed g (p >>= _)) (serve_pass F T N n i.1.pk (A i) s)).trans ((congrArg _ (map_then ..)).trans
    ((fixed_bind ..).trans ?_))
  refine congrArg _ (funext fun r => ?_)
  refine (congrArg (fun p => fixed g (Prog.serve (under F T N) p r.2))
    (bind_pure ((packing F T N n).last r.1 i.1.pk)).symm).trans ?_
  exact ((yields_marked (ev := fun p => fixed g (p.serve (under F T N) r.2)) (v := fun y => g (.H y))
    (hash := fun x => call (R := Two (Moves F T N) Nothing) (Sum.inl (.oracle (.H x)))) (fun _ _ => rfl)
    n i.1.pk r.1).map (boxed r.1)) pure
theorem kept_run {P : α → Prop} {p : Prog (Move (scheme F T N)) (Moves F T N) α} (h : Leaves P p) (d) :
    ∀ r ∈ (fixed g (p.serve (host F T N) ((begun F T N C d).2, []))).support, P r.1 ∧ OneMore.Up.Kept F T N d.1 (r.2.1, ()) := fun r hr =>
  Key.serve_keeps g (kept_step F T N d.1 g) h ((begun F T N C d).2, ()) ⟨rfl, fun _ _ _ _ _ m => by
    obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e⟩ (r.1, r.2.1, ())
    (unrecorded F T N g p _ [] ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)

theorem whole_run {α : Type} (p : Prog (Move (scheme F T N)) (Moves F T N) α) (ρ) : ∀ d ∈ (fixed g (dealAt F T N ρ)).support,
    ∀ r ∈ (fixed g (p.serve (host F T N) ((begun F T N C d).2, []))).support, Whole g r.2 := fun d m => by
  simp only [dealAt, sample, call, bind, pure, Prog.bind, fixed, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := m
  exact Control.More.sure_fixed (Control.Trace.Whole.serve p _ (.start ⟨_, _, _, _⟩))
theorem decide_beyond (l f) (c : Conf F T N) : fixed g ((fun b : Prop => decide b) <$> beyondGoal F T N l f c) =
    .pure (decide (Beyond F T N g c.log l f)) := (fixed_map ..).trans ((congrArg _ (fixed_beyond ..)).trans (PMF.pure_map ..))

/-! ## Lists -/
/-- All signatures are valid and distinct, under a protected key. -/
def Listed (a : Many) (w : Log (scheme F T N)) : Prop := (∀ v ∈ a.2.2.map (Fine (fun y => g (.H y)) a.1.key a.2.1), v) ∧
  a.2.2.Nodup ∧ (model F T N).Protects w true a.1
/-- Such a list, with a point that was not picked, more signatures than released attempts, or two at one point. -/
def Wins (l : List Mark) (a : Many) (w : Log (scheme F T N)) : Prop := Listed F T N g a w ∧
  ((∃ s ∈ a.2.2, spot g a.1.key a.2.1 s ∉ pickedVal F T N g w a.2.1 l a.1) ∨ released F T N l w a.1 a.2.1 < a.2.2.length ∨
    ¬ (a.2.2.map (spot g a.1.key a.2.1)).Nodup)
variable {F T N g} in
/-- Two of the signatures have one commitment and solve MSIS, or the packed list goes beyond the released attempts. -/
theorem Wins.packed {k a w} (win : Wins F T N g k a w) (key : a.1.key = w.pub.pk) :
    let x := OneMore.Up.marks (fun y => g (.H y)) w.pub.pk a.2.1 a.2.2
    Beyond F T N g w k (boxed a x) ∨ OneMore.Up.Solves w.pub.A (OneMore.Up.gap x) := by
  obtain ⟨o, m, l⟩ := a
  obtain ⟨⟨ok, nd, prot⟩, win⟩ := win
  dsimp only at ok nd prot win key ⊢
  rw [key] at ok win
  have fine x (hx : x ∈ l) := ok _ (List.mem_map_of_mem hx)
  refine (either (pk := w.pub.pk) (a := (o, m, l)) fine nd).imp_left fun e => ⟨prot, ?_⟩
  by_cases more : released F T N k w o m < l.length
  · exact .inr (more.trans_eq e.symm)
  replace win := win.imp_right (·.resolve_left more)
  have some : l ≠ [] := by rintro rfl; simp at win
  simp only [boxed] at e ⊢
  split_ifs at e ⊢ with c
  swap; · exact (some (List.eq_nil_of_length_eq_zero (e.symm.trans (by simp [unpack])))).elim
  obtain ⟨x, hx, new⟩ := win.resolve_right (not_not.2 (by
    have := c.2
    simp only [OneMore.Up.marks, List.map_map] at this
    exact (List.nodup_map_iff_inj_on nd).2 fun a ha b hb e => (List.nodup_map_iff_inj_on nd).1 this a ha b hb
      (Games.encodings.2.1 (List.append_cancel_left e))))
  refine .inl ⟨(highOf (fun y => g (.H y)) w.pub.pk x, x), ?_, new⟩
  rw [OneMore.unpacks _ fun e he => ?_]
  · exact List.mem_map.2 ⟨_, List.mem_map_of_mem hx, rfl⟩
  · obtain ⟨_, he', rfl⟩ := List.mem_map.1 he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he'
    exact (congrArg List.length (fine y hy).1.2).trans (length_take48 _)
theorem list_le (win : List Mark → Goal (scheme F T N) Many) (sub : ∀ g l a c, Whole g (c, l) → ∃ p : Prop,
      fixed g (win l a c) = .pure p ∧ (p → Wins F T N g l a c.log))
    (n) (A : ManyAdversary F T N) (short : ∀ x, Leaves (·.2.2.length ≤ n) (A x)) :
    success F T N win C A ≤ advMsis F T N C n A + beyond F T N C (packed F T N n A) := by
  rw [beyond, success_eq, success_eq, msis_eq, add_comm, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Oracle.dist _ _ _ 1 0 fun g => ?_).trans_eq (by rw [one_mul, add_zero])
  rw [one_mul, add_zero, fixed_success, fixed_success F T N C g (beyondGoal F T N)]
  refine le_trans ?_ (add_le_add_right (bind_true ..).ge _)
  rw [← Hyb.avg_add]
  refine avg_le_avg fun ρ _ => ?_
  show _ ≤ _ + fixed g (OneMore.Up.played F T N C A (dealAt F T N ρ) >>= fun r => solving F T N n r (g (.expandA ρ))) true
  rw [OneMore.Up.played, then_assoc, fixed_bind, bind_true, ← Hyb.avg_add]
  refine avg_le_avg fun d hd => ?_
  erw [fixed_packed, avg_map, fixed_bind, bind_true, unrecorded F T N g _ _ [], avg_map, ← Hyb.avg_add]
  refine avg_le_avg fun r hr => ?_
  obtain ⟨len, kept⟩ := kept_run F T N C g (short _) d r hr
  obtain ⟨p, eq, win⟩ := sub g _ r.1 _ (whole_run F T N C g _ ρ d hd r hr)
  have two := ((yields_marked (δ := Bool) (ev := fixed g) (v := fun y => g (.H y)) (hash := OneMore.Up.ask) (fun _ _ => rfl) n
    r.2.1.log.pub.pk r.1).map fun x => decide (OneMore.Up.Solves (g (.expandA ρ)) (OneMore.Up.gap x))).fixed
  refine (congrArg (· true) ((fixed_map ..).trans ((congrArg _ eq).trans (PMF.pure_map ..)))).trans_le
    (le_of_le_of_eq ?_ (congrArg₂ (· true + · true) (decide_beyond ..) two).symm)
  by_cases yes : p
  swap; · exact le_of_eq_of_le ((congrArg (PMF.pure · true) (decide_eq_false yes)).trans (PMF.pure_apply_of_ne _ _ (by decide))) zero_le
  have pub : r.2.1.log.pub = d.1 := kept.1
  refine (PMF.coe_le_one ..).trans (((win yes).packed (pub ▸ kept.origin F T N (win yes).1.2.2)).elim
    (fun e => le_add_right ?_) fun e => le_add_left ?_) <;>
    refine ((congrArg (PMF.pure · true) (decide_eq_true ?_)).trans (PMF.pure_apply_self _)).ge
  · rw [← List.take_of_length_le len, pub] at e; exact e
  · rw [← List.take_of_length_le len] at e; exact dealt_matrix F T N g ρ d hd ▸ pub ▸ e
theorem front {ev : Prog Oracle Oracle.Ans δ → X} (u : ∀ y, Yields ev (OneMore.Up.ask y) (g (.H y))) (a : Many) :
    Yields ev (a.2.2.mapM (accepts OneMore.Up.ask 55 a.1.key a.2.1)) (a.2.2.map (Fine (fun y => g (.H y)) a.1.key a.2.1)) ∧
    Yields ev (a.2.2.mapM fun s => (fun r => r.1 ++ w1Encode r.2.1) <$> recompute OneMore.Up.ask a.1.key a.2.1 s)
      (a.2.2.map (spot g a.1.key a.2.1)) :=
  ⟨yields_mapM (yields_accepts u _ _) _, yields_mapM (fun s => (yields_recompute u _ _ s).map _) _⟩
theorem fixed_hash (l a) (c : Conf F T N) : fixed g (listGoal F T N l a c) = .pure
    (Listed F T N g a c.log ∧ ((∃ s ∈ a.2.2, ¬ Excused F T N l c.log a.1 a.2.1 s.ct) ∨
      released F T N l c.log a.1 a.2.1 < a.2.2.length ∨ ¬ (a.2.2.map (spot g a.1.key a.2.1)).Nodup)) :=
  have f := front g (ev := (fixed g : Prog _ _ Prop → _)) (fun _ _ => rfl) a
  (f.1 _).trans ((f.2 _).trans (congrArg PMF.pure (by simp only [Listed, and_assoc])))
theorem splitMore : SplitMore := fun _ F T N C => list_le F T N C _ fun g l a c _ =>
  ⟨Listed F T N g a c.log ∧ released F T N l c.log a.1 a.2.1 < a.2.2.length,
    ((front g (ev := (fixed g : Prog _ _ Prop → _)) (fun _ _ => rfl) a).1 _).trans
      (congrArg PMF.pure (by simp only [Listed, and_assoc])), .imp_right fun u => .inr (.inl u)⟩
theorem hash_le (n) (A : ManyAdversary F T N) (short : ∀ x, Leaves (·.2.2.length ≤ n) (A x)) :
    forgeList F T N C A ≤ advMsis F T N C n A + beyond F T N C (packed F T N n A) :=
  list_le F T N C _ (fun g l a c w => ⟨_, fixed_hash F T N g l a c, fun ⟨u, v⟩ => ⟨u, v.imp_left fun ⟨s, m, new⟩ =>
    ⟨s, m, fun x => new ((u.1 _ (List.mem_map_of_mem m)).1.2.symm ▸ excused_of w x)⟩⟩⟩) n A short

/-! ## Lists with invalid and repeated signatures -/
/-- What the goal by points means at the table g. -/
def Off (l : List Mark) (a : Many) (w : Log (scheme F T N)) : Prop := let ok := Fine (fun y => g (.H y)) a.1.key a.2.1
  (model F T N).Protects w true a.1 ∧ ((∃ s ∈ a.2.2, ok s ∧ spot g a.1.key a.2.1 s ∉ pickedVal F T N g w a.2.1 l a.1) ∨
    ∃ s ∈ a.2.2, ∃ s' ∈ a.2.2, ok s ∧ ok s' ∧ s ≠ s' ∧ spot g a.1.key a.2.1 s = spot g a.1.key a.2.1 s')
theorem fixed_point (l a) (c : Conf F T N) : fixed g (pointGoal F T N l a c) = .pure (Off F T N g l a c.log) := by
  have u (y) : Yields (fixed g : Prog _ _ Prop → _) (OneMore.Up.ask y) (g (.H y)) := fun _ => rfl
  refine (yields_mapM (w := fun s => (s, Fine (fun y => g (.H y)) a.1.key a.2.1 s, spot g a.1.key a.2.1 s))
    (fun s => (yields_accepts u _ _ s).bind ((yields_recompute u a.1.key a.2.1 s).bind
      (f := fun r => pure (s, Fine (fun y => g (.H y)) a.1.key a.2.1 s, r.1 ++ w1Encode r.2.1)) (.pure _))) _ _).trans ((fixed_bind ..).trans
      ((congrArg (PMF.bind · _) (fixed_picked ..)).trans ((PMF.pure_bind ..).trans (congrArg PMF.pure ?_))))
  simp only [Off, List.mem_map, exists_exists_and_eq_and]
def sieve (pk : PK) (m : Bytes) (L : List Sig) : List Sig := (L.filter fun s => decide (Fine (fun y => g (.H y)) pk m s)).dedup
theorem fixed_sifted (n) (A : ManyAdversary F T N) (i s) : fixed g ((sifted F T N n A i).serve (host F T N) s) =
    (fixed g ((A i).serve (host F T N) s)).map fun r => ((r.1.1, r.1.2.1, sieve g i.1.pk r.1.2.1 (r.1.2.2.take n)), r.2) := by
  refine (congrArg _ (serve_aside ..)).trans ?_
  refine (congrArg _ (Law.serve_bind ((A i).serve (packing F T N n).host i.1.pk) _ _)).trans ?_
  refine (congrArg (fun p => fixed g (p >>= _)) (serve_pass F T N n i.1.pk (A i) s)).trans ((congrArg _ (map_then ..)).trans
    ((fixed_bind ..).trans ?_))
  refine congrArg _ (funext fun r => ?_)
  refine (congrArg (fun p => fixed g (Prog.serve (under F T N) p r.2))
    (bind_pure ((sifting F T N n).last r.1 i.1.pk)).symm).trans ?_
  refine (((yields_mapM (fun s => (yields_accepts (ev := fun p => fixed g (p.serve (under F T N) r.2)) (v := fun y => g (.H y))
    (hash := fun x => call (R := Two (Moves F T N) Nothing) (Sum.inl (.oracle (.H x)))) (fun _ _ => rfl) i.1.pk r.1.2.1 s).map
      (·, s)) _).map _) pure).trans ?_
  simp only [sieve, List.filter_map, List.map_map, comp_def, List.map_id']
  rfl
theorem short_sifted (n) (A : ManyAdversary F T N) (x) : Leaves (·.2.2.length ≤ n) (sifted F T N n A x) := by
  have all {Q α β : Type} {R : Q → Type} (f : α → Prog Q R β) (l : List α) : Leaves (·.length = l.length) (l.mapM f) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.mapM_cons]; exact leaves_bind (leaves_true _) fun _ _ => leaves_bind ih fun _ e => congrArg (· + 1) e
  refine Key.leaves_run (P := fun _ => True) _ (fun _ => leaves_true _) (fun a _ _ => Text.leaves_then (all ..) fun m e => ?_) x
  exact (List.dedup_sublist _).length_le.trans ((List.length_map _).trans_le ((List.length_filter_le ..).trans
    (e.trans_le (List.length_take_le ..))))
/-- The goal by points on distinct valid signatures. -/
def sound (l : List Mark) : Goal (scheme F T N) Many := fun a c => do
  let ok ← a.2.2.mapM (accepts OneMore.Up.ask 55 a.1.key a.2.1)
  (((∀ v ∈ ok, v) ∧ a.2.2.Nodup) ∧ ·) <$> pointGoal F T N l a c
theorem fixed_sound (l a) (c : Conf F T N) : fixed g (sound F T N l a c) = .pure
    (((∀ v ∈ a.2.2.map (Fine (fun y => g (.H y)) a.1.key a.2.1), v) ∧ a.2.2.Nodup) ∧ Off F T N g l a c.log) :=
  ((front g (ev := (fixed g : Prog _ _ Prop → _)) (fun _ _ => rfl) a).1 _).trans
    ((fixed_map ..).trans ((congrArg _ (fixed_point ..)).trans (PMF.pure_map ..)))
theorem point_le (n) (A : ManyAdversary F T N) (short : ∀ x, Leaves (·.2.2.length ≤ n) (A x)) : forgePoints F T N C A ≤
    advMsis F T N C n (sifted F T N n A) + beyond F T N C (packed F T N n (sifted F T N n A)) := by
  refine le_trans ?_ (list_le F T N C (sound F T N) (fun g l a c _ => ⟨_, fixed_sound F T N g l a c, fun ⟨⟨ok, nd⟩, prot, u⟩ =>
    ⟨⟨ok, nd, prot⟩, u.imp (.imp fun _ v => ⟨v.1, v.2.2⟩) fun ⟨s, m, s', m', _, _, ne, e⟩ => .inr fun v =>
      ne ((List.nodup_map_iff_inj_on nd).1 v s m s' m' e)⟩⟩) n _ (short_sifted F T N n A))
  rw [forgePoints, success_eq, success_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Text.lazy_of_fixed _ fun g => ?_)
  rw [fixed_success, fixed_success]
  refine avg_le_avg fun ρ _ => avg_le_avg fun d _ => ?_
  erw [fixed_sifted, avg_map]
  refine avg_le_avg fun r hr => ?_
  obtain ⟨len, kept⟩ := kept_run F T N C g (short _) d r hr
  rw [comp_apply, fixed_map, fixed_map, fixed_point, fixed_sound, PMF.pure_map, PMF.pure_map, List.take_of_length_le len]
  refine Core.pure_le fun u => @decide_eq_true _ (propDecidable _) ?_
  obtain ⟨prot, win⟩ := @of_decide_eq_true _ (propDecidable _) u
  have mem {s} : s ∈ sieve g d.1.pk r.1.2.1 r.1.2.2 ↔ s ∈ r.1.2.2 ∧ Fine (fun y => g (.H y)) r.1.1.key r.1.2.1 s := by
    rw [kept.origin F T N prot, sieve, List.mem_dedup, List.mem_filter, decide_eq_true_iff]
  exact ⟨⟨fun _ m => let ⟨_, v, e⟩ := List.mem_map.1 m; e ▸ (mem.1 v).2, List.nodup_dedup _⟩, prot,
    win.imp (.imp fun _ v => ⟨mem.2 ⟨v.1, v.2.1⟩, v.2⟩) fun ⟨s, m, s', m', a, b, v⟩ =>
      ⟨s, mem.2 ⟨m, a⟩, s', mem.2 ⟨m', b⟩, a, b, v⟩⟩

/-! ## The strong game -/
theorem strong_le (A : StrongAdversary F T N) :
    forgeStrong F T N C A ≤ beyond F T N C (packed F T N 1 (single F T N A)) + Marked.Up.twin F T N C A := by
  rw [forgeStrong, beyond, Marked.Up.twin, success_eq, success_eq, adv_eq,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Oracle.dist _ _ _ 1 0 fun g => ?_).trans_eq (by rw [one_mul, add_zero])
  rw [one_mul, add_zero, fixed_success, fixed_success F T N C g (beyondGoal F T N), fixed_game,
    ← Hyb.avg_add]
  refine avg_le_avg fun ρ _ => ?_
  rw [← Hyb.avg_add]
  refine avg_le_avg fun d hd => ?_
  erw [fixed_packed, avg_map, unrecorded F T N g _ _ [], avg_map]
  unfold single
  erw [Text.serve_map, fixed_map, avg_map, ← Hyb.avg_add]
  refine avg_le_avg fun r hr => (Marked.Up.either_le g _ _).trans (add_le_add_left ?_ _)
  obtain ⟨-, kept⟩ := kept_run F T N C g (leaves_true _) d r hr
  have whole := whole_run F T N C g _ ρ d hd r hr
  have ora {δ : Type} (y) : Yields (fixed g : Prog _ _ δ → _) (OneMore.Up.ask y) (g (.H y)) := fun _ => rfl
  obtain ⟨⟨⟨o, m, x⟩, x'⟩, s, k⟩ := r
  let v (y : Bytes) : Out := g (.H y)
  let win : Prop := (Fine v o.key m x ∧ (model F T N).Protects s.log (strictAt 4) o) ∧ ¬ Excused F T N k s.log o m x.ct
  have one : fixed g ((fun b : Prop => decide b) <$> unmarked F T N k ⟨o, m, x⟩ s) = .pure (@decide win (propDecidable _)) :=
    ((((yields_accepts (δ := Bool) ora o.key m x).bind (f := fun a => pure (a ∧ (model F T N).Protects s.log (strictAt 4) o))
      (.pure _)).bind (f := fun a => pure (a ∧ ¬ Excused F T N k s.log o m x.ct)) (.pure win)).map fun b : Prop => decide b).fixed
  refine (congrArg (· true) one).trans_le ?_
  by_cases w : win
  swap; · rw [@decide_eq_false _ (propDecidable _) w]; exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by decide)) zero_le
  obtain ⟨⟨ok, prot⟩, new⟩ := w
  rw [kept.origin F T N prot] at ok
  refine (PMF.coe_le_one ..).trans ((congrArg (· true) (decide_beyond ..)).trans ((congrArg (PMF.pure · true) (decide_eq_true
    ⟨prot, .inl ⟨(Core.highOf v d.1.pk x, x), ?_, fun u => new ?_⟩⟩)).trans (PMF.pure_apply_self _))).ge
  swap
  · rw [show s.log.pub = d.1 from kept.1] at u
    exact ok.1.2.symm ▸ excused_of whole u
  show _ ∈ unpack (ite _ (pack [(Core.highOf v d.1.pk x, x)]) _)
  rw [if_pos ⟨fun e he => by obtain rfl := List.mem_singleton.1 he; exact ok, List.nodup_singleton _⟩, OneMore.unpacks _ fun e he => by
    obtain rfl := List.mem_singleton.1 he; exact (congrArg List.length ok.1.2).trans (length_take48 _)]
  exact List.mem_singleton_self _
open Graupel.Marked.Up in
theorem splitStrong : SplitStrong := fun _ F T N C A v M gains sends => by
  have own := (tools.owns _ _ _ _ _ _ _ _ (reader F T N C) Move.isOracle (onSide Out.Mu.isHO) A M sends).1 _ _
    (steps_reader F T N C)
  have clash := (((tools.collides _ _ _ _ (reader F T N C) Move.isOracle Out.Mu.isHO A).2 v 1 (2 ^ 14 * (M + 2))
    (profile_reader F T N C) gains).1 (Fin 48 → Fin 256) heads (1 / 2 ^ 384) (by positivity) (spread_reader F T N C)).1 own
  exact (Up.strong_le F T N C A).trans ((add_le_add_right ((twin_le F T N C A).trans (add_le_add_right clash _)) _).trans_eq
    (add_comm ..))
end Graupel.Release.Marks.Up
