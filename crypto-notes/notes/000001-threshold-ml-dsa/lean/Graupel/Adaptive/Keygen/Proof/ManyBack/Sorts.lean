import Graupel.Adaptive.Keygen.Proof.ManyBack.Sorts.Lower
import Graupel.Adaptive.Keygen.Proof.Back.Gathers.Sum
import Graupel.Adaptive.Keygen.Proof.Splits
/-! # The pairs of a party and a run lie inside the runs for each number of a session -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyBack.Number
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Trapdoor Echo Coins)
open Graupel.Keygen.Whole (Names Made Padded Halves Public Stream lead)
open Graupel.Keygen.Whole.Mirror (map_same bind_same of_left with_left)
open Net (Seat Base World)
open Many (Falls Target)
open scoped ENNReal
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {P : Public}
  {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {s : Crs (Base N)} {π : Trapdoor (Base N)} {τ : Type} {g : Host T N F τ}
  {pick pick' : ℕ → Net.Digest N → Prop}

/-! ## The hosts -/
abbrev Inner (N : ℕ) (D : Tape) (τ : Type) := Tab (fun _ : Look => Padded) × (NetBack.Stage N D × Option (Net.Digest N)) × τ
variable (loads D n P d b o s π g pick) in
def inner : (x : Focus T N F ⊕ Look) → Inner N D τ → PMF (Two (Focus.Ans T N D F) (fun _ => Padded) x × Inner N D τ) :=
  under (under g (answer T N loads D F n P d b o s π (fun _ => True) pick)) (keeps fun _ => unif Padded)
variable (loads D c n P d b o s π g pick) in
def outer : (x : Move T N F) → Book T N loads D F c × Inner N D τ → PMF (x.Ans T N D F × Book T N loads D F c × Inner N D τ) :=
  under (inner loads D n P d b o s π g pick) (sorting T N loads D F c)
/-- The calls that do not read the choice of the session, and those that also ask for no fall. -/
def Blind : Focus T N F ⊕ Look → Prop | .inl (.inr _) => False | .inl (.inl (.inl (.pass _))) => False | _ => True
def Calm (x : Focus T N F ⊕ Look) : Prop := Blind x ∧ ∀ i, x ≠ .inl (.inl (.inl (.base (.fall i))))
theorem inner_left (x) (v : Inner N D τ) : inner loads D n P d b o s π g pick (.inl x) v =
    (lawWith g (answer T N loads D F n P d b o s π (fun _ => True) pick x v.2.1) v.2.2).map fun r => (r.1.1, v.1, r.1.2, r.2) := by
  simp only [inner, under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem answer_blind {x : Net.Move T N F ⊕ Pads.Edge} (e : Blind (.inl (.inl x))) (u) : answer T N loads D F n P d b o s π (fun _ => True) pick (.inl x) u =
    (fun r => (r.1, r.2, u.2)) <$> NetBack.answer T N loads D F n P d b o s π (fun _ => True) x u.1 := by
  rcases x with (_ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact e.elim
theorem inner_same (x) (v : Inner N D τ) (e : Blind x) : inner loads D n P d b o s π g pick x v = inner loads D n P d b o s π g pick' x v := by
  rcases x with (x | x) | z
  · rw [inner_left, inner_left, answer_blind e, answer_blind e]
  · exact e.elim
  · simp only [inner, under, keeps]
    split <;> simp only [lawWith_map, lawWith_sample, lawWith_pure]
/-- What a step below keeps. -/
def Held (n : ℕ) (i : Option Party) (v v' : Inner N D τ) : Prop := Kept n i v.2.1.1 v'.2.1.1 ∧ v'.2.1.2 = v.2.1.2
theorem inner_held (x) (v : Inner N D τ) (e : Blind x) : ∀ r ∈ (inner loads D n P d b o s π g pick x v).support,
    Held n ((x.getLeft?.bind Sum.getLeft?).bind named) v r.2 := fun r m => by
  rcases x with (x | x) | z
  · rw [inner_left, answer_blind e] at m
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
    exact ⟨answer_kept x _ _ z hz, rfl⟩
  · exact e.elim
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    have : y.2 = v.2 := by
      simp only [keeps] at hy
      split at hy
      · rw [mem_lawWith_pure.1 hy]
      · obtain ⟨_, q, rfl⟩ := mem_lawWith_map.1 hy; exact (mem_lawWith_sample.1 q).2
    exact ⟨by rw [show ((y.1.1, y.1.2, y.2) : _ × Inner N D τ).2.2 = v.2 from this]; exact ⟨fun e => ⟨List.Subset.refl _, e⟩, .of_eq rfl⟩,
      congrArg (·.1.2) this⟩
theorem Held.trans {i} {v v' v'' : Inner N D τ} (e : Held n i v v') (e' : Held n none v' v'') : Held n i v v'' :=
  ⟨⟨fun q => let ⟨a, u⟩ := e.1.1 q; let ⟨a', u'⟩ := e'.1.1 u; ⟨List.Subset.trans a a', u'⟩, e.1.2.1.trans e'.1.2.1,
    fun j m => e.1.2.2 j ((e'.1.2.2 j m).resolve_right nofun)⟩, e'.2.trans e.2⟩
theorem calm_held {α : Type} {p : Outer T N D F α} (e : Uses Calm p) (v : Inner N D τ) :
    ∀ r ∈ (lawWith (inner loads D n P d b o s π g pick) p v).support, Held n none v r.2 := by
  refine e.keeps (I := Held n none v) (fun x v' ok i r m => i.trans ?_) ⟨⟨fun e => ⟨List.Subset.refl _, e⟩, .of_eq rfl⟩, rfl⟩
  have := inner_held x v' ok.1 r m
  rcases x with ((((_ | _ | _ | _) | _ | _ | _ | _ | _) | _) | _) | _ <;> first | exact this | exact (ok.2 _ rfl).elim

/-! ## The layer's calls -/
theorem move_calm {x : Net.Move T N F} (a : ∀ y, x ≠ .pass y) (e : ∀ i, x ≠ .base (.fall i)) : Uses Calm (move T N D F x) :=
  .call ⟨by cases x <;> first | trivial | exact (a _ rfl).elim, fun i q => e i (by cases q; rfl)⟩
theorem down_calm {α : Type} (p : Keygen.Code α) : Uses Calm (down T N D F p) :=
  (Uses.all p).via fun z _ => by cases z <;> exact move_calm nofun nofun
theorem Uses.blind {α : Type} {p : Outer T N D F α} (e : Uses Calm p) : Uses Blind p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (e b)
  | ask x k ih => exact ⟨e.1.1, fun v => ih v (e.2 v)⟩
/-- The digest of each session, and whether it is a chosen one. -/
def marks (B : Book T N loads D F c) : List (Net.Digest N × Bool) := B.2.1.map fun u => (u.1, u.2.isNone)
theorem sorting_calm {x : Move T N F} (a : ∀ i, x ≠ .inl (.fall i)) (e : ∀ y, x ≠ .inl (.pass y)) (B : Book T N loads D F c) :
    Uses Calm (sorting T N loads D F c x B) ∧ ∀ {σ : Type} (H : (x : Focus T N F ⊕ Look) → σ → PMF (_ × σ)) t,
      ∀ r ∈ (lawWith H (sorting T N loads D F c x B) t).support, r.1.2.1 = B.1 ∧ marks r.1.2 = marks B := by
  obtain ⟨L, S, l⟩ := B
  have inside (j : ℕ) (y : Pads.Call T N F) (u : Many.Later T N loads D F c × Pads.Cover) : Uses Calm ((Pads.answer T N D F Pads.Cover.fell y u.2).serve (fun
      | .inl (.inl y), a => down T N D F ((host T N loads D F c).answer y a) | .inl (.inr _), a => pure ((), a)
      | .inr z, a => (·, a) <$> call (Sum.inr (j, z))) u.1 : Outer T N D F _) := (Uses.all _).serve (fun y a _ => by
    rcases y with (y | y) | y
    exacts [down_calm _, trivial, (Uses.call ⟨trivial, nofun⟩).map]) _
  have still {α : Type} {p : Outer T N D F α} {f : α → x.Ans T N D F} (u : Uses Calm p) : Uses Calm ((fun a => (f a, L, S, l)) <$> p) ∧
      ∀ {σ : Type} (H : (x : Focus T N F ⊕ Look) → σ → PMF (_ × σ)) t, ∀ r ∈ (lawWith H ((fun a => (f a, L, S, l)) <$> p :
        Outer T N D F (_ × Book T N loads D F c)) t).support, r.1.2.1 = L ∧ marks r.1.2 = marks (L, S, l) :=
    ⟨u.map, fun H t r m => by obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 m; exact ⟨rfl, rfl⟩⟩
  rcases x with (z | i | ⟨j, y⟩ | j | ⟨j, i, r, held⟩ | ⟨q, y⟩ | y | j) | ⟨j, z⟩
  · exact still (down_calm _)
  · exact (a i rfl).elim
  · simp only [sorting]
    rcases run : S[j]?.filter fun _ => ∀ i, y ≠ .fall i with _ | ⟨u, _ | v⟩
    · exact still (p := pure none) (f := id) trivial
    · exact still (move_calm nofun fun i q => of_decide_eq_true (Option.mem_filter_iff.1 run).2 i (by cases q; rfl))
    refine ⟨(inside ..).map, fun H t r m => ?_⟩
    obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 m
    obtain ⟨lt, q⟩ := List.getElem?_eq_some_iff.1 (Option.mem_filter_iff.1 run).1
    refine ⟨rfl, ?_⟩
    simp only [marks, List.map_set]
    exact (congrArg _ (by rw [List.getElem_map, q]; rfl)).trans (List.set_getElem_self (by simpa using lt))
  · exact still (move_calm nofun nofun)
  · exact still (move_calm nofun nofun)
  · exact still (move_calm nofun nofun)
  · exact (e y rfl).elim
  · exact still (move_calm nofun nofun)
  · simp only [sorting]
    rcases S[j]? with _ | ⟨u, _ | v⟩
    · exact still (p := pure none) (f := id) trivial
    · exact still (.call ⟨trivial, nofun⟩)
    · exact still (inside ..)
theorem fall_blind (i) (B : Book T N loads D F c) : Uses Blind (sorting T N loads D F c (.inl (.fall i)) B) := by
  obtain ⟨L, S, l⟩ := B
  simp only [sorting]
  split_ifs
  · refine (Uses.call trivial).bind fun z => Uses.map (.list (fun u => ?_) _)
    rcases u with ⟨_, _ | a⟩
    exacts [trivial, (down_calm _).blind.map]
  · trivial
theorem fall_held (i) (B : Book T N loads D F c) (v : Inner N D τ) : ∀ r ∈ (lawWith (inner loads D n P d b o s π g pick)
    (sorting T N loads D F c (.inl (.fall i)) B) v).support, marks r.1.2 = marks B ∧ (r.1.2.1 = B.1 ∧ r.2 = v ∨
      Falls T N B.1 i ∧ r.1.2.1 = B.1 ++ [i] ∧ Held n (some i) v r.2) := fun r m => by
  obtain ⟨L, S, l⟩ := B
  simp only [sorting] at m
  split_ifs at m with q
  swap
  · rw [show r = _ from mem_lawWith_pure.1 m]; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨z, hz, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 m
  rw [move, lawWith_call] at hz
  refine ⟨(List.map_map ..).trans (mem_list (g := fun u => (u.1, u.2.isNone)) (fun u t r m => ?_) S _ y hy), .inr ⟨q, rfl,
    (inner_held (.inl (.inl (.inl (.base (.fall i))))) v trivial z hz).trans (calm_held (.list (fun u => ?_) _) _ y hy)⟩⟩
  · rcases u with ⟨_, _ | a⟩
    · rw [show r = _ from mem_lawWith_pure.1 m]; rfl
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 m; rfl
  · rcases u with ⟨_, _ | a⟩
    exacts [trivial, (down_calm _).map]
theorem pass_law (y) (B : Book T N loads D F c) (v : Inner N D τ) : lawWith (inner loads D n P d b o s π g pick)
    (sorting T N loads D F c (.inl (.pass y)) B) v = if y ∉ B.2.1.map (·.1) ∧ v.2.1.1.world.Tagged v.2.1.1.desk.fallen .final y then
      if pick B.2.1.length y then (inner loads D n P d b o s π g pick (.inl (.inl (.inl (.pass y)))) v).map fun r =>
        ((some B.2.2, B.1, B.2.1 ++ [(y, none)], B.2.2), r.2)
      else (lawWith (inner loads D n P d b o s π g pick) (down T N D F (Many.opening T N loads D F c B.1 (v.2.1.1.world.rows s y))) v).map fun r =>
        ((some r.1.1, B.1, B.2.1 ++ [(y, some (r.1.2, cover B.1.toFinset))], B.2.2), r.2)
    else .pure ((none, B), v) := by
  obtain ⟨L, S, l⟩ := B
  simp only [sorting]
  by_cases a : y ∈ S.map (·.1)
  · rw [if_pos a, if_neg fun q => q.1 a]; rfl
  rw [if_neg a, lawWith_call_seq, inner_left, answer, lawWith_pure, PMF.pure_map, PMF.pure_bind, side]
  simp only [a, not_false_eq_true, true_and]
  split_ifs
  · exact (lawWith_map ..).trans (congrArg _ (lawWith_call ..))
  · exact lawWith_map ..
  · rfl
theorem pass_inner (y) (v : Inner N D τ) (q : ∃ j, pick j y) : inner loads D n P d b o s π g pick (.inl (.inl (.inl (.pass y)))) v =
    (lawWith g (NetBack.answer T N loads D F n P d b o s π (fun _ => True) (.inl (.pass y)) v.2.1.1) v.2.2).map fun r =>
      ((), v.1, (r.1.2, if r.1.2.world.passed ∧ ¬ v.2.1.1.world.passed then some y else v.2.1.2), r.2) := by
  rw [inner_left, answer, if_pos q, lawWith_map, PMF.map_comp]; rfl

/-! ## What the run for a pair keeps -/
variable (n) in
structure Good (h : Seat N) (m : ℕ) (z : Book T N loads D F c × Inner N D τ) : Prop where
  ended : Ended n z.2.2.1.1.world
  few : z.1.1.length < T
  fallen : ∀ j ∈ z.2.2.1.1.desk.fallen, j ∈ z.1.1
  nodup : ((marks z.1).map (·.1)).Nodup
  tagged : ∀ u ∈ marks z.1, (h.party ∉ z.2.2.1.1.desk.fallen → (h, .final, u.1) ∈ z.2.2.1.1.world.tags) ∧ (u.2 → Target N h m u.1)
  chosen : ∀ y ∈ z.2.2.1.2, Target N h m y
variable {h : Seat N} {m : ℕ}
theorem Good.held {B B' : Book T N loads D F c} {v v' : Inner N D τ} {i} (e : Good n h m (B, v)) (k : Kept n i v.2.1.1 v'.2.1.1)
    (few : B'.1.length < T) (sub : ∀ j, j ∈ B.1 ∨ i = some j → j ∈ B'.1) (chosen : ∀ y ∈ v'.2.1.2, Target N h m y)
    (more : marks B' = marks B ∨ ∃ y, ∃ q : Bool, marks B' = marks B ++ [(y, q)] ∧ y ∉ (marks B).map (·.1) ∧
      v.2.1.1.world.Tagged v.2.1.1.desk.fallen .final y ∧ (q → Target N h m y)) : Good n h m (B', v') := by
  obtain ⟨tags, ended⟩ := k.1 e.ended
  have old (u) (q : u ∈ marks B) : (h.party ∉ v'.2.1.1.desk.fallen → (h, .final, u.1) ∈ v'.2.1.1.world.tags) ∧ (u.2 → Target N h m u.1) :=
    ⟨fun a => tags ((e.tagged u q).1 fun a' => a (k.2.1 a')), (e.tagged u q).2⟩
  refine ⟨ended, few, fun j q => sub j ((k.2.2 j q).imp_left (e.fallen j)), ?_, ?_, chosen⟩ <;> rcases more with q | ⟨y, q, a, new, t, u⟩
  · exact q ▸ e.nodup
  · rw [a, List.map_append]
    exact List.nodup_append.2 ⟨e.nodup, List.nodup_singleton _, fun _ p _ p' => by cases List.mem_singleton.1 p'; rintro rfl; exact new p⟩
  · exact q ▸ old
  · rw [a]
    exact fun x p => (List.mem_append.1 p).elim (old x) fun p => by
      cases List.mem_singleton.1 p; exact ⟨fun a => tags (t h fun a' => a (k.2.1 a')), u⟩
theorem marks_fst (B : Book T N loads D F c) : (marks B).map (·.1) = B.2.1.map (·.1) := List.map_map ..
theorem moves (x : Move T N F) (z : Book T N loads D F c × Inner N D τ) : ∀ r ∈ (outer loads D c n P d b o s π g (fun _ => Target N h m) x z).support,
    marks z.1 <+: marks r.2.1 ∧ (Good n h m z → Good n h m r.2) := fun r q => by
  obtain ⟨B, v⟩ := z
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 q
  by_cases a : ∃ i, x = .inl (.fall i)
  · obtain ⟨i, rfl⟩ := a
    obtain ⟨same, ⟨u, u'⟩ | ⟨f, u, k⟩⟩ := fall_held i B v y hy
    · exact ⟨same ▸ List.prefix_rfl, fun e => e.held (i := none) (u' ▸ ⟨fun e => ⟨List.Subset.refl _, e⟩, .of_eq rfl⟩) (u ▸ e.few)
        (fun j p => u ▸ p.resolve_right nofun) (u' ▸ e.chosen) (.inl same)⟩
    · exact ⟨same ▸ List.prefix_rfl, fun e => e.held k.1 (by rw [u]; simpa using f.2.2)
        (fun j p => u ▸ List.mem_append.2 (p.imp_right fun p => by cases p; exact List.mem_singleton_self _)) (k.2 ▸ e.chosen) (.inl same)⟩
  by_cases a' : ∃ y, x = .inl (.pass y)
  swap
  · obtain ⟨calm, keep⟩ := sorting_calm (fun i e => a ⟨i, e⟩) (fun i e => a' ⟨i, e⟩) B
    obtain ⟨u, same⟩ := keep _ _ y hy
    have k := calm_held calm v y hy
    exact ⟨same ▸ List.prefix_rfl, fun e => e.held k.1 (u ▸ e.few) (fun j p => u ▸ p.resolve_right nofun) (k.2 ▸ e.chosen) (.inl same)⟩
  obtain ⟨u, rfl⟩ := a'
  rw [pass_law] at hy
  split_ifs at hy with l t
  · rw [pass_inner _ _ ⟨0, t⟩, PMF.map_comp] at hy
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    have more : marks (T := T) (F := F) (loads := loads) (D := D) (c := c) (B.1, B.2.1 ++ [(u, none)], B.2.2) = marks B ++ [(u, true)] := List.map_append ..
    refine ⟨more ▸ List.prefix_append .., fun e => e.held (answer_kept _ _ _ w hw) e.few (fun j p => p.resolve_right nofun) (fun y p => ?_)
      (.inr ⟨u, true, more, marks_fst B ▸ l.1, l.2, fun _ => t⟩)⟩
    dsimp only [comp_apply] at p
    split_ifs at p
    exacts [by cases p; exact t, e.chosen y p]
  · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    have k := calm_held (down_calm _) v w hw
    have more : marks (T := T) (F := F) (loads := loads) (D := D) (c := c) (B.1, B.2.1 ++ [(u, some (w.1.2, cover B.1.toFinset))], B.2.2) =
      marks B ++ [(u, false)] := List.map_append ..
    exact ⟨more ▸ List.prefix_append .., fun e => e.held k.1 e.few (fun j p => p.resolve_right nofun) (k.2 ▸ e.chosen)
      (.inr ⟨u, false, more, marks_fst B ▸ l.1, l.2, nofun⟩)⟩
  · rw [(PMF.mem_support_pure_iff ..).1 hy]; exact ⟨List.prefix_rfl, id⟩

/-! ## The two choices -/
/-- A session with a number other than k is a chosen one, or the session with number k is not. -/
def Off (k : ℕ) (B : Book T N loads D F c) : Prop := ∃ (j : ℕ) (u : _), (marks B)[j]? = some u ∧ (u.2 ↔ j ≠ k)
theorem both (k : ℕ) (x : Move T N F) (z : Book T N loads D F c × Inner N D τ) : Coupled (fun r r' => Off k r.2.1 ∨ r = r') 1 0
    (outer loads D c n P d b o s π g (fun _ => Target N h m) x z) (outer loads D c n P d b o s π g (fun j _ => j = k) x z) := by
  obtain ⟨B, v⟩ := z
  have same {α : Type} {p : PMF α} {Rel : α → Prop} : Coupled (fun r r' => Rel r ∨ r = r') 1 0 p p := fun G G' _ le => by
    rw [one_mul, add_zero]; exact mean_mono _ fun r _ => le r r (.inr rfl)
  by_cases a' : ∃ y, x = .inl (.pass y)
  swap
  · have blind : Uses Blind (sorting T N loads D F c x B) := by
      by_cases a : ∃ i, x = .inl (.fall i)
      · obtain ⟨i, rfl⟩ := a; exact fall_blind i B
      · exact (sorting_calm (fun i e => a ⟨i, e⟩) (fun i e => a' ⟨i, e⟩) B).1.blind
    simp only [outer, under]
    rw [blind.same inner_same]
    exact same
  obtain ⟨u, rfl⟩ := a'
  have len : (marks B).length = B.2.1.length := List.length_map ..
  have off {q w} (e : Option.isNone w ↔ B.2.1.length ≠ k) : Off k (T := T) (F := F) (loads := loads) (D := D) (c := c) (B.1, B.2.1 ++ [(u, w)], q) :=
    ⟨B.2.1.length, (u, w.isNone), by rw [marks, List.map_append, ← List.length_map, List.map_singleton, List.getElem?_concat_length], e⟩
  simp only [outer, under]
  rw [pass_law, pass_law]
  split_ifs with l t t' t'
  · rw [pass_inner _ _ ⟨0, t⟩, pass_inner _ _ ⟨k, rfl⟩]; exact same
  · refine of_left _ fun r q _ => .inl ?_
    rw [PMF.map_comp] at q
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 q
    exact off (iff_of_true rfl t')
  · refine of_left _ fun r q _ => .inl ?_
    rw [PMF.map_comp] at q
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 q
    exact off (iff_of_false nofun (not_not.2 t'))
  · rw [(down_calm _).blind.same inner_same]; exact same
  · exact same

/-! ## Whole runs -/
variable (ψ : Forgery types → τ → ℝ≥0∞)
/-- The verdict at the end of a run, for the test keep. -/
def closing (keep : Finset Party → Option (Net.Digest N) → Prop) (r : (ℕ × Forgery types) × Book T N loads D F c × Inner N D τ) : ℝ≥0∞ :=
  let f := if ∃ y, r.2.1.2.1[r.1.1]? = some (y, none) then r.1.2 else { r.1.2 with sig := ⟨[], 0, fun _ => false⟩ }
  ψ (if ¬ r.2.2.2.1.1.lost ∧ keep r.2.2.2.1.1.desk.fallen r.2.2.2.1.2 then f else { f with sig := ⟨[], 0, fun _ => false⟩ }) r.2.2.2.2
variable {ψ} (one : ∀ f t, ψ f t ≤ 1) (spoilt : ∀ (f : Forgery types) t, ψ { f with sig := ⟨[], 0, fun _ => false⟩ } t = 0)
  (room : T ≤ N) (most : N ≤ 128) (A : Prog (Move T N F) (Move.Ans T N D F) (ℕ × Forgery types)) {z : Book T N loads D F c × Inner N D τ}
include spoilt room most in
theorem has_number {r : (ℕ × Forgery types) × Book T N loads D F c × Inner N D τ} (e : Good n h m r.2) :
    closing ψ (fun C y => lead N C = h.party ∧ y.isSome) r ≤
      ∑ k ∈ range n, ind (¬ Off k r.2.1) * closing ψ (fun C y => lead N C = h.party ∧ y.isSome) r := by
  by_cases a : (¬ r.2.2.2.1.1.lost ∧ lead N r.2.2.2.1.1.desk.fallen = h.party ∧ r.2.2.2.1.2.isSome) ∧ ∃ y, r.2.1.2.1[r.1.1]? = some (y, none)
  swap
  · refine le_of_eq_of_le ?_ zero_le
    unfold closing
    dsimp only
    split_ifs with p q
    exacts [(a ⟨p, q⟩).elim, spoilt .., spoilt .., spoilt ..]
  obtain ⟨⟨-, lead', -⟩, y, here⟩ := a
  have few : #r.2.2.2.1.1.desk.fallen < T :=
    ((card_le_card fun j q => List.mem_toFinset.2 (e.fallen j q)).trans (List.toFinset_card_le _)).trans_lt e.few
  have safe : h.party ∉ r.2.2.2.1.1.desk.fallen := (Plays.mem_honest.1 (lead' ▸ (Plays.lead_mem room most few).1)).2
  have mark : (marks r.2.1)[r.1.1]? = some (y, true) := by rw [marks, List.getElem?_map, here]; rfl
  have lt : r.1.1 < n := (List.getElem?_eq_some_iff.1 mark).1.trans_le ((List.length_map ..).symm.trans_le (e.ended.count e.nodup fun x q => by
    obtain ⟨u, q', rfl⟩ := List.mem_map.1 q; exact (e.tagged u q').1 safe))
  refine le_trans ?_ (single_le_sum (f := fun k => ind (¬ Off k r.2.1) * closing ψ (fun C y => lead N C = h.party ∧ y.isSome) r)
    (fun _ _ => zero_le) (mem_range.2 lt))
  rw [ind_pos, one_mul]
  rintro ⟨j, u, at', q⟩
  by_cases same : j = r.1.1
  · subst same; cases mark.symm.trans at'; exact q.1 rfl rfl
  have a := e.tagged u (List.mem_of_getElem? at')
  have a' := e.tagged _ (List.mem_of_getElem? mark)
  have eq : u.1 = y := e.ended.unique (a.2 (q.2 same)) (a'.2 rfl) (a.1 safe) (a'.1 safe)
  refine same ((List.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.1 at').1) e.nodup).1 ?_)
  rw [List.getElem?_map, List.getElem?_map, at', mark, Option.map_some, eq]; rfl
include one spoilt room most in
theorem pair_le (e : Good n h m z) : mean (lawWith (outer loads D c n P d b o s π g fun _ => Target N h m) A z)
    (closing ψ fun C y => lead N C = h.party ∧ y.isSome) ≤ ∑ k ∈ range n, mean (lawWith (outer loads D c n P d b o s π g fun j _ => j = k) A z)
      fun r => ind (lead N r.2.2.2.1.1.desk.fallen = h.party ∧ ∃ y ∈ r.2.2.2.1.2, Target N h m y) * closing ψ (fun _ _ => True) r := by
  have good := lawWith_inv (h := outer loads D c n P d b o s π g fun _ => Target N h m) (Inv := Good n h m)
    (fun x z e r q => (moves x z r q).2 e) A e
  refine (mean_mono _ fun r q => has_number spoilt room most (good r q)).trans ((mean_sum ..).trans_le (sum_le_sum fun k _ => ?_))
  have run := Keygen.Whole.Mirror.run (Lost := fun z : Book T N loads D F c × Inner N D τ => Off k z.1) (Rel := Eq)
    (fun x z ⟨j, u, at', q⟩ r p => ⟨j, u, by
      obtain ⟨l, e⟩ := (moves (h := h) (m := m) x z r p).1
      rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 at').1, at'], q⟩)
    (h' := outer loads D c n P d b o s π g fun j _ => j = k) (fun x z _ e => by
      subst e
      exact (both k x z).mono (fun r r' q => q.imp_right fun q => ⟨congrArg _ q, congrArg _ q⟩) le_rfl le_rfl) A (s := z) rfl
  refine (with_left run good _ _ (fun _ => mul_le_one' (ind_le_one _) (one ..)) ?_).trans_eq (by rw [one_mul, add_zero])
  rintro ⟨f, z⟩ ⟨_, _⟩ ⟨e, off | ⟨rfl, rfl⟩⟩
  · exact (mul_eq_zero_of_left (ind_neg (not_not.2 off)) _).le.trans zero_le
  refine (mul_le_of_le_one_left' (ind_le_one _)).trans ?_
  unfold closing
  dsimp only
  by_cases p : ¬ z.2.2.1.1.lost ∧ lead N z.2.2.1.1.desk.fallen = h.party ∧ z.2.2.1.2.isSome
  · obtain ⟨y, q⟩ := Option.isSome_iff_exists.1 p.2.2
    rw [if_pos p, if_pos (show ¬ z.2.2.1.1.lost ∧ True from ⟨p.1, trivial⟩), ind_pos ⟨p.2.1, y, q, e.chosen y q⟩, one_mul]
  · rw [if_neg p, spoilt]; exact zero_le
include most in
theorem one_pair (C : Finset Party) (y : Option (Net.Digest N)) :
    ∑ h : Seat N with h.val < T, ∑ m ∈ range n, ind (lead N C = h.party ∧ ∃ x ∈ y, Target N h m x) ≤ 1 := by
  rw [← sum_product']
  by_cases a : ∃ p : Seat N × ℕ, lead N C = p.1.party ∧ ∃ x ∈ y, Target N p.1 p.2 x
  swap
  · exact (sum_eq_zero fun p _ => ind_neg fun q => a ⟨p, q⟩).trans_le zero_le
  obtain ⟨p, l, x, hx, r, last, u⟩ := a
  refine (sum_le_sum fun q _ => ind_mono (p' := q = p) ?_).trans ?_
  · rintro ⟨l', x', hx', r', last', u'⟩
    cases hx.symm.trans hx'
    cases last.symm.trans last'
    have : q.1 = p.1 := Net.party_inj most (l'.symm.trans l)
    exact Prod.ext this (Sum.inl.inj ((this ▸ u').symm.trans u))
  · by_cases q : p ∈ ({h : Seat N | h.val < T} : Finset (Seat N)) ×ˢ range n
    · rw [sum_eq_single_of_mem p q fun _ _ e => ind_neg e]; exact ind_le_one _
    · exact (sum_eq_zero fun _ e => ind_neg fun u : _ = p => q (u ▸ e)).trans_le zero_le
include one spoilt room most in
theorem pairs_le (e : ∀ h m, Good n h m z) : ∑ h : Seat N with h.val < T, ∑ m ∈ range n,
    mean (lawWith (outer loads D c n P d b o s π g fun _ => Target N h m) A z) (closing ψ fun C y => lead N C = h.party ∧ y.isSome) ≤
      ∑ k ∈ range n, mean (lawWith (outer loads D c n P d b o s π g fun j _ => j = k) A z) (closing ψ fun _ _ => True) := by
  refine (sum_le_sum fun h _ => sum_le_sum fun m _ => pair_le one spoilt room most A (e h m)).trans ?_
  simp only [sum_comm (t := range n) (f := fun m k => mean (lawWith (outer loads D c n P d b o s π g fun j _ => j = k) A z) _)]
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  simp only [← mean_sum, ← sum_mul]
  exact mean_mono _ fun r _ => mul_le_of_le_one_left' (one_pair most ..)
end Graupel.Adaptive.Keygen.ManyBack.Number

namespace Graupel.Adaptive.Keygen.ManyBack
open Classical Finset Function Common
open Number (closing)
open Back.Gather (low worth_aside)
attribute [local irreducible] Back.exact Back.publics Back.offset in
theorem sorts : Sorts := fun T N loads D E F c n A κ U u t s π pos room most _ => by
  let g := under (low U) (keeps (laws (fun _ : Pads.Edge => unif Keygen.Whole.Padded)
    fun _ : Moulin.Engine.Echo × Net.Digest N => unif (Moulin.Engine.Coins (Net.Base N))))
  have eq (pick keep) : U.worth (dummy T N loads D F c n s π (fun _ => True) pick keep κ A (t, fun _ => none)) u =
      mean (Back.publics t) fun P => mean (unif _) fun β => mean (unif _) fun k => mean (unif _) fun k' =>
        mean (lawWith g ((Back.rounding κ.s).elim (pure none) fun x => call (Sum.inl (Sum.inl (Sum.inr x))) : NetBack.Under T N F _)
          (fun _ => none, fun _ => none, u)) fun r => mean (Back.fitted D) fun y => mean (unif _) fun x =>
          let o := Back.offset P (Back.moved t.A t.t κ.s)
          mean (lawWith (Number.outer loads D c n P ⟨κ, β, P.coin, k, k'⟩ (r.1.getD 0) o s π g pick) (A s) (([], [], []), fun _ => none,
            (⟨⟨fun _ => [], [], fun _ => [], false⟩, fun _ => [], .start (Back.carrier N o), 0, 0,
              ⟨fun j => (y j).2, .start (fun j => (y j).1) x 0, ∅⟩, false⟩, none), r.2)) (closing (fun f v => U.wins f v.2.2) keep) := by
    refine (worth_aside ..).trans ((mean_lawWith_map ..).trans ((mean_lawWith_serve ..).trans ?_))
    iterate 4 refine (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun _ => ?_))
    refine (mean_lawWith_seq ..).trans (congrArg _ (funext fun r => ?_))
    iterate 2 refine (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun _ => ?_))
    refine (mean_lawWith_seq ..).trans ((mean_lawWith_serve ..).trans ((mean_lawWith_map ..).trans ((mean_lawWith_serve ..).trans
      ((mean_lawWith_seq ..).trans ((mean_lawWith_serve ..).trans (congrArg _ (funext fun r => ?_)))))))
    exact (mean_lawWith_pure ..).trans (mean_lawWith_pure ..)
  simp only [eq, ← mean_sum]
  iterate 7 refine mean_mono _ fun _ _ => ?_
  refine Number.pairs_le (g := g) (ψ := fun f v => U.wins f v.2.2) (fun f v => U.le_one f v.2.2) (fun f v => U.spoilt f v.2.2) room most (A s)
    fun h m => ⟨⟨fun _ => Nat.zero_le _, fun _ _ _ q => ?_, fun _ _ _ q => ?_, fun _ _ q => ?_⟩, pos, fun _ q => ?_, List.nodup_nil,
      fun _ q => ?_, fun _ q => ?_⟩
  exacts [by simp at q, by simp at q, by simp at q, absurd q (notMem_empty _), absurd q List.not_mem_nil, by simp at q]
end Graupel.Adaptive.Keygen.ManyBack
