import Graupel.Adaptive.Keygen.Proof.Made.Sim
import Graupel.Adaptive.Keygen.Proof.Wire.KeyGame
/-! # In rounds 23 to 32 names count only by their keys -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Made
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Links (Ring Steps Order Seat among)
open Graupel.Keygen.Links.Counts (step_moves)
open Rounds (Joint)
open RoundsKeyed (joint Naming)
open Keyed (Keeps pairOf)
variable {T N : ℕ} {J : Joint N} {m : ℕ} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {K K' : RoundsKeyed.Keys m}

variable (K) in
def reads (z : Wire.Cell (joint J m).late) : Prog (RoundsKeyed.Cell N) RoundsKeyed.Cell.Ans z.Ans :=
  RoundsKeyed.under J m K (.inl (.inl z))
variable (K) in
/-- What the ring of a party with marks O reads. -/
def turns (O : Finset Party) : (z : Keygen.Links.Public ⊕ Wire.Secret (joint J m).late) →
    Prog (RoundsKeyed.Cell N) RoundsKeyed.Cell.Ans (Two Keygen.Links.Public.Ans (Keygen.Links.Tools.Secret.Ans _) z)
  | .inl (.inl (.inl z)) => reads (J := J) K (.inl (.inl (.inl z))) | .inl (.inl (.inr z)) => reads (J := J) K (.inl (.inr z))
  | .inl (.inr z) => reads (J := J) K (.inr (.inl z)) | .inr (.inl z) => reads K (.inr (.inr (.inl (Wire.turned O z))))
  | .inr (.inr z) => reads K (.inr (.inr (.inr z)))
def pairCall (k : Key) (y : Keygen.Links.Input Digest Digest) : Prog (RoundsKeyed.Cell N) RoundsKeyed.Cell.Ans Keygen.Links.Lines :=
  call (R := RoundsKeyed.Cell.Ans) (.inr (.inr (.inl (.inl (k, y)))))
def ownCall (k : Digest) (y : Party × Digest × Keygen.Links.CoinInput) : Prog (RoundsKeyed.Cell N) RoundsKeyed.Cell.Ans Keygen.Links.Coins :=
  call (R := RoundsKeyed.Cell.Ans) (.inr (.inr (.inl (.inr (k, y)))))
theorem coins_eq (e : K.2 = K'.2) (O O') (d : (joint J m).late.Drawn (joint J m).late.Hist) :
    (Ring.coins d).via (turns K O) = (Ring.coins d).via (turns K' O') :=
  congrArg (fun f : Party → Fin 4 → Digest => let l := RoundsKeyed.label J m d; (ownCall (f l.2.1 l.1) l.2).bind .ret) e
theorem stream_at (w : Ring (joint J m).late) (i O j y) : (w.stream ∅ i j y).via (turns K O) =
    (pairCall (Sum.elim (K.1 (pairOf y)) id (w.names i j)) (J.late.hashed y)).bind .ret := by
  unfold Ring.stream
  rw [if_neg (notMem_empty j)]
  have t (z : (joint J m).late.Paired _ _) : ∃ p, Wire.turned O z = ((z.1.1, p), z.2) := by
    unfold Wire.turned; split_ifs <;> exact ⟨_, rfl⟩
  obtain ⟨p, e⟩ := t ((w.names i j, min i j, max i j), y)
  exact congrArg (fun z : (joint J m).late.Paired _ _ => (pairCall (Sum.elim (K.1 (pairOf z.2)) id z.1.1) (J.late.hashed z.2)).bind Prog.ret) e
theorem stream_eq {w w' : Ring (joint J m).late} {i} (a : Alike K K' i (w.names i) (w'.names i)) (O O' j y) (e : pairOf y = (min i j, max i j)) :
    (w.stream ∅ i j y).via (turns K O) = (w'.stream ∅ i j y).via (turns K' O') := by
  rw [stream_at, stream_at, e]
  exact congrArg (fun k => (pairCall k _).bind Prog.ret) (a j)
variable (K K') in
def Rings (w w' : Ring (joint J m).late) : Prop := w.vowed = w'.vowed ∧ ∀ i, Alike K K' i (w.names i) (w'.names i)
theorem ring_sim (e : K.2 = K'.2) {w w' : Ring (joint J m).late} (a : Rings K K' w w') (O O') (x : Keygen.Links.Prim (joint J m).late)
    (nl : ∀ i n k, x ≠ .link i n k) : Sim (fun r r' => r.1 = r'.1 ∧ Rings K K' r.2 r'.2)
      ((Ring.answer N ∅ x w).via (turns K O)) ((Ring.answer N ∅ x w').via (turns K' O')) := by
  have stream (i j y) (p : pairOf y = (min i j, max i j)) := stream_eq (a.2 i) O O' j y p
  have zero (i ι d) : (w.zeroShare N ∅ i ι d).via (turns K O) = (w'.zeroShare N ∅ i ι d).via (turns K' O') := by
    simp only [Ring.zeroShare, among, via_map, via_each, via_ite, via_pure]
    congr 2; funext j; congr 2; exact stream i j _ (by simp [pairOf])
  have coins := coins_eq (J := J) e O O'
  cases x with
  | link => exact absurd rfl (nl _ _ _)
  | pad i => simp only [Ring.answer, via_map, zero]; exact .same _ fun _ => ⟨rfl, a⟩
  | tag i j | encrypt i j => simp only [Ring.answer, via_map]; rw [stream i j _ rfl]; exact .same _ fun _ => ⟨rfl, a⟩
  | test i j | decrypt i j =>
    simp only [Ring.answer, via_map]; rw [stream i j _ (by simp [pairOf, min_comm, max_comm])]; exact .same _ fun _ => ⟨rfl, a⟩
  | point i j s d =>
    simp only [Ring.answer, via_map]; rw [stream i j _ (by cases s <;> simp [pairOf, min_comm, max_comm])]; exact .same _ fun _ => ⟨rfl, a⟩
  | stored i j => simp only [Ring.answer, via_map]; rw [stream i j _ (by simp [pairOf])]; exact .same _ fun _ => ⟨rfl, a⟩
  | masks | errors | coinKey => simp only [Ring.answer, via_map, coins]; exact .same _ fun _ => ⟨rfl, a⟩
  | G => exact .ask fun _ => .ret ⟨rfl, a⟩
  | reveal => exact .ret ⟨by rw [a.1], a⟩
  | vow i d y =>
    simp only [Ring.answer, ← a.1]; split
    · exact .ret ⟨rfl, a⟩
    · simp only [via_bind, zero, coins]
      exact (Sim.refl _).bind fun _ _ q => q ▸ (Sim.refl _).bind fun _ _ q => q ▸ .ask fun _ => .ret ⟨rfl, rfl, a.2⟩
variable (K) in
/-- The key store over the oracles. -/
def keeper (C : Finset Party) (x : (Oracle ⊕ Keygen.Whole.Stream) ⊕ Keygen.Links.Prim (joint J m).late) (w : Wire.Store (joint J m).late) :=
  (Wire.running N call C (call (R := Two (Two Oracle.Ans Keygen.Whole.Stream.Ans) (Keygen.Links.Prim.Ans _)) x) w).via (reads K)
theorem running_eq {α : Type} (C) (p : Steps (joint J m).late α) (w) : (Wire.running N call C p w).via (reads K) = p.serve (keeper K C) w := by
  rw [Wire.running, via_serve]
  refine congrArg (fun g => p.serve g w) (funext₂ fun x w => ?_)
  rw [keeper, Wire.running, serve_call]
theorem keeper_prim (C) (x : Keygen.Links.Prim (joint J m).late) (w) : ∃ O : _ → Party → Finset Party, keeper K C (.inr x) w =
    (fun r => (r.1, r.2, O r)) <$> (Ring.answer N ∅ x w.1).via (turns K (w.2 (Wire.caller x))) := by
  rw [keeper, Wire.running, serve_call, via_map, via_via]
  refine ⟨_, congrArg₂ Functor.map rfl (congrArg (Prog.via · _) (funext ?_))⟩
  rintro (((z | z) | z) | z | z) <;> exact via_call ..
theorem keeper_sim (e : K.2 = K'.2) (C C') (x) (w w' : Wire.Store (joint J m).late) (nl : ∀ i n k, x ≠ .inr (.link i n k)) (a : Rings K K' w.1 w'.1) :
    Sim (fun r r' => r.1 = r'.1 ∧ Rings K K' r.2.1 r'.2.1) (keeper K C x w) (keeper K' C' x w') := by
  rcases x with (z | z) | x
  · exact .ask fun _ => .ret ⟨rfl, a⟩
  · exact .ask fun _ => .ret ⟨rfl, a⟩
  · obtain ⟨O, c⟩ := keeper_prim (K := K) C x w
    obtain ⟨O', c'⟩ := keeper_prim (K := K') C' x w'
    rw [c, c']
    exact (ring_sim e a _ _ x fun i n k q => nl i n k (congrArg _ q)).map fun _ _ => id
/-- The two orders are equal, or both begin with alike names. -/
def Orders (K K' : RoundsKeyed.Keys m) (i : Party) (o o' : Order (joint J m).late) : Prop :=
  (o = o' ∧ ∀ a b n k, o ≠ .begin a b n k) ∨ ∃ a b n k n' k', o = .begin a b n k ∧ o' = .begin a b n' k' ∧ Alike K K' i n n'
theorem step_sim (e : K.2 = K'.2) (C C') (s : Seat (joint J m).late) {o o'} (q : Orders K K' s.me o o') {w w' : Wire.Store (joint J m).late}
    (a : Rings K K' w.1 w'.1) : Sim (fun r r' => r.1 = r'.1 ∧ Rings K K' r.2.1 r'.2.1)
      ((s.step T N loads o).serve (keeper K C) w) ((s.step T N loads o').serve (keeper K' C') w') := by
  have calm {α : Type} {p : Steps (joint J m).late α} (h : Keeps (fun x => ∀ i n k, x ≠ .inr (.link i n k)) (fun _ => True) p) {w w'}
      (a : Rings K K' w.1 w'.1) : Sim (fun r r' => r.1 = r'.1 ∧ Rings K K' r.2.1 r'.2.1) (p.serve (keeper K C) w) (p.serve (keeper K' C') w') :=
    (Sim.serve (I := fun w w' => Rings K K' w.1 w'.1) (fun x w w' => keeper_sim e C C' x w w') h a).mono fun _ _ r => ⟨r.1.1, r.2⟩
  rcases q with ⟨rfl, nb⟩ | ⟨x, y, n, k, n', k', rfl, rfl, al⟩
  · exact calm (Keyed.calm_step (fun _ => id) s o fun _ _ _ _ q => absurd q (nb _ _ _ _)) a
  · unfold Seat.step; dsimp only
    rw [serve_ite, serve_ite]
    refine .ite (fun _ => .ret ⟨rfl, a⟩) fun _ => ?_
    rw [serve_seq, serve_seq]
    refine Sim.bind (Rel := fun r r' => Rings K K' r.2.1 r'.2.1) ?_ fun r r' b => calm ?_ b
    · refine .ret ⟨a.1, fun i => ?_⟩
      show Alike K K' i (update w.1.names s.me n i) (update w'.1.names s.me n' i)
      by_cases c : i = s.me
      · subst c; rw [update_self, update_self]; exact al
      · rw [update_of_ne c, update_of_ne c]; exact a.2 i
    · exact .ite (fun _ => ⟨fun _ _ _ => nofun, fun _ => (Keyed.calm_speak (fun _ => id) ..).map fun _ _ => trivial⟩)
        fun _ => (Keyed.calm_speak (fun _ => id) ..).map fun _ _ => trivial
variable (K K') in
/-- The later rounds differ in names and marks alone. -/
def Stages (v v' : Wire.Stage (joint J m).late T N F) : Prop :=
  v.1 = v'.1 ∧ (v.2.1 = v'.2.1 ∧ ∀ i, (v.2.1 i).me = i) ∧ Rings K K' v.2.2.1.1 v'.2.2.1.1 ∧ v.2.2.2 = v'.2.2.2
theorem ask_eq {α : Type} (p : Keygen.Code α) : (Wire.onAsk (joint J m).late p).via (reads K) = (Wire.onAsk (joint J m).late p).via (reads K') := by
  rw [Wire.onAsk, via_via, via_via]; rfl
theorem order_sim (e : K.2 = K'.2) (i) {o o'} (q : Orders K K' i o o') {v v'} (a : Stages K K' v v') :
    Sim (fun r r' => r.1 = r'.1 ∧ Stages K K' r.2 r'.2) ((Wire.answer (joint J m).late T N loads F (.inl (.order i o)) v).via (reads K))
      ((Wire.answer (joint J m).late T N loads F (.inl (.order i o')) v').via (reads K')) := by
  obtain ⟨b, s, w, g, l⟩ := v
  obtain ⟨b', s', w', g', l'⟩ := v'
  obtain ⟨rfl, ⟨rfl, me⟩, rings, same⟩ := a
  cases same
  simp only [Wire.answer, via_ite, via_map, running_eq]
  refine .ite (fun _ => .ret ⟨rfl, rfl, ⟨rfl, me⟩, rings, rfl⟩) fun _ => ?_
  have keep : Leaves (fun r => r.1.2.2.me = i) (((s i).step T N loads o).serve (keeper K (fallen T N F g)) w) := by
    rcases step_moves (T := T) (N := N) (loads := loads) (s i) o with c | c
    · rw [c]; exact me i
    · exact Keyed.Keeps.leaves ((((Keyed.keeps_leaves c.2).serve (I := fun _ => True) (G' := fun _ => True)
        (fun _ _ _ _ => Keyed.keeps_all _) trivial)).mono fun _ r => r.1.1.trans (me i))
  refine ((step_sim e _ _ (s i) ((me i).symm ▸ q) rings).leaves keep).map fun r r' ⟨⟨c, d⟩, f⟩ => ?_
  rw [← c]
  refine ⟨rfl, rfl, ⟨rfl, fun j => ?_⟩, d, rfl⟩
  dsimp only
  by_cases x : j = i
  · rw [x, update_self]; exact f
  · rw [update_of_ne x]; exact me j
theorem answer_sim (e : K.2 = K'.2) (x : Wire.Call (joint J m).late T N F) (nl : ∀ z, x ≠ .look z) (nb : ∀ i a b n k, x ≠ .order i (.begin a b n k))
    {v v'} (a : Stages K K' v v') : Sim (fun r r' => r.1 = r'.1 ∧ Stages K K' r.2 r'.2)
      ((Wire.answer (joint J m).late T N loads F (.inl x) v).via (reads K)) ((Wire.answer (joint J m).late T N loads F (.inl x) v').via (reads K')) := by
  cases x with
  | order i o => exact order_sim e i (.inl ⟨rfl, fun _ _ _ _ q => nb _ _ _ _ _ (congrArg _ q)⟩) a
  | look z => exact absurd rfl (nl z)
  | stream z | hash z => exact .ask fun _ => .ret ⟨rfl, a⟩
  | seat => exact .ret ⟨rfl, a⟩
  | move x =>
    obtain ⟨b, s, w, u⟩ := v
    obtain ⟨b', s', w', u'⟩ := v'
    obtain ⟨rfl, ⟨rfl, me⟩, rings, rfl⟩ := a
    simp only [Wire.answer, via_ite, via_map, ask_eq (K := K) (K' := K')]
    exact .ite (fun _ => .same _ fun _ => ⟨rfl, rfl, ⟨rfl, me⟩, rings, rfl⟩) fun _ => .ret ⟨rfl, rfl, ⟨rfl, me⟩, rings, rfl⟩
  | fall i =>
    obtain ⟨b, s, w, u⟩ := v
    obtain ⟨b', s', w', u'⟩ := v'
    obtain ⟨rfl, ⟨rfl, me⟩, rings, rfl⟩ := a
    simp only [Wire.answer, via_ite, via_map, ask_eq (K := K) (K' := K')]
    exact .ite (fun _ => .ret ⟨rfl, rfl, ⟨rfl, me⟩, rings, rfl⟩) fun _ => .same _ fun _ => ⟨rfl, rfl, ⟨rfl, me⟩, rings, rfl⟩
end Graupel.Adaptive.Keygen.Made
