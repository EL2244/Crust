import MoulinCores.Proof.Engine.LateLeftStart
import MoulinCores.Proof.Engine.LateLeftStreams
import Common.Tools.Ring

/-! # The noise of a signer is drawn late -/
noncomputable section
namespace MoulinCores.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Over Unread
namespace LateLeft
open Streams

section Kernel
variable {Q Q' α β σ τ ι : Type} {R : Q → Type} {R' : Q' → Type} (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (k' : (x : Q) → τ → Prog Q' R' (R x × τ))
  [DecidableEq ι] (patch : τ → (ι → β) → σ) (post : τ → ι → PMF β)
/-- The step touches no cell. -/
def Idle (x : Q) (u : τ) : Prop := Leaves (fun r => post r.2 = post u) (k' x u) ∧
  ∀ m, k x (patch u m) = (fun r => (r.1, patch r.2 m)) <$> k' x u
/-- The step touches the cell `a`. -/
def Touches (x : Q) (u : τ) (a : ι) : Prop := Leaves (fun r => ∀ b, b ≠ a → post r.2 b = post u b) (k' x u) ∧ ∀ m,
  (sample (post u a) >>= fun c => k x (patch u (update m a c))).Same
    (k' x u >>= fun r => (fun c => (r.1, patch r.2 (update m a c))) <$> sample (post r.2 a))
variable {k k'}
theorem serve_cells (Inv : τ → Prop) (keeps : ∀ x u, Inv u → Leaves (fun r => Inv r.2) (k' x u))
    (step : ∀ x u, Inv u → Idle k k' patch post x u ∨ ∃ a, Touches k k' patch post x u a) (D : Prog Q R α) (u : τ) (z : β) (hu : Inv u)
    (hz : ∀ a, post u a = .pure z) : (Prod.fst <$> D.serve k (patch u fun _ => z)).Same (Prod.fst <$> D.serve k' u) := by
  have := serve_patch (k := k) (k' := k') (fun u (m : Option ι → β) => patch u fun a => m (some a))
    (fun u a => a.elim (.pure z) (post u)) Inv keeps (fun x u hu => ?_) D u (.pure fun _ => z) hu fun a => ?_
  · exact (Prog.Same.sample_pure _ fun m : Option ι → β => Prod.fst <$> D.serve k (patch u fun a => m (some a))).symm.trans this
  · rcases step x u hu with ⟨a, b⟩ | ⟨a, b, c⟩
    · refine ⟨none, leaves_mono a fun r e b _ => by rw [e], fun m => ?_⟩
      have e (i : DecidableEq (Option ι)) (c) : (fun a => @update _ _ i m none c (some a)) = fun a => m (some a) :=
        funext fun a => update_of_ne (Option.some_ne_none a) ..
      simp only [e, b, Option.elim]
      refine (Prog.Same.sample_const _ _).trans ?_
      rw [map_eq_pure_bind]
      refine Prog.Same.right _ fun r => ?_
      rw [map_eq_pure_bind]
      exact (Prog.Same.sample_const _ _).symm
    · refine ⟨some a, leaves_mono b fun r e b hb => ?_, fun m => ?_⟩
      · cases b with
        | none => rfl
        | some b => exact e b fun d => hb (congrArg some d)
      · have e (i : DecidableEq (Option ι)) (c) : (fun b => @update _ _ i m (some a) c (some b)) = update (fun b => m (some b)) a c :=
          update_comp_eq_of_injective' m (Option.some_injective _) a c
        simp only [e, Option.elim]
        exact c _
  · have : (a.elim (.pure z) (post u) : PMF β) = .pure ((fun _ => z : Option ι → β) a) := by cases a; exacts [rfl, hz _]
    rw [this]; exact redraw_pure ..
end Kernel

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} (key : Key)
/-- The noise in memory, with that of waiting signers taken from the cells. -/
def noiseAt (u : Left F C C') (m : F.Order × p.Party → F.Index → Pair) : Name → p.Party → Vec 5 Fq := fun a j =>
  match u.1.orders[a.1]? with
  | some o => if h : Pending u.2 o j ∧ a.2 < F.most then modq (m (o, j) ⟨a.2, h.2⟩).1 else u.1.noise a j
  | none => u.1.noise a j
def patch (u : Left F C C') (m : F.Order × p.Party → F.Index → Pair) : Left F C C' := ({ u.1 with noise := noiseAt u m }, patchF key m u.2)
variable {key} {s s' : F.Home C C'} {f f' : (F.setting C C').Func} {m : F.Order × p.Party → F.Index → Pair}
theorem noiseAt_congr (a : s'.orders = s.orders) (b : s'.noise = s.noise) (c : ∀ o j, Pending f' o j ↔ Pending f o j) :
    noiseAt (s', f') m = noiseAt (s, f) m := by
  funext x j; simp only [noiseAt, a, b, c]
theorem post_congr (c : ∀ o j, Pending f' o j ↔ Pending f o j) (d : ∀ o j, Pending f o j → noiseOf s' j o = noiseOf s j o) :
    post (s', f') = post (s, f) := by
  funext a; simp only [post, c]; split_ifs with e
  · exact d _ _ e
  · rfl
theorem leaves_and {Q α : Type} {R : Q → Type} {A B : α → Prop} {c : Prog Q R α} (a : Leaves A c) (b : Leaves B c) :
    Leaves (fun r => A r ∧ B r) c := by
  induction c with
  | ret => exact ⟨a, b⟩
  | draw _ _ ih => exact fun x => ih x (a x) (b x)
  | ask _ _ ih => exact fun x => ih x (a x) (b x)
theorem map_congr {Q α β : Type} {R : Q → Type} {A : α → Prop} {c : Prog Q R α} (a : Leaves A c) {g g' : α → β} (e : ∀ x, A x → g x = g' x) :
    g <$> c = g' <$> c := by
  induction c with
  | ret x => exact congrArg Prog.ret (e x a)
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun x => ih x (a x))
  | ask z k ih => exact congrArg (Prog.ask z) (funext fun x => ih x (a x))

/-- A release is accepted only in an open attempt. -/
theorem release_open (B : Book p) (n i j) (h : B.phase j (n, i) = none) : Book.step C N (.act n (.release i j)) B = pure (none, B) := by
  simp only [Book.step]
  split
  · simp only [Book.act, h]
  · rfl
theorem ownSend_noise {R : Rings p} (σ x y y' j) (l : Label) (h : ∀ a v, l ≠ .release a v) : ownSend (R := R) C C'.1 σ x y j l = ownSend C C'.1 σ x y' j l := by
  cases l with
  | release a v => exact absurd rfl (h a v)
  | _ => rfl
theorem lateCode_noise (x marks) (ν : Name → p.Party → Vec 5 Fq) (h : ∀ a j, s.desk.book.phase j a ≠ none → ν a j = s.noise a j) :
    lateCode N key x marks { s with noise := ν } = (fun r => (r.1, { r.2 with noise := ν })) <$> lateCode N key x marks s := by
  simp only [lateCode]
  split_ifs
  · by_cases c : ∃ n i j, x = .act n (.release i j) ∧ s.desk.book.phase j (n, i) = none
    · obtain ⟨n, i, j, rfl, e⟩ := c
      rw [release_open _ n i j e]; rfl
    rw [_root_.map_bind]
    refine congrArg _ (funext fun ⟨r, Bk⟩ => ?_)
    dsimp only
    have key' : ∀ j a v, (s.desk.note (fun _ => default) marks Bk x r).2 = some (j, .release a v) → ν a j = s.noise a j := fun j a v e => by
      refine h a j fun d => c ?_
      unfold Desk.note at e
      split at e <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq, and_false] at e
      · split at e <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq, and_false] at e
      · obtain ⟨rfl, e⟩ := e
        cases e; exact ⟨_, _, _, rfl, d⟩
    generalize (s.desk.note (fun _ => default) marks Bk x r).2 = snd at key'
    rcases snd with _ | ⟨j, l⟩
    · rfl
    · simp only [Option.bind_some]
      cases Bk.requests[l.attempt.1]? with
      | none => rfl
      | some req =>
        simp only [Option.map_some, _root_.map_bind, map_pure]
        congr 1
        cases l with
        | release a v => exact congrArg (fun y => ownSend C C'.1 _ _ y j (.release a v)) (key' j a v rfl)
        | _ => rfl
  · rfl
theorem lateCode_keeps (x marks) : Leaves (fun r => r.2.orders = s.orders ∧ r.2.noise = s.noise) (lateCode N key x marks s) := by
  simp only [lateCode]
  split_ifs
  · refine leaves_bind (leaves_true _) fun ⟨r, Bk⟩ _ => ?_
    dsimp only
    split
    · exact leaves_bind (leaves_true _) fun _ _ => ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
theorem plain_map {Q α β : Type} {A : Q → Type} (g : α → β) (c : With (R := F.rings) Bytes (fun _ => Out) α) :
    plain (Q := Q) (A := A) (g <$> c) = g <$> plain c := via_map ..

variable (g : Given X) (h : Tied X s f)
include g h
/-- The moves that both hosts share. -/
theorem shared_patch (x) (hx : Shared f x) : Leaves (fun r => ∀ o j, Pending r.2.2 o j ↔ Pending f o j) (Over.left N X key x (s, f)) ∧
    ∀ m, Over.left N X key x (patch key (s, f) m) = (fun r => (r.1, patch key r.2 m)) <$> Over.left N X key x (s, f) := by
  simp only [patch]
  rcases x with z | ⟨a, b⟩ | j | ⟨j, o | x⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, marks⟩ | z
  · simp only [left_hash]
    split_ifs
    · exact ⟨leaves_map (leaves_all _ fun _ _ _ => .rfl), fun m => by rw [Functor.map_map]⟩
    · exact ⟨fun _ _ => .rfl, fun _ => rfl⟩
  · simp only [left_key, map_pure]
    generalize (univ : Finset (F.Position × Entry)).toList = l
    split_ifs <;> exact ⟨fun _ _ => .rfl, fun _ => rfl⟩
  · simp only [left_draw]
    split_ifs
    · exact ⟨fun _ _ => .rfl, fun _ => rfl⟩
    · simp only [user]
      refine ⟨leaves_map (leaves_port ?_), fun m => ?_⟩
      · split_ifs
        · exact leaves_map (leaves_all _ fun _ _ _ => .rfl)
        · exact fun _ _ => .rfl
      · show _ <$> port (if j ∉ C ∧ f.known.isSome then _ else _) = _
        split_ifs
        · simp only [port_map, Functor.map_map]; rfl
        · rfl
  · exact hx.elim
  · simp only [left_other]; exact ⟨fun _ _ => .rfl, fun _ => rfl⟩
  · simp only [left_collect, map_pure]
    refine ⟨fun o j => ?_, fun m => congrArg pure ?_⟩
    · split
      · split_ifs <;> rfl
      · rfl
    · rw [show (patchF key m f).stand = f.stand from rfl]
      split
      · split_ifs <;> rfl
      · rfl
  · simp only [left_fail, map_pure]
    refine ⟨fun _ _ => .rfl, fun m => congrArg pure ?_⟩
    cases s.runs j n <;> rfl
  · simp only [left_late]
    refine ⟨leaves_map (leaves_all _ fun _ _ _ => .rfl), fun m => ?_⟩
    rw [lateCode_noise x marks _ fun a j e => ?_, plain_map, Functor.map_map, Functor.map_map]
    · refine map_congr (leaves_via (lateCode_keeps (N := N) (key := key) (s := s) x marks) _) fun r e => ?_
      rw [noiseAt_congr (s := s) (f := f) e.1 e.2 fun _ _ => .rfl]
    · unfold noiseAt; dsimp only
      split
      · rename_i o ho
        exact dif_neg fun d => h.passed j a.1 o (h.phase j a e) ho d.1
      · rfl
  · have hz : ¬ Terms (ready f z) z := by cases z <;> first | exact hx | exact id
    have hi : Inv X (ready f z) := by cases z <;> first | exact (h.runs.inv.entry _).1 | exact h.runs.inv
    have pe (o j) : Pending (ready f z) o j ↔ Pending f o j := by cases z <;> rfl
    have lv := pending_adv g hi z hz
    simp only [left_engine]
    refine ⟨leaves_map (leaves_port (leaves_mono lv fun r e o j => (e o j).trans (pe o j))), fun m => ?_⟩
    rw [show ready (patchF key m f) z = patchF key m (ready f z) by cases z <;> rfl, adv_patch g hi z hz, port_map,
      Functor.map_map, Functor.map_map]
    refine map_congr (leaves_port lv) fun r e => ?_
    rw [noiseAt_congr (s := s) (f := f) rfl rfl fun o j => (e o j).trans (pe o j)]

omit g in
theorem noiseAt_off {a} (n : ¬ Pending f a.1 a.2) (c) : noiseAt (s, f) (update m a c) = noiseAt (s, f) m := by
  funext x j; unfold noiseAt; dsimp only
  split
  · rename_i o _
    split_ifs with w
    · rw [update_of_ne (show (o, j) ≠ a from fun d => n (by subst d; exact w.1))]
    · rfl
  · rfl
omit g h in
theorem at_number {o : F.Order} (a : o ∈ s.orders) : s.orders[s.number o]? = some o := List.getElem?_idxOf a
omit g in
theorem number_of {o : F.Order} {n} (a : s.orders[n]? = some o) : s.number o = n := by
  obtain ⟨b, rfl⟩ := List.getElem?_eq_some_iff.1 a
  exact h.nodup.idxOf_getElem ..
omit g h in
/-- What an accepted join says and does. -/
theorem join_some {t : F.Front} {j o} (e : s.join N C j o = some t) : s.desk.book.status j (s.number o) = .idle ∧
    t.orders = (s.list o).orders ∧ t.desk.book.requests = (s.list o).desk.book.requests ∧ t.desk.book.requests[s.number o]? ≠ none := by
  unfold Front.join at e
  dsimp only at e
  split_ifs at e with c
  obtain rfl := Option.some.inj e
  have st : (s.list o).desk.book.status = s.desk.book.status := by unfold Front.list; split_ifs <;> rfl
  have c := c.1
  rw [← st]
  simp only [Front.book]
  unfold Front.local' at c ⊢
  simp only [Book.step] at c ⊢
  split at c
  · rename_i r hr
    split at hr
    · rename_i k q _ hq
      simp only [Book.act] at hr
      split_ifs at hr with d
      · cases hr; exact ⟨d.2.1, trivial, rfl, by simp [Book.setStatus, Book.mark, hq]⟩
      · cases hr; cases c
    · cases hr; cases c
  · cases c
omit g h in
theorem list_orders (o : F.Order) : o ∈ (s.list o).orders ∧ (s.list o).number o = s.number o ∧
    ∀ n o', (s.list o).orders[n]? = some o' → s.orders[n]? = some o' ∨ (o ∉ s.orders ∧ o' = o ∧ n = s.number o) := by
  unfold Front.list
  split_ifs with c
  · exact ⟨c, rfl, fun _ _ => .inl⟩
  all_goals
    have l : s.number o = s.orders.length := List.idxOf_eq_length c
    refine ⟨by simp, by simp [Front.number, List.idxOf_append, c, List.idxOf_eq_length c], fun n o' e => ?_⟩
    dsimp only at e
    rcases lt_or_ge n s.orders.length with a | a
    · rw [List.getElem?_append_left a] at e; exact .inl e
    · rw [List.getElem?_append_right a] at e
      have : n - s.orders.length = 0 := by
        by_contra b; rw [List.getElem?_eq_none (by simp; omega)] at e; cases e
      rw [this] at e; cases e
      exact .inr ⟨c, rfl, by omega⟩
omit g in
theorem idle_not_pending {j o} (e : s.desk.book.status j (s.number o) = .idle) : ¬ Pending f o j :=
  fun ⟨rid, D, a, b, c⟩ => (h.listed rid D o j a b c.2.1 c.2.2.1).2 e
omit g in
/-- The noise in memory after a join. -/
theorem noiseAt_join {t : F.Front} {j o} (e : s.join N C j o = some t) {f'}
    (hp : ∀ o' l, Pending f' o' l ↔ Pending f o' l ∨ (o' = o ∧ l = j ∧ o.program = .attempts)) (y : F.Index → Pair)
    (hy : if o.program = .attempts then y = m (o, j) else y = 0) :
    noiseAt ({ s with toFront := t }, f') m = withNoise { s with noise := noiseAt (s, f) m } (s.number o) j y := by
  obtain ⟨idle, ho, -, -⟩ := join_some e
  obtain ⟨l1, l2, l3⟩ := list_orders (s := s) o
  have up (n : ℕ) (o') (a : s.orders[n]? = some o') : t.orders[n]? = some o' := by
    rw [ho]; unfold Front.list; split_ifs
    exacts [a, List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1 ▸ a, List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1 ▸ a]
  have here : t.orders[s.number o]? = some o := by rw [ho, ← l2]; exact List.getElem?_idxOf l1
  funext a l
  have old : (a.1 ≠ s.number o ∨ l ≠ j ∨ o.program ≠ .attempts ∨ ¬ a.2 < F.most) →
      noiseAt ({ s with toFront := t }, f') m a l = noiseAt (s, f) m a l := fun ne => by
    unfold noiseAt; dsimp only
    cases e₁ : s.orders[a.1]? with
    | some o' =>
      rw [up _ _ e₁]; dsimp only
      refine dite_congr (propext (and_congr_left fun b => (hp o' l).trans (or_iff_left ?_))) (fun _ => rfl) fun _ => rfl
      rintro ⟨rfl, rfl, c⟩
      simp [← number_of h e₁, c, b] at ne
    | none =>
      dsimp only
      split
      · rename_i o' e₂
        rcases l3 _ _ (ho ▸ e₂) with c | ⟨c, rfl, d⟩
        · rw [e₁] at c; cases c
        · refine dif_neg fun w => ((hp _ _).1 w.1).elim (fun ⟨rid, D, x, y, z⟩ => c (h.listed rid D _ l x y z.2.1 z.2.2.1).1) fun z => ?_
          simp [d, z.2.1, z.2.2, w.2] at ne
      · rfl
  unfold withNoise
  split_ifs with c
  · by_cases b : l = j
    · subst b
      rw [update_self]
      split_ifs at hy with d
      · unfold noiseAt; dsimp only
        rw [c.1, here]; dsimp only
        rw [dif_pos ⟨(hp _ _).2 (.inr ⟨rfl, rfl, d⟩), c.2⟩, hy]
      · rw [old (.inr (.inr (.inl d))), hy]
        have z : s.noise a l = 0 := by_contra fun w => h.quiet a l w (c.1 ▸ idle)
        unfold noiseAt; dsimp only
        split
        · rename_i o' e₁
          obtain rfl : o' = o := by
            have := up _ _ e₁; rw [c.1, here] at this; exact (Option.some.inj this).symm
          rw [dif_neg fun w => idle_not_pending h idle w.1, z]; exact modq_zero.symm
        · rw [z]; exact modq_zero.symm
    · rw [update_of_ne b]; exact old (.inr (.inl b))
  · exact old (by tauto)

omit g h in
theorem each_zero {β : Type} [Zero β] (n : ℕ) : each n (fun _ => (pure 0 : PMF β)) = pure 0 := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each, ih, pure_bind, pure_bind]
    exact congrArg PMF.pure (funext fun i => by cases i using Fin.cases <;> rfl)
omit g in
theorem patch_off {a} (n : ¬ Pending f a.1 a.2) (c) : patch key (s, f) (update m a c) = patch key (s, f) m := by
  simp only [patch, noiseAt_off h n, patchF_off n]
/-- What the invariant says of a step. -/
def Stays (s : F.Home C C') (f : (F.setting C C').Func) {α : Type} (r : α × Left F C C') : Prop :=
  ∀ o j, Pending f o j → noiseOf r.2.1 j o = noiseOf s j o
omit g in
theorem start_step (j o) (k : Leaves (Stays s f) (midLeft N X key (.start j (.inl o)) (s, f))) :
    Touches (Over.left N X key) (midLeft N X key) (patch key) post (.start j (.inl o)) (s, f) (o, j) ∨
    Idle (Over.left N X key) (midLeft N X key) (patch key) post (.start j (.inl o)) (s, f) := by
  have lv := leaves_port (F := F) (pending_start (i := j) (o := o) h.runs 0)
  by_cases hj : j ∈ p.signers o.crew
  swap
  · refine .inr ⟨?_, fun m => ?_⟩ <;> simp only [midLeft, if_neg hj] at k ⊢
    · refine leaves_mono (leaves_and k (leaves_map (P := fun r => ∀ o j, Pending r.2.2 o j ↔ Pending f o j) (leaves_mono lv fun r e o' l => ?_)))
        fun r e => post_congr e.2 e.1
      exact (e o' l).trans (or_iff_left fun d => hj d.2.2.2.2)
    · rw [patch, left_helper N X key _ _ hj, start_idle (fun d => hj d.2), port_map, Functor.map_map, Functor.map_map]
      refine map_congr lv fun ⟨b, f'⟩ e => ?_
      have := noiseAt_congr (s := s) (s' := s) (m := m) rfl rfl fun o' l => (e o' l).trans (or_iff_left fun d => hj d.2.2.2.2)
      cases b <;> simp only [Option.elim, patch, this]
  cases e : s.join N C j o with
  | none =>
    refine .inr ⟨?_, fun m => ?_⟩ <;> simp only [midLeft, if_pos hj, e, Option.elim]
    · rfl
    · rw [patch, left_signer N X key _ _ hj, show Front.join N (Home.toFront { s with noise := _ }) C j o = none from e]; rfl
  | some t =>
    obtain ⟨idle, ho, hq, hn⟩ := join_some e
    have np := idle_not_pending h idle
    refine .inl ⟨?_, fun m => ?_⟩ <;> simp only [midLeft, if_pos hj, e, Option.elim] at k ⊢
    · refine leaves_mono (leaves_and k (leaves_map (P := fun r => ∀ o' l, (o', l) ≠ (o, j) → (Pending r.2.2 o' l ↔ Pending f o' l))
        (leaves_mono lv fun r e o' l ne => (e o' l).trans (or_iff_left fun d => ne (Prod.ext d.2.1 d.2.2.1))))) fun r e a ne => ?_
      simp only [post, e.2 a.1 a.2 ne]
      split_ifs with c
      · exact e.1 _ _ c
      · rfl
    have law : (each F.most fun a => if o.Has .attempts a then
        Draws.law p (s.share j (p.signers o.crew) ((t.desk.book.requests[s.number o]?.getD (s.request o)).nonce a)) else pure 0) =
        noiseOf { s with toFront := t } j o := by
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hn
      have : t.number o = s.number o := by rw [← (list_orders (s := s) o).2.1, Front.number, ho]; rfl
      simp only [noiseOf, this, hr, Option.getD_some]; rfl
    simp only [post, if_neg np, patch_off h (a := (o, j)) np]
    refine (Prog.Same.sample_const _ _).trans ?_
    rw [patch, left_signer N X key _ _ hj, show Front.join N (Home.toFront { s with noise := _ }) C j o = some t from e, bind_map_left]
    simp only [Option.elim]
    refine Prog.Same.trans (Prog.Same.of_eq (congrArg (fun l => sample l >>= _) law)) ?_
    by_cases ha : o.program = .attempts
    · have step (y) : user X.profile (.start j (.inl o) fun a => image key.1.2 (y a)) (patchF key m f) =
          (fun r => (r.1, patchF key (update m (o, j) y) r.2)) <$> user X.profile (.start j (.inl o) 0) f := by
        have := start_cell (key := key) (m := update m (o, j) y) h.runs ha hj
        rwa [update_self, patchF_off (a := (o, j)) np] at this
      simp only [step, port_map, Functor.map_map]
      simp only [map_eq_pure_bind]
      refine (Prog.Same.sample_comm _ _ _).trans (same_right lv fun ⟨b, f'⟩ e' => ?_)
      cases b with
      | none =>
        have same (o' l) : Pending f' o' l ↔ Pending f o' l := (e' o' l).trans (or_iff_left fun d => d.1 rfl)
        have np' : ¬ Pending f' o j := fun d => np ((same _ _).1 d)
        simp only [Option.elim, if_neg np', patch, patchF_off (a := (o, j)) np', noiseAt_congr (s := s) (s' := s) rfl rfl same,
          noiseAt_off h (a := (o, j)) np]
        exact (Prog.Same.sample_const _ _).trans (Prog.Same.sample_const _ _).symm
      | some b =>
        have now : Pending f' o j := (e' o j).2 (.inr ⟨nofun, rfl, rfl, ha, hj⟩)
        simp only [Option.elim, if_pos now]
        refine Prog.Same.right _ fun y => .of_eq (congrArg pure ?_)
        rw [patch, noiseAt_join h e (fun o' l => (e' o' l).trans (or_congr_right ⟨fun d => ⟨d.2.1, d.2.2.1, ha⟩,
          fun d => ⟨nofun, d.1, d.2.1, ha, hj⟩⟩)) y (by rw [if_pos ha, update_self]), noiseAt_off h (a := (o, j)) np]
    · have zero : noiseOf { s with toFront := t } j o = .pure 0 := by
        simp only [noiseOf, Order.Has, ha, false_and, if_false]; exact each_zero _
      rw [zero]
      refine (Prog.Same.sample_pure _ _).trans ?_
      rw [show (fun a => image key.1.2 ((0 : F.Index → Pair) a)) = 0 from funext fun _ => image_zero _, start_idle fun d => ha d.1, port_map,
        Functor.map_map, map_eq_pure_bind]
      refine same_right lv fun ⟨b, f'⟩ e' => ?_
      have same (o' l) : Pending f' o' l ↔ Pending f o' l := (e' o' l).trans (or_iff_left fun d => ha d.2.2.2.1)
      have np' : ¬ Pending f' o j := fun d => np ((same _ _).1 d)
      rw [map_eq_pure_bind]
      cases b with
      | none =>
        simp only [Option.elim, if_neg np', patch, patchF_off (a := (o, j)) np', noiseAt_congr (s := s) (s' := s) rfl rfl same,
          noiseAt_off h (a := (o, j)) np]
        exact (Prog.Same.sample_const _ _).symm
      | some b =>
        simp only [Option.elim, if_neg np', patch, patchF_off (a := (o, j)) np']
        have := fun c => noiseAt_join (m := update m (o, j) c) h e (fun o' l => (same o' l).trans (or_iff_left fun d => ha d.2.2).symm) 0 (by rw [if_neg ha])
        simp only [this, noiseAt_off h (a := (o, j)) np]
        exact (Prog.Same.sample_const _ _).symm

omit g h in
theorem inv_patch (i : Inv X f) : Inv X (patchF key m f) := by
  have back {rid D} (e : (patchF key m f).records rid = some D) : ∃ B, f.records rid = some B ∧ patchB key m B = D := Option.map_eq_some_iff.1 e
  refine ⟨fun rid D e => ?_, i.salt, fun j n rid e => ?_, fun j n rid r e => ?_⟩
  · obtain ⟨B, a, rfl⟩ := back e; exact i.records rid B a
  · obtain ⟨B, a⟩ := i.joined j n rid e; exact ⟨_, congrArg (Option.map _) a⟩
  · obtain ⟨B, a, b⟩ := i.going j n rid r e; exact ⟨_, congrArg (Option.map _) a, (joined_patch B).2 b⟩
omit g in
theorem pending_entered {j n rid D o} (hn : Next f j n (rid, D, o)) (e offset w u o' l) :
    Pending (entered f j n rid D o.sends e offset w u).2 o' l ↔ Pending f o' l ∧ (o', l) ≠ (o, j) := by
  obtain ⟨hs, hB, hx, ha, hj, -⟩ := hn
  dsimp only at hs hB hx ha hj
  have pj : D.priv j ≠ none := h.runs.started j n rid D (.inr ⟨_, hs⟩) hB
  by_cases c : (o', l) = (o, j)
  · cases c
    refine iff_of_false (fun ⟨rid', B', a, b, W⟩ => ?_) fun d => d.2 rfl
    by_cases q : rid' = rid
    · subst q
      obtain rfl := Option.some.inj (a.symm.trans (update_self rid' _ f.records))
      exact ((put_two (G := F.setting C C') (s := D.given) (i := j) (r := o.sends) (l := j)).1 W.2.2.2).1 ⟨rfl, rfl⟩
    · exact q (h.unique rid' rid B' D o j ((update_of_ne q ..).symm.trans a) hB b hx hj W.2.2.1 pj)
  · rw [and_iff_left c]
    refine pending_note hB rfl (by rfl) fun x => ?_
    obtain rfl := Sum.inl.inj (x.symm.trans hx)
    have ne : l ≠ j := fun d => c (d ▸ rfl)
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr (by simp [update_of_ne ne]) ?_
    exact (put_two (G := F.setting C C') (s := D.given) (i := j) (r := Order.sends _) (l := l)).trans (and_iff_right fun d => ne d.1)
theorem enter_step (j n e offset) (hn : ∃ y, Next f j n y) (k : Leaves (Stays s f) (midLeft N X key (.engine (.enter j n e offset)) (s, f))) :
    ∃ a, Touches (Over.left N X key) (midLeft N X key) (patch key) post (.engine (.enter j n e offset)) (s, f) a := by
  have mid : midLeft N X key (.engine (.enter j n e offset)) (s, f) = sample (noiseOf s j hn.choose.2.2) >>= fun y =>
      (fun u => let r := entered f j n hn.choose.1 hn.choose.2.1 hn.choose.2.2.sends e offset (fun a => image key.1.2 (y a)) u
        (r.1, { s with noise := withNoise s (s.number hn.choose.2.2) j y }, r.2)) <$> sample (unif _) := by
    simp only [midLeft, dif_pos hn]
    refine congrArg _ (funext fun y => (congrArg (fun c => _ <$> port c) (adversary_terms g h.runs.inv hn.choose_spec e offset _)).trans ?_)
    rw [port_map, Functor.map_map]; rfl
  simp only [Touches, mid] at k ⊢
  clear mid
  have nx := hn.choose_spec
  generalize hn.choose = y at k nx ⊢
  obtain ⟨rid, D, o⟩ := y
  have ⟨hs, hB, hx, ha, hj, st⟩ := nx
  dsimp only at hs hB hx ha hj st
  obtain ⟨-, o', hx', -, hr⟩ := h.runs.inv.records rid D hB
  obtain rfl := Sum.inl.inj (hx'.symm.trans hx)
  have W : Waits D o' j := ⟨ha, hj, h.runs.started j n rid D (.inr ⟨_, hs⟩) hB, h.runs.going j n rid _ D hs hB _ le_rfl⟩
  have now : Pending f o' j := ⟨rid, D, hB, hx, W⟩
  have listed := (h.listed rid D o' j hB hx hj W.2.2.1).1
  refine ⟨(o', j), ?_, fun m => ?_⟩
  · refine leaves_mono (leaves_and k (leaves_bind (P' := fun r => ∀ o l, (o, l) ≠ (o', j) → (Pending r.2.2 o l ↔ Pending f o l))
      (leaves_true _) fun y _ => leaves_map (leaves_all _ fun u o l ne => (pending_entered h nx ..).trans (and_iff_left ne)))) fun r q a ne => ?_
    simp only [post, q.2 a.1 a.2 ne]
    split_ifs with c
    · exact q.1 _ _ c
    · rfl
  simp only [post, if_pos now, bind_assoc]
  refine Prog.Same.right _ fun y => ?_
  have pv : privs key (update m (o', j) y) D j = some fun a => image key.1.2 (y a) := by
    simp only [privs, hx, if_pos W, update_self]
  have ready' : ready (patchF key (update m (o', j) y) f) (.enter j n e offset) =
      { (patchF key (update m (o', j) y) f).note rid (withPriv (update (patchB key (update m (o', j) y) D).priv j
        (some fun a => image key.1.2 (y a))) (patchB key (update m (o', j) y) D)) with entry := put f.entry j n (some fun _ => ()) } := by
    rw [← pv, show (patchB key (update m (o', j) y) D).priv = privs key (update m (o', j) y) D from rfl, update_eq_self]
    have : update (patchF key (update m (o', j) y) f).records rid (some (patchB key (update m (o', j) y) D)) =
        (patchF key (update m (o', j) y) f).records := update_eq_self_iff.2 (congrArg (Option.map _) hB).symm
    simp only [ready, Func.note]
    exact congrArg (fun r => ({ patchF key (update m (o', j) y) f with records := r, entry := put f.entry j n (some fun _ => ()) } : (F.setting C C').Func)) this.symm
  rw [patch, left_engine, ready']
  have := adversary_terms g (inv_patch (key := key) (m := update m (o', j) y) h.runs.inv) (j := j) (n := n) (rid := rid)
    (B := patchB key (update m (o', j) y) D) (o := o') ⟨hs, congrArg (Option.map _) hB, hx, ha, hj, st⟩ e offset fun a => image key.1.2 (y a)
  refine (Prog.Same.of_eq (congrArg (fun c => _ <$> port c) this)).trans ?_
  rw [port_map, Functor.map_map, bind_map_left, map_eq_pure_bind]
  refine Prog.Same.right _ fun u => ?_
  have pe := pending_entered h nx e offset (fun a => image key.1.2 (y a)) u
  have np : ¬ Pending (entered f j n rid D o'.sends e offset (fun a => image key.1.2 (y a)) u).2 o' j := fun d => ((pe _ _).1 d).2 rfl
  simp only [if_neg np, map_eq_pure_bind]
  refine Prog.Same.symm ((Prog.Same.sample_pure _ _).trans (.of_eq (congrArg pure (Eq.symm ?_))))
  rw [patch, patchF_off (a := (o', j)) np, ← patchF_off (a := (o', j)) np y]
  have en := enter_withPriv hr (privs key (update m (o', j) y) D) (f.streams D.req.prog rid) (fun a => image key.1.2 (y a)) j o'.sends (D.extend j o'.sends e) () offset u
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have := congrArg Prod.fst en
    exact this
  · refine congrArg (fun ν => ({ s with noise := ν } : F.Home C C')) (funext₂ fun a l => ?_)
    unfold noiseAt withNoise; dsimp only
    split
    · rename_i o₁ e₁
      by_cases c : (o₁, l) = (o', j)
      · cases c
        by_cases b : a.2 < F.most
        · rw [dif_pos ⟨now, b⟩, dif_neg fun d => np d.1, dif_pos ⟨(number_of h e₁).symm, b⟩, update_self, update_self]
        · rw [dif_neg fun d => b d.2, dif_neg fun d => b d.2, dif_neg fun d => b d.2]
      · simp only [pe, and_iff_left c, update_of_ne c]
        split_ifs with b d
        · rfl
        · have : o₁ = o' := by
            have := at_number listed; rw [← d.1, e₁] at this; exact Option.some.inj this
          rw [update_of_ne fun q => c (Prod.ext this q)]
        · rfl
    · rename_i e₁
      rw [dif_neg fun d => by have := at_number listed; rw [← d.1, e₁] at this; cases this]
  · show ({ (patchF key (update m (o', j) y) f).note rid (withPriv (update (privs key (update m (o', j) y) D) j (some fun a => image key.1.2 (y a)))
        ((withPriv (privs key (update m (o', j) y) D) D).enter (f.streams D.req.prog rid) (fun a => image key.1.2 (y a)) j o'.sends (D.extend j o'.sends e) () offset u).2) with
      stand := put f.stand j n (.going rid (o'.sends + 1)), entry := put f.entry j n none } : (F.setting C C').Func) = _
    rw [en]
    have := patch_note (key := key) (m := update m (o', j) y) f rid (withPriv (update D.priv j (some fun a => image key.1.2 (y a)))
      (D.enter (f.streams D.req.prog rid) (fun a => image key.1.2 (y a)) j o'.sends (D.extend j o'.sends e) () offset u).2)
    have q : privs key (update m (o', j) y) (withPriv (update D.priv j (some fun a => image key.1.2 (y a)))
        (D.enter (f.streams D.req.prog rid) (fun a => image key.1.2 (y a)) j o'.sends (D.extend j o'.sends e) () offset u).2) =
        update (privs key (update m (o', j) y) D) j (some fun a => image key.1.2 (y a)) := funext fun l => by
      have gv := put_two (G := F.setting C C') (s := D.given) (i := j) (r := o'.sends) (l := l) (t := o'.sends) (b := D.extend j o'.sends e)
      unfold privs
      rw [show (withPriv _ (D.enter (f.streams D.req.prog rid) (fun a => image key.1.2 (y a)) j o'.sends (D.extend j o'.sends e) () offset u).2).x = .inl o' from hx]
      by_cases b : l = j
      · subst b; rw [update_self]; exact (if_neg fun d => (gv.1 d.2.2.2).1 ⟨rfl, rfl⟩).trans (update_self ..)
      · rw [update_of_ne b, hx]
        exact if_congr (and_congr_right fun _ => and_congr_right fun _ => and_congr (by simp [update_of_ne b])
          (gv.trans (and_iff_right fun d => b d.1))) rfl (update_of_ne b ..)
    rw [patchB, q] at this
    exact congrArg (fun s : (F.setting C C').Func => ({ s with
      stand := put f.stand j n (.going rid (o'.sends + 1)), entry := put f.entry j n none } : (F.setting C C').Func)) this
omit h in
/-- Each call touches at most one cell. -/
theorem code_cells (keeps : Keeps) (x : Q F C C') (u : Left F C C') (hu : Tied X u.1 u.2) :
    Leaves (fun r => Tied X r.2.1 r.2.2) (code (midLeft N X key) (·.1.desk.book) x u) ∧
    (Idle (code (Over.left N X key) (·.1.desk.book)) (code (midLeft N X key) (·.1.desk.book)) (patch key) post x u ∨
      ∃ a, Touches (code (Over.left N X key) (·.1.desk.book)) (code (midLeft N X key) (·.1.desk.book)) (patch key) post x u a) := by
  obtain ⟨s, f⟩ := u
  rcases x with (z | x) | x
  · exact ⟨leaves_map (leaves_all _ fun _ => hu), .inl ⟨leaves_map (leaves_all _ fun _ => rfl), fun m => by simp only [code, Functor.map_map]⟩⟩
  · refine ⟨leaves_mono (keeps p F C C' X N key x _ g hu) fun _ e => e.1, ?_⟩
    have k : Leaves (Stays s f) (midLeft N X key x (s, f)) := leaves_mono (keeps p F C C' X N key x (s, f) g hu) fun _ e => e.2
    revert k
    refine cases_turn (P := fun x => Leaves (Stays s f) (midLeft N X key x (s, f)) →
      Idle (Over.left N X key) (midLeft N X key) (patch key) post x (s, f) ∨
      ∃ a, Touches (Over.left N X key) (midLeft N X key) (patch key) post x (s, f) a) f (fun x hx k => .inl ?_)
      (fun j o k => (start_step hu j o k).symm.imp_right fun e => ⟨_, e⟩) (fun j n e offset hn k => .inr (enter_step g hu j n e offset hn k)) x
    have := shared_patch (N := N) (key := key) g hu x hx
    rw [Idle, mid_shared key x hx] at *
    exact ⟨leaves_mono (leaves_and this.1 k) fun r e => post_congr e.1 e.2, this.2⟩
  · exact ⟨hu, .inl ⟨rfl, fun _ => rfl⟩⟩
end LateLeft
open LateLeft LateLeft.Streams in
theorem stepNoise_of (keeps : Keeps) (start : ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (t),
    Tied X {} (first t)) : StepNoise := by
  intro p F C C' X N key t g α D φ _
  have a := serve_cells (k := code (Over.left N X key) (·.1.desk.book)) (k' := code (midLeft N X key) (·.1.desk.book)) (patch key) post
    (fun u => Tied X u.1 u.2) (fun x u hu => (code_cells g keeps x u hu).1) (fun x u hu => (code_cells g keeps x u hu).2)
    D ({}, first t) 0 (start p F C C' X t) fun a => if_neg fun ⟨_, _, e, _⟩ => nomatch e
  have form (k) : host k (fun u : Left F C C' => u.1.desk.book) = under (ro ν) (code k (·.1.desk.book)) :=
    congrArg (under (ro ν)) (funext₂ fun (x : Q F C C') (s : Left F C C') => by rcases x with (z | x) | x <;> rfl)
  have := congrArg (fun l => mean l fun r => φ r.1) (a _ (ro ν) fun _ => none)
  simp only [mean_lawWith_map, mean_lawWith_serve] at this
  rw [hostL, hostM, form, form]
  exact this.le

end MoulinCores.Run
