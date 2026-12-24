import Common.Tools.Same
import Graupel.Adaptive.Whole.Witness.Claims
import Graupel.Moves.Witness.SingleSpec
/-! # The game with one committee inside this game: programs in step, and the two logs -/
noncomputable section
namespace Graupel.Reshare.Moves.Control.Single
open Classical Finset Function Common Common.Threshold
open Graupel.Adaptive.Control (mem_fallen count_fall)
open Graupel.Reshare.Control (raised)

section
variable {Q X α β γ δ σ τ : Type} {R : Q → Type} {Y : X → Type} {Rel : α → β → Prop} {p p' : Prog Q R α} {q q' : Prog Q R β}
/-- The two programs run in step, and their results meet Rel. -/
def Lock (Rel : α → β → Prop) (p : Prog Q R α) (q : Prog Q R β) : Prop :=
  ∀ (f : α → Prog Q R Prop) (f' : β → Prog Q R Prop), (∀ a b, Rel a b → (f a).Below (f' b)) → (p >>= f).Below (q >>= f')
theorem Lock.pure {a b} (h : Rel a b) : Lock Rel (pure a : Prog Q R α) (pure b) := fun _ _ u => u a b h
theorem Lock.bind {Rel' : γ → δ → Prop} {g g'} (h : Lock Rel p q) (h' : ∀ a b, Rel a b → Lock Rel' (g a) (g' b)) :
    Lock Rel' (p >>= g) (q >>= g') := fun f f' u => by
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]; exact h _ _ fun a b r => h' a b r f f' u
theorem Lock.both (p : Prog Q R γ) {u : γ → α} {v : γ → β} (h : ∀ c, Rel (u c) (v c)) : Lock Rel (u <$> p) (v <$> p) := fun f f' w => by
  rw [bind_map_left, bind_map_left]; exact .right p fun c => w _ _ (h c)
theorem Lock.ask (x : Q) {k : R x → Prog Q R α} {k' : R x → Prog Q R β} (h : ∀ r, Lock Rel (k r) (k' r)) : Lock Rel (.ask x k) (.ask x k') :=
  fun f f' w => .right (call x) fun r => h r f f' w
theorem Lock.draw (l : PMF γ) {k : γ → Prog Q R α} {k' : γ → Prog Q R β} (h : ∀ c ∈ l.support, Lock Rel (k c) (k' c)) :
    Lock Rel (.draw l k) (.draw l k') := fun f f' w _ g z =>
  (mean_bind ..).trans_le ((mean_mono _ fun c m => h c m f f' w _ g z).trans (mean_bind ..).ge)
theorem Lock.same (e : p.Same p') (e' : q.Same q') (h : Lock Rel p' q') : Lock Rel p q := fun f f' w =>
  (Prog.Below.of_same (e.left f)).trans ((h f f' w).trans (.of_same (e'.left f').symm))
theorem Lock.run {h : (x : X) → σ → Prog Q R (Y x × σ)} {h' : (x : X) → τ → Prog Q R (Y x × τ)} {I : σ → τ → Prop} {o : X → Bool}
    (step : ∀ x s t, o x = false → I s t → Lock (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) (h x s) (h' x t)) {p : Prog X Y α}
    (c : Law.Calls o p 0) {s t} (i : I s t) : Lock (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) (p.serve h s) (p.serve h' t) := by
  induction p generalizing s t with
  | ret a => exact .pure ⟨rfl, i⟩
  | draw l k ih => exact .draw l fun b m => ih b (c b m) i
  | ask x k ih =>
    refine (step x s t (by simpa using c.1) i).bind ?_
    rintro ⟨y, s⟩ ⟨_, t⟩ ⟨rfl, i⟩
    exact ih y (by simpa using c.2 y) i
theorem below_closed {p : Prog Q R Prop} (c : Closed γ) {f : γ → Prog Q R Prop} (h : ∀ x, p.Below (f x)) : p.Below (closed c >>= f) := by
  induction c with
  | ret a => exact h a
  | draw l k ih => exact fun _ g z => (le_mean l fun b _ => ih b _ g z).trans (mean_bind ..).ge
  | ask e => exact e.elim
end

variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {t : Table}
variable (L t) in
/-- The input that a party of committee 0 reads. -/
def reads (x : Command Graupel.types ⊕ Input) : Option Input := input ⟨0, L.t 0, L.n 0, t, 0, 0, 0⟩ x
theorem input_eq {p : Secrets} (pk : p.table.pk = t.pk) (eT : p.T = L.t 0) (eN : p.N = L.n 0) (x) : input p x = reads L t x := by
  unfold reads input; rw [pk, eT, eN]
variable (kem) in
/-- The request for the machines of committee 0. -/
def upward (q : Threshold.Request Graupel.types) : Threshold.Request (types L kem.EK) :=
  ⟨⟨q.share.key, committee 0⟩, q.signers.image (0, ·), q.msg, .inl q.aux⟩
theorem share_of {q} (h : (reads L t (.inl (.sign q))).isSome) : q.share = ⟨t.pk, Graupel.committee (L.t 0) (L.n 0)⟩ := by
  obtain ⟨s, _, _, _ | ⟨_, _⟩⟩ := q
  · cases h
  · by_contra n
    rw [reads, input, if_neg n] at h; cases h
theorem upward_inj {q q'} (h : (reads L t (.inl (.sign q))).isSome) (h' : (reads L t (.inl (.sign q'))).isSome)
    (e : upward (L := L) kem q = upward kem q') : q = q' := by
  have s := (share_of h).trans (share_of h').symm
  obtain ⟨_, _, _, _⟩ := q; obtain ⟨_, _, _, _⟩ := q'
  obtain ⟨-, a, rfl, b⟩ := Threshold.Request.mk.inj e
  cases s; cases b
  cases image_injective (fun _ _ u => congrArg Prod.snd u) a; rfl
theorem raised_sign {x q'} (e : raised (L := L) (kem := kem) 0 x = .inl (.sign q')) : ∃ q, x = .inl (.sign q) ∧ q' = upward kem q := by
  rcases x with (_ | _ | q | _ | _) | _ <;> cases e
  exact ⟨q, rfl, rfl⟩
theorem left_raised (x) : (raised (L := L) (kem := kem) 0 x).isLeft = x.isLeft := by rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
theorem raised_input {x y} (e : raised (L := L) (kem := kem) 0 x = .inr (.inl y)) : x = .inr y := by
  rcases x with (_ | _ | _ | _ | _) | _ <;> cases e
  rfl
variable (F t) in
/-- The event of this game for an event of that game. A step on an input that no party reads has none. -/
def up : Threshold.Event (One F) → Option (Threshold.Event (scheme F))
  | .corrupt i => some (.corrupt (0, i))
  | .step i run x o _ => if (reads L t x).isSome then some (.step (0, i) run (raised 0 x) (.inl o) (notes t.pk (Sum.inl o : _ ⊕ Reply kem.CT))) else none
variable (t) in
/-- The log w of that game and the log v of this one. -/
structure Logs (w : Log (One F)) (v : Log (scheme F)) : Prop where
  events : v.events = w.events.filterMap (up F t)
  noted : ∀ i run x o n, .step i run x o n ∈ w.events → n = Graupel.notes o ∧ (¬ (reads L t x).isSome → o = Output.refused)
  few : 0 < L.t 0 → #(Adaptive.Control.fallen w) < L.t 0
  pk : w.pub.pk = t.pk ∧ v.pub.1.pk = t.pk
theorem still {w : Log (One F)} {i run x o n} : Adaptive.Control.fallen w = Adaptive.Control.fallen (w.add (.step i run x o n)) :=
  ext fun j => by simp [mem_fallen, Log.Corrupt, Log.add]
namespace Logs
variable {w : Log (One F)} {v : Log (scheme F)} (h : Logs t w v)
include h
theorem corrupt {s} : v.Corrupt s ↔ s.1 = 0 ∧ w.Corrupt s.2 := by
  simp only [Log.Corrupt, h.events, List.mem_filterMap]
  refine ⟨?_, fun ⟨a, m⟩ => ⟨_, m, by obtain ⟨_, _⟩ := s; cases a; rfl⟩⟩
  rintro ⟨_ | _, m, e⟩
  · simp only [up] at e; split_ifs at e; cases e
  · cases e; exact ⟨rfl, m⟩
theorem down {s run y o n} (m : .step s run y o n ∈ v.events) : ∃ x o', s.1 = 0 ∧ (reads L t x).isSome ∧ y = raised 0 x ∧ o = .inl o' ∧
    n = notes t.pk (Sum.inl o' : _ ⊕ Reply kem.CT) ∧ .step s.2 run x o' (Graupel.notes o') ∈ w.events := by
  obtain ⟨_ | _, u, e⟩ := List.mem_filterMap.1 (h.events ▸ m)
  · simp only [up] at e; split_ifs at e with a; cases e
    exact ⟨_, _, rfl, a, rfl, rfl, rfl, (h.noted _ _ _ _ _ u).1 ▸ u⟩
  · cases e
theorem rises {i run x o n} (m : .step i run x o n ∈ w.events) (a : (reads L t x).isSome) :
    .step (0, i) run (raised 0 x) (.inl o) (notes t.pk (Sum.inl o : _ ⊕ Reply kem.CT)) ∈ v.events :=
  h.events ▸ List.mem_filterMap.2 ⟨_, m, if_pos a⟩
theorem signed {s run q'} (m : v.Started s run (.sign q')) :
    ∃ q, (reads L t (.inl (.sign q))).isSome ∧ q' = upward kem q ∧ w.Started s.2 run (.sign q) := by
  obtain ⟨_, _, m⟩ := m
  obtain ⟨x, _, -, a, e, -, -, u⟩ := h.down m
  obtain ⟨q, rfl, rfl⟩ := raised_sign e.symm
  exact ⟨q, a, rfl, _, _, u⟩
theorem signed' {j run q} (a : (reads L t (.inl (.sign q))).isSome) (m : v.Started (0, j) run (.sign (upward kem q))) :
    w.Started j run (.sign q) := let ⟨_, a', e, m⟩ := h.signed m; upward_inj a a' e ▸ m
theorem released {j run y} (m : v.Noted (0, j) run (.release y)) : w.Noted j run (.release y) := by
  obtain ⟨_, _, _, m, n⟩ := m
  obtain ⟨x, o, -, -, -, -, rfl, u⟩ := h.down m
  refine ⟨_, _, _, u, ?_⟩
  cases o <;> first | cases List.mem_singleton.1 n; exact .head _ | cases n
theorem finished {j q y} (a : (reads L t (.inl (.sign q))).isSome) (m : Finished v y (0, j) (upward kem q)) :
    Adaptive.Finished F.base _ _ w y j q := by
  obtain ⟨any, run, x, x', s, n, e, e'⟩ := m
  obtain ⟨_, _, -, -, u, o, -, e⟩ := h.down e
  obtain ⟨_, _, -, -, u', o', -, e'⟩ := h.down e'
  cases raised_input u.symm; cases raised_input u'.symm; cases o; cases o'
  exact ⟨any, run, x, x', h.signed' a s, h.released n, e, e'⟩
theorem fresh {i run x} (a : x.isLeft → ∀ c, ¬ w.Started i run c) (l : (raised (kem := kem) (0 : L.Place) x).isLeft) (c) : ¬ v.Started (0, i) run c := by
  rintro ⟨_, _, m⟩
  obtain ⟨y, _, -, -, e, -, -, u⟩ := h.down m
  obtain ⟨c', rfl⟩ := Sum.isLeft_iff.1 ((left_raised y).symm.trans (congrArg Sum.isLeft e).symm)
  exact a ((left_raised x).symm.trans l) c' ⟨_, _, u⟩
theorem only {r} (c : Covered v r) : r = 0 := by
  obtain c | ⟨_, _, -, -, -, _, _, _, _, ⟨_, _, m⟩, -⟩ := c
  · exact c
  obtain ⟨x, _, -, -, e, -⟩ := h.down m
  rcases x with (_ | _ | _ | _ | _) | _ <;> cases e
theorem fit (pos : 0 < L.t 0) : Fit v := fun r c => by
  cases h.only c
  exact (card_le_card fun j m => mem_fallen.2 (h.corrupt.1 (mem_filter.1 m).2).2).trans_lt (h.few pos)
theorem step {i run x o} (a : (reads L t x).isSome) : Logs t (w.add (.step i run x o (Graupel.notes o)))
    (v.add (.step (0, i) run (raised 0 x) (.inl o) (notes t.pk (Sum.inl o : _ ⊕ Reply kem.CT)))) :=
  ⟨by simp only [Log.add, List.filterMap_cons, up, if_pos a, h.events], fun _ _ _ _ _ m => (List.mem_cons.1 m).elim
    (fun e => by cases e; exact ⟨rfl, fun n => (n a).elim⟩) (h.noted _ _ _ _ _), still ▸ h.few, h.pk⟩
theorem skip {i run x} (a : ¬ (reads L t x).isSome) : Logs t (w.add (.step i run x Output.refused [])) v :=
  ⟨by simp only [Log.add, List.filterMap_cons, up, if_neg a, h.events], fun _ _ _ _ _ m => (List.mem_cons.1 m).elim
    (fun e => by cases e; exact ⟨rfl, fun _ => rfl⟩) (h.noted _ _ _ _ _), still ▸ h.few, h.pk⟩
theorem fall {i} (c : (Adaptive.model F.base _ _).corruptible w i) : Logs t (w.add (.corrupt i)) (v.add (.corrupt (0, i))) :=
  ⟨by simp only [Log.add, List.filterMap_cons, up, h.events], fun _ _ _ _ _ m => h.noted _ _ _ _ _ (by simpa [Log.add] using m), fun _ => count_fall.trans_lt c, h.pk⟩
theorem caps : blocks v ≤ Adaptive.blocks F.base _ _ w ∧ (attempts v).ncard ≤ (Adaptive.attempts F.base _ _ w).ncard ∧ requests v = 0 := by
  refine ⟨?_, Set.ncard_le_ncard (fun x ⟨s, run, _, I, m, e, a⟩ => ?_) ?_, ?_⟩
  · unfold blocks Adaptive.blocks
    rw [h.events]
    induction w.events with
    | nil => rfl
    | cons e l ih =>
      rcases e with ⟨i, run, x, o, n⟩ | i
      swap; · simpa [up] using ih
      simp only [List.filterMap_cons, up]
      split_ifs
      · refine Nat.add_le_add (le_of_eq ?_) ih
        rcases x with (_ | _ | _ | _ | _ | _) | _ <;> rfl
      · exact ih.trans (Nat.le_add_left ..)
  · obtain ⟨q, -, rfl, u⟩ := h.signed m
    exact ⟨_, run, q, I, u, Sum.inl.inj e, a⟩
  · let f : Threshold.Event (One F) × Attempt → Digest × Attempt := fun y => (match y.1 with
      | .step _ _ (.inl (.sign ⟨_, _, _, .inr b⟩)) .. => b.1 | _ => 0, y.2)
    refine ((w.events.toFinset ×ˢ univ).image f).finite_toSet.subset ?_
    rintro ⟨rid, a⟩ ⟨i, run, ⟨_, _, _, _⟩, I, ⟨o, n, e⟩, rfl, -⟩
    exact mem_coe.2 (mem_image.2 ⟨(_, a), mem_product.2 ⟨List.mem_toFinset.2 e, mem_univ _⟩, rfl⟩)
  · refine List.sum_eq_zero fun k m => ?_
    obtain ⟨⟨s, run, y, o, n⟩ | _, u, rfl⟩ := List.mem_map.1 m
    · obtain ⟨x, _, -, -, rfl, -⟩ := h.down u
      rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
    · rfl
theorem steps {i run x} (a : (reads L t x).isSome) (ok : Falls.Steps F.base _ _ w i run x) : Steps F v (0, i) run (raised 0 x) := by
  obtain ⟨b, c, d⟩ := (h.step (i := i) (run := run) (o := .refused) a).caps
  have one (o n o' n' s r c) (u : (v.add (.step (0, i) run (raised 0 x) o n)).Started s r c) : (v.add (.step (0, i) run (raised 0 x) o' n')).Started s r c := by
    generalize raised (kem := kem) (0 : L.Place) x = y at u
    obtain ⟨_, _, u⟩ := u
    rcases List.mem_cons.1 u with e | u
    exacts [by cases e; exact ⟨_, _, .head _⟩, ⟨_, _, .tail _ u⟩]
  have any (o n o' n') : (v.add (.step (0, i) run (raised 0 x) o n)).Started = (v.add (.step (0, i) run (raised 0 x) o' n')).Started :=
    funext₃ fun _ _ _ => propext ⟨one _ _ _ _ _ _ _, one _ _ _ _ _ _ _⟩
  have same : attempts (v.add (.step (0, i) run (raised 0 x) (Sum.inr Reply.refused) [])) =
      attempts (v.add (.step (0, i) run (raised 0 x) (.inl .refused) (notes t.pk (Sum.inl .refused : _ ⊕ Reply kem.CT)))) := by
    simp only [attempts, any (.inr .refused) [] (.inl .refused) (notes t.pk (Sum.inl .refused : _ ⊕ Reply kem.CT))]
  refine ⟨fun u => ok.1 (h.corrupt.1 u).2, ⟨le_trans (le_of_eq ?_) (b.trans ok.2.1.1), same ▸ c.trans ok.2.1.2,
    le_trans (le_of_eq ?_) (d.trans_le (Nat.zero_le _))⟩, h.fresh ok.2.2⟩
  all_goals rcases x with (_ | _ | _ | _ | _ | _) | _ <;> rfl
/-- A message that is new in that game is new in this one. -/
theorem new {did did' f} (born : (Adaptive.model F.base _ _).Protects w true f.origin)
    (began : ∀ c q', did' c q' → ∃ run, v.Started c run (.sign q'))
    (back : ∀ j q, (reads L t (.inl (.sign q))).isSome → did' (0, j) (upward kem q) → did j q)
    (u : (Adaptive.model F.base _ _).New w did true 4 f) (origin : f.origin = ⟨t.pk, Graupel.committee (L.t 0) (L.n 0)⟩) :
    Fit v ∧ New v did' f.msg := by
  have pos : 0 < L.t 0 := (Nat.zero_le _).trans_lt (origin ▸ born.2 _ .first :)
  have honest (k k' j) : (model F).Honest v k (0, j) ↔ (Adaptive.model F.base _ _).Honest w k' j := by
    simp [Model.Honest, Log.Party, scheme, model, Adaptive.scheme, Adaptive.model]
    exact ((h.corrupt (s := (0, j))).trans (and_iff_right rfl)).not
  refine ⟨h.fit pos, fun r c ⟨q', ⟨_, msg⟩, enough, all, exact⟩ => ?_⟩
  cases h.only c
  have inside {D : Seat L → Prop} (enough : (model F).Enough v (holding v 0) D) {P : Finset Party}
      (m : ∀ j, j.val < L.n 0 → D (0, j) ∨ ¬ (model F).Honest v (holding v 0) (0, j) → j ∈ P) : L.t 0 ≤ #P := le_trans enough (card_le_card_of_injOn Prod.snd (fun ⟨a, j⟩ n => by
        obtain ⟨n, p⟩ := mem_filter.1 (mem_coe.1 n); obtain ⟨rfl, n⟩ := (mem_filter.1 n).2; exact m j n p)
      fun a n b n' e => Prod.ext ((mem_filter.1 (mem_filter.1 (mem_coe.1 n)).1).2.1.trans (mem_filter.1 (mem_filter.1 (mem_coe.1 n')).1).2.1.symm) e)
  obtain ⟨c, d⟩ : ∃ c, did' c q' := by
    refine by_contra fun no => (inside enough (P := Adaptive.Control.fallen w) fun j _ p => ?_).not_gt (h.few pos)
    simpa [mem_fallen, Model.Honest, Log.Party, Adaptive.scheme, Adaptive.model] using
      mt (honest _ f.origin j).2 (p.resolve_left fun d => no ⟨_, d.1⟩)
  obtain ⟨_, s⟩ := began _ _ d
  obtain ⟨q, a, rfl, -⟩ := h.signed s
  refine u _ .first ⟨q, ⟨(share_of a).trans origin.symm, msg⟩, origin ▸ inside enough fun j n p => mem_filter.2
    ⟨mem_filter.2 ⟨mem_univ _, n⟩, p.imp (fun d => back j q a d.1) (mt (honest ..).2)⟩,
    fun j m g => back j q a (all (0, j) (mem_image_of_mem _ m) ((honest ..).2 g)).1, fun _ j g ⟨y, _, rfl, run, ⟨_, _, s⟩, x, o, n, e, m⟩ => ⟨?_, nofun⟩⟩
  obtain ⟨rfl, read⟩ := h.noted _ _ _ _ _ e
  have a' : (reads L t x).isSome := by_contra fun n => by rw [read n] at m; cases m
  obtain ⟨i, m', e⟩ := mem_image.1 (exact rfl (0, j) ((honest ..).2 g) ⟨y, _, rfl, run, ⟨_, _, h.rises s a⟩, _, _, _, h.rises e a', by
    cases o <;> first | cases List.mem_singleton.1 m; exact .head _ | cases m⟩).1
  exact (Prod.mk.inj e).2 ▸ m'
theorem origin {k} (born : w.Born k) : k = ⟨t.pk, Graupel.committee (L.t 0) (L.n 0)⟩ := by
  obtain e | ⟨_, -, _, -, _, _, -, _, o, _, e, m⟩ := born
  · exact h.pk.1 ▸ e
  · obtain ⟨rfl, -⟩ := h.noted _ _ _ _ _ e
    cases o <;> simp [Graupel.notes] at m
end Logs
end Graupel.Reshare.Moves.Control.Single
