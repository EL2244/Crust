import Sylvanite.Proof.Impl.Ind.ShippedRel
/-! All clients together. -/
open Aeneas Aeneas.Std sylvanite_bridge Function
namespace Sylvanite.Ind.Shipped
open Final hiding Bytes
open Final.Model Impl Impl.Hold Tok Tok.Engine Impl.Tok Impl.Tok.Engine Holder holder
open Sylvanite.Comp hiding pure
open scoped Classical
variable {T K St Sk E : Type} {I : sylvanite_core.scheme.Scheme T K St Sk E} {g : Config} {sh : sylvanite_core.scheme.Shape}
  {shows : Bool} {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {H : ∀ q, R q} {M : Model Q R}
  {short : Bytes → Comp Q R (Option Bytes)}

structure Whole (ρ : Serves I g sh S short H) (a : (ℕ → Client K St) × Shared) (m : Mid g × S.Clients) : Prop where
  here : ∀ n, Here (a.1 n) (m.1.w.1 n) (m.1.out n)
  pair : ∀ n v h k, (a.1 n).obj v = some (some h) → (m.1.w.1 n).link v = some (some k) →
    Paired ρ m.2 (a.1 n).job (m.1.w.1 n).period v h k (m.1.key k.no) (m.1.w.2.2.seat k.no)
  old : ∀ n v k, (m.1.w.1 n).link v = some (some k) → k.no < m.1.w.2.1.2
  inj : ∀ n v k n' v' k', (m.1.w.1 n).link v = some (some k) → (m.1.w.1 n').link v' = some (some k') → k.no = k'.no →
    n = n' ∧ v = v'
  blank : ∀ k, m.1.w.2.1.2 ≤ k → m.1.w.2.2.seat k = {}
  lt : ∀ k d j, Sent (m.1.w.2.2.seat k) d j → j < m.2.sessions.length
  one : ∀ k d k' d' j, Sent (m.1.w.2.2.seat k) d j → Sent (m.1.w.2.2.seat k') d' j → k = k' ∧ d = d'
  loads : m.1.loads = m.2.keys.length
  starts : m.1.w.2.2.starts = m.2.sessions.length
  shared : m.1.w.2.2.shared = a.2
  head : m.1.w.2.1.1 = a.2.list.val.head?.map b
  gate : ∀ r ∈ a.2.valid, r ∈ m.2.valid.map Prod.fst
  list : g.trusted → ∀ r ∈ a.2.list.val, b r ∈ a.2.valid

variable {ρ : Serves I g sh S short H} {ps : ℕ → Client K St} {s : Shared} {c : S.Clients}
  {ds : ℕ → Ideal g} {z : Option Bytes × ℕ} {y : Seats} {out key loads}

theorem Here.link {p : Client K St} {d : Ideal g} {o} (a : Here p d o) (v) :
    p.obj v = none ∧ d.link v = none ∨ p.obj v = some none ∧ d.link v = some none ∨
      ∃ h k, p.obj v = some (some h) ∧ d.link v = some (some k) := by
  have := a.names v
  rcases e : p.obj v with _ | _ | h <;> rcases e' : d.link v with _ | _ | k <;> simp_all

/-- One client changes, opening nothing; its open objects keep their jobs. -/
theorem Whole.one_client (a : Whole ρ (ps, s) (⟨(ds, z, y), out, key, loads⟩, c)) (n) {p' d'} (h : Here p' d' (out n))
    (o : ∀ v x k, p'.obj v = some (some x) → d'.link v = some (some k) → (ps n).obj v = some (some x) ∧
      (ds n).link v = some (some k) ∧ ∀ e r t, p'.job e = .sent v r t ↔ (ps n).job e = .sent v r t)
    (pe : (ds n).period ≤ d'.period) :
    Whole ρ (update ps n p', s) (⟨(update ds n d', z, y), out, key, loads⟩, c) := by
  have l : ∀ m v k, (update ds n d' m).link v = some (some k) → (ds m).link v = some (some k) := fun m v k e => by
    by_cases q : m = n
    · subst q; rw [update_self] at e
      rcases h.link v with x | x | ⟨x, k', e₁, e₂⟩
      any_goals simp [e] at x
      cases e.symm.trans e₂; exact (o v x k e₁ e).2.1
    · rwa [update_of_ne q] at e
  refine { a with
    here := fun m => ?_, pair := fun m v x k e e' => ?_, old := fun m v k e => a.old m v k (l _ _ _ e)
    inj := fun m v k m' v' k' e e' => a.inj m v k m' v' k' (l _ _ _ e) (l _ _ _ e') } <;> by_cases q : m = n
  · subst q; simpa only [update_self] using h
  · simpa only [update_of_ne q] using a.here m
  · subst q; simp only [update_self] at e e' ⊢
    obtain ⟨e₁, e₂, j⟩ := o v x k e e'
    have t := a.pair m v x k e₁ e₂
    exact ⟨t.obj, fun e r t' => (j e r t').trans (t.jobs e r t'), ⟨t.era.1.trans pe, t.era.2⟩, t.due⟩
  · simp only [update_of_ne q] at e e' ⊢; exact a.pair m v x k e e'

abbrev Agrees (ρ : Serves I g sh S short H) (shows : Bool) (M : Model Q R) (q : Wire) : Prop :=
  ∀ a m c u, Whole ρ a (m, c) →
    Lift (fun o o' => o.1 = o'.1.1.1 ∧ Whole ρ o.2 (o'.1.1.2, o'.1.2) ∧ o'.2 = u) 0 ((real I g shows q a).eval H)
      ((Model.serve (M := M) (S.clients ⊤) (mid g shows sh short q m) c).run M.step u)

theorem follows_of (hM : M.Fixed H) (st : ∀ q, Agrees ρ shows M q) : Follows g shows sh short I S M := fun A => by
  simp only [Scheme.withClients, midPlay, serve_map, serve_wrap, Functor.map_map, run_map']
  rw [serve_eq_drive]
  refine Lift.eq_of (run_lift_of (Ψ := fun o o' => o.1 = o'.1) fun u => (drive_lift (Whole ρ) ?_ A ?_ u).mono
    (fun _ _ x => x.1) le_rfl) fun _ _ x => x
  · rintro q a ⟨m, c⟩ u w
    simp only [through_serve, run_map, hM.hon]
    exact Lift.map_iff ((st q a m c u w).mono (fun _ _ x => ⟨x.1, x.2.1, x.2.2.symm⟩) le_rfl)
  · refine ⟨fun _ => ⟨fun _ => rfl, fun _ => rfl, by simp, ⟨0, 0, ⟨.inl ⟨rfl, rfl, rfl⟩, by simp⟩, by simp⟩, fun _ => rfl, nofun, nofun⟩,
      nofun, nofun, nofun, fun _ _ => rfl, ?_, ?_, rfl, rfl, rfl, by simp, nofun, by simp⟩
    · rintro _ _ _ ⟨_, _, ⟨⟩⟩
    · rintro _ _ _ _ _ ⟨_, _, ⟨⟩⟩

theorem both_peek (n) : Agrees ρ shows M (.peek n) := by
  rintro ⟨ps, s⟩ ⟨⟨ds, z, y⟩, out, key, loads⟩ c u a
  simp only [real, mid, Ideal.world, pure_def, wrap_pure, serve_map, serve_pure, run_map, run_pure, eval_pure, PMF.pure_map]
  refine Lift.pure ⟨?_, a, rfl⟩
  have h := a.here n
  obtain ⟨per, cnt, q, -, -, e⟩ := h.record
  dsimp only at h q e
  simp only [Client.peek, Ideal.peek, q.words.1, q.words.2, ← h.period, e, h.inputs, h.names, Option.map_map]
  congr 1
  · funext v; congr 1; funext x; simp [b, bytesV]
  · exact (funext h.job).symm

theorem both_tell (n d x) : Agrees ρ shows M (.tell n d x) := by
  rintro ⟨ps, s⟩ ⟨⟨ds, z, y⟩, out, key, loads⟩ c u a
  have h := a.here n
  simp only [real, mid, Ideal.world, pure_def, wrap_pure, serve_map, serve_pure, run_map, run_pure, eval_pure, PMF.pure_map]
  refine Lift.pure ⟨trivial, ?_, rfl⟩
  have : ((ds n).inputs d.val).isSome = ((ps n).inputs d.val).isSome := by
    have := h.inputs d.val; dsimp only at this; rw [this, Option.isSome_map]
  dsimp only
  rw [this]
  split
  · exact a
  refine a.one_client n { h with inputs := fun v => ?_ } (fun v x k e e' => ⟨e, e', fun _ _ _ => .rfl⟩) le_rfl
  simp only [update_apply]; split
  exacts [rfl, h.inputs v]

theorem both_publish (l) : Agrees ρ shows M (.ask (.publish l)) := by
  rintro ⟨ps, s⟩ ⟨⟨ds, z, y⟩, out, key, loads⟩ c u a
  obtain rfl : y.shared = s := a.shared
  simp only [real, mid, Ideal.world, keeper, pure_def, wrap_pure, wrap_map, serve_map, serve_pure, run_map, run_pure,
    eval_pure, PMF.pure_map, publish]
  refine Lift.pure ⟨rfl, ?_, rfl⟩
  split
  · exact { a with shared := rfl, head := rfl, list := ‹_› }
  · exact a

theorem both_vouch (V : Vouches ρ M) (pk r) : Agrees ρ shows M (.ask (.vouch pk r)) := by
  rintro ⟨ps, s⟩ ⟨⟨ds, z, y⟩, out, key, loads⟩ c u a
  obtain rfl : y.shared = s := a.shared
  simp only [real, mid, Ideal.world, keeper, pure_def, wrap_call, turn, wrap_map, serve_map, run_map, eval_pure, PMF.map_comp]
  rw [← PMF.pure_map (fun ok => Prod.map id (ps, ·) (vouched r y.shared ok))]
  refine Lift.map_iff ((V pk r c u).mono ?_ le_rfl)
  rintro _ ⟨⟨o, c'⟩, u'⟩ ⟨rfl, k, e, hk, hv, ok, rfl⟩
  dsimp only at k e hk hv ok
  refine ⟨rfl, ?_, rfl⟩
  simp only [comp_apply, vouched, Prod.map, id]
  refine { a with
    pair := fun n v h k e₁ e₂ => have t := a.pair n v h k e₁ e₂; { t with obj := t.obj.move hv hk fun _ _ _ _ x => e ▸ x }
    lt := e ▸ a.lt, loads := by have := a.loads; dsimp only at this ⊢; omega, starts := e ▸ a.starts, shared := rfl
    head := by split <;> exact a.head, gate := ?_, list := ?_ } <;> split
  · intro x m; rcases List.mem_cons.1 m with rfl | m
    exacts [ok ‹_›, hv _ (a.gate x m)]
  · exact fun x m => hv _ (a.gate x m)
  · exact fun t x m => .tail _ (a.list t x m)
  · exact a.list

theorem both_stop (n) : Agrees ρ shows M (.step n .stop) := by
  rintro ⟨ps, s⟩ ⟨⟨ds, z, y⟩, out, key, loads⟩ c u a
  have h := a.here n
  simp only [real, step, mid, Ideal.world, pure_def, wrap_pure, serve_map, serve_pure, run_map, run_pure, eval_map, eval_pure,
    PMF.pure_map]
  exact Lift.pure ⟨rfl, a.one_client n ⟨fun _ => rfl, fun _ => rfl, h.period, h.record, fun _ => rfl, nofun, nofun⟩ nofun le_rfl, rfl⟩

theorem both_clock (n t) : Agrees ρ shows M (.step n (.clock t)) := by
  rintro ⟨ps, s⟩ ⟨⟨ds, z, y⟩, out, key, loads⟩ c u a
  have h := a.here n
  dsimp only at h
  simp only [real, step, mid, Ideal.world, pure_def, wrap_pure, serve_map, serve_pure, run_map, run_pure, eval_map, eval_pure,
    PMF.pure_map]
  have mx : (max (ps n).clock t).val = max (ps n).clock.val t.val := by
    rcases le_total (ps n).clock t with q | q
    · rw [max_eq_right q, max_eq_right (show (ps n).clock.val ≤ t.val from q)]
    · rw [max_eq_left q, max_eq_left (show t.val ≤ (ps n).clock.val from q)]
  have dv : (max (ps n).clock t).val / g.period.val = max (ds n).period (t.val / g.period.val) := by
    rw [mx, h.period]; exact Monotone.map_max (f := (· / g.period.val)) fun _ _ => Nat.div_le_div_right
  refine Lift.pure ⟨rfl, ?_, rfl⟩
  dsimp only
  split <;> rename_i q
  · rw [max_eq_left q] at dv
    have := a.one_client n (p' := { ps n with clock := max (ps n).clock t }) { h with period := dv.symm }
      (fun v x k e e' => ⟨e, e', fun _ _ _ => .rfl⟩) le_rfl
    rwa [update_eq_self] at this
  · rw [max_eq_right (not_le.1 q).le] at dv
    have lt := Nat.mul_lt_mul_of_pos_right (not_le.1 q) ρ.period
    obtain ⟨per, cnt, r, l, le, -⟩ := h.record
    exact a.one_client n { h with period := dv.symm, record := ⟨per, cnt, r, l, by dsimp only; omega, by
      rw [if_pos (by dsimp only; omega)]; rfl⟩ } (fun v x k e e' => ⟨e, e', fun _ _ _ => .rfl⟩) (not_le.1 q).le

theorem both_collect (n d) : Agrees ρ shows M (.step n (.collect d)) := by
  rintro ⟨ps, s⟩ ⟨⟨ds, z, y⟩, out, key, loads⟩ c u a
  have h := a.here n
  dsimp only at h
  simp only [real, step, mid, h.job, pure_def, serve_pure, run_pure, eval_map, eval_pure, PMF.pure_map]
  refine Lift.pure ⟨?_, ?_, rfl⟩ <;> cases x : (ps n).job d.val <;> simp only [Stage.forget, update_eq_self] <;> try exact a
  · rw [h.out _ _ _ _ x]
  have old : ∀ e w, w ≠ .over → update (ps n).job d.val .over e = w → (ps n).job e = w := fun e w ne q => by
    rw [update_apply] at q; split at q
    exacts [(ne q.symm).elim, q]
  refine a.one_client n { h with
    job := fun v => ?_, home := fun e v r t q => h.home e v r t (old _ _ nofun q)
    out := fun v r t y q => h.out v r t y (old _ _ nofun q) }
    (fun v w k e e' => ⟨e, e', fun e r t => ⟨old _ _ nofun, fun q => ?_⟩⟩) le_rfl
  · simp only [update_apply]; split
    exacts [rfl, h.job v]
  · dsimp only; rw [update_of_ne, q]; rintro rfl; rw [x] at q; cases q

theorem close_eq {α} {x y : Stage α} {v} (ne : y ≠ .over) : x.close v = y ↔ x = y ∧ ∀ r t, y ≠ .sent v r t := by
  cases x <;> simp only [Stage.close]
  case sent w r t =>
    split
    · subst w; exact ⟨fun e => (ne e.symm).elim, fun e => (e.2 _ _ e.1.symm).elim⟩
    · exact ⟨fun e => ⟨e, by rintro _ _ rfl; cases e; exact ‹¬ _› rfl⟩, fun e => e.1⟩
  all_goals exact ⟨fun e => ⟨e, by rintro _ _ rfl; cases e⟩, fun e => e.1⟩

theorem both_close (n v) : Agrees ρ shows M (.step n (.close v)) := by
  rintro ⟨ps, s⟩ ⟨⟨ds, z, y⟩, out, key, loads⟩ c u a
  have h := a.here n
  dsimp only at h
  rcases h.link v with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨x, k, e, e'⟩ <;>
    simp only [real, step, mid, Ideal.world, e, e', Option.join_none, Option.join_some, Option.isNone_none, Option.isNone_some,
      if_true, Bool.false_eq_true, if_false, pure_def, wrap_pure, serve_map, serve_pure, run_map, run_pure, eval_map, eval_pure,
      PMF.pure_map, update_eq_self]
  iterate 2 exact Lift.pure ⟨rfl, a, rfl⟩
  refine Lift.pure ⟨rfl, a.one_client n { h with
    job := fun w => ?_, names := fun w => ?_, home := fun w v' r t q => ?_
    out := fun w r t y q => h.out w r t y ((close_eq (y := .got r t y) nofun).1 q).1 } (fun w x k q q' => ?_) le_rfl, rfl⟩
  · dsimp only; rw [h.job]; cases (ps n).job w <;> simp only [Stage.forget, Stage.close]; split <;> rfl
  · simp only [update_apply]; split
    exacts [rfl, h.names w]
  · obtain ⟨q, ne⟩ := (close_eq (y := .sent v' r t) nofun).1 q
    dsimp only; rw [update_of_ne (by rintro rfl; exact ne _ _ rfl)]; exact h.home _ _ _ _ q
  · have ne : w ≠ v := by rintro rfl; simp at q
    dsimp only at q q'
    rw [update_of_ne ne] at q q'
    exact ⟨q, q', fun e r t => (close_eq (y := .sent w r t) nofun).trans ⟨fun x => x.1, fun x => ⟨x, by rintro _ _ ⟨⟩; exact ne rfl⟩⟩⟩

theorem both_open (O : Ops I Bridge.once) (n v) : Agrees ρ shows M (.step n (.open v)) := by
  rintro ⟨ps, s⟩ ⟨⟨ds, ⟨z, nx⟩, y⟩, out, key, loads⟩ c u a
  have h := a.here n
  have hz : z = s.list.val.head?.map b := a.head
  dsimp only at h
  have quit : step (Q := Q) (R := R) I g shows (.open v) (ps n) s = pure (unmade, ps n) →
      Ideal.world (M := M) (Leak := Leak) shows () (keeper g sh short) (.step n (.open v)) (ds, (z, nx), y) =
        pure (unmade, ds, (z, nx), y) →
      Lift (fun o o' => o.1 = o'.1.1.1 ∧ Whole ρ o.2 (o'.1.1.2, o'.1.2) ∧ o'.2 = u) 0
        ((real I g shows (.step n (.open v)) (ps, s)).eval H) ((Model.serve (M := M) (S.clients ⊤)
          (mid g shows sh short (.step n (.open v)) ⟨(ds, (z, nx), y), out, key, loads⟩) c).run M.step u) := by
    intro e e'
    simp only [real, mid, e]
    erw [e', pure_def, wrap_pure]
    simp only [serve_map, serve_pure, run_map, run_pure, eval_map, eval_pure, PMF.pure_map, update_eq_self]
    exact Lift.pure ⟨rfl, a, rfl⟩
  rcases h.link v with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨x, k, e, e'⟩
  rotate_left
  iterate 2 exact quit (by simp only [step, e]) (by simp only [Ideal.world, e']; rfl)
  rcases hl : s.list.val with _ | ⟨r, l⟩ <;> rw [hl] at hz <;> subst hz
  · refine quit ?_ (by simp only [Ideal.world, e']; rfl)
    simp only [step]
    split
    · rename_i x _ q
      have := (O.new _ _ _ _ _ _ x (val_some.1 q)).2.2.2.2.2.2.1
      simp [alloc.vec.Vec.deref, hl] at this
    · rfl
  obtain ⟨x, ex⟩ := O.made _ _ _ _ g.trusted s.list.deref _ ρ.shape ρ.limit ρ.burst ρ.period
    (by simp [alloc.vec.Vec.deref, hl])
  obtain ⟨w, s₁, s₂, s₃, s₄, s₅, li, s₆, ks, er, sp, jb, wt⟩ := O.new _ _ _ _ _ _ _ ex
  cases Result.ok_injective (s₆.symm.trans ρ.shape)
  obtain rfl : r = x.key_ref := by simpa [alloc.vec.Vec.deref, hl] using li
  simp only [real, step, mid, Ideal.world, e, e', ex, val_ok, List.head?_cons, Option.map_some, pure_def, wrap_pure, serve_map,
    serve_pure, run_map, run_pure, eval_map, eval_pure, PMF.pure_map]
  refine Lift.pure ⟨rfl, ?_, rfl⟩
  have cs : ∀ m w k, (update ds n { ds n with link := update (ds n).link v (some (some ⟨nx, b x.key_ref, (ds n).period, 0⟩)) } m).link w =
      some (some k) → m = n ∧ w = v ∧ k = ⟨nx, b x.key_ref, (ds n).period, 0⟩ ∨ (ds m).link w = some (some k) := fun m w k q => by
    by_cases p : m = n
    · subst p; simp only [update_self, update_apply] at q; split at q
      · cases q; exact .inl ⟨rfl, ‹_›, rfl⟩
      · exact .inr q
    · rw [update_of_ne p] at q; exact .inr q
  have old := a.old
  have inj := a.inj
  dsimp only at old inj ⊢
  refine { a with
    here := fun m => ?_, pair := fun m w x' k q q' => ?_, old := fun m w k q => ?_, inj := fun m w k m' w' k' q q' p => ?_
    blank := fun k q => a.blank k (Nat.le_of_succ_le q), head := by simp [hl] }
  · by_cases p : m = n
    swap; · simpa only [update_of_ne p] using a.here m
    subst p; simp only [update_self]
    refine { h with names := fun w => ?_, home := fun e w r t q => ?_ } <;> simp only [update_apply] <;> split
    exacts [rfl, h.names w, ⟨_, rfl⟩, h.home _ _ _ _ q]
  · by_cases p : m = n
    swap; · simp only [update_of_ne p] at q q' ⊢; exact a.pair m w x' k q q'
    subst p; simp only [update_self, update_apply] at q q' ⊢
    split at q
    swap; · rw [if_neg ‹_›] at q'; exact a.pair m w x' k q q'
    rw [if_pos ‹_›] at q'; cases q; cases q'; subst w
    have bl : y.seat nx = {} := a.blank nx le_rfl
    dsimp only; rw [bl]
    refine ⟨⟨w, ⟨s₁, rfl, s₂, s₃, s₄, s₅⟩, wt, rfl, fun t => a.gate _ (a.list t _ (by simp [hl])), by simp [ks], by simp [ks], nofun,
      fun _ _ => by simp [job, jb], by simp [Phase.isSent], by simp [Hold.opened, jb, sent, Phase.isSent], sp.symm⟩,
      fun d r t => ⟨fun q => ?_, nofun⟩, ⟨le_rfl, by simp [er], .inr sp⟩, le_rfl⟩
    obtain ⟨_, q⟩ := h.home _ _ _ _ q; simp [e] at q
  · rcases cs _ _ _ q with ⟨-, -, rfl⟩ | q
    exacts [Nat.lt_succ_self _, (old _ _ _ q).trans (Nat.lt_succ_self _)]
  · rcases cs _ _ _ q with ⟨a₁, a₂, rfl⟩ | r <;> rcases cs _ _ _ q' with ⟨b₁, b₂, rfl⟩ | r'
    exacts [⟨a₁.trans b₁.symm, a₂.trans b₂.symm⟩, ((old _ _ _ r').ne p.symm).elim, ((old _ _ _ r).ne p).elim, inj _ _ _ _ _ _ r r' p]

theorem barred_forget {p : ℕ → Stage (List Bytes)} {d} (h : ∀ v, d v = (p v).forget) (v x) : Barred d v x ↔ Barred p v x := by
  cases x <;> simp only [Barred, h]
  rename_i e _ _ _; cases p e.val <;> rfl

theorem both_on (n v x e) (G : Matches ρ M x e) : Agrees ρ shows M (.step n (.on v x e)) := by
  rintro ⟨ps, s⟩ ⟨⟨ds, z, y⟩, out, key, loads⟩ c u a
  have h := a.here n
  dsimp only at h
  have keep : ∀ k, Whole ρ (ps, s) (⟨(ds, z, y), out, if (y.seat k).loaded then key else update key k loads, loads⟩, c) := fun k =>
    { a with
      pair := fun m w x' k' q q' => by
        have t := a.pair m w x' k' q q'
        dsimp only at t ⊢
        split
        · exact t
        by_cases p : k'.no = k
        · subst p; rw [update_self]
          exact { t with obj := by simpa [*] using t.obj.renum loads }
        · rwa [update_of_ne p] }
  rcases h.link v with ⟨q, q'⟩ | ⟨q, q'⟩ | ⟨w, k, q, q'⟩
  iterate 2
    simp only [real, step, mid, Ideal.world, q, q', Option.join_none, Option.join_some, pure_def, wrap_pure, serve_map, serve_pure,
      run_map, run_pure, eval_map, eval_pure, PMF.pure_map, update_eq_self]
    exact Lift.pure ⟨rfl, keep _, rfl⟩
  by_cases bar : Barred (ps n).job v x
  · simp only [real, step, mid, Ideal.world, q, q', barred_forget h.job, bar, if_true, Option.join_some, pure_def, wrap_pure,
      serve_map, serve_pure, run_map, run_pure, eval_map, eval_pure, PMF.pure_map, update_eq_self]
    exact Lift.pure ⟨rfl, keep _, rfl⟩
  obtain rfl : loads = c.keys.length := a.loads
  have st : y.starts = c.sessions.length := a.starts
  have := G c (ps n) (ds n) (out n) v w k (key k.no) (y.seat k.no) u h q q' (a.pair n v w k q q') bar
    fun d d' j p p' => (a.one _ _ _ _ _ p p').2
  simp only [real, step, mid, Ideal.world, keeper, q, q', barred_forget h.job, bar, if_false, Option.join_some, Option.map_some,
    Option.getD_some, wrap_map, serve_map, run_map, eval_map, PMF.map_comp, st, show ((ds n).see k x).no = k.no by cases x <;> rfl]
  refine Lift.map_iff (this.mono ?_ le_rfl)
  rintro _ ⟨⟨⟨⟨sw, ⟨go, ok⟩, x', j⟩, ld, o'⟩, c'⟩, _⟩ ⟨⟨wr, r, w', rc, k', rfl, rfl, hh, lk, no, pe, pr, ot, e₁, e₂, gr⟩, rfl⟩
  refine ⟨rfl, ?_, rfl⟩
  simp only [comp_apply]
  dsimp only at hh lk pe pr ot gr e₁ e₂
  subst e₁ e₂
  generalize (ds n).act v k e go ok x = d' at *
  have cs : ∀ m v' k₁, (update ds n d' m).link v' = some (some k₁) →
      m = n ∧ v' = v ∧ k₁ = k' ∨ ¬ (m = n ∧ v' = v) ∧ (ds m).link v' = some (some k₁) := fun m v' k₁ p => by
    by_cases e₁ : m = n
    · subst e₁; rw [update_self, lk, update_apply] at p; split at p
      · cases p; exact .inl ⟨rfl, ‹_›, rfl⟩
      · exact .inr ⟨fun z => ‹¬ _› z.2, p⟩
    · rw [update_of_ne e₁] at p; exact .inr ⟨fun z => e₁ z.1, p⟩
  have up : ∀ m v' k₁, (update ds n d' m).link v' = some (some k₁) → ∃ k₀, (ds m).link v' = some (some k₀) ∧ k₁.no = k₀.no :=
    fun m v' k₁ p => (cs m v' k₁ p).elim (fun ⟨a, b, c⟩ => ⟨k, a ▸ b ▸ q', c ▸ no⟩) fun p => ⟨_, p.2, rfl⟩
  obtain ⟨d₀, sn⟩ := gr.sent
  have sn' : ∀ i d j, Sent (update y.seat k.no x' i) d j → Sent (y.seat i) d j ∨
      j = c.sessions.length ∧ j < c'.sessions.length ∧ i = k.no ∧ d = d₀ := fun i d j p => by
    by_cases e₁ : i = k.no
    · subst e₁; rw [update_self] at p; exact (sn d j p).imp id fun z => ⟨z.1, z.2.1, rfl, z.2.2⟩
    · rw [update_of_ne e₁] at p; exact .inl p
  refine { a with
    here := fun m => ?_, pair := fun m v' w₁ k₁ p p' => ?_, old := fun m v' k₁ p => ?_
    inj := fun m v' k₁ m' v'' k₂ p p' en => ?_, blank := fun i p => ?_, lt := fun i d j p => ?_
    one := fun i d i' d' j p p' => ?_, loads := rfl, starts := rfl, gate := fun r m => gr.valid r (a.gate r m) }
  · by_cases p : m = n
    · subst p; simpa only [update_self] using hh
    · simpa only [update_of_ne p] using a.here m
  · dsimp only at p p' ⊢
    rcases cs _ _ _ p' with ⟨rfl, rfl, rfl⟩ | ⟨ne, p₀⟩
    · simp only [update_self, Option.some.injEq] at p ⊢
      subst p
      rw [no, update_self, pe]
      convert pr using 1
      split
      exacts [rfl, update_self ..]
    have nn : k₁.no ≠ k.no := fun z => ne (a.inj _ _ _ _ _ _ p₀ q' z)
    have ky : (if (y.seat k.no).loaded then key else update key k.no c.keys.length) k₁.no = key k₁.no := by
      split
      exacts [rfl, update_of_ne nn ..]
    rw [update_of_ne nn, ky]
    have mv : ∀ {r n h}, Mirrors ρ c r n h (y.seat k₁.no) → Mirrors ρ c' r n h (y.seat k₁.no) := fun t =>
      t.move gr.valid gr.keys fun d j z p => gr.sessions j z fun d' p' => nn (a.one _ _ _ _ _ p p').1
    by_cases e₁ : m = n
    · subst e₁
      have nv : v' ≠ v := fun z => ne ⟨rfl, z⟩
      simp only [update_self, update_of_ne nv] at p ⊢
      have t := a.pair m v' w₁ k₁ p p₀
      exact ⟨mv t.obj, fun d r t' => (ot d v' r t' nv).trans (t.jobs d r t'), pe ▸ t.era, t.due⟩
    · simp only [update_of_ne e₁] at p ⊢
      have t := a.pair m v' w₁ k₁ p p₀
      exact { t with obj := mv t.obj }
  · obtain ⟨_, p, z⟩ := up _ _ _ p; exact z ▸ a.old _ _ _ p
  · obtain ⟨_, p, z⟩ := up _ _ _ p; obtain ⟨_, p', z'⟩ := up _ _ _ p'
    exact a.inj _ _ _ _ _ _ p p' (z.symm.trans (en.trans z'))
  · dsimp only; rw [update_of_ne (((a.old _ _ _ q').trans_le p).ne')]; exact a.blank i p
  · exact (sn' _ _ _ p).elim (fun p => (a.lt _ _ _ p).trans_le gr.len) fun z => z.2.1
  · rcases sn' _ _ _ p with p | p <;> rcases sn' _ _ _ p' with p' | p'
    · exact a.one _ _ _ _ _ p p'
    · exact ((a.lt _ _ _ p).ne p'.1).elim
    · exact ((a.lt _ _ _ p').ne p.1).elim
    · exact ⟨p.2.2.1.trans p'.2.2.1.symm, p.2.2.2.trans p'.2.2.2.symm⟩

end Sylvanite.Ind.Shipped
