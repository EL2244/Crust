import RobustTables.Proof.Rate.InTimeNet
import RobustTables.Proof.Rate.Paths
import RobustTables.Proof.Rate.TidyBatch
import RobustTables.Proof.Rate.Ledger
import RobustTables.Proof.Sound.Whole

/-! # The keys of an attempt are read after its points are named -/
noncomputable section
namespace RobustTables.Rate
namespace InTime
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.Luck.Frame (Walks)
open RobustTables.Sound (keeps keepsNet)
open RobustTables.Sound.Session (mem_attempts nodup_attempts)
open RobustTables.Sound.Timing (Safe Has safe_bind safe_serve key_set make_fixed)
open Ledgers (bk)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {α β : Type} {ε : ℝ} {M : Set Item} {c : Name → Prop}

variable (C C' Q key g Z) in
/-- Each order is carried out in time, and each end meets `t`. -/
def Good (A : X.Office α) (u : Both' Z) (t : α → Both' Z → Prop) : Prop :=
  Safe (fun z => Carries C C' Q key g Z (.inl z)) (fun z u => Safe (Moves C C' Q key g) (fun x s => KeysLate s.1 x) (network C Z z u.1) u.2) A u ∧
    ∀ a u', Carried C C' Q key g Z A u a u' → t a u'
theorem Good.bind {x : X.Office α} {f : α → X.Office β} {u t t'} (h : Good C C' Q key g Z x u t) (h' : ∀ a u', t a u' → Good C C' Q key g Z (f a) u' t') :
    Good C C' Q key g Z (x >>= f) u t' :=
  ⟨safe_bind h.1 fun a w e => (h' a w (h.2 a w e)).1, fun b w e => let ⟨a, v, e₁, e₂⟩ := path_bind.1 e; (h' a v (h.2 a v e₁)).2 b w e₂⟩
theorem Good.pure {a : α} {u} {t : α → Both' Z → Prop} (h : t a u) : Good C C' Q key g Z (pure a) u t := ⟨trivial, fun _ _ ⟨e, e'⟩ => e ▸ e' ▸ h⟩
theorem Good.with {A : X.Office α} {u t} {t' : α → Both' Z → Prop} (h : Good C C' Q key g Z A u t)
    (i : ∀ a u', Carried C C' Q key g Z A u a u' → t a u' → t' a u') : Good C C' Q key g Z A u t' := ⟨h.1, fun a w e => i a w e (h.2 a w e)⟩
theorem safe_mono {Y σ : Type} {R : Y → Type} {step : (x : Y) → σ → R x → σ → Prop} {P P' : Y → σ → Prop} (i : ∀ x s, P x s → P' x s) {A : Prog Y R α} {s}
    (h : Safe step P A s) : Safe step P' A s := by
  induction A generalizing s with
  | ret _ => trivial
  | draw l f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨i _ _ h.1, fun r u e => ih r (h.2 r u e)⟩
theorem Ord.mono {M' : Set Item} (h : M ⊆ M') {z : Bytes ⊕ X.Order} (o : Ord M c z) : Ord M' c z := by
  rcases z with z | x
  · trivial
  cases x with
  | account S y => exact fun j z e => h (o j z e)
  | _ => exact o
variable (fine : X.Fine C C' ε)
include fine
/-- Code whose orders are fair. -/
theorem good_of {A : X.Office α} {post : α → Prop} (w : Walks (Ord M c) post A) {u} (i : Has C key g Z M u) :
    Good C C' Q key g Z A u fun a u' => post a ∧ Has C key g Z M u' ∧ Makes c (bk u.2) (bk u'.2) := by
  induction A generalizing u with
  | ret a => exact .pure ⟨w, i, .refl _⟩
  | draw l f ih => exact ⟨fun b _ => (ih b (w b) i).1, fun a v ⟨b, _, e⟩ => (ih b (w b) i).2 a v e⟩
  | ask x f ih =>
    have t := timed_network (Q := Q) (g := g) keeps fine x ⟨i.1.sane, i.1.net.fixed⟩ (by rw [i.1.key]; simp) i.1.named (w.1.mono i.2)
    have j (r v) (e : Carries C C' Q key g Z (.inl x) u r v) := i.carries keeps keepsNet fine _ _ _ _ e
    exact ⟨⟨safe_mono (fun _ _ e => e.1) t, fun r v e => (ih r (w.2 r) (j r v e)).1⟩, fun a v ⟨r, v', e, e'⟩ =>
      let z := (ih r (w.2 r) (j r v' e)).2 a v e'; ⟨z.1, z.2.1, (t.makes e).trans z.2.2⟩⟩
theorem good_work {x : X.Work α} {f : α → X.Work β} (w : Calmly M c x.run) {K u} (i : Has C key g Z M u) (m : Makes c K (bk u.2))
    (h : ∀ a u', Has C key g Z M u' → Makes c K (bk u'.2) → Good C C' Q key g Z (f a).run u' fun _ v => Has C key g Z M v ∧ Makes c K (bk v.2)) :
    Good C C' Q key g Z (x >>= f).run u fun _ v => Has C key g Z M v ∧ Makes c K (bk v.2) :=
  Good.bind (f := ExceptT.bindCont f) (good_of fine w i) fun r v e => by
    cases r with
    | error _ => exact .pure ⟨e.2.1, m.trans e.2.2⟩
    | ok a => exact h a v e.2.1 (m.trans e.2.2)
/-- One batch makes its own items, and reads keys of its own attempts. -/
theorem good_prepare {A : Mat} {b size u} (i : Has C key g Z M u) : Good C C' Q key g Z (prepare (X := X) A b size).run u
    fun _ v => Has C key g Z (M ∪ {y | y ∈ X.items b}) v ∧ Makes (· ∈ X.attempts b) (bk u.2) (bk v.2) := by
  have own {a} (h : a ∈ X.attempts b) : Item.attempt a ∈ M ∪ {y | y ∈ X.items b} := .inr (((fine.ok.items b).2 _).2 ((mem_attempts fine.ok).1 h))
  have first := (good_of (Q := Q) (c := (· ∈ X.attempts b)) fine (calm_order (.make b) fun a h => (mem_attempts fine.ok).2 (((fine.ok.items b).2 _).1 h)) i).with
    (t' := fun _ v => Has C key g Z (M ∪ {y | y ∈ X.items b}) v ∧ Makes (· ∈ X.attempts b) (bk u.2) (bk v.2))
    fun a v e z => ⟨⟨z.2.1.1, Set.union_subset z.2.1.2 (make_fixed _ (path_call.1 e)).2⟩, z.2.2⟩
  unfold prepare
  rw [orders, does, ExceptT.run_bind_lift]
  refine first.bind fun slot v ⟨j, m⟩ => good_work fine (calm_settle _ _) j m fun _ _ j m => good_work fine (calm_round _ _ trivial) j m fun roots _ j m =>
    good_work fine (work_orders _ (by trivial)) j m fun _ v j m => ?_
  rw [does, ExceptT.run_bind_lift]
  have sub (K) (hK : K ∈ (subsets (X.attempts b).toFinset size).support) : ∀ a ∈ K, a ∈ X.attempts b := by
    unfold subsets at hK
    split at hK
    · rw [PMF.mem_support_uniformOfFinset_iff, mem_powersetCard] at hK
      exact fun a ha => List.mem_toFinset.1 (hK.1 ha)
    · rw [(PMF.mem_support_pure_iff ..).1 hK]; nofun
  refine Good.bind (t := fun K w => w = v ∧ ∀ a ∈ K, a ∈ X.attempts b) ⟨fun _ _ => trivial, fun K w e => ⟨(path_sample.1 e).2, sub K (path_sample.1 e).1⟩⟩ ?_
  rintro K _ ⟨rfl, hK⟩
  refine (good_of fine (post := fun _ => True) ?_ j).with fun _ _ _ z => ⟨z.2.1, m.trans z.2.2⟩
  refine work_seq (calm_settle _ _) fun _ => work_seq (calm_round _ _ trivial) fun o => work_seq (work_does (Walks.sample _)) fun _ =>
    work_seq (calm_round _ _ trivial) fun _ => work_seq (work_forM _ fun a ha => calm_examine _ _ _ (own (hK a (mem_toList.1 ha))) _ _ _) fun _ =>
    work_seq (work_does (Walks.each fun _ => calm_rootOf _ _ _ _ _)) fun _ => work_seq (calm_raise _) fun _ => ?_
  generalize (X.attempts b).filter (· ∉ K) = l
  induction l with
  | nil => exact work_pure _
  | cons a l ih => rw [List.mapM_cons]; exact work_seq (work_seq (work_orders _ trivial) fun _ => work_pure _) fun _ => work_seq ih fun _ => work_pure _

variable (C Q key g Z) in
/-- What holds between two steps of the coordinator. -/
structure Inv (B : Books p) (u : Both' Z) : Prop where
  has : Has C key g Z {y | X.batch y ∈ B.batches.map (·.1)} u
  begun : ∀ a ∈ B.given.map (·.attempt), X.batch (.attempt a) ∈ B.batches.map (·.1)
  nodup : (B.given.map (·.attempt)).Nodup
  count : {a | .attempt a ∈ (bk u.2).made}.encard ≤ B.tries ∧ B.tries ≤ Q
variable {B : Books p} {u : Both' Z}
theorem Inv.batch (i : Inv C Q key g Z B u) {A : Mat} {b size} (ad : B.Admits X Q (.batch b size)) :
    Good C C' Q key g Z (B.afterBatch X b <$> (prepare (X := X) A b size).run) u (Inv C Q key g Z) := by
  obtain ⟨new, -, sz, cap⟩ := ad
  rw [← bind_pure_comp]
  refine ((good_prepare fine i.has).with (t' := fun r v => Inv C Q key g Z (B.afterBatch X b r) v) fun r v e ⟨j, m⟩ => ?_).bind fun _ _ h => .pure h
  have bat : (B.afterBatch X b r).batches.map (·.1) = b :: B.batches.map (·.1) := by cases r <;> rfl
  have tr : (B.afterBatch X b r).tries = B.tries + (X.attempts b).length := by cases r <;> rfl
  have has : Has C key g Z {y | X.batch y ∈ (B.afterBatch X b r).batches.map (·.1)} v := ⟨j.1, fun y hy => j.2 (by
    replace hy : X.batch y = b ∨ X.batch y ∈ B.batches.map (·.1) := List.mem_cons.1 (bat ▸ hy)
    exact hy.symm.imp id ((fine.ok.items b).2 y).2)⟩
  have count : {a | .attempt a ∈ (bk v.2).made}.encard ≤ (B.afterBatch X b r).tries ∧ (B.afterBatch X b r).tries ≤ Q := by
    refine ⟨(Set.encard_le_encard (t := {a | Item.attempt a ∈ (bk u.2).made} ∪ ↑(X.attempts b).toFinset) fun a ha => (m a ha).elim .inl fun h => .inr (List.mem_toFinset.2 h)).trans
      ((Set.encard_union_le _ _).trans ?_), tr ▸ cap⟩
    rw [tr, Set.encard_coe_eq_coe_finsetCard, Nat.cast_add]
    exact add_le_add i.count.1 (Nat.cast_le.2 (List.toFinset_card_le _))
  cases r with
  | error _ => exact ⟨has, fun a h => bat ▸ List.mem_cons_of_mem _ (i.begun a h), i.nodup, count⟩
  | ok x =>
    obtain ⟨K, -, -, hx⟩ := Tidied.prepare_ok (by rw [List.toFinset_card_of_nodup (nodup_attempts fine.ok b)]; exact sz) e
    have giv : (B.afterBatch X b (.ok x)).given = x ++ B.given := rfl
    have own {a} (h : a ∈ x.map (·.attempt)) : X.batch (.attempt a) = b := (mem_attempts fine.ok).1 (List.mem_of_mem_filter (hx ▸ h))
    refine ⟨has, fun a h => ?_, ?_, count⟩
    · rw [giv, List.map_append] at h
      rw [bat]
      exact (List.mem_append.1 h).elim (fun h => own h ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (i.begun a h)
    · rw [giv, List.map_append]
      exact (hx ▸ (nodup_attempts fine.ok b).filter _ : (x.map (·.attempt)).Nodup).append i.nodup fun a u v => new (own u ▸ i.begun a v)
theorem Inv.list (i : Inv C Q key g Z B u) {k e l plan} : Good C C' Q key g Z (B.afterList l <$> Firm.serve (X := X) k e l plan) u (Inv C Q key g Z) := by
  rw [← bind_pure_comp]
  refine (good_of (c := fun _ => False) fine (calm_serve k e l plan) i.has).bind fun r v ⟨_, j, m⟩ => .pure ?_
  have bat : (B.afterList l r).batches = B.batches := by cases r <;> rfl
  have giv : (B.afterList l r).given = B.given := by rw [Books.given, bat]; rfl
  have tr : (B.afterList l r).tries = B.tries := by cases r <;> rfl
  exact ⟨bat ▸ j, by rw [giv, bat]; exact i.begun, giv ▸ i.nodup,
    tr ▸ ⟨(Set.encard_le_encard fun a ha => (m a ha).resolve_right id).trans i.count.1, i.count.2⟩⟩
theorem Inv.session {next : Books p → Turn p} {k n} (i : Inv C Q key g Z B u) : Good C C' Q key g Z (session (X := X) k Q next n B) u (Inv C Q key g Z) := by
  induction n generalizing B u with
  | zero => exact .pure i
  | succ n ih =>
    rw [Firm.session]
    by_cases ad : B.Admits X Q (next B)
    · rw [if_pos ad]
      cases nx : next B with
      | batch b size => rw [nx] at ad; exact (i.batch fine ad).bind fun _ _ j => ih j
      | list l plan => exact (i.list fine).bind fun _ _ j => ih j
      | rest => rw [nx] at ad; exact ad.elim
    · rw [if_neg ad]; exact ih i
/-- The whole coordinator. -/
theorem good_coordinator (next : Books p → Turn p) (n : ℕ) : Good C C' Q key g Z (coordinator X Q next n) ({ own := Z.start }, {}, {}, {}) fun B v =>
    (∀ y ∈ B.given, v.2.1.names (some (.attempt y.attempt)) ≠ none) ∧ (B.given.map (·.attempt)).Nodup ∧
      {a | .attempt a ∈ (bk v.2).made}.encard ≤ B.tries ∧ B.tries ≤ Q := by
  have t := timed_key (Q := Q) (g := g) (Z := Z) (c := fun _ => False) (N := { own := Z.start }) keeps fine ⟨(keeps p X C C' Q ε key g fine).1, fun _ h => h.elim⟩
  have none' {r v} (e : Carries C C' Q key g Z (.inl (.inr .key)) ({ own := Z.start }, {}, {}, {}) r v) : {a | Item.attempt a ∈ (bk v.2).made}.encard ≤ (0 : ℕ) :=
    (Set.encard_eq_zero.2 (Set.eq_empty_of_forall_notMem fun a ha => (t.makes e a ha).elim id id)).le
  refine Good.bind (t := fun r v => Carries C C' Q key g Z (.inl (.inr .key)) ({ own := Z.start }, {}, {}, {}) r v)
    ⟨⟨safe_mono (fun _ _ e => e.1) t, fun _ _ _ => trivial⟩, fun _ _ e => path_call.1 e⟩ fun r v e => ?_
  cases r with
  | none => exact .pure ⟨nofun, List.nodup_nil, none' e, Nat.zero_le _⟩
  | some k =>
    have i : Inv C Q key g Z {} v := ⟨⟨key_set keeps fine e, nofun⟩, nofun, List.nodup_nil, none' e, Nat.zero_le _⟩
    exact (i.session fine).with fun B w _ j =>
      ⟨fun y hy => (j.has.1.net.fixed _ (j.has.2 (j.begun _ (List.mem_map_of_mem hy)))).2, j.nodup, j.count⟩
end InTime
open Common Common.KeyOnly Firm InTime Sound.Timing

theorem inGoodTime : InGoodTime := by
  intro p X C C' Z Q ε H ν key next n fine r hr
  rw [Luck.flat] at hr
  obtain ⟨g, -, -, hr⟩ := fixed_of_lazy hr
  rw [flagged, mem_fixed_serve] at hr
  have good := good_coordinator (Q := Q) (key := key) (g := g) (Z := Z) fine next n
  have one (x) (s : X.State × Prop) (a) (t : X.State × Prop)
      (h : (a, t) ∈ (fixed g ((fun r => (r.1, r.2, s.2 ∧ KeysLate s.1.1 x)) <$> host C C' Q key x s.1)).support) :
      Moves C C' Q key g x s.1 a t.1 ∧ (s.2 → KeysLate s.1.1 x → t.2) := by
    obtain ⟨b, h', e⟩ := mem_fixed_map.1 h
    cases e
    exact ⟨h', fun f i => ⟨f, i⟩⟩
  have safe : Safe (Moves C C' Q key g) (fun x s => KeysLate s.1 x) (together C Z Q next n) ({}, {}, {}) :=
    safe_serve (fun (w : X.Net Z.σ) s => (w, s)) (fun _ _ _ h => h) (fun _ _ _ _ _ h => h) good.1
  have hr' := hr.mono (step' := fun x s a t => Moves C C' Q key g x s.1 a t.1 ∧ (s.2 → KeysLate s.1.1 x → t.2)) fun x s a t h => one x s a t (by cases x <;> exact h)
  exact ⟨Safe.flag (s := (({}, {}, {}), True)) (fun _ _ _ _ h => h) safe hr' trivial,
    good.2 _ _ (path_serve.1 (Ledgers.path_through (step' := Moves C C' Q key g) Prod.fst (fun _ _ _ _ h => h.1) hr'))⟩

end RobustTables.Rate
