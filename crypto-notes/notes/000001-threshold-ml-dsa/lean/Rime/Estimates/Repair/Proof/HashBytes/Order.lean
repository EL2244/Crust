import Common.Hops.Proof.LawVia
import Rime.Estimates.Repair.Proof.HashBytes.OrderMove
import Rime.Estimates.Repair.Proof.HashBytes.OrderStep
open Common.Hop Rime.Estimates.Recorded
noncomputable section
namespace Rime.Estimates.Repair.Whole
open Rime.Estimates.Whole
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Encoding
variable {G : Setting} {T : Signer G} {C : Coding T} {α β : Type}
structure Kept (ok : T.Link → Prop) (s : State T) : Prop where
  label : ∀ p ∈ s.description, p.name.length < 256
  insts : ∀ y ∈ s.runs, ∀ a ∈ y.2, Shaped a
  links : ∀ k, ok (s.links k)
  log : ∀ y ∈ s.log, ∀ ct pts, y.2.2 = .answer ct pts → ∀ x ∈ pts, ¬ Headed x.2
  free : ¬ Marked s
theorem proper_run {p : Y T α} {P : α → Prop} (h : Tidy C p P) {f : Option α → β} {P' : β → Prop}
    (e : ∀ o, (∀ a ∈ o, P a) → P' (f o)) : Proper (Good C) Rare (f <$> p.run) P' := proper_map (proper_mono h e)
theorem proper_then {γ : Type} {p : Y T α} {P : α → Prop} (h : Tidy C p P) {q : Y T γ} (h' : Tidy C q fun _ => True)
    {k : α → Option γ} {f : Option α → Option γ → β} {P' : β → Prop} (e : ∀ o b, (∀ a ∈ o, P a) → P' (f o b)) :
    Proper (Good C) Rare (p.run >>= fun o => f o <$> o.elim q.run fun x => pure (k x)) P' :=
  proper_bind h fun o t => proper_map (proper_elim (fun _ => proper_mono h' fun b _ => e o b t) fun _ _ => proper_pure (e o _ t))
theorem points_bare {ok : T.Link → Prop} {s : State T} (h : Kept ok s) (gid : Dig) : ∀ x ∈ points (under s.log gid), ¬ Headed x := by
  intro x m
  obtain ⟨⟨i, n⟩, a, b⟩ := List.mem_flatMap.1 m
  obtain ⟨y, c, e⟩ := List.mem_map.1 a
  cases n with
  | answer ct pts => obtain ⟨u, d, rfl⟩ := List.mem_map.1 b; exact h.log y (List.mem_of_mem_filter c) ct pts (by rw [e]) u d
  | _ => cases b
variable [Caps]
theorem proper_answer (S : C.Sound) (z : Sizes C.w) (t : Tagged C) {ok : T.Link → Prop} (c : ∀ g a room x s, ¬ Half g.rho → ok s →
    Proper (GoodAsk C) RareAsk (T.step g a room x s) fun r => ok r.2.1 ∧ Plainly r.2.2) (x : Call T) (s : State T) (f : C.Fair x)
    (h : Kept ok s) : Proper (Good C) Rare (Repair.answer x s) fun r => Kept ok r.2 ∨ Marked r.2 := by
  cases x with
  | ora => exact f.elim
  | name p =>
    refine proper_pure (.inl ?_); dsimp only; split_ifs
    · exact ⟨by rintro _ ⟨⟩; exact f, h.insts, h.links, h.log, h.free⟩
    · exact h
  | start i =>
    dsimp only [Repair.answer]; split
    · next p e =>
      refine proper_ite (fun _ => proper_run (tidy_start S z (h.label p e) _ i) fun o k => .inl ⟨h.label, ?_, h.links, h.log, h.free⟩) fun _ => .inl h
      refine List.forall_mem_append.2 ⟨h.insts, List.forall_mem_singleton.2 fun a m => ?_⟩
      obtain ⟨y, u, rfl⟩ := Option.map_eq_some_iff.1 m; exact k y u
    · exact .inl h
  | step m r =>
    dsimp only [Repair.answer]; split
    · next p i a e e' =>
      refine proper_then (tidy_step S z (h.label p e) _ i t (h.insts _ (List.mem_of_getElem? e') a rfl) r) (tidy_spill S z i a r) fun o _ k =>
        .inl ⟨h.label, fun y u => (List.mem_or_eq_of_mem_set u).elim (h.insts y) ?_, h.links, h.log, h.free⟩
      rintro rfl b v
      obtain ⟨y, u, w⟩ := Option.bind_eq_some_iff.1 v; exact k y u b w
    · exact .inl h
  | recover i r =>
    dsimp only [Repair.answer]; split
    · next p e => exact proper_ite (fun _ => proper_then (tidy_recover S z t (h.label p e) _ i r)
        (tidy_unboxed S z (h.label p e) _ i r) fun o _ _ =>
        (Classical.em _).symm.imp_left fun n => ⟨h.label, h.insts, h.links, h.log, n⟩) fun _ => .inl h
    · exact .inl h
  | request n l x =>
    dsimp only [Repair.answer]; split
    · next g a e =>
      refine proper_map (proper_mono (proper_via (proper_held S a) (c g _ _ x _
        (fun k => h.free ⟨_, List.mem_of_getElem? e, k⟩) (h.links _))) fun r k => .inl ⟨h.label, h.insts, fun j => ?_, ?_, h.free⟩)
      · dsimp only; rw [update_apply]; split_ifs
        · exact k.1
        · exact h.links j
      · refine List.forall_mem_append.2 ⟨fun y u ct pts v => ?_, h.log⟩
        obtain ⟨w, t, rfl⟩ := List.mem_map.1 u
        exact k.2 ct pts (v ▸ t)
    · exact .inl h
  | away i x => exact proper_ite (fun _ => proper_run (tidy_away S z _ f) fun _ _ =>
      .inl ⟨h.label, h.insts, h.links, h.log, h.free⟩) fun _ => .inl h
  | publish k r q =>
    refine proper_run (P := fun y => Kept ok y.2) (tidy_bind (tidy_some _) fun p e => tidy_then (tidy_any _) fun _ =>
      tidy_bind (tidy_check S z (h.label p e) r) fun _ _ => tidy_then (tidy_need _) fun _ => tidy_then (tidy_seatKem S z ..) fun _ =>
      tidy_pure ⟨h.label, h.insts, h.links, h.log, h.free⟩) fun o u => .inl ?_
    cases o; exacts [h, u _ rfl]
  | give n q ek =>
    dsimp only [Repair.answer]; split
    · split
      · exact proper_run (tidy_give S z ..) fun _ _ => .inl ⟨h.label, h.insts, h.links, h.log, h.free⟩
      · exact .inl h
    · exact .inl h
  | take k r q l =>
    refine proper_run (P := fun y => Kept ok y.2) (tidy_bind (tidy_some _) fun p e => tidy_then (tidy_any _) fun _ =>
      tidy_bind (tidy_check S z (h.label p e) r) fun _ _ => tidy_then (tidy_any _) fun _ => tidy_then (tidy_need _) fun _ =>
      tidy_then (tidy_seatKem S z ..) fun _ => tidy_then (tidy_offered S z ..) fun _ => tidy_then (tidy_ids S z ..) fun _ => ?_)
      fun o u => .inl (by cases o; exacts [h, u _ rfl])
    split
    · next y v => exact tidy_lift (proper_run (tidy_rebox S z _ _ q t _ (found_len z.few v)) fun _ _ =>
        ⟨h.label, h.insts, h.links, h.log, h.free⟩)
    · exact tidy_pure ⟨h.label, h.insts, h.links, h.log, h.free⟩
  | reload k r q b =>
    refine proper_run (P := fun y => Kept ok y.2 ∨ Marked y.2) (tidy_bind (tidy_some _) fun p e => tidy_then (tidy_any _) fun _ =>
      tidy_then (tidy_reopen S z _ q (h.label p e) r b) fun _ => tidy_lift (proper_run (tidy_load S z t ..) fun _ _ =>
        (Classical.em _).symm.imp_left fun n => ⟨h.label, h.insts, h.links, h.log, n⟩)) fun o u => ?_
    cases o; exacts [.inl h, u _ rfl]
  | other a w x => exact proper_ite (fun _ => proper_run (tidy_then (tidy_abroad S z f.1) fun _ => tidy_work S z _ _ f.2) fun _ _ =>
      .inl ⟨h.label, h.insts, h.links, h.log, h.free⟩) fun _ => .inl h
  | bare k x => exact proper_map (proper_ite (fun _ => proper_mono (tidy_bare S z _ x) fun _ _ => .inl h) fun _ => .inl h)
theorem orders : Orders := by
  rintro G T C l S z ⟨t, ok, e, c⟩ hl
  have found' (f : Forgery G) (s : State T) (h : Kept ok s) :
      Proper (Good C) Rare (found f s) fun o => ∀ g ∈ o, g.rho = f.recoveryData.publicValues.rho :=
    proper_elim (fun _ _ m => nomatch m) fun p m => tidy_check S z (h.label p m) _
  have split : ∃ k : Forgery G → State T → Group G → X T Bool, (∀ f s, raise (l f s) = found f s >>= fun o => o.elim (pure false) (k f s)) ∧
      ∀ f s g, Kept ok s → ¬ Half g.rho → Proper (Good C) Rare (k f s g) fun _ => True := by
    rcases hl with ⟨c, rfl⟩ | ⟨E, rfl⟩
    · refine ⟨fun f s g => verdict T c (fun y => call (Ora.f y)) g.pk (under s.log g.gid) f.ctx f.msg f.first f.second,
        fun f s => (raise_lower _).trans ?_, fun f s g _ n => proper_verdict (fine_ora S) T c (k := g.pk) n ..⟩
      unfold found; cases s.description <;> rfl
    · refine ⟨fun f s g => Recorded.verdict E (fun y => call (Ora.f y)) g.pk (under s.log g.gid) f.ctx f.msg f.first,
        fun f s => (raise_lower _).trans ?_, fun f s g h n => proper_bind (proper_pointOf (fine_ora S) (k := g.pk) n ..) fun _ _ =>
          proper_bind (proper_heads (fine_ora S) (points_bare h _)) fun _ _ => trivial⟩
      unfold found; cases s.description <;> rfl
  obtain ⟨k, e₁, e₂⟩ := split
  refine ⟨Kept ok, ?_, proper_answer S z t c, fun f s h => proper_mono (found' f s h) fun _ _ => trivial, fun f s h n => ?_,
    fun f s => ⟨_, e₁ f s, rfl⟩⟩
  · refine (raise_lower _).symm ▸ proper_bind (proper_sample _) fun _ _ => proper_bind (proper_sample _) fun _ _ =>
      proper_bind (proper_each (P := fun _ _ => True) fun i =>
      proper_ite (fun _ => proper_mono (tidy_H S z (x := .identity _) trivial) fun _ _ => trivial) fun _ => trivial) fun _ _ => ?_
    exact ⟨fun _ m => (nomatch m), fun _ m => (nomatch m), fun _ => e, fun _ m => (nomatch m), fun ⟨_, m, _⟩ => nomatch m⟩
  · exact e₁ f s ▸ proper_bind (found' f s h) fun o m => proper_elim (fun _ => trivial) fun g u => e₂ f s g h (m g u ▸ n)
end Rime.Estimates.Repair.Whole
