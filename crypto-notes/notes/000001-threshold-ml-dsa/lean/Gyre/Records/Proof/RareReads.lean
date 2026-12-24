import Gyre.Records.Proof.RareLogic
/-! # Reads of the oracle in game 4 -/
noncomputable section
namespace Gyre.Records.Rare
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay closed_calls calls_bind0 calls_bindL calls_each0 calls_elim)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type} {X : Ctx p π} {n : ℕ}

/-- The code leaves the shadow as it is. -/
def Calm (X : Ctx p π) (c : Sim p π α) : Prop := ∀ u, X.Inv u → ∀ r ∈ (den c u).support,
  X.Inv r.2 ∧ r.2.1.shadow = u.1.shadow ∧ r.2.1.clash = u.1.clash
theorem Calm.pure (a : α) : Calm X (pure a) := fun u i r hr => by
  rw [den_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨i, rfl, rfl⟩
theorem Calm.bind {c : Sim p π α} {f : α → Sim p π β} (h : Calm X c) (hf : ∀ a, Calm X (f a)) : Calm X (c >>= f) := fun u i r hr => by
  rw [den_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨w, hw, hr⟩ := hr
  obtain ⟨a, b, c⟩ := h u i w hw; obtain ⟨a', b', c'⟩ := hf _ _ a r hr
  exact ⟨a', b'.trans b, c'.trans c⟩
theorem Calm.each {m : ℕ} {f : Fin m → Sim p π α} (h : ∀ i, Calm X (f i)) : Calm X (each m f) := by
  induction m with
  | zero => exact .pure _
  | succ m ih => exact (h 0).bind fun _ => (ih fun _ => h _).bind fun _ => .pure _
theorem Calm.stream (k sid i l) (f : Long → α) : Calm X (f <$> table (.stream k sid i l)) := by
  rw [← bind_pure_comp]
  refine Calm.bind (fun u j r hr => ?_) fun _ => .pure _
  rw [den_table, PMF.mem_support_map_iff] at hr
  obtain ⟨w, hw, rfl⟩ := hr
  exact ⟨Good.table_inv (Set.empty_subset _) j hw, rfl, rfl⟩
namespace Good
theorem entry {sid : Batch p π} {i w} (h : (sid, i, w) ∈ X.U) : Good X (entry sid i w) n := still fun u j r hr => by
  rw [Records.entry, den_get] at hr
  split at hr
  · rw [den_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨j, rfl, rfl, trivial, id⟩
  rename_i new
  rw [den_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨v, hv, hr⟩ := hr
  obtain ⟨a, b, c⟩ := Calm.each (X := X) (fun l => by split; exacts [.stream _ _ _ _ _, .pure _]) u j v hv
  rw [den_bind, den_modify, PMF.pure_bind, den_pure, PMF.mem_support_pure_iff] at hr
  subst hr
  refine ⟨⟨a.state, a.logged, a.priv, fun e he => ?_, ?_, a.loose⟩, by simp only [len, b], c, trivial, ?_⟩
  · exact (List.mem_append.1 he).elim (a.keys e) fun he => by rw [List.mem_singleton.1 he]; exact h
  · simp only [List.map_append, List.map_singleton]
    refine List.Nodup.append a.nodup (List.nodup_singleton _) fun d hd hd' => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
    rw [b] at he
    cases f : u.1.shadow.entries.find? fun e => e.sid = sid ∧ e.i = i ∧ e.wires = w with
    | some e => exact new e f
    | none => exact List.find?_eq_none.1 f e he (by simpa [Entry.key] using hd')
  · simp only [Met, b]
    refine Or.imp id ?_
    rintro ⟨e, he, l, hl, y, hy, e', k, hk⟩
    rcases List.mem_append.1 he with he | he
    · exact ⟨e, he, l, hl, y, hy, e', k, hk⟩
    · rw [List.mem_singleton.1 he] at hy e' hk
      have hy : w l = some y := hy
      simp only [hl, if_false, hy, Option.bind_some, Option.map_eq_none_iff, List.find?_eq_none] at e'
      exact absurd (by simp) (e' _ hk)
end Good
/-- Code that may fail and hashes no key. -/
structure Still (X : Ctx p π) (c : OptionT (Sim p π) α) : Prop where
  run : Good X c.run 0
namespace Still
theorem pure (a : α) : Still X (Pure.pure a) := ⟨Good.pure ..⟩
theorem fail : Still X (failure : OptionT (Sim p π) α) := ⟨Good.pure ..⟩
theorem bind {c : OptionT (Sim p π) α} {f : α → OptionT (Sim p π) β} (h : Still X c) (hf : ∀ x, Still X (f x)) :
    Still X (c >>= f) := ⟨by
  rw [OptionT.run_bind]; exact Good.bind0 h.run fun x => by cases x; exact Good.pure ..; exact (hf _).run⟩
theorem map {c : OptionT (Sim p π) α} {f : α → β} (h : Still X c) : Still X (f <$> c) := by
  rw [← bind_pure_comp]; exact h.bind fun _ => pure _
theorem each {m : ℕ} {f : Fin m → OptionT (Sim p π) α} (h : ∀ i, Still X (f i)) : Still X (Common.each m f) := by
  induction m with
  | zero => exact pure _
  | succ m ih => exact bind (h 0) fun _ => bind (ih fun _ => h _) fun _ => pure _
theorem lift {c : Sim p π α} (h : Good X c 0) : Still X (OptionT.lift c) := ⟨Good.bind0 h fun _ => Good.pure ..⟩
theorem get : Still X (OptionT.lift (MonadState.get : Sim p π _)) :=
  lift (by rw [← bind_pure (MonadState.get : Sim p π _)]; exact .get fun _ _ => .pure ..)
theorem view {sid : Batch p π} {V : Script p π} (h : V.dealt sid ⊆ X.U) : Still X (view sid V) := by
  refine bind (each fun i => ?_) fun _ => pure _
  cases e : V.heads i with
  | none => exact pure _
  | some k =>
    simp only [Option.elim]; split
    · exact map (lift (.entry (h ⟨i, k, e, rfl⟩)))
    · refine bind get fun _ => ?_
      split; exacts [pure _, fail]
theorem name {a : Label p π} (h : a.dealt ⊆ X.U) : Still X (name a) := by
  induction a with
  | born => exact map (view h)
  | moved old R r M V ih =>
    unfold Records.name; split; · exact fail
    rename_i c
    simp only [Label.dealt, if_neg c, Set.union_subset_iff] at h
    exact bind (ih h.1) fun _ => map (view h.2)
theorem task {a : Job p π} (h : a.dealt ⊆ X.U) : Still X (task a) := by
  cases a; exacts [map (pure _), map (map (name h)), map (map (name h))]
theorem batch {a : Batch p π} (h : a.1.dealt ⊆ X.U) : Still X (batch a) := map (task h)
theorem halfOf {sid : Batch p π} {V : Script p π} (h : V.dealt sid ⊆ X.U) (i l) : Still X (halfOf sid V i l) := by
  refine bind get fun _ => ?_
  split; swap; · exact fail
  rename_i k e
  split
  · refine bind (lift (.entry (h ⟨i, k, e, rfl⟩))) fun _ => ?_
    split; exacts [lift (.table0 (Set.empty_subset _) rfl), fail]
  · split; swap; · exact fail
    split; exacts [lift (.hidden _ (by simp)), fail]
end Still
namespace Good
theorem idealG (y) : Good X (idealG y) n := map (ideal _)
theorem keyed (h : Prop) {x : In p π} {k sid i l f} (hx : x.dealt = ∅) (e : ∀ k' a j m, x = .kappa k' a j m → a = sid ∧ j = i) :
    Good X (keyed h x k sid i l f) (isK (.inr x)).toNat := get fun s hs => by
  split
  · rename_i y
    refine map (hidden _ (fun k' a j m c => ?_) (hx ▸ Set.empty_subset _))
    obtain ⟨rfl, rfl⟩ := e _ _ _ _ c
    refine X.dealt _ _ ?_
    have := (Option.filter_eq_some_iff.1 y).1
    rw [Shadow.dealer, hs, Option.bind_eq_some_iff] at this
    obtain ⟨m, h1, h2⟩ := this
    obtain ⟨y, h2, -⟩ := Option.map_eq_some_iff.1 h2
    rw [State.dealer, h1, Option.bind_some, h2]; rfl
  · exact table (hx ▸ Set.empty_subset _)
variable (z : Seeds p.N π) (width : Batch p π → Script p π → ℕ) (ω : Coins p) (gifts : ℕ → Party p → Vec 5 Fq)
theorem block (width a b sid V G v i l w) : Good X (block width a b sid V G v i l w) n :=
  each fun _ => by split; exacts [map (ideal _), pure ..]
theorem pairPad {width k sid V G v i l} (hx : (In.pad k sid V G v i l).dealt ⊆ X.U) : Good X (pairPad width k sid V G v i l) n := by
  have a := Set.union_subset_iff.1 hx
  refine bind0 (Still.run (.bind (.batch a.1) fun _ => .bind (.view a.2) fun _ => .pure _)) fun _ => ?_
  split; exacts [bind0 (hidden _ (by simp) hx) fun _ => block .., hidden _ (by simp) hx]
theorem read (h : Prop) {x : In p π} (hx : x.dealt ⊆ X.U) : Good X (read z width h x) (isK (.inr x)).toNat := by
  cases x <;> simp only [Records.read]
  case mask | give => split; exacts [hidden _ (by simp), table hx]
  case pad =>
    have a := Set.union_subset_iff.1 hx
    split; · exact table hx
    split; swap
    · refine get fun _ _ => ?_
      split; swap; · exact table hx
      refine bind0 (hidden _ (by simp)) fun _ => bind0 (hidden _ (by simp)) fun _ => ?_
      split; exacts [pairPad hx, table hx]
    refine bind0 (Still.run (.bind (.batch a.1) fun _ => .bind (.view a.2) fun _ => .bind (.halfOf a.2 ..) fun _ =>
      .bind (.halfOf a.2 ..) fun _ => ?_)) fun _ => ?_
    · split; exacts [.pure _, .fail]
    · split; exacts [bind0 (table hx) fun _ => block .., table hx]
  case tag =>
    refine get fun _ _ => ?_
    split; swap; · exact table hx
    refine bind0 (hidden _ (by simp)) fun _ => ?_
    split; exacts [hidden _ (by simp), table hx]
  case deal =>
    have a := Set.union_subset_iff.1 hx
    refine bind0 (Still.batch a.1).run fun _ => ?_
    split; swap; · exact table hx
    split
    · exact bind0 (entry (a.2 rfl)) fun _ => idealG _
    · refine get fun _ _ => ?_
      split; exacts [idealG _, table hx]
  case coin =>
    have a := Set.union_subset_iff.1 hx
    refine bind0 (Still.run (.bind (.batch a.1) fun _ => .bind (.view a.2) fun _ => .pure _)) fun _ => ?_
    split; exacts [idealG _, table hx]
  all_goals exact keyed _ rfl (by simp +contextual)
theorem trueRead {x : In p π} (hx : x.dealt ⊆ X.U) : Good X (trueRead z width ω gifts x) (isK (.inr x)).toNat := by
  cases x <;> simp only [Records.trueRead]
  case give => exact map (read z _ _ hx)
  case stream => refine get fun _ _ => ?_; split; exacts [map (hidden _ (by simp)), table hx]
  case pad =>
    split; exacts [read z _ _ hx, pairPad hx]
  all_goals exact read z _ _ hx
theorem closed (c : Prog Empty Nil α) : Good X (StateT.lift (closed c)) n := by
  induction c with
  | ret a => exact pure ..
  | draw l k ih => exact draw ih
  | ask x => exact x.elim
theorem service_closed {Q : Type} {R : Q → Type} (x : Service p.N π) (b) :
    Records.service (Q := Q) (R := R) p.C True True z x b = Keyed.closed (Records.service p.C True True z x b) := by
  cases x <;> simp only [Records.service, serveWith]
  case decaps a c => cases uniformKey True z a c <;> rfl
  all_goals (repeat' split) <;> first | rfl | (simp only [Keyed.closed_self]; simp [Keyed.closed])
theorem service (x : Service p.N π) :
    Good X (fun s => (fun y => (y.1, { s with book := y.2 })) <$> service p.C True True z x s.book) 0 := by
  have e : (fun s => (fun y => (y.1, { s with book := y.2 })) <$> Records.service p.C True True z x s.book : Sim p π x.Reply) = (do
      let s ← MonadState.get
      let y ← StateT.lift (Keyed.closed (Records.service p.C True True z x s.book))
      modify fun s => { s with book := y.2 }
      Pure.pure y.1 : Sim p π x.Reply) := by
    funext s
    rw [service_closed]
    show _ = (Keyed.closed _ >>= fun y => Pure.pure (y, s)) >>= _
    rw [← bind_pure_comp, bind_assoc]; rfl
  rw [e]; exact get fun _ _ => bind0 (closed _) fun _ => bind0 (book _) fun _ => pure ..
/-- The parties' code, under a reading function that is good. -/
theorem served {h : (x : Service p.N π ⊕ In p π) → Sim p π (Two Service.Reply In.Out x)}
    (hh : ∀ x, outside X.U x = false → Good X (h x) (isK x).toNat) {c : Code p π α} {P : α → Prop} (h0 : c.Calls (outside X.U) 0)
    (h1 : c.Calls isK n) (h2 : Leaves P c) : Good X (fun s => c.serve h s) n P := by
  induction c generalizing n with
  | ret a => exact pure' h2
  | draw l k ih => exact draw fun b => ih b (h0 b) (h1 b) (h2 b)
  | ask x k ih =>
    have o : outside X.U x = false := by simpa using h0.1
    exact ((hh x o).bind fun r _ => ih r (by simpa [o] using h0.2 r) (h1.2 r) (h2 r)).mono (by have := h1.1; omega)
theorem run {c : Code p π α} {P : α → Prop} (h0 : c.Calls (outside X.U) 0) (h1 : c.Calls isK n) (h2 : Leaves P c) :
    Good X (run z width c) n P := served (fun x o => by
      cases x with
      | inl x => exact service z x
      | inr x => exact read z _ True (by simpa [outside] using o)) h0 h1 h2
theorem trueRun {c : Code p π α} {P : α → Prop} (h0 : c.Calls (outside X.U) 0) (h1 : c.Calls isK n) (h2 : Leaves P c) :
    Good X (trueRun z width ω gifts c) n P := served (fun x o => by
      cases x with
      | inl x => exact service z x
      | inr x => exact trueRead z _ ω gifts (by simpa [outside] using o)) h0 h1 h2
end Good
end Gyre.Records.Rare
