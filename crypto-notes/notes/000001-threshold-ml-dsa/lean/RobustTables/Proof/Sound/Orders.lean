import RobustTables.Proof.Sound.Small

/-! # Progress: what each order does -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal bits Valid)
namespace Firm
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {u u' u'' : Both' Z} {α : Type}

/-! ## Frames -/
theorem Quiet.refl (u : Both' Z) : Quiet g Z u u := 
  ⟨rfl, rfl, ⟨_, rfl, fun _ _ h => h⟩, rfl, rfl, fun _ h => h, id⟩
theorem Quiet.trans (h : Quiet g Z u u') (h' : Quiet g Z u' u'') : Quiet g Z u u'' := by
  obtain ⟨T, e, t⟩ := h.vault; obtain ⟨T', e', t'⟩ := h'.vault
  exact ⟨h'.front.trans h.front, h'.held.trans h.held, ⟨T', by rw [e', e], fun x y k => t' x y (by rw [e]; exact t x y k)⟩, h'.fixed.trans h.fixed,
    h'.roots.trans h.roots, fun z k => h'.asked z (h.asked z k), fun k => h'.holds (h.holds k)⟩
theorem Beside.refl (l : Listing p) (u : Both' Z) : Beside Z l u u := 
  ⟨rfl, ⟨_, rfl, fun _ _ h => h⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ h => h, fun _ _ _ => rfl⟩
theorem Beside.trans {l : Listing p} (h : Beside Z l u u') (h' : Beside Z l u' u'') : Beside Z l u u'' := by
  obtain ⟨T, e, t⟩ := h.vault; obtain ⟨T', e', t'⟩ := h'.vault
  exact ⟨h'.front.trans h.front, ⟨T', by rw [e', e], fun x y k => t' x y (by rw [e]; exact t x y k)⟩, h'.fixed.trans h.fixed, h'.roots.trans h.roots,
    h'.named.trans h.named, h'.key.trans h.key, h'.made.trans h.made, h'.committed.trans h.committed, h'.tries.trans h.tries, h'.took.trans h.took,
    fun j y k m => h'.free j y k (h.free j y k m), fun j n k => (h'.answered j n k).trans (h.answered j n k)⟩
theorem Quiet.beside (h : Quiet g Z u u') (l : Listing p) : Beside Z l u u' := by
  have e := h.held
  exact ⟨h.front, h.vault, h.fixed, h.roots, by rw [e], by rw [e], by rw [e], by rw [e], by rw [e], by rw [e], fun _ _ _ m => by rwa [e], fun _ _ _ => by rw [e]⟩
theorem Quiet.told (h : Quiet g Z u u') : Told g Z u u' := 
  ⟨u.2.1.told, fun _ => subset_rfl, h⟩
theorem Told.trans (h : Told g Z u u') (h' : Told g Z u' u'') : Told g Z u u'' := by
  obtain ⟨t, m, q⟩ := h; obtain ⟨t', m', q'⟩ := h'
  have e : u'.2.1 = { u.2.1 with told := t } := q.front
  obtain ⟨T, v, s⟩ := q.vault; obtain ⟨T', v', s'⟩ := q'.vault
  refine ⟨t', fun j => (m j).trans (by have := m' j; rwa [e] at this), q'.front.trans (by rw [e]), q'.held.trans q.held,
    ⟨T', v'.trans (by dsimp only at v ⊢; rw [v]), fun x y k => s' x y (by dsimp only at v ⊢; rw [v]; exact s x y k)⟩, q'.fixed.trans q.fixed,
    q'.roots.trans q.roots, fun z k => q'.asked z (q.asked z k), fun k => q'.holds (q.holds k)⟩
theorem Apart.refl (b : Name) (u : Both' Z) : Apart Z b u u := 
  ⟨fun _ _ h => h, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, fun _ _ => rfl⟩
theorem Apart.trans {b : Name} (h : Apart Z b u u') (h' : Apart Z b u' u'') : Apart Z b u u'' := 
  ⟨fun c k f => h'.fresh c k (h.fresh c k f), fun j y k => (h'.mark j y k).trans (h.mark j y k),
    fun j a k => (h'.took j a k).trans (h.took j a k), h'.answered.trans h.answered, fun c k => (h'.roots c k).trans (h.roots c k)⟩
theorem Told.apart (h : Told g Z u u') (b : Name) : Apart Z b u u' := by
  obtain ⟨t, -, q⟩ := h
  have e : u'.2.1 = { u.2.1 with told := t } := q.front
  have e' : u'.2.2.1 = u.2.2.1 := q.held
  refine ⟨fun c _ f => ⟨fun j => by rw [e]; exact f.stage j, by rw [e]; exact f.spoiled, by rw [e]; exact f.chosen, by rw [e']; exact f.made,
    by rw [e]; exact f.summed, by rw [e']; exact f.committed⟩, fun _ _ _ => by rw [e'], fun _ _ _ => by rw [e'], by rw [e'], fun _ _ => by rw [q.roots]⟩
/-- The true values do not read the shifts. -/
theorem values_shifts (V : Vault p) (T) : (values key { V with shifts := T } : Values X.R) = values key V := rfl
theorem Beside.values {l : Listing p} (h : Beside Z l u u') : (values key u'.2.2.2 : Values X.R) = values key u.2.2.2 := by obtain ⟨T, e, -⟩ := h.vault; rw [e]; rfl
theorem Beside.setting {l : Listing p} (h : Beside Z l u u') (c : List Chal) : u'.2.2.1.desk.setting c = u.2.2.1.desk.setting c := by simp only [Desk.setting, Desk.at', h.named, h.key]

/-! ## The cheaters -/
/-- One call of the cheaters. -/
theorem peep_quiet {N : X.Net Z.σ} {x} {T T' : X.Asked} {s s' : X.State} {r} (h : Plays C C' Q key g (peep N.fixed x T) s (r, T') s') :
    Quiet g Z ({ N with asked := T }, s) ({ N with asked := T' }, s') := by
  have still {β : Type} {A : X.Player β} {r : β} (k : ∀ a t, Plays C C' Q key g A s a t → t = s) (h : Plays C C' Q key g ((·, T) <$> A) s (r, T') s') :
      Quiet g Z ({ N with asked := T }, s) ({ N with asked := T' }, s') := by
    obtain ⟨a, h, e⟩ := path_map.1 h
    rw [k a _ h, (Prod.mk.inj e).2]; exact Quiet.refl _
  have guard {β : Type} {A : X.Player β} {c : Prop} {_ : Decidable c} {b : β} (k : ∀ a t, Plays C C' Q key g A s a t → t = s) :
      ∀ a t, Plays C C' Q key g (if c then A else pure b) s a t → t = s := fun a t h => by
    rcases path_ite.1 h with ⟨-, h⟩ | ⟨-, h⟩
    exacts [k a t h, h.2]
  rcases x with z | x
  · exact still (fun _ _ h => (plays_hash.1 h).2) h
  cases x with
  | early z =>
    obtain ⟨a, h, e⟩ := path_map.1 h
    obtain ⟨rfl, rfl⟩ := plays_ask.1 h
    cases e
    refine ⟨rfl, rfl, ⟨_, rfl, fun _ _ => id⟩, rfl, rfl, fun y (k : T y ≠ none) => ?_, fun (k : g.Holds T) y b e => ?_⟩
    · show update T z (some (g.early z)) y ≠ none
      by_cases c : y = z
      · subst c; rw [update_self]; nofun
      · rwa [update_of_ne c]
    · replace e : update T z (some (g.early z)) y = some b := e
      by_cases c : y = z
      · subst c; rw [update_self] at e; exact (Option.some.inj e).symm
      · rw [update_of_ne c] at e; exact k y b e
  | keys a => exact still (guard fun _ _ => plays_keys) h
  | shown y => exact still (fun _ _ => plays_shown) h
  | hash z => exact still (fun _ _ h => (plays_stream h).2) h
  | late z =>
    cases z with
    | tag v i j k => exact still (guard fun _ _ h => (plays_asked h).2) h
    | weights d => exact still (guard fun _ _ h => (plays_asked h).2) h
    | lanes v i t => exact still (fun _ _ h => (plays_asked h).2) h
    | known l => exact still (fun _ _ h => (plays_asked h).2) h
  | masks d => exact still (fun _ _ => plays_masks) h
  | pads l e => exact still (fun _ _ h => (plays_pads h).1) h
  | probe v i j k => exact still (fun _ _ => plays_probe) h
  | plus κ l i =>
    obtain ⟨a, h, e⟩ := path_map.1 h
    obtain ⟨e₁, e₂, e₃, -⟩ := plays_plus h
    rw [(Prod.mk.inj e).2]
    exact ⟨e₁, e₂, e₃, rfl, rfl, fun _ => id, id⟩
theorem tell_quiet {w : X.Word} {N : X.Net Z.σ} {s s' : X.State} {r} (h : Plays C C' Q key g (tell Z w N) s r s') : Quiet g Z (N, s) (r.2, s') := by
  obtain ⟨a, h', rfl⟩ := path_map.1 h
  have h'' := path_serve.1 h'
  have k := (Path.keeps (I := fun _ => True) (L := fun w w' : X.Asked × X.State => Quiet g Z ({ N with asked := w.1 }, w.2) ({ N with asked := w'.1 }, w'.2))
    (fun _ => Quiet.refl _) (fun _ _ _ => Quiet.trans) (fun _ _ _ _ h _ => ⟨trivial, peep_quiet h⟩) h'' trivial).2
  exact ⟨k.front, k.held, k.vault, rfl, rfl, k.asked, k.holds⟩

/-! ## Orders -/
theorem runs_order {x : X.Order} {r} : Runs C C' Q key g Z (order x) u r u' ↔ Does C C' Q key g Z (.inl (.inr x)) u r u' := path_call
theorem runs_plain {A : X.Office α} {a} : Runs' C C' Q key g Z (plain A) u a u' ↔ Runs C C' Q key g Z A u a u' := by
  refine path_via.trans (iff_of_eq (congrArg (Path · A u a u') ?_))
  funext y s r t
  exact propext path_call
theorem runs_works {A : X.Work α} {a} : Runs' C C' Q key g Z (works A).run u a u' ↔ Runs C C' Q key g Z A.run u a u' := runs_plain
theorem runs_hashed {z : Bytes} {r} (h : Runs C C' Q key g Z (hashed z) u r u') : u' = u ∧ r = g.hash z := by
  obtain ⟨a, h, e⟩ := path_map.1 (path_call.1 h).1
  obtain ⟨rfl, e'⟩ := plays_hash.1 h
  exact ⟨Prod.ext (Prod.mk.inj e).2 e', (Prod.mk.inj e).1⟩
theorem runs_early {z : X.Early} {r} (h : Runs C C' Q key g Z (order (.early z)) u r u') :
    u' = u ∧ r = g.early z ∧ ∀ z' y', u.1.asked z' = some y' → ¬ Clash C z r z' y' := by
  obtain ⟨h, k⟩ := runs_order.1 h
  obtain ⟨a, h, e⟩ := path_map.1 h
  obtain ⟨rfl, e'⟩ := plays_ask.1 h
  exact ⟨Prod.ext (Prod.mk.inj e).2 e', (Prod.mk.inj e).1, k⟩
theorem runs_late {z : X.Late} {r} (h : Runs C C' Q key g Z (order (.late z)) u r u') :
    u' = u ∧ r = g.late z ∧ Good C C' key g Z (.inl (.inr (.late z))) u r := by
  obtain ⟨h, k⟩ := runs_order.1 h
  obtain ⟨a, h, e⟩ := path_map.1 h
  obtain ⟨rfl, e'⟩ := plays_asked h
  exact ⟨Prod.ext (Prod.mk.inj e).2 e', (Prod.mk.inj e).1, k⟩
theorem runs_hash {z : Wire.Hash X.R} {r} (h : Runs C C' Q key g Z (order (.hash z)) u r u') : u' = u ∧ r = g.stream z := by
  obtain ⟨a, h, e⟩ := path_map.1 (runs_order.1 h).1
  obtain ⟨rfl, e'⟩ := plays_stream h
  exact ⟨Prod.ext (Prod.mk.inj e).2 e', (Prod.mk.inj e).1⟩
theorem runs_plus {κ l i r} (k : u.2.2.1.desk.book.key ≠ none) (h : Runs C C' Q key g Z (order (.plus κ l i)) u r u') :
    Quiet g Z u u' ∧ u'.2.2.2.shifts (κ, l, i) = some r := by
  obtain ⟨a, h, e⟩ := path_map.1 (runs_order.1 h).1
  obtain ⟨e₁, e₂, e₃, e₄⟩ := plays_plus h
  have n : u'.1 = u.1 := (Prod.mk.inj e).2
  exact ⟨⟨e₁, e₂, e₃, by rw [n], by rw [n], fun _ => by rw [n]; exact id, by rw [n]; exact id⟩, (e₄ k).trans (congrArg some (Prod.mk.inj e).1.symm)⟩
/-- A round: the honest parties answer in turn, and then the cheaters act. -/
theorem runs_round {S : Finset p.Party} {r : X.Round} (hr : ∀ b, r ≠ .lock b) {a} (h : Runs C C' Q key g Z (order (.round S r)) u a u') :
    ∃ b s, Plays C C' Q key g (each p.N fun j => if j ∈ S \ C then r.honest j else pure none) u.2 b s ∧ (∀ j ∉ C, a j = b j) ∧ Quiet g Z (u.1, s) u' := by
  obtain ⟨b, s, h1, h⟩ := path_bind.1 (runs_order.1 h).1
  obtain ⟨⟨c, N⟩, s', h2, e, e'⟩ := path_bind.1 h
  have q := tell_quiet h2
  have n : u'.1 = N := by
    refine (Prod.mk.inj e).2.trans ?_
    cases r <;> first | rfl | exact (hr _ rfl).elim
  refine ⟨b, s, h1, fun j hj => ?_, ?_⟩
  · rw [show a = _ from (Prod.mk.inj e).1]; exact if_neg hj
  · rw [show u' = (N, s') from Prod.ext n e']; exact q
theorem runs_lock {S : Finset p.Party} {n : Name} {a} (h : Runs C C' Q key g Z (order (.round S (.lock n))) u a u') :
    ∃ b s N, Plays C C' Q key g (each p.N fun j => if j ∈ S \ C then (Round.lock n).honest j else pure none) u.2 b s ∧ (∀ j ∉ C, a j = b j) ∧
      Quiet g Z (u.1, s) (N, u'.2) ∧ u'.1 = { N with roots := update N.roots n (a, N.asked) } := by
  obtain ⟨b, s, h1, h⟩ := path_bind.1 (runs_order.1 h).1
  obtain ⟨⟨c, N⟩, s', h2, e, e'⟩ := path_bind.1 h
  have q := tell_quiet h2
  have ea : a = _ := (Prod.mk.inj e).1
  refine ⟨b, s, N, h1, fun j hj => ?_, ?_, ?_⟩
  · rw [ea]; exact if_neg hj
  · rw [e']; exact q
  · rw [ea]; exact (Prod.mk.inj e).2
/-- The honest answers of a round, with a property of the state and the parties that have answered. -/
theorem plays_round {β : Type} {S : Finset p.Party} {f : p.Party → X.Player (Option β)} {I : Finset p.Party → X.State → Prop} {P : p.Party → Option β → Prop}
    (step : ∀ D j s a t, D ⊆ S → j ∈ S → j ∉ D → I D s → Plays C C' Q key g (f j) s a t → I (insert j D) t ∧ P j a) {s t : X.State} {b}
    (h : Plays C C' Q key g (each p.N fun j => if j ∈ S then f j else pure none) s b t) (i : I ∅ s) : I S t ∧ ∀ j ∈ S, P j (b j) := by
  have k := path_each (I := fun n s => I {j ∈ S | j.val < n} s) (P := fun j a => j ∈ S → P j a) (fun j s a t i h => ?_) h (by simpa using i)
  · exact ⟨by simpa [filter_true_of_mem fun (j : p.Party) _ => j.2] using k.1, k.2⟩
  rcases path_ite.1 h with ⟨m, h⟩ | ⟨m, -, rfl⟩
  · have e : ({l ∈ S | l.val < j.val + 1} : Finset p.Party) = insert j {l ∈ S | l.val < j.val} := by
      ext l; simp only [mem_filter, mem_insert, Nat.lt_succ_iff_lt_or_eq, Fin.val_inj]
      exact ⟨fun ⟨a, b⟩ => b.elim (fun b => .inr ⟨a, b⟩) .inl, fun b => b.elim (fun b => ⟨b ▸ m, .inr b⟩) fun b => ⟨b.1, .inl b.2⟩⟩
    have := step _ j s a t (filter_subset _ _) m (by simp) i h
    exact ⟨e ▸ this.1, fun _ => this.2⟩
  · have e : ({l ∈ S | l.val < j.val + 1} : Finset p.Party) = {l ∈ S | l.val < j.val} := by
      ext l; simp only [mem_filter, Nat.lt_succ_iff_lt_or_eq, Fin.val_inj]
      exact ⟨fun ⟨a, b⟩ => b.elim (fun b => ⟨a, b⟩) fun b => (m (b ▸ a)).elim, fun b => ⟨b.1, .inl b.2⟩⟩
    exact ⟨e ▸ i, fun c => (m c).elim⟩
theorem runs_notice {S : Finset p.Party} {x : X.Notice} {a} (h : Runs C C' Q key g Z (order (.notice S x)) u a u') :
    ∃ s, Plays C C' Q key g ((S \ C).toList.forM fun j => x.honest j) u.2 () s ∧ Quiet g Z (u.1, s) u' := by
  obtain ⟨b, s, h1, h⟩ := path_bind.1 (runs_order.1 h).1
  exact ⟨s, h1, tell_quiet h⟩
/-- The honest parties take a notice in turn. -/
theorem plays_notice {S : Finset p.Party} {f : p.Party → X.Player Unit} {I : Finset p.Party → X.State → Prop}
    (step : ∀ D j s t, D ⊆ S → j ∈ S → j ∉ D → I D s → Plays C C' Q key g (f j) s () t → I (insert j D) t) {s t : X.State}
    (h : Plays C C' Q key g (S.toList.forM f) s () t) (i : I ∅ s) : I S t := by
  have k := path_forM (I := fun l s => l.Nodup ∧ l.toFinset ⊆ S ∧ I (S \ l.toFinset) s) (fun j l s t ⟨n, m, i⟩ h => ?_) h
    ⟨S.nodup_toList, by simp, by simpa using i⟩
  · simpa using k.2.2
  have hj : j ∈ S := m (by simp)
  have e : S \ l.toFinset = insert j (S \ (j :: l).toFinset) := by
    have := (List.nodup_cons.1 n).1
    ext x; by_cases c : x = j <;> simp [c, hj, this]
  exact ⟨(List.nodup_cons.1 n).2, fun x hx => m (by simp [List.mem_toFinset.1 hx]), e ▸ step _ j s t sdiff_subset hj (by simp) i h⟩
theorem runs_account {S : Finset p.Party} {c : p.Party → X.Fore ⊕ X.Aft} {r : p.Party → Option Prop} (h : Runs C C' Q key g Z (order (.account S c)) u r u') :
    Quiet g Z u u' ∧ Good C C' key g Z (.inl (.inr (.account S c))) u r ∧
      ∀ j ∈ S, (j ∉ C → True' C' key g u.2 j (c j) → Sent' u.2 j (c j) → r j = some True) ∧ ∀ t ∈ r j, t → True' C' key g u.2 j (c j) := by
  obtain ⟨h, k⟩ := runs_order.1 h
  obtain ⟨b, s₀, h0, h⟩ := path_bind.1 h
  obtain ⟨⟨w, N⟩, s, h1, h⟩ := path_bind.1 h
  obtain ⟨a, h2, e⟩ := path_map.1 h
  obtain ⟨rfl, hB⟩ := path_each_still (P := fun j (a : Option Prop) => j ∈ S \ C →
      (True' C' key g u.2 j (c j) → Sent' u.2 j (c j) → a = some True) ∧ ∀ t ∈ a, t → True' C' key g u.2 j (c j)) (fun j a t h => by
    rcases path_ite.1 h with ⟨-, h₁⟩ | ⟨m, rfl, rfl⟩
    · obtain ⟨b, h₂, rfl⟩ := path_map.1 h₁
      obtain ⟨e, hb⟩ := plays_judge h₂
      refine ⟨e, fun _ => ⟨fun x y => if_pos (hb.2 ⟨x, .inr y⟩), fun t ht _ => (hb.1 (by_contra fun n => ?_)).1⟩⟩
      rw [if_neg n] at ht; cases ht
    · exact ⟨rfl, fun hj => (m hj).elim⟩) h0
  have q := tell_quiet h1
  obtain ⟨T, hv, -⟩ := q.vault
  have es : s = (u.2.1, u.2.2.1, { u.2.2.2 with shifts := T }) := Prod.ext q.front (Prod.ext q.held hv)
  have tr (j) : True' C' key g s j (c j) ↔ True' C' key g u.2 j (c j) := by rw [es]; rcases c j with (_ | _) | (_ | _) <;> rfl
  obtain ⟨e', hP⟩ := path_each_still (P := fun j (a : Option Prop) => (j ∈ S ∩ C → ∀ t ∈ a, t → True' C' key g s j (c j)) ∧ (j ∉ S ∩ C → a = b j))
    (fun j a t h => by
      rcases path_ite.1 h with ⟨m, h₁⟩ | ⟨m, rfl, rfl⟩
      · cases e : w j with
        | none => rw [e] at h₁; obtain ⟨rfl, rfl⟩ := h₁; exact ⟨rfl, fun _ => nofun, fun n => (n m).elim⟩
        | some v =>
          rw [e] at h₁
          rcases path_ite.1 h₁ with ⟨-, h₂⟩ | ⟨-, rfl, rfl⟩
          · obtain ⟨x, h₃, rfl⟩ := path_map.1 h₂
            obtain ⟨e, hx⟩ := plays_judge h₃
            exact ⟨e, fun _ t ht y => by cases ht; exact (hx.1 y).1, fun n => (n m).elim⟩
          · exact ⟨rfl, fun _ t ht y => by cases ht; exact y.elim, fun n => (n m).elim⟩
      · exact ⟨rfl, fun n => (m n).elim, fun _ => rfl⟩) h2
  refine ⟨by rw [show u' = (N, s) from Prod.ext (Prod.mk.inj e).2 e']; exact q, k, fun j hj => ?_⟩
  rw [show r = a from (Prod.mk.inj e).1]
  by_cases m : j ∈ C
  · exact ⟨fun n => (n m).elim, fun t ht y => (tr j).1 ((hP j).1 (mem_inter.2 ⟨hj, m⟩) t ht y)⟩
  · rw [(hP j).2 fun n => m (mem_inter.1 n).2]
    exact ⟨fun _ => (hB j (mem_sdiff.2 ⟨hj, m⟩)).1, (hB j (mem_sdiff.2 ⟨hj, m⟩)).2⟩
theorem runs_settle {b : Name} {K} {r : Option (p.Party × Bool)} (h : Runs C C' Q key g Z (order (.settle b K)) u r u') :
    (r = none ∧ Quiet g Z u u') ∨ ∃ y, r = some y ∧ y.1 ∈ X.crew b ∩ C ∧ Quiet g Z (u.1, u.2.1.note ∅ (.spoil b), u.2.2) u' := by
  obtain ⟨⟨a, N⟩, s, h1, h⟩ := path_bind.1 (runs_order.1 h).1
  have q := tell_quiet h1
  rcases path_ite.1 h with ⟨⟨y, hy, m⟩, h⟩ | ⟨-, e, e'⟩
  · obtain ⟨_, t, h2, e, e'⟩ := path_bind.1 h
    have et : t = (s.1.note ∅ (.spoil b), s.2) := (Prod.mk.inj (mem_fixed_pure.1 (plays_play.1 h2))).2
    refine .inr ⟨y, (Prod.mk.inj e).1.trans hy, m, ?_⟩
    rw [show u' = (N, t) from Prod.ext (Prod.mk.inj e).2 e', et]
    exact ⟨congrArg (Front.note · ∅ (.spoil b)) q.front, q.held, q.vault, q.fixed, q.roots, q.asked, q.holds⟩
  · exact .inl ⟨(Prod.mk.inj e).1, by rw [show u' = (N, s) from Prod.ext (Prod.mk.inj e).2 e']; exact q⟩

end Firm
end RobustTables
