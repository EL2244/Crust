import MoulinTables.Witness.Engine.When.Serve

/-! # Some end meets all tests, under each name -/
noncomputable section
namespace MoulinTables.Run.When
open Common Common.KeyOnly Finset Function Classical Wire Wire.Witness Wire.Clerk MoulinTables.Honest
open MoulinCores (Valid commitment)
open MoulinCores.Wire.Witness.Run (Joint)
open Run.Honest (filled After only_serve clerk_after steered_ideal)
variable {p : Profile} {R : Rings p} {C' S : Finset p.Party} {Q r : ℕ} {ε : ℝ} {H : Bytes → Out} {key : Key} {msg : Bytes} {n : Name}
  {g : (z : Wire.Table R) → z.Val} {V : Vault p} {terms : List (Vec 6 Fq)}

/-- The view names the kit `n` alone, and masks no position beyond its list. -/
def Good (n : Name) (v : View p) : Prop := (∀ x ∈ v.list.positions, x.kit = n) ∧ v.total ≤ v.list.positions.length
/-- What the steps on one list keep. -/
structure Inv (n : Name) (B : Book p) : Prop where
  free : ∀ j ∈ p.preparers, ∀ κ, B.mark j (.kit κ) = some .free → κ = n
  called : ∀ j, ∀ v ∈ B.called j, Good n v
  lists : ∀ j m o, B.lists j m = some o → Good n o.view ∧ o.chals.length = o.view.total
theorem Inv.marks {B : Book p} (h : Inv n B) (j f) (hf : j ∈ p.preparers → ∀ κ, f (.kit κ) = some .free → κ = n) : Inv n (B.setMarks j f) :=
  ⟨fun l hl κ e => by
    simp only [Book.setMarks] at e
    by_cases c : l = j
    · subst c; rw [update_self] at e; exact hf hl κ e
    · rw [update_of_ne c] at e; exact h.free l hl κ e, h.called, h.lists⟩
theorem Inv.leave {B : Book p} (h : Inv n B) (j m keep) (hk : ∀ κ, keep (.kit κ) → κ = n) : Inv n (B.leave j m keep) := by
  have a := h.marks j (fun y => if B.In j m y then some (if keep y then .free else .spent) else B.mark j y) fun hj κ e => by
    split_ifs at e with c d
    · exact hk κ d
    · cases e
    · exact h.free j hj κ e
  refine ⟨a.free, h.called, fun l m' o e => ?_⟩
  simp only [Book.leave] at e
  by_cases c : l = j
  · subst c; rw [update_self] at e
    by_cases d : m' = m
    · subst d; simp at e
    · rw [update_of_ne d] at e; exact h.lists _ _ _ e
  · rw [update_of_ne c] at e; exact h.lists _ _ _ e
theorem Inv.send {B : Book p} (h : Inv n B) (j m o) (a : Good n o.view) (b : o.chals.length = o.view.total) : Inv n (B.send j m o) := by
  refine ⟨h.free, fun l v hv => ?_, fun l m' o' e => ?_⟩
  · simp only [Book.send] at hv
    by_cases c : l = j
    · subst c; rw [update_self] at hv
      rcases hv with rfl | hv
      exacts [a, h.called _ _ hv]
    · rw [update_of_ne c] at hv; exact h.called _ _ hv
  · simp only [Book.send] at e
    by_cases c : l = j
    · subst c; rw [update_self] at e
      by_cases d : m' = m
      · subst d; rw [update_self] at e; cases e; exact ⟨a, b⟩
      · rw [update_of_ne d] at e; exact h.lists _ _ _ e
    · rw [update_of_ne c] at e; exact h.lists _ _ _ e
theorem Inv.note {B : Book p} (h : Inv n B) (m r) : Inv n (B.note m r) := ⟨h.free, h.called, h.lists⟩
theorem leaves_mono {X α : Type} {Y : X → Type} {P P' : α → Prop} {c : Prog X Y α} (h : Leaves P c) (i : ∀ a, P a → P' a) : Leaves P' c := by
  induction c with
  | ret a => exact i a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_len {X α β : Type} {Y : X → Type} (f : α → Prog X Y β) (l : List α) : Leaves (fun r => r.length = l.length) (l.mapM f) := by
  induction l with
  | nil => rw [List.mapM_nil]; exact rfl
  | cons a l ih => rw [List.mapM_cons]; exact (MoulinTables.Honest.leaves_bind _ _).2 (MoulinTables.Honest.leaves_all _ fun _ => (MoulinTables.Honest.leaves_bind _ _).2 (leaves_mono ih fun r hr => congrArg (· + 1) hr))
theorem len_filter {α : Type} (l : List (Option α)) (h : none ∉ l) : (l.filterMap id).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a with
    | none => simp at h
    | some a => simp only [List.mem_cons, reduceCtorEq, false_or] at h; exact congrArg (· + 1) (ih h)
theorem act_inv {C : Finset p.Party} (k : Public) {B : Book p} (h : Inv n B) {x : Call p} (hx : Late (.inr x)) : Leaves (fun r => Inv n r.2) (B.act C C' Q k x) := by
  cases x <;> first | exact hx.elim | simp only [Book.act]
  · exact fun _ => h
  · rename_i j l
    split_ifs with c d
    all_goals first | exact h | skip
    all_goals
      have a := (h.marks j (fun y => if y = .coin l.coin then some .spent else if y ∈ l.items then some (.listed l.coin) else B.mark j y) fun hj κ e => by
        split_ifs at e <;> first | (cases e; done) | contradiction | exact h.free j hj κ e).send j l.coin { view := { list := l } } ⟨fun x hx => h.free j (c.1 c.2.2.1) _ (c.2.2.2.2.2.2.2.1 _
          (List.mem_flatMap.2 ⟨x, hx, by simp⟩)), by simp [View.total]⟩ (by simp [View.total])
    · exact fun _ => ⟨a.free, a.called, a.lists⟩
    · exact a
  · rename_i j m toss reply more
    cases e : B.lists j m with
    | none => exact h
    | some o =>
      obtain ⟨go, len⟩ := h.lists _ _ _ e
      simp only [Option.elim_some]
      split_ifs with c
      all_goals first | exact h | skip
      all_goals
        refine (MoulinTables.Honest.leaves_bind _ _).2 (leaves_mono (leaves_len _ _) fun picks hp => ?_)
        by_cases d : none ∈ picks
        · rw [if_pos d]; exact h.leave _ _ _ fun _ x => x.elim
        · rw [if_neg d]
          have hl := len_filter picks d
          simp only [List.length_range'] at hp
          have a {t} := (h.marks j (fun y => if ∃ x ∈ (o.view.list.positions.drop o.chals.length).take more, y = .kit x.kit then some (.masked m) else B.mark j y) fun hj κ e => by
            split_ifs at e <;> first | (cases e; done) | contradiction | exact h.free j hj κ e).send j m ⟨⟨o.view.list, t, o.view.steps ++ [(reply, more)]⟩, o.chals ++ picks.filterMap id, o.chals.length⟩
              ⟨go.1, by have := c.2.1; simp only [View.total, List.map_append, List.sum_append] at len ⊢; simp; omega⟩
              (by simp only [View.total, List.map_append, List.sum_append, List.length_append] at len ⊢; rw [hl, hp, len]; simp)
          cases Book.records _ m with
          | none => exact a
          | some r =>
            simp only [Option.elim_some]
            split_ifs
            all_goals first | exact a | exact (MoulinTables.Honest.leaves_bind _ _).2 (MoulinTables.Honest.leaves_all _ fun _ => Inv.note a _ _)
  · rename_i m
    cases B.records m with
    | none => exact h
    | some r =>
      simp only [Option.elim_some]
      split
      · split_ifs
        · exact fun _ => ⟨h.free, h.called, h.lists⟩
        · exact h
      · exact h
  · rename_i j m i
    show Inv n _
    split
    · next o e =>
      split_ifs
      · refine h.leave _ _ _ fun κ ⟨_, x, hx, q⟩ => ?_
        rcases q with q | q
        · cases q
        · rw [Item.kit.inj q]; exact (h.lists _ _ _ e).1.1 x (List.mem_of_mem_drop hx)
      · exact h
    · exact h
theorem run_inv {α : Type} {A : Adversary p α} (hA : Only Late A) (s : Book p × Vault p) (i : Inv n s.1) :
    ∀ r ∈ (lawWith (idealHost H key ∅ C' Q) A s).support, Inv n r.2.1 :=
  inv_only (I := fun s : Book p × Vault p => Inv n s.1) (fun x s hx w r hr => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rcases x with x | x
    · simp only [parties, lawWith_map] at hy
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; exact w
    · simp only [parties, Book.step] at hy
      split at hy
      · exact lawWith_leaves (act_inv _ w hx) _ y hy
      · cases x <;> first | exact hx.elim | (rw [mem_lawWith_pure.1 hy]; exact w)) hA s i
theorem Inv.kit {B : Book p} (h : Inv n B) {l v} (hv : v ∈ B.called l) {i} (hi : Released v i) : (position v i).kit = n := by
  obtain ⟨a, b⟩ := h.called l v hv
  have d : done v ≤ v.total := by
    unfold done View.total
    rcases List.eq_nil_or_concat v.steps with e | ⟨s, x, e⟩ <;> simp [e]
  have lt : i < v.list.positions.length := by have := hi.2; omega
  apply a
  simp [position, List.getD, List.getElem?_eq_getElem lt]

/-- From secrets with zero masks whose verdict passes, some end meets all tests. -/
theorem meets (len' : terms.length + 1 = p.T₂) (hp : p.Ok) (hR : R.Ok ε) (hf : #C' = p.f) (pan : ∀ a, (∀ i, p.wide a i ⊆ p.preparers) ∧ ∀ i, p.narrow a i ⊆ p.preparers)
    (hS : S ⊆ p.preparers ∧ #S = p.T) (hQ : 1 ≤ Q) (rk : p.rank = Moulin.ranked) (hr : 11 ≤ r) (h₂ : p.T₂ ≤ 25) (h1 : size key.2.1 ≤ 4)
    (h2 : size key.2.2 ≤ 4) (hc : Admitted (sampleInBall (H (commitment H key.pub.pk msg 0)))) (wide : ∀ B, Inv n B → Wide ∅ C' g B)
    (zero : ∀ a, (V.nonces a).mask = 0) (none' : V.shifts = fun _ => none)
    (pass : ∀ w, V.Passes key ⟨n, w, n⟩ (sampleInBall (H (commitment H key.pub.pk msg 0)))) :
    ∃ e ∈ (lawWith (wire H g key ∅ C' Q) (ending terms n R C' Q r S key.pub msg) ({ book := filled n p key.pub }, V)).support,
      (size (centred (e.1.1.1.1 + (V.nonces n).mask)) < 2 ^ 20 - 196 ∧ Wide ∅ C' g e.2.1.book) ∧ ∃ x ∈ e.1.2,
        Met H key { V with shifts := e.2.2.shifts } (listAt n S msg e.1.1.2) (digitError r p.T₂) (List.replicate (n + 1) e.1.1.1) x := by
  let sp := Named.split (R := R) C' {} n
  obtain ⟨law, post⟩ := opening_run (w := beside H key) (C' := C') (r := r) (terms := terms) hQ (split_sums hp hR (empty_subset _) hf {} n) _ V level_filled
  obtain ⟨s, ms, qs⟩ := commit_quiet hp (C := ∅) (by simp) key n sp V 0
  replace qs : s = quiet key.1.2 (V.nonces n).mask := by
    rw [← qs, show (modq (0 : Pair).1, modq (0 : Pair).2) = (0 : Sums) from Prod.ext (funext fun _ => Int.cast_zero) (funext fun _ => Int.cast_zero), add_zero]
  have one : ((s, commitOf terms r key.pub s), V) ∈ ((lawWith (idealHost H key ∅ C' Q) (starting terms n sp r key.pub) (filled n p key.pub, V)).map
      fun r => (r.1, r.2.2)).support := by
    rw [idealHost, law]
    exact mem_lawWith_seq.2 ⟨(some s, V), mem_lawWith_map.2 ⟨(s, V), by rw [lawWith_call]; exact ms, rfl⟩, mem_lawWith_pure.2 rfl⟩
  obtain ⟨⟨o, B, V'⟩, hx, ex⟩ := (PMF.mem_support_map_iff ..).1 one
  obtain ⟨rfl, rfl⟩ : o = (s, commitOf terms r key.pub s) ∧ V' = V := Prod.mk.inj ex
  obtain ⟨⟨o', t⟩, ht, eo, st⟩ := joint_left (both_opening (H := H) (g := g) (Q := Q) (r := r) (n := n) (V := V') (terms := terms) hp hR hf pan h1) hx
  dsimp only at eo
  subst eo
  have tame : size (centred (s.1 + (V'.nonces n).mask)) < 2 ^ 20 - 196 := by
    have := Rate.size_offset 0
    rw [qs, zero, show (quiet key.1.2 0).1 + 0 = -offset 0 by simp [quiet], size_neg]
    omega
  let G : Guide p := fun _ => still
  let x₀ : Position := ⟨n, commitOf terms r key.pub s, n⟩
  let l := listAt n S msg (commitOf terms r key.pub s)
  obtain ⟨y, hy⟩ := (lawWith (host H key ∅ C' Q G (Vault.answer key)) (serveList ∅ key.pub (List.replicate (n + 1) s) l [1]) (B, V')).support_nonempty
  obtain ⟨e, tidy, -, tl⟩ := told (ready hp hS (post _ hx)) rfl none' hy
  obtain ⟨z, hz, end'⟩ := joint_left (joint_list (g := g) (Q := Q) hp hR hf h1 (fun a _ => zero a) tame (st.1.tied st.2.1))
    (steered_ideal (fun _ _ e => by simp [none'] at e) hy)
  have i0 : Inv n B := ⟨fun j hj κ e => by
      have a := ((post _ hx).mark j (by simpa using hj)).1
      dsimp only at a
      rw [a] at e
      by_contra c
      simp [held, c] at e, fun j v hv => by have := st.1.none.2.1 j; dsimp only at this; simp [this] at hv,
    fun j m o e => by have := st.1.none.1 j m; dsimp only at this; simp [this] at e⟩
  have wy : Wide ∅ C' g y.2.1 := wide _ (run_inv (serve_late ..) (B, V') i0 y (steered_ideal (fun _ _ e => by simp [none'] at e) hy))
  obtain ⟨ez, tz⟩ := end'.resolve_right fun x => x.1 wy
  refine ⟨(((s, commitOf terms r key.pub s), z.1), z.2.2), mem_lawWith_seq.2 ⟨((_, t.1), t.2), by rw [served]; exact (PMF.mem_support_map_iff ..).2 ⟨_, ht, rfl⟩,
    mem_lawWith_map.2 ⟨((z.1, z.2.1), z.2.2), by rw [served]; exact (PMF.mem_support_map_iff ..).2 ⟨z, hz, rfl⟩, rfl⟩⟩, ⟨tame, tz.twin.wide.2 wy⟩, ?_⟩
  dsimp only
  rw [← ez, tz.vault, ← tz.secrets]
  have nn : y.2.2.nonces = V'.nonces := by rw [tz.secrets]
  have kk : y.2.2.kits = V'.kits := by rw [tz.secrets]
  obtain ⟨d, len, sum, w⟩ := form (n := n) (S := S) (msg := msg) (r := r) (key := key) len' s x₀ (by simp [listAt, x₀])
  have get : (List.replicate (n + 1) s).getD x₀.attempt 0 = quiet key.1.2 (y.2.2.nonces x₀.attempt).mask := by rw [nn, ← qs]; simp [List.getD, x₀]
  rw [get] at sum w
  have rank : firstRank (chalAt H key l x₀ still) = some 0 := quiet_rank rk hr (len ▸ h₂) sum w hc
  have fm := quiet_formed (H := H) (l := l) rk hr (len ▸ h₂) sum w h1 h2
  have val := completes p H key y.2.2 l x₀ still 0 _ _ d sum w fm
  have ch : Chosen H key G y.2.2 l 0 x₀ 0 := ⟨rfl, rank⟩
  have ps : PassAt H key G y.2.2 l 0 := ch.pass.2 (by
    rw [show plusAt G y.2.2 l 0 = still from rfl, quiet_chal rk hr (len ▸ h₂) sum w]
    have := pass (commitOf terms r key.pub s)
    unfold Vault.Passes at this ⊢
    rw [nn, kk]; exact this)
  rcases tl with ⟨i, hi, -, b⟩ | ⟨-, t⟩ | ⟨i, done, x, j, a, b, -, lt, dr, eq⟩
  · obtain rfl : i = 0 := by simpa [l, listAt] using hi
    change pickAt H key G y.2.2 l 0 = none at b
    simp [pickAt, ch.1, firstAdmitted_eq, ch.2] at b
  · exact absurd ps (t 0 (by simp [l, listAt])).1
  · obtain rfl : i = 0 := by
      have := (List.getElem?_eq_some_iff.1 a.1).1
      simpa [l, listAt] using this
    obtain rfl : x₀ = x := Option.some.inj a.1
    obtain rfl : j = 0 := Option.some.inj (a.2.symm.trans rank)
    rw [← get, len] at fm
    rw [← get] at val
    refine ⟨_, eq, fun i u hu => ?_, fun i hi => absurd hi (Nat.not_lt_zero _), x₀, _, 0, (picked_iff e).2 ⟨(dr 0 lt).1, rfl, a⟩, a.pass.1 b, fm, if_pos val, val⟩
    have d : Drawn y.2.2 l y.2.2 i := fun x => by simp [Vault.shift, l, x] at hu
    obtain rfl : i = 0 := by simpa [l, listAt] using tidy _ _ _ d
    exact ⟨_, 0, (picked_iff e).2 ⟨d, (e _ u hu).symm, ch⟩⟩

end MoulinTables.Run.When
