import Refine.OwnKeys.Game
import Refine.OwnKeys.Main
import Refine.OwnKeys.Proof.Lists
/-! The code answers as the model does, read through the encoding. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.OwnKeys.OnBytes
open Aeneas Aeneas.Std Result Rust Classical Finset own_key_timelock Common
variable {N : ℕ}

/-! ## States that the game can reach -/
/-- A table's threshold is positive and at most its slots, and a held label is short. -/
def Inv (s : State N) : Prop :=
  (∀ y ∈ s.table, 0 < y.2 ∧ y.2 ≤ #{j | y.1 j ≠ .none}) ∧ ∀ h ∈ s.held, Short h.1.2
theorem inv_start : Inv ({} : State N) := ⟨by simp, by simp⟩
theorem inv_step (u : Call N) {s : State N} (hs : Inv s) : Inv (u.step s) := by
  obtain ⟨h1, h2⟩ := hs
  cases u with
  | keys a =>
    simp only [Call.step, Seed.OwnKeys.Call.step]
    split_ifs <;> exact ⟨h1, h2⟩
  | corrupt j =>
    simp only [Call.step, Seed.OwnKeys.Call.step]
    split_ifs <;> exact ⟨h1, h2⟩
  | fix tb t =>
    simp only [Call.step, Seed.OwnKeys.Call.step]
    split_ifs with c1 c2
    · refine ⟨fun y hy => ?_, h2⟩
      simp only [Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact ⟨by have := c2.2.1; unfold Seed.OwnKeys.Few at this; omega, c1⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
  | challenge l M₀ M₁ =>
    simp only [Call.step, Seed.OwnKeys.Call.step]
    split_ifs with c1 c2
    · refine ⟨h1, fun h hh => ?_⟩
      simp only [Option.mem_def, Option.some.injEq] at hh
      subst hh; exact c1
    · exact ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
  | _ => exact ⟨h1, h2⟩

/-! ## The crate's table of a view -/
theorem codeTable_entry (hN : N ≤ 128) (cx : Long) (tb : Seed.OwnKeys.Table N Word Key) (d : Long) (j : Fin N) :
    entries (codeTable hN cx tb d).entry.val j = tb.entry j := by
  simp only [entries, codeTable, alloc.vec.Vec.from_val]
  rw [getElem!_pos _ j.val (by simp), List.getElem_ofFn, Option.map_map]
  cases tb.entry j <;> rfl
theorem model_code (hN : N ≤ 128) (cx : Long) (tb : Seed.OwnKeys.Table N Word Key) (d : Long) (ht : tb.t ≤ N) :
    model N (codeTable hN cx tb d) = tb := by
  have := usize_big
  obtain ⟨salt, entry, t⟩ := tb
  simp only [model]
  congr 1
  · funext j; exact codeTable_entry hN cx _ d j
  · exact usize_mk_val t (by simp at ht; omega)
theorem card_isSome_le (tb : Seed.OwnKeys.Table N Word Key) : #{j | (tb.entry j).isSome} ≤ N := by
  simpa using card_le_univ (univ.filter fun j => (tb.entry j).isSome)
theorem good_code (hN : N ≤ 128) (cx : Long) (tb : Seed.OwnKeys.Table N Word Key) (d : Long) (h0 : 0 < tb.t)
    (h1 : tb.t ≤ #{j | (tb.entry j).isSome}) : Good N (codeTable hN cx tb d) := by
  have := usize_big
  have c := card_isSome_le tb
  have e := model_code hN cx tb d (by omega)
  have et : (codeTable hN cx tb d).t.val = tb.t := usize_mk_val _ (by omega)
  have es : (codeTable hN cx tb d).slots.val = #{j | (tb.entry j).isSome} := usize_mk_val _ (by omega)
  refine ⟨by simp [codeTable], hN, by rw [es, e], by rw [et]; exact h0, by rw [et, es]; exact h1⟩

/-- The view of a state, when it is some table, reads the state's table. -/
theorem view_some {s : State N} {own : Fin N → Key × Word} {tb} (h : s.view own = some tb) :
    ∃ a ∈ s.salt, ∃ y ∈ s.table, tb.salt = a.1 ∧ tb.t = y.2 ∧ ∀ j, (tb.entry j).isSome = decide (y.1 j ≠ .none) := by
  unfold Seed.OwnKeys.State.view at h
  cases hs : s.salt with
  | none => simp [hs] at h
  | some a =>
    cases ht : s.table with
    | none => simp [hs, ht] at h
    | some y =>
      simp only [hs, ht, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      subst h
      refine ⟨a, rfl, y, rfl, rfl, rfl, fun j => ?_⟩
      rcases hj : y.1 j with _ | _ | e <;> simp [hj]
theorem view_isSome {s : State N} {own : Fin N → Key × Word} :
    (s.view own).isSome = (s.salt.isSome && s.table.isSome) := by
  unfold Seed.OwnKeys.State.view
  cases s.salt <;> cases s.table <;> rfl
/-- Under the invariant, the crate's table of a view is good and holds the view. -/
theorem view_good (hN : N ≤ 128) (cx : Long) {s : State N} (hs : Inv s) {own : Fin N → Key × Word} {tb} (h : s.view own = some tb)
    (d : Long) : Good N (codeTable hN cx tb d) ∧ model N (codeTable hN cx tb d) = tb := by
  obtain ⟨a, -, y, hy, -, ht, he⟩ := view_some h
  obtain ⟨h0, h1⟩ := hs.1 y hy
  have c : #{j | (tb.entry j).isSome} = #{j | y.1 j ≠ .none} := by
    congr 1; ext j; simp [he j]
  have := card_isSome_le tb
  exact ⟨good_code hN cx tb d (ht ▸ h0) (by rw [c, ht]; exact h1), model_code hN cx tb d (by omega)⟩
theorem fits_iff (hN : N ≤ 128) (cx : Long) {s : State N} {own : Fin N → Key × Word} {tb} (h : s.view own = some tb) (d : Long)
    (x : Slice U8) (b : Message N) : Fits s x b ↔ Shows (codeTable hN cx tb d) x.val b := by
  obtain ⟨a, -, y, hy, -, -, he⟩ := view_some h
  simp only [Fits, Shows, model, codeTable_entry]
  refine and_congr_right fun _ => ⟨fun ⟨y', hy', h'⟩ j => ?_, fun h' => ⟨y, hy, fun j => ?_⟩⟩
  · rw [Option.mem_def] at hy hy'; rw [hy] at hy'; cases hy'; rw [h' j, he j]
  · rw [h' j, he j]

theorem reach (s : State N) (own : Fin N → Key × Word) (tb : table.Table) (g : Good N tb) (early : Finset (Fin N))
    (hs : s.salt = some (tb.salt, early)) (he : early ⊆ s.opened) (ht : s.table = none)
    (h : ∀ j ∉ s.opened, ∀ e ∈ (model N tb).entry j, e = own j)
    (few : #{j ∈ s.opened | ((model N tb).entry j).isSome} < tb.t.val) :
    ∃ E, ((Call.fix E tb.t.val).step s).view own = some (model N tb) := by
  let E : Fin N → Seed.OwnKeys.Entry Word Key := fun j => match (model N tb).entry j with
    | none => .none | some e => if j ∈ s.opened then .other e else .own
  have hE : ∀ j, E j ≠ .none ↔ ((model N tb).entry j).isSome := fun j => by
    simp only [E]; cases (model N tb).entry j with
    | none => simp
    | some e => by_cases c : j ∈ s.opened <;> simp [c]
  refine ⟨E, ?_⟩
  have c1 : tb.t.val ≤ #{j | E j ≠ .none} := by simp only [hE]; exact g.le.trans g.slots.le
  have c2 : s.table = none ∧ Seed.OwnKeys.Few s.opened E tb.t.val ∧ ∃ a ∈ s.salt, ∀ j,
      (E j = .own → j ∉ a.2) ∧ ∀ e, E j = .other e → j ∈ s.opened := by
    refine ⟨ht, by unfold Seed.OwnKeys.Few; simp only [hE]; exact few, _, hs, fun j => ?_⟩
    simp only [E]; cases (model N tb).entry j with
    | none => simp
    | some e => by_cases c : j ∈ s.opened <;> simp [c]; exact fun x => c (he x)
  simp only [Call.step, Seed.OwnKeys.Call.step]
  rw [if_pos c1, if_pos c2]
  simp only [Seed.OwnKeys.State.view, hs, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
  show _ = (⟨tb.salt, (model N tb).entry, tb.t.val⟩ : Seed.OwnKeys.Table N Word Key)
  congr 1
  funext j
  have := h j
  simp only [E]
  cases e : (model N tb).entry j with
  | none => rfl
  | some x => by_cases c : j ∈ s.opened
              · simp [c]
              · simp [c, this c x e]
theorem covers (hN : N ≤ 128) : Covers hN := by
  refine fun tb g => ⟨?_, fun s own early => reach s own tb g early⟩
  have := usize_big
  have c := card_isSome_le (model N tb)
  obtain ⟨cx, salt, en, sl, t, d⟩ := tb
  have h1 := g.size; have h2 := g.slots; have h3 := g.le
  simp only [codeTable] at *
  congr 1
  · refine alloc.vec.Vec.ext _ _ (List.ext_getElem (by simp [h1]) fun i a b => ?_)
    simp only [alloc.vec.Vec.from_val, List.getElem_ofFn, model, entries, getElem!_pos en.val i b, Option.map_map]
    cases en.val[i] <;> rfl
  · exact UScalar.eq_of_val_eq ((usize_mk_val _ (by omega)).trans h2.symm)
  · exact UScalar.eq_of_val_eq (usize_mk_val _ (by show t.val ≤ _; omega))

/-! ## The code over the outside calls -/
theorem returned_ok {α : Type} (a : α) : returned (ok a : Result α) = some a := by
  have ex : ∃ b, (ok a : Result α) = ok b := ⟨a, rfl⟩
  unfold returned; rw [dif_pos ex]
  have inj : ∀ b, (ok a : Result α) = ok b → a = b := fun b h => by simpa using h
  exact congrArg some (inj _ (choose_spec ex)).symm
theorem index_val (hN : N ≤ 128) (j : Fin N) : (index j).val = j := usize_mk_val _ (by have := usize_big; omega)
variable (hN : N ≤ 128) (k : MlKem) (cx : Long) (X : Ext) (H : Oracles N) (z : Secrets N)
abbrev relB (j : Fin N) (c : Long) : Word := (returned (@table.release X (z.root j) c (index j))).getD 0
theorem relB_eq (hN : N ≤ 128) {k cx X H z} (hX : Computes k cx X H z) (j : Fin N) (c : Long) :
    relB X z j c = z.release (z.root j, c, j) := by
  unfold relB
  rw [(@batch_refines X).2.1, hX.release _ _ _ j (by rw [usize_cast_u64, index_val hN]), returned_ok]; rfl
/-- The parties' own keys and digests, in the code and in the model. -/
abbrev ownB (s : State N) (j : Fin N) : Key × Word :=
  ((returned (@table.key_of X cx ((s.salt.map (·.1)).getD 0) (index j) (relB X z j cx))).getD
    default, (returned (@table.digest_of X cx (index j) (relB X z j cx))).getD 0)
abbrev ownOf (r : Fin N → Word) (s : State N) (j : Fin N) : Key × Word :=
  ((k.keygen (H.seed ((s.salt.map (·.1)).getD 0, j, r j))).1, H.announce (j, r j))
variable {k cx X H z} in
theorem ownB_eq (hN : N ≤ 128) (hX : Computes k cx X H z) {r : Fin N → Word} (hr : ∀ j, z.release (z.root j, cx, j) = r j) (s : State N) :
    ownB cx X z s = ownOf k H r s := by
  funext j
  obtain ⟨h1, h2⟩ := @announce_refines N X k H cx ((s.salt.map (·.1)).getD 0) (index j) j (r j)
    hX.toRuns (index_val hN j)
  obtain ⟨a, ha, rfl⟩ := WP.spec_imp_exists h1
  obtain ⟨b, hb, rfl⟩ := WP.spec_imp_exists h2
  unfold ownB
  rw [relB_eq hN hX, hr, ha, hb, returned_ok, returned_ok]; rfl
variable {k cx X H z} in
theorem open_code (hX : Computes k cx X H z) {ct : table.Table} (g : Good N ct) (hc : ct.cx = cx) (label : Slice U8) (sl : Short label)
    (gv : Fin N → Option Word) (x : Slice U8) (rd : Reading) :
    (∀ b, Shows ct x.val b → returned (@«open» X ct label (given hN gv) x rd) =
      some (unverdict (Seed.OwnKeys.read point k H (model N ct) (ct.d, label) b gv (rd = .Deciding)))) ∧
    ((¬ ∃ b : Message N, Shows ct x.val b) →
      returned (@«open» X ct label (given hN gv) x rd) = some .Refuse) := by
  obtain ⟨v, ho, h1, h2⟩ := WP.spec_imp_exists (@open_refines N X k H ct label
    (given hN gv) x rd g (hc ▸ hX.toRuns) sl)
  rw [ho, returned_ok]
  refine ⟨fun b hb => ?_, fun hn => by rw [h2 hn]⟩
  have := h1 b hb
  rw [show releases (given hN gv) = gv from funext fun j => by simp [releases, given, Slice.from_val]] at this
  have e2 : v = unverdict (verdict v) := by cases v <;> rfl
  rw [e2, this]
  cases rd <;> simp

/-! ## The challenge -/
variable (β : Bool) (r : Fin N → Word) (σ : Value)
abbrev msgOf (h : Place × Word × Word) : Word := if β then h.2.2 else h.2.1
abbrev sealedM (s : State N) : Option (Place × Message N) :=
  (s.view (ownOf k H r s)).bind fun tb => s.held.map fun h => (h.1, Seed.OwnKeys.sealWith point k H tb h.1 σ (msgOf β h))
abbrev sealedB (s : State N) : Option (Place × Bytes) :=
  (s.view (ownB cx X z s)).bind fun tb => s.held.bind fun h =>
    (returned (@«seal» X (codeTable hN cx tb h.1.1) h.1.2 (msgOf β h) z.fresh)).map fun out =>
      (h.1, bytes out.val)
variable {k cx X H z} in
theorem sealed_eq (hX : Computes k cx X H z) {s : State N} (hs : Inv s) (hr : ∀ j, z.release (z.root j, cx, j) = r j)
    (hσ : ∀ h ∈ s.held, z.secret (h.1, msgOf β h, z.fresh) = σ) :
    sealedB hN cx X z β s = (sealedM k H β r σ s).map fun p => (p.1, encode p.2) := by
  unfold sealedB sealedM
  rw [ownB_eq hN hX hr]
  cases hv : s.view (ownOf k H r s) with
  | none => rfl
  | some tb =>
    cases hh : s.held with
    | none => rfl
    | some h =>
      obtain ⟨g, e⟩ := view_good hN cx hs hv h.1.1
      obtain ⟨a, ha, ha'⟩ := hX.secret h.1.1 h.1.2 (msgOf β h) z.fresh (hs.2 h hh)
      obtain ⟨out, ho, hsh⟩ := WP.spec_imp_exists (@seal_refines N X k H (codeTable hN cx tb h.1.1) h.1.2
        (msgOf β h) z.fresh a σ g hX.toRuns (hs.2 h hh) ha (hσ h hh ▸ ha'))
      rw [e] at hsh
      simp only [Option.bind_some, Option.map_some, ho, returned_ok]
      rw [hsh.1]; rfl
/-- The model's challenge fits the state. -/
theorem fits_sealed {s : State N} {l b} (h : sealedM k H β r σ s = some (l, b)) {x : Slice U8}
    (e : encode b = bytes x.val) : Fits s x b := by
  obtain ⟨tb, hv, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨a, -, h⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨_, -, y, hy, -, -, he⟩ := view_some hv
  refine ⟨e.symm, y, hy, fun j => .trans ?_ (he j)⟩
  rw [← (Prod.mk.inj h).2]; simp [Seed.OwnKeys.sealWith]

/-! ## One call -/
/-- What the reduction answers when the model's game answers its calls. -/
def ideal (y : Own N) (s : State N) : (u : Call N) → u.Reply :=
  let model := Seed.OwnKeys.answer point k β r σ H s
  fun
  | .digests => model .digests
  | .keys a => model (.keys a)
  | .corrupt j => (model (.corrupt j)).map fun _ => y.1.root j
  | .fix .. => ()
  | .challenge l M₀ M₁ => (model (.challenge l M₀ M₁)).map encode
  | .verdict l x S g rd => if h : Short l.2 ∧ ∃ b, Fits s x b then
      (model (.verdict l (choose h.2) S g (rd = .Deciding))).map unverdict
      else if Short l.2 ∧ s.salt.isSome ∧ s.table.isSome then some .Refuse else none
  | .other j c => if c = cx then none else some (y.2 (j, c))
  | .announce p => H.announce p | .seed p => H.seed p | .expand p => H.expand p | .mask p => H.mask p
  | .wrap p => H.wrap p | .secret p => y.1.secret p
  | .release (root, c, j) => if j ∈ s.opened ∧ root = y.1.root j then if c = cx then r j else y.2 (j, c)
      else y.1.release (root, c, j)

theorem model_verdict (s : State N) (l b S g dd) :
    Seed.OwnKeys.answer point k β r σ H s (.verdict l b S g dd : ModelCall N) =
      if sealedM k H β r σ s = some (l, b) then none else
        (s.view (ownOf k H r s)).map fun tb => Seed.OwnKeys.read point k H tb l b
          (fun j => if j ∈ S ∧ s.Owns j then some (r j) else g j) dd := by
  by_cases hc : sealedM k H β r σ s = some (l, b)
  · rw [if_pos hc]; exact if_pos hc
  · rw [if_neg hc]; exact (if_neg hc).trans rfl

variable {k cx X H z} in
theorem verdict_eq (hX : Computes k cx X H z) (y : Own N) {s : State N} (hs : Inv s) (hr : ∀ j, z.release (z.root j, cx, j) = r j)
    (hσ : ∀ h ∈ s.held, z.secret (h.1, msgOf β h, z.fresh) = σ) (l x S g rd) :
    @answer N hN cx X β H z s (.verdict l x S g rd) = ideal k cx H β r σ y s (.verdict l x S g rd) := by
  show (if ¬ Short l.2 ∨ sealedB hN cx X z β s = some (l, bytes x.val) then none else
    (s.view (ownB cx X z s)).bind fun tb => returned (@«open» X (codeTable hN cx tb l.1) l.2
      (given hN fun j => if j ∈ S ∧ s.Owns j then some (relB X z j cx) else g j) x rd)) =
    if h : Short l.2 ∧ ∃ b, Fits s x b then
      (Seed.OwnKeys.answer point k β r σ H s (.verdict l (choose h.2) S g (rd = .Deciding) : ModelCall N)).map unverdict
      else if Short l.2 ∧ s.salt.isSome ∧ s.table.isSome then some .Refuse else none
  simp only [relB_eq hN hX, hr]
  rw [sealed_eq hN β r σ hX hs hr hσ, ownB_eq hN hX hr]
  by_cases c : Short l.2 ∧ ∃ b, Fits s x b
  · have hf := choose_spec c.2
    rw [dif_pos c, model_verdict]
    generalize choose c.2 = b at hf ⊢
    have same : (sealedM k H β r σ s).map (fun p => (p.1, encode p.2)) = some (l, bytes x.val) ↔
        sealedM k H β r σ s = some (l, b) := by
      refine ⟨fun q => ?_, fun q => by rw [q, hf.1]; rfl⟩
      obtain ⟨⟨l', b'⟩, q1, q2⟩ := Option.map_eq_some_iff.1 q
      obtain ⟨rfl, q3⟩ := Prod.mk.inj q2
      obtain ⟨tb, hv, -⟩ := Option.bind_eq_some_iff.1 q1
      rw [q1, shows_unique (X := X) (view_good hN cx hs hv l'.1).1
        ((fits_iff hN cx hv l'.1 x _).1 (fits_sealed k H β r σ q1 q3)) ((fits_iff hN cx hv l'.1 x b).1 hf)]
    by_cases ex : sealedM k H β r σ s = some (l, b)
    · rw [if_pos ex, if_pos (.inr (same.2 ex))]; rfl
    · rw [if_neg ex, if_neg (by rintro (q | q); exacts [q c.1, ex (same.1 q)])]
      cases hv : s.view (ownOf k H r s) with
      | none => rfl
      | some tb =>
        obtain ⟨g', e⟩ := view_good hN cx hs hv l.1
        rw [Option.bind_some, (open_code hN hX g' rfl l.2 c.1 _ x rd).1 b ((fits_iff hN cx hv l.1 x b).1 hf), e]
        rfl
  · rw [dif_neg c]
    by_cases sl : Short l.2
    · have nf : ¬ ∃ b, Fits s x b := fun h => c ⟨sl, h⟩
      rw [if_neg (by
        rintro (q | q)
        · exact q sl
        · obtain ⟨⟨l', b'⟩, q1, q2⟩ := Option.map_eq_some_iff.1 q
          exact nf ⟨_, fits_sealed k H β r σ q1 (Prod.mk.inj q2).2⟩)]
      have vi := view_isSome (s := s) (own := ownOf k H r s)
      cases hv : s.view (ownOf k H r s) with
      | none =>
        rw [hv] at vi
        rw [if_neg (show ¬ (Short l.2 ∧ s.salt.isSome ∧ s.table.isSome) from fun q => by simp [q.2.1, q.2.2] at vi)]
        rfl
      | some tb =>
        rw [hv] at vi
        rw [if_pos (show Short l.2 ∧ s.salt.isSome ∧ s.table.isSome from ⟨sl, by simpa using vi.symm⟩), Option.bind_some,
          (open_code hN hX (view_good hN cx hs hv l.1).1 rfl l.2 sl _ x rd).2
            fun ⟨b, hb⟩ => nf ⟨b, (fits_iff hN cx hv l.1 x b).2 hb⟩]
    · rw [if_pos (.inl sl), if_neg fun q => sl q.1]

variable {k cx X H z} in
/-- The code answers as the reduction does, if its hashes give r at the roots and σ at the fresh bytes, and the call
meets no point where the tables differ. -/
theorem answer_eq (hX : Computes k cx X H z) (y : Own N) {s : State N} (hs : Inv s) (hr : ∀ j, z.release (z.root j, cx, j) = r j)
    (hσ : ∀ h ∈ s.held, z.secret (h.1, msgOf β h, z.fresh) = σ) (h0 : z.root = y.1.root)
    (ho : ∀ j c, c ≠ cx → z.release (z.root j, c, j) = y.2 (j, c)) (u : Call N)
    (h1 : ∀ p, u = .secret p → z.secret p = y.1.secret p)
    (h2 : ∀ a c j, u = .release (a, c, j) → ¬ (j ∈ s.opened ∧ a = z.root j) → z.release (a, c, j) = y.1.release (a, c, j)) :
    @answer N hN cx X β H z s u = ideal k cx H β r σ y s u := by
  cases u with
  | digests => exact funext fun j => congrArg Prod.snd (congrFun (ownB_eq hN hX hr s) j)
  | keys a =>
    funext j
    have e := congrArg Prod.fst (congrFun (ownB_eq hN hX hr s) j)
    simp only [answer, ideal, Seed.OwnKeys.answer]
    simp only [relB] at e
    rw [e]
  | corrupt j =>
    show (if j ∈ s.opened then some (z.root j) else none) = Option.map _ (if j ∈ s.opened then some (r j) else none)
    rw [h0]; split_ifs <;> rfl
  | challenge l M₀ M₁ =>
    show (sealedB hN cx X z β s).map (·.2) = ((sealedM k H β r σ s).map (·.2)).map encode
    rw [sealed_eq hN β r σ hX hs hr hσ, Option.map_map, Option.map_map]; rfl
  | verdict l x S g rd => exact verdict_eq hN β r σ hX y hs hr hσ l x S g rd
  | other j c =>
    show (if c = cx then none else some (relB X z j c)) = if c = cx then none else some (y.2 (j, c))
    split_ifs with h
    exacts [rfl, by rw [relB_eq hN hX, ho j c h]]
  | secret p => exact h1 p rfl
  | release p =>
    obtain ⟨a, c, j⟩ := p
    show z.release (a, c, j) = if j ∈ s.opened ∧ a = y.1.root j then if c = cx then r j else y.2 (j, c) else _
    rw [← h0]
    split_ifs with h h'
    · rw [h.2, h', hr]
    · rw [h.2, ho j c h']
    · exact h2 a c j rfl h
  | _ => rfl
end Refine.OwnKeys.OnBytes
