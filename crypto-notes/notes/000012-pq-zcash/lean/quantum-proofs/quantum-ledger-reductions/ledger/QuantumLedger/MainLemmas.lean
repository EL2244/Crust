import QuantumLedger.CallRanges
/-! The main lemmas and the classical corollary, with collisions named as two listed calls in range. -/
set_option linter.deprecated false
namespace BindingLedger.Par
variable {W : Type} {P : Par W}

theorem invalid_col {l : P.Label} {w : P.Wit} (r : Rel l.x l.q w) (h : ¬ Val l w.omega) : Col P.cut (w.calls l.x.f ++ l.calls) := by
  by_contra c
  obtain ⟨s, nd⟩ : l.Plain := by_contra fun p => h (.inl p)
  have nc : NC P _ := noColl (.app (wit_in r s.eras) (label_in s)) c
  obtain ⟨hw, hh, hZ⟩ := List.append_subset.mp (List.Subset.refl (w.calls l.x.f ++ l.calls)) |>.imp_right List.append_subset.mp
  exact h (.inr (val_of_rel s.tie (lt_of_lt_of_le two_pos s.fmt.two) (s.roots ▸ r) nc.nf hw hh nd
    fun i hi hr z hz => leaf_op nc hZ hz (opSub hw hi hr)))
theorem invalid_word_collides_uncut {l : P.Label} {w : P.Wit} (r : Rel l.x l.q w) (h : ¬ Val l w.omega) (nh : ¬ Hit l w.omega') :
    Col id (w.calls l.x.f ++ l.calls) := by
  by_contra c
  obtain ⟨s, nd⟩ : l.Plain := by_contra fun p => h (.inl p)
  obtain ⟨hw, hh, -⟩ := List.append_subset.mp (List.Subset.refl (w.calls l.x.f ++ l.calls)) |>.imp_right List.append_subset.mp
  refine h (.inr (val_of_rel s.tie (lt_of_lt_of_le two_pos s.fmt.two) (s.roots ▸ r)
    (noColl (.app (wit_in r s.eras) (label_in s)) c) hw hh nd fun i hi _ z hz e => ?_))
  obtain ⟨y, hy, e', t⟩ := tieOf_spec (c := w.omega'.call i) hz e
  obtain rfl := List.inj_on_of_nodup_map (not_not.mp nd) hy hz (e'.trans e.symm)
  exact (ccall_inj (by_contra fun ne => nh ⟨s, i, hi, _, t, ne⟩ : y.call = w.omega'.call i)).1
theorem three {α : Type} (a b c : List α) : a ⊆ a ++ b ++ c ∧ b ⊆ a ++ b ++ c ∧ c ⊆ a ++ b ++ c :=
  ⟨fun _ h => by simp [h], fun _ h => by simp [h], fun _ h => by simp [h]⟩
theorem charge_collides (b : P.Bind) {s} {l : P.Label} {χ : P.Charge} (h : Ref s l χ) {w : P.Wit} (r : Rel l.x l.q w) :
    Col P.cut (w.calls l.x.f ++ χ.calls ++ l.calls) := by
  by_contra c
  have nc : NC P _ := noColl (.app (.app (wit_in r h.sound.eras) (charge_in h)) (label_in h.sound)) c
  obtain ⟨hw, hχ, hl⟩ := three (w.calls l.x.f) χ.calls l.calls
  exact not_ref b r nc.nf hw hl hχ (fun hr e _ => (ccall_inj (nc _ (opSub hw h.i hr (by simp [Opening.calls])) _
    (hχ (by simp [Charge.calls, Opening.calls])) e)).1) h
theorem charge_collides_uncut (b : P.Bind) {l : P.Label} {χ : P.Charge} (h : Ref true l χ) {w : P.Wit} (r : Rel l.x l.q w)
    (nh : ¬ Hit l w.omega') : Col id (w.calls l.x.f ++ χ.calls ++ l.calls) := by
  by_contra c
  obtain ⟨hw, hχ, hl⟩ := three (w.calls l.x.f) χ.calls l.calls
  refine not_ref b r (noColl (.app (.app (wit_in r h.sound.eras) (charge_in h)) (label_in h.sound)) c) hw hl hχ
    (fun _ e t => (ccall_inj (by_contra fun ne => nh ⟨h.sound, _, h.i, _, Eq.trans ?_ (t rfl), ne⟩ :
      _ = w.omega'.call χ.i)).1.symm) h
  exact congrArg (fun c => ((leaves l.Z).find? (·.cm = c)).map (·.call)) e
theorem hit_col {l : P.Label} {Ω : P.Omega'} (h : Hit l Ω) (fit : ∀ i, Ω.a i ≤ P.top ∧ Ω.j i < 256) :
    Col P.cut ((List.range l.x.f.sd.n).map Ω.call ++ cmCalls l.Z) := by
  obtain ⟨s, i, hi, c, t, ne⟩ := h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp t
  have m := List.find?_some hy
  have my : y.call ∈ cmCalls l.Z := List.mem_map_of_mem (List.mem_of_find?_eq_some hy)
  exact ⟨_, List.mem_append_right _ my, _, List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr hi)),
    cmCalls_in s.wide.1 s.tie _ my, ⟨(fit i).1, (fit i).2, msk_lt _ _⟩, ne, of_decide_eq_true m⟩

namespace View
variable (V : View P)
/-- The event Clear, with further clear calls C, C1 (those of the honest prover in Frz). -/
def Clr (C C1 : List P.Cl) : Prop := Col P.cut (V.wide ++ C) ∨ Col P.bits (V.short ++ C1)
variable {V}
theorem clear (cl : V.Clean) {C C1} (h : AllIn C ∧ AllIn C1) (n : ¬ V.Clr C C1) : Clear V (V.wide ++ C) (V.short ++ C1) :=
  ⟨cl, noColl (.app (wide_in cl) h.1) fun c => n (.inl c), noColl (.app (short_in cl) h.2) fun c => n (.inr c),
    List.subset_append_left _ _, List.subset_append_left _ _⟩
theorem ex (b : P.Bind) (cl : V.Clean) (n : ¬ V.Clr [] []) (nf : ¬ V.Fls) : ∃ Ω, Ex V (V.wide ++ []) (V.short ++ []) Ω := by
  have : ∀ u : P.Item, ∃ Ω, u ∈ V.items → Val (V.label u) Ω := fun u => by
    by_cases hu : u ∈ V.items
    · exact (by_contra fun c => nf ⟨u, hu, c⟩ : ∃ Ω, Val (V.label u) Ω).imp fun _ h _ => h
    · exact ⟨⟨u.2.ν, u.2.wr, u.2.wr, u.2.wr⟩, fun h => absurd h hu⟩
  choose Ω h using this
  exact ⟨Ω, clear cl ⟨.nil, .nil⟩ n, b, h⟩
theorem Clr.mono {C C1} (h : V.Clr [] []) : V.Clr C C1 :=
  h.imp (fun ⟨a, ha, b, hb, r⟩ => ⟨a, by simp_all, b, by simp_all, r⟩) fun ⟨a, ha, b, hb, r⟩ => ⟨a, by simp_all, b, by simp_all, r⟩
theorem frz_at (b : P.Bind) (cl : V.Clean) {J : Job P} {Rev} (n : ¬ V.Clr (J.wide V) (J.short V)) (h : J.Frz V Rev) (s) :
    (J.Repeat V ∨ ∃ i < J.r.n, ∃ z, J.r.ins i = some z ∧ ∃ u ∈ V.items, ∃ j, Shows u.1.f j ((V.A J.b).op z)) ∧
    ∀ i < J.r.n, ∀ z, J.r.ins i = some z → ∀ u ∈ V.items, ∀ j, Shows u.1.f j ((V.A J.b).op z) →
      V.Flag s u j ((V.A J.b).op z) (some J.b) ∨ ForgeAt V.A V.lg J.b ((V.A J.b).op z) u.1.f u.2 j := by
  have X := clear cl (job_in h.1) n
  refine ⟨or_iff_not_imp_right.mpr fun c => X.frz J (List.subset_append_right _ _) (List.subset_append_right _ _) Rev h
    fun i hi z hz x hx j sh => ?_, fun i hi z hz u hu j sh =>
      X.thf_at b hu (h.1.named i hi z hz) (h.1.thf hi hz (List.mem_map_of_mem hu) sh) s⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  exact c ⟨i, hi, z, hz, u, hu, j, sh⟩
theorem unflagged_events (b : P.Bind) (cl : V.Clean) (J : Job P) (Rev) (n : ¬ V.Clr (J.wide V) (J.short V)) (nf : ¬ V.Fls) {s}
    (ng : ¬ V.Flagged s) : ¬ Dbl V.ch V.named ∧ ¬ Dev V.A V.lg V.ch V.named ∧ (V.Thf Rev → V.Forge Rev) ∧
      (J.Frz V Rev → V.Forge Rev ∨ J.Repeat V) := by
  obtain ⟨Ω, X⟩ := ex b cl (fun c => n c.mono) nf
  refine ⟨X.no_dbl ng, fun h => ?_, ?_, fun h => ?_⟩
  · obtain ⟨u, hu, z, hz, o, ho, i, em, sh, ne⟩ := X.dev_at h
    exact ne ((X.right b hu ho sh fun f => ng ⟨u, hu, i, o, ho, none, by simp, f⟩).logged z hz em)
  · rintro ⟨a, ha, nr, o, ho, x, hx, i, h⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact ⟨a, ha, nr, o, ho, u, hu, i, h.2.1.1,
      (X.thf_at b hu ho h s).resolve_left fun f => ng ⟨u, hu, i, o, ho, _, by simpa using ha, f⟩⟩
  · obtain ⟨c | ⟨i, hi, z, hz, u, hu, j, sh⟩, all⟩ := frz_at b cl n h s
    · exact .inr c
    · have ho := h.1.named i hi z hz
      exact .inl ⟨_, h.1.acct.1, h.1.acct.2, _, ho, u, hu, j, sh.1, (all i hi z hz u hu j sh).resolve_left
        fun f => ng ⟨u, hu, j, _, ho, _, by simpa using h.1.acct.1, f⟩⟩

theorem label_sub {u} (hu : u ∈ V.items) : (V.label u).calls ⊆ V.wide := by
  refine List.append_subset.mpr ⟨fun c hc => ?_, fun c hc => ?_⟩ <;> simp only [wide, List.mem_append]
  · exact .inl (.inl (.inl (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hu, chain_upto V.items _ ▸ hc⟩)))
  · exact .inl (.inl (.inr (List.map_subset _ (fun z hz => (leaves_upto.mp hz).1) hc)))
/-- Witnesses for all forms deny False and Flag, or collide with clear calls. -/
theorem witnessed (b : P.Bind) (w : P.Item → P.Wit) (r : ∀ u ∈ V.items, Rel (stmt V.ch u.1.f) u.2 (w u))
    (n : ∀ u ∈ V.items, ¬ Col P.cut ((w u).calls u.1.f ++ V.wide)) (s) : ¬ V.Fls ∧ ¬ V.Flagged s := by
  have mono : ∀ {C D : List P.Cl}, C ⊆ D → Col P.cut C → Col P.cut D := fun h ⟨a, ha, b, hb, r⟩ => ⟨a, h ha, b, h hb, r⟩
  refine ⟨fun ⟨u, hu, c⟩ => n u hu (mono (List.append_subset.mpr ⟨List.subset_append_left _ _,
    List.subset_append_of_subset_right _ (label_sub hu)⟩) (invalid_col (l := V.label u) (r u hu) fun v => c ⟨_, v⟩)), ?_⟩
  rintro ⟨u, hu, i, o, ho, a, ha, χ, e, h⟩
  refine n u hu (mono (List.append_subset.mpr ⟨List.append_subset.mpr ⟨List.subset_append_left _ _,
    List.subset_append_of_subset_right _ ?_⟩, List.subset_append_of_subset_right _ (label_sub hu)⟩) (charge_collides b h (r u hu)))
  have f := h.f
  obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.mp e
  have ow : o.wide ⊆ V.wide := fm (List.subset_append_right _ _) ho
  refine List.cons_subset.mpr ⟨ow (wide_nf f), List.append_subset.mpr ⟨(List.append_subset.mp ow).1, ?_⟩⟩
  cases a with
  | none => exact List.nil_subset _
  | some a => exact List.subset_append_of_subset_left _ (fm (f := fun b => P.kcalls (V.A b).vk (V.A b).uw)
      (List.subset_append_right _ _) (List.mem_range.mpr (ha a rfl)))
end View
end BindingLedger.Par
