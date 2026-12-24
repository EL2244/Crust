import QuantumLedger.DummySearch
/-! Every listed call has its numbers in range. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace BindingLedger.Par
variable {W : Type} {P : Par W}

/-- The numbers and lists of a call fit their fields. -/
def Rng : P.Cl → Prop
  | .cm _ _ a j x => a ≤ P.top ∧ j < 256 ∧ x < 2 ^ 51
  | .nf _ _ f => f < 2 ^ P.dE
  | .dm _ f => f < 2 ^ P.dE
  | .na B _ _ _ n => B.2.2.length = n ∧ n ≤ 16
  | .tx s => Fmt s
  | .pd _ a => a ≤ P.top
  | .w1 _ _ i => i < 16
  | .w2 _ _ i => i < 16
  | .nd _ ht _ _ => ht ≤ P.dE + P.dN + P.dF
  | .fl a b c d => a ≤ P.top ∧ b ≤ P.top ∧ c ≤ P.top ∧ d ≤ P.top
  | _ => True
def AllIn (C : List P.Cl) : Prop := ∀ c ∈ C, Rng c
/-- Two distinct calls of C, in range, agree under the cut g. -/
def Col {B : Type} (g : W → B) (C : List P.Cl) : Prop :=
  ∃ a ∈ C, ∃ b ∈ C, Rng a ∧ Rng b ∧ a ≠ b ∧ g (P.h a) = g (P.h b)
theorem noColl {B : Type} {g : W → B} {C : List P.Cl} (h : AllIn C) (n : ¬ Col g C) : TapeTheorems.NoColl (fun c => g (P.h c)) C :=
  fun a ha b hb e => by_contra fun ne => n ⟨a, ha, b, hb, h a ha, h b hb, ne, e⟩

theorem AllIn.app {C D : List P.Cl} (h : AllIn C) (h' : AllIn D) : AllIn (C ++ D) := List.forall_mem_append.mpr ⟨h, h'⟩
theorem AllIn.cons {c} {D : List P.Cl} (h : Rng c) (h' : AllIn D) : AllIn (c :: D) := List.forall_mem_cons.mpr ⟨h, h'⟩
theorem AllIn.nil : AllIn ([] : List P.Cl) := fun _ h => nomatch h
theorem AllIn.fm {α : Type} {l : List α} {f : α → List P.Cl} (h : ∀ x ∈ l, AllIn (f x)) : AllIn (l.flatMap f) :=
  fun c hc => let ⟨x, hx, m⟩ := List.mem_flatMap.mp hc; h x hx c m
theorem AllIn.map {α : Type} {l : List α} {f : α → P.Cl} (h : ∀ x ∈ l, Rng (f x)) : AllIn (l.map f) :=
  List.forall_mem_map.mpr h
theorem tcalls_in (tr lf) : ∀ d p, d ≤ P.dE + P.dN + P.dF → AllIn (P.tcalls tr lf d p)
  | 0, _, _ => .nil
  | d+1, _, h => .cons h (.app (tcalls_in tr lf d _ (by omega)) (tcalls_in tr lf d _ (by omega)))
theorem pcalls_in (tr) : ∀ zs ht x, ht + List.length zs ≤ P.dE + P.dN + P.dF → AllIn (P.pcalls tr ht x zs)
  | [], _, _, _ => .nil
  | z :: zs, ht, x, h => by
    rw [List.length_cons] at h
    exact .cons (by unfold up; split_ifs <;> (unfold Rng; omega)) (pcalls_in tr zs _ _ (by omega))
theorem hcalls_in {hs : List P.Mined} (h : ∀ g, ∀ y ∈ F hs g, y ≤ P.top) (e) : AllIn (hcalls hs e) :=
  .app (tcalls_in _ _ _ _ (by omega)) (.fm fun g _ => .app (tcalls_in _ _ _ _ (by omega))
    (.map fun _ _ => ⟨key_le _ (h g) _, key_le _ (h g) _, key_le _ (h g) _, key_le _ (h g) _⟩))
theorem cmCalls_in {Z : List P.Item} (v : ∀ y ∈ Z, y.1.f.sd.n ≤ 256) (t : ∀ y ∈ Z, Tie y.1.f y.2) : AllIn (cmCalls Z) :=
  .map fun _ hz => let ⟨a, b⟩ := mem_leaves.mp hz; ⟨(t _ a).a.trans_le (P.fmt_lt _).le, b.trans_le (v _ a), (t _ a).x _ b⟩
theorem label_in {l : P.Label} (s : l.Sound) : AllIn l.calls := .app (hcalls_in s.wide.2 _) (cmCalls_in s.wide.1 s.tie)
theorem op_in {o : P.Opening} (h : o.Fits) : AllIn o.calls :=
  .cons trivial (.cons ⟨h.2.1, h.2.2, msk_lt _ _⟩ (.cons trivial (.cons trivial .nil)))
theorem charge_in {l : P.Label} {χ s} (h : Ref s l χ) : AllIn χ.calls :=
  .cons h.f (.app (op_in h.fits) (by cases χ.key; exacts [.nil, .cons trivial (.cons trivial .nil)]))
theorem wit_in {x q} {w : P.Wit} (r : Rel x q w) (e : P.ix x.f.l + 1 < 2 ^ P.dE) : AllIn (w.calls x.f) := by
  have y : ∀ i g, g < 2 ^ P.dE → Rng (w.ycall i g) := fun i g h => by unfold Wit.ycall; split_ifs <;> exact h
  refine .app (.cons trivial (.cons trivial .nil)) (.fm fun i hi => .app (.cons (y _ _ (by omega)) (.cons (y _ _ e) .nil)) ?_)
  have hi := List.mem_range.mp hi
  split_ifs with hr
  · refine .app (.app (op_in (r.fits i hi hr)) (pcalls_in _ _ _ _ (by have := (r.path i hi hr).2.1; omega))) (.fm fun g hg => ?_)
    obtain ⟨-, a, b, -⟩ := r.read i hi hr g (by simpa using (List.mem_filter.mp hg).2)
      (List.mem_range.mp (List.mem_filter.mp hg).1)
    exact .cons a (pcalls_in _ _ _ _ (by omega))
  · exact .nil
theorem wide_in {V : View P} (cl : V.Clean) : AllIn V.wide := by
  refine .app (.app (.app (.fm fun x _ => hcalls_in (fun g y hy => F_top cl.valid.each cl.tie g y ?_) _)
    (cmCalls_in (fun y hy => (cl.valid.each _ (List.mem_map_of_mem hy)).fmt.few.trans (by norm_num)) cl.tie)) (.fm fun _ _ => .cons trivial (.cons trivial .nil)))
    (.fm fun o ho => .app (op_in (cl.fits o ho)) (.map fun _ h => List.mem_range.mp h))
  obtain ⟨x, hx, h⟩ := mem_F.mp hy
  exact mem_F.mpr ⟨x, (mem_pre.mp hx).1, h⟩
theorem short_in {V : View P} (cl : V.Clean) : AllIn V.short := by
  refine .app (.app (.fm fun u hu => ?_) (.fm fun z hz => ?_)) (.fm fun _ _ => .map fun _ _ => trivial)
  · have f := (cl.valid.each _ (List.mem_map_of_mem hu)).fmt
    exact .app (.cons f (.cons ⟨(cl.tie u hu).len, f.few⟩ .nil)) (.fm fun _ _ => .cons trivial (.cons trivial .nil))
  · exact .cons ((cl.approved z hz).fmt _) (.cons ⟨by simp [Plan.B, Req.plan], (cl.approved z hz).few⟩ .nil)
theorem job_in {V : View P} {J : Job P} {Rev} (h : J.Premise V Rev) : AllIn (J.wide V) ∧ AllIn (J.short V) := by
  have := ix_le (P := P) h.ready.since
  have := h.eras
  exact ⟨.fm fun _ _ => .fm fun _ _ => .cons (by unfold Rng; omega) (.cons (by unfold Rng; omega) .nil), .map fun _ _ => trivial⟩
end BindingLedger.Par
