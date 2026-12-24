import QuantumLedger.ValidKeyWitnesses
/-! The cases of the theorem on a measured view, in the form that the finders guess. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open Classical
namespace FlatLedger.Par.Key
variable {W : Type} {P : Par W}

/-- Two distinct calls of C, in range, agree under g. -/
def Col (G : Fm P) {B : Type} (g : W → B) (C : List P.Cl) : Prop :=
  ∃ a ∈ C, ∃ b ∈ C, G.In a ∧ G.In b ∧ a ≠ b ∧ g (P.h a) = g (P.h b)
theorem nocol {G : Fm P} {B} {g : W → B} {C} (h : ¬ Col G g C) : TapeTheorems.NoColl (fun c => g (P.h c)) (G.only C) :=
  fun a ha b hb e => by_contra fun ne =>
    h ⟨a, (G.mem_only.mp ha).1, b, (G.mem_only.mp hb).1, (G.mem_only.mp ha).2, (G.mem_only.mp hb).2, ne, e⟩
theorem W_col {S : KeyCall P} {u : Label S} {G : Fm P} (s : u.Sound G) {w ky} (r : Rel u.x u.q w) (g : w.Rng u.x.f)
    (c : KeyClause u w ky) (n : ¬ ValidKey u ky) : Col G id (w.calls u.x.f ++ u.calls) :=
  by_contra fun h => n (rel_gives_valid_key s r c (nocol h) (G.sub_only (calls_in s r g) (List.Subset.refl _)))

abbrev Item (P : Par W) := P.Mined × P.Ports
/-- A view with the ports (tg, ce) of each form and the finders' map from keys to witnesses. -/
structure KV (S : KeyCall P) where
  V : View P
  ex : Item P → W × S.Ce
  opn : Item P → P.K → Option P.Wit
namespace KV
variable {S : KeyCall P} (K : KV S) (k0 : P.K)
def label (u : Item P) : Label S :=
  ⟨stmt K.V.ch u.1.f, u.2, (K.ex u).1, (K.ex u).2, notes (pre K.V.ch u.1.f.l), F (pre K.V.ch u.1.f.l), True⟩
/-- The keys of a form; an absent form has the one key k0. -/
def key (o : Option (Item P)) (k : P.K) : Prop := o.elim (k = k0) fun u => (K.ex u).1 = S.tg k u.2.ν
/-- A valid key is opened to a witness in range; opens_exist shows that this can be met. -/
def Opens : Prop := ∀ u ∈ K.V.items, ∀ k, ValidKey (K.label u) k →
  ∃ w, K.opn u k = some w ∧ Rel (stmt K.V.ch u.1.f) u.2 w ∧ w.Rng u.1.f
noncomputable def calls (o : Option (Item P)) (k : P.K) : List P.Cl := o.elim [] fun u => (K.opn u k).elim [] (·.calls u.1.f)
def slots : List (Item P × ℕ) := K.V.items.flatMap fun u => (List.range u.1.f.sd.n).map (u, ·)
/-- Guess (slot, input or output): its form, and the first form that makes the value of its cm. -/
def slot (g : ℕ × Bool) : Option (Item P) := K.slots[g.1]?.map (·.1)
noncomputable def maker (g : ℕ × Bool) (k : P.K) : Option (Item P) := K.slots[g.1]?.bind fun z => (K.opn z.1 k).bind fun w =>
  K.V.items.find? fun u => (if g.2 then (w.op z.2).cm else P.com (w.ow z.2) z.1.1.f.sd.a z.2 (w.v' z.2)) ∈ u.1.f.cms
def Three : Prop := (∃ c ⊆ K.V.named, Sup K.V.ch c) ∨ Dbl K.V.ch K.V.named ∨ Dev K.V.A K.V.lg K.V.ch K.V.named
def Fls : Prop := ∃ u ∈ K.V.items, ∀ k, ¬ ValidKey (K.label u) k
def Two : Prop := ∃ i : ℕ, ∃ k k', K.key k0 K.V.items[i]? k ∧ K.key k0 K.V.items[i]? k' ∧ k ≠ k'
variable (G : Fm P) (ky : Option (Item P) → P.K)
def Only : Prop := ∀ o, (∀ u ∈ o, u ∈ K.V.items) → ∀ y, K.key k0 o y ↔ y = ky o
def CaseX2 : Prop := ∃ g : ℕ × Bool, g.1 < K.slots.length ∧ Col G P.cut (K.V.wide ++ K.calls (K.slot g) (ky (K.slot g)) ++
  K.calls (K.maker g (ky (K.slot g))) (ky (K.maker g (ky (K.slot g)))))
def CaseX1 (N : ℕ) : Prop := ∃ i < N, ∃ j < N, Col G id (K.V.wide ++ K.calls K.V.items[i]? (ky K.V.items[i]?) ++
  K.calls K.V.items[j]? (ky K.V.items[j]?))
variable {K G}
theorem sound (cl : K.V.Clean) (rg : K.V.Rng G) {u} (hu : u ∈ K.V.items) : (K.label u).Sound G := by
  have m := List.mem_map_of_mem (f := (·.1)) hu
  have ok := cl.valid.each _ m
  have rm := fun f => era_room (fun t => (load_pre K.V.ch u.1.f.l t).trans (cl.valid.room t)) f
  refine ⟨trivial, rg.forms _ m, (cl.tie u hu).a.trans_lt ((name_lt _).trans G.top), lt_of_le_of_lt (Nat.succ_le_succ
    (ix_le ok.since)) ok.eras, fun g y hy => View.filed_le cl g y ?_, lt_of_lt_of_eq (Nat.succ_pos _) ok.shape, rfl, rfl, fun β =>
    (notes_length _ (fun x hx => cl.valid.each x (mem_pre.mp hx).1) β).trans_le ((rm β).trans P.fitN), fun g =>
    lt_of_le_of_lt (Nat.div_le_div_right ((F_length _ g).trans_le (rm g))) P.fitF⟩
  obtain ⟨x, hx, h⟩ := mem_F.mp hy
  exact mem_F.mpr ⟨x, (mem_pre.mp hx).1, h⟩
theorem opens_exist (cl : K.V.Clean) (rg : K.V.Rng G) : ∃ o, Opens { K with opn := o } :=
  ⟨fun u _ => if h : ∃ w, Rel (stmt K.V.ch u.1.f) u.2 w ∧ w.Rng u.1.f then some h.choose else none, fun _ hu _ v =>
    have ex := (valid_key_gives_rel (sound cl rg hu) v).imp fun _ z => And.intro z.1 z.2.1
    ⟨_, dif_pos ex, ex.choose_spec⟩⟩
theorem first {α β : Type} (f : α → List β) (p : β → Bool) (q : α → Bool) : ∀ (l : List α) {m}, (∀ x ∈ l, q x = (f x).any p) →
    (l.flatMap f).find? p = some m → ∃ x, l.find? q = some x ∧ m ∈ f x
  | [], _, _, h => nomatch h
  | x :: l, m, e, h => by
    rw [List.flatMap_cons, List.find?_append] at h
    rw [List.find?_cons, e x List.mem_cons_self]
    cases c : (f x).find? p with
    | some y =>
      rw [c] at h; cases h
      rw [List.any_eq_true.mpr ⟨_, List.mem_of_find?_eq_some c, List.find?_some c⟩]
      exact ⟨x, rfl, List.mem_of_find?_eq_some c⟩
    | none =>
      rw [c] at h
      rw [List.any_eq_false.mpr (List.find?_eq_none.mp c)]
      exact first f p q l (fun y hy => e y (List.mem_cons_of_mem _ hy)) h
theorem not_cm {tr o a j v} : ∀ zs ht x, Call.cm o a j v ∉ P.pcalls tr ht x zs
  | [], _, _ => List.not_mem_nil
  | z :: zs, _, _ => fun h => (List.mem_cons.mp h).elim (by unfold up; split_ifs <;> nofun) (not_cm zs _ _)
theorem cm_calls {w : P.Wit} {f : P.Form} {o a j v} (h : Call.cm o a j v ∈ w.calls f) : ∃ i < f.sd.n, ∃ b : Bool,
    P.com o a j v = if b then (w.op i).cm else P.com (w.ow i) f.sd.a i (w.v' i) := by
  have y : ∀ i g, Call.cm o a j v ≠ w.ycall i g := fun i g => by unfold Wit.ycall; split_ifs <;> nofun
  simp only [Wit.calls, Wit.inCalls, kcalls, Plan.calls, Opening.calls, rcall, List.mem_append, List.mem_cons, List.mem_flatMap,
    List.mem_map, List.mem_range, List.not_mem_nil, reduceCtorEq, not_cm, y, false_or, or_false, and_false, exists_false] at h
  obtain ⟨i, hi, h | h⟩ := h <;> cases h
  exacts [⟨i, hi, true, rfl⟩, ⟨_, hi, false, rfl⟩]

theorem cases (cl : K.V.Clean) (rg : K.V.Rng G) (op : K.Opens) {N} (N0 : 0 < N) (hN : K.V.items.length ≤ N) (h : K.Three) :
    Col G P.bits K.V.short ∨ K.Fls ∨ K.Two k0 ∨ ∃ ky, K.Only k0 ky ∧ (K.CaseX2 G ky ∨ K.CaseX1 G ky N) := by
  refine or_iff_not_imp_left.mpr fun s1 => or_iff_not_imp_left.mpr fun nf => or_iff_not_imp_left.mpr fun n2 => ?_
  have : ∀ u : Item P, ∃ k, u ∈ K.V.items → ValidKey (K.label u) k := fun u => by
    by_contra c; push Not at c; exact nf ⟨u, (c k0).1, fun k => (c k).2⟩
  choose kk hk using this
  have : ∀ u ∈ K.V.items, ∃ w, K.opn u (kk u) = some w ∧ Rel (stmt K.V.ch u.1.f) u.2 w ∧ w.Rng u.1.f := fun u hu =>
    op u hu _ (hk u hu)
  refine ⟨fun o => o.elim k0 kk, fun o ho y => ?_, or_iff_not_imp_left.mpr fun x2 => by_contra fun x1 => ?_⟩
  · cases o with
    | none => rfl
    | some u =>
      have k := (hk u (ho u rfl)).choose_spec.1.1
      obtain ⟨i, hi⟩ := List.getElem?_of_mem (ho u rfl)
      exact ⟨fun c => by_contra fun ne => n2 ⟨i, y, kk u, hi ▸ c, hi ▸ k, ne⟩, fun e => e ▸ k⟩
  choose w ho hr using this
  let ws := K.V.items.attach.map fun u => w u.1 u.2
  have zp : K.V.ch.zip ws = K.V.items.attach.map fun u => (u.1.1, w u.1 u.2) := by
    rw [View.ch, ← List.attach_map_val, List.zip_map']
  have hw : K.V.WitsR ws := by
    rw [View.WitsR, List.forall₂_map_right_iff]
    conv => enter [2]; rw [← List.attach_map_subtype_val K.V.items]
    exact List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun u _ => hr u.1 u.2)
  have cs : ∀ u hu, K.calls (some u) (kk u) = (w u hu).calls u.1.f := fun u hu => by simp only [calls, ho u hu, Option.elim]
  have mem : ∀ c ∈ K.V.all ws, c ∈ K.V.wide ∨ ∃ u hu, c ∈ (w u hu).calls u.1.f := fun c hc =>
    (List.mem_append.mp hc).imp_right fun h => by
      obtain ⟨z, hz, h⟩ := List.mem_flatMap.mp h
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp (zp ▸ hz)
      exact ⟨_, u.2, h⟩
  obtain ⟨i1, i2⟩ := Fm.all_in cl rg hw
  have := three cl hw.wits (nocol (G := G) (g := id) (C := K.V.all ws) ?_) ?_ (nocol s1) (G.sub_only i1 (List.Subset.refl _))
    (G.sub_only i2 (List.Subset.refl _))
  · exact h.elim (fun ⟨c, a, b⟩ => this.1 c a b) fun h => h.elim this.2.1 this.2.2
  · have idx : ∀ c ∈ K.V.all ws, ∃ i < N, c ∈ K.V.wide ∨ c ∈ K.calls K.V.items[i]? (K.V.items[i]?.elim k0 kk) := fun c hc => by
      rcases mem c hc with h | ⟨u, hu, h⟩
      · exact ⟨0, N0, .inl h⟩
      · obtain ⟨i, hi⟩ := List.getElem?_of_mem hu
        exact ⟨i, (List.getElem?_eq_some_iff.mp hi).1.trans_le hN, .inr (by rw [hi]; exact cs u hu ▸ h)⟩
    rintro ⟨a, ha, b, hb, r⟩
    obtain ⟨i, hi, ha⟩ := idx a ha
    obtain ⟨j, hj, hb⟩ := idx b hb
    exact x1 ⟨i, hi, j, hj, a, by simp only [List.mem_append]; tauto, b, by simp only [List.mem_append]; tauto, r⟩
  · rintro ⟨o, a, j, v, hc, m, hm, ne⟩
    obtain ⟨hc, rc⟩ := G.mem_only.mp hc
    have em := List.find?_some hm
    replace em := of_decide_eq_true em
    rw [makers, zp, List.flatMap_map] at hm
    obtain ⟨⟨y, hy⟩, fy, my⟩ := first _ _ (fun u : {x // x ∈ K.V.items} => decide (P.com o a j v ∈ u.1.1.f.cms)) _ (fun u _ => by
      rw [show u.1.1.f.cms = _ from (hr u.1 u.2).1.outs, Bool.eq_iff_iff]; simp [com, stmt]
      exact exists_congr fun _ => and_congr_right fun _ => decide_eq_true_iff.symm) hm
    replace fy : K.V.items.find? (fun u => decide (P.com o a j v ∈ u.1.f.cms)) = some y := by
      rw [← List.attach_map_subtype_val K.V.items, List.find?_map]; exact congrArg (Option.map _) fy
    obtain ⟨j', hj', rfl⟩ := List.mem_map.mp my
    have mc : Call.cm ((w y hy).ow j') y.1.f.sd.a j' ((w y hy).v' j') ∈ (w y hy).calls y.1.f :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨j', hj', by simp [Wit.inCalls]⟩)
    have rm := i1 _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, zp ▸ List.mem_map_of_mem (List.mem_attach _ ⟨y, hy⟩), mc⟩))
    have fin : ∀ u hu, ∀ i < u.1.f.sd.n, ∀ b : Bool, P.com o a j v = (if b then ((w u hu).op i).cm else
        P.com ((w u hu).ow i) u.1.f.sd.a i ((w u hu).v' i)) → Call.cm o a j v ∈ K.V.wide ++ (w u hu).calls u.1.f → False :=
      fun u hu i hi b e c => by
        obtain ⟨g, hg⟩ := List.getElem?_of_mem (l := K.slots) (a := (u, i))
          (List.mem_flatMap.mpr ⟨u, hu, List.mem_map_of_mem (List.mem_range.mpr hi)⟩)
        refine x2 ⟨(g, b), (List.getElem?_eq_some_iff.mp hg).1, ?_⟩
        simp only [slot, maker, hg, Option.map_some, Option.elim, Option.bind_some, ho u hu, ← e, fy, cs u hu, cs y hy]
        exact ⟨_, List.mem_append_right _ mc, _, List.mem_append_left _ c, rm, rc, ne, em⟩
    rcases mem _ hc with h | ⟨u, hu, h⟩
    · exact fin y hy j' (List.mem_range.mp hj') false em.symm (List.mem_append_left _ h)
    · obtain ⟨i, hi, b, e⟩ := cm_calls h
      exact fin u hu i hi b e (List.mem_append_right _ h)
end KV
end FlatLedger.Par.Key
