import QuantumLedger.TreesAndOpenings
/-! What ONE witness gives: its word passes Val, and its form passes the clear tests. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace BindingLedger.Par
variable {W : Type} {P : Par W}

theorem mem_notes {ch : List P.Mined} {c β} : c ∈ notes ch β ↔ ∃ y ∈ ch, P.era y.t = β ∧ c ∈ y.f.cms := by
  simp [notes, and_assoc]
theorem mem_slots {ch : List P.Mined} {s} : s ∈ slots ch ↔ ∃ y ∈ ch, ∃ i < y.f.sd.n, y.slot i = s := by
  simp [slots, Mined.slots]
theorem mem_F {ch : List P.Mined} {x f} :
    x ∈ F ch f ↔ ∃ y ∈ ch, ∃ i < y.f.sd.n, P.era y.t = f ∧ P.filed (y.slot i) = x := by
  simp only [F, List.mem_map, List.mem_filter, mem_slots, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨⟨y, hy, i, hi, rfl⟩, e⟩, rfl⟩; exact ⟨y, hy, i, hi, e, rfl⟩
  · rintro ⟨y, hy, i, hi, e, rfl⟩; exact ⟨_, ⟨⟨y, hy, i, hi, rfl⟩, e⟩, rfl⟩
theorem mem_pre {ch : List P.Mined} {l y} : y ∈ pre ch l ↔ y ∈ ch ∧ y.t < l := by simp [pre]
theorem name_pos (y : W) : 0 < P.name y := P.fmt_pos _
theorem name_lt (y : W) : P.name y < P.top := P.fmt_lt _

theorem fm {α β : Type} {l : List α} {f : α → List β} {D : List β} (h : l.flatMap f ⊆ D) {x} (hx : x ∈ l) : f x ⊆ D :=
  fun _ hc => h (List.mem_flatMap.mpr ⟨x, hx, hc⟩)
theorem mem_leaves {Z : List P.Item} {z : P.Leaf} : z ∈ leaves Z ↔ z.1 ∈ Z ∧ z.2 < z.1.1.f.sd.n := by
  simp only [leaves, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun ⟨y, hy, j, hj, e⟩ => e ▸ ⟨hy, hj⟩, fun h => ⟨z.1, h.1, z.2, h.2, rfl⟩⟩
theorem mem_upto {Z : List P.Item} {l y} : y ∈ upto Z l ↔ y ∈ Z ∧ y.1.t < l := by simp only [upto, List.mem_filter, decide_eq_true_eq]
theorem chain_upto (Z : List P.Item) (l) : chain (upto Z l) = pre (chain Z) l := by
  simp only [chain, upto, pre, List.filter_map]; rfl
theorem cms_eq {Z : List P.Item} (t : ∀ y ∈ Z, Tie y.1.f y.2) : (chain Z).flatMap (·.f.cms) = (leaves Z).map (·.cm) := by
  rw [List.flatMap_map, leaves, List.map_flatMap]
  exact List.flatMap_congr fun y hy => by rw [(t y hy).outs, List.map_map]; rfl
theorem note_leaf {Z : List P.Item} (t : ∀ y ∈ Z, Tie y.1.f y.2) {c β} :
    c ∈ notes (chain Z) β ↔ ∃ z ∈ leaves Z, P.era z.1.1.t = β ∧ z.cm = c := by
  rw [mem_notes]
  constructor
  · rintro ⟨x, hx, e, hc⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rw [(t y hy).outs] at hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    exact ⟨(y, j), mem_leaves.mpr ⟨hy, List.mem_range.mp hj⟩, e, rfl⟩
  · rintro ⟨z, hz, e, rfl⟩
    obtain ⟨a, b⟩ := mem_leaves.mp hz
    exact ⟨_, List.mem_map_of_mem a, e, by rw [(t _ a).outs]; exact List.mem_map_of_mem (List.mem_range.mpr b)⟩
theorem F_pre {ch : List P.Mined} {l g x} (h : g < P.ix l) (hm : x ∈ F ch g) : x ∈ F (pre ch l) g := by
  obtain ⟨y, hy, j, hj, e1, e2⟩ := mem_F.mp hm
  exact mem_F.mpr ⟨y, mem_pre.mpr ⟨hy, lt_of_era (P := P) (by omega)⟩, j, hj, e1, e2⟩
theorem leaf_spec {Ω : P.Omega} {Z q i z} (h : Ω.leaf Z q i = some z) : z ∈ leaves Z ∧ P.cw (some z.cm) = Ω.c q i :=
  ⟨List.mem_of_find?_eq_some h, by have := List.find?_some h; exact @of_decide_eq_true _ (P.dW _ _) this⟩
theorem leaf_of {Ω : P.Omega} {Z q i z} (nd : ¬ Rep Z) (hz : z ∈ leaves Z) (e : P.cw (some z.cm) = Ω.c q i) :
    Ω.leaf Z q i = some z := by
  cases h : Ω.leaf Z q i with
  | none => exact absurd (@decide_eq_true _ (P.dW _ _) e) (List.find?_eq_none.mp h z hz)
  | some z' =>
    obtain ⟨a, b⟩ := leaf_spec h
    exact congrArg _ (List.inj_on_of_nodup_map (not_not.mp nd) a hz (Option.some.inj (cw_inj (b.trans e.symm))))
theorem leaf_op {C} (nc : NC P C) {Z} (hZ : cmCalls Z ⊆ C) {z} (hz : z ∈ leaves Z) {o : P.Opening} (ho : o.calls ⊆ C)
    (e : z.cm = o.cm) : z.op = o.op :=
  (ccall_inj (nc _ (hZ (List.mem_map_of_mem hz)) _ (ho (by simp [Opening.calls])) e)).1

theorem tieOf_spec {Z : List P.Item} {z c} (hz : z ∈ leaves Z) (e : z.cm = P.cut (P.h c)) :
    ∃ y ∈ leaves Z, y.cm = P.cut (P.h c) ∧ tieOf Z c = some y.call := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((List.find?_isSome (xs := leaves Z)
    (p := fun y => decide (y.cm = P.cut (P.h c)))).mpr ⟨z, hz, decide_eq_true e⟩)
  have m := List.find?_some hy
  exact ⟨y, List.mem_of_find?_eq_some hy, of_decide_eq_true m, congrArg (Option.map _) hy⟩

section one
variable {hs : List P.Mined} {f : P.Form} {q : P.Ports} {w : P.Wit} {C : List P.Cl} (r : Rel (onto hs f) q w)
  (nc : NF P C) (hw : w.calls f ⊆ C) (hh : hcalls hs (P.ix f.l) ⊆ C) {i : ℕ} (hi : i < f.sd.n) (hr : (w.ins i).real = true)
include hw hi in
theorem inSub : w.inCalls f i ⊆ C := fm (List.append_subset.mp hw).2 (List.mem_range.mpr hi)
include hw hi hr in
theorem opSub : (w.op i).calls ⊆ C := by
  have := inSub hw hi
  simp only [Wit.inCalls, hr, if_true, List.append_subset] at this
  exact this.2.1.1
include r nc hw hh hi hr
theorem w_leaf : (w.op i).cm ∈ notes hs (w.ins i).β := by
  obtain ⟨a, b, c⟩ := r.path i hi hr
  have := inSub hw hi
  simp only [Wit.inCalls, hr, if_true, List.append_subset] at this
  exact leaf_sound nc hs _ _ a _ b c this.2.1.2 (List.append_subset.mp hh).1
theorem w_gap {g} (h0 : (w.ins i).β ≤ g) (h1 : g < P.ix f.l) : (w.op i).nf g ∉ F hs g := by
  obtain ⟨a, -, b, c⟩ := r.read i hi hr g h0 h1
  simp only [onto, List.getElem?_map, List.getElem?_range h1, Option.map_some, Option.some.injEq] at c
  have := inSub hw hi
  simp only [Wit.inCalls, hr, if_true, List.append_subset] at this
  exact read_sound nc (F hs g) _ _ a b c.symm (fm this.2.2 (x := g) (by simp [h0, h1]))
    (fm (List.append_subset.mp hh).2 (List.mem_range.mpr h1))
end one

/-- A witness over the history Z has a word that passes Val, off collisions. BIND is not used. -/
theorem val_of_rel {Z : List P.Item} (t : ∀ y ∈ Z, Tie y.1.f y.2) {f : P.Form} {q w C} (n0 : 0 < f.sd.n)
    (r : Rel (onto (chain Z) f) q w) (nc : NF P C)
    (hw : w.calls f ⊆ C) (hh : hcalls (chain Z) (P.ix f.l) ⊆ C) (nd : ¬ Rep Z)
    (hop : ∀ i < f.sd.n, (w.ins i).real = true → ∀ z ∈ leaves Z, z.cm = (w.op i).cm → z.op = (w.op i).op) :
    Val0 Z f q w.omega := by
  obtain ⟨rc, rn⟩ := plan_read (θ := w.omega.θ) r.B rfl
  replace rn : w.omega.nums q = (w.w, w.cap, w.lmax) := rn r.cap r.wlt r.lmx
  have real : ∀ i < f.sd.n, (w.ins i).real = true → ∃ z, w.omega.leaf Z q i = some z ∧ z.op = (w.op i).op ∧
      z.cm = (w.op i).cm ∧ P.era z.1.1.t = (w.ins i).β := fun i hi hr => by
    obtain ⟨z, hz, a, b⟩ := (note_leaf t).mp (w_leaf r nc hw hh hi hr)
    exact ⟨z, leaf_of nd hz (by rw [Omega.c, rc i hi, b]; simp [Wit.plan, Wit.c, hr]), hop i hi hr z hz b, b, a⟩
  have back : ∀ i < f.sd.n, ∀ z, w.omega.leaf Z q i = some z → (w.ins i).real = true ∧ z.op = (w.op i).op ∧
      z.cm = (w.op i).cm ∧ P.era z.1.1.t = (w.ins i).β := fun i hi z h => by
    have c := cw_inj ((leaf_spec h).2.trans (rc i hi))
    simp only [Wit.plan, Wit.c] at c
    split_ifs at c with hr
    obtain ⟨z', a, b⟩ := real i hi hr
    obtain rfl := Option.some.inj (h.symm.trans a)
    exact ⟨hr, b⟩
  have vo : ∀ j < f.sd.n, w.omega.vout q j = w.v' j := fun j hj => by
    obtain ⟨-, a, b⟩ := r.outs j hj
    rw [Omega.vout, a]; exact unm_msk b _
  refine ⟨congrArg Prod.fst r.B, fun i hi ne => ?_, fun i hi z h => ?_, fun i hi z h => ?_, fun i hi z h hp => ?_,
    fun i hi z h g g0 g1 => ?_, fun j hj => (r.outs j hj).1, ?_, by rw [rn]; exact r.fee, by rw [rn]; exact r.cap,
    by rw [rn]; exact r.wlt, by rw [rn]; exact r.last, ?_⟩
  · cases hr : (w.ins i).real with
    | false => exact absurd (by rw [Omega.c, rc i hi]; simp [Wit.plan, Wit.c, hr, cw]) ne
    | true => obtain ⟨z, a, -⟩ := real i hi hr; rw [a]; rfl
  · rw [(back i hi z h).2.1]; exact (w.op i).opens
  · obtain ⟨hr, -, a, -⟩ := back i hi z h
    rw [r.y0 i hi, a]; simp only [Wit.ycall, hr, if_true]; rfl
  · obtain ⟨hr, -, a, -⟩ := back i hi z h
    rw [r.y1 i hi, a]; simp only [Wit.ycall, hr, if_true, onto, hp]; rfl
  · obtain ⟨hr, -, a, b⟩ := back i hi z h
    rw [a]; exact w_gap r nc hw hh hi hr (b ▸ g0) g1
  · rw [rn, vo 0 n0]; exact r.chg
  · rw [rn, Finset.sum_congr rfl fun j hj => vo j (Finset.mem_Ico.mp hj).2]
    refine Eq.trans (congrArg _ (Finset.sum_congr rfl fun i hi => ?_)) r.bal
    have hi := Finset.mem_range.mp hi
    unfold Omega.vin
    cases h : w.omega.leaf Z q i with
    | none =>
      refine (r.dummy i hi (Bool.eq_false_iff.mpr fun hr => ?_)).symm
      obtain ⟨z, a, -⟩ := real i hi hr
      cases h.symm.trans a
    | some z =>
      obtain ⟨hr, a, -⟩ := back i hi z h
      simp only [Option.elim, a]
      exact unm_msk (r.fits i hi hr).1 _

/-- Any charge with Ref and any witness collide. -/
theorem not_ref (b : P.Bind) {l : P.Label} {χ : P.Charge} {w C s} (r : Rel l.x l.q w) (nc : NF P C) (hw : w.calls l.x.f ⊆ C)
    (hl : l.calls ⊆ C) (hχ : χ.calls ⊆ C) (hop : (w.ins χ.i).real = true → (w.op χ.i).cm = χ.o.cm →
      (s = true → tieOf l.Z (P.ccall χ.o.op χ.o.a χ.o.j) = some (P.ccall χ.o.op χ.o.a χ.o.j)) → (w.op χ.i).op = χ.o.op) :
    ¬ Ref s l χ := by
  rintro ⟨sd, hi, hd, hf, -, y, bad⟩
  have hh := (List.append_subset.mp hl).1
  have ys := (List.append_subset.mp (inSub hw hi)).1
  simp only [Charge.calls, List.cons_append, List.cons_subset, List.append_subset] at ys hχ
  have yd : ∀ d ≤ (P.pb l.x.f.l).toNat, w.ycall χ.i (P.ix l.x.f.l + d) ∈ C ∧
      l.q.y d χ.i = P.h (w.ycall χ.i (P.ix l.x.f.l + d)) := fun d hd => by
    rcases Nat.eq_zero_or_pos d with rfl | c
    · exact ⟨ys.1, r.y0 _ hi⟩
    · cases hp : P.pb l.x.f.l with
      | false => simp [hp] at hd; omega
      | true =>
        obtain rfl : d = 1 := by simp [hp] at hd; omega
        exact ⟨ys.2.1, (r.y1 _ hi).trans (if_pos hp)⟩
  have e := nc.full (yd _ hd).1 hχ.1 ((yd _ hd).2.symm.trans y)
  unfold Wit.ycall at e
  split_ifs at e with hr
  obtain ⟨ek, ec, ef⟩ := Call.nf.inj e
  have ey : ∀ g, P.h (.nf (w.op χ.i).kx (w.op χ.i).cm g) = χ.o.y g := fun g => by rw [ek, ec]; rfl
  have r' := sd.roots ▸ r
  have lf := ec ▸ w_leaf r' nc hw hh hi hr
  rcases bad with (c | ⟨d, hd, c⟩) | (c | ⟨β, -, mx, g, g0, g1, hm⟩) | ⟨θ, -, t, c⟩ | ⟨k, hk, kd, c, td⟩
  · exact c ef.symm
  · exact c (by rw [(yd d hd).2, ← ey, Wit.ycall, if_pos hr])
  · exact c ⟨_, lf⟩
  · exact w_gap r' nc hw hh hi hr ((mx _ lf).trans g0) g1 (by rwa [Opening.nf, ← ey] at hm)
  · refine c (((plan_read r.B (b _ _ _ (t.symm.trans (congrArg Prod.fst r.B)))).1 _ hi).trans ?_)
    simp [Wit.plan, Wit.c, hr, ec]
  · have s1 := opSub hw hi hr
    have s2 := hχ.2.1
    have k1 := (List.append_subset.mp hw).1
    have k2 := hχ.2.2
    simp only [Opening.calls, kcalls, List.cons_subset, hk, Option.elim] at s1 s2 k1 k2
    have e0 := Call.ak.inj (nc.full s1.1 s2.1 (same_ak b (hop hr ec td)))
    have e1 := Call.kd.inj (nc.full k1.2.1 k2.2.1 (e0.2.trans kd))
    have e2 := Call.vk.inj (nc.full k1.1 k2.1 e1.1)
    have ep : (w.op χ.i).pad l.q.ν χ.i = χ.o.pad l.q.ν χ.i := by rw [Opening.pad, ek, e0.1]; rfl
    refine c ?_
    rw [readSig, r.wr _ hi hr, r.ct, ep, P.xor_cancel, P.sxor_cancel, ← e2]; exact r.ver

theorem F_top {Z : List P.Item} (v : ∀ x ∈ chain Z, x.Ok) (t : ∀ y ∈ Z, Tie y.1.f y.2) (g) : ∀ y ∈ F (chain Z) g, y ≤ P.top := by
  intro y hy
  obtain ⟨x, hx, i, hi, -, rfl⟩ := mem_F.mp hy
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
  have ti := t it hit
  unfold filed; split_ifs
  · exact (ti.n0 i hi).trans_le (name_lt _).le
  · cases hp : P.pb it.1.f.l with
    | false => exact ((v _ hx).one hp i hi).trans_le (Nat.zero_le _)
    | true => exact (ti.n1 hp i hi).trans_le (name_lt _).le
theorem Mined.Ok.ix {x : P.Mined} (h : x.Ok) : P.ix x.f.l + 1 < 2 ^ P.dE := by
  have := ix_le (P := P) h.since; have := h.eras; omega
/-- All labels of an accepted chain are sound. -/
theorem View.Clean.sound {V : View P} (cl : V.Clean) {u} (hu : u ∈ V.items) : (V.label u).Sound := by
  have ok := fun y (hy : y ∈ V.items) => cl.valid.each _ (List.mem_map_of_mem hy)
  have t := fun y (hy : y ∈ upto V.items u.1.f.l) => cl.tie y (mem_upto.mp hy).1
  refine ⟨trivial, (ok u hu).fmt, (ok u hu).ix, t, congrArg (onto · u.1.f) (chain_upto _ _).symm,
    fun y hy => (ok y (mem_upto.mp hy).1).fmt.few.trans (by norm_num), F_top (fun x hx => ?_) t⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact ok y (mem_upto.mp hy).1
/-- What an unflagged slot that shows a name of o meets. -/
structure View.Right (V : View P) (u : P.Item) (i : ℕ) (o : P.Opening) (b : Option ℕ) : Prop where
  y0 : u.2.y0 i = o.y (P.ix u.1.f.l)
  y1 : P.pb u.1.f.l = true → u.2.y1 i = o.y (P.ix u.1.f.l + 1)
  leaf : ∃ β, o.cm ∈ notes (pre V.ch u.1.f.l) β ∧ ∀ g, β ≤ g → g < P.ix u.1.f.l → o.nf g ∉ F V.ch g
  logged : ∀ z ∈ V.lg, P.tid u.1.f.sd = P.tid (z.2.sd (V.A z.1)) → (z.2.plan (V.A z.1)).c i = some o.cm
  ver : ∀ a, b = some a → o.kd = (V.A a).kd → P.Ver (V.A a).vk (P.tid u.1.f.sd) (readSig o u.2 i)

theorem wide_nf {o : P.Opening} {g} (hg : g < 2 ^ P.dE) : Call.nf o.kx o.cm g ∈ o.wide :=
  List.mem_append_right _ (List.mem_map_of_mem (f := fun f => Call.nf o.kx o.cm f) (List.mem_range.mpr hg))
theorem short_nm {o : P.Opening} {g} (hg : g < 2 ^ P.dE) : Call.nm (o.y g) ∈ o.short :=
  List.mem_map_of_mem (f := fun f => Call.nm (o.y f)) (List.mem_range.mpr hg)

/-- The clear calls of a view, free of collisions. -/
structure Clear (V : View P) (C C1 : List P.Cl) : Prop where
  cl : V.Clean
  nc : NC P C
  ns : NS P C1
  wide : V.wide ⊆ C
  short : V.short ⊆ C1
namespace Clear
variable {V : View P} {C C1 : List P.Cl} (X : Clear V C C1)
include X
theorem ok {u} (hu : u ∈ V.items) : u.1.Ok := X.cl.valid.each _ (List.mem_map_of_mem hu)
theorem parts : (∀ u ∈ V.items, hcalls (pre V.ch u.1.f.l) (P.ix u.1.f.l) ⊆ C) ∧ cmCalls V.items ⊆ C ∧
    (∀ b < V.U, P.kcalls (V.A b).vk (V.A b).uw ⊆ C) ∧ (∀ o ∈ V.named, o.wide ⊆ C ∧ o.short ⊆ C1) ∧
    (∀ u ∈ V.items, tieCalls u.1.f u.2 ⊆ C1) ∧ ∀ z ∈ V.lg, [.tx (z.2.sd (V.A z.1)), z.2.acall (V.A z.1)] ⊆ C1 := by
  have a := X.wide
  have b := X.short
  simp only [View.wide, View.short, List.append_subset] at a b
  exact ⟨fun u hu => fm a.1.1.1 (List.mem_map_of_mem hu), a.1.1.2, fun b hb => fm a.1.2 (List.mem_range.mpr hb),
    fun o ho => ⟨fm a.2 ho, fm b.2 ho⟩, fun u hu => fm b.1.1 hu, fun z hz => fm b.1.2 hz⟩
theorem calls {o} (ho : o ∈ V.named) : o.calls ⊆ C := (List.append_subset.mp (X.parts.2.2.2.1 o ho).1).1
theorem same_m {u} (hu : u ∈ V.items) {s} (hs : Call.tx s ∈ C1) (em : P.tid u.1.f.sd = P.tid s) : u.1.f.sd = s :=
  Call.tx.inj (X.ns (.tx u.1.f.sd) (X.parts.2.2.2.2.1 u hu (by simp [tieCalls])) _ hs (congrArg P.fmt em))
theorem same_a {u} (hu : u ∈ V.items) {c} (hc : c ∈ C1) (e : u.1.f.sd.a = P.bits (P.h c)) : acall u.1.f u.2 = c :=
  X.ns _ (X.parts.2.2.2.2.1 u hu (by simp [tieCalls])) _ hc ((X.cl.tie u hu).a.symm.trans e)
/-- A logged m fixes the signed data and the ports under a, in the clear. -/
theorem logged {u} (hu : u ∈ V.items) {z} (hz : z ∈ V.lg) (em : P.tid u.1.f.sd = P.tid (z.2.sd (V.A z.1))) :
    u.1.f.sd = z.2.sd (V.A z.1) ∧ acall u.1.f u.2 = z.2.acall (V.A z.1) := by
  have h := X.parts.2.2.2.2.2 z hz
  have sd := X.same_m hu (h (by simp)) em
  exact ⟨sd, X.same_a hu (h (by simp)) (by rw [sd]; rfl)⟩

theorem right (b : P.Bind) {u} (hu : u ∈ V.items) {o} (ho : o ∈ V.named) {i} (sh : Shows u.1.f i o) {a s}
    (nf : ¬ V.Flag s u i o a) : V.Right u i o a := by
  classical
  obtain ⟨-, hZ, -, hn, ht, -⟩ := X.parts
  obtain ⟨hi, g, hg, sh⟩ := sh
  have t := X.cl.tie u hu
  have mem : [Call.nm (u.2.y0 i), Call.nm (u.2.y1 i)] ⊆ C1 := fm (List.append_subset.mp (ht u hu)).2 (List.mem_range.mpr hi)
  simp only [List.cons_subset] at mem
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ((List.find?_isSome (xs := [0, 1] ×ˢ List.range (2 ^ P.dE))
    (p := fun z => decide ((if z.1 = 0 then u.1.f.nf0 i else u.1.f.nf1 i) = o.nf z.2))).mpr
      (sh.elim (fun h => ⟨(0, g), by simp [hg], by simp [h]⟩) fun h => ⟨(1, g), by simp [hg], by simp [h]⟩))
  obtain ⟨d, f⟩ := z
  obtain ⟨hd, hf⟩ := List.mem_product.mp (List.mem_of_find?_eq_some hz)
  have hf := List.mem_range.mp hf
  have e := List.find?_some hz
  replace e := of_decide_eq_true e
  have m := (hn o ho).2 (short_nm hf)
  have dy : d ≤ (P.pb u.1.f.l).toNat ∧ u.2.y d i = o.y f := by
    rcases List.mem_pair.mp hd with rfl | rfl
    · exact ⟨Nat.zero_le _, Call.nm.inj (X.ns _ mem.1 _ m ((t.n0 i hi).symm.trans e))⟩
    · replace e : u.1.f.nf1 i = P.name (o.y f) := e
      cases hp : P.pb u.1.f.l with
      | false => have := (X.ok hu).one hp i hi; have := name_pos (P := P) (o.y f); omega
      | true => exact ⟨le_rfl, Call.nm.inj (X.ns _ mem.2.1 _ m ((t.n1 hp i hi).symm.trans e))⟩
  have nb := fun bad => nf ⟨_, congrArg (Option.map _) hz, X.cl.sound hu, hi, dy.1, hf, X.cl.fits o ho, dy.2, bad⟩
  refine ⟨by_contra fun c => nb (.inl (.inr ⟨0, Nat.zero_le _, c⟩)), fun hp => by_contra fun c => nb (.inl (.inr ⟨1,
    (congrArg Bool.toNat hp).ge, c⟩)), ?_, fun z hz em => ?_, fun a ha kd => by_contra fun c =>
      nb (.inr (.inr (.inr ⟨_, congrArg (Option.map _) ha, kd, c, fun _ => ?_⟩)))⟩
  · have r2 := fun c => nb (.inr (.inl c))
    simp only [R2, View.label, chain_upto, stmt, onto] at r2
    have bd : ∀ β, o.cm ∈ notes (pre V.ch u.1.f.l) β → β ≤ P.era u.1.f.l := fun β h => by
      obtain ⟨y, hy, rfl, -⟩ := mem_notes.mp h
      exact era_mono (mem_pre.mp hy).2.le
    obtain ⟨β, hβ⟩ : ∃ β, o.cm ∈ notes (pre V.ch u.1.f.l) β := by_contra fun c => r2 (.inl c)
    have sp := Nat.findGreatest_spec (P := fun β => o.cm ∈ notes (pre V.ch u.1.f.l) β) (bd β hβ) hβ
    exact ⟨_, sp, fun g g0 g1 hm => r2 (.inr ⟨_, sp, fun β' h => Nat.le_findGreatest (bd β' h) h, g, g0, g1, F_pre g1 hm⟩)⟩
  · obtain ⟨z0, h0⟩ := Option.isSome_iff_exists.mp ((List.find?_isSome (xs := V.lg)
      (p := fun z => decide (P.tid u.1.f.sd = P.tid (z.2.sd (V.A z.1))))).mpr ⟨z, hz, decide_eq_true em⟩)
    have m0 := List.find?_some h0
    have e0 := congrArg Prod.fst (Call.na.inj (X.logged hu (List.mem_of_find?_eq_some h0)
      (of_decide_eq_true m0)).2).1
    obtain ⟨e1, -, -, -, en⟩ := Call.na.inj (X.logged hu hz em).2
    have c : u.2.c z0.2.θ i = P.cw (some o.cm) := by_contra fun c =>
      nb (.inr (.inr (.inl ⟨z0.2.θ, congrArg (Option.map _) h0, e0, c⟩)))
    exact cw_inj (((plan_read e1 (b _ _ _ (e0.symm.trans (congrArg Prod.fst e1)))).1 i (lt_of_lt_of_eq hi en)).symm.trans c)
  · obtain ⟨β, hβ⟩ : ∃ β, o.cm ∈ notes (chain (V.label u).Z) β := by_contra fun c => nb (.inr (.inl (.inl c)))
    obtain ⟨z, hz, -, e⟩ := (note_leaf (X.cl.sound hu).tie).mp hβ
    obtain ⟨y, hy, e', t⟩ := tieOf_spec hz e
    obtain ⟨y1, y2⟩ := mem_leaves.mp hy
    exact t.trans (congrArg _ (X.nc _ (hZ (List.mem_map_of_mem (mem_leaves.mpr ⟨(mem_upto.mp y1).1, y2⟩))) _
      (X.calls ho (by simp [Opening.calls])) e'))
end Clear
end BindingLedger.Par
