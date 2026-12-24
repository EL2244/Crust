import QuantumLedger.SpendSafety
/-! The steps against freezing: an honest transaction has a witness and, when its dummy nullifiers are unused and distinct (Fresh), passes the validator's rules. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace BindingLedger.Par
variable {W : Type} {P : Par W}

namespace Req
variable (r : P.Req) (A : P.Acct) (s : ℕ → P.K)
def y (i f : ℕ) : W := (r.ins i).elim (P.h (.dm (s i) f)) fun z => (A.op z).y f
/-- The honest form and ports; wd gives the dummies' wr. -/
def form (l fee : ℕ) : P.Form :=
  ⟨r.sd A, l, fee, (A.op (r.change A fee)).cm, fun i => P.name (r.y A s i (P.ix l)),
    fun i => if P.pb l then P.name (r.y A s i (P.ix l + 1)) else 0⟩
def ports (l fee : ℕ) (σ : P.Sig) (k ν : P.K) (wd : ℕ → P.K) : P.Ports :=
  ⟨fun i => r.y A s i (P.ix l), fun i => if P.pb l then r.y A s i (P.ix l + 1) else P.zero, (r.plan A).B,
    fun j => if j = 0 then (A.op (r.change A fee)).op else (r.outs j).op, ν,
    fun i => (r.ins i).elim (wd i) fun z => P.xor k ((A.op z).pad ν i), P.sxor σ (P.st k)⟩
end Req
def Slot.names (a : Slot) : List ℕ := if a.p then [a.nf0, a.nf1] else [a.nf0]

/-- The premise of Frz on request, anchor and fee. -/
structure Ready (len : ℕ) (ch : List P.Mined) (A : P.Acct) (r : P.Req) (l fee : ℕ) : Prop where
  ok : r.Ok
  since : l ≤ len
  till : len < l + P.Λ
  last : l ≤ r.lmax
  ty : ∃ K, P.cap r.rest r.n l = some K ∧ P.ix l ≤ K
  fee0 : 0 < fee
  fee1 : fee ≤ r.cap
  leaf : ∀ i < r.n, ∀ z, r.ins i = some z → ∃ β, (A.op z).cm ∈ notes (pre ch l) β
  distinct : ∀ i < r.n, ∀ i' < r.n, ∀ z z', r.ins i = some z → r.ins i' = some z' → (A.op z).cm = (A.op z').cm → i = i'
/-- The names of the dummies are unfiled and differ from those of other slots. -/
structure Fresh (ch : List P.Mined) (A : P.Acct) (r : P.Req) (l : ℕ) (s : ℕ → P.K) : Prop where
  new : ∀ i < r.n, r.ins i = none → ∀ d, d = 0 ∨ (P.pb l = true ∧ d = 1) → P.name (r.y A s i (P.ix l + d)) ∉ F ch (P.ix l + d)
  apart : ∀ i < r.n, ∀ i' < r.n, i ≠ i' → r.ins i = none → ∀ d, d = 0 ∨ (P.pb l = true ∧ d = 1) →
    P.name (r.y A s i (P.ix l + d)) ≠ P.name (r.y A s i' (P.ix l + d))
/-- The further forms B1, B2 of the next block, and the tests that Frz grants. -/
structure Beside (len : ℕ) (ch B1 B2 : List P.Mined) (f : P.Form) : Prop where
  valid : Valid (len + 1) (ch ++ (B1 ++ B2))
  height : ∀ x ∈ B1 ++ B2, x.t = len
  apart : ∀ a ∈ slots (B1 ++ B2), ∀ b ∈ (⟨len, f⟩ : P.Mined).slots, ∀ x ∈ a.names, x ∉ b.names
  room : load (ch ++ (B1 ++ ⟨len, f⟩ :: B2)) len ≤ P.room
  eras : P.era len + 1 < 2 ^ P.dE
  ok : P.ok len f.sd = true

theorem era_load (ch : List P.Mined) (f : ℕ) : ((ch.filter (P.era ·.t = f)).map (·.f.sd.n)).sum =
    ∑ t ∈ Finset.Ico (f * P.E) ((f + 1) * P.E), load ch t := by
  induction ch with
  | nil => simp [load]
  | cons x ch ih =>
    have a : ∀ t, load (x :: ch) t = (if x.t = t then x.f.sd.n else 0) + load ch t := fun t => by
      by_cases c : x.t = t <;> simp [load, c]
    have b : P.era x.t = f ↔ x.t ∈ Finset.Ico (f * P.E) ((f + 1) * P.E) := by
      rw [Finset.mem_Ico, ← Nat.le_div_iff_mul_le P.E_pos, ← Nat.div_lt_iff_lt_mul P.E_pos]; unfold era; omega
    simp only [a, Finset.sum_add_distrib, Finset.sum_ite_eq, ← b, ← ih]
    by_cases c : P.era x.t = f <;> simp [c]
theorem era_room {ch : List P.Mined} (h : ∀ t, load ch t ≤ P.room) (f : ℕ) :
    ((ch.filter (P.era ·.t = f)).map (·.f.sd.n)).sum ≤ P.E * P.room := by
  rw [era_load]
  refine (Finset.sum_le_card_nsmul _ _ _ fun t _ => h t).trans (le_of_eq ?_)
  simp [add_mul]
theorem F_length (ch : List P.Mined) (f : ℕ) : (F ch f).length = ((ch.filter (P.era ·.t = f)).map (·.f.sd.n)).sum := by
  induction ch with
  | nil => rfl
  | cons x ch ih =>
    simp only [F, slots, List.flatMap_cons, List.filter_append, List.map_append, List.length_append, List.length_map] at ih ⊢
    rw [ih]
    by_cases c : P.era x.t = f <;> simp [c, Mined.slots, Mined.slot, List.filter_map, Function.comp_def]
theorem notes_length (ch : List P.Mined) (h : ∀ x ∈ ch, x.Ok) (f : ℕ) :
    (notes ch f).length = ((ch.filter (P.era ·.t = f)).map (·.f.sd.n)).sum := by
  rw [notes, List.length_flatMap]
  refine congrArg _ (List.map_congr_left fun x hx => ?_)
  have := (h x (List.mem_filter.mp hx).1).fmt.shape
  simpa [Form.cms] using this
theorem load_pre (ch : List P.Mined) (l t : ℕ) : load (pre ch l) t ≤ load ch t :=
  ((List.filter_sublist.filter _).map _).sum_le_sum fun _ _ => Nat.zero_le _
theorem filed_names {x : P.Mined} (h : x.Ok) (i : ℕ) : P.filed (x.slot i) ∈ (x.slot i).names := by
  rcases era_window (P := P) h.since h.till with e | e
  · cases hp : P.pb x.f.l <;> simp [filed, Mined.slot, e, Slot.names, hp]
  · simp [filed, Mined.slot, e.1, e.2, Slot.names]
theorem passes_of {a b : Slot} (h : P.filed a ∉ b.names) : P.Passes a b := by
  refine ⟨fun c => h ?_, fun c => h ?_⟩
  · rw [c.2]; unfold Slot.names; split_ifs <;> simp
  · simp [Slot.names, c.1, c.2.2]
theorem pre_append {len l : ℕ} (ch B : List P.Mined) (hl : l ≤ len) (h : ∀ x ∈ B, x.t = len) : pre (ch ++ B) l = pre ch l := by
  rw [pre, List.filter_append, (List.filter_eq_nil_iff (l := B)).mpr, List.append_nil, pre]
  intro x hx; have := h x hx; simp; omega

theorem Req.Ok.fmt {r : P.Req} (ok : r.Ok) (A : P.Acct) : Fmt (r.sd A) := by
  have two := ok.two
  refine ⟨two, ok.few, ok.vbal, by simp [Req.sd]; omega, by simp [Req.sd]; omega, ?_, P.fmt_lt _⟩
  exact Nat.xor_lt_two_pow (ok.wlt.trans (by norm_num)) (P.c7_lt _)

/-- A witness exists as soon as no slot shows a name of an input. -/
theorem witness_exists {len : ℕ} {ch : List P.Mined} (V : Valid len ch) {A r l fee} (R : Ready len ch A r l fee)
    (eras : P.era len + 1 < 2 ^ P.dE)
    (un : ∀ i < r.n, ∀ z, r.ins i = some z → ∀ x ∈ ch, ∀ j, ¬ Shows x.f j (A.op z))
    (vk : P.VK) (uw : W) (σ : P.Sig) (key : ∀ i < r.n, ∀ z, r.ins i = some z → P.kd vk uw = A.kd)
    (ver : P.Ver vk (P.tid (r.sd A)) σ) (s : ℕ → P.K) (k ν : P.K) (wd : ℕ → P.K) (ht : ∀ g, ∀ y ∈ F ch g, y ≤ P.top) :
    (∃ w, Rel (stmt ch (r.form A s l fee)) (r.ports A s l fee σ k ν wd) w) ∧
      Tie (r.form A s l fee) (r.ports A s l fee σ k ν wd) := by
  refine ⟨?_, ⟨fun _ _ => rfl, fun hp i _ => by simp only [Req.form] at hp; simp [Req.form, Req.ports, hp], rfl, ?_,
    fun j _ => by simp only [Req.ports]; split_ifs <;> exact msk_lt _ _, by simp [Req.ports, Plan.B, Req.plan, Req.form, Req.sd]⟩⟩
  swap
  · obtain ⟨m, hm⟩ : ∃ m, r.n = m + 1 := ⟨r.n - 1, by have := R.ok.two; omega⟩
    simp only [Req.form, Req.ports, Form.cms, Req.sd, hm, List.range_succ_eq_map, List.map_cons, List.map_map,
      Nat.add_sub_cancel, List.range'_eq_map_range]
    refine congrArg₂ _ rfl (List.map_congr_left fun j _ => ?_)
    simp [add_comm]
  have okp : ∀ x ∈ pre ch l, x.Ok := fun x hx => V.each x (mem_pre.mp hx).1
  have rm := fun f => era_room (fun t => (load_pre ch l t).trans (V.room t)) f
  have il := ix_le (P := P) R.since
  have one : ∀ i, ∃ u : P.InW, i < r.n → u.s = s i ∧ u.v = r.vin i ∧ (r.ins i = none → u.real = false) ∧
      ∀ z, r.ins i = some z → u.real = true ∧ (⟨P.kd vk uw, u.bl, u.nk, u.rcm, u.v, u.a, u.j⟩ : P.Opening) = A.op z ∧
        u.β < P.X ∧ u.path.length = P.dE + P.dN ∧ P.climb false 0 (P.leaf (A.op z).cm u.β) u.path = root (pre ch l) ∧
        ∀ f < P.ix l, (u.read f).Gap ((A.op z).nf f) ∧ (u.read f).path.length = P.dF ∧
          P.climb true 0 (P.h (P.rcall (u.read f))) (u.read f).path = P.fileRoot (F (pre ch l) f) ∧
          ((∀ y ∈ F (pre ch l) f, y ≤ P.top) → (u.read f).Fits P) := by
    intro i
    by_cases hi : i < r.n
    swap
    · exact ⟨⟨false, k, k, k, 0, 0, 0, 0, s i, [], fun _ => ⟨0, 0, 0, 0, []⟩⟩, fun h => absurd h hi⟩
    cases hz : r.ins i with
    | none => exact ⟨⟨false, k, k, k, 0, 0, 0, 0, s i, [], fun _ => ⟨0, 0, 0, 0, []⟩⟩, fun _ => by simp [Req.vin, hz]⟩
    | some z =>
      obtain ⟨β, hβ⟩ := R.leaf i hi z hz
      obtain ⟨y, hy, e1, -⟩ := mem_notes.mp hβ
      have bl : β < 2 ^ P.dE := by have := (okp y hy).eras; omega
      obtain ⟨zs, z1, z2⟩ := leaf_exists _ _ β bl hβ (by rw [notes_length _ okp]; exact (rm β).trans P.fitN)
      have rd : ∀ f, ∃ q : Read W, f < P.ix l → q.Gap ((A.op z).nf f) ∧ q.path.length = P.dF ∧
          P.climb true 0 (P.h (P.rcall q)) q.path = P.fileRoot (F (pre ch l) f) ∧
          ((∀ y ∈ F (pre ch l) f, y ≤ P.top) → q.Fits P) := by
        intro f
        by_cases hf : f < P.ix l
        · obtain ⟨q, hq⟩ := read_exists (P := P) (F (pre ch l) f) ((A.op z).nf f) (name_pos _) (name_lt _) (fun hm => by
            obtain ⟨x, hx, j, hj, -, e⟩ := mem_F.mp hm
            refine un i hi z hz x (mem_pre.mp hx).1 j ⟨hj, f, by omega, ?_⟩
            unfold filed at e; split_ifs at e
            exacts [Or.inl e, Or.inr e])
            (by rw [F_length]; exact lt_of_le_of_lt (Nat.div_le_div_right (rm f)) P.fitF)
          exact ⟨q, fun _ => hq⟩
        · exact ⟨⟨0, 0, 0, 0, []⟩, fun h => absurd h hf⟩
      choose rd hrd using rd
      refine ⟨⟨true, A.bl z.u, A.nk z.u, z.rcm, z.v, z.a, z.j, β, s i, zs, rd⟩, fun _ => ⟨rfl, by simp [Req.vin, hz], by simp, ?_⟩⟩
      rintro _ ⟨rfl⟩
      exact ⟨rfl, by rw [key i hi z hz]; rfl, lt_of_lt_of_le bl P.X_ge, z1, z2, hrd⟩
  choose u hu using one
  let w : P.Wit := ⟨vk, uw, σ, k, r.θ, r.w, r.cap, r.lmax, fun j => if j = 0 then P.rv (r.rcm0 A) else (r.outs j).rv,
    fun j => if j = 0 then r.w - fee else (r.outs j).v, u⟩
  have real : ∀ i < r.n, (u i).real = true → ∃ z, r.ins i = some z ∧ w.op i = A.op z := by
    intro i hi hr
    cases hz : r.ins i with
    | none => rw [(hu i hi).2.2.1 hz] at hr; cases hr
    | some z => exact ⟨z, rfl, ((hu i hi).2.2.2 z hz).2.1⟩
  have yc : ∀ i < r.n, ∀ f, r.y A s i f = P.h (w.ycall i f) := by
    intro i hi f
    cases hz : r.ins i with
    | none => simp [Req.y, hz, Wit.ycall, w, (hu i hi).2.2.1 hz, (hu i hi).1]
    | some z =>
      have e : w.op i = A.op z := ((hu i hi).2.2.2 z hz).2.1
      have hr : (w.ins i).real = true := ((hu i hi).2.2.2 z hz).1
      simp [Req.y, hz, Wit.ycall, hr, e, Opening.y]; rfl
  have cc : ∀ i < r.n, w.c i = (r.plan A).c i := by
    intro i hi
    cases hz : r.ins i with
    | none => simp [Req.plan, hz, Wit.c, w, (hu i hi).2.2.1 hz]
    | some z =>
      have e : w.op i = A.op z := ((hu i hi).2.2.2 z hz).2.1
      have hr : (w.ins i).real = true := ((hu i hi).2.2.2 z hz).1
      simp [Req.plan, hz, Wit.c, hr, e]
  have ok := R.ok
  have f1 := R.fee1
  have f2 := ok.cap
  have f3 := ok.wlt
  have two := ok.two
  refine ⟨w, fun i hi hr => ?_, fun i hi => yc i hi _, fun i hi => ?_, fun i hi hr => ?_, fun i hi hr => ?_,
    fun i hi hr f _ hf => ?_, fun j hj => ?_, ?_, f1, f2, f3, R.last, ok.lmx, ?_, ?_, ver, rfl, fun i hi hr => ?_⟩
  · obtain ⟨z, hz, e⟩ := real i hi hr
    have := (hu i hi).2.2.2 z hz
    rw [e]; exact ⟨this.2.2.1, this.2.2.2.1, this.2.2.2.2.1⟩
  · simp only [stmt, onto, Req.form, Req.ports]; rw [yc i hi]; rfl
  · cases hz : r.ins i with
    | none => have := (hu i hi).2.1; simpa [Req.vin, hz] using this
    | some z => have := ((hu i hi).2.2.2 z hz).1; simp only [w] at hr; rw [this] at hr; cases hr
  · obtain ⟨z, hz, e⟩ := real i hi hr
    rw [e]; exact ok.vin i hi z hz
  · obtain ⟨z, hz, e⟩ := real i hi hr
    have := ((hu i hi).2.2.2 z hz).2.2.2.2.2 f hf
    rw [e]; refine ⟨this.1, this.2.2.2 fun y hy => ht f y ?_, this.2.1, ?_⟩
    · obtain ⟨x, hx, h⟩ := mem_F.mp hy
      exact mem_F.mpr ⟨x, (mem_pre.mp hx).1, h⟩
    have hf' : f < P.ix l := hf
    simp only [stmt, onto, Req.form, List.getElem?_map, List.getElem?_range hf', Option.map_some, w, this.2.2.1]
  · have := ok.vout j hj
    simp only [w, Req.ports]; split_ifs
    exacts [⟨rfl, rfl, by omega⟩, ⟨rfl, rfl, this⟩]
  · simp only [w, stmt, onto, Req.form, if_true]; omega
  · have b := ok.bal
    have e1 : ∑ i ∈ Finset.range r.n, (u i).v = ∑ i ∈ Finset.range r.n, r.vin i :=
      Finset.sum_congr rfl fun i hi => (hu i (Finset.mem_range.mp hi)).2.1
    have e2 : ∑ j ∈ Finset.Ico 1 r.n, w.v' j = ∑ j ∈ Finset.Ico 1 r.n, (r.outs j).v :=
      Finset.sum_congr rfl fun j hj => if_neg (by have := (Finset.mem_Ico.mp hj).1; omega)
    rw [← e1, ← e2] at b; exact b
  · exact Prod.ext rfl (Prod.ext rfl (List.map_congr_left fun i hi => by rw [← cc i (List.mem_range.mp hi)]; rfl))
  · obtain ⟨z, hz, e⟩ := real i hi hr
    simp only [Req.ports, hz, e, Option.elim]; rfl

theorem nf_inj {C C1 : List P.Cl} (nc : NC P C) (s1 : NS P C1) {o o' : P.Opening}
    (hw : o.wide ⊆ C) (hs : o.short ⊆ C1) (hw' : o'.wide ⊆ C) (hs' : o'.short ⊆ C1) {f f'} (hf : f < 2 ^ P.dE)
    (hf' : f' < 2 ^ P.dE) (e : o.nf f = o'.nf f') : o.cm = o'.cm ∧ f = f' :=
  (Call.nf.inj (nc.full
    (hw (List.mem_append_right _ (List.mem_map_of_mem (f := fun f => Call.nf o.kx o.cm f) (List.mem_range.mpr hf))))
    (hw' (List.mem_append_right _ (List.mem_map_of_mem (f := fun f => Call.nf o'.kx o'.cm f) (List.mem_range.mpr hf'))))
    (Call.nm.inj (s1 _ (hs (List.mem_map_of_mem (f := fun f => Call.nm (o.y f)) (List.mem_range.mpr hf)))
      _ (hs' (List.mem_map_of_mem (f := fun f => Call.nm (o'.y f)) (List.mem_range.mpr hf'))) e)))).2

/-- The next block passes the native rules. -/
theorem block_passes {len : ℕ} {ch B1 B2 : List P.Mined} {C C1 : List P.Cl} (nc : NC P C)
    (s1 : NS P C1) (V : Valid len ch) {A r l fee s}
    (R : Ready len ch A r l fee) (Fr : Fresh ch A r l s) (Bs : Beside len ch B1 B2 (r.form A s l fee))
    (nm : ∀ i < r.n, ∀ z, r.ins i = some z → (A.op z).wide ⊆ C ∧ (A.op z).short ⊆ C1)
    (un : ∀ i < r.n, ∀ z, r.ins i = some z → ∀ x ∈ ch, ∀ j, ¬ Shows x.f j (A.op z)) :
    Valid (len + 1) (ch ++ (B1 ++ ⟨len, r.form A s l fee⟩ :: B2)) := by
  set x : P.Mined := ⟨len, r.form A s l fee⟩ with hx
  have f1 := R.fee1
  have f2 := R.ok.cap
  have f3 := R.ok.wlt
  have two := R.ok.two
  have il := ix_le (P := P) R.since
  have er := Bs.eras
  have xo : x.Ok := ⟨R.since, R.till, R.fee0, by show fee < _; omega, R.ok.fmt A,
    fun hp i _ => by simp only [x, Req.form] at hp ⊢; simp [hp], Bs.eras, R.ty, Bs.ok⟩
  have mem : ∀ y ∈ ch ++ (B1 ++ x :: B2), y = x ∨ y ∈ ch ++ (B1 ++ B2) := fun y hy => by
    simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto
  have new : ∀ i < r.n, ∀ d, d = 0 ∨ (P.pb l = true ∧ d = 1) → P.name (r.y A s i (P.ix l + d)) ∉ F ch (P.ix l + d) := by
    intro i hi d hd
    cases hz : r.ins i with
    | none => exact Fr.new i hi hz d hd
    | some z =>
      intro hm
      obtain ⟨y, hy, j, hj, -, e⟩ := mem_F.mp hm
      refine un i hi z hz y hy j ⟨hj, P.ix l + d, by omega, ?_⟩
      simp only [Req.y, hz, Option.elim] at e
      unfold filed at e; split_ifs at e
      exacts [Or.inl e, Or.inr e]
  have apart : ∀ i < r.n, ∀ i' < r.n, i ≠ i' → ∀ d, d = 0 ∨ (P.pb l = true ∧ d = 1) →
      P.name (r.y A s i (P.ix l + d)) ≠ P.name (r.y A s i' (P.ix l + d)) := by
    intro i hi i' hi' ne d hd
    cases hz : r.ins i with
    | none => exact Fr.apart i hi i' hi' ne hz d hd
    | some z =>
      cases hz' : r.ins i' with
      | none => exact (Fr.apart i' hi' i hi ne.symm hz' d hd).symm
      | some z' =>
        intro e
        simp only [Req.y, hz, hz', Option.elim] at e
        exact ne (R.distinct i hi i' hi' z z' hz hz' (nf_inj nc s1 (nm i hi z hz).1 (nm i hi z hz).2 (nm i' hi' z' hz').1
          (nm i' hi' z' hz').2 (by omega) (by omega) e).1)
  refine ⟨?_, fun y hy => ?_, fun y hy => ?_, ?_, fun t => ?_⟩
  · have ht : ∀ y ∈ B1 ++ x :: B2, y.t = len := fun y hy => by
      simp only [List.mem_append, List.mem_cons] at hy
      rcases hy with h | rfl | h
      exacts [Bs.height y (by simp [h]), rfl, Bs.height y (by simp [h])]
    refine List.pairwise_append.mpr ⟨V.sorted, List.pairwise_of_forall_mem_list fun a ha b hb => ?_, fun a ha b hb => ?_⟩
    · rw [ht a ha, ht b hb]
    · have := V.below a ha; rw [ht b hb]; omega
  · rcases mem y hy with rfl | h
    exacts [Nat.lt_succ_self _, Bs.valid.below y h]
  · rcases mem y hy with rfl | h
    exacts [xo, Bs.valid.each y h]
  · have old := Bs.valid.names
    have ap := Bs.apart
    simp only [slots, List.flatMap_append, List.flatMap_cons, List.pairwise_append, List.mem_append] at old ap ⊢
    refine ⟨old.1, ⟨old.2.1.1, ⟨?_, old.2.1.2.1, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩
    · refine List.pairwise_map.mpr (List.nodup_range.imp_of_mem fun {i i'} hi hi' ne => ?_)
      have hi : i < r.n := List.mem_range.mp hi
      have hi' : i' < r.n := List.mem_range.mp hi'
      refine ⟨fun c => apart i hi i' hi' ne 0 (Or.inl rfl) ?_, fun c => apart i hi i' hi' ne 1 (Or.inr ⟨c.1, rfl⟩) ?_⟩
      · have c1 : P.era len = P.ix l := c.1
        simpa [filed, Mined.slot, x, Req.form, c1] using c.2
      · have c0 : P.pb l = true := c.1
        have c1 : P.era len = P.ix l + 1 := c.2.1
        simpa [filed, Mined.slot, x, Req.form, c1, c0] using c.2.2
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      exact passes_of fun c => ap b (Or.inr hb) _ ha _ c (filed_names xo i)
    · rcases hb with hb | hb
      · obtain ⟨y, hy, j, -, rfl⟩ := mem_slots.mp ha
        exact passes_of (ap _ (Or.inl ha) b hb _ (filed_names (Bs.valid.each y (by simp [hy])) j))
      · exact old.2.1.2.2 a ha b hb
    · rcases hb with hb | hb | hb
      · exact old.2.2 a ha b (Or.inl hb)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
        have hi : i < r.n := List.mem_range.mp hi
        obtain ⟨y, hy, j, hj, rfl⟩ := mem_slots.mp ha
        refine ⟨fun c => new i hi 0 (Or.inl rfl) (mem_F.mpr ⟨y, hy, j, hj, c.1, c.2⟩),
          fun c => new i hi 1 (Or.inr ⟨c.1, rfl⟩) (mem_F.mpr ⟨y, hy, j, hj, c.2.1, c.2.2.trans ?_⟩)⟩
        have c0 : P.pb l = true := c.1
        simp [Mined.slot, x, Req.form, c0]
      · exact old.2.2 a ha b (Or.inr hb)
  · by_cases c : t = len
    · exact c ▸ Bs.room
    · have := Bs.valid.room t
      have c' : ¬ x.t = t := fun e => c e.symm
      simpa [load, c'] using this
end BindingLedger.Par
