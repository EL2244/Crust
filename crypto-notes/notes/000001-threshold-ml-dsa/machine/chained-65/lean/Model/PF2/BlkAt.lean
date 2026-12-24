import Model.PF2.BlkCodes
namespace E2E.PF2.Bk
open MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog
variable {E : Env} {k : FKey} {n : Nat} {w : Nat → Int} {s : S3 × (PSt × Tb)} {s' : SW × Lighter.StS}

theorem map_eq_of {α β γ : Type} {l : List α} {l' : List β} {f : α → γ} {f' : β → γ} (h : l'.length = l.length)
    (e : ∀ (u : Nat) x y, l[u]? = some x → l'[u]? = some y → f' y = f x) : l'.map f' = l.map f := by
  apply List.ext_getElem (by simp [h])
  intro u h1 h2
  simp only [List.length_map] at h1 h2
  simp only [List.getElem_map]
  exact e u _ _ (List.getElem?_eq_getElem h2) (List.getElem?_eq_getElem h1)
theorem Rel.ks (h : Rel E k w n s s') : s'.1.1.bats.map (·.K) = s.1.1.bats.map (·.K) :=
  map_eq_of h.nb fun u B W a b => (h.bats u B W a b).K
theorem Rel.tri (h : Rel E k w n s s') :
    (s'.1.1.phs.map fun φ => (φ.b, φ.I, φ.ts)) = s.1.1.phs.map fun φ => (φ.b, φ.I, φ.ts) :=
  map_eq_of h.np fun u φ φ' a b => by have := h.phs u φ φ' a b; rw [this.b, this.I, this.ts]
theorem Rel.mate (h : Rel E k w n s s') {b : Nat} {B} (hb : s.1.1.bats[b]? = some B) :
    ∃ W, s'.1.1.bats[b]? = some W ∧ BatRel E k B W := by
  have l : b < s'.1.1.bats.length := h.nb ▸ (List.getElem?_eq_some_iff.1 hb).1
  exact ⟨_, List.getElem?_eq_getElem l, h.bats b B _ hb (List.getElem?_eq_getElem l)⟩
theorem Rel.bat (h : Rel E k w n s s') {b : Nat} {B} (hb : s.1.1.bats[b]? = some B) :
    b < n ∧ ∃ W, s'.1.1.bats[b]? = some W ∧ BatRel E k B W := by
  have l := (List.getElem?_eq_some_iff.1 hb).1
  have c := h.cap
  exact ⟨by omega, h.mate hb⟩
theorem sum_32 {l : List Nat} (h : ∀ x ∈ l, x = 32) : (l.map (· / 4)).sum = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih fun x hx => h x (List.mem_cons_of_mem _ hx), h a List.mem_cons_self, List.length_cons]; omega
theorem Rel.sum (h : Rel E k w n s s') : ((s.1.1.bats.map (·.K)).map (· / 4)).sum = 8 * s.1.1.bats.length := by
  rw [sum_32, List.length_map]
  intro x hx
  obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hx
  obtain ⟨b, e⟩ := List.getElem?_of_mem hB
  obtain ⟨_, _, r⟩ := h.mate e
  exact r.k32
theorem find_zip {l l' : List P3} (b : Nat) (I : List Nat) (o : Nat) (h : l'.length = l.length)
    (e : ∀ (u : Nat) x y, l[u]? = some x → l'[u]? = some y → y.b = x.b ∧ y.I = x.I) {φ u}
    (f : (l.zipIdx o).find? (fun x => x.1.b = b ∧ x.1.I = I) = some (φ, u)) :
    o ≤ u ∧ l[u - o]? = some φ ∧ φ.b = b ∧ φ.I = I ∧ ∃ φ', l'[u - o]? = some φ' ∧
      (l'.zipIdx o).find? (fun x => x.1.b = b ∧ x.1.I = I) = some (φ', u) := by
  induction l generalizing l' o with
  | nil => simp at f
  | cons x l ih =>
    cases l' with
    | nil => simp at h
    | cons y l' =>
      have e0 := e 0 x y rfl rfl
      simp only [List.zipIdx_cons, List.find?_cons, e0.1, e0.2] at f ⊢
      by_cases c : x.b = b ∧ x.I = I
      · simp only [c, and_self, decide_true] at f ⊢; cases f
        exact ⟨Nat.le_refl _, by simp, c.1, c.2, y, by simp, rfl⟩
      · simp only [c, decide_false] at f ⊢
        obtain ⟨a1, a2, a3, a4, φ', a5, a6⟩ := ih (o + 1) (by simpa using h) (fun u x y a b => e (u + 1) x y a b) f
        have : u - o = (u - (o + 1)) + 1 := by omega
        exact ⟨by omega, by rw [this]; exact a2, a3, a4, φ', by rw [this]; exact a5, a6⟩
theorem Rel.at (h : Rel E k w n s s') {b : Nat} {I B φ u} (e : s.1.1.at b I = some (B, φ, u)) :
    ∃ W φ', s'.1.1.at b I = some (W, φ', u) ∧ s.1.1.bats[b]? = some B ∧ s'.1.1.bats[b]? = some W ∧ s.1.1.phs[u]? = some φ ∧
      s'.1.1.phs[u]? = some φ' ∧ φ.b = b ∧ φ.I = I ∧ PhRel φ φ' ∧ BatRel E k B W := by
  unfold St3.at at e ⊢
  obtain ⟨B', e1, e2⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨x, e3, e4⟩ := Option.map_eq_some_iff.1 e2
  cases e4
  obtain ⟨W, w1, w2⟩ := h.mate e1
  obtain ⟨_, a2, a3, a4, φ', a5, a6⟩ := find_zip b I 0 h.np (fun u x y a b => ⟨(h.phs u x y a b).b, (h.phs u x y a b).I⟩) e3
  exact ⟨W, φ', by rw [w1, Option.bind_some, a6]; rfl, e1, w1, a2, a5, a3, a4, h.phs _ _ _ a2 a5, w2⟩
theorem mem_ix {b p : Nat} (hb : b < n) (hp : p < 32) : (b, p, none) ∈ (pool n).ix ∧ ∀ i j, j < 6 → (b, p, some (i, j)) ∈ (pool n).ix :=
  ⟨List.mem_flatMap.2 ⟨b, List.mem_range.2 hb, List.mem_flatMap.2 ⟨p, List.mem_range.2 hp, List.mem_cons_self⟩⟩,
   fun i j hj => List.mem_flatMap.2 ⟨b, List.mem_range.2 hb, List.mem_flatMap.2 ⟨p, List.mem_range.2 hp, List.mem_cons_of_mem _
     (List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_map_of_mem (List.mem_range.2 hj)⟩)⟩⟩⟩
/-- A program that asks no point of 52 bytes does not see the written points. -/
theorem run_liftP {α : Type} (T : Prog Bytes Y α) (hT : Asks (fun x => x.length ≠ 52) T) (t : PSt × Tb)
    (h : ∀ e ∈ t.1.ov, e.1.length = 52) (g : α × (PSt × Tb) → Rat) :
    ((liftP T).run (stI n) t).E g = (T.run (lazy (univ Y)) t.2).E fun r => g (r.1, (t.1, r.2)) := by
  induction T generalizing t with
  | ret a => simp only [liftP, run, E_pure]
  | ask x c ih =>
    have : look t.1.ov x = none := Classical.byContradiction fun hn => by
      obtain ⟨e, he, hx⟩ := look_ne_none hn; exact hT.1 (hx ▸ h e he)
    simp only [liftP, run, E_bind, stI_hash, this]; exact E_congr _ fun r => ih _ (hT.2 _) (t.1, r.2) h
  | coin d c ih => simp only [liftP, run, E_bind]; exact E_congr _ fun b => ih b (hT b) t h
theorem pk_len (k : Key) : k.pk.length ≠ 52 := by
  have : ∀ i, (Sig.Encode.simpleBitPack 10 (k.t1 i)).length = 320 := fun i => Sig.Encode.length_simpleBitPack ..
  rw [Key.pk_eq]
  rw [List.length_append, show List.range 6 = 0 :: (List.range 6).tail from rfl, List.flatMap_cons, List.length_append, this]; omega
theorem pickPts_len (A : Mat) (μ : Y) (wt) : ∀ x ∈ pickPts A μ wt, x.length ≠ 52 := fun x hx => by
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
  have : (bytesOf μ).length = 64 := by simp [bytesOf]
  rw [List.length_append, this]; omega
theorem pickPts_congr (A : Mat) (μ : Y) {w w' : Nat → Fq} (h : ∀ m, m < 1536 → w m = w' m) (d : Y) :
    pickPts A μ (wShift A w d) = pickPts A μ (wShift A w' d) := by
  have e : ∀ c i j, i < 6 → j < 256 → Sig.Assemble.pk A (wShift A w d) c i j = Sig.Assemble.pk A (wShift A w' d) c i j :=
    fun c i j hi hj => by unfold Sig.Assemble.pk wShift; rw [h _ (by omega)]
  have sc : Sig.Assemble.score A (wShift A w d) = Sig.Assemble.score A (wShift A w' d) := funext fun c =>
    Sig.sumTo_congr fun i hi => Sig.sumTo_congr fun j hj => by rw [e c i j hi hj]
  unfold pickPts best32
  rw [sc]
  exact List.map_congr_left fun c _ => congrArg _ (Sig.Encode.w1Encode_congr fun i j hi hj => by
    unfold Sig.Assemble.w1Of; rw [e c i j hi hj])

theorem asks_bind {X Z α β : Type} {P : X → Prop} {T : Prog X Z α} {f : α → Prog X Z β} (h : Asks P T) (hf : ∀ a, Asks P (f a)) :
    Asks P (T.bind f) := by
  induction T with
  | ret a => exact hf a
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem asks_mu (k : Key) (M : Bytes) : Asks (fun x => x.length ≠ 52) (muProg k M) :=
  ⟨pk_len k, fun tr => ⟨by show (bytesOf tr ++ M).length ≠ 52; simp only [List.length_append, PF.bytesOf_length]; omega, fun _ => trivial⟩⟩

end E2E.PF2.Bk
