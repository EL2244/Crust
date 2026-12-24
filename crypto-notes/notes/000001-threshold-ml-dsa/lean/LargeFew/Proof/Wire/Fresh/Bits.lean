import LargeFew.Proof.Wire.Fresh.Terms

/-! # The hidden cells, in small parts -/
noncomputable section
namespace LargeFew.Wire.Fresh
open Common Finset Function Classical
open MoulinTables (Name)
open scoped ENNReal
variable {p : Profile} (R : Rings p)

inductive Sort' | streams | rows | pad | maker | share | cover | key | screen | factor
abbrev Ix (p : Profile) : Sort' → Type
  | .streams | .rows => p.Req | .pad => View p × Sym2 p.Signer | .maker => p.Req × Name × Sym2 p.Helper | .share => p.Req × Name
  | .cover | .key | .screen | .factor => Name
abbrev Factors := (p.Signer → R.P) × (p.Signer → Bool → R.K)
abbrev Of : Sort' → Type
  | .streams => p.Helper → p.Signer → Rows R | .rows => p.Helper → Rows R | .pad => Msg R | .maker => Vec 6 Fq | .share => p.Signer → p.Signer → R.P
  | .cover => R.P | .key | .screen => R.P × R.K | .factor => Factors R
instance (k : Sort') : AddCommGroup (Of R k) := match k with
  | .streams | .rows | .pad | .maker | .share | .cover | .key | .screen | .factor => inferInstance
instance (k : Sort') : Fintype (Of R k) := match k with
  | .streams | .rows | .pad | .maker | .share | .cover | .key | .screen | .factor => inferInstance
abbrev Bit (p : Profile) := (k : Sort') × Ix p k
abbrev OnBits := Prog (Bit p) (Val (Of R))
abbrev Bits := Tab (Val (Ix := Ix p) (Of R))
abbrev Full := (z : Bit p) → Val (Of R) z
abbrev Outer := (z : Table R) → z.Val
abbrev fair : (z : Bit p) → PMF (Val (Of R) z) := law
variable {R}
def one (k : Sort') (x : Ix p k) : OnBits R (Of R k) := call (R := Val (Of R)) ⟨k, x⟩
abbrev many (k : Sort') {I : Type} [Fintype I] (P : I → Prop) (ix : I → Ix p k) : OnBits R (I → Of R k) := reads (A := Of R) k P ix
theorem many_law (k : Sort') {I : Type} [Fintype I] (P : I → Prop) (ix : I → Ix p k) (inj : ∀ i j, P i → P j → ix i = ix j → i = j) (T : Bits R) :
    ∃ fill : (I → Of R k) → Bits R, lawWith (ro (fair R)) (α := no_index (I → Of R k)) (many k P ix) T = (unif (I → Of R k)).map (fun f => (got T P ix f, fill f)) ∧
      ∀ f, Filled T P ix (got T P ix f) (fill f) := reads_law k P ix inj T
theorem many_in (F : Sort' → Prop) (h : Full R) {k} (c : F k) {I : Type} [Fintype I] (P : I → Prop) (ix : I → Ix p k) :
    Prog.via (α := no_index (I → Of R k)) (pin (fun z => F z.1) h) (many k P ix) = many k P ix := reads_in F h c P ix
theorem many_out (F : Sort' → Prop) (h : Full R) {k} (c : ¬ F k) {I : Type} [Fintype I] (P : I → Prop) (ix : I → Ix p k) :
    Prog.via (α := no_index (I → Of R k)) (pin (fun z => F z.1) h) (many k P ix) = pure fun i => if P i then h ⟨k, ix i⟩ else 0 := reads_out F h c P ix
theorem unif_same {α : Type} {i i' : Fintype α} {n n' : Nonempty α} : @unif α i n = @unif α i' n' := by cases Subsingleton.elim i i'; rfl
def glue (y : R.P) (k s : R.P × R.K) (f : Factors R) : Guards R := ((y, k.1, s.1, f.1), k.2, s.2, f.2)
def Hidden : Table R → Prop | .streams _ | .rows _ | .pads _ | .makers .. | .guards _ => True | _ => False
/-- A cell of the statement, from small cells and the values g of all cells that are not hidden. -/
def cellOf (g : Outer R) : (z : Table R) → OnBits R z.Val
  | .streams x => one .streams x
  | .rows x => one .rows x
  | .pads v => many .pad (fun _ => True) fun e => (v, e)
  | .makers x n => many .maker (fun _ => True) fun e => (x, n, e)
  | .guards κ => do pure (glue (← one .cover κ) (← one .key κ) (← one .screen κ) (← one .factor κ))
  | z => pure (g z)
def joined (g : Outer R) (h : Full R) : Outer R
  | .streams x => h ⟨.streams, x⟩
  | .rows x => h ⟨.rows, x⟩
  | .pads v => fun e => h ⟨.pad, v, e⟩
  | .makers x n => fun e => h ⟨.maker, x, n, e⟩
  | .guards κ => glue (h ⟨.cover, κ⟩) (h ⟨.key, κ⟩) (h ⟨.screen, κ⟩) (h ⟨.factor, κ⟩)
  | z => g z
theorem fixed_one (h : Full R) (k x) : fixed h (α := no_index (Of R k)) (one k x) = .pure (h ⟨k, x⟩) := rfl
theorem fixed_many (h : Full R) (k : Sort') {I : Type} [Fintype I] (P : I → Prop) (ix : I → Ix p k) :
    fixed h (α := no_index (I → Of R k)) (many k P ix) = .pure fun i => if P i then h ⟨k, ix i⟩ else 0 := fixed_reads h k P ix
theorem fixed_cellOf (g : Outer R) (h : Full R) {α : Type} (q : OnCells R α) : fixed h (q.via (cellOf g)) = fixed (joined g h) q := by
  have e (z : Table R) : fixed h (cellOf g z) = .pure (joined g h z) := by
    cases z <;> first | rfl | (simp only [cellOf, fixed_reads, if_true]; rfl)
  induction q with
  | ret a => rfl
  | draw l k ih => simp only [Prog.via, fixed, ih]
  | ask z k ih => rw [Prog.via, ← Prog.bind_eq, LowBits.fixed_bind, e, PMF.pure_bind, ih]; rfl

/-- The small cells hold the parts of the cells of the statement. -/
structure Parted (T : Tab (Table.Val (R := R))) (U : Bits R) : Prop where
  streams : ∀ x, U ⟨.streams, x⟩ = T (.streams x)
  rows : ∀ x, U ⟨.rows, x⟩ = T (.rows x)
  pad : ∀ v e, U ⟨.pad, v, e⟩ = (T (.pads v)).map (· e)
  maker : ∀ x n e, U ⟨.maker, x, n, e⟩ = (T (.makers x n)).map (· e)
  guards : ∀ κ, U ⟨.cover, κ⟩ = (T (.guards κ)).map (·.1.1) ∧ U ⟨.key, κ⟩ = (T (.guards κ)).map (fun y => (y.1.2.1, y.2.1)) ∧
    U ⟨.screen, κ⟩ = (T (.guards κ)).map (fun y => (y.1.2.2.1, y.2.2.1)) ∧ U ⟨.factor, κ⟩ = (T (.guards κ)).map fun y => (y.1.2.2.2, y.2.2.2)
theorem parted_of {T T' : Tab (Table.Val (R := R))} {U U' : Bits R} (h : Parted T U) (z : Table R) (S : Bit p → Prop) (a : ∀ z', z' ≠ z → T' z' = T z')
    (b : ∀ y, ¬ S y → U' y = U y)
    (c₁ : ∀ x, (z = .streams x ↔ S ⟨.streams, x⟩) ∧ (z = .streams x → U' ⟨.streams, x⟩ = T' (.streams x)))
    (c₂ : ∀ x, (z = .rows x ↔ S ⟨.rows, x⟩) ∧ (z = .rows x → U' ⟨.rows, x⟩ = T' (.rows x)))
    (c₃ : ∀ v e, (z = .pads v ↔ S ⟨.pad, v, e⟩) ∧ (z = .pads v → U' ⟨.pad, v, e⟩ = (T' (.pads v)).map (· e)))
    (c₄ : ∀ x n e, (z = .makers x n ↔ S ⟨.maker, x, n, e⟩) ∧ (z = .makers x n → U' ⟨.maker, x, n, e⟩ = (T' (.makers x n)).map (· e)))
    (c₅ : ∀ κ, (z ≠ .guards κ → ¬ S ⟨.cover, κ⟩ ∧ ¬ S ⟨.key, κ⟩ ∧ ¬ S ⟨.screen, κ⟩ ∧ ¬ S ⟨.factor, κ⟩) ∧ (z = .guards κ →
      U' ⟨.cover, κ⟩ = (T' (.guards κ)).map (·.1.1) ∧ U' ⟨.key, κ⟩ = (T' (.guards κ)).map (fun y => (y.1.2.1, y.2.1)) ∧
      U' ⟨.screen, κ⟩ = (T' (.guards κ)).map (fun y => (y.1.2.2.1, y.2.2.1)) ∧ U' ⟨.factor, κ⟩ = (T' (.guards κ)).map fun y => (y.1.2.2.2, y.2.2.2))) :
    Parted T' U' := by
  refine ⟨fun x => ?_, fun x => ?_, fun v e => ?_, fun x n e => ?_, fun κ => ?_⟩
  · by_cases q : z = .streams x; exacts [(c₁ x).2 q, by rw [b _ (mt (c₁ x).1.2 q), a _ (Ne.symm q), h.streams]]
  · by_cases q : z = .rows x; exacts [(c₂ x).2 q, by rw [b _ (mt (c₂ x).1.2 q), a _ (Ne.symm q), h.rows]]
  · by_cases q : z = .pads v; exacts [(c₃ v e).2 q, by rw [b _ (mt (c₃ v e).1.2 q), a _ (Ne.symm q), h.pad]]
  · by_cases q : z = .makers x n; exacts [(c₄ x n e).2 q, by rw [b _ (mt (c₄ x n e).1.2 q), a _ (Ne.symm q), h.maker]]
  · by_cases q : z = .guards κ
    · exact (c₅ κ).2 q
    · obtain ⟨d₁, d₂, d₃, d₄⟩ := (c₅ κ).1 q
      rw [b _ d₁, b _ d₂, b _ d₃, b _ d₄, a _ (Ne.symm q)]; exact h.guards κ
/-- Both laws are images of one law. -/
def Twin {α β : Type} (Rel : α → β → Prop) (q : PMF α) (q' : PMF β) : Prop :=
  ∃ (γ : Type) (μ : PMF γ) (f : γ → α) (f' : γ → β), q = μ.map f ∧ q' = μ.map f' ∧ ∀ c, Rel (f c) (f' c)
theorem twin_cell (g : Outer R) (z : Table R) {T U} (h : Parted T U) : Twin (fun r r' => r.1 = r'.1 ∧ Parted r.2 r'.2)
    (lawWith (ro Table.law) (pin Hidden g z) T) (lawWith (ro (fair R)) (cellOf g z) U) := by
  have plain (hz : ¬ Hidden z) (e : cellOf g z = pure (g z)) : Twin (fun r r' => r.1 = r'.1 ∧ Parted r.2 r'.2)
      (lawWith (ro Table.law) (pin Hidden g z) T) (lawWith (ro (fair R)) (cellOf g z) U) :=
    ⟨Unit, .pure (), fun _ => (g z, T), fun _ => (g z, U), by rw [pin, if_neg hz, PMF.pure_map]; rfl, by rw [e, PMF.pure_map]; rfl, fun _ => ⟨rfl, h⟩⟩
  have hid (hz : Hidden z) : lawWith (ro Table.law) (pin Hidden g z) T = z.law.map fun v => ((T z).getD v, put T z ((T z).getD v)) := by
    rw [pin, if_pos hz, lawWith_call, ro_one]
  cases z with
  | streams x =>
    refine ⟨_, _, _, _, hid trivial, ((lawWith_call ..).trans (ro_one (fair R) ⟨.streams, x⟩ U)).trans (congrArg (PMF.map _) (unif_same (n' := ⟨0⟩))), fun c => ?_⟩
    refine ⟨by rw [h.streams], parted_of h _ (· = ⟨.streams, x⟩) (fun _ => put_ne) (fun _ => put_ne) (fun x' => ⟨?_, ?_⟩) (by simp) (by simp) (by simp) (by simp)⟩
    · simpa using eq_comm
    · rintro ⟨⟩; dsimp only; rw [put_self, put_self, h.streams]
  | rows x =>
    refine ⟨_, _, _, _, hid trivial, ((lawWith_call ..).trans (ro_one (fair R) ⟨.rows, x⟩ U)).trans (congrArg (PMF.map _) (unif_same (n' := ⟨0⟩))), fun c => ?_⟩
    refine ⟨by rw [h.rows], parted_of h _ (· = ⟨.rows, x⟩) (fun _ => put_ne) (fun _ => put_ne) (by simp) (fun x' => ⟨?_, ?_⟩) (by simp) (by simp) (by simp)⟩
    · simpa using eq_comm
    · rintro ⟨⟩; dsimp only; rw [put_self, put_self, h.rows]
  | pads v =>
    obtain ⟨fill, e, f⟩ := reads_law (A := Of R) .pad (fun _ => True) (fun e => (v, e)) (fun _ _ _ _ q => (Prod.mk.inj q).2) U
    refine ⟨_, _, _, _, hid trivial, e.trans (congrArg (PMF.map _) (unif_same (n' := ⟨0⟩))), fun c => ?_⟩
    have q : got (k := .pad) U (fun _ => True) (fun e => (v, e)) c = (T (.pads v)).getD c := by
      funext e; simp only [got, if_true, h.pad]; cases T (.pads v) <;> rfl
    refine ⟨q.symm, parted_of h _ (fun y => ∃ e, y = ⟨.pad, v, e⟩) (fun _ => put_ne) (fun y n => (f c).2 y fun e _ q => n ⟨e, q⟩) (by simp) (by simp)
      (fun v' e => ⟨?_, ?_⟩) (by simp) (by simp)⟩
    · simpa using eq_comm
    · rintro ⟨⟩; dsimp only; rw [(f c).1 e trivial, put_self, q]; rfl
  | makers x n =>
    obtain ⟨fill, e, f⟩ := reads_law (A := Of R) .maker (fun _ => True) (fun e => (x, n, e)) (fun _ _ _ _ q => (Prod.mk.inj (Prod.mk.inj q).2).2) U
    refine ⟨_, _, _, _, hid trivial, e.trans (congrArg (PMF.map _) (unif_same (n' := ⟨0⟩))), fun c => ?_⟩
    have q : got (k := .maker) U (fun _ => True) (fun e => (x, n, e)) c = (T (.makers x n)).getD c := by
      funext e; simp only [got, if_true, h.maker]; cases T (.makers x n) <;> rfl
    refine ⟨q.symm, parted_of h _ (fun y => ∃ e, y = ⟨.maker, x, n, e⟩) (fun _ => put_ne) (fun y n => (f c).2 y fun e _ q => n ⟨e, q⟩) (by simp) (by simp) (by simp)
      (fun x' n' e => ⟨?_, ?_⟩) (by simp)⟩
    · exact ⟨by rintro ⟨⟩; exact ⟨e, rfl⟩, by rintro ⟨_, ⟨⟩⟩; rfl⟩
    · rintro ⟨⟩; dsimp only; rw [(f c).1 e trivial, put_self, q]; rfl
  | guards κ =>
    obtain ⟨a₁, a₂, a₃, a₄⟩ := h.guards κ
    let y (c : Guards R) := (T (.guards κ)).getD c
    have n₁ : (⟨.key, κ⟩ : Bit p) ≠ ⟨.cover, κ⟩ := by simp
    have n₂ : (⟨.screen, κ⟩ : Bit p) ≠ ⟨.cover, κ⟩ := by simp
    have n₃ : (⟨.screen, κ⟩ : Bit p) ≠ ⟨.key, κ⟩ := by simp
    have n₄ : (⟨.factor, κ⟩ : Bit p) ≠ ⟨.cover, κ⟩ := by simp
    have n₅ : (⟨.factor, κ⟩ : Bit p) ≠ ⟨.key, κ⟩ := by simp
    have n₆ : (⟨.factor, κ⟩ : Bit p) ≠ ⟨.screen, κ⟩ := by simp
    let put4 (y : Guards R) : Bits R :=
      put (put (put (put U ⟨.cover, κ⟩ y.1.1) ⟨.key, κ⟩ (y.1.2.1, y.2.1)) ⟨.screen, κ⟩ (y.1.2.2.1, y.2.2.1)) ⟨.factor, κ⟩ (y.1.2.2.2, y.2.2.2)
    refine ⟨_, unif (Guards R), _, fun c => (y c, put4 (y c)), hid trivial, ext_mean fun φ => ?_, fun c => ⟨rfl, ?_⟩⟩
    · let e : R.P × (R.P × R.K) × (R.P × R.K) × Factors R ≃ Guards R :=
        ⟨fun w => glue w.1 w.2.1 w.2.2.1 w.2.2.2, fun y => (y.1.1, (y.1.2.1, y.2.1), (y.1.2.2.1, y.2.2.1), (y.1.2.2.2, y.2.2.2)), fun _ => rfl, fun _ => rfl⟩
      rw [mean_map, ← mean_unif_congr e, mean_unif_prod]
      simp only [cellOf, one, mean_lawWith_seq, lawWith_call, ro_one, mean_map, mean_lawWith_pure]
      refine mean_congr _ fun c₁ _ => Eq.trans ?_ (mean_unif_prod _).symm
      refine mean_congr _ fun c₂ _ => Eq.trans ?_ (mean_unif_prod _).symm
      refine mean_congr _ fun c₃ _ => mean_congr _ fun c₄ _ => ?_
      simp only [put_ne n₁, put_ne n₂, put_ne n₃, put_ne n₄, put_ne n₅, put_ne n₆, a₁, a₂, a₃, a₄, y, put4]
      cases T (.guards κ) <;> rfl
    · refine parted_of h _ (fun z => z = ⟨.cover, κ⟩ ∨ z = ⟨.key, κ⟩ ∨ z = ⟨.screen, κ⟩ ∨ z = ⟨.factor, κ⟩) (fun _ => put_ne) (fun z n => ?_) ?_ ?_ ?_ ?_ ?_
      · simp only [not_or] at n
        simp only [put4, put_ne n.1, put_ne n.2.1, put_ne n.2.2.1, put_ne n.2.2.2]
      any_goals simp only [reduceCtorEq, Sigma.mk.injEq, false_and, or_self, iff_self, false_imp_iff, and_self, implies_true]
      intro κ'
      refine ⟨fun n => by simpa using fun q : κ' = κ => n (by rw [q]), fun q => ?_⟩
      obtain rfl : κ = κ' := by simpa using q
      simp only [put4, put_self, Option.map_some, put_ne n₁.symm, put_ne n₂.symm, put_ne n₃.symm, put_ne n₄.symm, put_ne n₅.symm, put_ne n₆.symm]
      exact ⟨rfl, rfl, rfl, rfl⟩
  | _ => exact plain id rfl
theorem fair_all {X α : Type} {Y : X → Type} (D : Prog X Y α) : Fair (fun (_ : Unit) _ => True) (fun _ _ => True) (fun _ _ _ => ()) D () := by
  induction D with
  | ret => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨trivial, fun r _ => ih r⟩
theorem lazy_cellOf (g : Outer R) (q : OnCells R Prop) :
    lazy Table.law (q.via (pin Hidden g)) (fun _ => none) True = lazy (fair R) (q.via (cellOf g)) (fun _ => none) True := by
  rw [lazy_true, lazy_true, lawWith_via, lawWith_via]
  have z : Parted (R := R) (fun _ => none) fun _ => none := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  refine le_antisymm (sim (fun _ => Parted) (fun _ z T U _ h => ?_) (fair_all q) z) (sim (fun _ U T => Parted T U) (fun _ z U T _ h => ?_) (fair_all q) z)
  · obtain ⟨γ, μ, f, f', a, b, c⟩ := twin_cell g z h
    rw [a, b]; exact of_maps μ c
  · obtain ⟨γ, μ, f, f', a, b, c⟩ := twin_cell g z h
    rw [a, b]; exact of_maps μ fun y => ⟨(c y).1.symm, (c y).2⟩
instance (z : Table R) : Countable z.Val := by
  cases z with
  | hash z => cases z <;> infer_instance
  | _ => infer_instance
/-- It is enough to compare two boards on the small cells. -/
theorem win_le {X σ τ : Type} {Y : X → Type} {h : (x : X) → σ → OnCells R (Y x × σ)} {h' : (x : X) → τ → OnCells R (Y x × τ)} {s t} {D : Prog X Y Prop}
    (e : ∀ g, score (fair R) (fun x s => (h x s).via (cellOf g)) s D ≤ score (fair R) (fun x s => (h' x s).via (cellOf g)) t D) : win h s D ≤ win h' t D := by
  rw [win_eq, win_eq]
  refine ((score_eq ..).trans_le (lazy_le_of_pin _ Hidden Hidden _ _ fun g => ?_)).trans_eq (score_eq ..).symm
  have := e g
  rw [score_eq, score_eq] at this
  rw [lazy_cellOf, lazy_cellOf]
  simpa only [via_map, via_serve] using this

end LargeFew.Wire.Fresh
