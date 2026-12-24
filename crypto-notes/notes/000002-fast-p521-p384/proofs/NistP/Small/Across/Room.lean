import NistP.Small.Across.Fitting
/-! # A call with room for the deepest run has room for each -/
namespace NistP.Small.Across
open Isa Isa.Core Isa.X86 Isa.Sym Aeneas Aeneas.Join
variable {env : Env} {p : Program} {entry S n : ℕ} {control : W} {x : Handed} {A : Abi} {β : ℕ → W}

/-- The addresses, with the stack beginning k bytes raised -/
def raised (p : Program) (k : ℕ) (β : ℕ → W) (j : ℕ) : W := if j = p.data.length then β j + .ofNat 64 k else β j

theorem raised_off {k j} (h : j ≠ p.data.length) : raised p k β j = β j := if_neg h
theorem raised_addr {k j} (o) (h : j ≠ p.data.length) : addr (raised p k β) j o = addr β j o := by rw [addr, raised_off h, addr]
theorem raised_at (k o) : addr (raised p k β) p.data.length o = addr β p.data.length (k + o) := by
  simp only [addr, raised, if_true, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem region_up (le : n ≤ S) (n0 : 0 < n) (l : List ℕ) (y) (hy : y ∈ dataRegions 0 p.data ++ apartFrom l ((x.call entry n).regions A p.data.length)) :
    ∃ z ∈ dataRegions 0 p.data ++ apartFrom l ((x.call entry S).regions A p.data.length), z.base = y.base ∧ z.w = y.w ∧
      if y.base = p.data.length then z.lo ≤ S - n + y.lo ∧ z.hi = S - n + y.hi else z = y := by
  rcases List.mem_append.1 hy with h | h
  · obtain ⟨i, d, e, rfl⟩ := dataRegions_mem h
    have := (List.getElem?_eq_some_iff.1 e).1
    exact ⟨_, List.mem_append_left _ h, rfl, rfl, by rw [if_neg (by simp; omega)]⟩
  · simp only [apartFrom, Handed.call, Call.regions, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at h
    obtain ⟨⟨h, lt⟩, k⟩ := h
    rcases h with rfl | rfl | h
    · exact ⟨⟨_, 0, S, true⟩, List.mem_append_right _ (List.mem_filter.2 ⟨by simp [Handed.call, Call.regions]; omega, k⟩), rfl, rfl, by simp only [if_true]; omega⟩
    · exact ⟨⟨_, S, S + Call.above A, false⟩, List.mem_append_right _ (List.mem_filter.2 ⟨by simp [Handed.call, Call.regions] at lt ⊢; omega, k⟩), rfl, rfl, by simp only [if_true]; omega⟩
    · refine ⟨y, List.mem_append_right _ (List.mem_filter.2 ⟨?_, k⟩), rfl, rfl, by rw [if_neg (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)]⟩
      simp only [Handed.call, Call.regions, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]; exact ⟨.inr (.inr h), lt⟩

theorem Entered.less {back saved s} (k : Entered env p entry S ⟨A, β, back, saved⟩ control x s) (n0 : 0 < n) (le : n ≤ S) (md : (S - n) % 16 = 0) :
    Entered env p entry n ⟨A, raised p (S - n) β, back, saved⟩ control x s := by
  have lies {j k l μ} (h : Lies μ β (p.data.length + (j + 1)) k l) : Lies μ (raised p (S - n) β) (p.data.length + (j + 1)) k l := fun o q => by rw [raised_addr o (by omega)]; exact h o q
  refine ⟨fun l hl => ?_, k.rip, k.stop, fun j d e o ho => ?_, ?_, fun e he => ?_, k.fixed, k.kept, ⟨lies k.words.1, lies k.words.2.1, lies k.words.2.2⟩, lies k.bytes.1, lies k.bytes.2.1, lies k.bytes.2.2⟩
  · have L := k.layout l hl
    dsimp only at L ⊢
    have big : (β p.data.length).toNat + S ≤ 2 ^ 64 := L.nowrap ⟨_, 0, S, true⟩ (List.mem_append_right _ (List.mem_filter.2 ⟨by simp [Handed.call, Call.regions]; omega, by simp at hl; rcases hl with rfl | rfl <;> simp⟩))
    have at' : (raised p (S - n) β p.data.length).toNat = (β p.data.length).toNat + (S - n) := by
      simp only [raised, if_true, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have up (y) (hy : y ∈ dataRegions 0 p.data ++ apartFrom l ((x.call entry n).regions A p.data.length)) : ∃ z ∈ dataRegions 0 p.data ++ apartFrom l ((x.call entry S).regions A p.data.length),
        z.base = y.base ∧ z.w = y.w ∧ (β z.base).toNat + z.lo ≤ (raised p (S - n) β y.base).toNat + y.lo ∧ (raised p (S - n) β y.base).toNat + y.hi = (β z.base).toNat + z.hi := by
      obtain ⟨z, a, b, c, d⟩ := region_up le n0 l y hy
      refine ⟨z, a, b, c, ?_⟩
      split at d <;> rename_i e
      · rw [b, e, at']; omega
      · rw [d, raised_off e]; exact ⟨le_rfl, rfl⟩
    refine ⟨fun j d e => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy y' hy' w ne => ?_⟩
    · rw [raised_off (List.getElem?_eq_some_iff.1 e).1.ne]; exact L.data j d e
    · obtain ⟨z, a, -, -, -, e⟩ := up y hy; exact e ▸ L.nowrap z a
    · have h1 := L.align _ List.mem_cons_self
      have h2 := L.align _ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [Handed.call, Call.aligns, List.mem_cons, List.not_mem_nil, or_false] at hy h1 h2
      rcases hy with rfl | rfl
      · simp only [at']; omega
      · rw [raised_off (by omega)]; exact h2
    · obtain ⟨z, a, b, c, d, e⟩ := up y hy
      obtain ⟨z', a', b', -, d', e'⟩ := up y' hy'
      have := L.sep z a z' a' (c ▸ w) (by rwa [b, b'])
      omega
  · rw [raised_addr o (List.getElem?_eq_some_iff.1 e).1.ne]; exact k.data j d e o ho
  · rw [k.sp]; simp only [raised, if_true, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.sub_add_cancel le]
  · exact (k.args e he).trans (raised_off (by omega)).symm

theorem ForeignOn.less {pick As symbol more place Y} {stack : List ℕ → ℕ → ℕ} (h : ForeignOn pick env p entry S As symbol more control place Y)
    (r : ∀ x, pick x → 0 < stack x.prog x.n ∧ stack x.prog x.n ≤ S ∧ (S - stack x.prog x.n) % 16 = 0) :
    ForeignBy pick env p entry stack As symbol more control (fun x => ((place x).1, raised p (S - stack x.prog x.n) (place x).2)) Y := fun x m pr w t a b o ho i => by
  obtain ⟨hA, back, saved, s, u, k, ends⟩ := h x m pr w t a b o ho i
  obtain ⟨n0, le, md⟩ := r x ho
  refine ⟨hA, back, saved, s, u, k.less n0 le md, fun q s' e hr ret st safe => ?_⟩
  obtain ⟨m', mem, out, y0, y1, y2, y3, y4, y5, y6⟩ := ends q s' e hr ⟨ret.rip, ret.sp, ret.saved, ret.control, fun a => (ret.rest a).imp_right fun ⟨y, hy, o, ho, e⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨(0, S), by simp, S - stack x.prog x.n + o, by simp only at ho ⊢; omega, e.trans (raised_at _ o)⟩
      · exact ⟨(2, _), by simp, o, ho, e.trans (raised_addr o (by omega))⟩
      · exact ⟨(6, _), by simp, o, ho, e.trans (raised_addr o (by omega))⟩⟩ st fun v hv => (safe v hv).imp_right fun ⟨y, hy, o, lo, hi, ad, wr⟩ => by
    have all (l : List Region) : apartFrom [] l = l := by simp [apartFrom]
    obtain ⟨z, a, b, c, d⟩ := region_up (entry := entry) le n0 [] y (by rwa [all])
    rw [all] at a
    split at d <;> rename_i e
    · exact ⟨z, a, S - stack x.prog x.n + o, by omega, by omega, by rw [ad, b, e, raised_at], c ▸ wr⟩
    · exact ⟨z, a, o, d ▸ lo, d ▸ hi, by rw [ad, raised_addr o e, b], c ▸ wr⟩
  exact ⟨m', mem, out, y0, y1, y2, y3, y4, fun o q => (congrArg s'.mem (raised_addr o (by omega))).trans (y5 o q), fun o q => (congrArg s'.mem (raised_addr o (by omega))).trans (y6 o q)⟩

variable [Routines] [Paces] {As call} {C : Curve} {D : Dump} {R : C.S} {X : Format C.p} {free : List ℕ} {symbol rest P a place Y} {stack : List ℕ → ℕ → ℕ}

/-- S bytes of stack are room for END 1 and for each run. -/
def roomy (D : Dump) (stack : List ℕ → ℕ → ℕ) (S : ℕ) : Bool := (wipeRun D :: (reach D).map D.runOf).all fun r => let k := stack r.prog r.out; 0 < k && k ≤ S && (S - k) % 16 == 0

omit [Routines] in
theorem roomy_elim (h : roomy D stack S) (x) (a : Asked D free x) : 0 < stack x.prog x.n ∧ stack x.prog x.n ≤ S ∧ (S - stack x.prog x.n) % 16 = 0 := by
  have k {r} (m : r ∈ wipeRun D :: (reach D).map D.runOf) (F : x.Fits r free) : 0 < stack x.prog x.n ∧ stack x.prog x.n ≤ S ∧ (S - stack x.prog x.n) % 16 = 0 := by
    have := List.all_eq_true.1 h r m
    rw [← F.prog, ← F.sizes.2.2.2.1] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at this
    exact this
  exact a.elim (k (.head _)) fun ⟨_, hi, F⟩ => k (.tail _ (List.mem_map_of_mem hi)) F

variable (M : AssemblyBy env p As entry stack call C D R X free) (r : roomy D stack S)
include M r

theorem Stands.crossed_in (h : ForeignOn (Asked D free) env p entry S As symbol (rest.toList.map .int) control place Y) (s : Stands C D R X symbol free rest P a n) : AnswersFrom Y C D X P a n :=
  s.crossed_by M (h.less (roomy_elim r))
theorem Drops.crossed_in {but} (h : ForeignOn (Asked D free) env p entry S As symbol (rest.toList.map .int) control place Y) (s : Drops C D symbol free rest P a n but) :
    ForgetsFrom P Y (Text.entry D a n true) 27 (cellsOf (outBytes D.form.size a)) but := s.crossed_by M (h.less (roomy_elim r))
theorem Clears.crossed_in (Z : Silent env p As call D) (bl : Blind D place) (h : ForeignOn (Asked D free) env p entry S As symbol (rest.toList.map .int) control place Y) (s : Clears C D symbol free rest P a n) :
    ForgetsFrom P Y (Text.entry D a n true) 27 (cellsOf (outBytes D.form.size a)) fun _ => false :=
  s.crossed_by M Z (fun i hi q x x' e e' z k => by
    simp only [Prod.mk.injEq] at z
    simp only [bl i hi q x x' e e' (by simp only [z]) k, e, e', z]) (h.less (roomy_elim r))

end NistP.Small.Across
