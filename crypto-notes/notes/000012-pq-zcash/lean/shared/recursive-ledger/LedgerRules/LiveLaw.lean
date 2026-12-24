import LedgerRules.PrunedWindows
import LedgerRules.LiveHist
/-! hGap meets the duties of the history slot, under both windows. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits
open Safe PrunedWindows
variable {W : Type} [DecidableEq W] (o : Ops W) {P : Par} (two : Bool) (hP : P.Ok)

/-- the files that an anchor of index x reads -/
def filesAt (P : Par) (two : Bool) (vs : List (View W)) (x : Nat) : List (List W) := (List.range (x - two.toNat)).map (setOf P two vs)
theorem filesAt_getD {vs : List (View W)} {x j} (h : j < (filesAt P two vs x).length) :
    (filesAt P two vs x).getD j [] = setOf P two vs j := by
  have : j < x - two.toNat := by simpa [filesAt] using h
  simp [filesAt, List.getD_eq_getElem?_getD, this]
include hP
theorem root_take {Q vs s n sn} (r : Run o P (hGap P two Q) vs s) (h : n ≤ vs.length) (rn : Run o P (hGap P two Q) (vs.take n) sn)
    (hl : two = true → P.lag = 0 := by first | assumption | exact nofun) :
    (hGap P two Q).root o sn = hrOf o P (filesAt P two vs (P.x n)) := by
  rw [run_root o two hP rn, List.length_take, Nat.min_eq_left h, hrOf, roots, filesAt]; congr 2
  exact List.map_congr_left fun w m => set_stable two hP (run_inv o two hP r).fit h
    (Nat.lt_of_lt_of_le (List.mem_range.1 m) (x_shut two n))
variable {K : Nat}
omit hP in
theorem shows_dated {mk} {g : Nat × W × W} (h : Shows o (hGap P two K) mk g) :
    dated g = [(g.1, nfAt o P mk g.1), (g.1 + 1, nfAt o P mk (g.1 + 1))] := by
  rw [dated, h.1, h.2, nfAt, nfAt, UInt64.ofNat_add]; rfl
omit hP in
theorem pick_shows {mk t w} {g : Nat × W × W} (h : Shows o (hGap P two K) mk g) (a : two = true ∨ t / P.E = w)
    (b : g.1 = w ∨ g.1 + 1 = w) : pick P two t w g = some (nfAt o P mk w) := by
  have d := shows_dated o two h
  simp only [dated, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at d
  unfold pick
  rw [if_neg (by rcases a with a | a <;> simp [a])]
  rcases b with rfl | rfl <;> simp [d]
theorem hGap_once (ho : Gap.Ord o.lt) (lg : two = true → P.lag = 0) {D vs s} (r : Run o P (hGap P two K) vs s) (nc : NC o.H (zero o) D)
    (fc : ((List.range (P.x vs.length + 1)).flatMap fun x => filesC o P (filesAt P two vs x)) ⊆ D)
    (nz : ∀ d ∈ shown (acts vs), d.2 ≠ zero o) :
    (actsT vs).Pairwise fun g g' => ∀ mk (b : U) n sn ps rows, Shows o (hGap P two K) mk g.2 → Shows o (hGap P two K) mk g'.2 →
      (∃ n1 ≤ g.1, P.x n1 = g.2.1 ∧ b.toNat ≤ (n1 - 1) / P.E) → n ≤ vs.length → P.x n = g'.2.1 →
      Run o P (hGap P two K) (vs.take n) sn → (true, mk, b) ∈ ps →
      ps.length = P.C → gapC o rows ⊆ D → ¬ HistOk o P (hGap P two K) sn g'.2.1 ps rows := by
  have i := run_inv o two hP r
  refine i.apart.imp_of_mem fun {a a'} ma ma' ⟨le, ap⟩ mk b n sn ps rows sh sh' ⟨n1, l1, x1, hb⟩ hn hx rn hm hl c ⟨hs, ok⟩ => ?_
  have b1 : (n1 - 1) / P.E ≤ a.1 / P.E := Nat.div_le_div_right (by omega)
  have b2 : two = true → (n1 - 1) / P.E = a.2.1 := fun e => by rw [← x1, Par.x, lg e]; rfl
  have xm : P.x n ≤ P.x vs.length := Nat.div_le_div_right (by omega)
  have xl : a'.2.1 < 2 ^ 62 := by
    have := x_lt hP i.len; have := hP.d
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show P.dH - P.lgE ≤ 62 by omega); omega
  rw [root_take o two hP r hn rn, hx] at ok
  have snd := fun j => gapChk_sound o P two hP ho (j := j) nc c
    (fun y m => fc (List.mem_flatMap.2 ⟨_, List.mem_range.2 (by omega), m⟩))
    (fun l m z => by obtain ⟨w, _, rfl⟩ := List.mem_map.1 m; exact nz _ (setOf_shown P two z) rfl)
    (fun y m => List.eq_of_mem_replicate (hs ▸ List.mem_map_of_mem m : y.shape ∈ (hGap P two K).shape)) hl ok hm xl
  have i1 := fit_idx two hP (i.fit a ma); have i2 := fit_idx two hP (i.fit a' ma')
  have tm : a.1 / P.E ≤ a'.1 / P.E := Nat.div_le_div_right le
  have inS : ∀ w, (two = true ∨ a.1 / P.E = w) → (a.2.1 = w ∨ a.2.1 + 1 = w) → nfAt o P mk w ∈ setOf P two vs w :=
    fun w p q => (mem_setOf P two).2 ⟨a, ma, pick_shows o two sh p q⟩
  have far : ∀ w, (two = true ∨ a.1 / P.E = w) → (a.2.1 = w ∨ a.2.1 + 1 = w) → w ≠ a'.2.1 ∧ w ≠ a'.2.1 + 1 := fun w p q =>
    ⟨fun e => ap (w, nfAt o P mk w) (by rw [shows_dated o two sh', e]; simp) (pick_shows o two sh p q),
     fun e => ap (w, nfAt o P mk w) (by rw [shows_dated o two sh', e]; simp) (pick_shows o two sh p q)⟩
  generalize a.1 / P.E = T1 at *
  generalize a'.1 / P.E = T2 at *
  cases two
  · have := far T1 (.inr rfl) i1
    rcases snd T1 (by omega) (by simp; omega) with ⟨l, q⟩ | ⟨q, _⟩
    · exact q (filesAt_getD false l ▸ inS T1 (.inr rfl) i1)
    · cases q
  · have := far _ (.inl rfl) (.inl rfl); have := far _ (.inl rfl) (.inr rfl)
    rcases snd a.2.1 (b2 rfl ▸ hb) (by simp; omega) with ⟨l, q⟩ | ⟨_, l, q⟩
    · exact q (filesAt_getD true l ▸ inS _ (.inl rfl) (.inl rfl))
    · exact q (filesAt_getD true l ▸ inS _ (.inl rfl) (.inr rfl))
theorem nf_call (mk : W) (j : U) : (hGap P two K).Nf (val o) mk j = o.H DomainTagNumber.nf [mk, zero o, (val o).n j] := by
  simp only [hGap, nfOf, uN, hP.on]; rfl

def hGap_sound (K : Nat) (ho : Gap.Ord o.lt) (hn : NumInj o) (hl : two = true → P.lag = 0) : Sound o P (hGap P two K) where
  cut := P.cut two
  nfC mk j := [(DomainTagNumber.nf, [mk, zero o, (val o).n j])]
  chkC _ _ _ rows := gapC o rows
  fileC vs := (List.range (P.x vs.length + 1)).flatMap fun x => filesC o P (filesAt P two vs x)
  exp := ⟨cut_lag two hP hl, fun x => (exp_eq two hP x).trans (by rw [Nat.add_mul]; omega)⟩
  nf_tag mk j := ⟨_, _, .head _, nf_call o two hP mk j, .inl rfl⟩
  nf_inj nc a b e := by
    rw [nf_call o two hP, nf_call o two hP] at e
    have := (nc.args (a (.head _)) (b (.head _)) e).2
    simp only [List.cons.injEq, and_true, true_and] at this
    exact ⟨this.1, hn.n this.2⟩
  once r nc fc nz := hGap_once o two hP ho hl r nc fc nz

/-- With two = false: any lag, cut 0, back 1. With two = true: lag 0, cut L, back 2. Capacity: the pooled reads fit K rows. -/
def hGap_law (K : Nat) (ho : Gap.Ord o.lt) (hn : NumInj o) (hl : two = true → P.lag = 0) : Law o P (hGap P two K) where
  toSound := hGap_sound o two hP K ho hn hl
  back := 1 + two.toNat
  size := (2 * (P.dH - P.lgE) + 5, 1 + two.toNat)
  cap x ps := nReads two x ps ≤ K
  live r f n h := win_live o two hP r f n h
  wide := 2 ^ P.dI
  build_ok {vs s ps rows} r l b e _ := by
    have i := run_inv o two hP r
    have := x_lt hP i.len
    unfold HistOk; rw [run_root o two hP r]
    exact gap_build_ok o P two hP (files := filesAt P two vs (P.x vs.length)) (by simp [filesAt]) (by simp [filesAt]; omega)
      (fun l m => by obtain ⟨w, _, rfl⟩ := List.mem_map.1 m; exact set_lt o two hP i w) l b e
  build_some {vs s ps} _ c h _ := by
    refine gap_build_some o P two ho (files := filesAt P two vs (P.x vs.length)) c fun p m sp w mw q => ?_
    have := ((mem_reads two).1 mw).2.1
    rw [filesAt_getD two (by simp [filesAt]; omega)] at q
    exact h p m sp w (by omega) (setOf_shown P two q)
  undo r f e := win_undo o two hP r f e
  small r := win_small o two hP r
omit hP in
/-- the declared capacity: up to index cap every cell has its rows -/
theorem hGap_cap {x} {ps : Ps W} (l : ps.length ≤ P.C) (h : x ≤ (hGap P two K).cap) : nReads two x ps ≤ K := by
  have one : ∀ b, (reads two b x).length ≤ K / P.C := fun b => by
    rw [length_reads]; simp only [hGap] at h
    generalize K / P.C = q at *
    cases two <;> simp at h ⊢
    · omega
    · split <;> omega
  have all : nReads two x ps ≤ ps.length * (K / P.C) := by
    clear l; unfold nReads
    induction ps with
    | nil => simp
    | cons p r ih =>
      have := one p.2.2.toNat
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
      generalize K / P.C = q at *
      split <;> omega
  exact Nat.le_trans all (Nat.le_trans (Nat.mul_le_mul_right _ l) (Nat.mul_div_le _ _))
/-- the constants that the slot declares to the games are those of the law -/
theorem hGap_decl (ho : Gap.Ord o.lt) (hn : NumInj o) (hl : two = true → P.lag = 0) : let l := hGap_law o two hP K ho hn hl
    (hGap P two K).early = l.cut ∧ (hGap P two K).kept = l.back + 1 ∧ l.size.1 ≤ 2 * (P.dH - P.lgE) + 5 ∧ l.size.2 ≤ 2 ∧
    ∀ x ps, ps.length ≤ P.C → x ≤ (hGap P two K).cap → l.cap x ps :=
  ⟨rfl, by simp only [hGap, hGap_law]; omega, Nat.le_refl _, by cases two <;> simp [hGap_law], fun _ _ a b => hGap_cap two a b⟩
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.hGap_law
