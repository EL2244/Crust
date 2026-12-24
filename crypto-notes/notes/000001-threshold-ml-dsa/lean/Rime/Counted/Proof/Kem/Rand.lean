import Rime.Counted.Proof.Kem.Use
import Rime.Counted.Proof.Library.Programs.SimSparse
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option maxRecDepth 100000
namespace Rime.Counted.Kem
open Classical Common Cost.Val Rime Rime.Keygen
open Common (Prog call sample unif)
open Cost.Data (code)
open Rime.Counted.Library.Programs (asking size_le_of_lt)
open Rime.Counted.Library.Programs.Safe
open Rime.Counted.Library.Programs.Sparse (atList ex_sparse)
open scoped ENNReal
variable {x : Caps}

scoped instance injHidden : Inj (HiddenKey x.G) := ⟨by
  rintro (a | a | a) (b | b | b) e <;> first | (cases (pair.inj e).1; done) | skip
  · exact congrArg _ (Subtype.ext (Inj.out (α := Fin x.ρ.n) (pair.inj e).2))
  · have := Prod.mk.inj (Inj.out (α := Fin x.ρ.n × Fin x.ρ.n) (pair.inj e).2)
    exact congrArg _ (congrArg _ (Subtype.ext (Prod.ext (Subtype.ext this.1) (Subtype.ext this.2))))
  · rfl⟩
theorem party_size [Fair x] (j : Fin x.ρ.n) : (code j).size ≤ 4 := size_le_of_lt (d := 3) (by have := parties_le (x := x); omega)
theorem size_tagged (t : ℕ) (w : Val) (h : t < 16 := by decide) : (pair (num t) w).size ≤ w.size + 6 := by
  have : t.size ≤ 4 := Nat.size_le.2 h
  simp only [Val.size]; omega
scoped instance smallHidden [Fair x] : _root_.Cost.Small (HiddenKey x.G) 12 := ⟨by
  rintro (a | a | a)
  · have := party_size a.1; change 1 + (code a.1).size + 1 ≤ _; omega
  · have := party_size a.1.1.1; have := party_size a.1.2.1
    change (pair (num 1) (pair (code a.1.1.1) (code a.1.2.1))).size ≤ _; simp only [Val.size, Nat.size_one]; omega
  · exact (size_tagged 2 (num 0)).trans (by decide)⟩
theorem use_size {u : Use} (h : UseFits u) : (code u).size ≤ 554 := by
  have d (l : Dig) : (code l).size ≤ 514 := Small.out l
  cases u with
  | id k l =>
    have := size_le_of_lt (d := 32) h; have := d l
    exact (size_tagged 0 (pair (code k) (code l))).trans (by simp only [Val.size]; omega)
  | mask k l =>
    have := size_le_of_lt (d := 23) h; have := d l
    exact (size_tagged 1 (pair (code k) (code l))).trans (by simp only [Val.size]; omega)
  | tag => exact h.elim
  | nonce l | sd l | rnd l | coins l | piece l | seeds l | dither l => exact (size_tagged _ (code l) (by simp)).trans (by have := d l; omega)
theorem hidden_few [Fair x] (p : HiddenKey x.G → Bool) : (Finset.univ.toList.filter p).length ≤ 31 := by
  have g : Fintype.card (HonestParty x.G) ≤ 5 := (Fintype.card_subtype_le _).trans ((Fintype.card_fin _).trans_le parties_le)
  have := Nat.mul_le_mul g g
  have := (Fintype.card_subtype_le fun y : HonestParty x.G × HonestParty x.G => x.G.pairs ∧ y.1.1 < y.2.1).trans_eq (Fintype.card_prod ..)
  refine (List.length_filter_le ..).trans ?_
  rw [Finset.length_toList, Finset.card_univ, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit]; omega
theorem hidden_made [Fair x] (p : HiddenKey x.G → Bool) : Made 404 fun c => ∀ E v,
    Ev E v (Finset.univ.toList.filter p) (many (sized 12) 31) c 404 := by
  have h : many (sized 12) 31 _ (code (Finset.univ.toList.filter p)) := (many_code fun y _ => ⟨rfl, Small.out y⟩).le (hidden_few p)
  have s := (code_of_many h).2; have := hidden_few p
  exact ⟨quote _, fun E v => ⟨_, _, run_quote E v _, h, by omega⟩, by rw [size_quote]; omega⟩
theorem key_drawn {Q : Type} {R : Q → Type} {J : Port Q R} {E δ v} [Flips E] :
    _root_.Cost.Ex E δ J v (sample (unif Key)) (sized 258) (bytes_fixed 32).code (40 * 32 + 8 * wd 32 + 64) := (bytes_fixed 32).spec E δ _ _ _ v
theorem keys_drawn {ι Q : Type} [Fintype ι] [_root_.Cost.Data ι] [Inj ι] {R : Q → Type} {J : Port Q R} {E δ v c n k} [Flips E] {l : List ι}
    (h : Ev E v l (many (sized 12) k) c n) : _root_.Cost.Ex E δ J v (sample (unif (ι → Key))) (atList l (4 * 12 + 258) (sized 258))
      (Library.Programs.Sparse.sparseCode c (bytes_fixed 32).code) (n + 1 + k * (40 * 32 + 8 * wd 32 + 64 + 2 * 12 + 19 + k.size + 23) + 16) :=
  ex_sparse h key_drawn fun _ _ u => u.2
theorem keys_first {ι : Type} [Fintype ι] [_root_.Cost.Data ι] [Inj ι] (F : Prf) (i : ι) {J E δ v c n} {r : _root_.Cost.Rep (ι → Key)}
    (h : _root_.Cost.Ex E δ J v (sample (unif (ι → Key))) r c n) : _root_.Cost.Ex E δ J v ((toKey F i).first ()) (both any r) (.comp (.pair (.num 0) .snd) (.pair .id c)) (n + 6) :=
  exLe (exMap h fun z => evPair (ev_num 0 1) (ev_snd z.ok) (fun _ _ => trivial) fun _ => id) (by omega)
variable (i : HiddenKey x.G)
abbrev early := Finset.univ.toList.filter fun h => decide (rank (HiddenKey x.G) h < rank (HiddenKey x.G) i)
def keyed : _root_.Cost.Rep (HiddenKey x.G → Key) := fun K w => table (sized 258) K w.fst ∧ asSet (early i) w.snd
abbrev randLow (x : Caps) (φ : Fees) := asking (gamePort Use.Ans (2 ^ 10) φ) (keyPort x φ)
variable [F : Fair x]
theorem rand_first : Made 1500 fun c => ∀ (E : Library) φ [Lends E x φ] δ w,
    _root_.Cost.Ex E δ (randLow x φ) w ((toKey x.W₀.prf i).first ()) (both any (keyed i)) c 50000 := by
  apply Exists.intro; refine ⟨fun E φ _ δ w => ?_, ?_⟩
  · have D := keys_drawn (δ := δ) (J := randLow x φ) ((hidden_made (x := x) fun _ => true).spec E w)
    have D' := D.recode (r₁ := keyed i) fun z => ((ev_id z.ok).two ((hidden_made _).spec E _).members).as
      fun _ ⟨_, _, e, p, p'⟩ => e ▸ ⟨fun h => p.1 h (by simp), p'⟩
    exact exLe (keys_first _ i D') (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem rand_host : Made 3200 fun c => ∀ (E : Library) φ [Lends E x φ] δ (y : HiddenKey x.G × Use) K t, UseFits y.2 → keyed i K t →
    _root_.Cost.Ex E δ (randLow x φ) (pair (code y) t) ((toKey x.W₀.prf i).host y K) (both exact (keyed i)) c
                  (blocks y.2 * (φ.ψ + φ.cell) + φ.req + useSteps y.2 + 700) := by
  apply Exists.intro; refine ⟨fun E φ _ δ y K t hy ht => ?_, ?_⟩
  · obtain ⟨h, u⟩ := y
    have H : Ev E (pair (code (h, u)) t) h (sized 12) (.comp .fst .fst) 3 := ⟨_, _, rfl, small_of rfl, le_rfl⟩
    have U : Ev E (pair (code (h, u)) t) u (coded UseFits) (.comp .snd .fst) 3 := ⟨_, _, rfl, ⟨rfl, hy⟩, le_rfl⟩
    have T : Ev E (pair (code (h, u)) t) K (table (sized 258)) (.comp .fst .snd) 3 := ⟨_, _, rfl, ht.1, le_rfl⟩
    have S : Ev E (pair (code (h, u)) t) (early i) asSet (.comp .snd .snd) 3 := ⟨_, _, rfl, ht.2, le_rfl⟩
    have I : Ev E (pair (code (h, u)) t) i (sized 12) (quote (code i)) 12 := ⟨_, _, run_quote .., small_of rfl, Small.out i⟩
    have : (code u).size ≤ 554 := use_size hy
    dsimp only [toKey]
    apply exLe
    · apply exIte inferInstance
      · intro _
        apply onAsk (below (U := gamePort Use.Ans (2 ^ 10) φ) (s := 554) (f := φ.req) U
          fun _ g => ⟨⟨congrArg Sum.inl g.1, this.trans (by norm_num)⟩, g.1 ▸ this, le_rfl⟩)
        exact fun r => exRet (evPair (ev_snd r.ok) (ev_snd ht).inRound (fun _ => id) fun _ => id)
      · intro _
        apply exIte (Ev.test (p := h ∈ early i) (evMem (h := S) (h' := H)) (by simp))
        · intro _
          apply onAsk (beside (W := keyPort x φ) (s := 567) (f := blocks u * φ.cell) (y := ()) (r := fun _ w => w = code (h, u))
            ⟨_, 1, (rfl : run E .fst _ = _), rfl, le_rfl⟩ fun _ g => ⟨⟨congrArg Sum.inl g, hy⟩, by
              have := Small.out h; rw [g]; change (code h).size + (code u).size + 1 ≤ _; omega, le_rfl⟩)
          exact fun r => exRet (evPair (ev_snd r.ok) (ev_snd ht).inRound (fun _ => id) fun _ => id)
        · have : Source (pair (code (h, u)) t) K := ⟨⟩
          exact fun _ => exRet (evPair (Ev.want (e := x.W₀.prf.use (K h) u) (r := exact)) (ev_snd ht) (fun _ => id) fun _ => id)
    · rw [Nat.mul_add]; omega
  · have : Sized (quote (code i)) 12 := ⟨(size_quote _).trans_le (Small.out i)⟩
    exact Sized.out.trans (by decide +kernel)
omit F in
theorem rand_cert : RandCert x (4800 + 4) { a := 7000, ψ := 1, cell := 1, req := 1 } { a := 50000 } := fun i => each_of fun F => by
  refine ⟨⟨(rand_first i).code, .num 0, .comp (rand_host i).code (.pair (.comp .snd .fst) .snd), .fst⟩, ?_,
    fun E φ _ δ _ N u _ => ⟨fun _ => keyed i, ?_⟩⟩
  · simp only [Reduction.size]
    exact (add_le_add (add_le_add (add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  have C := certTo (L := toKey x.W₀.prf i) (N := 1) (u := u) (o := fun _ => false) (rI' := any)
    (U := hiddenPort x { φ with op := Price.at { a := 7000, ψ := 1, cell := 1, req := 1 } φ }) (fun _ => keyed i)
    (M := ⟨(rand_first i).code, .num 0, .comp (rand_host i).code (.pair (.comp .snd .fst) .snd), .fst⟩)
    (fun _ w _ => (rand_first i).spec E φ δ w) (fun _ _ _ _ _ _ e => by cases e) ?_ fun _ _ a w s t (h : sized 2 a w) _ => passed h
  · rw [add_comm] at C
    exact ⟨fun i w h => (C.first i w h).mono fun _ _ _ g => by simpa [Price.at] using g, C.ans 0 zero_le_one, C.host 0 zero_lt_one,
      C.last 0 zero_le_one⟩
  · rintro - - y v s t - ⟨_, ⟨⟩, ⟨rfl, g⟩, -⟩ hs
    refine exLe (((rand_host i).spec E φ δ y s t g hs).after rfl) ?_
    have : 1 ≤ blocks y.2 ∧ useSteps y.2 + 706 ≤ blocks y.2 * 7000 := by cases y.2 <;> dsimp only [useSteps, blocks] <;> decide +kernel
    have := Nat.mul_le_mul_right φ.req this.1
    simp only [Price.at, hiddenPort, Library.Programs.port, Nat.mul_add, one_mul]; omega
end Rime.Counted.Kem
