import Twins.HistoryLastStep
import Twins.JoinFurtherTables
import Twins.ToyBindingsRuns
import Twins.ToyCompleteness
import Mathlib.Tactic.LinearCombination
/-! A toy for history formats: one node that must hold two history proofs, one full and one light. -/
open Classical
noncomputable section
namespace LazyTwins.HistoryToy
open Sys
inductive Tag | step (n : ℕ) | node | leaf (b : Bool) deriving DecidableEq
inductive C0 (K : Type) | step (n : ℕ) (p : K) (m : K × K) | his (f : Bool) (k : Tag) (b : K × K × K) | app (c : K)
abbrev ty (K C Rec : Type) : Ty :=
  { C := C, V := K × K, G := K, Key := Unit, Id := Bool, PD := Unit, FD := Unit, M := K × K, Col := Unit, Root := K,
    Acc := Unit, Rec := Rec, Y := Unit, Pad := Unit, F := K, Pt := (K × K ⊕ K) × K, H := Unit, Cl := Unit, W := Rec, Tst := K × K }
abbrev hty (K W : Type) : HTy := ⟨Tag, K × K × K, K, K, W⟩
/-- a node's record (calls, two history proofs) or a history proof's (one ledger call) -/
structure Rec (K : Type) where (tbl : List (C0 K × K × K)) (kid : Bool → HNode (ty K Unit Unit) (hty K Unit)) (c : K) (v : K × K)
abbrev T (K : Type) : Ty := ty K (C0 K ⊕ Bool × Rec K) (Rec K)
abbrev U (K : Type) : HTy := hty K (Rec K × K)
variable {K : Type} [Field K]
def cv (c : HNode (ty K Unit Unit) (hty K Unit)) : HNode (T K) (U K) := ⟨c.x, c.bs, c.ops, c.v0⟩
def lift (l : List (C0 K × K × K)) : L (T K) := l.map fun q => (.inl q.1, q.2)
def rh (c : K) (v : K × K) : Rec K := ⟨[], fun _ => ⟨0, [], fun _ => [], 0⟩, c, v⟩
def mkS (chk : K → Rec K → Prop) : Sys (T K) :=
  { dg := Prod.fst, zero := 0, col0 := (), reg := (), kdf := fun _ _ => none, ks := fun _ => none,
    enc := fun _ e => match e with
      | .step (.inl _) n p m => some (.inl (.step n p m)) | .rcd i R => some (.inr (i, R)) | _ => none
    dom := fun _ _ => (), fdom := fun _ _ => (), leaf := fun _ => true, len := fun _ => 0,
    st := fun m => (⟨true, 0, .inr m.1⟩, m.2), rt := fun _ _ _ => none, ht := fun _ _ => 0, kn := fun _ _ _ _ => [],
    pd := fun _ _ _ => none, mix := fun _ _ => 0, fh := fun _ _ => [], qs := fun _ _ => [],
    dec := fun _ _ _ v0 _ => v0 = 0,
    xi := fun _ t => (match t with | [(m, v)] => .inl (m.1, v.2) | _ => .inr 0, (t.head?.map (·.2.1)).getD 0)
    ev := fun R x => match x.1 with | .inl (r, y) => if chk r R then 0 else y | .inr y => R.c + y * R.v.1
    claims := fun _ _ _ => [], bad := fun _ _ m s v => (∃ R ∈ s.1, ¬ chk m.1 R) ∧ v.2 = 0,
    Ext := fun t => match t with | [(_, (some R, _), _)] => R | _ => rh 0 0
    accCl := fun _ _ => (), tru := fun _ => True, fdec := fun _ _ _ _ _ => False, fbad := fun _ _ _ _ _ => False,
    valid := fun s W => s.id = true ∧ ∃ r, s.x = .inr r ∧ chk r W, Lam := fun _ W => W,
    frame := fun _ W => ⟨(), (W.kid true).x + (W.kid false).x, (), [], [], (), ()⟩,
    pairs := fun i R => if i then lift R.tbl else [(.inl (.app R.c), R.v)], ok := fun t v => v = t,
    links := fun _ _ => [], allow := fun _ l => l = [], app := fun _ W _ => .ret ((W.kid true).x + (W.kid false).x),
    trap := fun _ _ => False, isApp := fun c => ∃ x, c = .inl (.app x), cst := [] }
def rank : Tag → ℕ | .step n => n + 2 | .node => 1 | .leaf _ => 0
def wn : Tag → K × K × K → Tag → Option K
  | .step (n + 1), b, .step j => if j = n then some b.1 else none | .step 1, b, .node => some b.2.1
  | .node, b, .leaf s => some (if s then b.2.2 else b.2.1) | _, _, _ => none
omit [Field K] in
theorem wn_low (k) (b : K × K × K) (j g) (x : wn k b j = some g) : rank j < rank k := by
  rcases k with (_ | _ | n) | _ | _ <;> rcases j with j | _ | _ <;> simp [wn, rank] at x ⊢ <;> omega
/-- f = true: full twin, x is the digest of a listed call on the column; f = false: light, x = h (column), h code -/
def mkH (h : K → K) (f : Bool) (links : Bool → Rec K → List (Link (T K))) : HSys (T K) (U K) where
  enc k b := some (.inl (.his f k b))
  rank := rank
  wn := wn
  stp := .step
  len := 1
  ls := if f then some 0 else none
  lam b := b.2.2
  hid := false
  qs _ := [(1, [.node, .leaf false])]
  colOf _ bs := (bs.getLast?.map (·.1)).getD 0
  col0 := 0
  dec x t cols v0 := ∃ b v l w c, t = [(b, v), ((0, x, l), w)] ∧ cols = [c] ∧ if f then v0 = c + v.2 * x else h c = x
  xi t := (.inr ((t.head?.map (·.2.2)).getD 0), (t.head?.map (·.2.1)).getD 0)
  bad t _ s v := ∃ b R o w, t = [(b, (some R, o), w)] ∧ R.v.1 ≠ b.2.1 ∧
    v.2 = (s.2 [.node, .leaf false] - R.c) / (R.v.1 - b.2.1)
  Ext | [(_, (_, o), _), (_, (R, _), _)] => (R.getD (rh 0 0), o [.node, .leaf false]) | _ => (rh 0 0, 0)
  valid x w := if f then w.1.c = w.2 ∧ w.1.v.1 = x else h w.2 = x
  Lam w := w.1
  hist i W := if i then [cv (W.kid f)] else []
  links := links
variable (h : K → K)
def ver0 (f : Bool) := (mkH h f fun _ _ => []).ver (mkS fun _ _ => True)
def chk (r : K) (R : Rec K) : Prop :=
  r = (R.kid true).x + (R.kid false).x ∧ ∀ f, (run (get (lift R.tbl)) (ver0 h f (cv (R.kid f)))).isSome
def S : Sys (T K) := mkS (chk h)
def H (f : Bool) : HSys (T K) (U K) := mkH h f fun i R => ((mkH h f fun _ _ => []).hist i R).filterMap fun c =>
  (mkH h f fun _ _ => []).link c ((run (get (lift R.tbl)) (ver0 h f c)).getD [])
variable {h} {D : L (T K)}
theorem ver_eq (f c) : (H h f).ver (S h) c = ver0 h f c := by
  have h1 : ∀ bs, (H h f).chain (S h) bs = (mkH h f fun _ _ => []).chain (mkS fun _ _ => True) bs := fun bs => by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp only [HSys.chain, ih]; rfl
  have h2 : ∀ r k b es, (H h f).down (S h) k b r es = (mkH h f fun _ _ => []).down (mkS fun _ _ => True) k b r es := fun r => by
    induction r with
    | nil => rintro k b (_ | _) <;> rfl
    | cons j r ih => rintro k b (_ | _); rfl; simp only [HSys.down, ih]; rfl
  simp only [ver0, HSys.ver, h1, h2]; rfl
theorem parse_none {c} (x : ∀ n p m, c ≠ .step n p m) : (S h).parse (.inl c) = none := dif_neg fun ⟨e, y⟩ => by
  rcases e with ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ | _ <;> cases y
  exact x _ _ _ rfl
theorem keys : (S h).Keys D where
  inj e e' c x y := by
    rcases e with ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ | _ <;> cases x <;>
      rcases e' with ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ | _ <;> cases y <;> rfl
  key _ := rfl
  cst := List.nil_subset _
theorem sound : (S h).Sound where
  noclaim _ _ _ _ := rfl
  HFold _ _ _ _ _ _ _ d := d.elim
  HGates O s W _ v _ := by
    obtain ⟨_, r, e, c⟩ := v
    exact ⟨⟨fun _ => (0, []), by rw [e, c.1]; rfl, fun _ => rfl, rfl, fun _ m => (nomatch m), rfl, fun n => (n rfl).elim⟩, .inl rfl⟩
  norec i R q hq e := by
    cases i
    · cases List.mem_singleton.1 hq; cases e
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hq; cases e
  HProof s lam R t v0 _ l g d e _ n := by
    rcases t with _ | ⟨⟨m, ⟨_, o⟩, v⟩, _ | _⟩ <;> cases l
    cases g; cases d
    refine ⟨⟨rfl, _, rfl, by_contra fun x => n.1 ⟨⟨_, rfl, x⟩, ?_⟩⟩, rfl⟩
    exact (e.trans (if_neg x)).symm
theorem hsound (f) : (H h f).Sound (S h) where
  inj _ _ _ _ _ x y := by cases x; cases y; rfl
  low := wn_low
  stp _ _ e := Tag.step.inj e
  apart k b c x := by cases x; rw [cls, parse_none (by simp)]; dsimp only [Option.map, Option.getD]; split_ifs <;> simp
  ls n e := by cases f <;> cases e; exact Nat.zero_le _
  HProof x t v0 l d e n := by
    rcases t with _ | ⟨⟨b, ⟨_, o⟩, v⟩, _ | ⟨⟨b', ⟨R, o'⟩, w⟩, _ | _⟩⟩ <;> cases l
    obtain ⟨_, _, l, _, _, d1, d2, d3⟩ := d
    cases d1; cases d2
    cases f
    · exact ⟨d3, fun n => (n rfl).elim⟩
    obtain ⟨R, rfl, e'⟩ : ∃ R', R = some R' ∧ R'.c + v.2 * R'.v.1 = v0 := Option.map_eq_some_iff.1 (e (Option.some_ne_none 0))
    have d : v0 = o [.node, .leaf false] + v.2 * x := d3
    have : R.v.1 = x := by_contra fun y => n.1 ⟨_, _, _, _, rfl, y, by
      rw [eq_div_iff (sub_ne_zero.2 y)]; change v.2 * (R.v.1 - x) = o _ - _; linear_combination e' + d⟩
    exact ⟨⟨by change R.c = o _; rw [this] at e'; linear_combination e' + d, this⟩, fun _ => rfl⟩
  HGates O s W _ v t := by
    obtain ⟨⟨i, _, _⟩, rfl, r, -, c⟩ : ∃ s' : Stm (T K), s' = s ∧ ∃ r, s.x = .inr r ∧ chk h r W := ⟨s, rfl, v.2⟩
    cases v.1
    refine ⟨fun c => (run (get (lift W.tbl)) (ver0 h f c)).getD [], fun x hx => ?_, rfl⟩
    cases List.mem_singleton.1 hx
    obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 (c.2 f)
    simp only [ver_eq, e]
    refine run_mono (fun c v e => ?_) e
    have := get_mem e
    rw [on, if_pos ⟨_, this, rfl⟩]; exact congrArg _ (t _ this)
theorem flat (f R) : ((S h).plus [H h true, H h false]).links (H h f).hid R = [] := rfl
/-- all ids hashed; a link shows the last state -/
def b0 : Com (T K) := ⟨fun _ => False, fun _ => 0, fun x => (0, x.2), fun _ => 0, fun _ _ _ => [], fun _ _ _ _ => False, fun _ _ _ => True⟩
theorem soundBoth : (S h).SoundBoth b0 where
  toBase := sound.toBase
  norec := sound.norec
  an _ := ⟨le_rfl, fun _ => rfl⟩
  HHashed s lam R t v0 x _ p r e := sound.HProof s lam R t v0 x p.1 (by
    obtain ⟨y, y1, y2⟩ := Option.map_eq_some_iff.1 p.2.1
    rw [y1] at r ⊢; exact congrArg some (Prod.ext y2 r)) p.2.2.1 e p.2.2.2.1 p.2.2.2.2
  HCommitted _ _ _ _ _ n := n.elim
  code _ _ _ _ _ n := n.elim
  tag i t x e y _ := by change (0, (t.head?.map _).getD 0) = _; rw [e]; rfl
  am _ _ n := n.elim
theorem soundH : (S h).SoundH b0 [H h true, H h false] := by
  refine List.forall_mem_cons.2 ⟨⟨hsound _, fun _ => ⟨List.forall_mem_cons.2 ⟨fun _ _ => rfl, List.forall_mem_cons.2
    ⟨fun _ n => (n rfl).elim, by simp⟩⟩, id, flat _, fun u i B => Option.eq_none_iff_forall_ne_some.2 fun o e => ?_, fun t x e => ?_⟩⟩,
    List.forall_mem_cons.2 ⟨⟨hsound _, fun n => (n rfl).elim⟩, by simp⟩⟩
  · simp only [ver, run_bind_some, run_test, Option.map_eq_some_iff] at e
    obtain ⟨_, -, _, -, _, ⟨-, _, -, e⟩, -⟩ := e
    cases (congrArg (·.1.id) e).trans i
  · change (t.head?.map _).getD 0 = _; rw [e]; rfl
theorem freeBothH (f : Free ((S h).EvH [H h true, H h false]) D) : Free ((S h).EvHBoth b0 [H h true, H h false]) D :=
  f.mono fun D c v e => e.imp_left fun e => e.resolve_right fun ⟨q, m, _⟩ => by
    have := regd_le (S := S h) (b := b0) (D := (c, v) :: D) (nJ := 0) fun _ _ _ => le_rfl
    rw [Nat.zero_mul, Nat.le_zero, List.length_eq_zero_iff] at this
    rw [regd] at this; rw [this] at m; cases m
/-- The end has content: an accepted root is a logged ledger digest plus a value of h. -/
theorem root_of {E u Rs} (a : (S h).AlwaysH [H h true, H h false] 1 [] E)
    (r : run (get E) (((S h).plus [H h true, H h false]).TV u Rs) = some ()) :
    ∃ c v c', (.inl (.app c), v) ∈ E ∧ u.root = v.1 + h c' := by
  obtain ⟨⟨⟨f, -⟩, -⟩, b⟩ := a E List.nil_suffix List.suffix_rfl u Rs r
  rename_i W z
  obtain ⟨_, -, ⟨i, -⟩, -⟩ := f.valid
  have m : ∀ x, cv (W.kid x) ∈ (H h x).hist u.id W := fun x => by rw [show u.id = true from i]; exact List.mem_cons_self
  obtain ⟨-, w, ⟨-, w1, w2⟩, -⟩ := b u .refl W f.tab z f.one.1 _ List.mem_cons_self _ (m true)
  obtain ⟨-, w', ⟨-, w3, -⟩, -⟩ := b u .refl W f.tab z f.one.1 _ (by simp) _ (m false)
  obtain ⟨v, v1, rfl⟩ := w2 (Option.some_ne_none 0) _ List.mem_cons_self
  exact ⟨_, _, w'.2, get_mem v1, by rw [← f.words.1]; exact congrArg₂ _ w1.2.symm w3.symm⟩
variable [Fintype K]
theorem rare : (S h).RareRows id (1 / Fintype.card K) (fun _ : Unit => 4 / Fintype.card K) (fun _ => 2) 0 1 :=
  have R := Toy.rare (a := (⟨0, 0, 0, 0, 0⟩ : Toy.Par K))
  ⟨R.dg, R.ok, fun _ => (dens_false fun _ => id).trans_le (by positivity), fun _ _ e => e.elim,
    fun _ _ _ _ => Toy.dens_snd {0} (fun _ e => Finset.mem_singleton.2 e.2) (by simp),
    fun _ _ _ _ => (dens_false fun _ => id).le, fun _ _ _ _ e => (nomatch e), fun _ _ _ _ => Nat.zero_le _,
    fun _ => ⟨by positivity, le_rfl⟩, le_rfl, le_rfl⟩
theorem hyp : ∀ X ∈ [H h true, H h false], X.Sound (S h) ∧ ∀ t b x, dens (X.bad t b x) ≤ 4 / Fintype.card K := by
  have : ∀ f t b x, dens ((H h f).bad t b x) ≤ 4 / Fintype.card K := fun f t b x => by
    by_cases e : ∃ v, (H h f).bad t b x v
    · obtain ⟨v, _, _, _, _, rfl, -, e⟩ := e
      exact Toy.dens_snd {v.2} (by rintro w ⟨_, _, _, _, ⟨⟩, -, y⟩; exact Finset.mem_singleton.2 (y.trans e.symm)) (by simp)
    · exact Toy.dens_snd ∅ (fun v y => (e ⟨v, y⟩).elim) (by simp)
  simp [hsound, this]
theorem kap_le (Q : ℕ) : kapRows (1 / Fintype.card K) (fun _ : Unit => 4 / Fintype.card K) (fun _ => 2) 0 1 Q +
    ([H h true, H h false].length : ℕ) * (Q * (4 / Fintype.card K) + Q ^ 2 * (1 / Fintype.card K) / 2) ≤
    Q * (4 * Q + 15) / Fintype.card K := by
  have p : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
  have sq : (1 / (Fintype.card K : ℝ)) ^ 2 ≤ 1 / Fintype.card K := by field_simp; exact p
  have q : (0:ℝ) ≤ Q := by positivity
  have : (0:ℝ) ≤ Q ^ 2 * (1 / Fintype.card K) := by positivity
  simp only [kapRows, Fintype.sum_unique, div_eq_mul_one_div (4:ℝ), div_eq_mul_one_div (Q * (4 * Q + 15) : ℝ), List.length]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left sq q]
/-- **unfolding_hist, closed** -/
theorem closed {W : World (T K)} {q n : ℕ} (b : W.Bound q n) :
    pr (W.prog ((S h).plus [H h true, H h false])) [] (fun E => ¬ (S h).AlwaysH [H h true, H h false] 1 [] E) ≤
      ((q + 4 * n) * (4 * (q + 4 * n) + 15) : ℝ) / Fintype.card K := by
  have c : W.Cheap (S h) 3 := by
    clear b
    induction W with
    | stop => trivial
    | call _ _ ih => exact ih
    | check _ _ _ ih => exact ⟨len_verH fun _ => le_rfl, ih⟩
  refine (unfolding_hist sound rare (by positivity) hyp (fun _ => le_rfl) keys (D0 := []) trivial
    (spentH sound (by simp [hsound, flat]) W c b keys)).trans ((kap_le _).trans_eq ?_)
  simp only [sizeH, List.countP_nil]; push_cast; ring
/-- **unfolding_hist_both, closed** -/
theorem closed_both {W : WorldMemo (T K)} {q n : ℕ} (b : W.Bound q n) :
    pr (W.prog ((S h).plus [H h true, H h false]) b0 ∅) [] (fun E => ¬ ((S h).AlwaysBoth b0
      (((S h).plus [H h true, H h false]).AccBoth b0) [] E ∧ (S h).HistsBoth b0 [H h true, H h false] [] E)) ≤
      ((q + 4 * n) * (4 * (q + 4 * n) + 15) : ℝ) / Fintype.card K := by
  have c : W.Cheap (S h) 3 := by
    clear b
    induction W with
    | stop => trivial
    | call _ _ ih => exact ih
    | check _ _ _ ih => exact ⟨len_verH fun _ => le_rfl, ih⟩
  refine (unfolding_hist_both (nJ := 0) soundBoth soundH rare (fun _ _ _ => le_rfl) (by positivity) (fun X m => (hyp X m).2) keys
    (D0 := []) trivial (spentHBoth soundBoth soundH W c b keys)).trans ?_
  rw [Nat.cast_zero, zero_mul, zero_mul, add_zero]
  refine (kap_le _).trans_eq ?_
  simp only [sizeH, List.countP_nil]; push_cast; ring
theorem kap_leLast (Q : ℕ) : kapRows (1 / Fintype.card K) (fun _ : Unit => 4 / Fintype.card K) (fun _ => 2) 0 1 Q + Q * (1 / Fintype.card K) +
    ([H h true, H h false].length : ℕ) * (Q * (4 / Fintype.card K) + Q ^ 2 * (1 / Fintype.card K) / 2) ≤
    Q * (4 * Q + 16) / Fintype.card K := by
  rw [add_right_comm]; exact (add_le_add (kap_le Q) le_rfl).trans_eq (by ring)
/-- **twin_verifier_hist, closed** -/
theorem closed_last {W : WorldMemo (T K)} {q n : ℕ} (b : W.Bound q n) :
    pr (W.prog ((S h).plus [H h true, H h false]) b0 ∅) [] (fun E => ¬ ((S h).AlwaysLast (((S h).plus [H h true, H h false]).AccBoth b0) [] E ∧
      (S h).HistsLast [H h true, H h false] (((S h).plus [H h true, H h false]).AccBoth b0) [] E)) ≤
      ((q + 4 * n) * (4 * (q + 4 * n) + 16) : ℝ) / Fintype.card K := by
  have c : W.Cheap (S h) 3 := by
    clear b
    induction W with
    | stop => trivial
    | call _ _ ih => exact ih
    | check _ _ _ ih => exact ⟨len_verH fun _ => le_rfl, ih⟩
  refine (twin_verifier_hist rare (by positivity) (fun X m => (hyp X m).2) soundBoth soundH keys
    (D0 := []) trivial (uptoHLast soundBoth soundH W c b keys)).trans ((kap_leLast _).trans_eq ?_)
  simp only [sizeH, List.countP_nil]; push_cast; ring
/-- **The supply bound with history, closed up to the finder**: an accepted root is a logged ledger digest plus a nonzero value
of h, or the finder, which lists the columns of the light history tables, holds a preimage of 0 or a collision of h. -/
theorem supplyLast {G : P (T K) (List (Node (T K)))} {Q} (l : UptoX ((S h).sizeH [H h true, H h false]) ((S h).EvHLast [H h true, H h false]) G [] Q) :
    prr G [] (fun γ E => (∀ u ∈ γ, ((S h).plus [H h true, H h false]).AccBoth b0 E u) ∧
      ∃ u ∈ γ, ∀ c v c', get E (.inl (.app c)) = some v → h c' ≠ 0 → u.root ≠ v.1 + h c') ≤ Q * (4 * Q + 16) / Fintype.card K +
      prr G [] fun γ E => Break h 0 (((S h).gr E Q γ).filterMap fun r => ((H h false).tab (S h) E (cv (r.W.kid false))).map (·.2)) := by
  have := supplyX (twinHLast (Q := Q) rare (by positivity) (fun X m => (hyp X m).2) soundBoth soundH)
    (by rintro _ ⟨_, rfl⟩; exact parse_none (by simp)) id
    (fun γ B => ∃ u ∈ γ, ∀ c v c', B (.inl (.app c)) = some v → h c' ≠ 0 → u.root ≠ v.1 + h c') h 0
    (fun _ ts tb => ts.filterMap fun r => (tb (H h false) (cv (r.W.kid false))).map (·.2)) (id : Unit → Unit) () (fun _ _ _ => []) ?_
    keys (D0 := []) trivial l
  · refine this.trans (le_trans (add_le_add (add_le_add (kap_leLast Q) le_rfl) (le_of_eq ?_)) (add_zero _).le)
    simp [Break, prr, ex_zero]
  rintro B γ ts tb - ⟨k, g⟩ y - n - ⟨u, m, e⟩
  obtain ⟨r, r1, r2⟩ := g u m
  have i : r.id = true := by
    clear * - k r1
    induction ts with
    | nil => cases r1
    | cons t ts ih => exact (List.mem_cons.1 r1).elim (fun e => e ▸ k.1.1.elim fun _ v => v.1) (ih k.2.2)
  have m : ∀ x, cv (r.W.kid x) ∈ (H h x).hist r.id r.W := fun x => by rw [i]; exact List.mem_cons_self
  obtain ⟨w, -, w1, w2⟩ := y r r1 _ List.mem_cons_self _ (m true)
  obtain ⟨w', w4, w3, -⟩ := y r r1 _ (by simp) _ (m false)
  obtain ⟨v, v1, rfl⟩ := w2 (Option.some_ne_none 0) _ List.mem_cons_self
  refine e _ _ w'.2 v1 (fun z => n ⟨_, List.mem_filterMap.2 ⟨r, r1, by rw [w4]; rfl⟩, .inl z⟩) ?_
  rw [← r2.2.2, ← Option.some.inj (k.app r1)]; exact congrArg₂ _ w1.2.symm w3.symm
theorem ext (c : 1140 < Fintype.card K) {n} (f : Free ((S h).EvHLast [H h true, H h false]) D ∧ D.length ≤ n) (q : n < 15) (x) :
    ∃ D' v, (Free ((S h).EvHLast [H h true, H h false]) D' ∧ D'.length ≤ n + 1) ∧ D <:+ D' ∧ (x, v) ∈ D' := by
  cases g : get D x with
  | some v => exact ⟨D, v, ⟨f.1, by omega⟩, List.suffix_rfl, get_mem g⟩
  | none =>
    by_contra z
    have e : ∀ r E, Ends (.call x .ret) D r E → ∃ v, E = (x, v) :: D := fun r E y => by
      cases y with
      | old g' _ => rw [g] at g'; cases g'
      | new _ y => cases y; exact ⟨_, rfl⟩
    have := (eventHLast_le (Q := 15) (P := .call x .ret) rare (by positivity) (fun X m => (hyp X m).2) (fun X m => (hyp X m).1.toForm) f.1
      fun r E y D' s _ => by
        obtain ⟨v, rfl⟩ := e r E y
        exact List.countP_le_length.trans (s.length_le.trans (by simp; omega))).trans (kap_leLast _)
    rw [pr_one fun r E y u => by
      obtain ⟨v, rfl⟩ := e r E y
      exact z ⟨_, v, ⟨u, by simp; omega⟩, List.suffix_cons _ _, List.mem_cons_self⟩,
      le_div_iff₀ (by exact_mod_cast Fintype.card_pos), one_mul] at this
    exact absurd c (not_lt.2 (by exact_mod_cast this))
omit [Fintype K] in
theorem hver_ok {B : (T K).C → Option (K × K)} {f x l c v0 w a b v} (h1 : B (.inl (.his f (.step 0) (0, x, l))) = some w)
    (h2 : B (.inl (.his f (.leaf false) (c, 0, 0))) = some a) (h3 : B (.inl (.his f .node (0, a.1, 0))) = some b)
    (h4 : B (.inl (.his f (.step 1) (w.1, b.1, 0))) = some v) (e : if f then v0 = c + v.2 * x else h c = x) :
    run B (ver0 h f (cv ⟨x, [(w.1, b.1, 0), (0, x, l)], fun _ => [(0, a.1, 0), (c, 0, 0)], v0⟩)) =
      some [((w.1, b.1, 0), v), ((0, x, l), w)] := by
  refine run_bind_some.2 ⟨(), run_test.2 rfl, run_bind_some.2 ⟨_, run_bind_some.2 ⟨_, run_bind_some.2 ⟨_, rfl,
    run_bind_some.2 ⟨(), run_test.2 (by simp), run_bind_some.2 ⟨w, call_ok h1, rfl⟩⟩⟩, run_bind_some.2 ⟨(),
      run_test.2 (by rintro _ ⟨⟩; rfl), run_bind_some.2 ⟨v, call_ok h4, rfl⟩⟩⟩,
    run_bind_some.2 ⟨(), run_each.2 fun q hq => ?_, run_bind_some.2 ⟨(), run_test.2 ⟨_, _, _, _, c, rfl, rfl, e⟩, rfl⟩⟩⟩⟩
  cases List.mem_singleton.1 hq
  exact run_bind_some.2 ⟨b, call_ok h3, run_bind_some.2 ⟨(), run_test.2 rfl,
    run_bind_some.2 ⟨a, call_ok h2, run_bind_some.2 ⟨(), run_test.2 rfl, rfl⟩⟩⟩⟩
theorem filedBoth {T : Ty} {S : Sys T} {b : Com T} {B X} (F : S.Filed B X) (n : ∀ i, ¬ b.com i) :
    S.FiledBoth b B (X.map fun x => (x.1, .inl x.2)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨⟨v, a1, a2⟩, a3, a4, a5⟩ := F y hy
  exact ⟨run_bind_some.2 ⟨v, a1, run_bind_some.2 ⟨(), run_test.2 ⟨a2, a3, n _⟩, rfl⟩⟩, a4,
    fun l m => let ⟨R, e⟩ := a5 l m; ⟨_, List.mem_map.2 ⟨_, e, rfl⟩⟩⟩
/-- **An honest run**: a log with no event on which the verifier accepts a node with both history proofs. -/
theorem honest (n : 1140 < Fintype.card K) (c c' : K) : ∃ D u Rs v, Free ((S h).EvHLast [H h true, H h false]) D ∧
    run (get D) (((S h).plus [H h true, H h false]).TV u Rs) = some () ∧ (.inl (.app c), v) ∈ D ∧ u.root = v.1 + h c' ∧
    Free ((S h).EvHBoth b0 [H h true, H h false]) D ∧ ((S h).plus [H h true, H h false]).AccBoth b0 D u := by
  obtain ⟨D1, v, p1, -, g1⟩ := ext (h := h) (D := []) n ⟨trivial, le_rfl⟩ (by simp) (.inl (.app c))
  obtain ⟨D2, l, p2, s2, g2⟩ := ext n p1 (by simp) (.inr (false, rh c v))
  obtain ⟨D3, w, p3, s3, g3⟩ := ext n p2 (by simp) (.inl (.his true (.step 0) (0, v.1, l.1)))
  obtain ⟨D4, a, p4, s4, g4⟩ := ext n p3 (by simp) (.inl (.his true (.leaf false) (c, 0, 0)))
  obtain ⟨D5, b, p5, s5, g5⟩ := ext n p4 (by simp) (.inl (.his true .node (0, a.1, 0)))
  obtain ⟨D6, y, p6, s6, g6⟩ := ext n p5 (by simp) (.inl (.his true (.step 1) (w.1, b.1, 0)))
  obtain ⟨D7, w', p7, s7, g7⟩ := ext n p6 (by simp) (.inl (.his false (.step 0) (0, h c', 0)))
  obtain ⟨D8, a', p8, s8, g8⟩ := ext n p7 (by simp) (.inl (.his false (.leaf false) (c', 0, 0)))
  obtain ⟨D9, b', p9, s9, g9⟩ := ext n p8 (by simp) (.inl (.his false .node (0, a'.1, 0)))
  obtain ⟨Da, y', pa, sa, ga⟩ := ext n p9 (by simp) (.inl (.his false (.step 1) (w'.1, b'.1, 0)))
  let R : Rec K := ⟨[(.his true (.step 0) (0, v.1, l.1), w), (.his true (.leaf false) (c, 0, 0), a), (.his true .node (0, a.1, 0), b),
    (.his true (.step 1) (w.1, b.1, 0), y), (.his false (.step 0) (0, h c', 0), w'), (.his false (.leaf false) (c', 0, 0), a'),
    (.his false .node (0, a'.1, 0), b'), (.his false (.step 1) (w'.1, b'.1, 0), y')], fun f => if f then
      ⟨v.1, [(w.1, b.1, 0), (0, v.1, l.1)], fun _ => [(0, a.1, 0), (c, 0, 0)], c + y.2 * v.1⟩ else
      ⟨h c', [(w'.1, b'.1, 0), (0, h c', 0)], fun _ => [(0, a'.1, 0), (c', 0, 0)], 0⟩, 0, 0⟩
  have V1 : run (get (lift R.tbl)) (ver0 h true (cv (R.kid true))) = _ := hver_ok (v := y) (by simp [R, lift, LazyTwins.get])
    (by simp [R, lift, LazyTwins.get]) (by simp [R, lift, LazyTwins.get]) (by simp [R, lift, LazyTwins.get]) rfl
  have V2 : run (get (lift R.tbl)) (ver0 h false (cv (R.kid false))) = _ := hver_ok (v := y') (by simp [R, lift, LazyTwins.get])
    (by simp [R, lift, LazyTwins.get]) (by simp [R, lift, LazyTwins.get]) (by simp [R, lift, LazyTwins.get]) rfl
  have k : chk h (v.1 + h c') R := ⟨rfl, by rintro (_ | _); exacts [V2 ▸ rfl, V1 ▸ rfl]⟩
  obtain ⟨Db, m, pb, sb, gb⟩ := ext n pa (by simp) (.inr (true, R))
  obtain ⟨D, z, p, s, g⟩ := ext n pb (by simp) (.inl (.step 0 0 (v.1 + h c', m.1)))
  have ta := sb.trans s; have t9 := sa.trans ta; have t8 := s9.trans t9; have t7 := s8.trans t8; have t6 := s7.trans t7
  have t5 := s6.trans t6; have t4 := s5.trans t5; have t3 := s4.trans t4; have t2 := s3.trans t3; have t1 := s2.trans t2
  let u : Node (T K) := ⟨true, 0, v.1 + h c', (), m.1, 0, (), [(v.1 + h c', m.1)], fun _ => [], fun _ => ((), [])⟩
  have F : ((S h).plus [H h true, H h false]).Filed (get D) [(⟨true, m.1, (.inl (v.1 + h c', z.2), z.1), 0⟩, R),
      (⟨false, l.1, (.inr y.2, y.1), c + y.2 * v.1⟩, rh c v)] := by
    refine List.forall_mem_cons.2 ⟨⟨⟨m, call_ok (p.1.get (s.subset gb)), rfl⟩, (if_pos k).symm,
      fun q hq => ⟨q.2, p.1.get ?_, rfl⟩, fun j hj => ⟨rh c v, ?_⟩⟩, List.forall_mem_cons.2 ⟨⟨⟨l, call_ok (p.1.get (t2.subset g2)), rfl⟩,
      rfl, fun q hq => ?_, fun _ m => nomatch m⟩, by simp⟩⟩
    · change q ∈ lift R.tbl at hq
      simp only [R, lift, List.map, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [t3.subset g3, t4.subset g4, t5.subset g5, t6.subset g6, t7.subset g7, t8.subset g8, t9.subset g9, ta.subset ga]
    · change j ∈ [(⟨false, l.1, (H h true).xi ((run (get (lift R.tbl)) (ver0 h true (cv (R.kid true)))).getD []), c + y.2 * v.1⟩ : Link (T K))] at hj
      rw [V1] at hj
      cases List.mem_singleton.1 hj
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · cases List.mem_singleton.1 hq
      exact ⟨v, p.1.get (t1.subset g1), rfl⟩
  have V : run (get D) (((S h).plus [H h true, H h false]).ver () u) = some (z.1, [((v.1 + h c', m.1), z)]) := run_bind_some.2 ⟨none, rfl, run_bind_some.2 ⟨_, rfl, run_bind_some.2 ⟨(), run_test.2 ⟨rfl, rfl⟩, run_bind_some.2 ⟨_,
    run_bind_some.2 ⟨_, rfl, run_bind_some.2 ⟨z, call_ok (p.1.get g), rfl⟩⟩, run_bind_some.2 ⟨(), rfl,
      run_bind_some.2 ⟨(), run_test.2 rfl, rfl⟩⟩⟩⟩⟩⟩
  refine ⟨D, u, _, v, p.1, TV_ok F (fun x hx y hy e =>
    (Hashed.uniq (S := S h) keys (freeClash (freeLast (EvHLast.ev p.1))) (F x hx).1 (e ▸ (F y hy).1)).2) V ⟨fun _ _ => trivial, fun _ => trivial⟩
    List.mem_cons_self, t1.subset g1, rfl, freeBothH (p.1.mono fun _ _ _ => .imp_left .inl), accBoth_ok (filedBoth F fun _ => id) ⟨V, fun _ _ => trivial, fun _ => trivial⟩ List.mem_cons_self⟩
end LazyTwins.HistoryToy
