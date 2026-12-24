import Twins.OnlineWatch
import Twins.UnfoldingNestedTwins
import Twins.EventBoundConsequences
import Twins.ToyChances
/-! Closed instances of the joins: a ledger end, a hash signer with EUF proved, a planted signed branch. -/
open Classical
noncomputable section
namespace LazyTwins.JoinToy
open Sys
inductive C0 (K : Type) | step (n : ℕ) (p : K) (m : K × K) | app (x : K) | trap (s : K) | msk (s : K) | sig (g : K)
structure Rec (K : Type) where (tbl : List (C0 K × K × K)) (root x : K) (br : Option (K × K))
abbrev T (K : Type) : Ty :=
  { C := C0 K ⊕ Rec K, V := K × K, G := K, Key := Unit, Id := Unit, PD := Unit, FD := Unit, M := K × K, Col := Unit, Root := K,
    Acc := Unit, Rec := Rec K, Y := Unit, Pad := Unit, F := K, Pt := K × K, H := Unit, Cl := Unit, W := Rec K, Tst := K × K }
/-- the key vk*, τ = F(s*), and the cell of F'(s*), for s* = 0 -/
abbrev Pub (K : Type) := K × (K × K) × K × K
variable {K : Type} [Field K]
def lift (l : List (C0 K × K × K)) : L (T K) := l.map fun q => (.inl q.1, q.2)
/-- one signable root, 0: the signature is a preimage of the key -/
def vf (k r g : K) : P (T K) Unit := .call (.inl (.sig g)) fun v => test (r = 0 ∧ v.1 = k)
def dv (s r : K) : P (T K) (K × K) := .ret (if r = 0 then s else 0, s)
def su (s : K) : P (T K) (Pub K × K) :=
  .call (.inl (.sig s)) fun v => .call (.inl (.trap 0)) fun τ => .call (.inl (.msk 0)) fun w => .ret ((v.1, τ, w), s)
def V0 (b : Pub K) : L (T K) := [(.inl (.msk 0), b.2.2), (.inl (.trap 0), b.2.1)]
def Z (b : Pub K) : Signed (T K) K K K where
  σ := ()
  app0 _ W _ := .call (.inl (.app W.x)) fun v => .ret v.1
  br _ W := W.br
  chk s := .call (.inl (.trap s)) fun v => test (v = b.2.1)
  kf s := .call (.inl (.msk s)) fun w => .ret (b.1 - b.2.2.1 + w.1)
  vf := vf
  s := 0
  vk := b.1
def ap (b : Pub K) (W : Rec K) : P (T K) K := match W.br with
  | none => (Z b).app0 () W []
  | some x => (test (() = ())).bind fun _ => ((Z b).chk x.1).bind fun _ => ((Z b).kf x.1).bind fun k =>
      (vf k W.root x.2).bind fun _ => .ret W.root
def chk (b : Pub K) (r : K) (R : Rec K) : Prop := R.root = r ∧ run (get (lift R.tbl)) (ap b R) = some R.root
def S (b : Pub K) : Sys (T K) :=
  { dg := Prod.fst, zero := 0, col0 := (), reg := (), kdf := fun _ _ => none, ks := fun _ => none,
    enc := fun _ e => match e with
      | .step (.inl _) n p m => some (.inl (.step n p m)) | .rcd _ R => some (.inr R) | _ => none
    dom := fun _ _ => (), fdom := fun _ _ => (), leaf := fun _ => true, len := fun _ => 0,
    st := fun m => (⟨(), 0, .inr m.1⟩, m.2), rt := fun _ _ _ => none, ht := fun _ _ => 0, kn := fun _ _ _ _ => [],
    pd := fun _ _ _ => none, mix := fun _ _ => 0, fh := fun _ _ => [], qs := fun _ _ => [],
    dec := fun _ _ _ v0 _ => v0 = 0, xi := fun _ t => match t with | [(m, v)] => (m.1, v.2) | _ => 0
    ev := fun R x => if chk b x.1 R then 0 else x.2
    claims := fun _ _ _ => [], bad := fun _ _ m s v => (∃ R ∈ s.1, ¬ chk b m.1 R) ∧ v.2 = 0,
    Ext := fun t => match t with | [(_, (some R, _), _)] => R | _ => ⟨[], 0, 0, none⟩
    accCl := fun _ _ => (), tru := fun _ => True, fdec := fun _ _ _ _ _ => False, fbad := fun _ _ _ _ _ => False,
    valid := fun s W => ∃ r, s.x = .inr r ∧ chk b r W, Lam := fun _ W => W,
    frame := fun _ W => ⟨(), W.root, (), [], [], (), ()⟩, pairs := fun _ R => lift R.tbl, ok := fun t v => v = t,
    links := fun _ _ => [], allow := fun _ l => l = [],
    app := fun _ W _ => ap b W, trap := fun c v => (∃ s ≠ 0, c = .inl (.trap s)) ∧ v = b.2.1,
    isApp := fun c => (∃ x, c = .inl (.app x)) ∨ ∃ s, c = .inl (.trap s), cst := V0 b }
variable {b : Pub K} {D : L (T K)}
theorem plants : (Z b).Plants (S b) where
  key := (call_ok (show get (V0 b) (.inl (.msk 0)) = some b.2.2 by simp [V0, LazyTwins.get])).trans (congrArg some (sub_add_cancel _ _))
  app i W rs := by rcases W with ⟨_, _, _, _ | _⟩ <;> rfl
theorem sound : (S b).Sound where
  noclaim _ _ _ _ := rfl
  HFold _ _ _ _ _ _ _ d := d.elim
  HGates := by
    rintro O s W - ⟨r, e, rfl, c⟩ t
    refine ⟨⟨fun _ => (0, []), by rw [e]; rfl, fun _ => rfl, rfl, fun _ m => (nomatch m), rfl, fun n => (n rfl).elim⟩,
      .inl (run_mono (fun c v e => ?_) c)⟩
    have := get_mem e
    rw [on, if_pos ⟨_, this, rfl⟩]; exact congrArg _ (t _ this)
  norec i R q hq e := by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hq; cases e
  HProof s lam R t v0 _ l g d e _ n := by
    rcases t with _ | ⟨⟨m, ⟨_, o⟩, v⟩, _ | _⟩ <;> cases l
    cases g; cases d
    exact ⟨⟨_, rfl, by_contra fun x => n.1 ⟨⟨_, rfl, x⟩, (e.trans (if_neg x)).symm⟩⟩, rfl⟩
theorem parse_none {c} (x : ∀ n p m, c ≠ .step n p m) : (S b).parse (.inl c) = none := dif_neg fun ⟨e, y⟩ => by
  rcases e with ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ | _ <;> cases y
  exact x _ _ _ rfl
theorem app_none (c) (i : (S b).isApp c) : (S b).parse c = none := by
  rcases i with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact parse_none (by simp)
theorem keys (h : V0 b ⊆ D) : (S b).Keys D where
  inj e e' c x y := by
    rcases e with ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ | _ <;> cases x <;>
      rcases e' with ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ | _ <;> cases y <;> rfl
  key _ := rfl
  cst := h
theorem good0 {s v} (h : b.2.1.1 ≠ 0) : (S b).View (V0 b) (V0 b ++ [(.inl (.sig s), v)]) ∧ Free (S b).Ev (V0 b ++ [(.inl (.sig s), v)]) := by
  have p1 : ∀ s, (S b).parse (.inl (.sig s)) = none := fun _ => parse_none (by simp)
  have p2 : (S b).parse (.inl (.trap 0)) = none := parse_none (by simp)
  have p3 : (S b).parse (.inl (.msk 0)) = none := parse_none (by simp)
  have c1 : (S b).cls (.inl (.sig s)) = .free := by rw [cls, p1]; exact if_neg (by rintro (⟨_, e⟩ | ⟨_, e⟩) <;> cases e)
  have c2 : (S b).cls (.inl (.trap 0)) = .app := by rw [cls, p2]; exact if_pos (.inr ⟨_, rfl⟩)
  have c3 : (S b).cls (.inl (.msk 0)) = .free := by rw [cls, p3]; exact if_neg (by rintro (⟨_, e⟩ | ⟨_, e⟩) <;> cases e)
  have t1 : ∀ v, ¬ (S b).trap (.inl (.sig s)) v := fun _ ⟨⟨_, _, e⟩, _⟩ => nomatch e
  have t2 : ∀ v, ¬ (S b).trap (.inl (.trap 0)) v := fun _ ⟨⟨_, n, e⟩, _⟩ => n (by cases e; rfl)
  have t3 : ∀ v, ¬ (S b).trap (.inl (.msk 0)) v := fun _ ⟨⟨_, _, e⟩, _⟩ => nomatch e
  refine ⟨⟨keys fun _ => id, List.subset_append_left _ _, by simp [V0, p1, p2, p3]⟩, ?_⟩
  simp [V0, Free, LazyTwins.get, Ev, Clash, BadCoin, LatePair, Armed, late, *]
  exact h
theorem play_ends {α} (A : Game (T K).C (K × K) K K α) {s tr l n r E} (x : Ends (A.play dv s tr) D r E) :
    (∀ y ∈ r, tr ⊆ y.2) ∧ (A.Calls l n → (∀ c ∈ l, get D c ≠ none) → E.length ≤ D.length + n) := by
  induction A generalizing tr l n D with
  | ret a => cases x; exact ⟨by rintro _ ⟨⟩; exact fun _ => id, by simp⟩
  | dev q k ih => exact ⟨fun y m _ e => (ih _ (l := l) (n := n) x).1 y m (List.mem_cons_of_mem _ e), fun c => (ih _ x).2 (c _)⟩
  | call c k ih =>
    cases x with
    | old g x =>
      refine ⟨(ih _ (l := l) (n := n) x).1, fun y z => ?_⟩
      unfold Game.Calls at y; split_ifs at y
      · exact (ih _ x).2 (y _) z
      · exact ((ih _ x).2 (y.2 _) (List.forall_mem_cons.2 ⟨by simp [g], z⟩)).trans (by omega)
    | new g x =>
      refine ⟨(ih _ (l := l) (n := n) x).1, fun y z => ?_⟩
      unfold Game.Calls at y; split_ifs at y with m
      · exact (z c m g).elim
      · refine ((ih _ x).2 (y.2 _) (List.forall_mem_cons.2 ⟨by simp [LazyTwins.get], fun a m => ?_⟩)).trans (by simp; omega)
        obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 (z a m)
        simp [get_cons_new g e]
theorem get_app {C V} (D E : Log C V) (c) : get (D ++ E) c = (get D c).or (get E c) := by
  induction D with
  | nil => simp [LazyTwins.get]
  | cons p D ih => simp only [List.cons_append, LazyTwins.get]; split_ifs <;> simp [ih]
variable [Fintype K]
def win (k : K) (x : Option (K × K × K) × List (K × K)) (E : L (T K)) : Prop :=
  Forged (fun _ => vf k) (fun tr _ r => r ∉ tr.map (·.1)) x (get E)
theorem euf_sum (v : K × K) (F : Game (T K).C (K × K) K K (Option (K × K × K))) {tr l n} (A : Finset K) (q : F.Calls l n)
    (h1 : ∀ c ∈ l, get D c ≠ none) (h2 : ∀ g w, get D (.inl (.sig g)) = some w → w.1 ≠ v.1) :
    ∑ s ∈ A, prr (F.play dv s tr) (D ++ [(.inl (.sig s), v)]) (win v.1) ≤ 1 + 2 * n := by
  have le1 : ∀ P D, prr (V := K × K) P D (win v.1) ≤ 1 := fun P D => ex_le fun _ _ _ => by split_ifs <;> norm_num
  have one : ∀ (g : K) (A : Finset K), ∑ s ∈ A, (if s = g then (1:ℝ) else 0) ≤ 1 := fun g A => by
    rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
  induction F generalizing tr l n D A with
  | ret a =>
    refine (Finset.sum_le_sum fun s _ => ?_).trans ((one ((a.map (·.2.2)).getD 0) A).trans (le_add_of_nonneg_right (by positivity)))
    simp only [prr, Game.play, ex]
    split_ifs with x y <;> try norm_num
    obtain ⟨_, ⟨⟩, f, rfl, -, f2⟩ := x
    obtain ⟨w, w1, w2⟩ := Option.bind_eq_some_iff.1 f2
    rw [get_app] at w1
    cases g : get D (.inl (.sig f.2.2)) with
    | some u => simp [g] at w1; exact h2 _ _ g (w1 ▸ (run_test.1 w2).2)
    | none => simp [g, LazyTwins.get] at w1; exact y w1.1
  | dev r k ih =>
    by_cases e : r = 0
    · refine (Finset.sum_nonpos fun s _ => ex_le fun x E y => (if_neg ?_).le).trans (by positivity)
      rintro ⟨a, m, f, -, f1, f2⟩
      obtain ⟨w, -, w2⟩ := Option.bind_eq_some_iff.1 f2
      exact f1 (List.mem_map.2 ⟨_, (play_ends (l := []) (n := 0) (k _) y).1 a m List.mem_cons_self, e.trans (run_test.1 w2).1.symm⟩)
    · simpa only [Game.play, dv, Prog.bind, if_neg e] using ih 0 A (q 0) h1 h2
  | call c k ih =>
    unfold Game.Calls at q
    cases g : get D c with
    | some w =>
      have : ∀ s, get (D ++ [(.inl (.sig s), v)]) c = some w := fun s => by simp [get_app, g]
      simp only [prr, Game.play, ex_old (this _)]
      split_ifs at q
      · exact ih w A (q w) h1 h2
      · exact (ih w A (q.2 w) (List.forall_mem_cons.2 ⟨by simp [g], h1⟩) h2).trans (by gcongr; omega)
    | none =>
      rw [if_neg fun m => h1 c m g] at q
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero q.1.ne'
      obtain ⟨s0, hs⟩ : ∃ s0, ∀ s, s ≠ s0 → .inl (.sig s) ≠ c := by
        by_cases x : ∃ s, .inl (.sig s) = c
        · obtain ⟨s, rfl⟩ := x; exact ⟨s, by simp⟩
        · exact ⟨0, fun s _ e => x ⟨s, e⟩⟩
      have N : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
      refine (Finset.sum_le_sum (g := fun s => (if s = s0 then (1:ℝ) else 0) + (∑ w, prr ((k w).play dv s tr)
        (((c, w) :: D) ++ [(.inl (.sig s), v)]) (win v.1)) / Fintype.card (K × K)) fun s _ => ?_).trans ?_
      · split_ifs with x
        · exact (le1 _ _).trans (le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun _ _ =>
            ex_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)))
        · rw [zero_add]; exact (ex_new (by simp [get_app, g, LazyTwins.get, hs s x])).le
      rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_comm]
      refine (add_le_add (one s0 A) (div_le_of_le_mul₀ (c := (2 + 2 * n : ℝ)) (by positivity) (by positivity)
        ((Finset.sum_le_sum (g := fun w : K × K => (if w.1 = v.1 then (Fintype.card K : ℝ) else 0) + (1 + 2 * n)) fun w _ => ?_).trans
          (le_of_eq ?_)))).trans (le_of_eq (by push_cast; ring))
      · split_ifs with x
        · refine (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => le1 _ _).trans (le_add_of_le_of_nonneg ?_ (by positivity))
          simpa using A.card_le_univ
        · rw [zero_add]
          refine ih w A (q.2 w) (List.forall_mem_cons.2 ⟨by simp [LazyTwins.get], fun a m => ?_⟩) fun a u e => ?_
          · obtain ⟨u, e⟩ := Option.ne_none_iff_exists'.1 (h1 a m)
            simp [get_cons_new g e]
          · unfold LazyTwins.get at e; split_ifs at e
            exacts [Option.some.inj e ▸ x, h2 _ _ e]
      · simp [Finset.sum_add_distrib, Fintype.sum_prod_type_right]; ring
theorem setup_eq (g : Pub K × K → L (T K) → ℝ) : setup su g = (∑ v : K × K, ∑ τ, ∑ w, ∑ s,
    g ((v.1, τ, w), s) (V0 (v.1, τ, w) ++ [(.inl (.sig s), v)])) / Fintype.card K ^ 7 := by
  simp [setup, su, ex, LazyTwins.get, V0, ← Finset.sum_div]
  rw [Finset.sum_comm]; simp only [Finset.sum_comm (s := (Finset.univ : Finset K))]
  field_simp
/-- **EUF, proved**: (1 + 2 q) / |K| -/
theorem euf (q : ℕ) : EUF su dv (fun (b : Pub K) (_ : K) => vf b.1) (fun _ tr _ r => r ∉ tr.map (·.1)) q ((1 + 2 * q) / Fintype.card K) := by
  intro F c
  have N : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  rw [game, setup_eq, div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun w _ =>
    euf_sum v (F _) _ (c _) (by simp) (by simp [V0, LazyTwins.get])).trans (le_of_eq ?_)
  simp; field_simp
theorem delta : setup su (fun o D => if (S o.1).View (V0 o.1) D ∧ Free (S (K := K) o.1).Ev D then 0 else 1) ≤ 1 / Fintype.card K := by
  have N : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  rw [setup_eq, div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun w _ => Finset.sum_le_sum
    (g := fun _ => if τ.1 = 0 then (1:ℝ) else 0) fun s _ => ?_).trans (le_of_eq ?_)
  · by_cases x : τ.1 = 0
    · rw [if_pos x]; split_ifs <;> norm_num
    · rw [if_neg x, if_pos (good0 (b := (v.1, τ, w)) x)]
  · simp [Fintype.sum_prod_type]; field_simp; simp; ring
theorem rare : (S b).RareRows id (1 / Fintype.card K) (fun _ : Unit => 4 / Fintype.card K) (fun _ => 2) 0 1 :=
  have R := Toy.rare (a := (⟨0, 0, b.2.1, 0, 0⟩ : Toy.Par K))
  ⟨R.dg, R.ok, fun _ => (dens_mono fun _ e => ⟨⟨0, rfl⟩, e.2⟩).trans (R.trap (.inl (.trap 0))),
    fun c _ ⟨⟨s, _, e⟩, _⟩ => by rw [cls, app_none c (.inr ⟨s, e⟩)]; exact if_pos (.inr ⟨s, e⟩),
    fun _ _ _ _ => Toy.dens_snd {0} (fun _ e => Finset.mem_singleton.2 e.2) (by simp),
    fun _ _ _ _ => (dens_false fun _ => id).le, fun _ _ _ _ e => (nomatch e), fun _ _ _ _ => Nat.zero_le _,
    fun _ => ⟨by positivity, le_rfl⟩, le_rfl, le_rfl⟩
theorem kap_le (Q : ℕ) : kapRows (1 / Fintype.card K) (fun _ : Unit => 4 / Fintype.card K) (fun _ => 2) 0 1 Q ≤
    Q * (3 * Q + 7) / Fintype.card K := by
  have p : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
  have sq : (1 / (Fintype.card K : ℝ)) ^ 2 ≤ 1 / Fintype.card K := by field_simp; exact p
  have q : (0:ℝ) ≤ Q := by positivity
  have : (0:ℝ) ≤ Q ^ 2 * (1 / Fintype.card K) := by positivity
  simp only [kapRows, Fintype.sum_unique, div_eq_mul_one_div (4:ℝ), div_eq_mul_one_div (Q * (3 * Q + 7) : ℝ)]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left sq q]
theorem twin_of {T : Ty} [Fintype T.V] [Nonempty T.V] {S : Sys T} {J} [Fintype J] {fam : T.PD → J} {p ε t εf a Q κ} (H : S.Sound)
    (R : S.RareRows fam p ε t εf a) (l : kapRows p ε t εf a Q ≤ κ) : S.Twin S.AccM S.Ev Q κ :=
  ⟨yields H, fun _ _ _ k f a => (descS H k f).graph k (freeClash f) fun u m => let ⟨_, _, _, x, y⟩ := a u m; .of_TVm k (freeClash f) x y,
    fun _ _ _ i ⟨M, Rs, M', x, y⟩ => ⟨M, Rs, M', x.mono i, run_mono i y⟩, fun _ _ _ f b => (budget_end R f b).trans l⟩
omit [Fintype K] in
theorem avoids (b : Pub K) (s r) : (S b).Avoids (dv s r) := fun _ _ _ x p m => by cases x; exact .inl m
variable {Γ : Type} {q : ℕ} (A : Pub K → Game (T K).C (K × K) K K Γ) (hq : ∀ b, (A b).Calls [] q) (bl : Γ → List (Node (T K)))
omit [Fintype K] in
theorem second (b : Pub K) (x : Option (K × K × K) × List (K × K)) (E) : ¬ (Free (S b).Ev E ∧ (Z b).Second x.1 (get E)) := by
  rintro ⟨f, y, -, n, e⟩
  obtain ⟨v, v1, v2⟩ := Option.bind_eq_some_iff.1 e
  exact f.at (get_mem v1) (.inr (.inr (.inr ⟨⟨_, n, rfl⟩, run_test.1 v2⟩)))
omit [Fintype K] in
/-- for the toy: an accepted root 0 that was not signed names a forgery -/
theorem unsigned_root_forgery {B us ts} {tr : List (K × K)} (k : (S b).Const B) (g : (S b).Graph B us ts) (c : (S b).Clean B) (e : ∃ u ∈ us, u.root = 0)
    (n : 0 ∉ tr.map (·.1)) : (Z b).Forge ((ts.find? (·.root = 0)).bind fun r => r.W.br.map fun y => (0, 0, y.2), tr) B := by
  obtain ⟨u, m, e⟩ := e
  obtain ⟨r, r1, r2⟩ := g.2 u m
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨r, r1, decide_eq_true (r2.2.2.trans e)⟩ :
    (ts.find? (·.root = 0)).isSome)
  have a : run B (ap b y.W) = some 0 := (show y.root = 0 by simpa using List.find?_some hy) ▸ g.1.app (List.mem_of_find?_eq_some hy)
  rw [hy]
  obtain ⟨_, _, _, _, _, _, _, _ | ⟨s, z⟩⟩ := y
  · obtain ⟨v, v1, v2⟩ := Option.bind_eq_some_iff.1 a
    exact ((c _ v (.inl ⟨_, rfl⟩) v1).1 (Option.some.inj v2)).elim
  · simp only [ap, run_bind_some] at a
    obtain ⟨-, -, _, a1, _, a2, _, a3, ⟨⟩⟩ := a
    obtain ⟨v, v1, v2⟩ := Option.bind_eq_some_iff.1 a1
    cases (c _ v (.inr ⟨_, rfl⟩) v1).2 _ _ (.inr ⟨_, rfl⟩) (k _ (List.mem_cons_of_mem _ List.mem_cons_self)) (congrArg _ (run_test.1 v2))
    cases a2.symm.trans (run_mono (fun _ _ e => k _ (get_mem e)) plants.key)
    exact ⟨_, rfl, n, a3⟩
theorem sum3 : ((q + 3 : ℕ) * (3 * (q + 3 : ℕ) + 7) : ℝ) / Fintype.card K + setup su (fun o D => if (S o.1).View (V0 o.1) D ∧
    Free (S (K := K) o.1).Ev D then 0 else 1) + (1 + 2 * q) / Fintype.card K ≤ (3 * q ^ 2 + 27 * q + 50) / Fintype.card K :=
  (add_le_add (add_le_add le_rfl delta) le_rfl).trans_eq (by push_cast; ring)
include hq
omit [Fintype K] in
theorem upto (s o D) (x : Ends (su s) [] (some o) D) : (S o.1).Upto (S o.1).Ev ((A o.1).play dv o.2 []) D (q + 3) := by
  have : D.length ≤ 3 := by
    rcases x with _ | _ | ⟨_, x⟩ | ⟨_, x⟩ <;> rcases x with _ | _ | ⟨_, x⟩ | ⟨_, x⟩ <;> rcases x with _ | _ | ⟨_, x⟩ | ⟨_, x⟩ <;>
      cases x <;> simp
  exact fun r E y D' z _ => List.countP_le_length.trans (z.length_le.trans (((play_ends _ y).2 (hq _) (by simp)).trans (by omega)))
/-- **The bound for signed branches, closed** -/
theorem closed_signed : game su dv A (fun b x E => (∀ u ∈ bl x.1, (S b).AccM E u) ∧ ¬ ((S b).Keys E ∧ Free (S b).Ev E ∧
    (Z b).End (S b) (get E) (bl x.1) ((S b).gr E (q + 3) (bl x.1)) (x.2.map (·.1)))) ≤ (3 * q ^ 2 + 27 * q + 50) / Fintype.card K :=
  (signed su dv S V0 Z (fun _ => plants) (fun _ => twin_of sound rare (kap_le _)) avoids bl A (by positivity) (upto A hq)).trans
    (by rw [game_zero su dv _ second, add_zero]; exact (add_le_add le_rfl (euf q _ fun b => (A b).forger_calls _ (hq b))).trans sum3)
theorem closed_signed_online (obj : Pub K → List (K × K) → L (T K) → List (Node (T K))) (ho : ∀ b tr D, ∀ u ∈ obj b tr D, (S b).AccM D u) :
    game su dv (fun b => (A b).watch ((Z b).alarm (S b) (obj b) (q + 3)) [] (V0 b))
    (fun _ x _ => x.1.isSome) ≤ (3 * q ^ 2 + 27 * q + 50) / Fintype.card K :=
  (signed_online su dv S V0 Z (fun _ => plants) (fun _ => twin_of sound rare (kap_le _)) avoids A obj ho (by positivity) (upto A hq)).trans
    (by rw [game_zero su dv _ second, add_zero]; exact (add_le_add le_rfl (euf q _ fun b => (A b).watch_calls (hq b))).trans sum3)
/-- **Closed**: the root 0 is accepted though the device never signed it -/
theorem closed_authority : game su dv A (fun b x E => (∀ u ∈ bl x.1, (S b).AccM E u) ∧ (∃ u ∈ bl x.1, u.root = 0) ∧ 0 ∉ x.2.map (·.1)) ≤
    (3 * q ^ 2 + 27 * q + 50) / Fintype.card K :=
  (authority su dv S V0 (fun _ => twin_of sound rare (kap_le (q + 3))) avoids bl _ (fun _ _ _ => False)
    (fun _ _ ts => (ts.find? (·.root = 0)).bind fun r => r.W.br.map fun y => (0, 0, y.2))
    (fun b x E => (Z b).Forge x (get E)) (fun b x E k f g _ l => .inr (unsigned_root_forgery (k.const f) g (clean app_none (freeClash f)) l.1 l.2))
    A (by positivity) (upto A hq)).trans (by
      rw [game_zero su dv A fun _ _ _ => not_false, add_zero]
      exact (add_le_add le_rfl (euf q _ fun b => (A b).forger_calls _ (hq b))).trans sum3)
/-- **Closed**: an accepted root that is neither signed nor a logged ledger digest -/
theorem closed_splice : game su dv A (fun b x E => (∀ u ∈ bl x.1, (S b).AccM E u) ∧ ∃ u ∈ bl x.1, u.root ∉ x.2.map (·.1) ∧
    ∀ y v, get E (.inl (.app y)) = some v → v.1 ≠ u.root) ≤ (3 * q ^ 2 + 27 * q + 50) / Fintype.card K := by
  have z := (game_zero su dv A fun _ _ _ => not_false).le
  refine le_trans (game_or su dv A fun b x E y => .inl ?_) ((add_le_add (add_le_add (closed_signed A hq bl) z) z).trans_eq (by ring))
  refine ⟨y.1, ?_⟩
  obtain ⟨-, u, m, n, e⟩ := y
  rintro ⟨-, -, ⟨-, g⟩, l⟩
  obtain ⟨r, r1, r2⟩ := g u m
  rcases l r r1 with a | a
  · obtain ⟨v, v1, v2⟩ := Option.bind_eq_some_iff.1 a
    exact e _ v v1 ((Option.some.inj v2).trans r2.2.2)
  · exact n (r2.2.2 ▸ a.2)
omit hq
theorem ext (c : 110 < Fintype.card K) (f : Free (S b).Ev D) (l : D.length < 5) {x} (g : get D x = none) :
    ∃ v, Free (S b).Ev ((x, v) :: D) := by
  by_contra z
  have e : ∀ r E, Ends (.call x .ret) D r E → ∃ v, E = (x, v) :: D := fun r E y => by
    cases y with
    | old g' _ => rw [g] at g'; cases g'
    | new _ y => cases y; exact ⟨_, rfl⟩
  have := (event_le (Q := 5) (P := .call x .ret) rare f fun r E y D' s _ => by
    obtain ⟨v, rfl⟩ := e r E y
    exact List.countP_le_length.trans (s.length_le.trans l)).trans (kap_le _)
  rw [pr_one fun r E y u => by obtain ⟨v, rfl⟩ := e r E y; exact z ⟨v, u⟩,
    le_div_iff₀ (by exact_mod_cast Fintype.card_pos), one_mul] at this
  exact absurd c (not_lt.2 (by exact_mod_cast this))
/-- **A branch node**: with the signature s on the root 0, the twin verifier accepts that root on a log with no event and no ledger call. -/
theorem branch (c : 110 < Fintype.card K) (s : K) (v τ w : K × K) (h : τ.1 ≠ 0) : ∃ E u, V0 (v.1, τ, w) ++ [(.inl (.sig s), v)] <:+ E ∧
    Free (S (v.1, τ, w)).Ev E ∧ (S (v.1, τ, w)).AccM E u ∧ u.root = 0 ∧ ∀ y, get E (.inl (.app y)) = none := by
  let R : Rec K := ⟨[(.msk 0, w), (.trap 0, τ), (.sig s, v)], 0, 0, some (0, s)⟩
  have k : chk (v.1, τ, w) 0 R := ⟨rfl, by simp [R, lift, LazyTwins.get, ap, Z, vf, test]⟩
  obtain ⟨m, f1⟩ := ext c (good0 (b := (v.1, τ, w)) (s := s) (v := v) h).2 (by simp [V0]) (x := .inr R) (by simp [V0, LazyTwins.get])
  obtain ⟨z, f⟩ := ext c f1 (by simp [V0]) (x := .inl (.step 0 0 (0, m.1))) (by simp [V0, LazyTwins.get])
  refine ⟨_, ⟨(), 0, 0, (), m.1, 0, (), [(0, m.1)], fun _ => [], fun _ => ((), [])⟩, ⟨[_, _], rfl⟩, f, AccTV.accM ⟨_,
    TV_ok (o := (z.1, [((0, m.1), z)])) (X := [(⟨(), m.1, (0, z.2), 0⟩, R)]) (List.forall_mem_cons.2 ⟨⟨⟨m, call_ok (f.get (by simp)), rfl⟩,
      (if_pos k).symm, fun q hq => ⟨q.2, f.get (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by exact hq))), rfl⟩, fun _ m => nomatch m⟩, by simp⟩)
      (by simp) ?_ ⟨fun _ _ => trivial, fun _ => trivial⟩ List.mem_cons_self⟩, rfl, by simp [V0, LazyTwins.get]⟩
  exact run_bind_some.2 ⟨none, rfl, run_bind_some.2 ⟨_, rfl, run_bind_some.2 ⟨(), run_test.2 ⟨rfl, rfl⟩, run_bind_some.2 ⟨_,
    run_bind_some.2 ⟨_, rfl, run_bind_some.2 ⟨z, call_ok (f.get List.mem_cons_self), rfl⟩⟩, run_bind_some.2 ⟨(), rfl,
      run_bind_some.2 ⟨(), run_test.2 rfl, rfl⟩⟩⟩⟩⟩⟩
/-- **The supply bound, closed**, on the recursive toy: that each root is the digest of a ledger call is proved by induction on the rows. -/
theorem closed_supply {a : Toy.Par K} (h : a.k1 ≠ a.k2) {G : P (Toy.T K) (List (Node (Toy.T K)))} {Q}
    (l : (Toy.S a).Upto (Toy.S a).Ev G (Toy.D0 a) Q) : prr G (Toy.D0 a) (fun γ E => (∀ u ∈ γ, (Toy.S a).AccM E u) ∧
      ∃ u ∈ γ, u.root = 0 ∨ ∀ x y v, get E (.inl (.app x y)) = some v → v.1 ≠ u.root) ≤ Q * (4 * Q + 15) / Fintype.card K := by
  have := supplyG (twin_of Toy.sound Toy.rare (Toy.kap_le Q)) (fun c i => Toy.parse_none fun k e x => by
      rcases i with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> cases e <;> first | cases x | (change (if _ then _ else _) = _ at x; split_ifs at x; cases x)) id
    (fun γ B => ∃ u ∈ γ, u.root = 0 ∨ ∀ x y v, B (.inl (.app x y)) = some v → v.1 ≠ u.root)
    (id : Unit → Unit) () (fun _ _ => []) (id : Unit → Unit) () (fun _ _ => []) ?_ (Toy.keys h) Toy.freeStart l
  · simpa [Break, prr, ex_zero] using this
  rintro B γ ts - ⟨k, g⟩ c - - ⟨u, m, e⟩
  have : ∀ r ∈ ts, ∃ x y v, B (.inl (.app x y)) = some v ∧ v.1 = r.root := by
    clear g
    induction ts with
    | nil => simp
    | cons r ts ih =>
      refine List.forall_mem_cons.2 ⟨?_, ih k.2.2⟩
      obtain ⟨⟨-, -, -, -, e⟩, j, k⟩ := k
      have c : ∀ {x y}, run B (.call (.inl (.app x y)) fun v => .ret v.1) = some r.root →
        ∃ x y v, B (.inl (.app x y)) = some v ∧ v.1 = r.root := fun e =>
          let ⟨v, a, b⟩ := Option.bind_eq_some_iff.1 e; ⟨_, _, v, a, Option.some.inj b⟩
      generalize ((Toy.S a).frame r.id r.W).kids = ks at e j
      generalize r.id = i at e
      cases i <;> rcases ks with _ | ⟨y, _ | ⟨_, _ | _⟩⟩ <;> first | exact c e | cases e | skip
      obtain ⟨r', m, i⟩ := j y List.mem_cons_self
      exact (i.2.2.trans (Option.some.inj e)) ▸ ih k r' m
  obtain ⟨r, r1, r2⟩ := g u m
  obtain ⟨x, y, v, v1, v2⟩ := this r r1
  exact e.elim (fun e => (c _ v (.inl ⟨_, _, rfl⟩) v1).1 ((v2.trans r2.2.2).trans e)) fun e => e x y v v1 (v2.trans r2.2.2)
end LazyTwins.JoinToy
