import Selection.Spec.ThresholdStatement
import Potluck.Threshold.Exec
/-! Execution under fixed functions, lazily sampled tables, and counting. -/
namespace Selection.Thr
open Faest
open Faest.Prog hiding pure bind
open Faest.Thr (Samples samples_random samples_bits)
open Faest.Group (lazily)
variable {O S S' : Sig} {α β σ κ : Type} (H : (q : O.Q) → O.R q)

def under (p : Prog O α) : Prog Sig.empty α := p.lift fun q => .pure (H q)
def ex (p : Prog O α) (f : α → Rat) : Rat := (under H p).expect f

/-- The value of a program without coins. -/
def val : Prog O α → α
  | .pure a => a
  | .unif _ k => val (k 0)
  | .query q k => val (k (H q))

@[simp] theorem ex_pure (a : α) (f) : ex H (.pure a) f = f a := rfl
@[simp] theorem ex_bind (p : Prog O α) (g : α → Prog O β) (f) : ex H (p.bind g) f = ex H p fun a => ex H (g a) f := by
  simp only [ex, under, lift_bind, expect_bind]
theorem ex_query (q) (k : O.R q → Prog O α) (f) : ex H (.query q k) f = ex H (k (H q)) f := rfl
theorem ex_unif (n) (k : Fin (n + 1) → Prog O α) (f) : ex H (.unif n k) f = avg fun i => ex H (k i) f := by
  simp only [ex, under, lift_unif, expect_unif]
theorem ex_ite (c : Prop) [Decidable c] (p q : Prog O α) (f) :
    ex H (if c then p else q) f = if c then ex H p f else ex H q f := by split <;> rfl
theorem ex_mono (p : Prog O α) {f g : α → Rat} (h : ∀ a, f a ≤ g a) : ex H p f ≤ ex H p g := expect_mono _ h
theorem ex_add (p : Prog O α) (f g : α → Rat) : ex H p (fun a => f a + g a) = ex H p f + ex H p g := expect_add ..
theorem ex_const (p : Prog O α) (c : Rat) : ex H p (fun _ => c) = c := expect_const ..
theorem ex_le_add (p : Prog O α) {f g : α → Rat} {ε : Rat} (h : ∀ a, f a ≤ g a + ε) : ex H p f ≤ ex H p g + ε := by
  have := ex_mono H p h
  rwa [ex_add, ex_const] at this
theorem avg_le_add [Enum α] [Nonempty α] {f g : α → Rat} {ε : Rat} (h : ∀ a, f a ≤ g a + ε) : avg f ≤ avg g + ε := by
  have := avg_mono h
  rwa [avg_add, avg_const] at this
theorem probWith_eq {S : Scheme} (F : S.Functions) (p : Prog S.All Bool) : S.probWith F p = ex F p fun b => ind (b = true) :=
  prob_eq _
theorem ex_samples [Enum α] {p : (S : Sig) → Prog S α} (h : Samples p) (f) : ex H (p O) f = avg f := by
  unfold ex under; rw [h.lift, h.unif]

theorem ex_val {p : Prog O α} (h : Deterministic p) (f) : ex H p f = f (val H p) := by
  induction p with
  | pure a => rfl
  | unif n k _ => exact h.elim
  | query q k ih => exact ih (H q) (h _)
@[simp] theorem val_pure (a : α) : val H (.pure a) = a := rfl
@[simp] theorem val_bind (p : Prog O α) (g : α → Prog O β) : val H (p.bind g) = val H (g (val H p)) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact ih 0
  | query q k ih => exact ih _

theorem det_ask (q : O.Q) : Deterministic (ask q) := fun _ => trivial
theorem det_bind {p : Prog O α} {f : α → Prog O β} (h : Deterministic p) (hf : ∀ a, Deterministic (f a)) :
    Deterministic (p.bind f) := by
  induction p with
  | pure a => exact hf a
  | unif => exact h.elim
  | query q k ih => exact fun r => ih r (h r)
theorem det_mapList {f : α → Prog O β} (h : ∀ a, Deterministic (f a)) (l : List α) : Deterministic (mapList f l) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact det_bind (h a) fun _ => det_bind ih fun _ => trivial
theorem det_lift {g : (q : S.Q) → Prog O (S.R q)} (hg : ∀ q, Deterministic (g q)) {p : Prog S α} (h : Deterministic p) :
    Deterministic (p.lift g) := by
  induction p with
  | pure a => trivial
  | unif => exact h.elim
  | query q k ih => rw [lift_query]; exact det_bind (hg q) fun r => ih r (h r)
theorem val_mapList (f : α → Prog O β) (l : List α) : val H (mapList f l) = l.map fun a => val H (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [mapList, val_bind, val_pure, ih, List.map_cons]

theorem det_others {S : Scheme} {p : Prog S.O α} (h : Deterministic p) : Deterministic (S.others p) :=
  det_lift (fun q => det_ask (O := S.All) (.other q)) h
theorem det_challenge (S : Scheme) (pub a μ) : Deterministic (S.challenge pub a μ) := by
  have chain (l v) : Deterministic (S.chain pub a l v) := by
    induction l generalizing v with
    | nil => trivial
    | cons j l ih => exact fun _ => ih _
  exact det_bind (det_bind (chain _ _) fun _ => trivial) fun _ =>
    det_bind (det_bind (det_mapList (fun c => det_ask (O := S.All) (.last _ μ c)) _) fun _ => trivial) fun R =>
      det_bind (det_others (S.sel_det R)) fun _ => trivial

theorem all_then {P : β → Prop} {p : Prog S α} {f : α → Prog S β} (h : ∀ a, All P (f a)) : All P (p.bind f) :=
  all_bind.2 (all_of_forall h _)

theorem all_lift {P : α → Prop} {p : Prog S α} (g : (q : S.Q) → Prog S' (S.R q)) (h : All P p) : All P (p.lift g) := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => rw [lift_query]; exact all_then fun r => ih r (h r)

theorem length_le [DecidableEq α] {l l' : List α} (hn : l.Nodup) (h : ∀ a ∈ l, a ∈ l') : l.length ≤ l'.length := by
  have := lsum_le_of_subset hn h (f := fun _ => 1) fun _ _ => by decide
  rw [lsum_const, lsum_const, Rat.mul_one, Rat.mul_one] at this
  exact Rat.natCast_le_natCast.1 this

/-- Two large subsets of `u` meet outside `bad`. -/
theorem meet [DecidableEq α] {a b u bad : List α} (ha : a.Nodup) (hb : b.Nodup) (hau : ∀ i ∈ a, i ∈ u) (hbu : ∀ i ∈ b, i ∈ u)
    (h : u.length + bad.length < a.length + b.length) : ∃ i ∈ a, i ∈ b ∧ i ∉ bad := by
  refine Classical.byContradiction fun no => ?_
  have h1 := length_le (hb.filter (· ∈ a)) (l' := bad) (by grind)
  have h2 := length_le (l := a ++ b.filter fun i => !decide (i ∈ a)) (l' := u)
    (List.nodup_append.2 ⟨ha, hb.filter _, by grind⟩) (by grind)
  have h3 := (List.filter_append_perm (fun i => decide (i ∈ a)) b).length_eq
  simp only [List.length_append] at h2 h3
  omega

/-! ## Programs against a handler -/

section
variable (h : Handler S O σ)

def X (p : Prog S α) (s : σ) (F : α → σ → Rat) : Rat := ex H (p.simulate h s) fun r => F r.1 r.2

theorem X_pure (a : α) (s F) : X H h (.pure a) s F = F a s := rfl
theorem X_bind (p : Prog S α) (g : α → Prog S β) (s F) : X H h (p.bind g) s F = X H h p s fun a s => X H h (g a) s F := by
  simp only [X, simulate_bind, ex_bind]
theorem X_unif (n) (k : Fin (n + 1) → Prog S α) (s F) : X H h (.unif n k) s F = avg fun i => X H h (k i) s F := by
  simp only [X, simulate_unif, ex_unif]
theorem X_query (q) (k : S.R q → Prog S α) (s F) : X H h (.query q k) s F = ex H (h q s) fun r => X H h (k r.1) r.2 F := by
  simp only [X, simulate_query, ex_bind]
theorem X_ite (c : Prop) [Decidable c] (p q : Prog S α) (s F) :
    X H h (if c then p else q) s F = if c then X H h p s F else X H h q s F := by split <;> rfl
theorem X_samples [Enum α] {p : (S : Sig) → Prog S α} (hp : Samples p) (s F) : X H h (p S) s F = avg (F · s) := by
  simp only [X, hp.simulate, ex_bind, ex_pure, ex_samples H hp]
theorem X_lift {g : (q : O.Q) → Prog S (O.R q)} (hg : ∀ q s F, X H h (g q) s F = F (H q) s) (p : Prog O α) (s F) :
    X H h (p.lift g) s F = ex H p (F · s) := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [lift_unif, X_unif, ex_unif, ih]
  | query q k ih => rw [lift_query, X_bind, hg]; exact ih _

end

theorem simulate_forward' {h : Handler S S' σ} {g : (q : O.Q) → Prog S (O.R q)} {g' : (q : O.Q) → Prog S' (O.R q)} {s : σ}
    (hg : ∀ q, (g q).simulate h s = (g' q).bind fun r => .pure (r, s)) (p : Prog O α) :
    (p.lift g).simulate h s = (p.lift g').bind fun a => .pure (a, s) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q k ih => simp only [lift_query, simulate_bind, hg, bind_assoc', pure_bind', ih]

/-! ## Lazily sampled tables -/

section
variable [BEq κ] [Enum β]

def once (x : κ) (T : List (κ × β)) (F : β → List (κ × β) → Rat) : Rat :=
  match T.lookup x with
  | some b => F b T
  | none => avg fun b => F b ((x, b) :: T)

theorem ex_lazily {p : (S : Sig) → Prog S β} (hp : Samples p) (x : κ) (T F) :
    ex H (lazily (p O) x T) F = once x T fun b T => F (b, T) := by
  unfold lazily once
  cases T.lookup x <;> simp only [bind_eq, pure_eq, ex_bind, ex_pure, ex_samples H hp]

def many : List κ → List (κ × β) → (List β → List (κ × β) → Rat) → Rat
  | [], T, F => F [] T
  | x :: xs, T, F => once x T fun b T => many xs T fun bs => F (b :: bs)

variable [LawfulBEq κ]

omit [Enum β] in
theorem lookup_cons [DecidableEq κ] (x y : κ) (b : β) (T) : ((x, b) :: T).lookup y = if y = x then some b else T.lookup y := by
  rw [List.lookup_cons]; grind

/-- `T'` is `T` with the points `xs` defined. -/
structure Grow (xs : List κ) (T T' : List (κ × β)) : Prop where
  keep : ∀ x, (T.lookup x).isSome → T'.lookup x = T.lookup x
  dom : ∀ x, (T'.lookup x).isSome ↔ (T.lookup x).isSome ∨ x ∈ xs

theorem many_mono (d : β) (xs : List κ) (T) {F F' : List β → List (κ × β) → Rat}
    (hF : ∀ T', Grow xs T T' → F (xs.map fun x => (T'.lookup x).getD d) T' ≤ F' (xs.map fun x => (T'.lookup x).getD d) T') :
    many xs T F ≤ many xs T F' := by
  classical
  induction xs generalizing T F F' with
  | nil => exact hF T ⟨fun _ _ => rfl, by simp⟩
  | cons x xs ih =>
    simp only [many, once]
    cases e : T.lookup x with
    | some b =>
      refine ih _ fun T' g => ?_
      have := hF T' ⟨g.keep, fun y => by rw [g.dom, List.mem_cons]; clear ih hF; grind⟩
      rwa [List.map_cons, g.keep x (by rw [e]; rfl), e] at this
    | none =>
      refine avg_mono fun b => ih _ fun T' g => ?_
      have k := g.keep; have m := g.dom
      simp only [lookup_cons] at k m
      have := hF T' ⟨fun y => by have := k y; clear ih hF k m; grind, fun y => by rw [m, List.mem_cons]; clear ih hF k m; grind⟩
      rwa [List.map_cons, k x (by simp), ite_eq_left rfl] at this

omit [LawfulBEq κ] in
theorem many_const [Nonempty β] (xs : List κ) (T : List (κ × β)) (c : Rat) : many xs T (fun _ _ => c) = c := by
  induction xs generalizing T with
  | nil => rfl
  | cons x xs ih => simp only [many, once, ih, avg_const]; split <;> rfl

omit [LawfulBEq κ] in
theorem many_old (d : β) (xs : List κ) (T F) (hx : ∀ x ∈ xs, (T.lookup x).isSome) :
    many xs T F = F (xs.map fun x => (T.lookup x).getD d) T := by
  induction xs generalizing F with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (hx x List.mem_cons_self)
    simp only [many, once, e, List.map_cons, Option.getD_some]
    exact ih _ fun y hy => hx y (List.mem_cons_of_mem _ hy)

/-- A sum with a fresh term is uniform. -/
theorem many_fresh {op : β → β → β} (hl : ∀ a, Reg (op a)) (hr : ∀ a, Reg (op · a)) (b : β) (xs : List κ) (hn : xs.Nodup) (T)
    (hx : ∃ x ∈ xs, T.lookup x = none) (g : β → Rat) : many xs T (fun bs _ => g (bs.foldr op b)) = avg g := by
  classical
  have : Nonempty β := ⟨b⟩
  induction xs generalizing T g with
  | nil => simp at hx
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    have same (c) (y) (hy : y ∈ xs) : ((x, c) :: T).lookup y = T.lookup y := by
      rw [lookup_cons, ite_eq_right fun e : y = x => hn.1 (e ▸ hy)]
    simp only [many, once, List.foldr_cons]
    by_cases t : ∃ y ∈ xs, T.lookup y = none
    · cases T.lookup x with
      | some c => exact (ih hn.2 T t fun w => g (op c w)).trans (hl c g)
      | none =>
        refine (avg_congr fun c => ?_).trans (avg_const (α := β) _)
        exact (ih hn.2 _ (t.imp fun y hy => ⟨hy.1, (same c y hy.1).trans hy.2⟩) fun w => g (op c w)).trans (hl c g)
    · obtain ⟨y, hy, e⟩ := hx
      obtain rfl : y = x := (List.mem_cons.1 hy).resolve_right fun m => t ⟨y, m, e⟩
      rw [e]
      refine (avg_congr fun c => ?_).trans (hr ((xs.map fun x => (T.lookup x).getD b).foldr op b) g)
      rw [many_old b _ _ _ fun z hz => by rw [same c z hz]; exact Option.isSome_iff_ne_none.2 fun e => t ⟨z, hz, e⟩,
        List.map_congr_left fun z hz => by rw [same c z hz]]

end

/-! ## Counting -/

namespace Count
variable {p : S.Q → Bool}

theorem bind0 {a : Prog S α} {f : α → Prog S β} {m : Nat} (h : AtMost p a 0) (hf : ∀ x, AtMost p (f x) m) :
    AtMost p (a.bind f) m := (h.bind hf).mono (by omega)
theorem bind1 {a : Prog S α} {f : α → Prog S β} {m : Nat} (h : AtMost p a m) (hf : ∀ x, AtMost p (f x) 0) :
    AtMost p (a.bind f) m := h.bind hf
theorem vec0 {a : Prog S α} (h : AtMost p a 0) (m : Nat) : AtMost p (vec a m) 0 := atMost_vec h m
theorem random0 {n : Nat} : AtMost p (GF.random : Prog S (GF n)) 0 := (atMost_bits _ _).map _

theorem congr {p₂ : S.Q → Bool} {a : Prog S α} {n : Nat} (h : AtMost p a n) (e : ∀ q, p q = p₂ q) :
    AtMost p₂ a n := funext e ▸ h

theorem sim1 {p' : S'.Q → Bool} {h : Handler S S' σ} (hh : ∀ q s, AtMost p' (h q s) (if p q then 1 else 0))
    {a : Prog S α} {n : Nat} (ha : AtMost p a n) (s : σ) : AtMost p' (a.simulate h s) n :=
  (atMost_simulate₂ (c₁ := 1) (c₂ := 0) (fun q s => (hh q s).mono (Nat.le_add_right _ _)) ha ha s).mono (by omega)

theorem union {p₁ p₂ : S.Q → Bool} {a : Prog S α} {n₁ n₂ : Nat} (h₁ : AtMost p₁ a n₁) (h₂ : AtMost p₂ a n₂) :
    AtMost (fun q => p₁ q || p₂ q) a (n₁ + n₂) := by
  induction a generalizing n₁ n₂ with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (h₁ i) (h₂ i)
  | query q k ih =>
    rw [atMost_query] at h₁ h₂ ⊢
    have e₁ := h₁.1; have e₂ := h₂.1
    refine ⟨?_, fun r => (ih r (h₁.2 r) (h₂.2 r)).mono ?_⟩ <;> revert e₁ e₂ <;> cases p₁ q <;> cases p₂ q <;>
      simp <;> omega

theorem query1 {q : S.Q} {k : S.R q → Prog S α} (h : ∀ r, AtMost p (k r) 0) :
    AtMost p (.query q k) (if p q then 1 else 0) := bind1 (atMost_ask q) h
theorem query0 {q : S.Q} {k : S.R q → Prog S α} {n} (hq : p q = false) (h : ∀ r, AtMost p (k r) n) :
    AtMost p (.query q k) n := by
  rw [atMost_query, hq]; exact ⟨nofun, h⟩

end Count

theorem unit_nonneg (n : Nat) : (0 : Rat) ≤ 1 / 2 ^ n := by
  rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide)))
theorem div_nonneg (a n : Nat) : (0 : Rat) ≤ a / 2 ^ n := by
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := a)) (unit_nonneg n)
  rwa [Rat.div_def, Rat.one_mul] at this
theorem le_add_nonneg {a b : Rat} (h : 0 ≤ b) : a ≤ a + b := by grind
theorem ite_le {p : Prop} {i j : Decidable p} {a b c d : Rat} (h : p → a ≤ c) (h' : ¬p → b ≤ d) :
    @ite _ p i a b ≤ @ite _ p j c d := by
  by_cases e : p
  · rw [ite_eq_left e, ite_eq_left e]; exact h e
  · rw [ite_eq_right e, ite_eq_right e]; exact h' e

/-! ## The protocol's programs -/

open Protocol
variable {G : Protocol} (F : G.S.Functions)

def mkCoins (x : G.Ticket × Vector G.K (G.S.k + 2) × G.K × G.S.Table) : Coins G := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
theorem mkCoins_inj (a b) (h : mkCoins (G := G) a = mkCoins b) : a = b :=
  congrArg (fun c : Coins G => (c.s, c.δ, c.β, c.p)) h
theorem mkCoins_surj (c : Coins G) : ∃ a, mkCoins a = c := ⟨(c.s, c.δ, c.β, c.p), rfl⟩
noncomputable instance : Enum (Coins G) := Enum.ofBij mkCoins mkCoins_inj mkCoins_surj
instance : Inhabited (Coins G) := ⟨⟨zeros, zeros, 0, zeros⟩⟩

theorem samples_coins : Samples fun S => (G.randomCoins : Prog S _) where
  lift g := by
    simp only [randomCoins, bind_eq, pure_eq, lift_bind, lift_pure, ((samples_random _).vec _).lift, (samples_random _).lift]
  simulate g s := by
    simp only [randomCoins, bind_eq, pure_eq, simulate_bind, simulate_pure, ((samples_random _).vec _).simulate,
      (samples_random _).simulate, bind_assoc', pure_bind']
  unif f := by
    rw [← avg_bij mkCoins mkCoins_inj mkCoins_surj f]
    simp only [randomCoins, bind_eq, pure_eq, expect_bind, expect_pure, ((samples_random _).vec _).unif,
      (samples_random _).unif, avg_prod]
    rfl

theorem _root_.Selection.Protocol.Valid.isField (h : G.Valid) : GF.IsField G.S.lam := ⟨h.pos, h.field⟩

/-- The values of the two digests and of the challenge. -/
def muOf (msg : Bits) : Bits := val F (G.S.others (G.mu msg))
def digestOf (pk : G.S.PK) (msg : Bits) : G.Digest := val F (G.S.others (G.digest pk msg))
def challengeOf (pub : G.S.Pub) (a : G.S.Hidden) (μ : Bits) : G.S.Row × Option G.S.Ch := val F (G.S.challenge pub a μ)

theorem ex_mu (hG : G.Valid) (msg f) : ex F (G.S.others (G.mu msg)) f = f (muOf F msg) := ex_val F (det_others (hG.mu_det _)) f
theorem ex_digest (hG : G.Valid) (pk msg f) : ex F (G.S.others (G.digest pk msg)) f = f (digestOf F pk msg) :=
  ex_val F (det_others (hG.digest_det _ _)) f
theorem ex_challenge (pub a μ f) : ex F (G.S.challenge pub a μ) f = f (challengeOf F pub a μ) := ex_val F (det_challenge ..) f

/-- A handler of the PRF interface that passes the calls of functions on. -/
def Passes (h : Handler G.PrfSig G.S.All σ) : Prop := ∀ q s, h (.fn q) s = .query q fun a => .pure (a, s)
theorem passes_real (f) : Passes (G.realPrf f) := fun _ _ => rfl
theorem passes_ideal : Passes G.idealPrf := fun _ _ => rfl

theorem sim_call {h : Handler G.PrfSig G.S.All σ} (hh : Passes h) (p : Prog G.S.All α) (s) :
    (G.call p).simulate h s = p.bind fun a => .pure (a, s) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q k ih =>
    show (h (.fn q) s).bind _ = _
    rw [hh]; exact congrArg (Prog.query q) (funext ih)
theorem X_call {h : Handler G.PrfSig G.S.All σ} (hh : Passes h) (p : Prog G.S.All α) (s U) :
    X F h (G.call p) s U = ex F p (U · s) := by
  simp only [X, sim_call hh, ex_bind, ex_pure]
theorem ex_withRandom (p : Prog G.PrfSig α) (U) : ex F (G.withRandom p) U = X F G.idealPrf p ([], []) fun a _ => U a := by
  simp only [withRandom, bind_eq, pure_eq, ex_bind, ex_pure, X]
theorem ex_withPrf (f) (p : Prog G.PrfSig α) (U) : ex F (G.withPrf f p) U = X F (G.realPrf f) p [] fun a _ => U a := by
  simp only [withPrf, bind_eq, pure_eq, ex_bind, ex_pure, X]

end Selection.Thr
