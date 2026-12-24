import Gyre.Async.Proof.Arith.Base4
import Gyre.Async.Proof.Keys.Bridge
import Gyre.Async.Proof.Keys.LevelRun
open Gyre.Async.Arith Gyre.Async.Circuit Common Common.Coin
noncomputable section
namespace Gyre.Async.Game.Level
open Gyre.Async.Arith Gyre.Async.Base Classical
open scoped ENNReal
variable {α γ : Type}

theorem eqv_extra {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] {e : X × Y → X × Y}
    (he : Function.Injective e) (f : X → Y → Coin.P γ) (g : Y → Coin.P γ) (h : ∀ z, f (e z).1 (e z).2 = g z.2) :
    Eqv (Coin.unif X >>= fun x => Coin.unif Y >>= f x) (Coin.unif Y >>= g) :=
  (Eqv.unif_prod fun z : X × Y => f z.1 z.2).symm.trans <|
    (Eqv.unif_bijective (Finite.injective_iff_bijective.1 he) _).trans <|
      (Eqv.of_eq (congrArg _ (funext h))).trans <| (Eqv.unif_prod fun z : X × Y => g z.2).trans
        (Eqv.drop (Coin.unif X) (Coin.unif Y >>= g))

theorem program {C W Y : Type} [Fintype C] [Nonempty C] [Fintype W] [Nonempty W] [Fintype Y] [Nonempty Y]
    [DecidableEq W] [Fintype (W → Y)] (F : C × (W → Y) → W → Y → Coin.P γ) :
    Eqv (Coin.unif Y >>= fun rho => Coin.unif (C × (W → Y)) >>= fun u => Coin.unif W >>= fun ω =>
        F (u.1, Function.update u.2 ω rho) ω rho)
      (Coin.unif (C × (W → Y)) >>= fun u => Coin.unif W >>= fun ω => F u ω (u.2 ω)) := by
  let e (z : Y × (C × (W → Y)) × W) : Y × (C × (W → Y)) × W :=
    (z.2.1.2 z.2.2, (z.2.1.1, Function.update z.2.1.2 z.2.2 z.1), z.2.2)
  have he : Function.Injective e := Function.LeftInverse.injective (g := e) fun z => by simp [e]
  refine Eqv.trans ?_ ((eqv_extra he (fun x y => F (y.1.1, Function.update y.1.2 y.2 x) y.2 x)
    (fun y => F y.1 y.2 (y.1.2 y.2)) fun z => by simp [e]).trans (Eqv.unif_prod _))
  exact Eqv.bind_right fun rho _ => (Eqv.unif_prod fun y : (C × (W → Y)) × W =>
    F (y.1.1, Function.update y.1.2 y.2 rho) y.2 rho).symm

def keysOf (u : Public) (g : Many) : List (Key × List Bytes) :=
  g.order.filterMap fun κ => (g.blank κ).map fun b => (b.key u, (g.st κ).msgs)
def outW : (x : Call) → Coin.P x.Reply := fun x => match x with | .hash x => Coin.call x | .step _ | .message .. => pure []
theorem outW_hash (x : Bytes) : outW (.hash x) = Coin.call x := rfl
variable (H : Bytes → Common.Out) (Ex : Rho → Arith.Mat)
abbrev pub (v : Com × (Omega → Rho)) : Public := (v.1, v.2, Ex)
def ending (𝒮 : User) (K : Public → Forgery × Many → Coin.P Bool) : Coin.P Bool :=
  Coin.unif _ >>= fun v => (𝒮 (pub Ex v)).serve (inner (pub Ex v) outW) .init >>= K (pub Ex v)
def passing' (𝒮 : User) (i : ℕ) (K : Public → Blank → (Forgery × Many) × St → Coin.P Bool) : Coin.P Bool :=
  Coin.unif _ >>= fun v => draw >>= fun b => Coin.call (pkEncode (b.key (pub Ex v)).rho (b.key (pub Ex v)).t) >>= fun o =>
    ((𝒮 (pub Ex v)).serve (passer (pub Ex v) i b) .init).serve (resp (pub Ex v) b (take 64 o)) (freshR (pub Ex v) b) >>=
      K (pub Ex v) b

attribute [local irreducible] Coin.unif box prepare finish Arith.respond St.step lift many

theorem world_eqv (𝒮 : User) (test : Test) : Eqv (Coin.unif Com >>= fun B => world (fun _ => none) Ex 𝒮 test B)
    (ending Ex 𝒮 fun u r => test Coin.call (keysOf u r.2) r.1) :=
  (Eqv.unif_prod fun v : Com × (Omega → Rho) => (𝒮 (pub Ex v)).serve (inner (pub Ex v) outW) .init >>= fun r =>
    test Coin.call (keysOf (pub Ex v) r.2) r.1).symm

theorem ending_eqv (𝒮 : User) (i : ℕ) (K : Public → Forgery × Many → Coin.P Bool) :
    Eqv (ending Ex 𝒮 K) (passing' Ex 𝒮 i fun u b r => K u (r.1.1, close i b r.1.2 r.2)) := by
  refine Eqv.bind_right fun u _ => ((earlyR (pub Ex u) i outW_hash (𝒮 _) .init (Nat.zero_le _) fun _ _ => rfl).bind_left _).trans (.of_eq ?_)
  simp only [bind_assoc, passed, bind_map_left]

theorem prH_eqv {p p' : Coin.P Bool} (h : Eqv p p') : PrH H p = PrH H p' :=
  congrArg (fun μ : PMF Bool => (μ true).toReal) (distH_of_eqv h)

theorem pr_keyed (𝒮 : User) (i : ℕ) (W : Key → Forgery → List Bytes → Coin.P Bool) :
    PrH H (keyed (fun rho A t r => W ⟨rho, A, t⟩ r.1 r.2.msgs) Ex (routed Ex 𝒮 i)) =
      PrH H (passing' Ex 𝒮 i fun u b r => W (b.key u) r.1.1 r.2.msgs) := by
  let Z (v : Com × (Omega → Rho)) (ω : Omega) (k : Key) (s1 : Vec 5 Fq) (o : Common.Out) : Coin.P Bool :=
    ((𝒮 (pub Ex v)).serve (many Coin.call (pub Ex v) (fun _ => none) (some (i, ω, k.t))) .init).serve
      (Arith.respond (take 64 o) fun s r mu => pure (finish k.A k.t s1 r mu, s)) ⟨fun _ => prepare k.A, [], fun _ => none⟩ >>=
        fun r => W k r.1.1 r.2.msgs
  let X (rho : Rho) (s1 : Vec 5 Fq) (t : Vec 6 Fq) : Coin.P Bool := Coin.call (pkEncode rho t) >>= fun o => Coin.unif (Com × (Omega → Rho)) >>= fun v =>
    Coin.unif Omega >>= fun ω => Z (v.1, Function.update v.2 ω rho) ω ⟨rho, Ex rho, t⟩ s1 o
  have su {β σ : Type} [Fintype β] [Nonempty β] (H : (x : Call) → σ → Coin.P (x.Reply × σ))
      (f : β → Coin.Prog Call Call.Reply Forgery) (s : σ) :
      (Coin.unif β >>= f).serve H s = Coin.unif β >>= fun b => (f b).serve H s := by unfold Coin.unif; rfl
  have e : distH H (keyed (fun rho A t r => W ⟨rho, A, t⟩ r.1 r.2.msgs) Ex (routed Ex 𝒮 i)) = distH H
      (Coin.unif Rho >>= fun rho => box 5 (-4) 8 >>= fun s1 => box 6 (-4) 8 >>= fun s2 => X rho s1 ((Ex rho).app s1 + s2)) := by
    refine distH_bind_right fun rho _ => distH_bind_right fun s1 _ => distH_bind_right fun s2 _ => ?_
    generalize (Ex rho).app s1 + s2 = t
    simp only [play, bind_assoc, id, X]
    refine distH_bind_right fun o _ => ?_
    refine (bridge (take 64 o) (Ex rho) t s1 (W ⟨rho, Ex rho, t⟩) _ _ ⟨fun _ => prepare (Ex rho), [], fun _ => none⟩
      ⟨rfl, rfl, rfl⟩).trans (distH_of_eqv (Eqv.trans (.of_eq ?_) (Eqv.unif_prod fun v : Com × (Omega → Rho) =>
        Coin.unif Omega >>= fun ω => Z (v.1, Function.update v.2 ω rho) ω ⟨rho, Ex rho, t⟩ s1 o).symm))
    simp only [Z, routed, su, bind_assoc, map_def, serve_bind, pure_def, serve_ret, ret_bind]
  rw [PrH_eq, probH, e, ← probH, ← PrH_eq]
  refine prH_eqv H ?_
  let F (v : Com × (Omega → Rho)) (ω : Omega) (rho : Rho) : Coin.P Bool := box 5 (-4) 8 >>= fun s1 => box 6 (-4) 8 >>= fun s2 =>
    Coin.call (pkEncode rho ((Ex rho).app s1 + s2)) >>= fun o => Z v ω ⟨rho, Ex rho, (Ex rho).app s1 + s2⟩ s1 o
  refine Eqv.trans (Eqv.bind_right fun rho _ => ?_) ((program F).trans (Eqv.bind_right fun u _ => ?_))
  · refine (Eqv.bind_right fun s1 _ => (Eqv.bind_right fun s2 _ => (Eqv.comm _ _ _).trans
      (Eqv.bind_right fun u _ => Eqv.comm _ _ _)).trans ((Eqv.comm _ _ _).trans
        (Eqv.bind_right fun u _ => Eqv.comm _ _ _))).trans ((Eqv.comm _ _ _).trans (Eqv.bind_right fun u _ => Eqv.comm _ _ _))
  · simp only [draw, bind_assoc, pure_bind]
    exact (Eqv.comm _ _ _).trans (Eqv.bind_right fun s1 _ => Eqv.comm _ _ _)

theorem route_view (𝒮 : User) (D : Forgery → Bool) (i : ℕ) :
    PrH H (do world (fun _ => none) Ex 𝒮 (fun _ _ f => pure (D f)) (← Coin.unif Com)) =
      PrH H (keyed (fun _ _ _ r => pure (D r.1)) Ex (routed Ex 𝒮 i)) := by
  rw [pr_keyed H Ex 𝒮 i fun _ f _ => pure (D f), prH_eqv H ((world_eqv Ex 𝒮 _).trans (ending_eqv Ex 𝒮 i _))]

def under (k : Key) (f : Forgery) (ms : List Bytes) : Coin.P Bool :=
  Arith.verify Coin.call k.rho k.A k.t f >>= fun b => pure (b && decide (hints f.h ≤ 55) && decide (f.msg ∉ ms))

theorem prob_sum {ι : Type} (s : Finset ι) {p : Coin.P α} {f : α → Coin.P Bool} {g : ι → α → Coin.P Bool}
    (h : ∀ a, Arith.Leaf p a → ∀ T, prob (f a) T ≤ ∑ j ∈ s, prob (g j a) T) (T : Table) :
    prob (p >>= f) T ≤ ∑ j ∈ s, prob (p >>= g j) T := by
  simp only [prob_bind]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun r => ?_
  by_cases hr : run p T r = 0
  · simp only [hr, zero_mul, zero_le]
  · rw [← Finset.mul_sum]; exact mul_le_mul_right (h r.1 (leaf_of_run hr) r.2) _

theorem mono {p : Coin.P α} {f g : α → Coin.P Bool} (h : ∀ a, Arith.Leaf p a → ∀ T, prob (f a) T ≤ prob (g a) T) (T : Table) :
    prob (p >>= f) T ≤ prob (p >>= g) T := by
  simpa using prob_bind_le (ε := 0) fun r hr => by simpa using h r.1 (leaf_of_run hr) r.2

theorem prob_or (p : Coin.P α) (g : α → Bool) (p' : Coin.P Bool) (T : Table) :
    prob (p >>= fun a => p' >>= fun b => pure (g a || b)) T ≤ prob (p >>= fun a => pure (g a)) T + prob p' T := by
  have := prob_sum (Finset.univ : Finset Bool) (p := p) (f := fun a => p' >>= fun b => pure (g a || b))
    (g := fun j a => if j then pure (g a) else p') (fun a _ T => ?_) T
  · rw [Fintype.sum_bool] at this
    simpa only [if_true, Bool.false_eq_true, if_false, (Eqv.drop p p').prob] using this
  · rw [Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false]
    cases g a with
    | false => simp only [Bool.false_or, bind_pure]; exact le_add_self
    | true => exact (prob_le_one _ _).trans (le_add_right (by simp [prob, Coin.law]))

theorem forged_le (φ : ℕ → Option (Key × List Bytes)) (f : Forgery) (T : Table) : ∀ (l : List ℕ) (n : ℕ), l.length ≤ n →
    prob (forged Coin.call (l.filterMap φ) f) T ≤
      ∑ j ∈ Finset.range n, prob ((l[j]?.bind φ).elim (pure false) fun y => under y.1 f y.2) T
  | [], _, _ => by simp [forged, prob, Coin.law]
  | κ :: l, n + 1, h => by
    rw [Finset.sum_range_succ', add_comm]
    have ih := forged_le φ f T l n (by simpa using h)
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some, List.filterMap_cons]
    cases φ κ with
    | none => exact ih.trans le_add_self
    | some y => exact (prob_or _ _ _ T).trans (add_le_add le_rfl ih)

theorem order_le (u : Public) (p : Coin.Prog Ask Ask.Reply α) : ∀ (g : Many) (m : ℕ) (r : α × Many),
    p.Calls (· matches .omega _) m → Arith.Leaf (p.serve (inner u outW) g) r → r.2.order.length ≤ g.order.length + m := by
  induction p with
  | ret a => intro g m r _ h; rw [leaf_pure.1 h]; exact Nat.le_add_right _ _
  | coin n k ih => intro g m r hc h; obtain ⟨j, h⟩ := Base.leaf_coin.1 h; exact ih j g m r (hc j) h
  | ask x k ih =>
    intro g m r hc h
    obtain ⟨a, ha, h⟩ := leaf_bind.1 h
    have h1 := ih _ _ _ r (hc.2 a.1) h
    have h2 := hc.1
    rw [(inner_leaf u outW_hash x g a ha).1] at h1
    cases x <;> simp only [after, Bool.toNat_true, Bool.toNat_false] at h1 h2 <;> try omega
    split_ifs at h1
    · omega
    · rw [List.length_append, List.length_singleton] at h1; omega

def atPlace (j : ℕ) (u : Public) (r : Forgery × Many) : Coin.P Bool :=
  (r.2.order[j]?.bind fun κ => (r.2.blank κ).map fun b => (b.key u, (r.2.st κ).msgs)).elim (pure false)
    fun y => under y.1 r.1 y.2

theorem place_le (𝒮 : User) (j : ℕ) (T : Table) : prob (ending Ex 𝒮 (atPlace j)) T ≤
    prob (passing' Ex 𝒮 j fun u b r => under (b.key u) r.1.1 r.2.msgs) T := by
  rw [(ending_eqv Ex 𝒮 j _).prob]
  refine mono (fun u _ T => mono (fun b _ T => mono (fun o _ T => mono (fun r hr T => ?_) T) T) T) _
  beta_reduce
  unfold atPlace close
  cases hj : r.1.2.order[j]? with
  | none => simp [hj, prob, Coin.law]
  | some κ => simp only [merge, hj, Option.bind_some, Function.update_self, Option.map_some, Option.elim_some, le_refl]

theorem route_forged (𝒮 : User) (n : ℕ) (h : ∀ u, (𝒮 u).Calls (· matches .omega _) n) :
    PrH H (do world (fun _ => none) Ex 𝒮 forged (← Coin.unif Com)) ≤
      ∑ i ∈ Finset.range n, PrH H (keyed wins Ex (routed Ex 𝒮 i)) := by
  have e : wins = fun rho A t r => under ⟨rho, A, t⟩ r.1 r.2.msgs := by
    funext rho A t r
    simp only [wins, Circuit.verify, under, bind_assoc, pure_bind]
  simp only [e, pr_keyed]
  rw [prH_eqv H (world_eqv Ex 𝒮 _)]
  simp only [PrH_eq]
  rw [← ENNReal.toReal_sum fun _ _ => probH_ne_top _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => probH_ne_top _) ?_
  refine le_trans ?_ (Finset.sum_le_sum fun j _ => place_le Ex 𝒮 j _)
  refine prob_sum _ (fun u _ T => prob_sum _ (fun r hr T => forged_le _ _ T _ n ?_) T) _
  simpa [Many.init] using order_le _ _ _ n r (h _) hr
end Gyre.Async.Game.Level
