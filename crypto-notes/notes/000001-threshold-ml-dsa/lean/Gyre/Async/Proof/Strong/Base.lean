import Gyre.Async.Proof.Arith.FastTape
import Gyre.Async.Proof.Keys.CircBase
import Gyre.Async.Proof.Keys.Top
import Gyre.Async.Proof.Signing.EagerTape
import Gyre.Async.Statement.Game.Strong
open Gyre.Async.Arith Gyre.Async.Circuit Gyre.Async.Game Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Strong
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Digests Classical
variable {α β : Type} {H : Bytes → Common.Out} {L : Type} [Field L] [Algebra Fq L]

def sigH (H : Bytes → Common.Out) (A : Arith.Mat) (t d : Vec 6 Fq) (m mu : Bytes) (e psi lam : List Fq) : Forgery :=
  let w1 : Vec 6 (ZMod 16) := fun k => ((e.getD (k / 5) 0).val / 16 ^ (k % 5 : ℕ) % 16 : ℕ) + 1 - (d k).val
  let ct := take 48 (H (mu ++ w1Encode w1))
  let c := Arith.sampleInBall (H ct)
  let z : Vec 5 Fq := fun i =>
    ((psi.getD i 0).val / 8 : ℕ) - 523776 - (((lam.getD (i / 2) 0).val / 1024 ^ (i % 2 : ℕ) % 1024 : ℕ) - 288)
  let r := A.app z - Arith.scale c fun i => (Arith.high (t i) * 2 ^ 13 : Fq)
  ⟨m, ct, z, fun k => Circuit.highBits (r k) ≠ w1 k⟩

theorem distH_signature (A : Arith.Mat) (t d : Vec 6 Fq) (m mu : Bytes) (e psi lam : List Fq) :
    distH H (signature A t d m mu e psi lam) = PMF.pure (sigH H A t d m mu e psi lam) := rfl

theorem PrH_map_eq_one {p : Coin.P α} {x : α} (h : distH H p = PMF.pure x) (q : α → Bool) :
    PrH H (q <$> p) = 1 ↔ q x = true := by
  rw [PrH_eq, probH, distH_map, h, PMF.pure_map]
  cases q x <;> simp

theorem shows_iff (m : Rec L) (k : Key) (i : ℕ) (msg : Bytes) (f : Forgery) : Shows H m k i msg f ↔
    (m.fin i).getD 3 [] ≠ [] ∧ f = sigH H k.A k.t (fun c => ((m.pre i).getD 3 []).getD c 0) msg
      (take 64 (H (take 64 (H (pkEncode k.rho k.t)) ++ msg))) ((m.fin i).getD 0 []) ((m.fin i).getD 1 []) ((m.fin i).getD 3 []) := by
  unfold Shows
  dsimp only
  rw [PrH_map_eq_one (distH_signature ..), decide_eq_true_eq]

theorem distH_next_still (c : Arith.Circ Fq α) : ∀ (sup : ℕ → Fq) (u : ℕ), Eager.Fresh c 0 →
    distH H (next Coin.call c) = PMF.pure ((nextOn H sup c u).1, (nextOn H sup c u).2.1) := by
  induction c with
  | ret a => intro _ _ _; rfl
  | coin n k ih => intro _ _ h; exact h.elim
  | ask x k ih =>
    intro sup u h
    cases x with
    | fresh n =>
      obtain ⟨h0, h1⟩ := h
      obtain rfl : n = 0 := Nat.le_zero.1 h0
      have e : (fun i : Fin 0 => sup (u + i)) = fun i => i.elim0 := funext fun i => i.elim0
      simp only [next, nextOn, distH_bind, distH_unif]
      have hv : ∀ v : Fin 0 → Fq, v = fun i => i.elim0 := fun v => funext fun i => i.elim0
      rw [show (PMF.uniformOfFintype (Fin 0 → Fq)) = PMF.pure (fun i => i.elim0) from ?_, PMF.pure_bind, e]
      · exact ih _ sup (u + 0) (by simpa using h1 (fun i => i.elim0))
      · ext v; rw [hv v]; simp [PMF.uniformOfFintype_apply]
    | hash y => exact ih (H y) sup u (h (H y))
    | reveal n v => rfl
    | multiply n x y l => rfl
theorem still_nextOn (sup : ℕ → Fq) (c : Arith.Circ Fq α) : ∀ u, Eager.Fresh c 0 → Eager.Fresh (nextOn H sup c u).2.1 0 := by
  induction c with
  | ret a => exact fun _ h => h
  | coin n k ih => exact fun _ h => h.elim
  | ask x k ih =>
    intro u h
    cases x with
    | fresh n => exact ih _ _ (by simpa using h.2 _)
    | hash y => exact ih _ _ (h _)
    | reveal n v => exact h _
    | multiply n x y l => exact h _
theorem still_finish (A : Arith.Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (r : Ready Fq) (mu : Bytes) :
    Eager.Fresh (finish A t s1 r mu) 0 := by
  unfold finish
  intro e o o' psi psi'
  show Eager.Fresh (ite _ _ _) 0
  split
  · exact fun _ => trivial
  · trivial
def givesH (H : Bytes → Common.Out) (A : Arith.Mat) (t d : Vec 6 Fq) (m mu : Bytes) (v : List (List Fq)) : List Forgery :=
  if v.getD 3 [] = [] then [] else [sigH H A t d m mu (v.getD 0 []) (v.getD 1 []) (v.getD 3 [])]
theorem mem_givesH {A : Arith.Mat} {t d : Vec 6 Fq} {m mu : Bytes} {v : List (List Fq)} {f : Forgery} :
    f ∈ givesH H A t d m mu v ↔ v.getD 3 [] ≠ [] ∧ f = sigH H A t d m mu (v.getD 0 []) (v.getD 1 []) (v.getD 3 []) := by
  unfold givesH
  split
  · exact ⟨fun k => (nomatch k), fun k => (k.1 ‹_›).elim⟩
  · exact ⟨fun k => ⟨‹_›, List.mem_singleton.1 k⟩, fun k => List.mem_singleton.2 k.2⟩
attribute [local irreducible] sigH signature in
theorem distH_gives {c : Attempt} (hc : Eager.Fresh c 0) (sup : ℕ → Fq) (u : ℕ) (A : Arith.Mat) (t d : Vec 6 Fq) (m mu : Bytes) :
    distH H (gives A t d m mu c) = PMF.pure (givesH H A t d m mu (stepsOn H sup 4 (c, u)).1) := by
  have h1 := still_nextOn (H := H) sup c u hc
  have h2 := still_nextOn (H := H) sup _ (nextOn H sup c u).2.2 h1
  have h3 := still_nextOn (H := H) sup _ (nextOn H sup (nextOn H sup c u).2.1 (nextOn H sup c u).2.2).2.2 h2
  unfold gives
  rw [distH_bind, distH_next_still c sup u hc, PMF.pure_bind]
  dsimp only
  rw [distH_bind, distH_next_still _ sup (nextOn H sup c u).2.2 h1, PMF.pure_bind]
  dsimp only
  rw [distH_bind, distH_next_still _ sup (nextOn H sup (nextOn H sup c u).2.1 (nextOn H sup c u).2.2).2.2 h2,
    PMF.pure_bind]
  dsimp only
  rw [distH_bind, distH_next_still _ sup (nextOn H sup (nextOn H sup (nextOn H sup c u).2.1 (nextOn H sup c u).2.2).2.1
    (nextOn H sup (nextOn H sup c u).2.1 (nextOn H sup c u).2.2).2.2).2.2 h3, PMF.pure_bind]
  simp only [givesH, stepsOn, List.getD_cons_succ, List.getD_cons_zero]
  split
  · rfl
  · rw [distH_map, distH_signature, PMF.pure_map]
theorem gives_iff (sup : ℕ → Fq) (u : ℕ) (A : Arith.Mat) (t d : Vec 6 Fq) (s1 : Vec 5 Fq) (r : Ready Fq) (m mu : Bytes)
    (f : Forgery) : let v := (stepsOn H sup 4 (finish A t s1 r mu, u)).1
    PrH H ((fun l => decide (f ∈ l)) <$> gives A t d m mu (finish A t s1 r mu)) = 1 ↔
      v.getD 3 [] ≠ [] ∧ f = sigH H A t d m mu (v.getD 0 []) (v.getD 1 []) (v.getD 3 []) := by
  intro v
  rw [PrH_map_eq_one (distH_gives (still_finish A t s1 r mu) sup u A t d m mu), decide_eq_true_eq, mem_givesH]

def EndsD (d : List Fq) (c : Attempt) : Prop := ∀ rd, Arith.Leaf c (some rd) → (fun i : Fin (6 * 256) => d.getD i 0) = rd.d
def DAt : Attempt → ℕ → Prop
  | .ret a, _ => a = none
  | .coin _ k, n => ∀ i, DAt (k i) n
  | .ask (.fresh _) k, n => ∀ v, DAt (k v) n
  | .ask (.hash _) k, n => ∀ o, DAt (k o) n
  | .ask (.reveal _ v) k, 0 => EndsD (List.ofFn v) (k v)
  | .ask (.reveal _ v) k, n + 1 => DAt (k v) n
  | .ask (.multiply ..) _, 0 => False
  | .ask (.multiply ..) k, n + 1 => ∀ v, DAt (k v) n
theorem dAt_fresh {m n : ℕ} {f : (Fin m → Fq) → Attempt} (h : ∀ v, DAt (f v) n) : DAt (fresh m >>= f) n := h
theorem dAt_multiply {m n : ℕ} {x y l : Fin m → Fq} {f : (Fin m → Fq) → Attempt} (h : ∀ v, DAt (f v) n) :
    DAt (multiply x y l >>= f) (n + 1) := h
theorem dAt_reveal {m : ℕ} {v : Fin m → Fq} {f : (Fin m → Fq) → Attempt} (h : EndsD (List.ofFn v) (f v)) :
    DAt (reveal v >>= f) 0 := h
theorem dAt_none {n : ℕ} : DAt (pure none) n := rfl
theorem endsD_ready {β : Type} (d : Vec 6 Fq) (c : Arith.Circ Fq β) (g : β → Ready Fq) (hg : ∀ e, (g e).d = d) :
    EndsD (List.ofFn d) (c >>= fun e => pure (some (g e))) := fun rd h => by
  obtain ⟨e, -, h⟩ := leaf_bind.1 h
  obtain rfl := Option.some.inj (leaf_pure.1 h)
  rw [hg]
  exact getD_ofFn d
attribute [local irreducible] DAt EndsD passing rounding in
theorem dAt_prepare (A : Arith.Mat) : DAt (prepare A) 3 := by
  unfold prepare
  generalize @passing = pass
  revert pass
  as_aux_lemma =>
    refine fun pass => dAt_fresh fun a => dAt_fresh fun t => dAt_fresh fun l => dAt_multiply fun one => ?_
    dsimp only
    split
    swap
    · exact dAt_none
    refine dAt_fresh fun _ => dAt_fresh fun _ => dAt_multiply fun two => ?_
    split
    swap
    · exact dAt_none
    refine dAt_multiply fun test => ?_
    split
    swap
    · exact dAt_none
    exact dAt_reveal (endsD_ready _ _ _ fun _ => rfl)
theorem leaf_next {c : Arith.Circ Fq α} : ∀ {r}, Arith.Leaf (next Coin.call c) r → ∀ {a}, Arith.Leaf r.2 a → Arith.Leaf c a := by
  induction c with
  | ret b => intro r h a ha; rw [leaf_pure.1 h] at ha; exact ha
  | coin n k ih => intro r h a ha; obtain ⟨i, h⟩ := Base.leaf_coin.1 h; exact .coin i (ih i h ha)
  | ask x k ih =>
    intro r h a ha
    cases x with
    | fresh n => obtain ⟨v, -, h⟩ := leaf_bind.1 h; exact .ask v (ih v h ha)
    | hash y => obtain ⟨o, -, h⟩ := leaf_bind.1 h; exact .ask o (ih o h ha)
    | reveal n v => rw [leaf_pure.1 h] at ha; exact .ask _ ha
    | multiply n x y l => rw [leaf_pure.1 h] at ha; exact .ask _ ha
theorem dAt_next {c : Attempt} : ∀ {n r}, DAt c n → Arith.Leaf (next Coin.call c) r →
    (n = 0 → EndsD r.1 r.2) ∧ ∀ j, n = j + 1 → DAt r.2 j := by
  induction c with
  | ret b =>
    intro n r hd h
    obtain rfl : b = none := hd
    rw [leaf_pure.1 h]
    exact ⟨fun _ rd h => (nomatch leaf_pure.1 h), fun _ _ => rfl⟩
  | coin m k ih => intro n r hd h; obtain ⟨i, h⟩ := Base.leaf_coin.1 h; exact ih i (hd i) h
  | ask x k ih =>
    intro n r hd h
    cases x with
    | fresh m => obtain ⟨v, -, h⟩ := leaf_bind.1 h; exact ih v (hd v) h
    | hash y => obtain ⟨o, -, h⟩ := leaf_bind.1 h; exact ih o (hd o) h
    | reveal m v =>
      rw [leaf_pure.1 h]
      exact ⟨fun e => by subst e; exact hd, fun j e => by subst e; exact hd⟩
    | multiply m x y l =>
      rw [leaf_pure.1 h]
      exact ⟨fun e => by subst e; exact hd.elim, fun j e => by subst e; exact hd _⟩
inductive Walk : Attempt → List (List Fq) → Attempt → Prop
  | nil (c) : Walk c [] c
  | cons {c v c' vs c''} : Arith.Leaf (next Coin.call c) (v, c') → Walk c' vs c'' → Walk c (v :: vs) c''
theorem Walk.ends {c vs c'} (h : Walk c vs c') {d} (hd : EndsD d c) : EndsD d c' := by
  induction h with
  | nil c => exact hd
  | cons h _ ih => exact ih fun rd l => hd rd (leaf_next h l)
theorem Walk.dAt {c vs c'} (h : Walk c vs c') : ∀ {n}, DAt c n → n < vs.length → EndsD (vs.getD n []) c' := by
  induction h with
  | nil c => exact fun _ h => nomatch h
  | cons h w ih =>
    intro n hd hn
    cases n with
    | zero => exact w.ends ((dAt_next hd h).1 rfl)
    | succ j => exact ih ((dAt_next hd h).2 j rfl) (by simpa using hn)
theorem leaf_nextOn (sup : ℕ → Fq) (c : Arith.Circ Fq α) : ∀ u,
    Arith.Leaf (next Coin.call c) ((nextOn H sup c u).1, (nextOn H sup c u).2.1) := by
  induction c with
  | ret a => exact fun _ => .ret _
  | coin n k ih => exact fun u => .coin 0 (ih 0 u)
  | ask x k ih =>
    intro u
    cases x with
    | fresh n => exact leaf_bind.2 ⟨_, Link.leaf_unif _, ih _ _⟩
    | hash y => exact .ask (H y) (ih _ u)
    | reveal n v => exact .ret _
    | multiply n x y l => exact .ret _
theorem walk_stepsOn (sup : ℕ → Fq) : ∀ (n : ℕ) (g : Attempt × ℕ), Walk g.1 (stepsOn H sup n g).1 (stepsOn H sup n g).2.1
  | 0, _ => .nil _
  | n + 1, g => .cons (leaf_nextOn sup g.1 g.2) (walk_stepsOn sup n _)
theorem length_stepsOn (sup : ℕ → Fq) : ∀ (n : ℕ) (g : Attempt × ℕ), (stepsOn H sup n g).1.length = n
  | 0, _ => rfl
  | n + 1, _ => congrArg (· + 1) (length_stepsOn sup n _)
attribute [local irreducible] stepsOn prepare in
theorem pre_d {k : Key} {sup : ℕ → Fq} {rd} (h : (preOf H k sup).2.1 = .ret (some rd)) :
    (fun c : Fin (6 * 256) => ((preOf H k sup).1.getD 3 []).getD c 0) = rd.d := by
  unfold preOf at h ⊢
  exact (walk_stepsOn (H := H) sup 28 (prepare k.A, 0)).dAt (dAt_prepare k.A) (by rw [length_stepsOn]; omega) rd
    (h ▸ .ret _)

theorem noted_fst (q : Game.Sim α) : ∀ l, Prod.fst <$> q.serve noted l = q := by
  induction q with
  | ret a => exact fun _ => rfl
  | coin n k ih => exact fun l => congrArg (Prog.coin n) (funext fun i => ih i l)
  | ask x k ih => intro l; cases x <;> exact congrArg (Coin.Prog.ask _) (funext fun r => ih r _)
theorem calls_of_map {Q : Type} {R : Q → Type} {c : Q → Bool} (f : α → β) (q : Coin.Prog Q R α) : ∀ n, (f <$> q).Calls c n → q.Calls c n := by
  induction q with
  | ret a => exact fun _ _ => trivial
  | coin m k ih => exact fun n h i => ih i n (h i)
  | ask x k ih => exact fun n h => ⟨h.1, fun r => ih r _ (h.2 r)⟩
theorem noted_calls {c : Ask → Bool} {q : Game.Sim α} {n : ℕ} (h : q.Calls c n) (l : Log) : (q.serve noted l).Calls c n :=
  calls_of_map Prod.fst _ n ((noted_fst q l).symm ▸ h)
variable [Fintype L] (p : Game.Setup L) (H) (S : Game.Inputs L) (𝒜 : Adv L) (u : Public)
def core : Game.Sim (Forgery × Rec L) := do
  let τ := inField sidOf (table S.1.1 (← Coin.unif (S.1.1 → V L))); let τ' := inField sidOf (table S.1.1 (← Coin.unif (S.1.1 → V L)))
  let υ := inField (·.s) (table S.1.2.1 (← Coin.unif (S.1.2.1 → V L))); let ς := bytes S.1.2.2 (← Coin.unif (S.1.2.2 → Fin (2 ^ 256)))
  let π := table S.2 (← Coin.unif (S.2 → V L))
  (𝒜 u).serve (p.answer u H τ τ' υ ς π) ⟨.init, fun _ => [], fun _ => [], fun _ _ => none, 0, 0, 0, 0, []⟩
theorem sim_core : p.sim H S 𝒜 u = Prod.fst <$> core H p S 𝒜 u := by
  simp only [Setup.sim, core, map_bind]
theorem serve_unif {Q Q' σ γ : Type} {R : Q → Type} {R' : Q' → Type} [Fintype β] [Nonempty β]
    (h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)) (f : β → Coin.Prog Q R γ) (s : σ) :
    (Coin.unif β >>= f).serve h s = Coin.unif β >>= fun b => (f b).serve h s := by unfold Coin.unif; rfl
theorem marker_core : marker p H S 𝒜 u = (fun r => mark p u H r.1.2 r.2 r.1.1) <$> (core H p S 𝒜 u).serve noted [] := by
  simp only [marker, core, serve_unif, map_bind]
theorem marker_calls {c : Ask → Bool} {n : ℕ} (h : (p.sim H S 𝒜 u).Calls c n) : (marker p H S 𝒜 u).Calls c n := by
  rw [marker_core]
  exact calls_map _ (noted_calls (calls_of_map Prod.fst _ n (sim_core H p S 𝒜 u ▸ h)) [])
theorem marker_commits : (marker p H S 𝒜 u).Calls (· matches .commit ..) p.NC :=
  marker_calls H p S 𝒜 u (Calls.mono (free (cm := 0) (cc := 1) (co := 0) p H S 𝒜 _ (by constructor <;> simp) u) (by simp))
end Gyre.Async.Strong
