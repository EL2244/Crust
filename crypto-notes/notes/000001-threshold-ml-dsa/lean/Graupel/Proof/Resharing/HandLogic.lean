import Graupel.Proof.Resharing.BookStep
import Graupel.Proof.Resharing.KeyVault
import Graupel.Proof.Resharing.TopRel
open Common.Hop Graupel.Proof Graupel.Reshare.Runs
/-! # Graupel across resharing: rules for the simulation of steps that do not sign -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (beside avg_under host_on val_call)
open Graupel.Proof.Whole (code number under)
open Graupel.Reshare.Out (hashed drawn Hid)
open Graupel.Reshare.Runs
open Graupel.Mirror (Outside Under)
open scoped ENNReal
open Graupel.Reshare.Keys
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {α α' β β' : Type}

/-! ## Code that reads no stream of a live run and no value for signing -/
def quiet (f : Flags L) : Ask E L kem.CT → Prop | .key (.sign ..) => False | .key (.point _ _ _ d _) => d ∉ f.lives | _ => True
def Plain (f : Flags L) : Steps E L kem.CT α → Prop
  | .ret _ => True | .draw _ k => ∀ y, Plain f (k y) | .ask x k => quiet f x ∧ ∀ y, Plain f (k y)
variable {φ : Flags L}
theorem Plain.bind {p : Steps E L kem.CT α} {f : α → Steps E L kem.CT β} (h : Plain φ p) (h' : ∀ y, Plain φ (f y)) : Plain φ (p >>= f) := by
  induction p with
  | ret y => exact h' y
  | draw _ _ ih => exact fun y => ih y (h y)
  | ask _ _ ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem Plain.map {p : Steps E L kem.CT α} {f : α → β} (h : Plain φ p) : Plain φ (f <$> p) := h.bind fun _ => trivial
theorem plain_call {x : Ask E L kem.CT} (h : quiet φ x) : Plain φ (call x : Steps E L kem.CT _) := ⟨h, fun _ => trivial⟩
theorem plain_each {n : ℕ} {f : Fin n → Steps E L kem.CT α} (h : ∀ k, Plain φ (f k)) : Plain φ (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun k => h k.succ).bind fun _ => trivial
theorem plain_whenever {n : ℕ} {p : Fin n → Prop} {f : Fin n → Steps E L kem.CT α} (h : ∀ k, Plain φ (f k)) : Plain φ (whenever p f) :=
  plain_each fun k => by split_ifs; exacts [(h k).map, trivial]
theorem plain_tags {r o Q rid name view} : Plain φ (Role.tags (E := E) (L := L) (CT := kem.CT) r o Q rid name view) :=
  plain_whenever fun _ => plain_call trivial
theorem plain_heard {r o Q rid name view t} : Plain φ (Role.heard (E := E) (L := L) (CT := kem.CT) r o Q rid name view t) :=
  Plain.map (plain_whenever fun _ => plain_call trivial)
theorem grown_hashed (l : Trace E L) (x) : Runs.Grown l (hashed l x) := by
  cases x; exacts [⟨List.subset_cons_self .., List.suffix_refl _⟩, ⟨List.Subset.refl _, List.suffix_cons ..⟩]
theorem grown_drawn (l : Trace E L) (x : KeyCall L kem.CT) (y) : Runs.Grown l (Out.drawn l x y) := by
  unfold Out.drawn; split; exacts [⟨List.Subset.refl _, List.suffix_cons ..⟩, .refl _]
theorem steered_point {Z : Type} {V : Z → Type} (read : (c : Spot L kem.CT) → Prog Z V c.Ans) (s n o d a b p) :
    steered φ s read n o (.point d a b p) = read (if d ∈ φ.lives then .inr o else .inl (ownCell o), .point d a b p) := rfl
def apart (f : Flags L) : PrfIn kem.CT → Prop | .base _ => False | .point d .. => d ∉ f.lives | _ => True
theorem vault_congr {Z : Type} {V : Z → Type} {m m' : Means L kem V} (a : m.ek = m'.ek) (b : m.enc = m'.enc) (c : m.dec = m'.dec)
    (u : ∀ n o y, apart φ y → m.use n o y = m'.use n o y) {s x v} (h : quiet (E := E) φ (.key x)) :
    vault F C 6 true m (s, x) v = vault F C 6 true m' (s, x) v := by
  have same (key o y) (h : apart φ y) : ev F m.use key o y = ev F m'.use key o y := by
    cases key; exacts [rfl, u _ _ _ h]
  cases x with
  | sign => exact h.elim
  | point => rw [vault_point, vault_point, same _ _ _ (by exact h)]
  | draw => rw [vault_draw, vault_draw, same _ _ _ (by trivial)]
  | tag => rw [vault_tag, vault_tag, same _ _ _ (by trivial)]
  | test => rw [vault_test, vault_test, same _ _ _ (by trivial)]
  | send => rw [vault_send, vault_send, same _ _ _ (by trivial), a, b]
  | link =>
    rw [vault_link, vault_link]
    unfold linkKey halves half
    simp only [fun key a b t x y => same key none (.pair a b t x y) trivial, c]
  | keep =>
    rw [vault_keep, vault_keep]
    unfold keepKey
    simp only [fun key a b => same key none (.coinKey a b) trivial, fun key a b t => same key none (.stored a b t) trivial]

namespace Tables
variable {g : Tables F C} {κ : Up.Keys engine} {k : Setting L kem} {s : Seat L} {l : Trace E L} {v : Vault L kem.CT}
  {d : Deep E C} {w : Under E (L.t 0) (L.n 0) (bad C 0)}
/-- Both games answer a call that is quiet in one way. -/
theorem key_same {x : KeyCall L kem.CT} (h : quiet (E := E) k.2 (.key x)) (v) : g.leftKey κ k s x v = g.rightKey k s x v := by
  let ρ (t : (c : Spot L kem.CT) → c.Ans) (c : Spot L kem.CT) : Prog Empty Nothing c.Ans := pure (t c)
  have fix {γ : Type} (t) (p : Prog _ Spot.Ans γ) : fixed t p = fixed (fun e => e.elim) (p.via (ρ t)) := by
    induction p with
    | ret a => rfl
    | draw q f ih => exact congrArg q.bind (funext ih)
    | ask z f ih => exact ih _
  unfold leftKey rightKey
  rw [fix, fix, vault_via, vault_via]
  refine congrArg _ (vault_congr (by rfl) (by rfl) (by rfl) (fun n o y u => ?_) h)
  dsimp only [Means.via, means]
  rw [if_neg (by cases y <;> first | exact u.elim | simp)]
  cases y
  case base => exact u.elim
  case point => rw [steered_point, if_neg u]; rfl
  all_goals rfl
theorem left_grows (x : Ask E L kem.CT) (u) : ∀ r ∈ (g.leftAsk κ k s x u).support, Runs.Grown u.1 r.2.1 := by
  intro r m
  cases x with
  | oracle => cases (PMF.mem_support_pure_iff ..).1 m; exact .refl _
  | hash => cases (PMF.mem_support_pure_iff ..).1 m; exact grown_hashed ..
  | key => obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact grown_drawn ..
theorem dead_val {X : α → Trace E L × Vault L kem.CT → ℝ≥0∞} (lost : ∀ x l' v', ¬ Both F l' → X x (l', v') = 0)
    (a : Steps E L kem.CT α) (dead : ¬ Both F l) : Hop.val (g.leftAsk κ k s) X a (l, v) = 0 :=
  Up.val_lost (fun u => ¬ Both F u.1) (fun x u b r m c => b ((left_grows x u r m).both c)) (fun x u => lost x u.1 u.2) a _ dead
theorem paths_val (hs : s ∉ C) {Q} (X : α → Trace E L × Vault L kem.CT → ℝ≥0∞) (a : Steps E L kem.CT α) : ∀ l v, Hid C v →
    Paths F C s a ⟨l, v, []⟩ Q → Hop.val (g.leftAsk κ k s) X a (l, v) ≤
      Hop.val (g.leftAsk κ k s) (fun x u => if Q x ⟨u.1, u.2, []⟩ ∧ Hid C u.2 then X x u else 0) a (l, v) := by
  induction a with
  | ret x => intro l v h q; rw [val_ret, val_ret, if_pos ⟨q, h⟩]
  | draw q f ih => intro l v h u; rw [val_draw, val_draw]; exact avg_le_avg fun b m => ih b l v h (u b m)
  | ask x f ih =>
    intro l v h u
    rw [val_ask, val_ask]
    refine avg_le_avg fun r m => ?_
    cases x with
    | oracle => cases (PMF.mem_support_pure_iff ..).1 m; exact ih _ l v h (u _ _ rfl)
    | hash => cases (PMF.mem_support_pure_iff ..).1 m; exact ih _ _ v h (u _ _ ⟨rfl, rfl⟩)
    | key x =>
      obtain ⟨y, n, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      have a := Graupel.Out.leaves_fixed _ (Out.hid_vault F (level := 6) (by decide) true (means k.1 (steered k.2 s call)) (s, x) h) y n
      exact ih _ _ _ a (u _ _ ⟨rfl, Graupel.Out.leaves_fixed _ (acts_vault _ hs h x) y n, nofun⟩)
variable {a : Steps E L kem.CT α} {b : Mixed (E := E) L kem C β} {P P₀ : α → Trace E L → Vault L kem.CT → β → Deep E C → Prop}
  {P' : α' → Trace E L → Vault L kem.CT → β' → Deep E C → Prop}
theorem Sim.pure {x y} (h : P x l v y d) : g.Sim κ k s (Pure.pure x) (Pure.pure y) l v d w P := fun _ _ _ e => by
  rw [val_pure, val_pure]; exact e _ _ _ _ _ h
theorem Sim.bind {f : α → Steps E L kem.CT α'} {f' : β → Mixed (E := E) L kem C β'} (h : g.Sim κ k s a b l v d w P)
    (h' : ∀ x l' v' y d', P x l' v' y d' → g.Sim κ k s (f x) (f' y) l' v' d' w P') : g.Sim κ k s (a >>= f) (b >>= f') l v d w P' :=
  fun X Y z e => by
    rw [val_bind, val_bind]
    exact h _ _ (fun x _ _ n => dead_val z _ n) fun x l' v' y d' u => h' x l' v' y d' u X Y z e
theorem Sim.map {f : α → α'} {f' : β → β'} (h : g.Sim κ k s a b l v d w P)
    (h' : ∀ x l' v' y d', P x l' v' y d' → P' (f x) l' v' (f' y) d') : g.Sim κ k s (f <$> a) (f' <$> b) l v d w P' :=
  h.bind fun x l' v' y d' u => .pure (h' x l' v' y d' u)
theorem Sim.mono (h : g.Sim κ k s a b l v d w P) (h' : ∀ x l' v' y d', Both F l' → P x l' v' y d' → P₀ x l' v' y d') :
    g.Sim κ k s a b l v d w P₀ := fun X Y z e => h X Y z fun x l' v' y d' u => by
  by_cases c : Both F l'
  exacts [e _ _ _ _ _ (h' _ _ _ _ _ c u), (z _ _ _ c).trans_le zero_le]
theorem Sim.assume (h : Both F l → g.Sim κ k s a b l v d w P) : g.Sim κ k s a b l v d w P := fun X Y z e => by
  by_cases c : Both F l
  exacts [h c X Y z e, (dead_val z _ c).trans_le zero_le]
theorem Sim.paths (hs : s ∉ C) (hid : Hid C v) {Q} (q : Paths F C s a ⟨l, v, []⟩ Q) (h : g.Sim κ k s a b l v d w P) :
    g.Sim κ k s a b l v d w fun x l' v' y d' => P x l' v' y d' ∧ Q x ⟨l', v', []⟩ ∧ Hid C v' := fun X Y z e =>
  (paths_val hs X a l v hid q).trans (h _ Y (fun x l' v' n => by rw [z x l' v' n, ite_self]) fun x l' v' y d' u => by
    split_ifs with m
    exacts [e _ _ _ _ _ ⟨u, m⟩, zero_le])
/-- Plain code runs in the same way in both games. -/
theorem Sim.same (h : Plain k.2 a) : g.Sim κ k s a (own a) l v d w fun x _ _ y d' => y = x ∧ d' = d := fun X Y _ e => by
  induction a generalizing l v with
  | ret x => rw [val_ret]; exact (e _ _ _ _ _ ⟨rfl, rfl⟩).trans_eq (val_pure ..).symm
  | draw q f ih => rw [val_draw]; exact (avg_le_avg fun y _ => ih y (h y)).trans_eq (val_draw ..).symm
  | ask x f ih =>
    refine (val_ask ..).trans_le (le_of_le_of_eq ?_ (val_ask ..).symm)
    cases x with
    | oracle => refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm); exact ih _ (h.2 _)
    | hash => refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm); exact ih _ (h.2 _)
    | key x =>
      refine (Hyb.avg_map ..).trans_le (le_of_le_of_eq ?_ (Hyb.avg_map ..).symm)
      rw [key_same h.1]
      exact avg_le_avg fun y _ => ih _ (h.2 _)
/-- The keys that an honest machine stores are hidden, so they do not depend on the share. -/
theorem Sim.keep (hs : s ∉ C) {r rid h x y N} : g.Sim κ k s (keys (.keep r rid h x N)) (own (keys (.keep r rid h y N))) l v d w
    fun a _ _ b d' => b = a ∧ d' = d := fun X Y z e => by
  refine le_of_eq_of_le ?_ (Sim.same (l := l) (a := keys (.keep r rid h y N)) (plain_call trivial) X Y z e)
  have eq {m : Means L kem (Spot.Ans (L := L) (CT := kem.CT))} : keepKey F C 6 m (v.ring s) s r rid h x N =
      keepKey F C 6 m (v.ring s) s r rid h y N := funext fun j => by
    unfold keepKey; rw [if_pos (And.intro (by decide) hs), if_pos (And.intro (by decide) hs)]
  have key : g.leftKey κ k s (.keep r rid h x N) v = g.leftKey κ k s (.keep r rid h y N) v := by
    unfold leftKey; rw [vault_keep, vault_keep, eq]
  have one (x) : Hop.val (g.leftAsk κ k s) X (keys (.keep r rid h x N)) (l, v) =
      avg (g.leftKey κ k s (.keep r rid h x N) v) fun a => X a.1 (l, a.2) :=
    (val_call (g.leftAsk κ k s) (Ask.key (.keep r rid h x N)) ..).trans (Hyb.avg_map ..)
  rw [one, one, key]
/-- The left side computes a value alone. -/
theorem Sim.left {x} {f : α → Steps E L kem.CT α'} {b : Mixed (E := E) L kem C β'}
    (y : ∀ X, Hop.val (g.leftAsk κ k s) X a (l, v) = X x (l, v)) (h : g.Sim κ k s (f x) b l v d w P') :
    g.Sim κ k s (a >>= f) b l v d w P' := fun X Y z e => ((val_bind ..).trans (y _)).trans_le (h X Y z e)
/-- The right side makes a call that has one answer. -/
theorem Sim.right {y d'} {f : β → Mixed (E := E) L kem C β'} {a : Steps E L kem.CT α'}
    (u : ∀ Y, Hop.val (g.rightAsk κ k s) Y b (v, g.up κ d w) = Y y (v, g.up κ d' w)) (h : g.Sim κ k s a (f y) l v d' w P') :
    g.Sim κ k s a (b >>= f) l v d w P' := fun X Y z e => (h X Y z e).trans_eq ((val_bind ..).trans (u _)).symm

/-! ## Values of the ideal game -/
theorem left_blinds (hs : s ∉ C) (hid : Hid C v) (me fresh view X) :
    Hop.val (g.leftAsk κ k s) X (keys (.draw me fresh .blinds view)) (l, v) = avg (unif _) fun b => X b (l, v) := by
  refine (val_call (g.leftAsk κ k s) (Ask.key _) ..).trans ((Hyb.avg_map ..).trans ?_)
  obtain ⟨n, e⟩ := hid.coin hs me
  rw [leftKey, vault_draw, coinOf, e, fixed_map]
  exact (Hyb.avg_map ..).trans (congrArg (avg · _) (PMF.bind_pure _))
variable (g κ s v) in
/-- The stream of the run r with the participant j. -/
def flow (r : ℕ) (me j : Number) (rid : Digest) (pad : Bool) : Point := ((v.ring s).made r j).elim
  (F.prf · (.point rid (min me j) (max me j) pad)) fun _ => g.cells κ (.inr (.inr none, .point rid (min me j) (max me j) pad))
theorem left_points {n : ℕ} {p : Fin n → Prop} {r me rid} {f : Fin n → Number} {pad : Fin n → Bool} (live : rid ∈ k.2.lives) (X) :
    Hop.val (g.leftAsk κ k s) X (whenever p fun i => keys (.point r me (f i) rid (pad i))) (l, v) =
      X (fun i => if p i then some (g.flow κ s v r me (f i) rid (pad i)) else none) (l, v) := by
  have one (i) (X) : Hop.val (g.leftAsk κ k s) X (keys (.point r me (f i) rid (pad i))) (l, v) =
      X (g.flow κ s v r me (f i) rid (pad i)) (l, v) := by
    refine (val_call (g.leftAsk κ k s) (Ask.key _) ..).trans ((Hyb.avg_map ..).trans ?_)
    rw [leftKey, vault_point, fixed_map, flow]
    cases (v.ring s).made r (f i)
    · exact (Hyb.avg_map ..).trans (avg_pure ..)
    · refine (Hyb.avg_map ..).trans ?_
      show avg (fixed _ (steered k.2 s call _ none _)) _ = _
      rw [steered_point, if_pos live]
      exact avg_pure ..
  refine Up.val_yields (Sign.Yields.each fun i => ?_)
  split_ifs
  · exact fun _ => (val_bind ..).trans ((val_map ..).trans (one i _))
  · exact .pure _
end Tables
theorem blinds_law : (unif (Fin 40 → BlindBytes)).map (fun b l => (blind (b l) : ZQ)) = Two.Up.Held.blind := by
  have one := Text.sums_law (β := Fin 16 → Fin 256) (n := 27) tableScan (NoiseDraw.weights .blind)
    (by simp [NoiseDraw.weights, chainWeights])
  rw [Two.Up.Held.blind, show NoiseDraw.noise .blind = _ from
    (congrArg (weightedSum · _) Text.draw_scan).trans one.symm, PMF.map_comp,
    Lock.each_pmf_map (fun _ => unif (Fin 27 → Fin 16 → Fin 256)) fun _ => _, ← Text.unif_pi]
  rfl
set_option maxRecDepth 20000 in
theorem weights_at {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Two.Up.Held.Rosters S) (T ws x l) :
    (R.weights T ws).at x l = ∑ z, ∑ k, (Two.Up.Held.third (ws l) z k : ZQ) * S.coef ((R.zero T z).1 + (R.zero T z).2 * x) k := by
  have any {n : ℕ} (u y : Fin n → ZQ) : Fintype.linearCombination ZQ u y = ∑ k, u k * y k := by
    simp only [Fintype.linearCombination_apply, smul_eq_mul, mul_comm]
  have one (ρ : Vec 60 ℤ) (a : S.R) : Up.Held.weigh S ρ a = ∑ k, (ρ k : ZQ) * S.coef a k := by
    rw [Up.Held.weigh, LinearMap.comp_apply, any, LinearEquiv.coe_coe]
  show (∑ z, Up.Held.weigh S (Two.Up.Held.third (ws l) z) (R.zero T z).1) + (∑ z, Up.Held.weigh S
    (Two.Up.Held.third (ws l) z) ∘ₗ LinearMap.mulLeft ZQ (R.zero T z).2) x = _
  rw [LinearMap.sum_apply, ← sum_add_distrib]
  exact congrArg (Finset.sum univ) (funext fun z => by rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← map_add, one])
theorem listOf_eq (T : Up.Table engine) (ws : Weights) (p : Point) :
    ((rosters E C).weights T ws).at p.1 + p.2 = listOf (.above T) ws p :=
  funext fun l => by
    refine (Pi.add_apply ..).trans ((add_comm ..).trans (congrArg (p.2 l + ·) ((weights_at (rosters E C) T ws p.1 l).trans ?_)))
    exact congrArg (Finset.sum univ) (funext fun z => congrArg (Finset.sum univ) (funext fun k => rfl))
end Graupel.Reshare.Mirror
