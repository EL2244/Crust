import Refine.NilasRoot.Proof.Game.Win
/-! # From the moves and the win to the bound -/
noncomputable section
namespace Refine.NilasRoot.Code
open Common Rust nilas Classical MeasureTheory
open Refine.Nilas Refine.Nilas.Code
open _root_.NilasRoot (Root Vouched sharedH place accepted Certified Forged onRoot onLeaf toLeaf toRoot asNilas)

variable {Y : Setting} {Z₀ : _root_.NilasRoot.Oracles} {root : Root (sharedH.sum Z₀)} {n : ℕ} {C : Calls Y}
  (F : Face Y root) (W : Tester C.toOutside) (t : Tables Y Z₀)
variable {F} in
/-- The composition's game as one program. -/
def played (D : (join F n).game.Adversary (_root_.NilasRoot.Output (join F n) × Vouched Y.I)) :
    (join F n).all.Code Prop := (join F n).game.first >>= fun y => (D y.1).serve (join F n).game.answer y.2 >>=
      fun r => accepted (fun o s => ¬ Certified o s ∨ Forged r.1.2 o s) r.1.1 r.2
theorem fixed_first : Common.fixed (t.model F n) (join F n).game.first = (Common.fixed t.rooted root.first).bind fun r =>
    (unif (Rho × Mat)).bind fun a => (each n fun _ => coinLaw).map fun cs =>
      let keys := List.ofFn fun i => keyFrom C t.nilas (cs i)
      ((r.1, a, keys.map (·.1)), ⟨(r.1, a, keys.map (·.1)), []⟩, r.2, (a, keys), ⟨keys, [], fun _ => none, 0, []⟩) := by
  have keys := (fixed_each t.nilas fun _ : Fin n => Nilas.onH Y.P Y.I Y.K.enrol).trans
    ((congrArg (each n) (funext fun _ => fixed_enrol C t.nilas)).trans (each_map' ..))
  refine (fixed_bind ..).trans ?_
  rw [fixed_onRoot]
  refine congrArg _ (funext fun r => (fixed_bind ..).trans ((congrArg (PMF.bind · _) (fixed_onLeaf t _)).trans ?_))
  refine (PMF.bind_bind ..).trans (congrArg _ (funext fun a => ?_))
  refine (congrArg (PMF.bind · _) ((fixed_bind ..).trans (congrArg (PMF.bind · _) keys))).trans ?_
  rw [PMF.bind_bind, PMF.bind_map]
  exact congrArg _ (funext fun cs => PMF.pure_bind ..)

theorem game_le (H : Claim) (HR : Refine.Nilas.Claim) (ok : Y.Ok) (nd : ∀ k m σ, NoDraw (Y.K.verify k m σ))
    (A : Adversary F) : Common.fixed t (game F C.toOutside t n A) True ≤
      Common.fixed (t.model F n) (played (toJoin F W C.mat A)) True + n / 2 ^ 256 := by
  rw [← mean_ind_true, ← mean_ind_true]
  have fb : ∀ {α β : Type} (p : Both Y Z₀ α) (f : α → Both Y Z₀ β),
    Common.fixed t (p >>= f) = (Common.fixed t p).bind fun x => Common.fixed t (f x) := fun p f => fixed_bind t p f
  have drawn : Common.fixed t (sample (unif (Rho × Mat)) : Both Y Z₀ _) = unif (Rho × Mat) := PMF.bind_pure _
  have coins : Common.fixed t (do let seed ← sample (unif Coins); let lasting ← sample (unif Dig); pure (seed, lasting) :
    Both Y Z₀ _) = coinLaw := rfl
  rw [game, fb, fixed_ofRoot, played, show ∀ f, Common.fixed (t.model F n) ((join F n).game.first >>= f) = _ from
    fun f : _ → (join F n).all.Code Prop => (fixed_bind ..).trans (congrArg (PMF.bind · _) (fixed_first (C := C) F t)),
    PMF.bind_bind, mean_bind, mean_bind, ← mean_const (Common.fixed t.rooted root.first) (n / 2 ^ 256), ← mean_add]
  refine mean_mono _ fun r _ => ?_
  have bad : mean (unif (Rho × Mat)) (fun a => mean (each n fun _ => coinLaw)
      fun cs => ind (∃ i, rhoOf C t.nilas (cs i).1 = a.1)) ≤ n / 2 ^ 256 := by
    rw [mean_comm]; exact (mean_mono _ fun cs _ => seed_met _).trans_eq (mean_const _ _)
  rw [fb, drawn, PMF.bind_bind, mean_bind, mean_bind]
  refine le_trans ?_ (add_le_add_right bad _)
  rw [← mean_add]
  refine mean_mono _ fun a _ => ?_
  rw [fb, fixed_each, coins, PMF.bind_map, mean_bind, mean_bind, ← mean_add]
  refine mean_mono _ fun cs _ => ?_
  by_cases hb : ∃ i, rhoOf C t.nilas (cs i).1 = a.1
  · rw [eq_true hb, ind_true]
    exact (mean_le_one _ fun _ => ind_le_one _).trans le_add_self
  refine le_trans ?_ le_self_add
  obtain ⟨ps, e, k, good⟩ := enrol_all C t.nilas a HR (List.ofFn cs) fun c hc e => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    exact hb ⟨i, e⟩
  have k' : List.ofFn (fun i => keyFrom C t.nilas (cs i)) = keysOf ps := by rw [k, List.map_ofFn]; rfl
  have pk : (keysOf ps).map (·.1) = ps.map Party.key := List.map_map
  simp only [e, Function.comp, k', pk]
  have c := coupled_run (J := fun s (u : Notes × Tab × (join F n).game.σ) => Related F W t a ps u.2.1 s u.1 u.2.2)
    (follows_table (n := n) F W t a ps H HR ok nd good r.1) (A (r.1, a, ps.map Party.key))
    ⟨⟨ps, [], fun _ => none, 0, [], false, []⟩, r.2, []⟩ (⟨[], fun _ => none, 0, []⟩, fun _ => none,
      ⟨(r.1, a, ps.map Party.key), []⟩, r.2, (a, keysOf ps), ⟨keysOf ps, [], fun _ => none, 0, []⟩) ⟨rel_start ps, rfl, rfl, .nil⟩
  rw [← fixed_serve'] at c
  refine le_of_eq_of_le (congrArg (mean · ind) (fb ..)) (le_of_le_of_eq ?_ (congrArg (mean · ind)
    ((fixed_bind ..).trans (congrArg (PMF.bind · _) (under_map t _ _ _)))).symm)
  rw [PMF.bind_map, mean_bind, mean_bind]
  dsimp only [Function.comp]
  have d := deferred F W t ok (r.1, a, ps.map Party.key) (fun o m => mean (Common.fixed (t.model F n) (accepted (fun o' s =>
    ¬ Certified o' s ∨ Forged (o.read (n := n) F W (C.mat a) a).2 o' s) (o.read (n := n) F W (C.mat a) a).1 m)) ind)
    (fun _ _ => mean_le_one _ fun _ => ind_le_one _) (A (r.1, a, ps.map Party.key)) ⟨[], fun _ => none, 0, []⟩
    (⟨(r.1, a, ps.map Party.key), []⟩, r.2, (a, keysOf ps), ⟨keysOf ps, [], fun _ => none, 0, []⟩)
  beta_reduce at d
  refine le_trans ?_ d
  refine (c _ (fun v => mean (Common.fixed (t.model F n) (accepted (fun o' s => ¬ Certified o' s ∨
    Forged (v.1.read (n := n) F W (C.mat a) a).2 o' s) (v.1.read (n := n) F W (C.mat a) a).1 v.2.2.2)) ind)
    (fun u => mean_le_one _ fun _ => ind_le_one _) fun u v h => ?_).trans_eq (by rw [one_mul, add_zero])
  refine (mean_pure ..).trans_le (ind_le' fun w => ?_)
  have := wins_carry F W t a ps H good u.1 v.2.2.1 u.2 v.2.1 v.2.2.2 h.2 w
  rw [h.1] at this
  exact ((congrArg (mean · ind) this).trans ((mean_pure ..).trans ind_true)).ge

def spot : (join F n).all.Z → Nilas.Point Bytes Y.row.b ⊕ Z₀.Z
  | .inl y => .inl (.h y) | .inr (.inl z) => .inr z | .inr (.inr x) => .inl x.1
def seen : (z : (join F n).all.Z) → Two Nilas.Point.Ans Z₀.V (spot F z) → (join F n).all.V z
  | .inl _ => id | .inr (.inl _) => id | .inr (.inr _) => id
theorem chance_le [∀ z, Countable (Z₀.V z)] {A : Adversary F} {D} (h : ∀ t : Tables Y Z₀, Common.fixed t (game F C.toOutside t n A) True ≤
      Common.fixed (t.model F n) (played D) True + n / 2 ^ 256) :
    chance F C.toOutside n A ≤ ENNReal.ofReal ((join F n).broken D) + n / 2 ^ 256 := by
  let _ : ∀ z : Nilas.Point Bytes Y.row.b ⊕ Z₀.Z, MeasurableSpace (Two Nilas.Point.Ans Z₀.V z) := fun _ => ⊤
  have : ∀ z : Nilas.Point Bytes Y.row.b ⊕ Z₀.Z, DiscreteMeasurableSpace (Two Nilas.Point.Ans Z₀.V z) :=
    fun _ => ⟨fun _ => trivial⟩
  have : ∀ z : Nilas.Point Bytes Y.row.b ⊕ Z₀.Z, Countable (Two Nilas.Point.Ans Z₀.V z) := by
    rintro (z | z)
    · exact (show Countable z.Ans by cases z <;> infer_instance)
    · exact inferInstanceAs (Countable (Z₀.V z))
  have e := Common.drawn _ _ _ laws ((played D).via fun z => seen F z <$> call (spot F z)) ind
  rw [_root_.NilasRoot.lazy_relabel (join F n).all.ν laws (spot F) (seen F) (by
      rintro (y | z | ⟨x, hx⟩) (y' | z' | ⟨x', hx'⟩) e <;> cases e <;> first | rfl | exact absurd rfl (hx _) | exact absurd rfl (hx' _))
    (by rintro (y | z | x) <;> exact PMF.map_id _)] at e
  have b : (join F n).broken D = (lazy (join F n).all.ν (played D) (fun _ => none) True).toReal :=
    (_root_.NilasRoot.pr_lazy ..).trans (congrArg _ (_root_.NilasRoot.win_lazy ..))
  rw [b, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← mean_ind_true]
  refine (lintegral_mono h).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  refine add_le_add_left (le_trans (lintegral_mono fun t => ?_) e.ge) _
  rw [fixed_via t (Tables.model F n t) (by rintro (y | z | x) <;> rfl)]
  exact (mean_ind_true _).ge

/-! ## Counts -/
theorem calls_oracles {α : Type} {p : Nilas.Code Bytes Y.row.b α} {k} (o : _ → Bool) (h : p.Calls (fun _ => true) k) {j}
    (ho : ∀ z, (o (.inl z)).toNat ≤ j) : (oracles F (n := n) p).Calls o (j * k) := by
  have h1 : (p.via place).Calls (fun _ => true) (1 * k) :=
    Prog.Calls.via (fun x => by cases x <;> exact Prog.Calls.call_one _) h
  have h2 : (onLeaf (Y := join F n) (p.via place)).Calls (fun _ => true) (1 * (1 * k)) :=
    Prog.Calls.via (by rintro (z | z) <;> exact Prog.Calls.call_one _) h1
  simpa [oracles] using Prog.Calls.via (o' := o) (k := j) (g := fun z => send F (.inl z))
    (fun z => (Prog.Calls.call _).mono (by simpa using ho z)) h2
/-- The count of a mark `o` on the composition's calls that marks oracles as `j` says and Nilas's moves as `o'` does. -/
theorem calls_step (o : _ → Bool) (o' : Nilas.Move Y.P Y.I → Bool) (h1 : ∀ z x, o (.inl z) = o' (.point x))
    (h2 : ∀ x h, o (.inr (.leaf ⟨x, h⟩)) = o' x) (x) : (step F (n := n) x).Calls o (1 * (o' x).toNat) := by
  by_cases h : x.isOracle
  · cases x <;> cases h
    next z => exact (calls_oracles F (n := n) o (Prog.Calls.call_one z) fun y => (congrArg Bool.toNat (h1 y z)).le).mono (by simp)
  · rw [step, dif_neg h]; exact (Prog.Calls.call _).mono (by rw [h2, one_mul])
theorem calls_relay {qI} (hV : ∀ a k m σ, (W.V a k m σ).Calls (fun _ => true) qI) (o : _ → Bool) (o' : Nilas.Move Y.P Y.I → Bool)
    (o₀ : Nilas.Code.Move Y → Bool) {j k : ℕ} (h0 : ∀ z, (o (.inl z)).toNat = j) (h1 : ∀ z x, o (.inl z) = o' (.point x))
    (h2 : ∀ x h, o (.inr (.leaf ⟨x, h⟩)) = o' x) (h3 : ∀ x t, (Nilas.Code.relay x t).Calls o' (1 * (o₀ x).toNat))
    (h4 : ∀ x, (o (.inr (.root x))).toNat ≤ k) (h5 : ∀ x c, (o (.inr (.approve x c))).toNat ≤ k) (i x u) :
    (relay (n := n) F W i x u).Calls o (match x with
      | .own _ => j | .leaf x => (o₀ x).toNat | _ => j * (1 + 128 * qI) + k) := by
  cases x with
  | own z => exact ((Prog.Calls.call _).mono (h0 _).le).map
  | leaf x => exact (Prog.Calls.via (calls_step F o o' h1 h2) (h3 x u)).mono (by simp)
  | root x ctx M =>
    rw [relay]
    exact .ite ((Prog.Calls.call _).mono ((h4 x).trans le_add_self)).map trivial
  | approve x l p c now anchor =>
    rw [relay]
    refine .ite ?_ trivial
    cases certOf W i.2.1 l c with
    | none => trivial
    | some v =>
      have c : (tests W (bytes l.val) v).Calls (fun _ => true) (1 * (1 + 128 * qI)) :=
        Prog.Calls.via (fun z => by
          cases z <;> try exact Prog.Calls.call_one _
          exact .ite (Prog.Calls.call_one _) trivial) (calls_judge (hV _) v)
      rw [one_mul] at c
      exact (calls_oracles F o c fun z => (h0 z).le).bind fun f =>
        .ite ((Prog.Calls.call _).mono (h5 ..)).map trivial
theorem relay_oracle {qI} (hV : ∀ a k m σ, (W.V a k m σ).Calls (fun _ => true) qI) (i x u) :
    (relay (n := n) F W i x u).Calls Sum.isLeft (if x.isOracle then 1 else 1 + 128 * qI) :=
  (calls_relay F W hV _ Nilas.Move.isOracle Nilas.Code.Move.isOracle (j := 1) (k := 0) (fun _ => rfl) (fun _ _ => rfl)
    (fun x h => by simpa using h) (relay_calls _ _ (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)) (fun _ => le_rfl)
    (fun _ _ => le_rfl) i x u).mono (by
      cases x with
      | leaf x => cases h : x.isOracle <;> simp [Move.isOracle, h]
      | _ => simp [Move.isOracle])
theorem oracles_toJoin {A : Adversary F} {q N qI i} (a1 : (A i).Calls Move.isOracle q) (a2 : (A i).Calls (fun x => !x.isOracle) N)
    (hV : ∀ a k m σ, (W.V a k m σ).Calls (fun _ => true) qI) :
    (toJoin (n := n) F W C.mat A i).Calls Sum.isLeft (q + (1 + 128 * qI) * N) := by
  have := Prog.Calls.serve_two (relay_oracle (n := n) F W hV i) a1 a2 ⟨[], fun _ => none, 0, []⟩
  rw [one_mul] at this
  exact this.map
theorem moves_toJoin {A : Adversary F} {N U w qI i} (hA : (A i).Calls (fun x => !x.isOracle) N ∧ (A i).Calls Move.isOffer U ∧
      Leaves (fun o => o.sigs.length ≤ w) (A i)) (hV : ∀ a k m σ, (W.V a k m σ).Calls (fun _ => true) qI) :
    let D := toJoin (n := n) F W C.mat A
    (D i).Calls Sum.isRight N ∧ (D i).Calls (_root_.NilasRoot.Move.toLeaf (Y := join F n) (·.1.isOffer)) U ∧
      Leaves (·.1.signed.sigs.length ≤ w) (D i) := by
  obtain ⟨a2, a3, a4⟩ := hA
  refine ⟨?_, ?_, leaves_serve _ _ (fun r l => by simpa [Output.read] using l) _ a4 _⟩
  · have := Prog.Calls.serve (k := 1) (h := relay (n := n) F W i) (o' := Sum.isRight) (fun x u =>
      (calls_relay F W hV _ (!·.isOracle) (!·.isOracle) (j := 0) (k := 1) (fun _ => rfl) (fun _ _ => rfl)
        (fun x h => by simpa using h) (relay_calls _ _ (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
        (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)) (fun _ => le_rfl)
        (fun _ _ => le_rfl) i x u).mono (by cases x <;> simp [Move.isOracle])) a2 ⟨[], fun _ => none, 0, []⟩
    rw [one_mul] at this
    exact this.map
  · have := Prog.Calls.serve (k := 1) (h := relay (n := n) F W i)
      (o' := _root_.NilasRoot.Move.toLeaf (Y := join F n) (·.1.isOffer)) (fun x u =>
      (calls_relay F W hV _ (·.isOffer) (·.isOffer) (j := 0) (k := 0) (fun _ => rfl) (fun _ _ => rfl)
        (fun x h => rfl) (relay_calls _ _ (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
        (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)) (fun _ => le_rfl)
        (fun _ _ => le_rfl) i x u).mono (by cases x <;> simp [Move.isOffer])) a3 ⟨[], fun _ => none, 0, []⟩
    rw [one_mul] at this
    exact this.map

theorem carried_of (H : Claim) (HR : Refine.Nilas.Claim) : Carried := by
  intro Y Z₀ _ root F C W n A ok nd
  obtain ⟨costs, u⟩ := under n F nd
  obtain ⟨u1, u2⟩ := u (toJoin F W C.mat A)
  refine ⟨chance_le F fun t => game_le F W t H HR ok nd A, u1, fun q N U w w₀ qI hA hI hV hw => ?_⟩
  have c := fun i => And.intro (oracles_toJoin (n := n) F W (hA i).1 (hA i).2.1 hV) (moves_toJoin (n := n) F W (hA i).2 hV)
  obtain ⟨k1, k2, -⟩ := _root_.NilasRoot.Main.counts (join F n) _ Prod.fst (fun o _ => o.2) (toJoin F W C.mat A) true
  refine ⟨(u2 N U w w₀ qI hI hw fun i => (c i).2).2.1 _ fun i => (c i).1, fun i => ⟨?_, ?_⟩⟩
  · exact ((k1 _ _ _ _ N (costs true false w₀ qI hI hw) fun i => ⟨⟨(c i).1, _root_.NilasRoot.leaves_true _⟩,
      (c i).2.1, _root_.NilasRoot.leaves_true _⟩).1 i).1
  · exact (k2 (fun _ => true) N (fun i => ⟨(c i).2.1.of_le (by rintro (z | x | x | x) h <;> first | rfl | cases h),
      _root_.NilasRoot.leaves_true _⟩) i).1.of_le (by rintro (z | x) h <;> first | rfl | cases h)
theorem secure_of (hc : Carried) (hb : Nilas.Bound) (hr : ShortLived.RowsFit) : Secure := by
  intro Y Z₀ _ root F C W n q N U w w₀ qI A ok nd hA hI hV hw
  obtain ⟨c1, c2, c3⟩ := hc Y Z₀ root F C W n A ok nd
  exact c1.trans (add_le_add_left (ENNReal.ofReal_le_ofReal (c2.trans (add_le_add_right (hb Y.P Y.I _ _ _ n _ N U w qI _
    (hr Y.row (List.mem_of_find?_eq_some ok) Y.row.cap).1 hI (c3 q N U w w₀ qI hA hI hV hw).1) _))) _)
end Refine.NilasRoot.Code
