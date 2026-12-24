import MoulinHelped.Adaptive.OnBytes.Witness.Spec
import MoulinHelped.Proof.ByteGauss
import MoulinMajority.Proof.LinkGuessBase
import MoulinHelped.Proof.LinkPlaceBase
/-! # The term for ML-KEM is needed -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Witness
open Classical Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.ByteMove.Wit (plainKem)
open MoulinMajority.Linking.Guess (lazy_drawn lazy_new put put_self put_ne)
open Common.Hop.Key (avg_mono)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {g h : Party G}
set_option exponentiation.threshold 600

theorem point_mass {β : Type} [Fintype β] [Nonempty β] [DecidableEq β] (w : β) : avg (unif β) (fun v => indB (decide (v = w))) = (Fintype.card β : ℝ≥0∞)⁻¹ := by
  unfold avg; rw [tsum_eq_single w fun v h => by simp [indB, h]]; simp [indB, PMF.uniformOfFintype_apply]
theorem guess64 (τ : Bytes) : avg (unif Stream) (fun u => indB (decide (τ = u.read 0 64))) ≤ .ofReal (1 / 2 ^ 512) := by
  let e : Fin 64 → Fin (2 ^ 25) := fun i => ⟨i, i.2.trans (by norm_num)⟩
  have m := Byte.marginal (β := Fin 256) (inst := inferInstanceAs (Fintype Stream)) (inst' := inferInstance) e
    fun a b h => Fin.ext (congrArg Fin.val h :)
  let w : Fin 64 → Fin 256 := fun i => τ.getD i 0
  calc _ ≤ avg (unif Stream) ((fun v => indB (decide (v = w))) ∘ fun u i => u (e i)) := avg_mono _ fun u => by
        by_cases h : τ = u.read 0 64
        · have : (fun i => u (e i)) = w := funext fun i => by
            simp [w, h, Stream.read, nth, e, List.getD, i.2.trans (show 64 < 33554432 by norm_num)]
          simp [indB, this, h]
        · simp [indB, h]
    _ = avg (unif (Fin 64 → Fin 256)) fun v => indB (decide (v = w)) := by rw [← avg_map]; exact congrArg (avg · _) m
    _ = _ := by
      rw [point_mass, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
        show (2 : ℝ) ^ 512 = ((256 ^ 64 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
theorem guess32 (m : MoulinMajority.Coins) : avg (unif MoulinMajority.Coins) (fun v => indB (decide (v = m))) = .ofReal (1 / 2 ^ 256) := by
  rw [point_mass, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
    show (2 : ℝ) ^ 256 = ((256 ^ 32 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]

theorem true_and_iff' {p q : Prop} (h : p ↔ q) : True ∧ p ↔ q := by simpa using h
theorem pair_avg : avg (unif (MoulinMajority.Coins × MoulinMajority.Coins)) (fun c => indB (decide (c.1 = c.2))) = .ofReal (1 / 2 ^ 256) := by
  rw [MoulinHelped.Linking.Place.unif_pair, Key.avg_bind']
  refine (congrArg _ (funext fun a => ?_)).trans (avg_const _ _)
  rw [avg_map, ← guess32 a]
  exact congrArg _ (funext fun b => by simp [eq_comm])
/-- The ciphertext of the toy KEM on the coins m. -/
def toy (m : MoulinMajority.Coins) : Bytes := List.ofFn m ++ List.replicate 1536 0
theorem toy_take (m : MoulinMajority.Coins) : (toy m).take 32 = List.ofFn m := List.take_left' (by simp)
theorem toy_tail (m : MoulinMajority.Coins) : toy m ∈ tails (toy m) := by
  have : (toy m).length = 1568 := by simp only [toy, List.length_append, List.length_ofFn, List.length_replicate]
  simp [tails, List.rtake, this]
theorem may_first (x) (hp : (g, h) ∈ k.pairs) (hh : k.host h = h) (hr : 0 < k.r) : Ring.May k ({ seeds := x } : Ring G) g h :=
  ⟨hp, hh, List.not_mem_nil, List.not_mem_nil, hr⟩
/-- The ring after the one encapsulation. -/
def once (x : Party G → Dig) (g h : Party G) (ct key coins : Bytes) : Ring G := { seeds := x, made := [⟨g, h, ct, key, coins⟩] }
theorem once_point (b : Bool) (x ct key coins a y) : (once x g h ct key coins).point b a y = (.inl a, y) := rfl
theorem once_under (b : Bool) (x ct key coins y) : (once x g h ct key coins).under b 0 y = (if b then .inr 0 else .inl key, y) := by
  cases b <;> simp [Ring.under, once_point] <;> simp [once]
theorem ring_play (hk : k.K = plainKem) (hp : (g, h) ∈ k.pairs) (hh : k.host h = h) (hr : 0 < k.r) (b : Bool) :
    (ring k b).chance (fun _ => peek g h) = (lazy (V := fun _ : PairPoint => Stream) (fun _ => unif _) (.draw (unif (Party G → Dig)) fun _ =>
      .draw (unif MoulinMajority.Coins) fun m => .ask (if b then .inr 0 else .inl (List.ofFn m), toy m) fun u => .ask (.inl (List.ofFn m), toy m) fun v =>
        .ret (decide (u.read 0 64 = v.read 0 64))) (fun _ => none) true).toReal := by
  rw [ring, chance_on]
  congr 3
  show Prog.draw _ _ = Prog.draw _ _
  congr 1; funext x
  show Prog.bind (Prog.bind (Ring.answer k b (.enc g h none) { seeds := x }) _) _ = _
  simp only [Ring.answer, Ring.step, if_pos (may_first x hp hh hr), Ring.encaps, hk]
  show Prog.draw _ _ = Prog.draw _ _
  congr 1; funext m
  show Prog.ask ((once x g h (toy m) (List.ofFn m) (List.ofFn m)).under b 0 (toy m)) _ = _
  rw [once_under]
  congr 1; funext u
  show Prog.ask ((once x g h (toy m) (List.ofFn m) (List.ofFn m)).point b ((toy m).take 32) (toy m)) _ = _
  rw [once_point, toy_take]
  congr 1; funext v
  show Prog.ret _ = _
  cases b <;> simp
theorem real_passes (hk : k.K = plainKem) (hp : (g, h) ∈ k.pairs) (hh : k.host h = h) (hr : 0 < k.r) : (ring k false).chance (fun _ => peek g h) = 1 := by
  rw [ring_play hk hp hh hr, lazy_drawn]
  have (m : MoulinMajority.Coins) : lazy (V := fun _ : PairPoint => Stream) (fun _ => unif _) (.ask (.inl (List.ofFn m), toy m) fun u =>
      .ask (.inl (List.ofFn m), toy m) fun v => .ret (decide (u.read 0 64 = v.read 0 64))) (fun _ => none) true = 1 := by
    rw [lazy_new _ rfl]
    refine (congrArg _ (funext fun u => ?_)).trans (avg_const _ 1)
    simp [lazy, put]
  simp only [lazy_drawn, Bool.false_eq_true, if_false, this, avg_const, ENNReal.toReal_one]
theorem ideal_fails (hk : k.K = plainKem) (hp : (g, h) ∈ k.pairs) (hh : k.host h = h) (hr : 0 < k.r) :
    (ring k true).chance (fun _ => peek g h) ≤ 1 / 2 ^ 512 := by
  rw [ring_play hk hp hh hr, lazy_drawn]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((avg_mono _ fun _ => ?_).trans_eq (avg_const ..))
  rw [lazy_drawn]
  refine (avg_mono _ fun m => ?_).trans_eq (avg_const ..)
  rw [if_pos rfl, lazy_new _ rfl]
  refine (avg_mono _ fun u => ?_).trans_eq (avg_const ..)
  rw [lazy_new _ (put_ne _ _ (by simp))]
  refine le_of_eq_of_le (congrArg _ (funext fun v => ?_)) (guess64 (u.read 0 64))
  by_cases e : u.read 0 64 = v.read 0 64 <;> simp [lazy, indB, e]
theorem met_once (x key) (m : MoulinMajority.Coins) : (∃ n, (∃ c ∈ (once x g h (toy m) key []).made[n]?, (c.sender, c.host) = (g, h)) ∧
    (once x g h (toy m) key []).Met [(.inl (List.ofFn m), toy m), (.inr 0, toy m)] n) ↔ List.ofFn m = key := by
  constructor
  · rintro ⟨n, -, c, hc, y, hy, -, u⟩
    have n0 : n = 0 := by have := (List.getElem?_eq_some_iff.1 hc).1; simpa [once] using this
    subst n0
    obtain rfl : c = ⟨g, h, toy m, key, []⟩ := (Option.some.inj hc).symm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · simpa using u
    · rw [if_pos rfl] at u
      obtain ⟨n', ne, c', hc', -⟩ := u
      have := (List.getElem?_eq_some_iff.1 hc').1
      simp [once] at this; exact absurd this ne
  · exact fun e => ⟨0, ⟨_, rfl, rfl⟩, _, rfl, _, List.mem_cons_self, toy_tail m, by simpa using e⟩
theorem keeps_new {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z') → PMF (V' z)) (z : Z') (f : V' z → Prog (Z ⊕ Z') (Two V V') α)
    (T : (z : Z') → Option (V' z)) (e : T z = none) :
    Prog.serve (keeps ν) (.ask (.inr z) f) T = .draw (ν z) fun v => Prog.serve (keeps ν) (f v) (update T z (some v)) := by
  simp only [Prog.serve, keeps, e]; rfl
theorem play_draw {Z I Q α β γ σ : Type} {V : Z → Type} {R : Q → Type} (p : PMF γ) (f : γ → I × σ) (H : (x : Q) → σ → Prog Z V (R x × σ))
    (l : α → σ → Prog Z V β) (A : I → Prog Q R α) :
    play (f <$> sample p) H l A = .draw p fun x => ((A (f x).1).serve H (f x).2).bind fun r => l r.1 r.2 := rfl
/-- The solver's run after the challenger's reply r. -/
def rest (k : Kit G) (g h : Party G) (y : Bytes) (x : Party G → Dig) (r : Option (Bytes × MoulinMajority.Coins)) : Prog (ManyKeys.Ask Unit) ManyKeys.Ask.Reply Bool :=
  let c := r.elim ([], [], []) fun r => (r.1, List.ofFn r.2, ([] : Bytes)); let L := toKem k (g, h)
  aside L.ν (Prog.serve L.host (.ask (.mine 0 c.1) fun u => .ask (.ask (c.1.take 32) c.1) fun v => .ret (decide (u.read 0 64 = v.read 0 64)))
    (once x g h c.1 c.2.1 c.2.2, y, [], false) >>= fun r => L.last r.1 r.2)
theorem solver_run (hp : (g, h) ∈ k.pairs) (hh : k.host h = h) (hr : 0 < k.r) (y : Unit → Bytes) : (toKem k (g, h)).run (fun _ => peek g h) y =
    .draw (unif (Party G → Dig)) (fun x => .ask (.enc ()) (rest k g h (y ()) x)) := by
  show Prog.draw _ _ = Prog.draw _ _
  congr 1; funext x
  have e (s) (y' l) : (toKem k (g, h)).host (.enc g h none) (({ seeds := s } : Ring G), y', l, false) = .ask (.inl (.enc ())) fun r =>
      let c := r.elim ([], [], []) fun r => (r.1, List.ofFn r.2, ([] : Bytes)); .ret (some (c.1, 0), once s g h c.1 c.2.1 c.2.2, y', l, false) := by
    simp only [toKem, Ring.step, if_pos (may_first s hp hh hr), Bool.false_eq_true, reduceCtorEq, or_self, if_false, if_true]
    rfl
  show Prod.fst <$> Prog.serve _ (Prog.bind (Prog.bind ((toKem k (g, h)).host (.enc g h none) (({ seeds := x } : Ring G), y (), [], false)) _) _) _ = _
  rw [e]
  rfl
theorem rest_toy (y x) (m key : MoulinMajority.Coins) : rest k g h y x (some (toy m, key)) =
    .draw (unif Stream) fun _ => .draw (unif Stream) fun _ => .ret (decide (m = key)) := by
    have e1 (s : Ring G) (y' l n z) : (toKem k (g, h)).host (.mine n z) (s, y', l, false) =
        .ask (.inr (s.under true n z)) fun u => .ret (u, s, y', s.under true n z :: l, false) := by
      simp only [toKem, Ring.step, Bool.false_eq_true, reduceCtorEq, or_self, if_false]; rfl
    have e2 (s : Ring G) (y' l a z) : (toKem k (g, h)).host (.ask a z) (s, y', l, false) =
        .ask (.inr (s.point true a z)) fun u => .ret (u, s, y', s.point true a z :: l, false) := by
      simp only [toKem, Ring.step, Bool.false_eq_true, reduceCtorEq, or_self, if_false]; rfl
    show Prod.fst <$> Prog.serve _ (Prog.bind (Prog.bind ((toKem k (g, h)).host (.mine 0 (toy m))
      (once x g h (toy m) (List.ofFn key) [], y, [], false)) _) _) _ = _
    rw [e1, once_under, if_pos rfl]
    show Prog.draw _ _ = Prog.draw _ _
    congr 1; funext u
    show Prod.fst <$> Prog.serve _ (Prog.bind (Prog.bind ((toKem k (g, h)).host (.ask ((toy m).take 32) (toy m))
      (once x g h (toy m) (List.ofFn key) [], y, [(.inr 0, toy m)], false)) _) _) _ = _
    rw [e2, once_point, toy_take]
    refine (congrArg (Prod.fst <$> ·) (keeps_new _ _ _ _ ?_)).trans ?_
    · have ne : ((.inl (List.ofFn m), toy m) : PairPoint) ≠ (.inr 0, toy m) := by simp
      exact dif_neg ne
    show Prog.draw _ _ = Prog.draw _ _
    congr 1; funext v
    show Prog.ret (decide (_ ∧ _)) = _
    congr 2
    exact propext ((and_congr (by simp [once]) (met_once x _ m)).trans (true_and_iff' List.ofFn_inj))
theorem solver_chance (hk : k.K = plainKem) (hp : (g, h) ∈ k.pairs) (hh : k.host h = h) (hr : 0 < k.r) (own : Bool) :
    (ManyKeys.game k.K Unit k.r own).chance ((toKem k (g, h)).run fun _ => peek g h) = if own then 1 else 1 / 2 ^ 256 := by
  rw [ManyKeys.game, chance_on]
  have e : ∀ (q : PMF (Unit → Dig)) (p : Prog Empty Common.Nothing Bool), p = (.draw q fun _ => .draw (unif (Party G → Dig)) fun _ =>
      .draw (unif (MoulinMajority.Coins × MoulinMajority.Coins)) fun c => .draw (unif Stream) fun _ => .draw (unif Stream) fun _ =>
        .ret (decide (c.1 = if own then c.1 else c.2))) → (lazy (fun e => e.elim) p (fun _ => none) true).toReal = if own then 1 else 1 / 2 ^ 256 := by
    rintro _ _ rfl
    simp only [lazy_drawn, avg_const]
    cases own
    · have (c : MoulinMajority.Coins × MoulinMajority.Coins) : lazy (Z := Empty) (V := Common.Nothing) (fun e => e.elim) (.ret (decide (c.1 = c.2))) (fun _ => none) true =
          indB (decide (c.1 = c.2)) := by by_cases e : c.1 = c.2 <;> simp [lazy, indB, e]
      simp only [Bool.false_eq_true, if_false, this]
      rw [pair_avg, ENNReal.toReal_ofReal (by positivity)]
    · simp [lazy, avg_const]
  generalize E : play _ _ _ _ = p
  generalize (1 : ℝ) / 2 ^ 256 = c₀ at e ⊢
  rw [play_draw] at E
  convert e _ p (E.symm.trans ?_)
  swap
  refine congrArg (Prog.draw _) (funext fun x₀ => ?_)
  rw [solver_run hp hh hr]
  simp only [Prog.serve, Prog.bind, List.length_nil, hr, if_true]
  refine congrArg (Prog.draw _) (funext fun x => ?_)
  refine congrArg (Prog.draw _) (funext fun c => ?_)
  show Prog.bind (Prog.serve _ (rest k g h _ x (some (_, _))) _) _ = _
  have := rest_toy (k := k) (g := g) (h := h) (plainKem.gen (x₀ ())).1 x c.1 (if own then c.1 else c.2)
  simp only [hk]
  erw [this]
  rfl
theorem kemTermNeeded : KemTermNeeded := fun _ k g h hk hp hh hr => ⟨real_passes hk hp hh hr, ideal_fails hk hp hh hr, by
  unfold ManyKeys.cca
  rw [solver_chance hk hp hh hr, solver_chance hk hp hh hr]
  exact le_abs_self _⟩
end MoulinHelped.Adaptive.OnBytes.Witness
