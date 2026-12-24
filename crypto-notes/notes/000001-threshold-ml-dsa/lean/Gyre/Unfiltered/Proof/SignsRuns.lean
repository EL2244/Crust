import Gyre.Unfiltered.Proof.Base2
import Gyre.Unfiltered.Signature
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Signs
open Classical Finset

variable {α β : Type} {n : ℕ} {H : Bytes → Out}

inductive Path (H : Bytes → Out) : Coin.P α → α → Prop
  | ret (a : α) : Path H (.ret a) a
  | coin {n : ℕ} {k : Fin (n + 1) → Coin.P α} {a : α} (i : Fin (n + 1)) : Path H (k i) a → Path H (.coin n k) a
  | ask {x : Bytes} {k : Out → Coin.P α} {a : α} : Path H (k (H x)) a → Path H (.ask x k) a

theorem Path.bind {p : Coin.P α} {f : α → Coin.P β} {a : α} {b : β} (u : Path H p a) (v : Path H (f a) b) :
    Path H (p >>= f) b := by
  induction u with
  | ret a => exact v
  | coin i _ ih => exact .coin i (ih v)
  | ask _ ih => exact .ask (ih v)

theorem Path.map {p : Coin.P α} (f : α → β) {a : α} (u : Path H p a) : Path H (f <$> p) (f a) := by
  rw [map_def]; exact u.bind (.ret _)

theorem Path.unif [Fintype β] [Nonempty β] (b : β) : Path H (Coin.unif β) b := by
  unfold Coin.unif
  refine .coin (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm b) ?_
  rw [Equiv.symm_apply_apply]
  exact .ret b

theorem Path.support {p : Coin.P α} {a : α} (u : Path H p a) :
    ∀ T : Table, (∀ x o, T x = some o → o = H x) → a ∈ (Coin.law p T).support := by
  induction u with
  | ret a => intro T _; simp [Coin.law]
  | coin i _ ih =>
    intro T hT
    rw [Coin.law, PMF.mem_support_bind_iff]
    exact ⟨i, PMF.mem_support_uniformOfFintype i, ih T hT⟩
  | @ask x k a _ ih =>
    intro T hT
    rw [Coin.law]
    cases hx : T x with
    | some o => obtain rfl := hT x o hx; exact ih T hT
    | none =>
      refine (PMF.mem_support_bind_iff _ _ _).2 ⟨H x, PMF.mem_support_uniformOfFintype _, ih _ fun y o hy => ?_⟩
      by_cases e : y = x
      · subst e; rw [Function.update_self] at hy; exact (Option.some.inj hy).symm
      · rw [Function.update_of_ne e] at hy; exact hT y o hy

theorem Path.leaf_of_eqv {p p' : Coin.P α} {a : α} (u : Path H p a) (h : Eqv p p') : Leaf p' a := by
  have s := (u.bind (f := fun b => pure (decide (b = a))) (.ret _)).support (fun _ => none) fun _ _ e => by cases e
  rw [h, law_eq_run, PMF.mem_support_map_iff] at s
  obtain ⟨r, hr, e⟩ := s
  obtain ⟨b, hb, l⟩ := leaf_bind.1 (leaf_of_run hr)
  rw [pure_def, leaf_pure, e] at l
  obtain rfl : b = a := by simpa using l
  exact hb

theorem path_whole {c : Circ Fq α} {vs : List (List Fq)} {a : α} (h : Runs H c vs a) :
    Path H (whole Coin.call c) (vs, a) := by
  induction h with
  | ret a => exact .ret _
  | fresh v _ ih => exact (Path.unif v).bind ih
  | hash _ ih => exact .ask ih
  | reveal _ ih => exact ih.map _
  | multiply _ ih => exact ih.map _

variable {vs : List (List Fq)} {a : α}

theorem runs_pure {b : α} (h : Runs H (pure b) vs a) : vs = [] ∧ a = b := by cases h; exact ⟨rfl, rfl⟩
theorem runs_fresh {f : (Fin n → Fq) → Circ Fq α} (h : Runs H (fresh n >>= f) vs a) : ∃ v, Runs H (f v) vs a := by
  cases h with | fresh v h => exact ⟨v, h⟩
theorem runs_hash {x : Bytes} {f : Out → Circ Fq α} (h : Runs H (Coin.call (Op.hash x) >>= f) vs a) :
    Runs H (f (H x)) vs a := by
  cases h with | hash h => exact h
theorem runs_reveal {v : Fin n → Fq} {f : (Fin n → Fq) → Circ Fq α} (h : Runs H (reveal v >>= f) vs a) :
    ∃ vs', vs = List.ofFn v :: vs' ∧ Runs H (f v) vs' a := by
  cases h with | reveal h => exact ⟨_, rfl, h⟩
theorem runs_multiply {x y l : Fin n → Fq} {f : (Fin n → Fq) → Circ Fq α} (h : Runs H (multiply x y l >>= f) vs a) :
    ∃ vs', vs = List.ofFn (x * y - l) :: vs' ∧ Runs H (f (x * y - l)) vs' a := by
  cases h with | multiply h => exact ⟨_, rfl, h⟩

def After (H : Bytes → Out) : ℕ → Circ Fq α → α → Prop
  | 0, c, a => c = .ret a
  | m + 1, c, a => ∃ o c', Path H (next Coin.call c) (o, c') ∧ After H m c' a
def Tight (H : Bytes → Out) (m : ℕ) (c : Circ Fq α) (a : α) : Prop := ∀ vs, Runs H c vs a → After H m c a

section
variable {m : ℕ} {f : (Fin n → Fq) → Circ Fq α}
theorem Tight.pure {b : α} : Tight H 0 (Pure.pure b) a := fun _ h => by rw [(runs_pure h).2]; rfl
theorem Tight.void {b : α} (h : a ≠ b) : Tight H m (Pure.pure b) a := fun _ r => absurd (runs_pure r).2 h
theorem Tight.fresh (h : ∀ v, Tight H (m + 1) (f v) a) : Tight H (m + 1) (Unfiltered.fresh n >>= f) a := fun vs r =>
  let ⟨v, r⟩ := runs_fresh r
  let ⟨o, c', u, w⟩ := h v vs r
  ⟨o, c', (Path.unif v).bind u, w⟩
theorem Tight.reveal {v : Fin n → Fq} (h : Tight H m (f v) a) : Tight H (m + 1) (Unfiltered.reveal v >>= f) a := fun _ r =>
  let ⟨vs', _, r⟩ := runs_reveal r
  ⟨_, _, .ret _, h vs' r⟩
theorem Tight.multiply {x y l : Fin n → Fq} (h : ∀ g, Tight H m (f g) a) :
    Tight H (m + 1) (Unfiltered.multiply x y l >>= f) a := fun _ r =>
  let ⟨vs', _, r⟩ := runs_multiply r
  ⟨_, _, .ret _, h _ vs' r⟩
theorem Tight.product {x y : Fin n → Fq} (h : ∀ g, Tight H m (f g) a) : Tight H (m + 1) (Unfiltered.product x y >>= f) a := by
  unfold Unfiltered.product
  simp only [bind_assoc, pure_bind]
  exact .fresh fun _ => .multiply fun _ => h _
end

theorem path_setup {A : Mat} {key : Vec 5 Fq × Vec 6 Fq} (h : Runs H (keygen A) vs (some key)) :
    ∃ o, Path H (setup A) (o, some key) := by
  have tight : Tight H 3 (keygen A) (some key) := by
    unfold keygen
    refine .fresh fun a => .product fun a2 => .multiply fun cube => ?_
    split
    · exact .reveal .pure
    · exact .void (by simp)
  obtain ⟨o1, c1, u1, o2, c2, u2, o3, c3, u3, rfl⟩ := tight vs h
  exact ⟨_, u1.bind (u2.bind (u3.bind (.ret _)))⟩

theorem key_short (hk : KeyLaw) {A : Mat} {s1 : Vec 5 Fq} {t : Vec 6 Fq} (h : Runs H (keygen A) vs (some (s1, t))) :
    (∀ i, ∃ m : ℤ, -4 ≤ m ∧ m ≤ 4 ∧ s1 i = m) ∧ ∀ k, ∃ m : ℤ, -4 ≤ m ∧ m ≤ 4 ∧ (t - A.app s1) k = m := by
  obtain ⟨o, u⟩ := path_setup h
  obtain ⟨r, -, l⟩ := leaf_bind.1 (u.leaf_of_eqv (hk A))
  obtain ⟨o', _ | key⟩ := r
  · cases leaf_pure.1 l
  · obtain ⟨a, ha, l⟩ := leaf_bind.1 l
    obtain ⟨b, hb, l⟩ := leaf_bind.1 l
    obtain ⟨-, e⟩ := Prod.mk.inj (leaf_pure.1 l)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    rw [add_sub_cancel_left]
    exact ⟨fun i => by simpa using leaf_box ha i, fun k => by simpa using leaf_box hb k⟩

def Drawn (A : Mat) (r : Ready Fq) : Prop := ∃ (lam' : Vec 6 Fq) (u : Vec 6 (ZMod 16)),
  (∀ i, ∃ m : ℤ, -16 ≤ m ∧ m ≤ 15 ∧ r.lam i = m) ∧ (∀ k, ∃ m : ℤ, -64 ≤ m ∧ m ≤ 63 ∧ lam' k = m) ∧
  r.x = xOf A r.xi (A.app r.lam - lam') u ∧ r.e = digits r.d (w1Of r.d r.x u) + 1

theorem prepared_drawn (hp : PrepareLaw) {A : Mat} {r : Ready Fq} (h : Runs H (prepare A) vs (some r)) : Drawn A r := by
  obtain ⟨r₀, -, l⟩ := leaf_bind.1 ((path_whole h).leaf_of_eqv (hp A))
  obtain ⟨o, _ | rd⟩ := r₀
  · cases leaf_pure.1 l
  · obtain ⟨r', l, e⟩ := leaf_map.1 l
    obtain rfl : r = r' := Option.some.inj (Prod.mk.inj e).2
    obtain ⟨⟨lam, lam', xi, u⟩, hm, l⟩ := leaf_bind.1 l
    obtain rfl := leaf_pure.1 l
    obtain ⟨a, ha, hm⟩ := leaf_bind.1 hm
    obtain ⟨b, hb, hm⟩ := leaf_bind.1 hm
    obtain ⟨c, -, hm⟩ := leaf_bind.1 hm
    obtain ⟨d, -, hm⟩ := leaf_bind.1 hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ : lam = a ∧ lam' = b ∧ xi = c ∧ u = d := by simpa using leaf_pure.1 hm
    exact ⟨lam', u, fun i => by simpa using leaf_box ha i, fun k => by simpa using leaf_box hb k, rfl, rfl⟩

theorem finish_opens {A : Mat} {t : Vec 6 Fq} {s1 : Vec 5 Fq} {r : Ready Fq} {mu : Bytes} {e psi psi' lam : List Fq}
    (h : Runs H (finish A t s1 r mu) [e, psi, psi', lam] none) :
    let w1 : Vec 6 (ZMod 16) := fun k =>
      ((nth (pack 308 5 16 (r.e - 1)) (k / 5)).val / 16 ^ (k % 5 : ℕ) % 16 : ℕ) + 1 - (r.d k).val
    let c := sampleInBall (H (take 48 (H (mu ++ w1Encode w1))))
    e = List.ofFn (pack 308 5 16 (r.e - 1)) ∧ psi = List.ofFn (r.xi + 8 • scale c s1) ∧
      lam = List.ofFn (pack 320 4 32 (r.lam + const 16)) ∧
      accepts r.d (r.xi + 8 • scale c s1) (r.x - 16 • scale c (t - A.app s1)) := by
  intro w1 c
  unfold finish at h
  obtain ⟨vs1, e1, h⟩ := runs_reveal h
  obtain ⟨vs2, e2, h⟩ := runs_reveal (runs_hash (runs_hash h))
  obtain ⟨vs3, e3, h⟩ := runs_reveal h
  have ht : (fun i => t i • (1 : Fq)) = t := by funext i; simp
  rw [ht] at h
  rw [e2, e3] at e1
  simp only [List.cons.injEq] at e1
  obtain ⟨he, hpsi, -, rfl⟩ := e1
  dsimp only at h
  split_ifs at h with ok
  · obtain ⟨vs4, e4, -⟩ := runs_reveal (f := fun _ => pure none) h
    exact ⟨he, hpsi, (List.cons.inj e4).1, ok⟩
  · cases (runs_pure h).1

end Gyre.Unfiltered.Signs
