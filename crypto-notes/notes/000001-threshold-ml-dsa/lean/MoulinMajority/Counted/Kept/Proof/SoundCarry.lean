import MoulinMajority.Counted.Kept.Proof.Carry
import MoulinMajority.Counted.Kept.Proof.Form
import MoulinMajority.Counted.Kept.Proof.SoundFit
open Cost Cost.Kept
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Kept.Sound
open Classical Shared.Games Shared.GamesMoulin Common Cost.Val Cost.Circuit Cost.Circuit.Shape
open Cost.Data (code)
open Cost.Kept (Table value poly Truly)
open Cost.Kept.Sound (Fit Total value_seen value_holds value_traced)
open MoulinMajority.Counted.Kept.Base (get_deep long_key)
variable {below : Bool} {a g n : ℕ} {E : Library} {w w' : Kept.Table} {C : Chain} {T : Kept.Table → Prop} {M : Reduction} {φ t : Shape}
  {X : Set (Val × ℕ × ℕ × ℕ)} {n' : ℕ → ℕ → Need → ℕ} {s v : Val} {c : Code} {z : Laid}

theorem bare_fit : Fit bare w := fun _ _ _ _ h => nomatch h
theorem bare_full : bare.Full := fun _ _ _ h => nomatch h
theorem bare_value (h : lay bare a g c t = some z) (s : t.Holds v) : ∃ x, Kept.value E w c v = some x ∧ z.out.Holds x :=
  let ⟨x, e⟩ := (value_seen bare_fit bare_full h s).2 fun _ _ _ _ h => nomatch h; ⟨x, e, value_holds bare_fit bare_full h s e⟩
def Marked (T : Val) (u : Shape) : Shape → Prop
  | node x y => Marked T u x ∨ Marked T u y | Shape.table T' u' => T' = T ∧ u' = u | _ => False
section
variable {T : Val} {u x y : Shape}
theorem marked_bits : ∀ {k}, ¬ Marked T u (bits k) | 0 => id | _ + 1 => id
theorem marked_both (h : Marked T u (Shape.both x y)) : Marked T u x ∨ Marked T u y := by
  unfold Shape.both at h; split at h; exacts [h.elim, h]
theorem marked_orNum {k} : ¬ Marked T u (x.orNum k) := by
  unfold orNum; split
  · split_ifs; exacts [id, marked_bits]
  · exact id
theorem marked_left (h : Marked T u x.left) (c : ∀ w p q, x ≠ Shape.cell w p q) : Marked T u x := by
  cases x; exacts [h.elim, .inl h, (c _ _ _ rfl).elim, h.elim]
theorem marked_right (h : Marked T u x.right) (c : ∀ w p q, x ≠ Shape.cell w p q) : Marked T u x := by
  cases x; exacts [h.elim, .inr h, (c _ _ _ rfl).elim, h.elim]
theorem marked_around {p q : Shape} (h : Marked T u (x.around p q)) : (∀ w p q, x ≠ Shape.cell w p q) ∧ (Marked T u p ∨ Marked T u q) := by
  unfold around at h; split at h; exacts [⟨nofun, marked_both h⟩, ⟨nofun, marked_both h⟩, h.elim]
theorem marked_orVal : ∀ {v : Val} {y : Shape}, Marked T u (orVal v y) → Marked T u y
  | num _, _, h => (marked_orNum (by rwa [orVal] at h)).elim
  | pair p q, y, h => by
    by_cases e : ∃ k, y = known (num k)
    · obtain ⟨k, rfl⟩ := e; exact (marked_orNum (x := known (pair p q)) (k := k) h).elim
    rw [orVal] at h; swap; · exact fun k e' => e ⟨k, e'⟩
    obtain ⟨c, h | h⟩ := marked_around h
    exacts [marked_left (marked_orVal h) c, marked_right (marked_orVal h) c]
theorem marked_join : ∀ {x y : Shape}, Marked T u (x.join y) → Marked T u x ∨ Marked T u y
  | known _, _, h | Shape.table .., _, h => .inr (marked_orVal h)
  | node p q, y, h => by
    by_cases e : ∃ k, y = known (num k)
    · obtain ⟨k, rfl⟩ := e; exact (marked_orNum (x := node p q) (k := k) h).elim
    rw [Shape.join] at h; swap; · exact fun k e' => e ⟨k, e'⟩
    obtain ⟨c, h | h⟩ := marked_around h <;> obtain h | h := marked_join h
    exacts [.inl (.inl h), .inr (marked_left h c), .inl (.inr h), .inr (marked_right h c)]
  | Shape.cell k p q, y, h => by
    by_cases e : ∃ k, y = known (num k)
    · obtain ⟨k', rfl⟩ := e; exact (marked_orNum (x := Shape.cell k p q) (k := k') h).elim
    rw [Shape.join] at h; swap; · exact fun k e' => e ⟨k, e'⟩
    exact h.elim
theorem laid_out {k : ℕ} {f} (h : laid x k f = some z) : z.out = x := by rw [← Option.some.inj h]
theorem bare_marked : ∀ {c : Code} {t : Shape} {z : Laid} {v : Val}, lay bare a g c t = some z → t.Holds v →
    Marked T u z.out → Marked T u t ∨ T = num 0 := by
  intro c
  induction c with intro t z v h s q
  | id => exact .inl (laid_out h ▸ q)
  | fst => rw [laid_out h] at q; cases t; exacts [q.elim, .inl (.inl q), (marked_orNum q).elim, q.elim]
  | snd => rw [laid_out h] at q; cases t; exacts [q.elim, .inl (.inr q), (marked_orNum q).elim, q.elim]
  | num => rw [laid_out h] at q; exact q.elim
  | pair c c' ih ih' =>
    obtain ⟨x, y, hx, hy, h⟩ := lay_pair h
    rw [laid_out h] at q
    exact (marked_both q).elim (ih hx s) (ih' hy s)
  | comp c c' ih ih' =>
    obtain ⟨x, y, hx, hy, h⟩ := lay_comp h
    obtain ⟨p, -, l⟩ := bare_value (E := ⟨fun _ _ => pure (num 0), fun _ _ => .ret (num 0), 0, 0⟩) (w := fun _ => none) hx s
    rw [laid_out h] at q
    exact (ih hy l q).elim (ih' hx s) .inr
  | ite b c c' _ ih ih' =>
    obtain ⟨k, -, ⟨_, _, _, x, y, -, hx, hy, h⟩ | ⟨y, -, hy, h⟩ | ⟨x, -, hx, h⟩⟩ := lay_ite h <;> rw [laid_out h] at q
    exacts [(marked_join q).elim (ih hx s) (ih' hy s), ih' hy s q, ih hx s q]
  | op o =>
    obtain ⟨nc, ⟨_, _, -, -, h⟩ | h⟩ := lay_op h
    · rw [laid_out h] at q; exact q.elim
    have p := (sides' nc s).1
    unfold wired at h
    dsimp only at h
    split at h
    all_goals first | (rw [laid_out h] at q; exact (marked_bits q).elim) | cases h | skip
    split at h
    · next T' u' e =>
      split_ifs at h
      rw [laid_out h] at q
      rw [e] at p
      obtain ⟨k, l⟩ := long_key T'.size
      have z := get_deep l ▸ p.2 k
      cases u' with
      | table => exact .inr (q.1 ▸ z.1.symm)
      | node => exact z.elim
      | _ => exact q.elim
    · cases h
  | ask | keep => obtain ⟨_, e, -⟩ := lay_call h; cases e
  | _ => cases h
end
theorem tab_holds {τ : Laid} (h : lay bare a g c (φ.fill s) = some τ) (S : (φ.fill s).Holds s) : Whole τ.out ∧
    ∀ T u, τ.out = Shape.table T u → Kept.value E w c s = some T ∧ (Marked T u (φ.fill s) ∨ T = num 0) := by
  obtain ⟨x, e, p⟩ := bare_value (E := E) (w := w) h S
  exact ⟨fun T u q => by rw [q] at p ⊢; exact ⟨rfl, p.2⟩, fun T u q =>
    ⟨by rw [q] at p; rw [e, p.1], bare_marked h S (by rw [q]; exact ⟨rfl, rfl⟩)⟩⟩

theorem held_size : ∀ {t : Shape} {v : Val}, t.Holds v → v.size ≤ t.size
  | known _, _, h => (congrArg Val.size h).le | Shape.table .., _, h => (congrArg Val.size h.1).le | node .., num _, h => h.elim
  | node .., pair .., h => Nat.succ_le_succ (Nat.add_le_add (held_size h.1) (held_size h.2))
  | Shape.cell .., num _, h => le_max_of_le_left (Nat.succ_le_succ h)
  | Shape.cell .., pair .., h => le_max_of_le_right (Nat.succ_le_succ (Nat.add_le_add (held_size h.1) (held_size h.2)))
theorem size_whole : ∀ t : Shape, t.size ≤ t.whole
  | known _ => Nat.le_add_left .. | Shape.table .. => (Nat.le_add_right ..).trans (Nat.le_add_left ..)
  | node x y | Shape.cell _ x y => by
    have := size_whole x; have := size_whole y
    rw [Shape.size]
    simp only [Shape.whole, Shape.reads, Shape.text, Need.fst, Need.snd, Need.cut] at *; omega
theorem carry_of {c : ℕ → Shape} (z₀ : c 0 = known (num 0)) (h : ∀ m, ∃ r ∈ lay bare a g C.step
    (node (node (known (num m)) (bits 1088)) (node (c m) (known (num 0)))), r.out = node (c (m + 1)) r.out.right) (y : ℕ) :
    ∀ m, ∃ u ∈ C.kept E (fun _ => none) y (num 0) m, (c m).Holds u.1
  | 0 => ⟨_, rfl, z₀ ▸ rfl⟩
  | m + 1 => by
    obtain ⟨u, q, p⟩ := carry_of z₀ h y m
    obtain ⟨x, l, o⟩ := h m
    obtain ⟨v, r, p'⟩ := bare_value (E := E) (w := _root_.Cost.Kept.through m u.2 fun _ => none) l
      (v := pair (pair (num m) (num (y / 2 ^ (1088 * m) % 2 ^ 1088))) (pair u.1 (num 0)))
      ⟨⟨rfl, Nat.size_le.2 (Nat.mod_lt _ (by positivity))⟩, p, rfl⟩
    refine ⟨_, by rw [Chain.kept, Option.mem_def.1 q, Option.bind_some, r]; rfl, ?_⟩
    rw [o] at p'
    rcases v with _ | _
    exacts [p'.elim, p'.1]
theorem carry_holds (h : Chained below a g E C T M φ X n n' s) : C.r * (g + 1600) ≤ n ∧ ∃ c : ℕ → Shape, ∀ y m,
    ∃ u ∈ C.kept E (fun _ => none) y (num 0) m, (c m).Holds u.1 ∧ u.1.size ≤ 1200 ∧ (c m).reads .all ≤ 1200 := by
  obtain ⟨_, -, c, z₀, h, -⟩ := h
  refine ⟨let ⟨_, _, _, l⟩ := (h 0).2; (Nat.le_add_left ..).trans l, c, fun y m => ?_⟩
  obtain ⟨u, q, p⟩ := carry_of (E := E) z₀ (fun m => let ⟨x, l, o, _⟩ := (h m).2; ⟨x, l, o⟩) y m
  exact ⟨u, q, p, (held_size p).trans ((size_whole _).trans (h m).1), (Nat.le_add_right ..).trans (h m).1⟩
abbrev input (x y z : ℕ) (u s : Val) : Val := pair (pair (code (x.size, y.size, z.size)) (code (top x, top y, top z))) (pair u s)
theorem end_traced (S : (φ.fill s).Holds s) (h : Chained below a g E C T M φ X n n' s) {x y z : ℕ} (hv : (v, x, y, z) ∈ X)
    (long : blocks x + blocks y + blocks z ≠ 0) : ∃ τ t, Whole τ ∧ let L := lanes below a C.b C.r τ; let A := τ.value.getD (num 0)
    ∃ r ∈ lay L a g C.fin t, ∀ d, r.pre + ((trace L a g C.fin t d).map (Spot.price L a g)).sum ≤
        n' ((top x).size + (top y).size + (top z).size) (x.size + y.size + z.size) d ∧
      ∀ w w', T w → T w' → (∀ x y m Λ, Fit L (through A x y C.b m Λ w)) → (∀ x y m Λ, Fit L (through A x y C.b m Λ w')) →
      ∀ v' x' y' z', (v', x', y', z') ∈ X → x'.size = x.size → y'.size = y.size → z'.size = z.size →
      ∃ u ∈ C.kept E (fun _ => none) z (num 0) (blocks z), ∃ u' ∈ C.kept E (fun _ => none) z' (num 0) (blocks z),
        t.Holds (input x y z u.1 s) ∧ ((r.back d).2.Same (input x y z u.1 s) (input x' y' z' u'.1 s) →
        (∀ i t' o f, Spot.call i t' o f ∈ trace L a g C.fin t d → ∀ q, t'.Holds q →
          Option.Rel f.Same (through A x y C.b (blocks z) u.2 w (point i q)) (through A x' y' C.b (blocks z) u'.2 w' (point i q))) →
        ∀ o ∈ Kept.value E w M.ans (pair v s), ∀ o' ∈ Kept.value E w' M.ans (pair v' s), d.Same o o') := by
  obtain ⟨τ, lτ, c, z₀, h, link⟩ := h
  have W := (tab_holds (E := E) (w := fun _ => none) lτ S).1
  obtain ⟨⟨r, l, p⟩, go⟩ := link v x y z hv long
  refine ⟨τ.out, _, W, r, l, fun d => ⟨(Nat.add_le_add_left (trace_paid l d) _).trans (le_trans (by omega) (p d)),
    fun w w' t t' F F' v' x' y' z' hv' ex ey ez => ?_⟩⟩
  have same {x x' : ℕ} (e : x'.size = x.size) : blocks x' = blocks x ∧ (top x').size = (top x).size := by
    have b : blocks x' = blocks x := by simp only [blocks, e]
    have := size_top x; have := size_top x'; exact ⟨b, by omega⟩
  have lie {x' y' z' : ℕ} {u} (ex : x'.size = x.size) (ey : y'.size = y.size) (ez : z'.size = z.size)
      (q : C.kept E (fun _ => none) z' (num 0) (blocks z) = some u) : (node (node (known (code (x.size, y.size, z.size)))
      (node (bits (top x).size) (node (bits (top y).size) (bits (top z).size)))) (node (c (blocks z)) (φ.fill s))).Holds (input x' y' z' u.1 s) := by
    obtain ⟨u', q', p⟩ := carry_of (E := E) z₀ (fun m => let ⟨x, l, o, _⟩ := (h m).2; ⟨x, l, o⟩) z' (blocks z)
    obtain rfl : u = u' := Option.some.inj (q.symm.trans q')
    exact ⟨⟨by rw [ex, ey, ez]; rfl, bits_iff'.2 (same ex).2.le, bits_iff'.2 (same ey).2.le, bits_iff'.2 (same ez).2.le⟩, p, S⟩
  obtain ⟨u, q, e⟩ := go w t
  obtain ⟨u', q', e'⟩ := (link v' x' y' z' hv' (by rw [(same ex).1, (same ey).1, (same ez).1]; exact long)).2 w' t'
  rw [(same ez).1] at q' e'
  exact ⟨u, q, u', q', lie rfl rfl rfl q, fun sm N o ho o' ho' =>
    value_traced (F _ _ _ _) (F' _ _ _ _) (lanes_full W) l (lie rfl rfl rfl q) (lie ex ey ez q') sm N (e.trans ho) (e'.trans ho')⟩
theorem pick_traced {n : Need → ℕ} (S : (φ.fill s).Holds s) (h : Picked below a g E C T M φ X n s) :
    let L := lanes below a 0 0 (bits 0); let t := node (node (node (bits 3) (bits 3)) (bits 257)) (φ.fill s)
    ∃ r ∈ lay L a g C.fin t, ∀ d, r.pre + ((trace L a g C.fin t d).map (Spot.price L a g)).sum ≤ n d ∧
      ∀ w w', T w → T w' → Fit L (through (num 0) 0 0 0 0 0 w) → Fit L (through (num 0) 0 0 0 0 0 w') →
      ∀ v x y z v' x' y' z', (v, x, y, z) ∈ X → (v', x', y', z') ∈ X → z.size ≤ 257 → z'.size ≤ 257 → ∀ i i' : Fin 6 × Fin 5,
        (r.back d).2.Same (pair (pair (code i) (num z)) s) (pair (pair (code i') (num z')) s) →
        (∀ j t' o f, Spot.call j t' o f ∈ trace L a g C.fin t d → ∀ q, t'.Holds q →
          Option.Rel f.Same (through (num 0) 0 0 0 0 0 w (point j q)) (through (num 0) 0 0 0 0 0 w' (point j q))) →
        ∀ o ∈ Kept.value E w M.ans (pair v s), ∀ o' ∈ Kept.value E w' M.ans (pair v' s), d.Same (poly (code i) o) (poly (code i') o') := by
  obtain ⟨⟨r, l, p⟩, link⟩ := h
  refine ⟨r, l, fun d => ⟨(Nat.add_le_add_left (trace_paid l d) _).trans (p d),
    fun w w' t t' F F' v x y z v' x' y' z' hv hv' e e' i i' sm N o ho o' ho' => ?_⟩⟩
  have lie (i : Fin 6 × Fin 5) : (node (bits 3) (bits 3)).Holds (code i) :=
    ⟨bits_iff'.2 (Nat.size_le.2 (by have := i.1.isLt; omega)), bits_iff'.2 (Nat.size_le.2 (by have := i.2.isLt; omega))⟩
  exact value_traced (v := pair (pair _ _) _) (v' := pair (pair _ _) _) F F' (lanes_full nofun) l ⟨⟨lie i, bits_iff'.2 e⟩, S⟩
    ⟨⟨lie i', bits_iff'.2 e'⟩, S⟩ sm N ((link w t v x y z hv i).trans (by rw [Option.mem_def.1 ho]; rfl))
    ((link w' t' v' x' y' z' hv' i').trans (by rw [Option.mem_def.1 ho']; rfl))
end MoulinMajority.Counted.Kept.Sound
