import MoulinTables.Proof.Engine.Law

/-! # The draw at the first appearance of a name -/
noncomputable section
namespace MoulinTables.Run
open Common Common.KeyOnly Common.Negacyclic Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over
open MoulinCores.Circuits
open scoped ENNReal
namespace Laws
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}

/-- The nonce and the kit that fresh secrets give. -/
def nonceFrom (s : Pair) (known : Fin p.seeds → Fin 256 → Short) (w : ForNonce F) : Nonce p.seeds :=
  let x : Pair := (fun i => F.wide.value (w.1 i), fun i => F.narrow.value (w.2.1 i))
  ⟨⟨known, (fun i => (product x s i : Short)) - ∑ U, known U - w.2.2.1⟩, x, w.2.2.1, w.2.2.2⟩
def kitFrom (known : Fin p.seeds → Fp) (w : ForKit F) : Kit p.seeds :=
  let E := F.kit.coin w.2.2.1
  ⟨⟨fun U => (known U, w.1 U), w.2.2.2 - E.1 - scaledSum (fun U => (known U, w.1 U)) w.2.1⟩, w.2.1, E⟩
theorem mean_nonceFrom (ok : F.Ok) (s known) (g : Nonce p.seeds → ℝ≥0∞) :
    mean (unif _) (fun w => g (nonceFrom (F := F) s known w)) = mean (nonceDraw s known) g := by
  simp only [nonceDraw, mean_bind', mean_pure', Row.table, indep₂]
  rw [mean_unif_prod, unif_pi]
  refine Eq.trans ?_ (mean_each_map _ (fun _ => unif (Option (Fin F.wide.drawn) → Bit)) _ (fun _ => F.wide.value)
    (fun _ g => by rw [← ok.circuits.1.2, mean_map]) _)
  refine mean_congr _ fun x _ => ?_
  rw [mean_unif_prod, unif_pi]
  refine Eq.trans ?_ (mean_each_map _ (fun _ => unif (Option (Fin F.narrow.drawn) → Bit)) _ (fun _ => F.narrow.value)
    (fun _ g => by rw [← ok.circuits.2.1.2, mean_map]) _)
  refine mean_congr _ fun y _ => ?_
  rw [mean_unif_prod]; rfl
theorem mean_kitFrom (ok : F.Ok) (known) (g : Kit p.seeds → ℝ≥0∞) :
    mean (unif _) (fun w => g (kitFrom (F := F) known w)) = mean (kitDraw known) g := by
  simp only [kitDraw, mean_bind', mean_pure']
  rw [mean_unif_prod, ← ok.circuits.2.2.coin]
  refine mean_congr _ fun x _ => ?_
  rw [mean_unif_prod]
  refine mean_congr _ fun y _ => ?_
  rw [mean_unif_prod, mean_map]; rfl
theorem mean_at {S β : Type} [Fintype S] [DecidableEq S] [Fintype β] [Nonempty β] (c : S) (g : β → ℝ≥0∞) :
    mean (unif (S → β)) (fun υ => g (υ c)) = mean (unif β) g := by
  have := mean_map (unif (S → β)) (Equiv.funSplitAt c β) fun y => g y.1
  rw [unif_map_equiv, mean_unif_prod] at this
  simp only [mean_const] at this
  exact this.symm
theorem product_zero (x : Pair) (c) : product x 0 c = 0 := by
  have z {m : ℕ} (x : Vec m ℤ) : cross x 0 = 0 := by
    refine sum_eq_zero fun l _ => ?_
    have : conj (elt (0 : Vec m ℤ) l) = 0 := by funext i; simp [conj, elt]
    rw [this]; funext i; simp [mul]
  simp [product, z]
/-- A piece with a given scaled form. -/
theorem scaled_ceil (v : Dial) : (scaled ((((prime * v.val + 2 ^ 22 - 1) / 2 ^ 22 : ℕ) : Fp), 0) : Dial) = v := by
  have h := ZMod.val_lt v
  have lt : (prime * v.val + 2 ^ 22 - 1) / 2 ^ 22 < prime := by
    simp only [prime, Common.q] at *; omega
  have : scaled ((((prime * v.val + 2 ^ 22 - 1) / 2 ^ 22 : ℕ) : Fp), 0) = v.val := by
    rw [scaled, ZMod.val_cast_of_lt lt, ZMod.val_zero]
    simp only [prime, Common.q] at *; omega
  rw [this, ZMod.natCast_zmod_val]
theorem keys_keyed (k : F.Streams) (υ : F.Rounds) (ck kk h) (a : F.Index) :
    Keys C' (put' C' (withRounds k υ) (keyed C' k ck kk h)) a (ck a) (kk a) := by
  intro l
  refine ⟨fun n => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [own_put _ _ n (·.seed a l false)]; simp only [keyed, if_neg n]; exact sub_add_cancel ..
  · rw [own_put _ _ n (·.seed a l true)]; simp only [keyed, if_neg n]; exact sub_add_cancel ..
  · rw [own_put _ _ n (·.guard a l false)]; simp only [keyed, if_neg n]; exact sub_add_cancel ..
  · rw [own_put _ _ n (·.toss a (.inr (l, 0)))]; simp only [keyed, if_neg n]; exact sub_add_cancel ..
  · rw [sum_put _ _ (·.guard a l true)]; exact sub_add_cancel ..
  · rw [sum_put _ _ (·.toss a (.inr (l, 1)))]; exact sub_add_cancel ..
  · rw [sum_put _ _ (·.toss a (.inr (l, 2)))]; exact sub_add_cancel ..
end Laws
open Laws

theorem lawTouch : LawTouch := by
  intro p F C C' s k ck kk ok t
  have ht (h υ) : t h υ = put' C' (withRounds k υ) h := pick_eq _ h
  simp only [ht]
  let e : Toss ≃ F.R.K × F.R.K := .ofBijective _ ok.coin
  let kr (a : F.Index) := spread (C' := C') fun U => (k U).1.r a
  let km (a : F.Index) := spread (C' := C') fun U => (k U).1.mask a
  have left : (do pure (← unif (F.Sources × F.Values), ← unif F.Rounds) : PMF _) = unif (Old F) := ext_mean fun g => by
    simp only [mean_bind', mean_pure']; exact (mean_unif_prod g).symm
  rw [left]
  refine coupled_swap (swap C' k e) (swap_swap C' k e ok)
    (fun z => (fun a => nonceFrom s (kr a) (z.2.1 a), fun a => kitFrom (km a) (z.2.2.1 a), z.2.2.2, z.1.1, z.1.2 C')) (fun g => ?_) fun z => ?_
  · rw [mean_comm]
    simp only [mean_bind', mean_pure']
    rw [mean_unif_prod, unif_pi (α := ForNonce F)]
    refine Eq.trans (mean_each_map _ (fun _ => unif (ForNonce F)) _ (fun a => nonceFrom (F := F) s (kr a)) (fun a g => mean_nonceFrom ok ..) _).symm (mean_congr _ fun x _ => ?_)
    rw [mean_unif_prod, unif_pi (α := ForKit F)]
    refine Eq.trans (mean_each_map _ (fun _ => unif (ForKit F)) _ (fun a => kitFrom (F := F) (km a)) (fun a g => mean_kitFrom ok ..) _).symm (mean_congr _ fun y _ => ?_)
    rw [unif_pi (α := Toss)]
    refine mean_congr _ fun c _ => ?_
    refine Eq.trans ?_ (mean_unif_prod (α := F.Sources × F.Values) (β := F.Rounds) _).symm
    exact mean_congr _ fun h _ => (mean_at (S := Sets p.Party p.f) (β := F.Index → Fp) C' fun u =>
      g (fun i => nonceFrom s (kr i) (x i), fun i => kitFrom (km i) (y i), c, h, u)).symm
  set υ := (swap C' k e z).1.2 with hυ
  set h' := keyed C' k ck kk (swap C' k e z).1.1 with hh'
  set c := copied C' k (fun a => nonceFrom s (kr a) (z.2.1 a)) (fun a => kitFrom (km a) (z.2.2.1 a)) z.1.1 (z.1.2 C') with hc
  have c1 : c.1 = υ := by
    funext U a
    show (if U = C' then z.1.2 C' a else _) = if U = C' then z.1.2 U a else _
    split_ifs with q
    · rw [q]
    · rfl
  have A : Alike (put' C' (withRounds k υ) h') (put' C' k (swap C' k e z).1.1) := alike k υ rfl rfl rfl rfl
  have B : Alike (put' C' (withRounds k υ) c.2) (put' C' k z.1.1) := alike k υ rfl rfl rfl rfl
  have B' : Alike (put' C' (withRounds k υ) z.1.1) (put' C' k z.1.1) := alike k υ rfl rfl rfl rfl
  have X (a) : nonceX (put' C' (withRounds k υ) h') a = (nonceFrom s (kr a) (z.2.1 a)).x := by
    simp only [nonceX, A.wide, A.narrow, swap_wide, swap_narrow]; rfl
  have R (a c) : (∑ U, kr a U) c = rest C' k (·.r a c) := by
    simp only [kr, spread_eq ok, Finset.sum_apply]; exact sum_known ok fun U => (k U).1.r a c
  have E (a c) : Over.shown (put' C' (withRounds k υ) h') s (.cover a c) = (nonceFrom s (kr a) (z.2.1 a)).reply c := by
    simp only [Over.shown, X]
    rw [sum_put _ _ (·.r a c)]
    simp only [nonceFrom, Pi.sub_apply, R]
    exact (congrArg _ (add_comm ..)).trans (sub_add_eq_sub_sub ..)
  have known (a) : ∑ i, scaled (km a i, (z.2.2.1 a).1 i) = rest C' (withRounds k υ) fun t => scaled (t.mask a, t.round a) := by
    rw [rest, ← sum_known ok fun U => scaled ((withRounds k υ U).1.mask a, (withRounds k υ U).1.round a)]
    refine sum_congr rfl fun i _ => congrArg scaled (Prod.ext (spread_eq ok (fun U => (k U).1.mask a) i) ?_)
    show _ = if _ then _ else _
    rw [if_neg (order C' ok i).2, gather_eq ok _ (order C' ok i).2]; simp
  have D (a s') : Over.shown (put' C' (withRounds k υ) h') s' (.difference a) = (kitFrom (km a) (z.2.2.1 a)).reply := by
    simp only [Over.shown, A.root, A.coin, swap_coin]
    rw [swap_number, sum_put _ _ fun t => scaled (t.mask a, t.round a), ← known, add_comm (scaled _)]; rfl
  rw [c1]
  refine ⟨rfl, ⟨put_known _ _ _, funext fun y => ?_⟩, fun a => ⟨?_, ?_, ?_, keys_keyed k υ ck kk _ a⟩⟩
  · cases y with
    | square r => simp only [Over.shown, A.root, B.root, swap_root, square_turn]
    | lifted l =>
      have two : ∀ x y z : Bit, y + (z + x + y) = x + z := by decide
      simp only [Over.shown, A.root, B.root, A.lifted, B.lifted, swap_parity, swap_lifted, wanted]
      exact two ..
    | cover a i =>
      rw [E]
      simp only [Over.shown, product_zero]
      rw [sum_put _ _ (·.r a i)]
      show _ = ((0 : ℤ) : Short) - ((-(nonceFrom s (kr a) (z.2.1 a)).reply - ∑ U with U ≠ C', (k U).1.r a) i + rest C' k (·.r a i))
      simp only [Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, rest]; push_cast; ring
    | difference a =>
      rw [D]
      simp only [Over.shown, B.root, B.coin]
      rw [sum_put _ _ fun t => scaled (t.mask a, t.round a), Nat.cast_add]
      have m : (scaled (c.2.1.mask a, c.2.1.round a) : Dial) =
          opening (C' := C') (fun U => if U = C' then z.1.1 else withRounds k c.1 U) a - (kitFrom (km a) (z.2.2.1 a)).reply := scaled_ceil _
      have o : opening (C' := C') (fun U => if U = C' then z.1.1 else withRounds k c.1 U) a =
          (number fun b => parity (rootOf (put' C' k z.1.1) (.cell a b)) : ℕ) - ((F.kit.coin (coinBits (put' C' k z.1.1) a)).1 : ℕ) -
            (rest C' (withRounds k υ) fun t => scaled (t.mask a, t.round a) : ℕ) := by
        rw [c1, ← B'.root, ← B'.coin, ← rest_put (withRounds k υ) z.1.1]; rfl
      rw [m, o]; ring
    | _ => rfl
  · have q : (fun c => Over.shown (put' C' (withRounds k υ) h') s (.cover a c)) = (nonceFrom s (kr a) (z.2.1 a)).reply := funext (E a)
    rw [nonceOf, q, X, put_self, sum_put _ _ (·.μ a), spread_congr (g' := fun U => (k U).1.r a) fun U n => by rw [put', if_neg n]; rfl]
    exact congrArg (Nonce.mk _ _ _) (sub_add_cancel ..).symm
  · rw [kitOf, D, put_self, A.coin, swap_coin, spread_congr (g' := fun U => (k U).1.mask a) fun U n => by rw [put', if_neg n]; rfl,
      spread_congr (g := fun U => (put' C' (withRounds k υ) h' U).1.round a) (g' := gather (C' := C') (z.2.2.1 a).1) fun U n => by
        rw [put', if_neg n]; exact if_neg n, spread_gather ok]
    rfl
  · rw [tossOf, sum_put _ _ (·.toss a (.inl false)), sum_put _ _ (·.toss a (.inl true))]
    exact Prod.ext (sub_add_cancel ..).symm (sub_add_cancel ..).symm

end MoulinTables.Run
