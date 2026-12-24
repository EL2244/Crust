import MoulinTables.Proof.Two.Engine.Law

/-! # The draw at the first appearance of a name -/
noncomputable section
namespace MoulinTables.Two.Run
open Common Common.KeyOnly Common.Negacyclic Finset Function Classical SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Two.Run.Frame Over
open MoulinCores.Circuits
open scoped ENNReal
namespace Laws
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}

/-- The attempt that fresh secrets give. -/
def attemptFrom (s : Pair) (known : Fin p.seeds → Piece p.row p.seeds) (w : ForAttempt F) : Attempt p.row p.seeds :=
  let x : Pair := (fun i => F.wide.value (w.1 i), fun i => F.narrow.value (w.2.1 i))
  let E := F.kit.coin w.2.2.2.2.2.1
  ⟨⟨known, w.2.2.1, ((fun i : Fin 256 => (product x s i : Ring p.row)) - ∑ U, (known U).1 - w.2.2.2.1.1,
    gainOf p s - ∑ U, (known U).2.1 - w.2.2.2.1.2.1,
    w.2.2.2.2.2.2.1 - E.1 - (∑ U, (known U).turn (w.2.2.1 U) + w.2.2.2.1.turn w.2.2.2.2.1))⟩, x, w.2.2.2.1, w.2.2.2.2.1, E, w.2.2.2.2.2.2.2⟩
theorem mean_attemptFrom (ok : F.Ok) (s known) (g : Attempt p.row p.seeds → ℝ≥0∞) :
    mean (unif _) (fun w => g (attemptFrom (F := F) s known w)) = mean (attemptDraw s known) g := by
  simp only [attemptDraw, mean_bind', mean_pure', Row.table, indep₂]
  rw [mean_unif_prod, unif_pi]
  refine Eq.trans ?_ (mean_each_map _ (fun _ => unif (Option (Fin F.wide.drawn) → Bit)) _ (fun _ => F.wide.value)
    (fun _ g => by rw [← ok.circuits.1.2, mean_map]) _)
  refine mean_congr _ fun x _ => ?_
  rw [mean_unif_prod, unif_pi]
  refine Eq.trans ?_ (mean_each_map _ (fun _ => unif (Option (Fin F.narrow.drawn) → Bit)) _ (fun _ => F.narrow.value)
    (fun _ g => by rw [← ok.circuits.2.1.2, mean_map]) _)
  refine mean_congr _ fun y _ => ?_
  rw [mean_unif_prod, ← ok.circuits.2.2.coin]
  refine mean_congr _ fun υ _ => ?_
  rw [mean_unif_prod]
  refine mean_congr _ fun h _ => ?_
  rw [mean_unif_prod]
  refine mean_congr _ fun d _ => ?_
  rw [mean_unif_prod, mean_map]
  refine mean_congr _ fun b _ => ?_
  rw [mean_unif_prod]; rfl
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
theorem gainOf_zero (i) : gainOf p 0 i = 0 := by
  have : ∀ c, gram 0 c = 0 := fun c => by
    have z {m : ℕ} (x : Vec m ℤ) : cross x 0 = 0 := by
      refine sum_eq_zero fun l _ => ?_
      have : conj (elt (0 : Vec m ℤ) l) = 0 := by funext i; simp [conj, elt]
      rw [this]; funext i; simp [mul]
    simp [gram, z]
  simp [gainOf, this]
/-- A piece with a given scaled form. -/
theorem scaled_ceil (m : ℕ) (v : Dial) :
    (scaled (2 ^ 22) ((((modulus m * v.val + 2 ^ 22 - 1) / 2 ^ 22 : ℕ) : Fm m), 0) : Dial) = v := by
  have h := ZMod.val_lt v
  have M : modulus m = 95041567 ∨ modulus m = 259106347 := by
    unfold modulus primes; split
    exacts [.inl (by decide), .inr (by decide)]
  have lt : (modulus m * v.val + 2 ^ 22 - 1) / 2 ^ 22 < modulus m := by
    rcases M with M | M <;> rw [M] <;> omega
  have : scaled (2 ^ 22) ((((modulus m * v.val + 2 ^ 22 - 1) / 2 ^ 22 : ℕ) : Fm m), 0) = v.val := by
    rw [scaled, ZMod.val_cast_of_lt lt, ZMod.val_zero]
    rcases M with M | M <;> rw [M] <;> omega
  rw [this, ZMod.natCast_zmod_val]
theorem keys_keyed (k : F.Streams) (υ : F.Rounds) (ck kk dd h) (a : F.Index) :
    Keyed C' (put' C' (withRounds k υ) (keyed C' k ck kk dd h)) a (ck a) (kk a) dd := by
  intro l
  refine ⟨fun n => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [own_put _ _ n (·.seed a l false)]; simp only [keyed, if_neg n]; exact sub_add_cancel ..
  · rw [own_put _ _ n (·.seed a l true)]; simp only [keyed, if_neg n]; exact sub_add_cancel ..
  · rw [own_put _ _ n (·.label a l)]; simp only [keyed, if_neg n]; exact sub_add_cancel ..
  · rw [own_put _ _ n (·.delta l)]; simp only [keyed, if_neg n]; exact sub_add_cancel ..
  · rw [own_put _ _ n (·.toss a (.inr (l, 0)))]; simp only [keyed, if_neg n]; exact sub_add_cancel ..
  · rw [sum_put _ _ (·.toss a (.inr (l, 1)))]; exact sub_add_cancel ..
  · rw [sum_put _ _ (·.toss a (.inr (l, 2)))]; exact sub_add_cancel ..
end Laws
open Laws

theorem lawTouch : LawTouch := by
  intro p F C C' s k ck kk dd ok t
  have ht (h υ) : t h υ = put' C' (withRounds k υ) h := pick_eq _ h
  simp only [ht]
  let e : Toss ≃ F.R.K × F.R.K := .ofBijective _ ok.coin
  let kp (a : F.Index) := spread (C' := C') fun U => (k U).1.piece a
  have left : (do pure (← unif (F.Sources × F.Values), ← unif F.Rounds) : PMF _) = unif (Old F) := ext_mean fun g => by
    simp only [mean_bind', mean_pure']; exact (mean_unif_prod g).symm
  rw [left]
  refine coupled_swap (swap C' k e) (swap_swap C' k e ok)
    (fun z => (fun a => attemptFrom s (kp a) (z.2.1 a), z.2.2, z.1.1, z.1.2 C')) (fun g => ?_) fun z => ?_
  · rw [mean_comm]
    simp only [mean_bind', mean_pure']
    rw [mean_unif_prod, unif_pi (α := ForAttempt F)]
    refine Eq.trans (mean_each_map _ (fun _ => unif (ForAttempt F)) _ (fun a => attemptFrom (F := F) s (kp a))
      (fun a g => mean_attemptFrom ok ..) _).symm (mean_congr _ fun x _ => ?_)
    rw [unif_pi (α := Toss)]
    refine mean_congr _ fun c _ => ?_
    refine Eq.trans ?_ (mean_unif_prod (α := F.Sources × F.Values) (β := F.Rounds) _).symm
    exact mean_congr _ fun h _ => (mean_at (S := Sets p.Party p.f) (β := F.Index → Piece p.row p.seeds) C' fun u =>
      g (fun i => attemptFrom s (kp i) (x i), c, h, u)).symm
  set υ := (swap C' k e z).1.2 with hυ
  set h' := keyed C' k ck kk dd (swap C' k e z).1.1 with hh'
  set c := copied C' k (fun a => attemptFrom s (kp a) (z.2.1 a)) z.1.1 (z.1.2 C') with hc
  have c1 : c.1 = υ := by
    funext U a
    show (if U = C' then z.1.2 C' a else _) = if U = C' then z.1.2 U a else _
    split_ifs with q
    · rw [q]
    · rfl
  have A : Alike (put' C' (withRounds k υ) h') (put' C' k (swap C' k e z).1.1) := alike k υ rfl rfl rfl rfl
  have B : Alike (put' C' (withRounds k υ) c.2) (put' C' k z.1.1) := alike k υ rfl rfl rfl rfl
  have B' : Alike (put' C' (withRounds k υ) z.1.1) (put' C' k z.1.1) := alike k υ rfl rfl rfl rfl
  have X (a) : nonceX (put' C' (withRounds k υ) h') a = (attemptFrom s (kp a) (z.2.1 a)).x := by
    simp only [nonceX, A.wide, A.narrow, swap_wide, swap_narrow]; rfl
  have R (a c) : (∑ U, (kp a U).1) c = rest C' k fun t => (t.piece a).1 c := by
    simp only [kp, spread_eq ok, Finset.sum_apply]; exact sum_known ok fun U => ((k U).1.piece a).1 c
  have R' (a c) : (∑ U, (kp a U).2.1) c = rest C' k fun t => (t.piece a).2.1 c := by
    simp only [kp, spread_eq ok, Finset.sum_apply]; exact sum_known ok fun U => ((k U).1.piece a).2.1 c
  have E (a c) : coverOf (put' C' (withRounds k υ) h') s a c = (attemptFrom s (kp a) (z.2.1 a)).reply.1 c := by
    simp only [coverOf, X]
    rw [sum_put _ _ fun t => (t.piece a).1 c]
    simp only [attemptFrom, Pi.sub_apply, R]
    exact (congrArg _ (add_comm ..)).trans (sub_add_eq_sub_sub ..)
  have G (a i) : Over.shown (put' C' (withRounds k υ) h') s (.gram a i) = (attemptFrom s (kp a) (z.2.1 a)).reply.2.1 i := by
    simp only [Over.shown]
    rw [sum_put _ _ fun t => (t.piece a).2.1 i]
    simp only [attemptFrom, Pi.sub_apply, R']
    exact (congrArg _ (add_comm ..)).trans (sub_add_eq_sub_sub ..)
  have known (a) : ∑ i, (kp a i).turn ((z.2.1 a).2.2.1 i) = rest C' (withRounds k υ) fun t => (t.piece a).turn (t.round a) := by
    rw [rest, ← sum_known ok fun U => ((withRounds k υ U).1.piece a).turn ((withRounds k υ U).1.round a)]
    refine sum_congr rfl fun i _ => congrArg₂ Piece.turn (spread_eq ok (fun U => (k U).1.piece a) i) ?_
    show _ = if _ then _ else _
    rw [if_neg (order C' ok i).2, gather_eq ok _ (order C' ok i).2]; simp
  have D (a s') : Over.shown (put' C' (withRounds k υ) h') s' (.difference a) = (attemptFrom s (kp a) (z.2.1 a)).reply.2.2 := by
    simp only [Over.shown, A.root, A.coin, swap_coin]
    rw [swap_number, sum_put _ _ fun t => (t.piece a).turn (t.round a), ← known, add_comm (Piece.turn _ _)]; rfl
  rw [c1]
  refine ⟨rfl, ⟨put_known _ _ _, funext fun y => ?_⟩, fun a => ⟨?_, ?_, keys_keyed k υ ck kk dd _ a⟩⟩
  · cases y with
    | square r => simp only [Over.shown, A.root, B.root, swap_root, square_turn]
    | lifted l =>
      have two : ∀ x y z : Bit, y + (z + x + y) = x + z := by decide
      simp only [Over.shown, A.root, B.root, A.lifted, B.lifted, swap_parity, swap_lifted, wanted]
      exact two ..
    | cover a i =>
      refine congrArg (fun v : Ring p.row => ((v.val : ℕ) : ZMod (2 ^ (p.row.wideTop.val + 1)))) ?_
      rw [E]
      simp only [coverOf, product_zero]
      rw [sum_put _ _ fun t => (t.piece a).1 i]
      show _ = ((0 : ℤ) : Ring p.row) - ((-(attemptFrom s (kp a) (z.2.1 a)).reply.1 - ∑ U with U ≠ C', ((k U).1.piece a).1) i +
        rest C' k fun t => (t.piece a).1 i)
      simp only [Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, rest]; push_cast; ring
    | gram a i =>
      rw [G]
      simp only [Over.shown, gainOf_zero]
      rw [sum_put _ _ fun t => (t.piece a).2.1 i]
      show _ = (0 : Fp) - ((-(attemptFrom s (kp a) (z.2.1 a)).reply.2.1 - ∑ U with U ≠ C', ((k U).1.piece a).2.1) i +
        rest C' k fun t => (t.piece a).2.1 i)
      simp only [Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, rest]; ring
    | difference a =>
      rw [D]
      simp only [Over.shown, B.root, B.coin]
      rw [sum_put _ _ fun t => (t.piece a).turn (t.round a)]
      have m : (c.2.1.piece a).turn (c.2.1.round a) =
          opening (C' := C') (fun U => if U = C' then z.1.1 else withRounds k c.1 U) a - (attemptFrom s (kp a) (z.2.1 a)).reply.2.2 :=
        scaled_ceil _ _
      have o : opening (C' := C') (fun U => if U = C' then z.1.1 else withRounds k c.1 U) a =
          (number fun b => parity (rootOf (put' C' k z.1.1) (.cell a b)) : ℕ) - ((F.kit.coin (coinBits (put' C' k z.1.1) a)).1 : ℕ) -
            (rest C' (withRounds k υ) fun t => (t.piece a).turn (t.round a)) := by
        rw [c1, ← B'.root, ← B'.coin, ← rest_put (withRounds k υ) z.1.1]; rfl
      rw [m, o]; ring
    | _ => rfl
  · have q : coverOf (put' C' (withRounds k υ) h') s a = (attemptFrom s (kp a) (z.2.1 a)).reply.1 := funext (E a)
    have q' : (fun i => Over.shown (put' C' (withRounds k υ) h') s (.gram a i)) = (attemptFrom s (kp a) (z.2.1 a)).reply.2.1 := funext (G a)
    rw [attemptOf, q, q', D, X, put_self, A.coin, swap_coin, sum_put _ _ (·.μ a),
      spread_congr (g' := fun U => (k U).1.piece a) fun U n => by rw [put', if_neg n]; rfl,
      spread_congr (g := fun U => (put' C' (withRounds k υ) h' U).1.round a) (g' := gather (C' := C') (z.2.1 a).2.2.1) fun U n => by
        rw [put', if_neg n]; exact if_neg n, spread_gather ok]
    exact congrArg (Attempt.mk _ _ _ _ _) (sub_add_cancel ..).symm
  · rw [tossOf, sum_put _ _ (·.toss a (.inl false)), sum_put _ _ (·.toss a (.inl true))]
    exact Prod.ext (sub_add_cancel ..).symm (sub_add_cancel ..).symm

end MoulinTables.Two.Run
