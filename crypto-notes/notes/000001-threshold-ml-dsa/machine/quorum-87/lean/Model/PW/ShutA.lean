import Model.PW.Stmt
import Model.PF.Prod
/-! Uniform streams hide the texts of all eight strings at once. -/
namespace E2E.PW.Su
open MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2

def xF (w : Nat → Nat) (y : Y) : Y := fun i => Fin.ofNat 256 (w i ^^^ (y i).val)
theorem xF_val {w : Nat → Nat} (h : ∀ i, w i < 2 ^ 8) (y : Y) (i : Fin 64) : (xF w y i).val = w i ^^^ (y i).val :=
  Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (h i) (show (y i).val < 2 ^ 8 from (y i).isLt))
def mask (w : Nat → Nat → Nat) : Nat → List Y → List Y
  | _, [] => []
  | o, y :: l => xF (w o) y :: mask w (o + 1) l
theorem mask_law {w : Nat → Nat → Nat} (h : ∀ c i, w c i < 2 ^ 8) (n : Nat) : ∀ (o : Nat) (G : List Y → Rat),
    (iid (unifT Y) n).E (fun l => G (mask w o l)) = (iid (unifT Y) n).E G := by
  induction n with
  | zero => intro o G; simp only [iid, E_pure, mask]
  | succ n ih =>
    intro o G
    simp only [iid, E_bind, E_map, mask]
    refine (E_congr _ fun y => ih (o + 1) fun l => G (xF (w o) y :: l)).trans ?_
    refine PF.unifT_inj (xF (w o)) (fun a b e => funext fun i => Fin.ext ?_) fun y => (iid (unifT Y) n).E fun l => G (y :: l)
    have := congrArg (fun z : Y => w o i ^^^ (z i).val) e
    simp only [xF_val (h o)] at this
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using this
theorem mask_drop (w : Nat → Nat → Nat) : ∀ (a o : Nat) (l : List Y), (mask w o l).drop a = mask w (o + a) (l.drop a)
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | a + 1, o, _ :: l => by
    show (mask w (o + 1) l).drop a = mask w (o + (a + 1)) (l.drop a)
    rw [mask_drop w a, Nat.add_assoc, Nat.add_comm 1 a]
theorem mask_take (w : Nat → Nat → Nat) : ∀ (a o : Nat) (l : List Y), (mask w o l).take a = mask w o (l.take a)
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | a + 1, o, y :: l => congrArg (xF (w o) y :: ·) (mask_take w a (o + 1) l)
theorem zip_app {α β γ : Type} (f : α → β → γ) (a b : List β) (t : List α) :
    List.zipWith f t (a ++ b) = List.zipWith f (t.take a.length) a ++ List.zipWith f (t.drop a.length) b := by
  induction a generalizing t with
  | nil => simp
  | cons x a ih => cases t with
    | nil => simp
    | cons y t => simp [ih]
theorem getD_drop (t : Bytes) (a n : Nat) : (t.drop a).getD n 0 = t.getD (a + n) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
theorem xor3 (a b c : Nat) : a ^^^ c = b ^^^ (a ^^^ b ^^^ c) := by
  rw [Nat.xor_comm a b, Nat.xor_assoc b a c, ← Nat.xor_assoc b b, Nat.xor_self, Nat.zero_xor]
theorem xor_head {w : Nat → Nat} (h : ∀ i, w i < 2 ^ 8) {t t' : Bytes} (e : t'.length = t.length)
    (hw : ∀ i, i < 64 → w i = t.getD i 0 ^^^ t'.getD i 0) (y : Y) :
    List.zipWith (· ^^^ ·) (t.take 64) (bytesOf y) = List.zipWith (· ^^^ ·) (t'.take 64) (bytesOf (xF w y)) := by
  refine List.ext_getElem (by simp [bytesOf, e]) fun m h1 h2 => ?_
  have hm : m < t.length ∧ m < 64 := by simp [bytesOf] at h1; omega
  have a := xF_val h y ⟨m, hm.2⟩
  have b := hw m hm.2
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm.1, List.getElem?_eq_getElem (e ▸ hm.1 : m < t'.length)] at b
  simp only [List.getElem_zipWith, List.getElem_take, bytesOf, List.getElem_map, List.getElem_finRange]
  refine Eq.trans ?_ (congrArg (t'[m]'(e ▸ hm.1) ^^^ ·) a.symm)
  show _ = _ ^^^ (w m ^^^ _)
  rw [b]
  exact xor3 ..
theorem xor_mask {w : Nat → Nat → Nat} (h : ∀ c i, w c i < 2 ^ 8) (l : List Y) : ∀ (o : Nat) (t t' : Bytes), t'.length = t.length →
    (∀ c, c < l.length → ∀ i, i < 64 → w (o + c) i = t.getD (64 * c + i) 0 ^^^ t'.getD (64 * c + i) 0) → xorY t l = xorY t' (mask w o l) := by
  induction l with
  | nil => intro o t t' _ _; simp [xorY, mask]
  | cons y l ih =>
    intro o t t' e hw
    have b64 : ∀ y : Y, (bytesOf y).length = 64 := fun y => by simp [bytesOf]
    have a := ih (o + 1) (t.drop 64) (t'.drop 64) (by rw [List.length_drop, List.length_drop, e]) fun c hc i hi => by
      have := hw (c + 1) (Nat.succ_lt_succ hc) i hi
      rw [getD_drop, getD_drop, show 64 + (64 * c + i) = 64 * (c + 1) + i by omega, show o + 1 + c = o + (c + 1) by omega]
      exact this
    have b := xor_head (h o) e (fun i hi => by have := hw 0 (Nat.succ_pos _) i hi; rwa [Nat.mul_zero, Nat.zero_add] at this) y
    unfold xorY at a ⊢
    simp only [mask, List.flatMap_cons, zip_app, b64]
    rw [a, b]
theorem getD_lt {t : Bytes} (h : ∀ x ∈ t, x < 256) (n : Nat) : t.getD n 0 < 2 ^ 8 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : t[n]? with
  | none => decide
  | some x => exact h x (List.mem_of_getElem? e)
/-- The strings of the texts t under l are those of t' under l'. -/
def Same (t t' : Nat → Bytes) (l l' : List Y) : Prop := ∀ u, u < 8 → xorY (t u) (slice u l) = xorY (t' u) (slice u l')
def useAt (c : Nat) : Nat × Nat := if c < 510 then (c / 85, c % 85) else (6 + (c - 510) / 268, (c - 510) % 268)
theorem hide {t t' : Nat → Bytes} (h : ∀ u, ∀ x ∈ t u, x < 256) (h' : ∀ u, ∀ x ∈ t' u, x < 256) (e : ∀ u, (t' u).length = (t u).length)
    (n : Nat) (G G' : List Y → Rat) (hG : ∀ l l', Same t t' l l' → G l ≤ G' l') : (iid (unifT Y) n).E G ≤ (iid (unifT Y) n).E G' := by
  let w := fun c i => (t (useAt c).1).getD (64 * (useAt c).2 + i) 0 ^^^ (t' (useAt c).1).getD (64 * (useAt c).2 + i) 0
  have hw : ∀ c i, w c i < 2 ^ 8 := fun c i => Nat.xor_lt_two_pow (getD_lt (h _) _) (getD_lt (h' _) _)
  rw [← mask_law hw n 0 G']
  refine E_mono _ fun l => hG _ _ fun u hu => ?_
  unfold slice
  split
  · next c =>
    rw [mask_drop, mask_take]
    refine xor_mask hw _ _ _ _ (e u) fun a ha i _ => ?_
    have : a < 85 := Nat.lt_of_lt_of_le ha (List.length_take_le ..)
    have q : useAt (0 + 85 * u + a) = (u, a) := by unfold useAt; rw [if_pos (by omega)]; exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    simp only [w, q]
  · next c =>
    rw [mask_drop, mask_take]
    refine xor_mask hw _ _ _ _ (e u) fun a ha i _ => ?_
    have : a < 268 := Nat.lt_of_lt_of_le ha (List.length_take_le ..)
    have q : useAt (0 + (510 + 268 * (u - 6)) + a) = (u, a) := by
      unfold useAt; rw [if_neg (by omega)]; exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    simp only [w, q]

end E2E.PW.Su
