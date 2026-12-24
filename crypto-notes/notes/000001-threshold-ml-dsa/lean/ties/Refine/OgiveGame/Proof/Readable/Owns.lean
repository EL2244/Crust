import Refine.OgiveGame.Proof.Readable.Needs
/-! # The inputs of the hash that each point reads, and that no other point reads -/
noncomputable section
namespace Refine.Ogive.Play.Reading
open Classical Finset Function Common
open Rust (le number fix le_length)
open _root_.Ogive (Point Use Hash below)
variable {f : Shape} {Y : Setup f}

/-- The names and further parts of the streams of a use. -/
inductive Uses : Use Y.Γ → Tag → List Bytes → Prop
  | nonce toss j p : j < 2 ^ 16 → p = [bits toss, le 2 j] → Uses (.nonce toss j) .tNonce p
  | first toss j r p : j < 2 ^ 16 → r < 1024 → p = [bits toss, le 2 j, le 2 r] → Uses (.nonce toss j) .tFirst p
  | round toss j r c p : j < 2 ^ 16 → r < 1024 → c < 6 → p = [bits toss, le 2 j, le 2 r, le 1 c] → Uses (.nonce toss j) .tRound p
  | pad toss j p : j < 2 ^ 16 → p = [bits toss, le 2 j] → Uses (.noise toss j) .tScorePad p
  | dither toss j p : j < 2 ^ 16 → p = [bits toss, le 2 j] → Uses (.noise toss j) .tDither p
  | accept j p : j < 2 ^ 16 → p = [le 2 j] → Uses (.accept j) .tAccept p
  | half d i p : p = [bits d, le 2 (i.val + 1)] → Uses (.half d i) .tHalf p
  | link j p : p = [le 2 (j.val + 1)] → Uses (.link j) .tLink p
  | hide d p : p = [bits d] → Uses (.stage d) .tHide p
  | cancel d p : p = [bits d] → Uses (.stage d) .tCancel p
  | zero d p : p = [bits d] → Uses (.stage d) .tZero p
  | row d p : p = [bits d] → Uses (.stage d) .tRow p
  | veil d k m p : k < 2 ^ 16 → m < 2 ^ 16 → p = [bits d, le 2 k, le 2 m] → Uses (.veil d k m) .tVeil p
  | cover lb p : p = [bits lb] → Uses (.cover lb) .tCover p
  | mate d j p : p = [bits d, le 2 (j.val + 1)] → Uses (.mate d j) .tMate p
  | fill d j x p : p = [bits d, le 2 (j.val + 1), bits x] → Uses (.fill d j x) .tFill p
/-- The points, and the cells of common keys. -/
abbrev Spot (Y : Setup f) := Point f Y.Γ ⊕ Finset Y.Party × Hash
inductive Owns (n : ℕ) : Spot Y → Tag → Form → List Bytes → Prop
  | pool S J r F p : _root_.Ogive.Seated f S → J < 2 ^ 16 → F = formOf f →
      p = [Y.gid, le 2 (seats S), le 2 J, le 2 0, [], joined r] →
      Owns n (.inl (.pool S J r)) .tPool F p
  | token pid a K i F p : a < 2 ^ 16 → K < 2 ^ 16 → F = formOf f →
      p = [Y.gid, bits pid, le 2 a, le 2 K, le 2 (i.val + 1)] →
      Owns n (.inl (.token pid a K i)) .tToken F p
  | commit pid a K i sd F p : a < 2 ^ 16 → K ≤ 64 → F = formOf f →
      p = [Y.gid, bits pid, le 2 a, le 2 K, le 2 (i.val + 1), bits sd] →
      Owns n (.inl (.commit pid a K i sd)) .tCommit F p
  | content pid S a K cm sum F p : _root_.Ogive.Seated f S → a < 2 ^ 16 → K ≤ 64 → sum = below K sum → F = formOf f →
      p = [Y.gid, bits pid, le 2 (seats S), le 2 a, le 2 K, joined cm, sumBytes K sum] →
      Owns n (.inl (.content pid S a K cm sum)) .tContent F p
  | list pid S G w mu places F p : _root_.Ogive.Seated f S → w < 2 ^ 8 → mu.length = 64 → (∀ x ∈ places, x.1 < 2 ^ 16) → F = formOf f →
      p = [Y.gid, bits pid, le 2 (seats S), le 2 (setOf G), le 2 w, mu] ++ places.flatMap (fun x => [le 2 x.1, bits x.2]) →
      Owns n (.inl (.list pid S G w mu places)) .tList F p
  | shift coin d k F p : k < 2 ^ 16 → F = formOf f → p = [joined coin, bits d, le 2 k] → Owns n (.inl (.shift coin d k)) .tShift F p
  | opened d coin F p : F = formOf f → p = [bits d, joined coin] → Owns n (.inl (.opened d coin)) .tOpened F p
  | stream key pid G x t more F p : Uses x t more → F = formOf f →
      p = [bits key, bits pid, le 2 (setOf G)] ++ more →
      Owns n (.inl (.stream key pid G x)) t F p
  | asked pb r id b s F p : s ≤ 64 → id.length = 16 → Asks n s r b → F = .three → p = [bits pb, id ++ b] → Owns n (.inl (.asked pb r)) .tAsked F p
  | stage d m kit cts F p : m < 2 ^ 16 → kit < 2 ^ 16 → cts.length ≤ 64 → (∀ c ∈ cts, c.length = 48) → F = .three →
      p = [bits d, le 2 m, le 2 kit, cts.flatten] →
      Owns n (.inl (.stage d m kit cts)) .tStage F p
  | claim d o c cl pc s F p : c < 2 ^ 16 → s ≤ 64 → (∀ e, o e = below s (o e)) → F = .three →
      p = [bits d, os s (o 0), os s (o 1), os s (o 2), le 2 c, le 8 (wordNat cl), le 8 (wordNat (pc 0)), le 8 (wordNat (pc 1)), le 8 (wordNat (pc 2))] →
      Owns n (.inl (.claim d o c cl pc)) .tClaim F p
  | call d k F p : k < 2 ^ 16 → F = .three → p = [bits d, le 2 k] → Owns n (.inl (.call d k)) .tCall F p
  | blind c lb F p : F = .three → p = [bits c, bits lb] → Owns n (.inl (.blind c lb)) .tBlind F p
  | mask pb i x F p : F = .three → p = [bits pb, le 2 (i.val + 1), bits x] → Owns n (.inl (.mask pb i x)) .tMask F p
  | across lk d F p : F = formOf f → p = [bits lk, bits d] → Owns n (.inl (.across lk d)) .tAcross F p
  | key lk d k b F p : k < 2 ^ 16 → F = formOf f → p = [bits lk, bits d, le 2 k, le 1 b.toNat] → Owns n (.inl (.key lk d k b)) .tKey F p
  | start lk d F p : F = formOf f → p = [bits lk, bits d] → Owns n (.inl (.start lk d)) .tStart F p
  | begin d G x y F p : F = formOf f →
      p = [bits d, le 2 (setOf G), bits x.1 ++ bits x.2 ++ bits y.1 ++ bits y.2] →
      Owns n (.inl (.begin d G x y)) .tBegin F p
  | chain ch b x F p : F = formOf f → p = [bits ch, le 1 b.toNat, bits x.1 ++ bits x.2] → Owns n (.inl (.chain ch b x)) .tChain F p
  | shows ch x F p : F = formOf f → p = [bits ch, bits x.1 ++ bits x.2] → Owns n (.inl (.shows ch x)) .tShow F p
  | body ch i x F p : F = formOf f → p = [bits ch, le 2 (i.val + 1), bits x] → Owns n (.inl (.body ch i x)) .tBody F p
  | slot ch y i x F p : F = formOf f → p = [bits ch, bits y, le 2 (i.val + 1), bits x] → Owns n (.inl (.slot ch y i x)) .tSlot F p
  | common G pid F p : F = formOf f →
      p = bits pid :: (Y.τ.parties.filter (¬ has (setOf G) ·)).map (fun u => seedName (single u)) →
      Owns n (.inr (G, pid)) .tCommon F p

theorem short_of {p : List Bytes} (h : ∀ x ∈ p, x.length ≤ 2 ^ 20) : Short p := fun x k => (h x k).trans_lt (by norm_num)
theorem Uses.short {x : Use Y.Γ} {t p} (h : Uses x t p) : ∀ y ∈ p, y.length ≤ 2 ^ 20 := by
  cases h <;> subst_vars <;> simp [bits_length]
theorem Owns.short (fit : Y.Fit) {n} {z : Spot Y} {t F p} (h : Owns n z t F p) : Short p := short_of <| by
  have g := fit.2
  have w : f.places ≤ 4 ∧ f.groups ≤ 4 := by rcases f with _ | _ | _ <;> decide
  cases h with
  | stream key pid G x t more F p u _ e => subst e; simpa [bits_length] using u.short
  | content pid S a K cm sum F p _ _ k => subst_vars; have := sumBytes_le fit k sum; simp [g]; omega
  | list pid S G w mu places F p _ _ m =>
    subst_vars
    simp only [List.mem_append, List.mem_flatMap]
    rintro x (h | ⟨y, -, h⟩) <;> revert x <;> simp [bits_length, g, m]
  | asked pb r id b s F p k l a => subst_vars; have := asks_le fit k a; simp [bits_length, l]; omega
  | stage d m kit cts F p _ _ k l => subst_vars; have := flat_length l; simp only [List.forall_mem_cons]; simp [bits_length, this]; omega
  | claim d o c cl pc s F p _ k => subst_vars; simp [bits_length, os_length k]; omega
  | common G pid F p => subst_vars; simp only [List.forall_mem_cons, List.forall_mem_map]; simp [seedName]
  | _ => subst_vars; simp [g] <;> omega
theorem Uses.one (fit : Y.Fit) {x x' : Use Y.Γ} {t p} (h : Uses x t p) (h' : Uses x' t p) : x = x' := by
  cases h <;> cases h' <;> subst_vars <;> rename_i e <;> simp only [List.cons.injEq, and_true, bits_inj, party_inj fit] at e <;>
    simp_all [two_inj]
theorem Uses.apart {x : Use Y.Γ} {t p} (h : Uses x t p) : t ∈ [Tag.tNonce, Tag.tFirst, Tag.tRound, Tag.tScorePad, Tag.tDither, Tag.tAccept, Tag.tHalf, Tag.tLink, Tag.tHide, Tag.tCancel, Tag.tZero, Tag.tRow, Tag.tVeil, Tag.tCover, Tag.tMate, Tag.tFill] := by
  cases h <;> decide
theorem small_inj {a b : ℕ} (ha : a ≤ 64) (hb : b ≤ 64) : le 2 a = le 2 b ↔ a = b := two_inj (by omega) (by omega)
theorem Owns.one (fit : Y.Fit) {n} {z z' : Spot Y} {t F F' p} (h : Owns n z t F p) (h' : Owns n z' t F' p) : z = z' := by
  cases h with
  | stream key pid G x t more F p u _ e =>
    cases h' with
    | stream key pid G x t more F p u' _ e' =>
      subst e
      simp only [List.cons_append, List.nil_append, List.cons.injEq, bits_inj, set_inj fit] at e'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e'
      rw [u.one fit u']
    | _ => exact absurd u.apart (by decide)
  | content pid S a K cm sum F p h1 h2 h3 h4 _ e =>
    cases h' with
    | stream _ _ _ _ _ _ _ _ u => exact absurd u.apart (by decide)
    | content _ _ _ _ _ _ _ _ k1 k2 k3 k4 _ e' =>
      subst e
      simp only [List.cons.injEq, bits_inj, joined_inj, seat_inj fit h1 k1, two_inj h2 k2, small_inj h3 k3, true_and, and_true] at e'
      obtain ⟨rfl, rfl, rfl, rfl, rfl, e⟩ := e'
      rw [sumBytes_inj fit h3 h4 k4 e]
  | list pid S G w mu places F p h1 h2 h3 h4 _ e =>
    cases h' with
    | stream _ _ _ _ _ _ _ _ u => exact absurd u.apart (by decide)
    | list _ _ _ _ _ _ _ _ k1 k2 k3 k4 _ e' =>
      subst e
      simp only [List.cons_append, List.nil_append, List.cons.injEq, bits_inj, seat_inj fit h1 k1, set_inj fit,
        two_inj (h2.trans (by norm_num)) (k2.trans (by norm_num)), true_and] at e'
      obtain ⟨rfl, rfl, rfl, rfl, rfl, e⟩ := e'
      rw [places_inj h4 k4 e]
  | asked pb r id b s F p h1 h2 h3 _ e =>
    cases h' with
    | stream _ _ _ _ _ _ _ _ u => exact absurd u.apart (by decide)
    | asked _ _ _ _ _ _ _ k1 k2 k3 _ e' =>
      subst e
      simp only [List.cons.injEq, bits_inj, and_true] at e'
      obtain ⟨rfl, e⟩ := e'
      obtain ⟨-, rfl⟩ := List.append_inj e (h2.trans k2.symm)
      rw [asks_inj fit h1 k1 h3 k3]
  | stage d m kit cts F p h1 h2 h3 h4 _ e =>
    cases h' with
    | stream _ _ _ _ _ _ _ _ u => exact absurd u.apart (by decide)
    | stage _ _ _ _ _ _ k1 k2 k3 k4 _ e' =>
      subst e
      simp only [List.cons.injEq, bits_inj, two_inj h1 k1, two_inj h2 k2, and_true] at e'
      obtain ⟨rfl, rfl, rfl, e⟩ := e'
      rw [flat_inj (by norm_num) h4 k4 e]
  | claim d o c cl pc s F p h1 h2 h3 _ e =>
    cases h' with
    | stream _ _ _ _ _ _ _ _ u => exact absurd u.apart (by decide)
    | claim _ o' _ _ pc' _ _ _ k1 k2 k3 _ e' =>
      subst e
      simp only [List.cons.injEq, bits_inj, two_inj h1 k1, word_inj, and_true] at e'
      obtain ⟨rfl, a, b, c, rfl, rfl, x, y, z⟩ := e'
      have eo : o = o' := funext fun g => os_inj fit h2 k2 (h3 g) (k3 g) (by rcases three_cases g with rfl | rfl | rfl <;> assumption)
      have ep : pc = pc' := funext fun g => by rcases three_cases g with rfl | rfl | rfl <;> assumption
      rw [eo, ep]
  | common G pid F p _ e =>
    cases h' with
    | stream _ _ _ _ _ _ _ _ u => exact absurd u.apart (by decide)
    | common _ _ _ _ _ e' =>
      subst e
      simp only [List.cons.injEq, bits_inj] at e'
      rw [e'.1, outside_inj fit e'.2]
  | _ =>
    cases h' with
    | stream _ _ _ _ _ _ _ _ u => exact absurd u.apart (by decide)
    | _ =>
      subst_vars
      rename_i e
      simp only [List.cons.injEq, and_true, true_and, bits_inj, joined_inj, party_inj fit, set_inj fit, bool_inj, pair_inj, four_inj] at e
      simp_all [two_inj, small_inj, seat_inj fit]
end Refine.Ogive.Play.Reading
