import Rep3.Protocol.Tape
import Rep3.Protocol.Paths
/-! The program's coins are uniform, although where they lie in the streams depends on earlier coins. -/
namespace Faest.Rep3.Three
namespace Coins
open Paths

theorem follow_run (c m i next s) : follow (.step i next) ((Listing.step i next).run c m s).opened =
    i :: follow (next (readBits i.opens s)) ((next (readBits i.opens s)).run c m (i.run c m s)).opened := by
  have l : (readBits i.opens s).length = i.opens.length := List.length_map _
  simp only [follow, Listing.run, fit_append l, List.drop_left' l]

theorem run_eq {c c' : Nat → Bool} (m) (L : Listing) (s)
    (h : ∀ a j b b', follow L (L.run c m s).opened = a ++ .coin j :: b → follow L (L.run c' m s).opened = a ++ .coin j :: b' → c j = c' j) :
    L.run c m s = L.run c' m s := by
  induction L generalizing s with
  | done => rw [Listing.run, Listing.run]
  | step i next ih =>
    rw [follow_run, follow_run] at h
    have e : i.run c m s = i.run c' m s := by
      cases i <;> simp only [Instr.run]
      rw [h [] _ _ _ rfl rfl]
    rw [e] at h
    simp only [Listing.run, e, ih _ _ fun a j b b' x y => h (i :: a) j b b' (congrArg _ x) (congrArg _ y)]

variable (I : Inst) {o : Bits} {r j : Nat} {G : Subfield}

theorem coin_place (e : opAt (I.C.path I.P.inputs o) r = .random (.coin j) G) : G = .F2 ∧ j < I.P.coins ∧
    ∃ a b, follow I.C.listing o = a ++ .coin j :: b ∧ r = pos I.C.settings I.P.inputs a ∧ .coin j ∉ a := by
  have := place I.C.settings I.P.inputs _ (lt_of_random e)
  rw [← Choice.path, e] at this
  obtain ⟨a, _, b, x, y, ⟨_, rfl, ⟨⟩, g⟩ | ⟨_, _, ⟨⟩⟩⟩ := this
  have := (I.valid.listing.wellFormed _ (follow_branch _ o)).allowed _ _ _ x
  exact ⟨g, this.1, a, b, x, y, this.2⟩

theorem coin_unique {r' G'} (e : opAt (I.C.path I.P.inputs o) r = .random (.coin j) G)
    (e' : opAt (I.C.path I.P.inputs o) r' = .random (.coin j) G') : r = r' := by
  obtain ⟨_, _, a, b, x, rfl, n⟩ := coin_place I e
  obtain ⟨_, _, a', b', x', rfl, n'⟩ := coin_place I e'
  rcases List.append_eq_append_iff.1 (x.symm.trans x') with ⟨_ | _, rfl, h⟩ | ⟨_ | _, rfl, h⟩
  · simp
  · cases h; simp at n'
  · simp
  · cases h; simp at n

theorem reads (o j) : bitsRead (I.C.path I.P.inputs o) j ≤ I.B := I.path_reads (o, []) j

theorem coin_value {a b} (x : follow I.C.listing o = a ++ .coin j :: b) (coins) (σ : BitVec I.B) :
    let n := bitsRead (I.C.settings.path I.P.inputs a)
    (setCoins (I.C.path I.P.inputs o) I.c I.known coins σ).getLsbD (n (I.c + 2)) =
      (coins j ^^ I.known I.c (n I.c) ^^ I.known (I.c + 1) (n (I.c + 1))) := by
  have e : opAt (I.C.path I.P.inputs o) (pos I.C.settings I.P.inputs a) = .random (.coin j) .F2 := by
    rw [Choice.path, x]; exact opAt_pos _ _ a (.coin j) b (k := 0) Nat.one_pos
  have f (j) : offset (I.C.path I.P.inputs o) j (pos I.C.settings I.P.inputs a) .main = bitsRead (I.C.settings.path I.P.inputs a) j := by
    rw [offset, Choice.path, x, take_pos]; rfl
  simpa only [f] using setCoins_at (c := I.c) (known := I.known) (coins := coins) (reads I o _) σ e

open Classical in
/-- What `setCoins` overwrites, and the coins that it does not use. -/
noncomputable def junk (o : Bits) (x : BitVec I.P.coins × BitVec I.B) : BitVec I.P.coins := bvOfFn _ fun j =>
  if h : ∃ r G, opAt (I.C.path I.P.inputs o) r = .random (.coin j) G then
    x.2.getLsbD (offset (I.C.path I.P.inputs o) (I.c + 2) h.choose .main) else x.1.getLsbD j

theorem hasCoins (σ : BitVec I.B) (input sent out coins) :
    (I.full (setCoins (I.path out) I.c I.known coins σ) input sent out).HasCoins coins := by
  intro r j G (e : opAt (I.path out) r = _)
  obtain rfl := (coin_place I e).1
  show block (I.path out) I.c (I.streams _ I.c) r .main ⊻ block (I.path out) (I.c + 1) (I.streams _ (I.c + 1)) r .main ⊻
    block (I.path out) (I.c + 2) (I.streams _ (I.c + 2)) r .main = _
  simp only [Inst.streams, ne02, ne12, ite_true, ite_false, block_bit e, setCoins_at (I.path_reads out _) σ e, cons_xor, nil_xor]
  exact (by decide : ∀ a b c : Bool, [a ^^ b ^^ (c ^^ a ^^ b)] = [c]) _ _ _

end Coins
open Coins

theorem coinStep : CoinStep := fun I input => by
  refine Reg.snd.comp (Reg.of_inj (e := fun x : BitVec I.P.coins × BitVec I.B => (junk I (I.P.run input x.1).opened x,
    setCoins (I.C.path I.P.inputs (I.P.run input x.1).opened) I.c I.known x.1.getLsbD x.2)) ?_)
  intro ⟨c, σ⟩ ⟨c', σ'⟩ e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  dsimp only at e1 e2
  have same {a j b b'} (x : follow I.C.listing (I.P.run input c).opened = a ++ .coin j :: b)
      (y : follow I.C.listing (I.P.run input c').opened = a ++ .coin j :: b') : c.getLsbD j = c'.getLsbD j := by
    have := coin_value I x c.getLsbD σ
    dsimp only at this
    rw [e2, coin_value I y] at this
    exact (Bool.xor_left_inj.1 (Bool.xor_left_inj.1 this)).symm
  have eo : I.P.run input c' = I.P.run input c := by
    have v (c) := I.valid.listing.computes input c fun _ => 0
    rw [← v, ← v]
    exact (run_eq _ _ _ fun _ _ _ _ x y => same (v c ▸ x) (v c' ▸ y)).symm
  rw [eo] at e1 e2 same
  generalize (I.P.run input c).opened = o at e1 e2 same
  have e3 := bvOfFn_inj e1
  refine Prod.ext (bv_ext fun j l => ?_) (bv_ext fun n _ => ?_)
  · by_cases h : ∃ r G, opAt (I.C.path I.P.inputs o) r = .random (.coin j) G
    · obtain ⟨r, G, h⟩ := h
      obtain ⟨_, _, _, _, x, _⟩ := coin_place I h
      exact same x x
    · simpa only [dite_eq_right h] using e3 j l
  · by_cases h : ∃ r k G, opAt (I.C.path I.P.inputs o) r = .random (.coin k) G ∧ n = offset (I.C.path I.P.inputs o) (I.c + 2) r .main
    · obtain ⟨r, j, G, h, rfl⟩ := h
      have ex : ∃ r G, opAt (I.C.path I.P.inputs o) r = .random (.coin j) G := ⟨r, G, h⟩
      rw [coin_unique I h ex.choose_spec.choose_spec]
      simpa only [dite_eq_left ex] using e3 j (coin_place I h).2.1
    · have off (r k G) (x) (y) := h ⟨r, k, G, x, y⟩
      simpa only [setCoins_off _ off] using congrArg (·.getLsbD n) e2

end Faest.Rep3.Three
