import Refine.RimeWider.Proof.Honest.Agree
/-! # Records read back, and parcels load -/
noncomputable section
namespace Refine.RimeWider
namespace Honest
open Classical Rust
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (first unpackAt)
open Rime (xorBytes)

theorem xor_back : ∀ x y : Bytes, x.length = y.length → xorBytes y (xorBytes x y) = x
  | [], [], _ => rfl
  | a :: x, b :: y, h => by
    have ih := xor_back x y (by simpa using h)
    have ha := a.isLt
    have hb := b.isLt
    have l : a.val ^^^ b.val < 256 := Nat.xor_lt_two_pow (n := 8) ha hb
    simp only [xorBytes, List.zipWith_cons_cons, List.cons.injEq] at ih ⊢
    refine ⟨Fin.ext ?_, ih⟩
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt l]
    rw [Nat.xor_comm a.val, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.mod_eq_of_lt ha]
theorem flatMap_len {n : ℕ} (f : ℕ → Bytes) (h : ∀ m, (f m).length = n) (l : List ℕ) : (l.flatMap f).length = n * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, h, List.length_cons]; ring
theorem idxOf_parties {ρ : Row} {i : ℕ} (h : i ∈ ρ.parties) : ρ.parties.idxOf i = i - 1 := by
  have ⟨a, b⟩ := mem_parties.1 h
  have l : i - 1 < ρ.parties.length := by simp [Row.parties]; omega
  have e : ρ.parties[i - 1] = i := by simp [Row.parties]; omega
  rw [← List.Nodup.idxOf_getElem (List.nodup_range' (s := 1) (n := ρ.N)) (i - 1) l]
  exact congrArg (List.idxOf · _) e.symm
theorem map_parties {α : Type} [Inhabited α] {ρ : Row} {i : ℕ} (h : i ∈ ρ.parties) (f : ℕ → α) : (ρ.parties.map f)[i - 1]! = f i := by
  have ⟨a, b⟩ := mem_parties.1 h
  rw [getElem!_pos _ _ (by simp [Row.parties]; omega), List.getElem_map]
  exact congrArg f (by simp [Row.parties]; omega)
theorem sum_range (n : ℕ) (x : ℕ → Pair) : ((List.range n).map x).sum = ∑ m ∈ Finset.range n, x m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem blame_all {l : List ℕ} {P : ℕ → Prop} {β : Type} {f : Unit → Except Why β} {x : β} (h : (blame l P >>= f) = .ok x) :
    ∀ j ∈ l, P j := fun j hj => by
  unfold blame at h
  split at h
  · cases h
  · rename_i e; simpa using List.find?_eq_none.1 e j hj

theorem delivers : Delivers := by
  intro φ ρ hρ e bytes rec parcels h
  unfold deal at h
  obtain ⟨count, h⟩ := need_bind.1 h
  have fit := blame_all h
  obtain ⟨-, h⟩ := bind_ok h
  have whole : ∀ y ∈ e, y.length = 4160 := fun y hy => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have := fit (j + 1) (by simp [Row.parties]; omega)
    rw [Nat.add_sub_cancel, getElem!_pos e j hj] at this; exact this.1
  obtain ⟨-, h⟩ := need_bind.1 h
  obtain ⟨x, hx, h⟩ := must_bind.1 h
  rw [sum_range] at h
  set dk := φ.H "deal-key" [bytes, ρ.digest φ, origin φ e] with edk
  set D : ℕ → ℕ → ℕ → Bytes := fun purpose y size => φ.H "deal" [dk, le 1 purpose, le 8 y] size with eD
  have lD (a b c : ℕ) : (D a b c).length = c := H_len ..
  set made := record φ ρ (D 0 0 32) (image (φ.mat (D 0 0 32)) (onEach (· / 2 ^ ρ.grid) (ρ.total φ x)))
    (fun p => (AllLive.coef (ρ.total φ x) p % 2 ^ ρ.grid).toNat) (D 4 0 64) (origin φ e) with em
  set parcel : ℕ → Bytes := fun i => (φ.enc (e[i - 1]!.drop 2592) (D 3 i 32)).1 ++
    xorBytes ((ρ.held φ i).flatMap (D 1 · 32) ++ φ.H "seeds" [φ.H "head" [made []], le 2 i, (ρ.held φ i).flatMap (D 1 · 32)])
      (φ.H "parcel-pad" [(φ.enc (e[i - 1]!.drop 2592) (D 3 i 32)).2] (((ρ.held φ i).flatMap (D 1 · 32)).length + 64)) with ep
  set digests := ρ.parties.flatMap fun i => φ.H "parcel" [parcel i] with ed
  have er : rec = made digests := (congrArg Prod.fst (Except.ok.inj h)).symm
  set tag : ℕ → Bytes := fun i => φ.H "record-tag" [(φ.enc (e[i - 1]!.drop 2592) (D 3 i 32)).2, le 2 i, φ.H "group" [rec]] 32 with et
  have ec : parcels = ρ.parties.map fun i => parcel i ++ tag i := by
    rw [et, er]; exact (congrArg Prod.snd (Except.ok.inj h)).symm
  obtain ⟨-, -, -, b4, b5, b6, b7, b8⟩ := readsBack φ ρ hρ (D 0 0 32)
    (image (φ.mat (D 0 0 32)) (onEach (· / 2 ^ ρ.grid) (ρ.total φ x)))
    (fun p => (AllLive.coef (ρ.total φ x) p % 2 ^ ρ.grid).toNat) (D 4 0 64) (origin φ e) digests (lD ..) (lD ..) (H_len ..)
    fun p => by
      have : (0 : ℤ) < 2 ^ ρ.grid := by positivity
      have := Int.emod_lt_of_pos (AllLive.coef (ρ.total φ x) p) this
      zify; omega
  rw [← em, ← er] at b4 b5 b6 b7 b8
  refine ⟨(D 1 · 32), x, D 0 0 32, digests, fun m => lD .., fun m hm => ?_, lD .., ?_, fun i hi own hw hk => ?_⟩
  · rw [b4]; exact every_some hx m (List.mem_range.2 hm)
  · rw [b4]; exact er
  · obtain ⟨k1, k2⟩ : (φ.enc (e[i - 1]!.drop 2592) (D 3 i 32)).1.length = 1568 ∧
        φ.dec (kemSeed φ own) (φ.enc (e[i - 1]!.drop 2592) (D 3 i 32)).1 = (φ.enc (e[i - 1]!.drop 2592) (D 3 i 32)).2 := hk
    have ld : digests.length = 64 * ρ.N := by
      rw [ed, flatMap_len (n := 64) _ (fun _ => H_len ..)]; simp [Row.parties]
    set held := (ρ.held φ i).flatMap (D 1 · 32) with eh
    have lh : held.length = 32 * (ρ.held φ i).length := flatMap_len _ (fun _ => lD ..) _
    have dg : (⟨ρ, rec⟩ : Group).digest i = φ.H "parcel" [parcel i] := by
      rw [b6, ed, ← idxOf_parties hi]; exact part_flatMap _ (fun _ => H_len ..) _ hi
    have un : unwrap φ ⟨ρ, rec⟩ own i (parcel i ++ tag i) = .ok held := by
      have lx : (held ++ φ.H "seeds" [φ.H "head" [made []], le 2 i, held]).length =
          (φ.H "parcel-pad" [(φ.enc (e[i - 1]!.drop 2592) (D 3 i 32)).2] (held.length + 64)).length := by
        rw [List.length_append, H_len, H_len]
      have lp : (parcel i).length = 1568 + 32 * (ρ.held φ i).length + 64 := by
        simp only [ep, ← eh, List.length_append, k1, xorBytes, List.length_zipWith, H_len, lh]; omega
      have t0 : (parcel i ++ tag i).take (1568 + 32 * (ρ.held φ i).length + 64) = parcel i := List.take_left' lp
      have t1 : (parcel i ++ tag i).take 1568 = (φ.enc (e[i - 1]!.drop 2592) (D 3 i 32)).1 := by
        rw [List.take_append_of_le_length (by omega)]; exact List.take_left' k1
      have t2 : part (parcel i ++ tag i) 1568 (32 * (ρ.held φ i).length + 64) = (parcel i).drop 1568 := by
        rw [part, List.drop_append_of_le_length (by omega)]; exact List.take_left' (by rw [List.length_drop]; omega)
      have t3 : (parcel i).drop 1568 = _ := List.drop_left' k1
      unfold unwrap
      simp only []
      rw [need_yes (by rw [List.length_append, lp, et, H_len]), t0, need_yes dg, t1, t2, t3, k2, List.drop_left' lp, ← eh, ← lh,
        xor_back _ _ lx, List.take_left, List.drop_left, need_yes (by rw [b7])]
      exact need_bind.2 ⟨rfl, rfl⟩
    have on := (b8 ld hw).1
    obtain ⟨-, o1, o2, o3, -⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := by
      have := on; unfold Group.on at this; exact ⟨trivial, (need_bind.1 this).1⟩
    have tr : trusted φ ρ rec e = .ok ⟨ρ, rec⟩ := by
      unfold trusted Group.comesFrom
      simp only []
      rw [need_yes ⟨count, whole⟩, need_yes ⟨o3, o1, o2⟩]
      show (need _ _ >>= _) = _
      rw [need_yes b5]; exact on
    rw [ec, map_parties hi, load, tr]
    show (need _ _ >>= _) = _
    rw [need_yes hi, un]
    rfl

theorem sealed : Sealed := by
  have one {φ g seed i parcel x} (h : unwrap φ g seed i parcel = .ok x) :
      φ.H "record-tag" [φ.dec (kemSeed φ seed) (parcel.take 1568), le 2 i, g.gid φ] 32 =
        parcel.drop (1568 + 32 * (g.ρ.held φ i).length + 64) := by
    iterate 3 obtain ⟨-, h⟩ := need_bind.1 h
    exact (need_bind.1 h).1
  refine fun φ g seed i parcel x h => ⟨fun g' x' e h' => (one h).trans (e ▸ one h').symm, ?_⟩
  rintro front tag tag' rfl l l' ne
  have last := one h
  obtain ⟨len, h⟩ := need_bind.1 h
  obtain ⟨dg, h⟩ := need_bind.1 h
  obtain ⟨tg, -⟩ := need_bind.1 h
  have lf : front.length = 1568 + 32 * (g.ρ.held φ i).length + 64 := by rw [List.length_append] at len; omega
  have t1 (t : Bytes) : (front ++ t).take 1568 = front.take 1568 := List.take_append_of_le_length (by omega)
  have t2 (t : Bytes) : part (front ++ t) 1568 (32 * (g.ρ.held φ i).length + 64) = front.drop 1568 := by
    rw [part, List.drop_append_of_le_length (by omega)]; exact List.take_left' (by rw [List.length_drop]; omega)
  rw [List.take_left' lf] at dg
  rw [t1, t2] at tg
  rw [t1, List.drop_left' lf] at last
  unfold unwrap
  simp only []
  rw [need_yes (by rw [List.length_append]; omega), List.take_left' lf, need_yes dg, t1, t2, need_yes tg, List.drop_left' lf, last,
    need, if_neg ne.symm]
  rfl
end Honest

theorem plain : Plain := Honest.plain
theorem readsBack : ReadsBack := Honest.readsBack
theorem delivers : Delivers := Honest.delivers
theorem sealed : Sealed := Honest.sealed
theorem agree : Agree := Honest.agree
end Refine.RimeWider
