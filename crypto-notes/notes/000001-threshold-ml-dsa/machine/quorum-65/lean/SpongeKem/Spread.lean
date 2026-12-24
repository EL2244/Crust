import SpongeKem.SpreadN
import SpongeKem.SpreadT
/-! But for few tables, no three messages give one ciphertext. -/
namespace Threshold.Moulin.Perm.Sp
open Skel Skel.Dist E2E Classical Kem
open Orc (octets)
open Lang (Oracle rd)
attribute [local irreducible] points

theorem mix (P : XQ → Prop) (G : Oracle → Rat) : tables.E G = tables.E fun a => tables.E fun b => G fun p => if P p then b p else a p :=
  (Ora.prodF_mix Ora.y_mass _ P points G).symm
theorem xof_one {x : Bytes} (h : IsBytes x ∧ x.length < 1800) (G : Bytes → Rat) : (tables.E fun O => G (Ora.XOF O x)) = (octets 840).E G := by
  have k := Ora.prodF_read Ora.y_mass (fun _ _ => 0) (u := points) (l := (List.range 14).map (Dom.shake128, x, ·))
    (List.pairwise_map.2 (List.nodup_range.imp fun a b => a (congrArg (·.2.2) b)))
    (fun p m => by
      obtain ⟨j, a, rfl⟩ := List.mem_map.1 m
      exact Ora.mem_points (.inl rfl) h.1 h.2 (Nat.lt_trans (List.mem_range.1 a) (by decide))) fun ys => G (Orc.join 840 ys)
  rw [List.length_map, List.length_range] at k
  refine Eq.trans (E_congr _ fun O => congrArg G ?_) (k.trans (Orc.iid_hash 840 G))
  rw [Orc.join, List.map_map, List.flatMap_map]; rfl
theorem xof_law {l : List Bytes} (n : l.Nodup) (h : ∀ x ∈ l, IsBytes x ∧ x.length < 1800) (G : List Bytes → Rat) :
    (tables.E fun O => G (l.map (Ora.XOF O))) = (iid (octets 840) l.length).E G := by
  induction l generalizing G with
  | nil => exact (PF.E_one (prodF_mass _ (fun _ => Ora.y_mass) _) _).trans (E_pure ..).symm
  | cons x l ih =>
    have n := List.nodup_cons.1 n
    simp only [List.length_cons, iid, E_bind, E_map]
    rw [mix (·.2.1 = x), E_comm, ← xof_one (h x (.head _))]
    refine E_congr _ fun b => Eq.trans (E_congr _ fun a => congrArg G ?_) (ih n.2 (fun y m => h y (.tail _ m)) fun t => G (Ora.XOF b x :: t))
    rw [List.map_cons, xof_congr (O' := b) fun _ => if_pos rfl]
    exact congrArg _ (List.map_congr_left fun y m => xof_congr fun _ => if_neg fun (e : y = x) => n.1 (e ▸ m))

variable (O : Oracle) (ρ r s : Bytes)
def hat (j : Nat) : Poly := ntt (Ora.noise O r j)
/-- Entry i of u. -/
def sent (i : Nat) : Bytes := compress 10 (add (pre O ρ r i) (Ora.noise O r (3 + i)))
/-- The transforms differ in 46 of the first 109 pairs, and u is the same; the transforms agree on 64 pairs. -/
def One : Prop := 92 ≤ (places (hat O s) (hat O r)).length ∧ ∀ i < 3, sent O ρ s i = sent O ρ r i
def Flat (S : List Nat) : Prop := S.Nodup ∧ 64 ≤ S.length ∧ ∀ k ∈ S, k < 128 ∧ Equal (hat O s) (hat O r) k
def subs : List Nat → List (List Nat) | [] => [[]] | a :: l => subs l ++ (subs l).map (a :: ·)
def Both (t : Bytes) (S T : List Nat) : Prop := [r, s, t].Nodup ∧ Flat O r s S ∧ Flat O r t T
def Bad : Prop := (∃ ρ ∈ strings 32, ∃ r ∈ strings 32, ∃ s ∈ strings 32, One O ρ r s) ∨
  ∃ r ∈ strings 32, ∃ s ∈ strings 32, ∃ t ∈ strings 32, ∃ S ∈ subs (.range 109), ∃ T ∈ subs (.range 109), Both O r s t S T
variable {O ρ r s}
theorem meets_of {i : Nat} (h : sent O ρ s i = sent O ρ r i) : Meets (hat O s) (hat O r) (Ora.noise O s (3 + i)) (Ora.noise O r (3 + i))
    (samp (Ora.XOF O (ρ ++ [i, 0]))) (samp (Ora.XOF O (ρ ++ [i, 1]))) (samp (Ora.XOF O (ρ ++ [i, 2]))) := by
  have t : ∀ (x : Nat → Poly) j, j < 3 → x j = [x 0, x 1, x 2].getD j (x 0) := fun x => fun | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
  have e : (Ora.matrix O ρ · i) = fun j => samp (Ora.XOF O (ρ ++ [i, j])) := funext fun _ => by rw [Ora.matrix, Ora.sampleNTT, samp]
  rw [sent, sent, pre, pre, e] at h
  have u := fun y => dot_congr (v := y) (t fun j => samp (Ora.XOF O (ρ ++ [i, j]))) fun _ _ => rfl
  rw [Meets, ← u, ← u]
  exact h
theorem nine {α : Type} (D : Dist α) (z : α) (f : Nat → α → α → α → Rat) {w : Rat} (f0 : ∀ i a b c, 0 ≤ f i a b c)
    (h : ∀ i, (D.E fun a => D.E fun b => D.E (f i a b)) ≤ w) :
    ((iid D 9).E fun l => let x := (l.getD · z); f 0 (x 0) (x 1) (x 2) * (f 1 (x 3) (x 4) (x 5) * f 2 (x 6) (x 7) (x 8))) ≤ w * (w * w) := by
  have n : ∀ i, 0 ≤ D.E fun a => D.E fun b => D.E (f i a b) := fun i => E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ (f0 i _ _)
  have z := Rat.le_trans (n 0) (h 0)
  simp only [iid, E_bind, E_map, E_pure, List.getD_cons_zero, List.getD_cons_succ, E_mul_left, E_mul_right]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (h 0) (Rat.mul_nonneg (n 1) (n 2))) (Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (h 1) (n 2)) (Rat.mul_le_mul_of_nonneg_left (h 2) z)) z)
theorem one_le (h : ρ ∈ strings 32) : (tables.E fun O => yes (One O ρ r s)) ≤ row * (row * row) := by
  have z : 0 ≤ row := by decide +kernel
  have z3 := Rat.mul_nonneg z (Rat.mul_nonneg z z)
  have h := strings_mem.1 h
  rw [mix (·.1 = .shake128)]
  refine E_le_const _ z3 fun a _ => ?_
  have k := xof_law (l := [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [2, 0], [2, 1], [2, 2]].map (ρ ++ ·))
    (List.pairwise_map.2 (List.Pairwise.imp (R := (· ≠ ·)) (fun a b => a (List.append_cancel_left b)) (by decide))) fun x m => by
      obtain ⟨y, n, rfl⟩ := List.mem_map.1 m
      have : (∀ b ∈ y, b < 256) ∧ y.length = 2 := by clear m; revert y; decide
      exact ⟨bytes_append h.2 this.1, by rw [List.length_append]; omega⟩
  refine Rat.le_trans (E_mono _ fun b => ?_) (Rat.le_trans (le_of_eq' (k _)) (nine _ [] (fun i x y z => yes (92 ≤ (places (hat a s) (hat a r)).length ∧
    Meets (hat a s) (hat a r) (Ora.noise a s (3 + i)) (Ora.noise a r (3 + i)) (samp x) (samp y) (samp z))) (fun _ _ _ _ => yes_nonneg _) fun i =>
      (Classical.em _).elim (fun c => Rat.le_trans (E_mono _ fun _ => E_mono _ fun _ => E_mono _ fun _ => yes_mono And.right) (row_le c))
        fun c => E_le_const _ z fun _ _ => E_le_const _ z fun _ _ => E_le_const _ z fun _ _ => yes_le (fun h => absurd h.1 c) z))
  simp only [List.map_cons, List.getD_cons_zero, List.getD_cons_succ, ← yes_and]
  generalize e : (fun p : XQ => @ite _ (p.1 = .shake128) (propDecidable _) (b p) (a p)) = O
  have n : ∀ r j, Ora.noise a r j = Ora.noise O r j := fun _ _ => noise_congr fun _ => e ▸ (if_neg nofun).symm
  have x : ∀ r, Ora.XOF b r = Ora.XOF O r := fun _ => xof_congr fun _ => e ▸ (if_pos rfl).symm
  have t : ∀ r, hat a r = hat O r := fun r => funext fun j => congrArg ntt (n r j)
  simp only [n, x, t]
  exact yes_mono fun c => ⟨⟨c.1, meets_of (c.2 0 (by decide))⟩, ⟨c.1, meets_of (c.2 1 (by decide))⟩, c.1, meets_of (c.2 2 (by decide))⟩
theorem subs_length : ∀ l, (subs l).length = 2 ^ l.length
  | [] => rfl
  | _ :: l => by rw [subs, List.length_append, List.length_map, subs_length l, List.length_cons, Nat.pow_succ]; omega
theorem subs_mem (p : Nat → Bool) : ∀ l : List Nat, l.filter p ∈ subs l
  | [] => .head _
  | a :: l => by
    rw [List.filter_cons]; split
    · exact List.mem_append_right _ (List.mem_map_of_mem (subs_mem p l))
    · exact List.mem_append_left _ (subs_mem p l)
theorem flat_eq {O' : Oracle} {S : List Nat} (f : Flat O r s S) (g : Flat O' r s S) (o : ∀ p : XQ, p.2.2 ≠ 0 → O p = O' p) {j n : Nat} (hj : j < 3)
    (hn : n < 128) : let v := fun (O : Oracle) x => rank (nib (O (.shake256, x ++ [j], 0)) n); v O s + v O' r = v O' s + v O r := by
  intro v
  have u : ∀ x n, 128 ≤ n → n < 256 → cf (Ora.noise O x j) n = cf (Ora.noise O' x j) n := fun x n p q => by
    rw [cf, cf, noise_at q, noise_at q, o _ (show n / 128 ≠ 0 by omega)]
  have z := low_eq (fun n p q => ⟨u s n p q, u r n p q⟩) f.1 f.2.1 (fun k l => ⟨(f.2.2 k l).1, fun b p => by
    rw [← hat, ← hat, ← hat, ← hat]; exact ⟨(f.2.2 k l).2 _ hj b p, (g.2.2 k l).2 _ hj b p⟩⟩) hn
  have e : ∀ O x, cf (Ora.noise O x j) n = up (v O x + 3327) ∧ v O x < 5 := fun O x =>
    ⟨by rw [cf, noise_at (by omega), up_mod, Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn], rank_lt _⟩
  simp only [fun O x => (e O x).1, ← up_add, up_iff] at z
  have := (e O s).2; have := (e O r).2; have := (e O' s).2; have := (e O' r).2
  omega
theorem both_le {t : Bytes} {S T : List Nat} (hr : r ∈ strings 32) (hs : s ∈ strings 32) (ht : t ∈ strings 32) :
    (tables.E fun O => yes (Both O r s t S T)) ≤ (173 / 2048) ^ 128 * ((173 / 2048) ^ 128 * (173 / 2048) ^ 128) := by
  rw [mix (·.2.2 = 0)]
  refine E_le_const _ (by decide +kernel) fun a _ => ?_
  by_cases c : ∃ O, Both O r s t S T ∧ ∀ p : XQ, p.2.2 ≠ 0 → a p = O p
  case neg => exact E_le_const _ (by decide +kernel) fun _ _ => yes_le (fun h => absurd ⟨_, h, fun _ n => (if_neg n).symm⟩ c) (by decide +kernel)
  obtain ⟨O', c, o⟩ := c
  have n := c.1
  simp only [List.nodup_cons, List.mem_cons, not_or] at n
  have k := Ora.prodF_read Ora.y_mass (fun _ _ => 0) (u := points)
    (l := [0, 1, 2].flatMap fun j => [r, s, t].map fun x => (Dom.shake256, x ++ [j], 0)) (by simp [n]) (by simp [prf_point, *])
  refine Rat.le_trans (E_mono _ fun b => ?_) (Rat.le_trans (le_of_eq' (k _)) (nine _ (fun _ => 0) (fun j x y z =>
    let v := fun x => nib (O' (.shake256, x ++ [j], 0)); yes (Like (v r) (v s) (v t) (nib x) (nib y) (nib z)))
    (fun _ _ _ _ => yes_nonneg _) fun _ => like_le ..))
  simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, ← yes_and]
  generalize e : (fun p : XQ => @ite _ (p.2.2 = 0) (propDecidable _) (b p) (a p)) = O
  have x : ∀ x, b (.shake256, x, 0) = O (.shake256, x, 0) := fun _ => e ▸ (if_pos rfl).symm
  have y : ∀ p : XQ, p.2.2 ≠ 0 → O p = O' p := fun p n => e ▸ (if_neg n).trans (o p n)
  simp only [x]
  exact yes_mono fun h => have u := fun j (a : j < 3) n b => And.intro (flat_eq h.2.1 c.2.1 y a (n := n) b) (flat_eq h.2.2 c.2.2 y a b)
    ⟨u 0 (by decide), u 1 (by decide), u 2 (by decide)⟩
theorem bad_le : (tables.E fun O => yes (Bad O)) ≤ 1 / 2 ^ 290 := by
  have a := union _ _ _ fun _ a => union _ (strings 32) _ fun r _ => union _ (strings 32) _ fun s _ => one_le (r := r) (s := s) a
  have b := union _ _ _ fun _ a => union _ _ _ fun _ b => union _ _ _ fun _ c =>
    union _ (subs (.range 109)) _ fun S _ => union _ (subs (.range 109)) _ fun T _ => both_le (S := S) (T := T) a b c
  rw [strings_length] at a b
  rw [subs_length, List.length_range] at b
  refine Rat.le_trans (E_mono _ fun O => ?_) (Rat.le_trans (le_of_eq' (E_add ..)) (Rat.le_trans (Rat.add_le_add_right.2 a)
    (Rat.le_trans (Rat.add_le_add_left.2 b) (by decide +kernel))))
  have k : ∀ p q, yes (p ∨ q) ≤ yes p + yes q := fun p q => by by_cases p <;> by_cases q <;> simp [yes, *] <;> decide +kernel
  exact k ..
theorem twice (p : Nat → Bool) : ∀ m, ((List.range (2 * m)).filter fun n => !p (n / 2)).length + 2 * ((List.range m).filter p).length = 2 * m
  | 0 => rfl
  | m + 1 => by
    have := twice p m
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons, show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega]
    cases p m <;> simp <;> omega
theorem one_or (h : ∀ i < 3, sent O ρ s i = sent O ρ r i) : One O ρ r s ∨ ∃ S ∈ subs (.range 109), Flat O r s S := by
  have k := twice (Equal (hat O s) (hat O r) ·) 109
  by_cases c : 92 ≤ (places (hat O s) (hat O r)).length
  · exact .inl ⟨c, h⟩
  simp only [places, decide_not] at c
  exact .inr ⟨_, subs_mem (Equal (hat O s) (hat O r) ·) _, List.nodup_range.filter _, by simp only [Nat.reduceMul] at k; omega, fun k m =>
    ⟨Nat.lt_trans (List.mem_range.1 (List.mem_filter.1 m).1) (by decide), of_decide_eq_true (List.mem_filter.1 m).2⟩⟩
theorem meet_of {ek : Bytes} {m m' : Fin 32 → Fin 256} (n : m ≠ m') (h : (encAt O ek m).1 = (encAt O ek m').1) :
    coins O ek m ≠ coins O ek m' ∧ ∀ i < 3, sent O (ek.drop 1152) (coins O ek m') i = sent O (ek.drop 1152) (coins O ek m) i := by
  replace h : Ora.encrypt O ek (bytesOf m) (coins O ek m) = Ora.encrypt O ek (bytesOf m') (coins O ek m') := by
    simp only [encAt, Ora.encaps_eq] at h; exact h
  have l : ∀ {d f g}, (compress d f).length = (compress d g).length := by intros; rw [length_compress, length_compress]
  obtain ⟨a, b⟩ := List.append_inj' h l
  obtain ⟨a, c2⟩ := List.append_inj' a l
  obtain ⟨c0, c1⟩ := List.append_inj' a l
  exact ⟨fun e => n (told (.inl rfl) (e ▸ b)), fun | 0, _ => c0.symm | 1, _ => c1.symm | 2, _ => c2.symm⟩
end Threshold.Moulin.Perm.Sp
namespace Threshold.Moulin.Perm
open Sp Kem
/-- **The largest chance of one ciphertext.** -/
theorem spread : SpreadAt (1 / 2 ^ 255) (1 / 2 ^ 290) := spread_of bad_le (t := 2) (by decide +kernel) fun
  | O, x, _, a :: b :: c :: _, n, _, e => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at n
    simp only [List.forall_mem_cons] at e
    have u := meet_of n.1.1 (e.1.trans e.2.1.symm); have v := meet_of n.1.2.1 (e.1.trans e.2.2.1.symm)
    rw [Ora.ek_rho] at u v
    have o : ∀ {k m}, One O (Ora.rho O x) (coins O k a) (coins O k m) → Bad O := fun h =>
      .inl ⟨_, rho_mem x, _, coins_mem _, _, coins_mem _, h⟩
    refine (one_or u.2).elim o fun ⟨S, s, f⟩ => (one_or v.2).elim o fun ⟨T, t, g⟩ =>
      .inr ⟨_, coins_mem a, _, coins_mem b, _, coins_mem c, S, s, T, t, ?_, f, g⟩
    simp [u.1, v.1, (meet_of n.2.1.1 (e.2.1.trans e.2.2.1.symm)).1]
end Threshold.Moulin.Perm
