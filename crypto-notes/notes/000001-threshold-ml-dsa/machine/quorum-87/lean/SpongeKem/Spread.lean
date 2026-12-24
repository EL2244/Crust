import SpongeKem.SpreadA
/-! But for few tables, no three messages give one ciphertext. -/
namespace Threshold.Moulin.Perm.Sp
open Skel Skel.Dist E2E Classical Kem
open Lang (Oracle rd)
open Sig.Encode (simpleBitUnpack simpleBitUnpack_pack)

/-- A coefficient of u, from the value a before the noise e - 2. -/
def coef (a e : Nat) : Nat := (4096 * ((a + 3327 + e) % 3329) + 3329) / 6658 % 2048
theorem apart (a : Nat) {e e' : Nat} (h : e + 2 ≤ e') (h' : e' ≤ 4) : coef a e ≠ coef a e' := by
  have k : ∀ x, x < 3329 → (4096 * x + 3329) / 6658 % 2048 = (4096 * x + 3329) / 6658 := fun x _ => Nat.mod_eq_of_lt (by omega)
  rw [coef, coef, k _ (Nat.mod_lt _ (by decide)), k _ (Nat.mod_lt _ (by decide))]
  have : (a + 3327 + e') % 3329 + e = (a + 3327 + e) % 3329 + e' ∨ (a + 3327 + e') % 3329 + 3329 + e = (a + 3327 + e) % 3329 + e' := by omega
  generalize (a + 3327 + e') % 3329 = x, (a + 3327 + e) % 3329 = y at *
  omega
theorem ten (a t : Nat) : ((unifNat 16).E fun x => yes (coef a (rank x) = t)) ≤ (10 : Nat) / 16 := rank_le (coef a · = t) <| by
  have := @apart a 0 2; have := @apart a 0 3; have := @apart a 0 4; have := @apart a 1 3; have := @apart a 1 4; have := @apart a 2 4
  simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
  by_cases coef a 0 = t <;> by_cases coef a 1 = t <;> by_cases coef a 2 = t <;> by_cases coef a 3 = t <;> by_cases coef a 4 = t <;>
    first | omega | simp [*]
theorem hits_le (a t : Nat → Nat) :
    ((unifT Y).E fun y => yes (∀ n < 128, coef (a n) (rank (nib y n)) = t n)) ≤ ((10 : Nat) / 16 * ((10 : Nat) / 16)) ^ 64 :=
  chunk_le (fun n x => coef (a n) (rank x) = t n) (by decide +kernel) fun _ => ten ..
variable (O : Oracle) (ρ r : Bytes)
/-- Entry i of u. -/
def sent (i : Nat) : Bytes := compress 11 (add (pre O ρ r i) (Ora.noise O r (4 + i)))
def Same (s t : Bytes) : Prop := (s ≠ r ∧ t ≠ r ∧ s ≠ t) ∧ ∀ x ∈ [s, t], ∀ i < 4, sent O ρ x i = sent O ρ r i
def Three : Prop := ∃ ρ ∈ strings 32, ∃ r ∈ strings 32, ∃ s ∈ strings 32, ∃ t ∈ strings 32, Same O ρ r s t
variable {O ρ r} {x : Bytes} {b j : Nat} {y : Y}
theorem pre_set (i : Nat) : pre (setAt O (.shake256, x ++ [4 + b], j) y) ρ r i = pre O ρ r i :=
  congrArg nttInv (dot_congr (fun _ _ => by rw [Ora.matrix, Ora.matrix, Ora.sampleNTT, Ora.sampleNTT, xof_congr fun _ => setAt_ne _ _ (by simp)])
    fun a c => congrArg ntt (noise_congr fun _ => setAt_ne _ _ fun e => by have := (last_inj (congrArg (·.2.1) e :)).2; omega))
theorem sent_set (h : x ≠ r) (i : Nat) : sent (setAt O (.shake256, x ++ [4 + b], j) y) ρ r i = sent O ρ r i := by
  rw [sent, sent, pre_set, noise_congr fun _ => setAt_ne _ _ fun e => h (last_inj (congrArg (·.2.1) e :)).1.symm]
theorem sent_at (i : Nat) {n : Nat} (hj : j < 2) (h : n < 128) :
    coef (rd (pre O ρ r i) (128 * j + n)) (rank (nib (O (.shake256, r ++ [4 + i], j)) n)) = simpleBitUnpack 11 (sent O ρ r i) (128 * j + n) := by
  have l : 128 * j + n < 256 := by omega
  rw [sent, compress, simpleBitUnpack_pack _ _ _ l, Nat.mod_mod, get_eq, rd_add _ _ l, noise_at l, show (128 * j + n) / 128 = j by omega,
    show (128 * j + n) % 128 = n by omega, Nat.add_mod_mod, coef, Nat.add_assoc, Nat.add_comm 3327]
  rfl
theorem same_le {s t : Bytes} (hs : s ∈ strings 32) (ht : t ∈ strings 32) :
    (tables.E fun O => yes (Same O ρ r s t)) ≤ (((10 : Nat) / 16 * ((10 : Nat) / 16)) ^ 64) ^ 16 := by
  by_cases c : s ≠ r ∧ t ≠ r ∧ s ≠ t
  case neg => exact E_le_const _ (by decide +kernel) fun _ _ => yes_le (fun h => absurd h.1 c) (by decide +kernel)
  have m : ∀ k : Nat, (if k < 8 then s else t) ∈ [s, t] ∧ (if k < 8 then s else t) ∈ strings 32 ∧ (if k < 8 then s else t) ≠ r := fun k => by
    split <;> simp [*]
  have k := all_le Ora.y_mass (fun _ _ => 0) (u := points) (w := ((10 : Nat) / 16 * ((10 : Nat) / 16)) ^ 64) (by decide +kernel)
    (fun k => (Dom.shake256, (if k < 8 then s else t) ++ [4 + k / 2 % 4], k % 2))
    (fun k O y => ∀ n < 128, coef (rd (pre O ρ (if k < 8 then s else t) (k / 2 % 4)) (128 * (k % 2) + n)) (rank (nib y n)) =
      simpleBitUnpack 11 (sent O ρ r (k / 2 % 4)) (128 * (k % 2) + n)) (List.range 16)
    (fun k _ => prf_point (m k).2.1 (by omega) (by omega))
    (List.Pairwise.imp_of_mem (fun {a b} p q n e => by
      have p := List.mem_range.1 p; have q := List.mem_range.1 q
      obtain ⟨h, i⟩ := last_inj (congrArg (·.2.1) e :)
      have g : a % 2 = b % 2 := congrArg (·.2.2) e
      split at h <;> split at h
      · omega
      · exact c.2.2 h
      · exact c.2.2 h.symm
      · omega) List.nodup_range) (fun _ _ _ => hits_le ..)
    fun k _ l _ _ _ => by rw [pre_set, sent_set (m l).2.2]
  rw [List.length_range] at k
  refine Rat.le_trans (E_mono _ fun O => yes_mono fun h k _ n a => ?_) k
  rw [← h.2 _ (m k).1 _ (Nat.mod_lt _ (by decide))]
  exact sent_at _ (Nat.mod_lt _ (by decide)) a
theorem three_le : (tables.E fun O => yes (Three O)) ≤ 1 / 2 ^ 364 := by
  refine Rat.le_trans (union _ _ _ fun _ _ => union _ _ _ fun _ _ => union _ _ _ fun _ a => union _ _ _ fun _ b => same_le a b) ?_
  rw [strings_length]
  decide +kernel
theorem meet_of {ek : Bytes} {m m' : Fin 32 → Fin 256} (n : m ≠ m') (h : (encAt O ek m).1 = (encAt O ek m').1) :
    coins O ek m ≠ coins O ek m' ∧ ∀ i < 4, sent O (ek.drop 1536) (coins O ek m) i = sent O (ek.drop 1536) (coins O ek m') i := by
  replace h : Ora.encrypt O ek (bytesOf m) (coins O ek m) = Ora.encrypt O ek (bytesOf m') (coins O ek m') := by
    simp only [encAt, Ora.encaps_eq] at h; exact h
  have l : ∀ {d f g}, (compress d f).length = (compress d g).length := by intros; rw [length_compress, length_compress]
  obtain ⟨a, b⟩ := List.append_inj' h l
  obtain ⟨a, c3⟩ := List.append_inj' a l
  obtain ⟨a, c2⟩ := List.append_inj' a l
  obtain ⟨c0, c1⟩ := List.append_inj' a l
  exact ⟨fun e => n (told (.inr rfl) (e ▸ b)), fun | 0, _ => c0 | 1, _ => c1 | 2, _ => c2 | 3, _ => c3⟩
end Threshold.Moulin.Perm.Sp
namespace Threshold.Moulin.Perm
open Sp Kem
/-- **The largest chance of one ciphertext.** -/
theorem spread : SpreadAt (1 / 2 ^ 255) (1 / 2 ^ 364) := spread_of three_le (t := 2) (by decide +kernel) fun
  | O, s, _, a :: b :: d :: _, n, _, e => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at n
    simp only [List.forall_mem_cons] at e
    have u := meet_of (Ne.symm n.1.1) (e.2.1.trans e.1.symm); have v := meet_of (Ne.symm n.1.2.1) (e.2.2.1.trans e.1.symm)
    rw [Ora.ek_rho] at u v
    exact ⟨_, rho_mem s, _, coins_mem a, _, coins_mem b, _, coins_mem d, ⟨u.1, v.1, (meet_of n.2.1.1 (e.2.1.trans e.2.2.1.symm)).1⟩,
      List.forall_mem_cons.2 ⟨u.2, List.forall_mem_cons.2 ⟨v.2, nofun⟩⟩⟩
end Threshold.Moulin.Perm
