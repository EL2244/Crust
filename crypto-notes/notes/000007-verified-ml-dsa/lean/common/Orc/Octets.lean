import Orc.OctetsDef
import Orc.Monad
/-! Uniform chunks, uniform bytes and uniform functions. -/
namespace MlDsa.Orc
open Skel Skel.Prog Skel.Dist
open Problems (Y bytesOf unifNat unifT draws tab)
open FinSum (FinT univ)
variable {α β : Type}

theorem iid_mass {d : Dist α} (h : d.mass = 1) (n : Nat) : (iid d n).mass = 1 := by
  induction n with
  | zero => simp [iid, mass]
  | succ n ih => exact Problems.PF.mass_bind h fun _ => (Problems.PF.mass_map _ _).trans ih
theorem iid_supp {d : Dist α} {n : Nat} {l : List α} (h : (iid d n).Supp l) : l.length = n ∧ ∀ x ∈ l, d.Supp x := by
  induction n generalizing l with
  | zero => rw [supp_pure h]; exact ⟨rfl, fun _ h => by cases h⟩
  | succ n ih =>
    obtain ⟨x, hx, h⟩ := supp_bind h
    obtain ⟨l', hl, rfl⟩ := supp_map h
    refine ⟨by rw [List.length_cons, (ih hl).1], fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact (ih hl).2 y hy
theorem iid_congr {d d' : Dist α} (h : Eqv d d') (n : Nat) : Eqv (iid d n) (iid d' n) := by
  induction n with
  | zero => exact Eqv.refl _
  | succ n ih => exact bind_congr h fun x => bind_congr ih fun _ => Eqv.refl _
theorem iid_add (d : Dist α) (m n : Nat) (G : List α → Rat) :
    (iid d (m + n)).E G = (iid d m).E fun a => (iid d n).E fun b => G (a ++ b) := by
  induction m generalizing G with
  | zero => simp [iid]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [iid, E_bind, E_map, List.cons_append]
    exact E_congr _ fun x => ih _
theorem iid_mul (d : Dist α) (m n : Nat) (G : List α → Rat) : (iid d (m * n)).E G = (iid (iid d m) n).E fun l => G l.flatten := by
  induction n generalizing G with
  | zero => simp [iid]
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, iid_add]
    simp only [iid, E_bind, E_map, List.flatten_cons]
    exact E_congr _ fun x => ih _
theorem iid_take {d : Dist α} (h : d.mass = 1) {m n : Nat} (hn : n ≤ m) (G : List α → Rat) :
    (iid d m).E (fun l => G (l.take n)) = (iid d n).E G := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [iid_add]
  refine E_congr_supp fun a ha => ?_
  simp only [List.take_left' (iid_supp ha).1]
  exact Problems.PF.E_one (iid_mass h k) _
/-- Independent pairs are pairs of independent lists. -/
theorem iid_bind {γ : Type} (d : Dist α) (e : Dist β) (f : α → β → γ) (n : Nat) (G : List γ → Rat) :
    (iid (d.bind fun a => e.map (f a)) n).E G = (iid d n).E fun as => (iid e n).E fun bs => G (List.zipWith f as bs) := by
  induction n generalizing G with
  | zero => simp [iid]
  | succ n ih =>
    simp only [iid, E_bind, E_map, List.zipWith_cons_cons]
    refine E_congr _ fun a => ?_
    rw [E_comm]
    refine Eq.trans ?_ (E_congr _ fun as => rfl)
    rw [E_comm, E_comm (iid d n) e]
    exact E_congr _ fun b => ih _
theorem iid_map (d : Dist α) (f : α → β) (n : Nat) (G : List β → Rat) :
    (iid (d.map f) n).E G = (iid d n).E fun l => G (l.map f) := by
  induction n generalizing G with
  | zero => simp [iid]
  | succ n ih => simp only [iid, E_bind, E_map, List.map_cons]; exact E_congr _ fun x => ih _
theorem prodF_iid {J : Type} [DecidableEq J] (d : Dist α) (e₀ : J → α) {u : List J} (hn : u.Nodup) (G : List α → Rat) :
    (prodF (fun _ => d) e₀ u).E (fun v => G (u.map v)) = (iid d u.length).E G := by
  induction u generalizing G with
  | nil => simp [prodF, iid]
  | cons j u ih =>
    have h := List.nodup_cons.1 hn
    simp only [prodF, iid, E_bind, E_map, List.length_cons, List.map_cons, setAt_self]
    refine E_congr _ fun x => ?_
    rw [← ih h.2 fun l => G (x :: l)]
    refine E_congr _ fun e => ?_
    rw [List.map_congr_left fun i hi => setAt_ne e x fun (z : i = j) => h.1 (z ▸ hi)]
theorem prodF_outside {J : Type} [DecidableEq J] {k : J → Dist α} {e₀ : J → α} {u : List J} {e : J → α}
    (h : (prodF k e₀ u).Supp e) {j : J} (hj : j ∉ u) : e j = e₀ j := by
  induction u generalizing e with
  | nil => rw [supp_pure h]
  | cons i u ih =>
    obtain ⟨x, _, h⟩ := supp_bind h
    obtain ⟨e', he, rfl⟩ := supp_map h
    rw [setAt_ne _ _ fun z => hj (by simp [z])]
    exact ih he fun z => hj (by simp [z])
theorem draws_iid (d : Dist α) (a : α) (n : Nat) (G : List α → Rat) : (draws d a n).E (fun v => G (tab n v)) = (iid d n).E G := by
  have := prodF_iid d (fun _ => a) (List.nodup_range (n := n)) G
  rwa [List.length_range] at this
theorem draws_supp {d : Dist α} {a : α} {n : Nat} {v : Nat → α} (h : (draws d a n).Supp v) :
    (∀ i, i < n → d.Supp (v i)) ∧ ∀ i, n ≤ i → v i = a := by
  exact ⟨fun i hi => prodF_supp h i (List.mem_range.2 hi), fun i hi => prodF_outside h (by rw [List.mem_range]; omega)⟩
open Classical in
theorem unifT_point [FinT α] (a : α) : (unifT α).E (fun x => if x = a then 1 else 0) = ((FinSum.card α : Nat) : Rat)⁻¹ := by
  unfold unifT
  rw [E_unif, lsum_congr (g := fun x => if a = x then 1 else 0) fun x _ => by simp only [eq_comm],
    lsum_ite_eq FinSum.nodup_univ (FinSum.mem_univ a) fun _ => 1, Rat.mul_one]
  rfl
open Classical in
theorem prodF_point {ι : Type} [DecidableEq ι] [FinT α] (e₀ f : ι → α) {u : List ι} (hn : u.Nodup) :
    (prodF (fun _ => unifT α) e₀ u).E (fun e => if ∀ j ∈ u, e j = f j then 1 else 0) = (((FinSum.card α : Nat) : Rat)⁻¹) ^ u.length := by
  induction u with
  | nil => simp [prodF]
  | cons j u ih =>
    have h := List.nodup_cons.1 hn
    simp only [prodF, E_bind, E_map, List.length_cons]
    have e : ∀ (x : α) (e : ι → α), (if ∀ i ∈ j :: u, setAt e j x i = f i then (1 : Rat) else 0) =
        (if x = f j then 1 else 0) * if ∀ i ∈ u, e i = f i then 1 else 0 := fun x e => by
      have a : (∀ i ∈ j :: u, setAt e j x i = f i) ↔ x = f j ∧ ∀ i ∈ u, e i = f i := by
        rw [List.forall_mem_cons, setAt_self]
        exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => by
          rw [setAt_ne e x fun (z : i = j) => h.1 (z ▸ hi)]
      by_cases c : x = f j <;> by_cases c' : ∀ i ∈ u, e i = f i
      · rw [if_pos (a.2 ⟨c, c'⟩), if_pos c, if_pos c', Rat.mul_one]
      · rw [if_neg fun z => c' (a.1 z).2, if_neg c', Rat.mul_zero]
      · rw [if_neg fun z => c (a.1 z).1, if_neg c, Rat.zero_mul]
      · rw [if_neg fun z => c (a.1 z).1, if_neg c, Rat.zero_mul]
    simp only [e, E_mul_left, ih h.2, E_mul_right, unifT_point, Rat.pow_succ, Rat.mul_comm]
theorem unifT_fun {ι : Type} [FinT ι] [DecidableEq ι] [FinT α] [Nonempty α] (a : α) (G : (ι → α) → Rat) :
    (unifT (ι → α)).E G = (prodF (fun _ => unifT α) (fun _ => a) (univ ι)).E G := by
  classical
  rw [E_eq_sum_pmf _ FinSum.nodup_univ (fun x _ => FinSum.mem_univ x) G, E_eq_sum_pmf _ FinSum.nodup_univ (fun x _ => FinSum.mem_univ x) G]
  refine lsum_congr fun f _ => congrArg (· * G f) ?_
  have a := prodF_point (fun _ => a) f (FinSum.nodup_univ (α := ι))
  have b := unifT_point f
  rw [FinSum.card_fun, Rat.natCast_pow] at b
  have c : ∀ (x : Rat) (n : Nat), (x ^ n)⁻¹ = x⁻¹ ^ n := fun x n => by
    induction n with
    | zero => simp [inv_one']
    | succ n ih => rw [Rat.pow_succ, Rat.pow_succ, Rat.inv_mul_rev, ih, Rat.mul_comm]
  rw [c] at b
  unfold pmf
  refine Eq.trans (E_congr _ fun x => ?_) (b.trans (a.symm.trans (E_congr _ fun e => ?_)))
  · congr
  · have : (∀ j ∈ univ ι, e j = f j) ↔ e = f := ⟨fun h => funext fun j => h j (FinSum.mem_univ j), fun h j _ => h ▸ rfl⟩
    simp only [this]
/-- A uniform function on Fin n, as a list of numbers. -/
theorem unifT_list (n m : Nat) [NeZero m] (G : List Nat → Rat) :
    (unifT (Fin n → Fin m)).E (fun y => G ((List.finRange n).map fun i => (y i).val)) = (iid (unifNat m) n).E G := by
  rw [unifT_fun (0 : Fin m)]
  have h := prodF_iid (unifT (Fin m)) (fun _ : Fin n => (0 : Fin m)) (List.nodup_finRange n) fun l => G (l.map Fin.val)
  simp only [List.map_map, List.length_finRange] at h
  refine Eq.trans h ?_
  rw [← iid_map]
  exact iid_congr (fun g => by rw [E_map, Problems.PF.unifNat_fin]) n G
theorem unifT_bytes (n : Nat) (G : Bytes → Rat) : (unifT (Fin n → Fin 256)).E (fun y => G (bytesOf y)) = (octets n).E G :=
  unifT_list n 256 G

theorem octets_mass (n : Nat) : (octets n).mass = 1 := iid_mass (Problems.PF.unifNat_mass (by decide)) n
theorem octets_supp {n : Nat} {b : Bytes} (h : (octets n).Supp b) : b.length = n ∧ ∀ x ∈ b, x < 256 :=
  ⟨(iid_supp h).1, fun x hx => Problems.PF.unifNat_supp ((iid_supp h).2 x hx)⟩
/-- The first k chunks of a string. -/
def chunks (b : Bytes) (k : Nat) : List Y := (List.range k).map (chunk b)
theorem chunks_succ (b : Bytes) (k : Nat) : chunks b (k + 1) = chunk b 0 :: chunks (b.drop 64) k := by
  rw [chunks, List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg _ (List.map_congr_left fun i _ => funext fun j => ?_)
  simp only [chunk, Function.comp, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [show 64 * i.succ + j.val = 64 + (64 * i + j.val) by omega]
theorem chunk_zero (y : Y) (s : Bytes) : chunk (bytesOf y ++ s) 0 = y := funext fun j => by
  have h : j.val < (bytesOf y).length := by rw [Problems.PF.bytesOf_length]; exact j.isLt
  have e := Problems.PF.bytesOf_getD y j.isLt
  simp only [chunk, Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_append_left h] at e ⊢
  rw [e]; exact Fin.ext (Nat.mod_eq_of_lt (y j).isLt)
theorem bytesOf_chunk {b : Bytes} (hl : 64 ≤ b.length) (hb : ∀ x ∈ b, x < 256) : bytesOf (chunk b 0) = b.take 64 := by
  apply List.ext_getElem
  · rw [Problems.PF.bytesOf_length, List.length_take]; omega
  · intro i h1 h2
    have hi : i < b.length := by rw [Problems.PF.bytesOf_length] at h1; omega
    simp only [bytesOf, chunk, List.getElem_map, List.getElem_finRange, List.getElem_take, Nat.mul_zero, Nat.zero_add,
      Fin.val_cast, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (hb _ (List.getElem_mem hi))
theorem join_chunks {b : Bytes} {k : Nat} (hl : b.length = 64 * k) (hb : ∀ x ∈ b, x < 256) : (chunks b k).flatMap bytesOf = b := by
  induction k generalizing b with
  | zero => rw [List.length_eq_zero_iff.1 hl]; rfl
  | succ k ih =>
    rw [chunks_succ, List.flatMap_cons, bytesOf_chunk (by omega) hb,
      ih (by rw [List.length_drop]; omega) fun x hx => hb x (List.mem_of_mem_drop hx), List.take_append_drop]
theorem chunks_join (ys : List Y) : chunks (ys.flatMap bytesOf) ys.length = ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.length_cons, chunks_succ, List.flatMap_cons, chunk_zero, List.drop_left' (Problems.PF.bytesOf_length y), ih]
theorem iid_join (k : Nat) (G : Bytes → Rat) :
    (iid (unif (univ Y)) k).E (fun ys => G (ys.flatMap bytesOf)) = (octets (64 * k)).E G := by
  rw [octets, iid_mul]
  refine Eq.trans ?_ (iid_congr (d := (unifT Y).map bytesOf) (fun g => by rw [E_map]; exact unifT_bytes 64 g) k _)
  rw [iid_map]
  exact E_congr _ fun ys => by rw [List.flatMap_def]
theorem iid_chunks (k : Nat) (G : List Y → Rat) : (iid (unif (univ Y)) k).E G = (octets (64 * k)).E fun b => G (chunks b k) := by
  rw [← iid_join k fun b => G (chunks b k)]
  exact E_congr_supp fun ys h => by
    have := chunks_join ys
    rw [(iid_supp h).1] at this; rw [this]
/-- **The output of a hash function on fresh points is uniform.** -/
theorem iid_hash (n : Nat) (G : Bytes → Rat) : (iid (unif (univ Y)) ((n + 63) / 64)).E (fun ys => G (join n ys)) = (octets n).E G := by
  refine (iid_join _ fun b => G (b.take n)).trans ?_
  exact iid_take (Problems.PF.unifNat_mass (by decide)) (by omega) G
end MlDsa.Orc
