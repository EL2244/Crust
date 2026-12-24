import Sponge.WeakKey
import Sponge.Value
import Sponge.Keccak
/-! The law of the permutation, the counts, and the broken signer. -/
namespace MlDsa.Sponge
open Skel Skel.Dist Classical
section
variable {α : Type} [FinSum.FinT α] [Nonempty α]
theorem law_mem {π : α → α} (h : HoldsOn [] π) : (law α).Supp π :=
  have m : π ∈ (FinSum.univ (α → α)).filter fun π => decide (HoldsOn [] π) := List.mem_filter.2 ⟨FinSum.mem_univ _, decide_eq_true h⟩
  ⟨_, List.mem_map.2 ⟨π, m, rfl⟩, Rat.inv_pos.2 (Rat.natCast_pos.2 (List.length_pos_of_mem m))⟩
theorem pr_unif {α : Type} {u : List α} (h : u.Nodup) {x : α} (hx : x ∈ u) : (unif u).Pr (· = x) = (u.length : Rat)⁻¹ := by
  rw [Pr, E_unif, lsum_congr (g := fun y => if x = y then 1 else 0) fun y _ => by by_cases e : x = y <;> simp [e, ind, eq_comm (a := y)],
    lsum_ite_eq h hx fun _ => 1, Rat.mul_one]
theorem law_even {π σ : α → α} (a : (law α).Supp π) (b : (law α).Supp σ) : (law α).Pr (· = π) = (law α).Pr (· = σ) :=
  have n := (FinSum.nodup_univ (α := α → α)).filter _
  (pr_unif n (Orc.unif_supp a)).trans (pr_unif n (Orc.unif_supp b)).symm
end
theorem supp_iff (π : St → St) : perms.Supp π ↔ ∀ x y, π x = π y → x = y :=
  ⟨fun h => of_decide_eq_true (List.mem_filter.1 (Orc.unif_supp h)).2, fun h => by rw [perms_eq]; exact law_mem ⟨h, nofun⟩⟩
theorem even {π σ : St → St} (a : perms.Supp π) (b : perms.Supp σ) :
    perms.Pr (fun τ => @decide (τ = π) (propDecidable _)) = perms.Pr fun τ => @decide (τ = σ) (propDecidable _) := by
  rw [perms_eq] at *; exact law_even a b
theorem answer_forth {π : St → St} (h : ∀ x y, π x = π y → x = y) (y : St) : π (answer π (false, y)) = y :=
  epsilon_spec (p := fun z => π z = y) (FinSum.surj_of_injective π h (Nat.le_refl _) y)
end MlDsa.Sponge

namespace MlDsa.Signer.Weak
open Skel Skel.Q Skel.Dist Sponge Sig.Encode Problems Join
open Lang (stream length_stream)
variable {X : Type} (x : X)
theorem line_budget (c : (Cmd × X) ⊕ PQ → Nat) (l o n) : (line l o).Budget c n ↔ (l.map c).sum ≤ n := by
  induction l generalizing n with
  | nil => exact ⟨fun _ => Nat.zero_le _, fun _ _ _ => trivial⟩
  | cons a l ih =>
    show c a ≤ n ∧ (∀ _, (line l o).Budget c _) ↔ _
    rw [ih, List.map_cons, List.sum_cons]
    exact ⟨fun h => by have := h.2 (.inr ones); omega, fun h => ⟨by omega, fun _ => by omega⟩⟩
theorem line_perm (l : List ((Cmd × X) ⊕ PQ)) (o q) : (line l o).Budget isPerm q ↔ l.countP (·.isRight) ≤ q := by
  rw [line_budget, show (l.map isPerm).sum = l.countP (·.isRight) by
    induction l with
    | nil => rfl
    | cons a l ih => cases a <;> simp [isPerm, List.countP_cons, ih, Nat.add_comm]]
theorem line_cmd (l : List ((Cmd × X) ⊕ PQ)) (o c n) : (line l o).Budget (onCmd c) n ↔ ((l.filterMap (·.getLeft?)).map c).sum ≤ n := by
  rw [line_budget, show (l.map (onCmd c)).sum = ((l.filterMap (·.getLeft?)).map c).sum by
    induction l with
    | nil => rfl
    | cons a l ih => cases a <;> simp [onCmd, List.filterMap_cons, ih]]
theorem line_ends (l : List ((Cmd × X) ⊕ PQ)) (o P) : Ends P (line l o) ↔ ∀ b, P (o b) := by
  induction l with
  | nil => exact ⟨fun h b => h b ⟨2⁻¹, by cases b <;> decide +kernel, by decide +kernel⟩, fun h b _ => h b⟩
  | cons a l ih => exact ⟨fun h => ih.1 (h (.inr ones)), fun h _ => ih.2 h⟩

theorem soak_budget {c : (Cmd × X) ⊕ PQ → Nat} {b : Nat} (hc : ∀ p, c (.inr p) = b) (n s P) : (soak n s P).Budget c (b * n) := by
  induction n generalizing s P with
  | zero => trivial
  | succ n ih =>
    refine ⟨by rw [hc, Nat.mul_succ]; omega, fun a => ?_⟩
    cases a
    · exact fun b => b.elim
    · rw [hc, Nat.mul_succ, Nat.add_sub_cancel]; exact ih ..
theorem shake_then {α : Type} {c : (Cmd × X) ⊕ PQ → Nat} {b m : Nat} (hc : ∀ p, c (.inr p) = b) (M) {f : Bytes → Moves X α}
    (hf : ∀ y, y.length = 64 → (f y).Budget c m) : ((shake M).bind f).Budget c (b * (M.length / 136 + 1) + m) := by
  rw [shake, Prog.map, bind_assoc']
  exact (soak_budget hc ..).bind fun s => hf _ (by simp [bytesOf])
theorem ends_bind {Q A α β : Type} {P : β → Prop} {T : Prog Q A α} {f : α → Prog Q A β} (h : ∀ a, Ends P (f a)) : Ends P (T.bind f) := by
  induction T with
  | ret a => exact h a
  | ask q k ih => exact ih
  | coin d k ih => exact fun b _ => ih b
theorem sizes : key.length ≤ 2592 ∧ (w1Encode fun _ _ => 0).length ≤ 1024 :=
  ⟨Nat.le_trans (Nat.le_of_eq (Sig.Codec.length_pkEncode ..)) (by decide), Nat.le_trans (Nat.le_of_eq (Sig.Encode.length_w1Encode _)) (by decide)⟩
attribute [local irreducible] key forged
theorem forgerOn_budget {key w : Bytes} (sizes : key.length ≤ 2592 ∧ w.length ≤ 1024) {c : (Cmd × X) ⊕ PQ → Nat} {b n : Nat} (hc : ∀ p, c (.inr p) = b) (h : c (.inl (.make, x)) + c (.inl (.again 0, x)) +
    c (.inl (.expose 1, x)) + c (.inl (.sign 0 false false [0] fun _ => 0, x)) + 31 * b ≤ n) : (forgerOn x key w).Budget c n := by
  refine ⟨by omega, fun a => ?_⟩
  dsimp only
  split
  case h_2 => exact fun b => b.elim
  refine ⟨by rw [hc]; omega, fun s => ?_⟩
  dsimp only
  split
  · exact fun b => b.elim
  rw [hc]
  refine ⟨by omega, fun _ => ⟨by omega, fun _ => ⟨by omega, fun _ => ?_⟩⟩⟩
  refine (shake_then hc key (m := b * 10) fun tr h1 => (shake_then hc (tr ++ [1]) (m := b * 9) fun μ h2 =>
    (shake_then hc (μ ++ w) (m := 0) (f := fun c => .ret (0, [1], (forged c).map (Fin.ofNat 256))) fun _ _ => trivial).mono (Nat.mul_le_mul_left _ ?_)).mono ?_).mono ?_
  · have := sizes.2; rw [List.length_append]; omega
  · simp [h1]; omega
  · have : b * (key.length / 136 + 1) ≤ b * 20 := Nat.mul_le_mul_left _ (by have := sizes.1; omega)
    omega
theorem forger_budget {c : (Cmd × X) ⊕ PQ → Nat} {b n : Nat} (hc : ∀ p, c (.inr p) = b) (h : c (.inl (.make, x)) + c (.inl (.again 0, x)) +
    c (.inl (.expose 1, x)) + c (.inl (.sign 0 false false [0] fun _ => 0, x)) + 31 * b ≤ n) : (forger x).Budget c n := forgerOn_budget x sizes hc h
theorem forgerOn_ends (key w : Bytes) : Ends (·.2.1.length ≤ 1) (forgerOn x key w) := fun a => by
  dsimp only
  split
  case h_2 => exact fun b => b.elim
  intro s
  dsimp only
  split
  · exact fun b => b.elim
  exact fun _ _ _ => ends_bind fun _ => ends_bind fun _ => ends_bind fun _ => Nat.le_refl 1
theorem forger_ends : Ends (·.2.1.length ≤ 1) (forger x) := forgerOn_ends x _ _

variable {W : Type} {π : St → St} {st : W → (Cmd × X) ⊕ PQ → Orc ((Ans ⊕ St) × W)} (hs : ∀ w p, st w (.inr p) = .ret (.inr (answer π p), w))
include hs
theorem soak_via (w : W) (n s P) : (soak n s P).via st w = .ret (Sponge.absorb π 136 n s P, w) := by
  induction n generalizing s P with
  | zero => rfl
  | succ n ih => rw [soak, Prog.via, hs]; exact ih ..
theorem shake_via {α : Type} (w : W) (M) (f : Bytes → Moves X α) :
    ((shake M).bind f).via st w = (f (stream (sponge π) .shake256 M 64)).via st w := by
  have l : (Keccak.pad 136 0x1F M).length / 136 = M.length / 136 + 1 := by
    rw [Keccak.pad_eq (by decide) (by decide)]; split <;> simp <;> omega
  rw [shake, Prog.map, bind_assoc', Quant.pvia_bind, soak_via hs]
  refine congrArg (fun y => (f y).via st w) (List.ext_getElem (by simp [bytesOf, length_stream]) fun i a _ => ?_)
  have a : i < 64 := by simp [bytesOf] at a; omega
  simp [bytesOf, stream, Chunk.bytes, sponge_eq, rate, padded, l, Nat.div_eq_of_lt (show i < 136 by omega), Nat.mod_eq_of_lt (show i < 136 by omega),
    Nat.repeat, Fin.ofNat, Nat.mod_eq_of_lt (show i < 200 by omega)]
omit hs
theorem mix_bytes (s : St) : mix (fun _ => 0) (bytesOf s) = s := funext fun i => Fin.ext (by
  rw [mix_val]; simp [bytesOf, List.getD_eq_getElem?_getD, Nat.mod_eq_of_lt (s i).isLt])
attribute [local irreducible] Fips.verify stream
theorem always_on (s : Bool) {key w₀ : Bytes} (key_ne : key ≠ []) (passes : ∀ O, PPf.verifyO O key [1]
    (forged (stream O .shake256 (stream O .shake256 (stream O .shake256 key 64 ++ [1]) 64 ++ w₀) 64)) ≠ some false) :
    wins (fun π w c => step (runOn key π) w c.1) {} (won s) (forgerOn x key w₀) = 1 := by
  refine (E_congr_supp (g := fun _ => 1) fun π hπ => (run_pv _ ind _).trans ?_).trans perms_mass
  obtain ⟨y, k, hk⟩ : ∃ y k, key = y :: k := by
    cases h : key with
    | nil => exact absurd h key_ne
    | cons y k => exact ⟨_, _, rfl⟩
  rw [forgerOn, Prog.via, pv_bind, pv_bind]
  refine (E_congr _ (g := fun _ => 1) fun ξ => ?_).trans (by rw [E_const, show (unifT Seed).mass = 1 from mass_unif (PF.univ_ne (α := Seed) (h := ⟨fun _ => 0⟩)), Rat.one_mul])
  simp only [runOn, step, Prog.map, Prog.bind, pv, outside, List.map, Prog.via, mix_bytes, answer_back ((supp_iff π).1 hπ), ne_eq, not_true, if_false,
    reply, List.findSome?, hk, List.nil_append, List.getElem?_cons_zero, Bind.bind, Option.getD_some]
  rw [shake_via (π := π) fun _ _ => rfl, shake_via (π := π) fun _ _ => rfl, shake_via (π := π) fun _ _ => rfl, ← hk]
  have v := passes (sponge π)
  have b := forged_bytes (x := stream (sponge π) .shake256 (stream (sponge π) .shake256 (stream (sponge π) .shake256 key 64 ++ [1]) 64 ++ w₀) 64) fun b hb => by
      unfold stream at hb
      obtain ⟨_, -, hb⟩ := List.mem_flatMap.1 (List.mem_of_mem_take hb)
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
      exact Fin.isLt _
  generalize forged _ = σ at v b
  have e : Octets.nat (σ.map (.ofNat 256)) = σ := by
    rw [Octets.nat, List.map_map]
    exact (List.map_congr_left fun v hv => Nat.mod_eq_of_lt (b v hv)).trans (List.map_id _)
  refine pv_gives _ (a := true) ?_ ind
  unfold won
  refine (Orc.gives_64 _ _).bind ((Orc.gives_64 _ _).bind ?_)
  dsimp only
  rw [if_neg (by simp [Ev.isFault]), if_neg (by simp [Octets.nat]), e]
  exact (PPf.gives_verify ..).bind (bne_iff_ne.2 v).symm
/-- **The forger always wins.** -/
theorem always (s : Bool) : wins (fun π w c => step (run π c.2) w c.1) {} (won s) (forger x) = 1 :=
  always_on x s key_ne fun O => passes O nofun
/-- **The bound fails for the broken signer**, unless the advantages are close to 1. -/
theorem broken {off : X → Cmd → Nat} {a red} (ha : a ≤ 2 ^ 16) (h0 : off x .make + off x (.again 0) + off x (.expose 1) +
    off x (.sign 0 false false [0] fun _ => 0) = 0) (h : SecureP run off a red) (s : Bool) : 1 - 1 / 2 ^ 233 ≤ (red 1 (forger x) 0).adv s := by
  have z := (h s (forger x) 31 1 2 1 1 (forger_budget x (fun _ => rfl) (by simp only [onCmd, Cmd.isXof, Cmd.bytes, List.length_singleton]; omega))
    (forger_budget x (fun _ => rfl) (by simp [isPerm])) (forger_budget x (fun _ => rfl) (by simp [onCmd, Cmd.isMake]))
    (forger_budget x (fun _ => rfl) (by simp [onCmd, Cmd.isSign])) (forger_budget x (fun _ => rfl) (by simp [onCmd, Cmd.bytes]))
    (forger_ends x)).1
  have t := term_mono (show 31 + a * (1 + 2 + 1) + (1 + 1) / 136 ≤ 2 ^ 19 by omega)
  have n : (all (4 * 31) 1 2 : Rat) / 2 ^ 255 + (all (4 * 31) 1 2 : Rat) ^ 2 / 2 ^ 510 + term (2 ^ 19) ≤ 1 / 2 ^ 233 := by decide +kernel
  rw [always, show List.range 1 = [0] from rfl, lsum_cons, lsum_nil] at z
  have k : ∀ {r u v p q w : Rat}, 1 ≤ r + u + v + 0 + p → p ≤ q → u + v + q ≤ w → 1 - w ≤ r := fun _ _ _ => by grind
  exact k z t n
end MlDsa.Signer.Weak
