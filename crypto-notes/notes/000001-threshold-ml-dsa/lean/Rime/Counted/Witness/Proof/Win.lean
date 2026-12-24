import Quantum.Witness.GroverMat
import Rime.Counted.Proof.Library.BytesSig
import Rime.Counted.Proof.Library.Programs.MetWinLift
import Rime.Counted.Witness.Proof.Code
import Rime.Counted.Witness.Proof.World
import Rime.Proof.Core.Wit.Base
import Rime.Proof.Shake.MarkStep
import Rime.Witness.Game.Steer
open Common Cost Rime.Encoding Rime.Model Shared.Games
noncomputable section
set_option exponentiation.threshold 1100
set_option maxRecDepth 20000
namespace Rime.Counted.Witness
open Classical Finset Function Common Rime Cost.Val Cost.Circuit
open Common (Bytes Mat Vec Fq Out Prog)
open Rime.Shake (Hash Coded Output Signs Replies Ans Sent Move)
open Cost.Data (code)
open Cost.Met (bytes_size list_size fun_size fq_size mat_size vec_size out_size)
open Rime.Live Rime.Shake.Mk
open Rime.Shake.Stock (pad)
open Shared.Games.Roster.Core.Wit (path_iff chance_pos)
theorem slot : Slot := fun x a h =>
  ⟨⟨Quantum.Wit.one 2, Quantum.Wit.first 2, fun _ => .layer {0}
      (fun i => .ask (.inl (.inl [i.castLE (by decide)])) fun r => .ret ((show B 1344 from r) 0).val) (.ret a)⟩,
    ⟨Quantum.Wit.mass_first (by norm_num), fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (card_singleton _).le, le_rfl, trivial⟩⟩,
    fun c => Nat.not_succ_le_zero 0 ((card_singleton _).ge.trans (c.2 fun _ => none).2.1),
    ⟨fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩,
      fun _ => ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, le_rfl, fun _ => ⟨le_rfl, fun _ => h⟩⟩⟩,
    fun _ => ⟨fun c => Nat.not_succ_le_zero 0 c.1, fun _ _ => rfl⟩⟩

def loose (L : ℕ) : Coded L (B 2592) Bytes := ⟨fun xi => pure (pad xi), fun _ _ _ _ => pure (some []), fun _ _ _ _ => pure true⟩
def table (L : ℕ) : (z : Hash) → Ans L z
  | .inl _ => (0 : B 1344) | .inr y => fun _ => if y.headD 0 = 0 then 0 else y.getLastD 0
theorem table_mem (L : ℕ) : ∀ z, table L z ∈ (Shake.law L z).support
  | .inl _ => PMF.mem_support_uniformOfFintype (α := B 1344) _ | .inr _ => PMF.mem_support_uniformOfFintype (α := B _) _
def seed {n : ℕ} (j : Fin n) : Key := fun _ => .ofNat 256 j
variable {ρ : Row} {W₀ : World ρ.n} {k : Kit} (suite : Fin 256)
abbrev cod : Whole.Coding (signer ρ (world W₀ k)) := Model.code (wire suite)
def named : Description (setting ρ (world W₀ k)) := ⟨[], fun j => pad (seed j)⟩
def record : Shake.Rec ρ (world W₀ k) Bytes :=
  ⟨0, ⟨0, 0, fun j => (0, .replicate (above j).length 0, none), fun _ => 0⟩, fun j => ((.replicate (32 * secretLength j) 0, 0), [])⟩
def keys : Keys ρ (world W₀ k) := fun j => if j ∉ W₀.C then some (pad (seed j)) else none
def base (p : Option (Description (setting ρ (world W₀ k)))) : Shake.State ρ (world W₀ k) Bytes :=
  ⟨⟨seed, keys, p, [], [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, []⟩, fun _ => none⟩
theorem long : 100 ≤ (cod (W₀ := W₀) (k := k) suite).L := by
  show 100 ≤ 100 + _ + _ + _; omega
theorem at_host (j : Fin ρ.n) : ev (table _) (Shake.text (cod (W₀ := W₀) (k := k) suite) (.h (.identity (seed j)))) = seed j := by
  funext i
  have := long (W₀ := W₀) (k := k) suite
  have e : frame "rime/keygen/identity" [B.bytes (seed j)] = 114 :: (frame "rime/keygen/identity" []).tail ++ le64 32 ++ .replicate 31 (seed j 0) ++ [seed j 0] := by
    rfl
  show Whole.stream (n := (cod suite).L) (fun _ => if (frame "rime/keygen/identity" [B.bytes (seed j)]).headD 0 = 0 then 0
    else (frame "rime/keygen/identity" [B.bytes (seed j)]).getLastD 0) (0 + i) = _
  rw [Whole.stream, dif_pos (by omega), e, List.getLastD_concat, if_neg (by simp)]; rfl
theorem at_hash {y : Bytes} (h : y.headD 0 = 0) : ev (table _) (Shake.text (cod (W₀ := W₀) (k := k) suite) (.f y)) = 0 := by
  funext i
  show Whole.stream (n := (cod suite).L) (fun _ => if y.headD 0 = 0 then 0 else y.getLastD 0) (0 + i) = 0
  rw [Whole.stream, if_pos h]; split <;> rfl
theorem first_mem : (keys, base none) ∈ (fixed (table _) (Shake.opening (cod (W₀ := W₀) (k := k) suite) (loose _))).support := by
  have a : ∀ (n : ℕ) (f : Fin n → Shake.Code (cod (W₀ := W₀) (k := k) suite).L (Option (B 2592))),
      ev (table _) (each n f) = fun i => ev (table _) (f i) := by
    intro n; induction n with
    | zero => intro f; funext i; exact i.elim0
    | succ n ih => intro f; simp only [each, ev_bind, ev_pure, ih]; funext i; refine i.cases rfl fun _ => rfl
  refine (PMF.mem_support_bind_iff ..).2 ⟨seed, PMF.mem_support_uniformOfFintype _, ?_⟩
  have e : (fun i : Fin ρ.n => ev (table _) (if i ∉ W₀.C then some <$> (Shake.text (cod (W₀ := W₀) (k := k) suite)
      (.h (.identity (seed i))) >>= (loose _).key) else pure none)) = keys (W₀ := W₀) (k := k) := by
    funext i; unfold keys; split
    · rw [ev_map, ev_bind, at_host]; rfl
    · rfl
  refine Set.mem_of_eq_of_mem (Eq.symm ?_) (ev_mem (table _) _)
  refine ((ev_bind _ _ _).trans (ev_bind _ _ _)).trans ?_
  rw [a, base, ← e]; rfl
theorem seed_inj (h : ρ.n ≤ 5) : Injective fun j : Fin ρ.n => pad (seed j) := fun i j e => by
  have := congrArg Fin.val (congrFun (pad.injective e) 0)
  simp only [seed, Fin.val_ofNat] at this
  exact Fin.ext (by omega)
theorem at_name (h : ρ.n ≤ 5) (e : Tests) : ev (table _) (Shake.answer e (cod (W₀ := W₀) (k := k) suite) (loose _)
    (.name named) (base none)) = ((), base (some named)) := by
  have := seed_inj h
  simp +contextual [Shake.answer, Model.answer, base, named, keys, this]
theorem at_point {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (H : Bytes → Prog Z V Out) (hf : ∀ y, y.headD 0 = 0 → ev g (H y) = 0)
    (A : Mat) (m : Bytes) {y} (d : Strong.sigDecode y = some ⟨List.replicate 48 0, 0, fun _ => false⟩) :
    (ev g (pointOf H ⟨0, A, 0⟩ m y)).isSome := by
  have t (n : ℕ) (h : n ≤ 256) : take n (0 : Out) = List.replicate n 0 := by
    rw [take, show List.ofFn (0 : Out) = List.replicate 256 0 from List.ofFn_const 256 0, List.take_replicate, min_eq_left h]
  have a : ev g (H (PK.encode ⟨0, A, 0⟩)) = 0 := hf _ (by rewrite [PK.encode_form]; rfl)
  have b (w : Bytes) : ev g (H (List.replicate 64 0 ++ w)) = 0 := hf _ rfl
  simp only [pointOf, d, Option.elim_some, verify, recompute, Common.digest, ev_bind, ev_pure, a, b, t 64 (by decide),
    t 48 (by decide)]
  rw [if_pos ⟨by have := Witness.zero_small; omega, trivial⟩]; rfl
theorem at_final (hh : W₀.h ∉ W₀.C) {y} (d : Strong.sigDecode y = some ⟨List.replicate 48 0, 0, fun _ => false⟩)
    (n least weak) : ev (table _) (Shake.final (cod (W₀ := W₀) (k := k) suite) (loose _) n least weak ⟨record, [], [], y⟩
      (base (some named))) = true := by
  have c := sval_check (cod (W₀ := W₀) (k := k) suite) (table _) (loose _) named record
  rw [if_pos ⟨fun j => ⟨⟨List.length_replicate, by simp [record]⟩, List.length_replicate⟩, fun _ => rfl⟩, sval] at c
  generalize hg : groupOf named _ _ _ = G at c
  have k0 : G.pk = ⟨0, G.A, 0⟩ := by
    subst hg
    simp only [Group.pk, Group.key, groupOf, record, sum_const_zero, PK.mk.injEq, true_and]
    funext i; simp [high_form, modpm]
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (at_point (table _) (fun y => Shake.text (cod (W₀ := W₀) (k := k) suite) (Ora.f y))
    (fun _ => at_hash suite) G.A (Rime.format [] []) d)
  rw [← k0] at hp
  refine (ev_bind _ (Shake.check (cod suite) (loose _) named record).run _).trans ?_
  rw [c]
  refine (ev_bind _ (pointOf (fun y => Shake.text (cod suite) (Ora.f y)) G.pk (Rime.format [] []) y) _).trans ?_
  rw [hp]
  refine decide_eq_true ⟨Nat.zero_lt_succ _, ⟨_, rfl, ?_⟩, Nat.zero_le _, ⟨_, hh, .inr rfl, Nat.zero_le _⟩, Nat.zero_le _,
    fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
  cases weak
  · rintro ⟨_, _, _, ⟨_, _, m⟩, -⟩; cases m
  · intro _ _ _ m; cases m

theorem named_size (h : ρ.n ≤ 5) : (Cost.Data.code (named (W₀ := W₀) (k := k))).size ≤ 2 ^ 20 := by
  have := fun_size (fun j : Fin ρ.n => pad (seed j)) fun j => (b_size _).le
  have := Nat.mul_le_mul_right (8 * 2592 + 2 + 1) h
  change (Cost.Data.code ([] : Bytes)).size + (Cost.Data.code fun j : Fin ρ.n => pad (seed j)).size + 1 ≤ _
  rw [Cost.bytes_size, List.length_nil]; omega
theorem record_size (h : ρ.n ≤ 5) : (Cost.Data.code (record (W₀ := W₀) (k := k))).size ≤ 2 ^ 20 + 2 ^ 19 := by
  have p : (pieceSets (setting ρ (world W₀ k))).length ≤ 32 := ((List.length_filterMap_le ..).trans List.length_range.le).trans
    (Nat.pow_le_pow_right (by decide) h)
  have a := fun_size (b := 4000) (fun j : Fin ρ.n => ((0 : Dig), List.replicate (above (G := setting ρ (world W₀ k)) j).length (0 : Dig),
      (none : Option (B 2592)))) fun j => by
    have := list_size (List.replicate (above (G := setting ρ (world W₀ k)) j).length (0 : Dig)) fun d _ => (b_size d).le
    have l : (above (G := setting ρ (world W₀ k)) j).length ≤ 5 := ((List.length_filter_le ..).trans List.length_finRange.le).trans h
    have n := option_size (n := 0) (none : Option (B 2592)) nofun
    rw [List.length_replicate] at this
    change (Cost.Data.code (0 : Dig)).size + ((Cost.Data.code (List.replicate _ (0 : Dig))).size + (Cost.Data.code (none : Option (B 2592))).size + 1) + 1 ≤ _
    rw [b_size]; omega
  have b := list_size ((pieceSets (setting ρ (world W₀ k))).map fun _ => (0 : Vec 6 Fq)) fun v _ => vec_size v
  have c := fun_size (b := 11000) (fun j : Fin ρ.n => (((List.replicate (32 * secretLength (G := setting ρ (world W₀ k)) j) 0 : Bytes),
      (0 : Dig)), ([] : Bytes))) fun j => by
    have l : (held (G := setting ρ (world W₀ k)) j).length ≤ 32 := (List.length_filter_le ..).trans p
    have s : secretLength (G := setting ρ (world W₀ k)) j ≤ 37 := by
      change 1 + (if True then ρ.n - 1 else 0) + _ ≤ _; rw [if_pos trivial]; omega
    change (Cost.Data.code (List.replicate _ 0 : Bytes)).size + (Cost.Data.code (0 : Dig)).size + 1 + (Cost.Data.code ([] : Bytes)).size + 1 ≤ _
    rw [Cost.bytes_size, b_size, Cost.bytes_size, List.length_replicate, List.length_nil]; omega
  rw [List.length_map] at b
  change (Cost.Data.code (0 : Dig)).size + (((Cost.Data.code (0 : Key)).size + ((Cost.Data.code (0 : Dig)).size + (_ + _ + 1) + 1) + 1) + _ + 1) + 1 ≤ _
  rw [b_size, b_size]
  refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add a b) 1) _) 1) _) 1) c) 1) _) 1).trans ?_
  omega
theorem wins : Wins := fun ρ h W₀ k suite weak few hh No caps => by
  have n := (by decide : ∀ ρ ∈ Rime.rows, ρ.n ≤ 5) ρ h
  obtain ⟨C', ld, f⟩ := fit h W₀ k few hh (by omega)
  obtain ⟨y, d⟩ : ∃ y, Strong.sigDecode y = some ⟨List.replicate 48 0, 0, fun _ => false⟩ :=
    (Strong.format_holds _).2 ⟨List.length_replicate, fun i => by simp [centred], by simp⟩
  have l : y.length = 3309 := by
    by_contra c
    rw [Cost.sigDecode_eq, if_neg c] at d; cases d
  refine ⟨loose _, C', ld, sampler ρ, ⟨h, ⟨⟨fun _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩,
      ⟨fun _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩, fun _ => trivial⟩,
      ⟨fun _ => trivial, fun _ _ => ⟨fun _ _ => (option_size (some ([] : Bytes)) fun a e => by cases e; exact (Cost.bytes_size _).le).trans (by decide),
        fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩⟩⟩, f, le_rfl, samples _ h rfl, by dsimp only; omega⟩, chosen _ No le_rfl,
    ⟨Library.Lending.Met.none', fun _ => 1, fun _ => .ask (.inr (.name named)) fun _ => .ret ⟨record, [], [], y⟩⟩,
    ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨⟨?_, fun _ => trivial⟩, le_rfl, fun _ => ?_⟩⟩,
    ⟨?_, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ => ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩, fun e m least => ?_⟩
  · have := named_size (W₀ := W₀) (k := k) n
    refine (Bool.toNat_eq_zero.2 (decide_eq_false fun c => c.2.not_ge ?_)).le
    change 2 + (1 + (Cost.Data.code (named (W₀ := W₀) (k := k))).size + 1) + 1 ≤ 2 ^ 21; omega
  · have := record_size (W₀ := W₀) (k := k) n
    change (Cost.Data.code (record (W₀ := W₀) (k := k))).size + ((Cost.Data.code ([] : Bytes)).size + ((Cost.Data.code ([] : Bytes)).size + (Cost.Data.code y).size + 1) + 1) + 1 ≤ 2 ^ 21
    rw [Cost.bytes_size, Cost.bytes_size, l, List.length_nil]; omega
  · show ∑ _ : (Fin 0 → Unit) × (Fin 0 → Unit) × Unit, ‖(1 : ℂ)‖ ^ 2 = 1
    simp
  · have name := path_iff.2 (at_name (W₀ := W₀) (k := k) suite n e ▸ ev_mem _ _)
    have last := path_iff.2 (at_final (k := k) suite hh d m least weak ▸ ev_mem _ _)
    refine ⟨chance_pos (table_mem _) ⟨_, (_, base (some named)), path_iff.2 (first_mem suite), Lifted.OneH.Live.path_bind name rfl, last⟩,
      chance_pos (table_mem _) ⟨_, ((_, 0), base (some named)), path_iff.2 (first_mem suite),
        Lifted.OneH.Live.path_bind name rfl, ?_⟩⟩
    exact Roster.Core.Wit.path_map_iff.2 ⟨true, last, by simp⟩
end Rime.Counted.Witness
