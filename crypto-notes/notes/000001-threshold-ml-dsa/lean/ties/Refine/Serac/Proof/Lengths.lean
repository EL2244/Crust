import Refine.Serac.Statement.Lengths
import Refine.Serac.Proof.Profile
import Refine.Serac.Proof.Seal
import Refine.SeedEngine.Proof.Plan.Codes
import Refine.SeedEngine.Proof.Prime.Field
import Refine.SeedEngine.Proof.Hash.Residues
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.profile (Profile)
open Refine.NunatakCores (block shifted Pads)
open Refine.SeedEngine.Batch (listed length_flatMap kBytes_length fBytes_length)
open seed_engine (Abort)
open Common (Bytes)

namespace Lengths
theorem fold_keeps {α β : Type} (I : β → Prop) {f : β → α → Option β} (h : ∀ b a b', I b → f b a = some b' → I b') :
    ∀ (l : List α) {b b'}, I b → l.foldlM f b = some b' → I b'
  | [], _, _, i, e => by cases e; exact i
  | a :: l, b, _, i, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨c, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    exact fold_keeps I h l (h b a c i e1) e2
theorem map_draws {α β : Type} (R : α → β → Prop) {f : α → Draws β} (h : ∀ a i b j, f a i = some (b, j) → R a b) :
    ∀ (l : List α) {i r j}, l.mapM f i = some (r, j) → List.Forall₂ R l r
  | [], _, _, _, e => by cases e; exact .nil
  | a :: l, i, _, _, e => by
    rw [List.mapM_cons] at e
    obtain ⟨⟨b, k⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨⟨c, k'⟩, e2, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    exact .cons (h a i b k e1) (map_draws R h l e2)
theorem ran {β : Type} {x : Draws β} {r : β} (e : x.run' 0 = some r) : ∃ j, x 0 = some (r, j) := by
  obtain ⟨⟨a, j⟩, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨j, e1⟩
theorem map_length {α β : Type} {f : α → Draws β} {l : List α} {r} (e : (l.mapM f).run' 0 = some r) : r.length = l.length :=
  let ⟨_, e⟩ := ran e
  (map_draws (fun _ _ => True) (fun _ _ _ _ _ => trivial) l e).length_eq.symm
theorem options_length {α β : Type} {f : α → Option β} : ∀ {l : List α} {r}, l.mapM f = some r → r.length = l.length
  | [], _, e => by cases e; rfl
  | a :: l, _, e => by
    rw [List.mapM_cons] at e
    obtain ⟨b, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨c, e2, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    simp [options_length e2]
theorem padQ_length {t σ x i y j} (e : padQ t σ x i = some (y, j)) : y.length = x.length := by
  obtain ⟨⟨a, k⟩, e1, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  simp [(manyBelowQ_facts e1).1]
theorem padded_length {t σ x y} (e : (padQ t σ x).run' 0 = some y) : y.length = x.length := let ⟨_, e⟩ := ran e; padQ_length e
theorem pack_length (w : ℕ) (l : List ℕ) : (pack w l).length = (l.length * w + 7) / 8 := by simp [pack, le]
theorem qBytes_length (l : List Fq) : (qBytes l).length = (l.length * 23 + 7) / 8 := by rw [qBytes, pack_length, List.length_map]
theorem sixes_length (l : List Six) : (sixesBytes l).length = (6 * l.length * 49 + 7) / 8 := by
  rw [sixesBytes, pack_length, length_flatMap fun y => (sixCoeffs_spec y).1]
theorem three_length (x : K × F × Six) : (three x).length = 101 := by
  simp only [three, List.length_append, kBytes_length, fBytes_length, sixBytes, pack_length, (sixCoeffs_spec _).1]
theorem xor_length (b : Bytes) (t : Tape) : (xorBytes b (Mldsa.read t 0 b.length)).length = b.length := by simp [xorBytes, Mldsa.read]
theorem others_length {p} {P : Pads} (h : Row p) (hS : Signs p P.j P.S) : P.others.length = T p - 1 := by
  have hj : P.j < 32 := by
    by_contra c
    have := hS.2
    have n := h.sizes
    rw [Nat.testBit_lt_two_pow (hS.1.2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at this
    exact absurd this (by simp)
  have m : P.j ∈ listed P.S := List.mem_filter.2 ⟨List.mem_range.2 hj, hS.2⟩
  have e : P.others = (listed P.S).erase P.j := by
    rw [Pads.others, (listed_nodup _).erase_eq_filter]; exact List.filter_congr fun x _ => by by_cases c : x = P.j <;> simp [c]
  rw [e, List.length_erase_of_mem m, hS.1.length]
theorem shift_length {x y : Both} {s t σ} (e : x.shift s t σ = some y) : y.p.length = x.p.length ∧ y.k.length = x.k.length := by
  obtain ⟨a, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨b, e2, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  exact ⟨map_length e1, map_length e2⟩
theorem among_length {sh layer vw S a b} {x y : Both} (e : among sh layer vw S a b x = some y) :
    y.p.length = x.p.length ∧ y.k.length = x.k.length :=
  fold_keeps (fun z : Both => z.p.length = x.p.length ∧ z.k.length = x.k.length)
    (fun _ _ _ i e => ⟨(shift_length e).1.trans i.1, (shift_length e).2.trans i.2⟩) _ ⟨rfl, rfl⟩ e
theorem fold_pads {g : ℕ → Tape} {σ : ℕ → ℤ} (l : List ℕ) {x y : List Fq} (e : l.foldlM (fun z l => (padQ (g l) (σ l) z).run' 0) x = some y) :
    y.length = x.length := fold_keeps (·.length = x.length) (fun _ _ _ i e => (padded_length e).trans i) l rfl e
theorem zip_lengths {α β : Type} : ∀ {o : List α} {v r : List (List β)}, v.length = o.length →
    List.Forall₂ (fun x y => y.length = x.2.length) (o.zip v) r → r.map List.length = v.map List.length
  | [], [], _, _, e => by cases e; rfl
  | _ :: _, _ :: _, _, h, e => by
    cases e with
    | cons a b => simp only [List.map_cons, a, zip_lengths (Nat.succ.inj h) b]
end Lengths
open Lengths

theorem lengths_holds : Lengths := by
  intro sh layer S d p j h hS
  have row : Row p := h.group.row
  refine ⟨fun i b => ?_, fun a => ?_, fun s rest hr b e => ?_, fun point b e => ?_, fun c a x e => ?_, fun s a rest point κ σ ha b e => ?_,
    fun κ kit hκ => ⟨fun nonce c D β u b e => ?_, fun reply r z hz b e => ?_⟩⟩
  · unfold sealMessage sealBytes
    dsimp only
    split
    · rw [List.length_append, Sealing.covered_length, length_flatMap fun _ => Sealing.stepTag_length .., others_length (P := padsOf sh layer S d) row hS,
        Nat.add_comm]
    · rw [Nat.zero_add]
  · rw [sentBytes_eq, bare, if_pos rfl, topMessage, List.length_flatMap, Nat.add_left_cancel_iff]
    conv_rhs => rw [show (blocks p S).filter (·.2.2.testBit j) = (own sh S).zipIdx.map Prod.fst from (List.zipIdx_map_fst ..).symm, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun x _ => by simp [le]; rfl)
  · obtain ⟨v, e0, rfl⟩ := Option.map_eq_some_iff.1 e
    have : v.map List.length = (own sh S).map (·.2.1) := by
      refine fold_keeps (fun v : List (List Fq) => v.map List.length = (own sh S).map (·.2.1)) (fun v l v' i e => ?_) _ ?_ e0
      · obtain ⟨_, e1⟩ := ran e
        refine (zip_lengths (by simpa using congrArg List.length i) (map_draws _ (fun x k y k' e => ?_) _ e1)).trans i
        dsimp only at e
        split at e
        · exact padQ_length e
        · cases e; rfl
      · rw [List.map_map]
        refine List.map_congr_left fun x hx => ?_
        have := blocks_within row x (List.mem_filter.1 hx).1
        simp only [Function.comp, List.length_map, List.length_take, List.length_drop, hr]
        omega
    rw [qBytes_length, List.length_flatten, this]
    rfl
  · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 e
    simp [pBytes]
  · obtain ⟨sent, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨mine, -, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    rw [length_flatMap (n := 64) (fun x => by rw [List.length_append, fBytes_length, kBytes_length]), options_length e1,
      others_length (P := padsOf sh layer S d) row hS]
  · obtain ⟨⟨top, low⟩, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨x, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨z, e2, e⟩ := Option.bind_eq_some_iff.1 e
    have lx : x.length = f p + 1 := by
      refine fold_keeps (·.length = f p + 1) (fun _ _ _ i e => (map_length e).trans i) _ ?_ e1
      simp [p]
    have lz : z.length = 1280 := (fold_pads _ e2).trans (by simp [response, shifted, ha.y.1])
    have ll := length_flatMap (fun y : Four => kBytes_length y.2.2.2) x
    have last {l : Bytes} {y : List Fq} (a : l.length = 32 * x.length) (b : y.length = 1280) :
        (x.flatMap (fun y => three (front y)) ++ l ++ qBytes y).length = sentBytes p (blocks p S) (stages p + 1) j := by
      rw [List.length_append, List.length_append, length_flatMap fun y => three_length _, a, qBytes_length, b, lx, sentBytes_eq, bare,
        if_neg (by omega), if_neg (by omega), sealBytes, if_neg fun c => by have := c.2.2; omega]
      omega
    dsimp only at e
    split at e
    · obtain ⟨⟨l, y⟩, e3, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨y', e4, e3⟩ := Option.map_eq_some_iff.1 e3
      cases e3; cases e
      exact last ((xor_length ..).trans ll) ((padded_length e4).trans lz)
    · cases e
      exact last ll lz
  · obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨x, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [Both.write, List.length_append, sixes_length, length_flatMap kBytes_length, (among_length e1).1, (among_length e1).2]
    simp only [List.length_singleton]
  · obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨x, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨lock, e2, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, e3, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    have lt : (listed κ.signers.val).length = T p := hκ ▸ hS.1.length
    have l1 := (among_length e1).1
    have l2 := (among_length e1).2
    simp only [List.length_map, List.length_mapIdx, lt] at l1 l2
    have l3 : y.length = 1280 := (fold_pads _ e3).trans (by rw [List.length_zipWith, padded_length e2, List.length_replicate, hz, min_self])
    rw [List.length_append, List.length_append, sixes_length, wrapped, xor_length, length_flatMap kBytes_length, qBytes_length, l1, l2, l3]
    rfl

end Refine.Serac.Proof
