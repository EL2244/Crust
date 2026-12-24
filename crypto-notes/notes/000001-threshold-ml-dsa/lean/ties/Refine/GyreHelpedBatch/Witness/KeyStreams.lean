import Refine.GyreHelpedBatch.Main.KeyShares
/-! # The premises on values and streams can be met under all oracles -/
noncomputable section
namespace Refine.GyreHelpedBatch.Witness
open Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open List (ofFn)

theorem pair_small {u k : ℕ} (hu : u < 2 ^ 22) (hk : k < 2 ^ 22) : Nat.pair u k < 2 ^ 60 := by
  have := Nat.pair_lt_max_add_one_sq u k
  have := Nat.pow_le_pow_left (show max u k + 1 ≤ 2 ^ 22 by omega) 2
  omega
/-- **Values and streams.** For each helper and state, some table and process of the model, with no corrupt party, read the helper's values,
its streams at the places of a dealing, and the images of its masks and pads. -/
theorem streams_met (O : Oracles) (w : Member) (y : Party w.c) (j : Fin w.c.M) :
    ∃ (ω : Table (w.c.setup ∅ ∅ 1 1 0 (2 ^ 60)) lock) (x : Proc (w.c.setup ∅ ∅ 1 1 0 (2 ^ 60)) 1), x.party = .inl j ∧
      (∀ n < dealtCount slots x.party, dealtValues slots ω x.run x.party n = w.values O n) ∧
      (∀ b : Fin w.c.M, ∀ n ∈ Deal.formPlaces [w.c.l] (dealtCount slots x.party), x.stream ω (.inr ()) 0 x.party (.inl b) n = y.stream O w w.me b n) ∧
      ∀ i : Fin w.c.N, ∀ u ∈ [Deal.Use.mask, .maskPad], ∀ v < w.c.handed,
        x.maskStreams ω i (Deal.place u v) = weigh w.c.N (fun n => y.stream O w w.me (w.c.M + i) (Deal.place u n)) v := by
  obtain ⟨⟨-, -, v1⟩, ⟨v5, -, -, v6⟩, ⟨-, v2⟩, v4⟩ := w.valid
  refine ⟨(fun s => s.2.2.2.2.1.elim (fun b : Fin w.c.M => y.stream O w w.me b s.2.2.2.2.2) fun i : Fin w.c.N =>
      weigh w.c.N (fun n => y.stream O w w.me (w.c.M + i) (Nat.pair s.2.2.2.2.2.val.unpair.1 n)) s.2.2.2.2.2.val.unpair.2,
    fun s => elem fun c => w.values O (s.2.2.val * 11 + c), fun s => w.values O ((if w.c.shared then 3124 else 0) + s.2.2)),
    Proc.start (.inl j) ⟨0, Nat.one_pos⟩ 0 (fun _ => 0, 0), rfl, fun n hn => ?_, fun b n hn => ?_, fun i u hu v hv => ?_⟩
  · replace hn : n < (if w.c.shared then 3124 else 0) + 16 := hn
    show (if n < (if w.c.shared then 3124 else 0) then _ else if h : n - (if w.c.shared then 3124 else 0) < 16 then
      w.values O ((if w.c.shared then 3124 else 0) + (n - (if w.c.shared then 3124 else 0))) else 0) = _
    by_cases c : n < (if w.c.shared then 3124 else 0)
    · have sh : w.c.shared = true := by by_contra s; simp [s] at c
      rw [if_pos sh] at c
      rw [if_pos (by rwa [if_pos sh]), dif_pos (show j.val < w.c.N from (v4 sh).2.1 ▸ j.2), keyValues]
      have := flat_at (N := 1) (l := 284) (d := 11) (fun _ e c => coords (elem fun c : Fin 11 => w.values O (e.val * 11 + c)) c) 0
        ⟨n / 11, by omega⟩ ⟨n % 11, by omega⟩
      simp only [Fin.val_zero, zero_mul, zero_add, Nat.div_add_mod', coords_elem] at this
      refine Eq.trans (congrArg (Key.flat · n) ?_) this
      funext _ e c
      exact congrFun (coords_elem _) c
    · rw [if_neg c, dif_pos (by omega), Nat.add_sub_cancel' (by omega)]
  · have lt : n < 2 ^ 60 := by
      have : dealtCount slots (.inl j : Role (w.c.setup ∅ ∅ 1 1 0 (2 ^ 60))) ≤ 3140 := by
        show (if w.c.shared then 3124 else 0) + 16 ≤ _
        split_ifs <;> omega
      simp only [Deal.formPlaces, mem_union, mem_image, mem_range, mem_product, List.mem_toFinset, Deal.forms, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false, List.length_singleton, Proc.start] at hn
      rcases hn with ⟨⟨k, f⟩, ⟨hk, rfl | rfl⟩, rfl⟩ | ⟨k, hk, rfl⟩ <;> exact pair_small (by simp [Deal.Use.tag, Deal.Form.use] <;> omega) (by omega)
    unfold Proc.stream
    rw [if_neg (by simp [Role.Bad, Proc.start]), if_neg (by simp [Role.Bad]), Table.streams, dif_pos ⟨by omega, lt⟩]
    rfl
  · have lt : Deal.place u v < 2 ^ 60 := pair_small (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl <;> decide)
      (by unfold Committee.handed at hv; omega)
    unfold Proc.maskStreams Proc.stream
    rw [if_neg (by simp [Proc.start]), if_neg (by simp [Role.Bad]), Table.streams, dif_pos ⟨by omega, lt⟩]
    simp only [Deal.place, Nat.unpair_pair]
    rfl
/-- **The take.** For each party's state, some table and process of the model, with no corrupt party, hold its lists and streams of all dealings. -/
theorem takes_met (O : Oracles) (w : Member) (y : Party w.c) (j : Fin w.c.M) :
    ∃ (ω : Table (w.c.setup ∅ ∅ 1 1 0 (2 ^ 60)) lock) (x : Proc (w.c.setup ∅ ∅ 1 1 0 (2 ^ 60)) 1), x.party = .inl j ∧
      (∀ n < dealtCount slots x.party, dealtValues slots ω x.run x.party n = w.values O n) ∧
      ∀ a, (x.got.getD 0 fun _ => []) a = y.got (w.c.number a) ∧ ∀ b : Fin w.c.M, ∀ n ∈ Deal.formPlaces [w.c.l] (dealtCount slots a),
        x.stream ω (.inr ()) 0 a (.inl b) n = y.stream O w (w.c.number a) b n := by
  obtain ⟨ω, x, hx, hv, -⟩ := streams_met O w y j
  obtain ⟨-, ⟨v5, -, -, v6⟩, ⟨-, v2⟩, -⟩ := w.valid
  refine ⟨(fun s => y.stream O w (w.c.number s.2.2.2.1) (w.c.number s.2.2.2.2.1) s.2.2.2.2.2, ω.2),
    { x with got := [fun a => y.got (w.c.number a)] }, hx, hv, fun a => ⟨rfl, fun b n hn => ?_⟩⟩
  have lt : n < 2 ^ 60 := by
    have : dealtCount slots a ≤ 3140 := by
      rcases a with a | i
      · show (if w.c.shared then 3124 else 0) + 16 ≤ _
        split_ifs <;> omega
      · show 3124 ≤ 3140
        omega
    simp only [Deal.formPlaces, mem_union, mem_image, mem_range, mem_product, List.mem_toFinset, Deal.forms, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false, List.length_singleton] at hn
    rcases hn with ⟨⟨k, f⟩, ⟨hk, rfl | rfl⟩, rfl⟩ | ⟨k, hk, rfl⟩ <;> exact pair_small (by simp [Deal.Use.tag, Deal.Form.use] <;> omega) (by omega)
  unfold Proc.stream
  rw [if_neg (by rcases a with a | i <;> simp [Role.Bad]), if_neg (by simp [Role.Bad]), Table.streams, dif_pos ⟨by omega, lt⟩]
  rfl
/-- The premises on streams and masks are met with any corrupt parties, for an honest helper. -/
theorem streams_any (O : Oracles) (w : Member) (y : Party w.c) (j : Fin w.c.M) (Ch : Finset (Fin w.c.M)) (Cs : Finset (Fin w.c.N)) (hj : j ∉ Ch) :
    ∃ (ω : Table (w.c.setup Ch Cs 1 1 0 (2 ^ 60)) lock) (x : Proc (w.c.setup Ch Cs 1 1 0 (2 ^ 60)) 1), x.party = .inl j ∧
      (∀ b : Fin w.c.M, ∀ n < 2 ^ 60, x.stream ω (.inr ()) 0 x.party (.inl b) n = y.stream O w w.me b n) ∧
      ∀ i : Fin w.c.N, ∀ u : Deal.Use, ∀ v, Deal.place u v < 2 ^ 60 →
        x.maskStreams ω i (Deal.place u v) = weigh w.c.N (fun n => y.stream O w w.me (w.c.M + i) (Deal.place u n)) v := by
  let F : Role (w.c.setup Ch Cs 1 1 0 (2 ^ 60)) → ℕ → Fq := fun r n => r.elim (fun b : Fin w.c.M => y.stream O w w.me b n) fun i : Fin w.c.N =>
      weigh w.c.N (fun m => y.stream O w w.me (w.c.M + i) (Nat.pair n.unpair.1 m)) n.unpair.2
  let x : Proc (w.c.setup Ch Cs 1 1 0 (2 ^ 60)) 1 := { Proc.start (.inl j) ⟨0, Nat.one_pos⟩ 0 (fun _ => 0, 0) with dealNamed := [F] }
  let ω : Table (w.c.setup Ch Cs 1 1 0 (2 ^ 60)) lock := (fun s => F s.2.2.2.2.1 s.2.2.2.2.2, 0, 0)
  have key (r) (n) (hn : n < 2 ^ 60) : x.stream ω (.inr ()) 0 x.party r n = F r n := by
    unfold Proc.stream
    rw [if_neg (fun h => hj h.2)]
    split_ifs
    · rfl
    · rw [Table.streams, dif_pos ⟨by omega, hn⟩]
  refine ⟨ω, x, rfl, fun b n hn => key (.inl b) n hn, fun i u v hv => ?_⟩
  refine (key (.inr i) _ hv).trans ?_
  simp only [F, Deal.place, Nat.unpair_pair, Sum.elim_inr]
/-- The premises on a dealing are met for an honest holder of setting B, with any corrupt parties and under any oracles. -/
theorem holder_met (O : Oracles) (w : Member) (y : Party w.c) (i : Fin w.c.N) (Ch : Finset (Fin w.c.M)) (Cs : Finset (Fin w.c.N)) :
    ∃ (ω : Table (w.c.setup Ch Cs 1 1 0 (2 ^ 60)) lock) (x : Proc (w.c.setup Ch Cs 1 1 0 (2 ^ 60)) 1), x.party = .inr i ∧
      (∀ n < dealtCount slots x.party, dealtValues slots ω x.run x.party n = w.values O n) ∧
      (∀ b : Fin w.c.M, ∀ n < 2 ^ 60, x.stream ω (.inr ()) 0 x.party (.inl b) n = y.stream O w w.me b n) := by
  let F : Role (w.c.setup Ch Cs 1 1 0 (2 ^ 60)) → ℕ → Fq := fun r n => r.elim (fun b : Fin w.c.M => y.stream O w w.me b n) fun _ => 0
  let x : Proc (w.c.setup Ch Cs 1 1 0 (2 ^ 60)) 1 := { Proc.start (.inr i) ⟨0, Nat.one_pos⟩ 0 (fun _ => 0, 0) with dealNamed := [F] }
  let ω : Table (w.c.setup Ch Cs 1 1 0 (2 ^ 60)) lock := (fun s => F s.2.2.2.2.1 s.2.2.2.2.2, fun s => elem fun c => w.values O (s.2.2.val * 11 + c), 0)
  refine ⟨ω, x, rfl, fun n hn => ?_, fun b n hn => ?_⟩
  · replace hn : n < 3124 := hn
    show keyValues slots _ n = _
    rw [keyValues]
    have := flat_at (N := 1) (l := 284) (d := 11) (fun _ e c => coords (elem fun c : Fin 11 => w.values O (e.val * 11 + c)) c) 0
      ⟨n / 11, by omega⟩ ⟨n % 11, by omega⟩
    simp only [Fin.val_zero, zero_mul, zero_add, Nat.div_add_mod', coords_elem] at this
    refine Eq.trans (congrArg (Key.flat · n) ?_) this
    funext _ e c
    exact congrFun (coords_elem _) c
  · unfold Proc.stream
    rw [if_neg (fun h => by cases h.1)]
    split_ifs
    · rfl
    · rw [Table.streams, dif_pos ⟨by omega, hn⟩]; rfl
/-- The premises on the take are met with any corrupt parties. -/
theorem takes_any (O : Oracles) (w : Member) (y : Party w.c) (j : Fin w.c.M) (Ch : Finset (Fin w.c.M)) (Cs : Finset (Fin w.c.N)) :
    ∃ (ω : Table (w.c.setup Ch Cs 1 1 0 (2 ^ 60)) lock) (x : Proc (w.c.setup Ch Cs 1 1 0 (2 ^ 60)) 1), x.party = .inl j ∧
      (∀ n < dealtCount slots x.party, dealtValues slots ω x.run x.party n = w.values O n) ∧
      ∀ a, (x.got.getD 0 fun _ => []) a = y.got (w.c.number a) ∧ ∀ b : Fin w.c.M, a = .inl j ∨ b = j →
        ∀ n < 2 ^ 60, x.stream ω (.inr ()) 0 a (.inl b) n = y.stream O w (w.c.number a) b n := by
  obtain ⟨ω, x, hx, hv, -⟩ := streams_met O w y j
  rw [hx] at hv
  refine ⟨(fun s => y.stream O w (w.c.number s.2.2.2.1) (w.c.number s.2.2.2.2.1) s.2.2.2.2.2, ω.2),
    ⟨.inl j, x.run, 0, none, x.pk, [fun b n => y.stream O w j (w.c.number b) n], [], [fun a n => y.stream O w (w.c.number a) j n],
      [fun a => y.got (w.c.number a)], [], false⟩, rfl, hv, fun a => ⟨rfl, fun b hb n hn => ?_⟩⟩
  unfold Proc.stream
  split_ifs with c1 c2
  · cases c1.1; rfl
  · rw [c2.1]; rfl
  · rw [Table.streams, dif_pos ⟨by omega, hn⟩]; rfl
end Refine.GyreHelpedBatch.Witness
