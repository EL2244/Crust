import Refine.Nunatak.Proof.Game.Keep
import Refine.Nunatak.Proof.Game.Moves
import Common.Tools.Encoding
/-! # The start and the moves of the game with the ideal preparation -/
noncomputable section
namespace Refine.Nunatak.Code
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function

theorem words_residues {n : ℕ} (hn : n ≤ 2 ^ 20) (v : Fin n → Fq) (b : Prop) [Decidable b] :
    ∃ w, words .U32 (if b then [] else .ofFn fun j => (v j).val) = ok w ∧ (¬ b → Rust.Below q w.val v) ∧ (b → w.val = []) := by
  have room := usize_room
  obtain ⟨w, e, x⟩ := WP.spec_imp_exists (words_spec .U32 (if b then [] else .ofFn fun j => (v j).val)
    (by split; exacts [Nat.zero_le _, by rw [List.length_ofFn]; omega]) fun y hy => by
      split at hy
      · cases hy
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy; exact (ZMod.val_lt _).trans (by decide))
  exact ⟨w, e, fun d => by rwa [if_neg d] at x, fun d => by rw [if_pos d] at x; simpa [nats] using x⟩
theorem partsOf_ok (K : Keys) (p : Party) {n : ℕ} (hn : n ≤ 2 ^ 20) (f : ModPair → Fin n → Fq) :
    ∃ s, partsOf K p (fun v => .ofFn fun j => (f v j).val) = ok s ∧
      (∀ J : Party, J ≠ p → Rust.Below q (s.val[J.val]!).val (f (K.piece J))) ∧ (s.val[p.val]!).val = [] := by
  obtain ⟨a, e₀, x₀⟩ := words_residues hn (f (K.piece 0)) (p = 0)
  obtain ⟨b, e₁, x₁⟩ := words_residues hn (f (K.piece 1)) (p = 1)
  obtain ⟨c, e₂, x₂⟩ := words_residues hn (f (K.piece 2)) (p = 2)
  refine ⟨.make 3#usize [a, b, c], by simp only [partsOf, e₀, e₁, e₂, bind_tc_ok], fun J d => ?_, ?_⟩
  · fin_cases J
    exacts [x₀.1 d.symm, x₁.1 d.symm, x₂.1 d.symm]
  · fin_cases p
    exacts [x₀.2 rfl, x₁.2 rfl, x₂.2 rfl]

variable (H : Parties) (W : Words64) (C : Outside) (mac : Mac) (c : Corruption) {K : Keys} (F : Fair K)
include H W F
omit c in
theorem party_ok (O : Oracles) (p : Party) : ∃ r, @party (C.X O) K p = ok r ∧ (r.isSome ↔ Alive K) ∧
    ∀ x ∈ r, Tracks O K p x noNotes ⟨[], [], [], []⟩ := by
  letI := C.X O
  have room := usize_room
  obtain ⟨s1, e₁, x₁, y₁⟩ := partsOf_ok K p (n := 5 * 256) (by norm_num) (·.1)
  obtain ⟨s2, e₂, x₂, y₂⟩ := partsOf_ok K p (n := 6 * 256) (by norm_num) (·.2)
  obtain ⟨pk, e₃, x₃⟩ := WP.spec_imp_exists (vec_spec (PK.of K.a (image K.a.2 K.s)).encode (by rw [PK.length_encode]; omega))
  obtain ⟨t0, e₄, x₄, -⟩ := words_residues (n := 6 * 256) (by norm_num) (modq (low (image K.a.2 K.s))) False
  rw [if_neg id] at e₄
  have num : (⟨BitVec.ofNat _ p⟩ : Usize).val = p := by
    show (BitVec.ofNat _ p).toNat = p
    have := p.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    show p.val < 2 ^ System.Platform.numBits
    rw [show System.Platform.numBits = 64 from W]; omega
  let pair : Std.Array (Std.Array U8 32#usize) 3#usize := .make 3#usize (.ofFn fun J : Party => arr 32#usize (fix _ (if J = p then [] else K.pair J)))
  have keys (J : Party) (d : J ≠ p) : bytes (pair.val[J.val]!).val = K.pair J := by
    have e : pair.val[J.val]! = arr 32#usize (fix _ (if J = p then [] else K.pair J)) := by fin_cases J <;> rfl
    rw [e, bytes_arr, if_neg d]; exact ofFn_fix _ _ (F.1.2 J)
  obtain ⟨r, run, a, b⟩ := WP.spec_imp_exists ((H W O K p (C.runs O)).1.new _ pair s1 s2 pk t0 noNotes _ num
    (fun J d => ⟨⟨x₁ J d, x₂ J d⟩, keys J d⟩) x₃ (x₄ id) F.2 rfl rfl rfl)
  exact ⟨r, by simp only [party, e₁, e₂, e₃, e₄, bind_tc_ok]; exact run,
    a.trans (and_iff_left (by rw [y₁, y₂]; simp)), fun x hx => (b x hx).1⟩
theorem inv_start : Joint mac c K (start mac K C) noNotes ⟨[], [], [], []⟩ := by
  have made := party_ok H W C F (oracles mac K.pair ⟨[], [], [], []⟩ (fun _ => []) ⟨[], [], [], []⟩)
  refine ⟨decide_eq_false fun ⟨p, e⟩ => ?_, fun p _ => ⟨⟨rfl, rfl⟩, rfl, ⟨.refl _, by simp [start], by simp [start],
    by simp [start], by simp [start], by simp [State.find], by simp, by simp [start]⟩, ⟨.nil, .nil⟩, by simp [State.find],
    by simp [Approved, start, noNotes], ?_, by simp [noNotes], by simp⟩,
    fun _ _ => ⟨rfl, rfl, rfl⟩, ⟨by simp [noNotes], by simp [noNotes], by simp [noNotes], by simp [Logged]⟩,
    by simp [State.find], by simp [noNotes]⟩
  · obtain ⟨r, run, -⟩ := made p
    simp only [run, value_ok] at e; cases e
  · obtain ⟨r, run, a, b⟩ := made p
    have e : (start mac K C).party p = r := by simp only [start, run, value_ok, Option.join_some]
    rw [e]
    cases r with
    | none => exact ⟨fun y => by simpa using a.2 y, rfl, by simp⟩
    | some x => exact ⟨a.1 rfl, b x rfl⟩
omit F in
theorem called (O : Oracles) : @Called O K (C.X O) := fun p => (@H W (C.X O) O K p (C.runs O)).2
theorem matched_all (m : Move) : Matched mac c K C m ∧ Safe mac c K C m := by
  obtain ⟨p, hp⟩ := exists_honest c
  have move {g g' : State} (e : g'.names = g.names ∧ g'.link = g.link ∧ g'.records = g.records) :
      g'.oracles mac K = g.oracles mac K ∧ g'.ground = g.ground := by
    unfold State.oracles State.ground; rw [e.1, e.2.1, e.2.2]; exact ⟨rfl, rfl⟩
  have act' {α : Type} {g : State} {q takes} {f : _ → Result (Except nunatak.Abort α × _)} (κ) :=
    let e := act_fixed (c := c) (g := { g with kept := κ }) (p := q) [] takes f; move (g := g) ⟨e.1, e.2.1, e.2.2.1⟩
  have sim {α : Type} {g : State} {r : α × State} {q : world.Prog ((α × Notes) × MState)}
      (e : r.2.oracles mac K = g.oracles mac K ∧ r.2.ground = g.ground)
      (h : Sim (fun r r' => r.1 = r'.1.1 ∧ Inv (g.oracles mac K) c K g.ground r.2 r'.1.2 r'.2) (·.1.2.forged = true) (pure r) q) :
      Sim (fun r r' => r.1 = r'.1.1 ∧ Joint mac c K r.2 r'.1.2 r'.2) (·.1.2.forged = true) (pure r) q :=
    (sim_left h (P := (· = r)) rfl).mono fun _ _ w => ⟨w.1.1, by unfold Joint; rw [w.2, e.1, e.2]; exact w.2 ▸ w.1.2⟩
  have safe {g g' : State} (e : g'.oracles mac K = g.oracles mac K ∧ g'.ground = g.ground)
      (h : Sane (g.oracles mac K) c K g.ground g') : Steady mac c K g' := by unfold Steady; rw [e.1, e.2]; exact h
  cases m with
  | batch => exact batch_moves C ..
  | keep sid i =>
    refine ⟨fun g N st I => ?_, fun g S => ?_⟩
    · simp only [host, below, relay, (I.holds p hp).names.1, (I.holds p hp).kept]
      cases e : g.names.plans[g.names.batch (bytes sid.val)]? with
      | none => exact .ret ⟨rfl, I⟩
      | some y =>
        dsimp only
        split
        · exact .ret ⟨rfl, I⟩
        · rename_i new
          have := matched_stays (@stays_keep _ _ _ _ _ _ _ (C.X _) (called H W C _) F.1 e new) (fun _ => List.mem_cons_of_mem _) I
          simp only [(I.holds p hp).names.1] at this
          exact sim (act' _) this
    · simp only [host]
      cases e : g.names.plans[g.names.batch (bytes sid.val)]? with
      | none => exact S
      | some y =>
        dsimp only
        split
        · exact S
        · rename_i new
          exact safe (act' _) (safe_stays (@stays_keep _ _ _ _ _ _ _ (C.X _) (called H W C _) F.1 e new)
            (fun _ => List.mem_cons_of_mem _) S)
  | drop q plan =>
    refine ⟨fun g N st I => ?_, fun g S => ?_⟩ <;> letI := C.X (g.oracles mac K)
    · have := matched_stays (stays_drop (p := q) (called H W C _) plan) (fun _ => id) I
      rw [(I.holds p hp).kept_eq] at this
      exact sim (act' g.kept) this
    · exact safe (act' g.kept) (safe_stays (stays_drop (called H W C _) plan) (fun _ => id) S)
  | work q y =>
    refine ⟨fun g N st I => ?_, fun g S => safe (act' g.kept) (safe_stays (stays_work y) (fun _ => id) S)⟩
    have := matched_stays (stays_work (p := q) y) (fun _ => id) I
    rw [(I.holds p hp).kept_eq] at this
    exact sim (act' g.kept) this
  | step m =>
    refine ⟨fun g N st I => ?_, fun g S => ?_⟩ <;> letI := C.X (g.oracles mac K) <;>
      have e := steps_fixed (c := c) (g := g) m <;> have A := steps_all (c := c) (K := K) (called H W C _) (ground_firm g) m
    exacts [sim (move ⟨e.1, e.2.1, e.2.2.1⟩) (A.1 g N st I), safe (move ⟨e.1, e.2.1, e.2.2.1⟩) (A.2 g S)]

end Refine.Nunatak.Code
