import MoulinHelped.Model.Bytes.UniformRelay
import MoulinHelped.Proof.RealXSteps
open Common.Hop
noncomputable section
namespace MoulinHelped.UniformRelay
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinHelped.Linking MoulinHelped.Linking.Count MoulinHelped.ByteMove
open Common (Layer onBelow)
open Common.Hop (Weigh)
open Common.Hop (calls_le calls_one calls_sample)
variable {G : Setup} {β : Type} (k : Kit G)

def ansT (t : (List (ℕ × Bytes) × List (Place × Stated × ℕ)) × DrawnStreams) :
    (x : StepCall G ⊕ SecretCall G) → Prog (Move G ⊕ UniformCell) (Two Move.Reply UniformCell.Ans) (Beneath G x)
  | .inl (.move x) => .ask (.inl x) .ret
  | .inr (.ask f) => (((shutOf (G := G) t.1).ask f).via (read t.2)).via fun c => .ask (.inr c) .ret
  | x => Prod.fst <$> (relay k Win).host x (shutOf t.1, t.2)
theorem reads_twin : (relay k Win).Reads Low.isOra Move.isOra (fun s => (storeData s.1, s.2)) (ansT k) (max · 1) := by
  refine ⟨fun s x hx => ?_, fun t x n hx => ?_⟩
  · rcases x with (b | y)
    · rcases b with (m | _ | _ | _ | _)
      · rfl
      all_goals exact absurd hx (by simp [Low.isOra])
    · cases y with
      | ask f =>
        show ((fun a => (a, s)) <$> (s.1.ask f).via (read s.2)).via _ = _
        rw [Common.via_map]
        rfl
      | _ => exact absurd hx (by simp [Low.isOra])
  · rcases x with (b | y)
    · rcases b with (m | _ | _ | _ | _)
      · cases m with
        | online a =>
          cases a with
          | ora z => exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
          | _ => exact absurd hx (by simp [Low.isOra])
        | _ => exact absurd hx (by simp [Low.isOra])
      all_goals exact absurd hx (by simp [Low.isOra])
    · cases y with
      | ask f =>
        cases f with
        | g w y =>
          show Weigh _ _ (Prog.via _ (Prog.via _ (HiddenStore.ask _ (.g w y)))) _
          dsimp only [HiddenStore.ask]
          split
          · dsimp only [HiddenStore.own]
            split <;> first | exact ⟨le_max_right _ _, fun _ => trivial⟩ | trivial
          · exact ⟨le_max_right _ _, fun _ => trivial⟩
        | hash y => exact ⟨le_max_right _ _, fun _ => trivial⟩
        | prf a b y => exact ⟨le_max_right _ _, fun _ => trivial⟩
      | _ => exact absurd hx (by simp [Low.isOra])
theorem reads_reducer : ∃ ans, (reducer k Win).Reads isOra Move.isOra (fun s => (storeData s.2.2.1, s.2.2.2)) ans
    (fun n => 2 * max n 1) := by
  have h := (tools.solves _ _ _ _ _ _ _ _ _ (wire k Win) isOra Vault.isOra _ _ _ (reads_wire k)).2.1 _ _ _ _ _ _ Move.isOra
    _ _ _ ((tools.solves _ _ _ _ _ _ _ _ _ _ Vault.isOra Low.isOra _ _ _ reads_vault).2.1 _ _ _ _ _ _ Move.isOra _ _ _
      (reads_twin k))
  exact ⟨_, fun s x hx => h.host s x hx, fun t x n hx => h.weigh ((), (), t) x n hx⟩

theorem streams0 (x : DitherKey) (H : DrawnStreams) : Law.Calls (fun _ => true) (streams x H) 0 := by
  unfold streams
  cases H.lookup x
  · exact Law.calls_map.2 (calls_sample _)
  · trivial
theorem fill0 : ∀ (l : List DitherKey) (H : DrawnStreams), Law.Calls (fun _ => true) (fill l H) 0
  | [], _ => trivial
  | x :: l, H => calls_le (n := 0) (m := 0) (streams0 x H) (fun _ => fill0 l _) le_rfl
theorem cell1 (c : Cell) (H : DrawnStreams) : Law.Calls (fun _ => true) (cell c H) 1 := by
  cases c
  · exact Law.calls_map.2 (calls_one _)
  · exact Law.calls_map.2 (calls_one _)
  · exact Law.calls_mono (streams0 ..) (Nat.zero_le _)
theorem serve_calls {p : Sh β} {n : ℕ} (h : Law.Calls (fun _ => true) p n) (H : DrawnStreams) :
    Law.Calls (fun _ => true) (p.serve cell H) n := by
  induction p generalizing n H with
  | ret a => trivial
  | draw q g ih => exact fun b hb => ih b (h b hb) H
  | ask y g ih =>
    have h1 : 1 ≤ n := by simpa using h.1
    exact calls_le (n := 1) (m := n - 1) (cell1 y H) (fun r => ih r.1 (by simpa using h.2 r.1) r.2) (by omega)
theorem read_calls {p : Sh β} {n : ℕ} (h : Law.Calls (fun _ => true) p n) (H : DrawnStreams) :
    Law.Calls (fun _ => true) (p.via (read H)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q g ih => exact fun b hb => ih b (h b hb)
  | ask y g ih =>
    have h1 : 1 ≤ n := by simpa using h.1
    refine calls_le (n := 1) (m := n - 1) ?_ (fun r => ih r (by simpa using h.2 r)) (by omega)
    cases y; exacts [calls_one _, calls_one _, trivial]
theorem answer_calls (x : SecretCall G) (s : HiddenStore G × DrawnStreams) : Law.Calls (fun _ => true) (answer k x s) 8 := by
  have u : Law.Calls (fun _ => true) (do
      let (y, H) ← (s.1.answer k x).serve cell s.2; pure (y.1, y.2, ← fill (due y.2) H) : OnCells (x.Reply × HiddenStore G × DrawnStreams)) 8 :=
    calls_le (n := 8) (m := 0) (serve_calls (shut_calls k s.1 x) _) (fun _ => calls_le (n := 0) (m := 0) (fill0 ..) (fun _ => trivial) le_rfl) le_rfl
  cases x
  case ask f => exact Law.calls_mono (Law.calls_map.2 (read_calls (ask1 s.1 f) _)) (by norm_num)
  all_goals exact u
theorem relay_marks (y : StepCall G ⊕ SecretCall G) (t : HiddenStore G × DrawnStreams) :
    Law.Calls (Sum.elim Move.isOra fun _ => true) ((relay k Win).host y t) 8 := by
  rcases y with (b | x)
  · cases b <;> exact ⟨(Bool.toNat_le _).trans (by norm_num), fun _ => trivial⟩
  · exact calls_via_side Move.isOra (answer_calls k x t)
theorem relay_moves (y : StepCall G ⊕ SecretCall G) (t : HiddenStore G × DrawnStreams) :
    Law.Calls (onBelow fun m => !Move.isOra m) ((relay k Win).host y t) 1 := by
  rcases y with (b | x)
  · cases b <;> exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  · exact Law.calls_mono (Linking.Count.calls_side _ _) (Nat.zero_le _)
abbrev low (k : Kit G) := (vault (G := G) true (Party G → Bytes) Win).comp (relay k Win)
theorem low_marks (y : Vault G) (t : (low k).σ) :
    Law.Calls (Sum.elim Move.isOra fun _ => true) ((low k).host y t) (8 * Count.weight y) := by
  refine Law.calls_map.2 (Law.calls_iff.2 (spends_serve_all (relay k Win) Move.isOra (fun _ => 8) (fun _ => 0) (fun z => z.elim)
    (relay_marks k) t.2 (P := fun _ => True) ?_))
  exact wspends_map _ (wspends_via (fun _ => 8) (wspends_of_calls 8 (vault_calls true y)))
theorem low_moves (y : Vault G) (t : (low k).σ) :
    Law.Calls (onBelow fun m => !Move.isOra m) ((low k).host y t) (Count.weight y) := by
  refine Law.calls_map.2 (Law.calls_iff.2 (spends_serve_inner (relay k Win) _ (fun _ => 1) (relay_moves k) t.2 (P := fun _ => True) ?_))
  have h := wspends_of_calls 1 (vault_calls (c := fun _ => true) true y)
  rw [Nat.one_mul] at h
  exact wspends_map _ (wspends_via (fun _ => 1) h)
theorem reducer_marks (hk : k.Ok) :
    (reducer k Win).Steps isOra (Sum.elim Move.isOra fun _ => true) (fun s => Count.Inv s.1) (2 ^ 40) := by
  refine ⟨fun i => ?_, fun x s o i => Law.spends_map.2 ?_, fun _ _ _ => trivial⟩
  · exact fun _ _ _ m => nomatch m
  refine spends_serve_all (low k) Move.isOra (fun y => 8 * Count.weight y) (fun _ => 0) (fun z => z.elim) (low_marks k) s.2
    (wspends_via (fun y => 8 * Count.weight y) ((answer_costs hk.1 x o s.1 i).weigh _ 8 8 (2 ^ 19) (fun v o => ?_) (fun v _ e => ?_)
      (fun v l e h => ?_) (by norm_num)))
  · cases v <;> first | exact le_rfl | cases o
  · cases v <;> first | exact le_rfl | cases e
  · have := partners_le h.1 l.party; obtain ⟨h1, -, h3, h4⟩ := h
    cases v <;> cases e <;> simp only [Count.weight, List.length_append] at h1 ⊢ <;> omega
theorem reducer_moves (hk : k.Ok) :
    (reducer k Win).Steps isOra (onBelow fun m => !Move.isOra m) (fun s => Count.Inv s.1) (2 ^ 30) := by
  refine ⟨fun i => ?_, fun x s o i => Law.spends_map.2 ?_, fun _ _ _ => trivial⟩
  · exact fun _ _ _ m => nomatch m
  refine spends_serve_inner (low k) _ Count.weight (low_moves k) s.2
    (wspends_via Count.weight ((answer_costs hk.1 x o s.1 i).weigh _ 1 1 (2 ^ 16) (fun v o => ?_) (fun v _ e => ?_)
      (fun v l e h => ?_) (by norm_num)))
  · cases v <;> first | exact le_rfl | cases o
  · cases v <;> first | exact le_rfl | cases e
  · have := partners_le h.1 l.party; obtain ⟨h1, -, h3, h4⟩ := h
    cases v <;> cases e <;> simp only [Count.weight, List.length_append] at h1 ⊢ <;> omega
theorem leads_twin (hk : k.Ok) (j : ℕ) : ShapedAbove (reducer k Win) isOra Move.isOra (fun s => (storeData s.2.2.1, s.2.2.2))
    (fun _ => True) (fun n => 2 * max n 1) (2 ^ 40) (2 ^ 30) j False :=
  let ⟨ans, r⟩ := reads_reducer k
  ⟨ans, _, r, reducer_marks k hk, reducer_moves k hk, fun _ _ => trivial, False.elim⟩
end MoulinHelped.UniformRelay
