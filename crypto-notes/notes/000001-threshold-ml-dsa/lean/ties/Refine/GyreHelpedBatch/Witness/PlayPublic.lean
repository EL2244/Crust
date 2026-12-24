import Refine.GyreHelpedBatch.Witness.PlayWon
import Refine.GyreHelpedBatch.Statement.Play.Public
import GyreHelped.Engine.Witness.Sizes
/-! # The game through the public call can be won, and scenes exist at the sizes of the cost tables -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Query
open List (ofFn)
open _root_.GyreHelped.Engine.Witness (Prg KeyDone relayKey)
open Refine.GyreHelped.Witness (Can)
variable {c : Scene} {O : Oracles} {key : Keys c} {α : Type}

def passOn (mv : Move c.p lock) : Prog (Public.Query c) Public.Query.Reply mv.Reply :=
  if h : Free mv then call (R := Public.Query.Reply) (.inl ⟨.model ⟨mv, h⟩, nofun⟩) else pure (nothing mv)
theorem passOn_serve (ω) (q : Prg c.p lock α) (l) (st : State c) : (q.via passOn).serve (Public.host O key ω) (l, st) =
    (fun y => (y.1, l, y.2)) <$> (q.via pass).serve (host O key ω) st := by
  induction q using Prog.induction_do generalizing st with
  | hp a => rfl
  | hs β d k ih => simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih =>
    simp only [via_bind, via_call, serve_seq, passOn, pass, request, _root_.map_bind]
    split
    · simp only [serve_call, Public.host, bind_map_left, ih]
    · simp only [serve_pure, pure_bind, ih]

/-- **The game through the public call can be won**: a forger that relays one key generation, gives no approval and hands in a
published signature wins with positive chance. -/
theorem public_winnable [Wide] (c : Scene) (O : Oracles) (key : Keys c) (r : Run c.p) (g : 1 ≤ c.groups) (n : ℕ) :
    ∃ B : Public.Forger c, 0 < W.Pr (Public.game O key 1 n B) := by
  obtain ⟨k, m, sig, hk⟩ := drawn
  obtain ⟨ω, -, hd, -⟩ := Engine.Witness.exists_table (own c) c.ok 0 ⟨r, ⟨1, by show 1 < c.groups + 1; omega⟩, 0⟩ rfl GyreHelped.expand k
    (0, 0, 0, 0)
  let q : Prg c.p lock (Run c.p × Bytes × Bytes) := relayKey GyreHelped.expand slots (own c) r >>= fun _ => pure (r, m, sig)
  refine ⟨q.via passOn, ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)⟩
  have played : All calm ((q.via passOn).serve (Public.host O key ω) ([], first)) fun y => y.1 = (r, m, sig) ∧ y.2.1 = [] ∧ ∃ K,
      KeyDone GyreHelped.expand slots (own c) ω r k K y.2.2.record := by
    rw [passOn_serve, map_eq_bind_pure_comp, all_bind, via_bind]
    exact All.mono ((key_played (O := O) (key := key) calm_ok calm_off (own c) r hd).bind (Ψ := fun y st => y = (r, m, sig) ∧ ∃ K,
      KeyDone GyreHelped.expand slots (own c) ω r k K st.record) fun K st h => plays_pure ⟨rfl, K, h.1⟩) fun y h => ⟨h.1, rfl, h.2⟩
  obtain ⟨⟨_, _, st⟩, ⟨rfl, rfl, K, done⟩, can⟩ := played.aside
  refine (PMF.mem_support_iff _ _).1 (Can.bind (.sample (tables_support ω)) (Can.bind can (.pure (eq_true ?_).symm)))
  obtain ⟨⟨pub, hp⟩, ver⟩ := hk c r
  refine .inr ⟨?_, by rw [done.rest]; simp, ?_, by rw [done.rest]; simp, by rw [done.rest]; simp [State.lanes, State.empty]⟩
  · simp only [done.key]; exact ⟨pub, hp, ver pub hp⟩
  · rintro ⟨S, hS, h⟩
    obtain ⟨j, hj, hc⟩ := exists_mem_notMem_of_card_lt_card (s := c.Cs) (t := S) (hS ▸ c.few.2.1)
    cases h j (mem_sdiff.2 ⟨hj, hc⟩)

/-- **Scenes at the sizes of the cost tables**, with `h` corrupt helpers and `T - 1` corrupt holders. -/
theorem scenes_at_sizes : ∀ x ∈ Engine.Witness.sizes, ∃ c : Scene, c.toCommittee = ⟨x.2.1, x.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩ ∧
    #c.Ch = c.h ∧ #c.Cs = c.T - 1 ∧ 1 ≤ c.runs ∧ 1 ≤ c.groups ∧ ∃ τ, (c.size τ).val = 1 := by
  rintro ⟨T, N, M, h, κ, A⟩ hx
  have v : Committee.Valid ⟨N, T, M, h, κ, κ, A⟩ := by
    unfold Committee.Valid
    have : ∀ x ∈ Engine.Witness.sizes, (1 ≤ x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 ≤ 1024) ∧ (1 ≤ x.2.2.2.2.1 ∧ x.2.2.2.2.1 ≤ x.2.2.2.1 + 1 ∧ x.2.2.2.2.1 ≤ x.2.2.2.2.1 ∧
      2 * x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.1 - 2 < x.2.2.1) ∧ (2 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 128) ∧
      (x.2.2.2.2.2 → 2 ≤ x.1 ∧ x.2.2.1 = x.2.1 ∧ x.2.2.2.1 + 1 = x.1) := by decide
    exact this _ hx
  obtain ⟨⟨a1, a2, -⟩, ⟨a3, -, -, a4⟩, -, a5⟩ := id v
  dsimp only at a1 a2 a3 a4 a5
  have c1 : #{j : Fin M | j.val < h} = h := by rw [Fin.card_filter_val_lt]; omega
  have c2 : #{i : Fin N | i.val < T - 1} = T - 1 := by rw [Fin.card_filter_val_lt]; omega
  exact ⟨⟨⟨N, T, M, h, κ, κ, A⟩, v, {j | j.val < h}, {i | i.val < T - 1}, 1, 1, ⟨c1.le, by rw [c2]; dsimp only; omega, fun e j i hj => by
      have := (a5 e).2.2
      simp only [mem_filter, mem_univ, true_and, hj]; omega⟩,
    ⟨Nat.one_le_two_pow, by decide⟩, bump, bump_ne, fun _ => 1, seeds, seeds_new⟩, rfl, c1, c2, le_rfl, le_rfl, 0, rfl⟩
end Refine.GyreHelpedBatch.Play.Witness
