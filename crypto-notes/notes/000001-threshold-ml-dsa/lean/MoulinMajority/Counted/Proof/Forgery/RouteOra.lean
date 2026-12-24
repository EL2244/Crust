import MoulinMajority.Counted.Proof.Forgery.RouteFun
import MoulinMajority.Counted.Proof.Programs.LawOra
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 2100
namespace MoulinMajority.Counted.Forgery.Route
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Common Cost.Val MoulinMajority.Counted.Programs
open MoulinMajority.Counted.Programs.Code (stemCode tie_made size_tie size_omega size_weights coded_bytes code_bytes each_fits keep_top topped chosen)
open Cost.Data (code)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {E : Library} {g : ℕ}

theorem row_held {n x : ℕ} (h : x < 2 ^ (8 * n)) :
    fits (8 * n + 2) (fun (v : Fin n → Fin 256) w => w = code v) (bytesOf (num x)) (num (x + 1 * 2 ^ (8 * n))) :=
  And.intro (code_bytes h).symm (code_bytes h ▸ Small.out (α := Fin n → Fin 256) _)
abbrev rowCode : Code := .comp (topCode (8 * 1280)) stemCode
abbrev tieCode : Code := .comp (.comp (Cost.upToBy .snd (.num 0) storeRound) (.pair .snd (.num 21))) (.pair .id (times (.num 21) (.num 0) (eachBody rowCode)))
section
variable [Flips E] [Tolls E g]
theorem row_ex (rid ω) (l : Fin 21) : Cost.Ex E 0 (ownPort E pieceAt pieceOf) (pair (code (Ora.tie rid ω)) (num l))
    (call (Piece.tie rid ω l)) (fits (8 * 1280 + 2) fun v w => w = code (α := Low) v) rowCode (2 ^ 19 + g * 11) := by
  have lab : (code (label "tie")).size = 114 := by decide +kernel
  have h := top_ex (E := E) (e := pieceAt) (d := pieceOf) (z := .tie rid ω l) (m := 8 * 1280) (s := 1300) (π := g * 11) rfl (by
    simp only [Val.size, lab, size_tie, Nat.size_zero, show Nat.size 2 = 2 from rfl]; omega) (by decide) le_rfl fun x => row_held (n := 1280)
  obtain ⟨y, m, e, p, q⟩ := (tie_made.spec E rid ω l (num 2) (code rid) (code ω) (num l) (And.intro rfl (Small.out rid)) (And.intro rfl (size_omega ω))
    (And.intro rfl ((Small.out l).trans (by decide +kernel)))).out
  refine (h.after (c' := stemCode) (k := 3 + (1 + (114 + m + 1) + 1) + 1) ?_).mono (fun _ _ => id) (by omega)
  change Prog.bind (Prog.bind (Prog.bind (run E tie_made.code (pair (pair (num 2) (pair (code rid) (code ω))) (num l))) _) _) _ = _
  rw [e, p.1, ← lab]; rfl
theorem tie_ex (rid ω) : Cost.Ex E 0 (ownPort E pieceAt pieceOf) (code (Ora.tie rid ω)) (oraWay (.tie rid ω)) (sized (2 ^ 18)) tieCode
    (2 ^ 28 + g * 231) := by
  have h := each_fits (k := 21) (row_ex (E := E) rid ω)
  have h' := h.mapThrough' (f := id) (r' := fun f w => w = code f) fun z =>
    Ev.store (b := 10242) (N := 21) ((ev_snd z.ok).as fun _ p l => coded_bytes (n := 1280) (p.1 l) le_rfl)
      (c' := .num 21) (m' := 6) (hn := ⟨⟨_, 6, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩⟩)
  rw [show ∀ p : Prog Piece Piece.Ans (Fin 21 → Low), id <$> p = p from Sim.bind_ret] at h'
  exact h'.mono (fun a _ p => ⟨p, p ▸ size_weights a⟩) (by simp only [show Nat.size 21 = 5 from rfl]; omega)
end
abbrev oraCode : Code := Cost.pick .fst [topped 2048 (.pair (.pair (.num 1) .snd) (.num 2048)), .comp (.keep 2) .snd, tieCode] 0
theorem ora_routes {k : Kit G} {β π t f : ℕ} [L : Lends E G k β π] [T : Tolls E g] (ht : far β g ≤ t) (hf : 2 ^ 29 + 2 ^ 14 + 16 * β + t ≤ f) :
    Routes E (oraPort β f) oraWay pieceAt pieceOf oraCode := by
  intro z v ⟨e, hs⟩
  cases e
  have few : g * 300 ≤ t := tolls_le ht
  cases z with
  | h y =>
    have l : (pair (num 1) (code y)).size ≤ big β + 2 := by change _ + (code y).size + _ ≤ _ at hs; change 2 + (code y).size + 1 ≤ _; omega
    have H := keep_top (E := E) (δ := 0) (π := t) (e := pieceAt) (d := pieceOf) (z := .h y) (v := code (Ora.h y)) (c := .pair (.pair (.num 1) .snd) (.num 2048))
      (j := 18) (s := big β + 2) (r := sized (2 ^ 18)) rfl rfl l le_rfl
      (toll_le (E := E) (e := pieceAt) (z := .h y) (m := 2048) rfl l (by decide) (tolls_le ht)) fun x hx =>
        coded_bytes (n := 256) (code_bytes (k := 256) hx).symm (by norm_num)
    exact chosen 0 rfl rfl H (by change _ ≤ f; unfold big; omega)
  | a rho =>
    have H : Cost.Ex E 0 (ownPort E pieceAt pieceOf) (code (Ora.a rho)) (call (Piece.a rho)) (sized (2 ^ 18)) (.comp (.keep 2) .snd) (2 ^ 19 + g * 300) := by
      refine ⟨.ask (u := .inr (2, code rho)) rfl fun a u ⟨ha, hu⟩ => ?_⟩
      change u ∈ (E.law 2 _).support at hu
      rw [(L.mat _).1] at hu
      obtain ⟨A, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
      obtain rfl : a = A := ha.trans (decode_code A)
      have := (L.mat (code rho)).2
      have : (code rho).size ≤ 258 := Small.out (α := Fin 32 → Fin 256) rho
      have : E.toll (.inr (2, code rho)) ≤ g * 300 := (T.mat _).trans (tolls_le le_rfl)
      refine .ret ⟨⟨rfl, (Small.out (α := Mat) a).trans (by decide +kernel)⟩, ?_⟩
      change 1 + (E.fee 2 (code rho) + 2 * (code rho).size) + 1 + (0 + E.toll (.inr (2, code rho))) ≤ _
      omega
    exact chosen 1 rfl rfl H (by change _ ≤ f; omega)
  | tie rid ω => exact chosen 2 rfl rfl (tie_ex rid ω) (by change _ ≤ f; omega)
end MoulinMajority.Counted.Forgery.Route
