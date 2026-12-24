import Ogive.Witness.ThreeSteps
/-! # Three signers sign on the second of three places, and list the third again -/
noncomputable section
namespace Ogive.Witness.Run3
open Classical Common Common.Hop Function Three
open Rime.Live.Sign (ev ev_bind ev_each ev_map ev_pure ev_mem mem_unif)
open Finset hiding image
open AllLive.Witness (Runs path_true)
open Shared.Games.Roster.Core.Wit
attribute [local irreducible] picks pick₀ mu₀ w₀ digest commit «open» takeBlock Three.list score release reclaim signature listed tables pid
variable {α : Type}

abbrev Whole := (Rho × Mat) × Option Pair × State Γ
def host : (x : Ora .three Γ ⊕ Move Γ) → Whole → Three.Code Γ (Reply Γ x × Whole)
  | .inl z, σ => (·, σ) <$> z.answer
  | .inr m, (a, x, σ) => (fun r => (r.1, a, x, r.2)) <$> answer a x m σ
def making (t : Option (Hash × Named Γ)) : Hash → Option (Making Γ) := update (fun _ => none) pid (some ⟨S, 16, 16, t⟩)
def stt (ks : Fin 5 → Three.Keeper Γ) (log : List (Entry .three Γ)) : State Γ := ⟨true, some 0, making (some (pid, ⟨0, 0⟩)), 16, ks, log⟩
abbrev at' (ks : Fin 5 → Three.Keeper Γ) (log : List (Entry .three Γ)) : Whole := (0, some 0, stt ks log)
def mix (k : ℕ) (A B : Fin 3 → Three.Keeper Γ) (i : Fin 5) : Three.Keeper Γ :=
  if h : i.val < 3 then if i.val < k then B ⟨i, h⟩ else A ⟨i, h⟩ else .empty
theorem mix_next (A B C) : mix 3 A B = mix 0 B C := by funext i; by_cases h : i.val < 3 <;> simp [mix, h]
theorem runs_send {m : Move Γ} {σ : State Γ} {y t} (e : ev zeros (answer 0 (some 0) m σ) = (y, t)) :
    Runs zeros host (send m) (0, some 0, σ) (y, 0, some 0, t) := .call ((ev_map ..).trans (congrArg (fun r => (r.1, 0, some 0, r.2)) e))
theorem round {P : Fin 3 → Moves .three Γ Move.Reply α} {a : Fin 3 → α} (A B C) (L : ℕ → List (Entry .three Γ))
    (h : ∀ p ks, ks (S p) = A p → Runs zeros host (P p) (at' ks (L p)) (a p, at' (update ks (S p) (B p)) (L (p + 1)))) :
    Runs zeros host (each 3 P) (at' (mix 0 A B) (L 0)) (a, at' (mix 0 B C) (L 3)) := by
  rw [← mix_next A B C]
  refine .each (fun k => at' (mix k A B) (L k)) fun p => ?_
  have := h p (mix p A B) (by fin_cases p <;> rfl)
  rwa [show update (mix p A B) (S p) (B p) = mix (p + 1) A B from funext fun i => by fin_cases p <;> fin_cases i <;> rfl] at this
theorem at_step (m : Move Γ) {ks log} {p : Fin 3} {y k A} (step : Three.Keeper Γ → Three.Code Γ (m.Reply × Three.Keeper Γ))
    (e : answer 0 (some 0) m (stt ks log) = (stt ks log).at (S p) step) (e' : ks (S p) = A) (h : ev zeros (step A) = (y, k)) :
    Runs zeros host (send m) (at' ks log) (y, at' (update ks (S p) k) log) :=
  runs_send (by rw [e, State.at, ev_map, show (stt ks log).keepers = ks from rfl, e', h]; simp only [stt])
theorem ev_pid : ev zeros (sample (unif Hash) : Three.Code Γ _) = pid := by unfold pid; rfl
theorem vector_zero : vector (Γ := Γ) 0 0 = 0 := by simp [vector, image_zero']
def logOf (rq : Ask .three Γ) (old : List (Entry .three Γ)) (k : ℕ) : List (Entry .three Γ) :=
  (((List.finRange 3).take k).map fun p => ⟨S p, 0, rq⟩).reverse ++ old
theorem list_step (rq old) (p : Fin 3) (ks k) (h : ev zeros (Three.list (ks (S p)) (.of 0 0) rq).run = some (0, 0, k)) :
    Runs zeros host (send (.list (S p) rq)) (at' ks (logOf rq old p)) (some 0, at' (update ks (S p) k) (logOf rq old (p + 1))) := by
  refine runs_send ?_
  simp only [answer, ev_orElse, ev_oBind, ev_need, stt, Option.bind_some, Prod.snd_zero, vector_zero, h, ev_oPure, Option.elim_some]
  fin_cases p <;> rfl
def r' : Ask .three Γ := { r with places := r.places.drop (1 + 1), msg := [0] }
def K₈ (p : Fin 3) : Three.Keeper Γ := { (K₇ p).setList 0 (some ⟨pid, mu₀, atts.drop 2, 0, .listed⟩) with
  free := fun x => if x ∈ r'.places then none else (K₇ p).free x }
theorem run_all : Runs zeros host (three S 3 1 0) (0, some 0, .start) (([], sig₀), at' (mix 0 K₈ K₈) (logOf r' (logOf r [] 3) 3)) := by
  have c : Checked (0 : Γ.Party → Pair) := fun S _ g => by
    have t (d) : Rime.times (fun _ => 0) (Rime.conj fun _ => 0) d = 0 := by simp [Rime.times]
    have p {n : ℕ} (l : Fin n) : Common.part (0 : Vec n ℤ) l = fun _ => 0 := rfl
    simp only [triple, Pi.zero_apply, smul_zero, sum_const_zero, add_zero, Row.Passes, Prod.fst_zero, Prod.snd_zero, p, t, mul_zero, sub_zero]
    exact ⟨by simp [row], by simp; positivity⟩
  have s1 : Runs zeros host (send (.deal 0)) (0, some 0, .start) (some 0, 0, some 0, ⟨true, some 0, fun _ => none, 0, fun _ => .empty, []⟩) :=
    runs_send (by simp [answer, State.start, Option.filter, c, image_zero'])
  have s2 : Runs zeros host (send (.pool S 16 16)) (0, some 0, ⟨true, some 0, fun _ => none, 0, fun _ => .empty, []⟩)
      (some pid, 0, some 0, ⟨true, some 0, making none, 0, fun _ => .empty, []⟩) :=
    runs_send (by simp only [answer]; rw [if_pos ⟨rfl, seated, by decide⟩, ev_map, ev_pid]; rfl)
  have s3 : Runs zeros host (send (.toss pid ⟨0, 0⟩)) (0, some 0, ⟨true, some 0, making none, 0, fun _ => .empty, []⟩)
      (some pid, at' (mix 0 (fun _ => .empty) K₀) []) :=
    runs_send (by
      simp only [answer, making, update_self, Option.filter, Option.isNone_none, true_and, show 0 + 16 ≤ Γ.Qa from le_rfl, decide_true, if_true,
        Option.elim_some, ev_map, update_idem, ev_pid, stt]
      rw [show mix 0 (fun _ => .empty) K₀ = fun _ => .empty from funext fun i => by fin_cases i <;> rfl])
  refine s1.bind (s2.bind (s3.bind ?_))
  simp only [Option.getD_some]
  refine .bind (round (a := fun _ => ()) _ K₀ K₁ (fun _ => []) fun p ks e => runs_send ?_) ?_
  · have h : S p ≠ Γ.u ∧ ∃ q, S q = S p := ⟨by fin_cases p <;> decide, p, rfl⟩
    have e2 : h.2.choose = p := seated.injective h.2.choose_spec
    simp only [answer, stt, making, update_self, dif_pos h, e2, e, ev_pure, K₀, pool]
  refine .bind (round (a := fun _ => some 0) _ K₁ K₂ (fun _ => []) fun p ks e =>
    (at_step (.commit (S p) pid 0 3) (fun k => commit 0 (S p) k pid 0 3) rfl e (ev_commit _ _ _ 3 (pools₀ p) (by simp [pool])) :)) ?_
  simp only [Option.getD_some, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero]
  erw [add_zero']
  refine .bind (round (a := fun _ => some 0) _ K₂ K₃ (fun _ => []) fun p ks e =>
    (at_step (.open (S p) pid 0 3 0 0) (fun k => «open» (S p) k pid 0 3 0 0) rfl e (ev_open _ _ _ 3 (pools₁ p) (by simp [K₁, Keeper.setBlock])) :)) ?_
  simp only [Option.getD_some, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, sum_const_zero, add_zero]
  refine .bind (round (a := fun _ => some ()) _ K₃ K₄ (fun _ => []) fun p ks e => at_step (.take (S p) pid 0 3 0) (fun k => takeBlock k pid 0 3 0) rfl e
    ((ev_take _ _ 3 (P := pool p 3 0) (by simp [K₂, Keeper.setBlock, pools₁]) (by simp [K₂, Keeper.setBlock])).trans (by rw [K₃, ← tries_eq]; rfl))) ?_
  refine .bind (runs_open (fun _ _ => rfl) _ _) ?_
  erw [ev_listed]
  dsimp only
  refine .bind (round (a := fun _ => some 0) _ K₄ K₅ (logOf r []) fun p ks e => list_step _ _ p ks _ (e ▸ ev_list _ p 0 r atts _
    (by simp [K₃, K₂, Keeper.release, Keeper.setBlock, pools₁]) ⟨rfl, rfl, rfl, rfl⟩ (by simp [r, request, List.range_succ]) (free₃ p)
    (by simp [K₃, K₂, K₁, K₀, Keeper.release, Keeper.setBlock, Keeper.setPool, Keeper.keep, Keeper.empty]))) ?_
  simp only [Option.getD_some, sum_const_zero]
  refine .bind (round (a := fun p => some (o p, 0, tables 3 p (update o (p + 1) 0) (update b (p + 1) 0) 0)) _ K₅ K₆ (fun _ => logOf r [] 3)
    fun p ks e => at_step (.score (S p) 0 (.first 3 0 0)) (fun k => score 0 (vector (Γ := Γ) 0 0) 0 k 0 (.first 3 0 0)) rfl e (vector_zero ▸ ev_score p)) ?_
  refine .bind (runs_open (fun _ _ => rfl) _ _) ?_
  erw [ev_picks _ _ _ _ 3 (att pid pid) (fun m hm => by interval_cases m <;> rfl) fun _ => rfl]
  simp only [Option.getD_some]
  refine .bind (round (a := fun _ => some 0) _ K₆ K₇ (fun _ => logOf r [] 3) fun p ks e => by
    rw [show o (p + 1) - 0 = o p from sub_zero _]
    exact at_step (.release (S p) 0 2 (o p)) (fun k => release 0 0 (S p) k 0 2 (o p)) rfl e (ev_release p)) ?_
  simp only [Option.getD_some, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, sum_const_zero]
  refine .bind (.each (a := fun _ => 0 - 0) (fun _ => _) fun p => runs_open (fun _ _ => rfl) _ _) ?_
  refine .bind (round (a := fun _ => some ()) _ K₇ K₈ (fun _ => logOf r [] 3) fun p ks e =>
    at_step (.reclaim (S p) 0 0) (fun k => pure (reclaim k 0 0)) rfl e (reclaim_eq p)) ?_
  refine .bind (round (a := fun _ => some 0) _ K₈ K₈ (logOf r' (logOf r [] 3)) fun p ks e => list_step _ _ p ks _ (e ▸ ev_list _ p 3 r' _ _
    (by simp [K₇, K₆, K₅, Keeper.release, Keeper.setList, Keeper.setPool]) ⟨rfl, rfl, rfl, rfl⟩ (by simp [r', r, request, List.range_succ])
    (by simp [r', r, request, List.range_succ, K₇, Keeper.release, atts, att]) (by simp [K₇, Keeper.release, Keeper.setList]))) ?_
  rw [if_pos ⟨by
    simp only [sub_zero]
    rw [List.finRange_succ, List.find?_cons_of_neg (by rw [word_eq 0 (by decide)]; decide), List.finRange_succ, List.map_cons,
      List.find?_cons_of_pos (by rw [word_eq _ (by decide)]; decide)]; rfl, by simp⟩,
    show Form.three.add (fun _ : Fin 3 => (0 - 0 : Resp)) = 0 from by simp [Form.add]]
  have := runs_open (h := host) (fun _ _ => rfl) (signature 0 0 [] 0 0 (1, att pid pid 1, pick₀) 0) (at' (mix 0 K₈ K₈) (logOf r' (logOf r [] 3) 3))
  rw [ev_signature _ _ _ _ _ rfl] at this
  exact this
def opening : Three.Code Γ ((Rho × Mat) × Whole) := do
  let a ← sample (unif (Rho × Mat)); let x ← sample Γ.D.piece; pure (a, a, x, (State.start : State Γ))
def closing (o : Forgery) (s : Whole) : Three.Code Γ Bool := s.2.2.key.elim (pure false) fun k => wins Signed (.of s.1 (vector s.1.2 k)) s.2.2.log o
theorem game_eq : game Signed = .on Ora.law opening host closing := by
  unfold game; congr 1; funext x s; rcases x with z | x <;> rfl
theorem played : 0 < (game Signed).chance (three S 3 1) := by
  rw [game_eq]
  refine chance_pos zeros_mem ⟨(0, 0, some 0, .start), _, ⟨_, mem_unif _, _, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩,
    path_iff.2 (run_all ▸ ev_mem zeros _), path_true ?_⟩
  simp only [closing, stt, Option.elim_some, Prod.snd_zero, vector_zero]
  exact signed₀ fun u => u ⟨⟨S 0, 0, r⟩, by simp [logOf, List.finRange_succ], rfl, fun l _ =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_reverse.2 (List.mem_map.2 ⟨l, by fin_cases l <;> decide, rfl⟩)))⟩
end Ogive.Witness.Run3
