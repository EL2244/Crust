import Ogive.Witness.Runs.PairsSteps
/-! # Two pairs sign from the slots -/
noncomputable section
namespace Ogive.Witness.Runs.Slots
open Classical Common Common.Hop Function Pairs
open Rime.Live.Sign (ev ev_bind ev_map ev_pure mem_unif)
open Finset hiding image
open Shared.Games.Lifted.OneH.Live (Path path_map)
open Shared.Games.Roster.Core.Wit
attribute [local irreducible] picks pick₀ mu₀ digest takeBlock signature listed total sent Pairs.commit Pairs.open Pairs.list flags
set_option maxRecDepth 100000
variable {α : Type}

abbrev Whole := (Rho × Mat) × Option Pair × State true π.Γ
def host : (x : Ora f π.Γ ⊕ Move true π.Γ) → Whole → Pairs.Code true π.Γ (Reply true π.Γ x × Whole)
  | .inl z, σ => (·, σ) <$> z.answer
  | .inr m, (a, x, σ) => (fun r => (r.1, a, x, r.2)) <$> answer a x m σ
abbrev Answers : Rel (Reply true π.Γ) Whole := fun x s r => Path (zeros (π := π)) (host x s) r
/-- The runs of Toss, the attempts and the log. -/
abbrev Rest := List (Option (Tossed true π.Γ)) × Finset (Hash × ℕ) × List (Entry f π.Γ)
abbrev Keepers := Fin 4 → Pairs.Keeper true π.Γ
def stt (ks : Keepers) (x : Rest) : State true π.Γ := ⟨true, some 0, x.1, x.2.1, Fin.snoc ks .empty, x.2.2⟩
abbrev at' (ks : Keepers) (x : Rest) : Whole := (0, some 0, stt ks x)
theorem snoc_at (ks : Keepers) (p) : (Fin.snoc ks .empty : Fin 5 → _) (S p) = ks p := by fin_cases p <;> rfl
theorem snoc_update (ks : Keepers) (p k) : update (Fin.snoc ks .empty : Fin 5 → _) (S p) k = Fin.snoc (update ks p k) .empty := by
  funext i; fin_cases p <;> fin_cases i <;> rfl
theorem walk_send {m : Move true π.Γ} {σ : State true π.Γ} {y t} (e : Path (zeros (π := π)) (answer 0 (some 0) m σ) (y, t)) :
    Walk Answers (send m) (0, some 0, σ) (y, 0, some 0, t) := .call (path_map e)
theorem round {P : Fin 4 → Lead f π.Γ Move.Reply α} {a : Fin 4 → α} (A B : Keepers) (L : ℕ → Rest)
    (h : ∀ p ks, ks p = A p → Gets Answers (P p) (at' ks (L p)) (a p) (at' (update ks p (B p)) (L (p + 1)))) :
    Gets Answers (each 4 P) (at' A (L 0)) a (at' B (L 4)) := by
  let mix (k : ℕ) (p : Fin 4) := if p.val < k then B p else A p
  rw [show B = mix 4 from funext fun p => (if_pos p.2).symm]
  refine .each (fun k => at' (mix k) (L k)) fun p => ?_
  have := h p (mix p) (if_neg (lt_irrefl _))
  rwa [show update (mix p) p (B p) = mix (p + 1) from funext fun i => by fin_cases p <;> fin_cases i <;> rfl] at this
theorem at_step (m : Move true π.Γ) {ks x} {p : Fin 4} {y k A} (step : Pairs.Keeper true π.Γ → Pairs.Code true π.Γ (m.Reply × Pairs.Keeper true π.Γ))
    (e : answer 0 (some 0) m (stt ks x) = (stt ks x).at (S p) step) (e' : ks p = A) (h : ev (zeros (π := π)) (step A) = (y, k)) :
    Walk Answers (send m) (at' ks x) (y, at' (update ks p k) x) :=
  walk_send (path_ev (by rw [e, State.at, ev_map]; simp only [stt, snoc_at, e', h, snoc_update]))
theorem vector_zero : vector 0 0 = 0 := by simp [vector, image_zero']
theorem unpack_zero : unpack20 0 = 0 := by funext i; simp [unpack20]
def tossed (k : ℕ) : List (Option (Tossed true π.Γ)) := ((List.finRange 4).take k).map fun p => some ⟨S, p, 3, 0⟩
def used (k : ℕ) : List (Option (Tossed true π.Γ)) := (List.finRange 4).map fun p => if p.val < k then none else some ⟨S, p, 3, 0⟩
def logOf (k : ℕ) : List (Entry f π.Γ) := (((List.finRange 4).take k).map fun p => ⟨S p, 0, r⟩).reverse
abbrev last : Rest := (used 4, block 0 0 3, logOf 4)
theorem run_all : Walk Answers (slotted S 3 2 1 0) (0, some 0, .start) (([], π.sig f), at' K₅ last) := by
  have c : row15.Checked 0 := by unfold Row.Checked; rw [Rime.Live.Sign.scaled_zero]; exact Rime.Live.keyCheck_zero _ _ _ _ (by decide)
  have ora (s : Whole) (z) : Answers (.inl z) s (ev (zeros (π := π)) z.answer, s) := path_map (path_ev rfl)
  let E : Keepers := fun _ => .empty
  refine Gets.done (.bind (a := 0) (t := at' E (tossed 0, ∅, [])) (.mk (walk_send (path_ev ?_))) ?_)
  · have : (Fin.snoc E .empty : Fin 5 → _) = fun _ => .empty := funext fun i => by fin_cases i <;> rfl
    simp [answer, State.start, Option.filter, c, image_zero', stt, tossed, this]; rfl
  refine .bind (round (a := fun _ => 0) E E (fun k => (tossed k, ∅, [])) fun p ks e => .mk (walk_send ?_)) ?_
  · have h : (stt ks (tossed p, ∅, [])).key.isSome ∧ S p ≠ π.u ∧ Seated _ S ∧ 1 ≤ 3 ∧ 3 ≤ 4096 ∧ ∃ q, S q = S p :=
      ⟨rfl, by fin_cases p <;> decide, seated, by decide, by decide, p, rfl⟩
    rw [← e, update_eq_self, answer, toss, dif_pos h, show h.2.2.2.2.2.choose = p from inj h.2.2.2.2.2.choose_spec,
      show tossed (p + 1) = tossed p ++ [some ⟨S, p, 3, 0⟩] from by fin_cases p <;> rfl]
    exact path_map_iff.2 ⟨0, ⟨_, mem_unif _, rfl⟩, rfl⟩
  refine .bind (round (a := fun _ => ()) E K₀ (fun k => (used k, ∅, [])) fun p ks e => .lift (walk_send (path_ev ?_))) ?_
  · have g : (used p)[p.val]?.join = some ⟨S, p, 3, 0⟩ := by fin_cases p <;> rfl
    have s : (used p).set p none = used (p + 1) := by fin_cases p <;> rfl
    simp only [answer, keep, stt, g, s, Option.filter, decide_true, if_true, Option.elim_some, State.at, ev_map, ev_H, low, snoc_at, snoc_update, e, K₀, pool, E]
  refine .bind (gets_hashes (ora _) _) ?_
  rw [show ev (seen (π := π)) (H (f := f) (.pool S 3 fun _ => 0)) = (0 : Hash) from rfl]
  refine .bind (round (a := fun p => (0, sent (f := f) (π := π) p, 0)) K₀ K₁ (fun _ => (used 4, ∅, [])) fun p ks e =>
    .mk (at_step (.commit (S p) 0 0 3) (fun k => Pairs.commit 0 0 (S p) k 0 3) rfl e (ev_commit' p))) ?_
  erw [total_eq (f := f) (π := π)]
  refine .bind (round (a := fun _ => 0) K₁ K₂ (fun k => (used 4, if k = 0 then ∅ else block 0 0 3, [])) fun p ks e =>
    .mk (walk_send (m := .open (S p) 0 0 3 0 (total (f := f) (π := π)) 0) (path_ev ?_))) ?_
  · have u : (if p.val = 0 then ∅ else block 0 0 3) ∪ block 0 0 3 = block (0 : Hash) 0 3 := by split <;> simp
    have n : #(block (0 : Hash) 0 3) ≤ π.Γ.Qa := card_image_le.trans (by decide)
    simp only [answer, stt, u, if_pos n, State.at, ev_map, snoc_at, e, ev_open' p, snoc_update]; simp
  simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, sum_const_zero, add_zero]
  refine .bind (round (a := fun _ => ()) K₂ K₃ (fun _ => (used 4, block 0 0 3, [])) fun p ks e =>
    .mk (at_step (.take (S p) 0 0 3 0) (fun k => takeBlock k 0 0 3 0) rfl e (ev_take' p))) (.bind (gets_hashes (ora _) _) ?_)
  erw [ev_listed]
  dsimp only
  refine .bind (round (a := fun _ => 0) K₃ K₄ (fun k => (used 4, block 0 0 3, logOf k)) fun p ks e => .mk (walk_send (m := .list (S p) r) (path_ev ?_))) ?_
  · simp only [answer, ev_orElse, ev_oBind, ev_need, stt, Option.bind_some, snoc_at, e, ev_list, ev_oPure, Option.elim_some, snoc_update]
    fin_cases p <;> rfl
  simp only [Prod.fst_zero, Prod.snd_zero]
  erw [show (fun g : Fin 2 => ∑ p : Fin 4, if groupOf p = g then (0 : Key) else 0) = 0 from funext fun _ => by simp]
  refine .bind (round (a := fun p => (some 0, out p)) K₄ K₅ (fun _ => last) fun p ks e =>
    .mk (at_step (.flags (S p) 0 0 3 (some 0)) (fun k => flags 0 (vector 0 0) 0 k 0 0 3 (some 0)) rfl e (vector_zero ▸ ev_flags p))) ?_
  refine .bind (.same (v := fun _ => 0) fun p => .need rfl) (.bind (gets_hashes (ora _) _) (.bind (gets_hashes (ora _) _) ?_))
  erw [ev_picks']
  refine .bind (.need (a := (1, att f π 0 1, pick₀)) rfl) (.bind (.same (v := 0) fun g => gets_hashes (ora _) _) ?_)
  refine .bind (a := (0, ![1, 0])) (.bind (.bind (.same (v := fun p => ((out p).1 0 + 0, 0 + 0)) fun p => gets_hashes (ora _) _) (.bind (.test (by decide))
    (.bind (.same (v := 0) fun g => gets_hashes (ora _) _) (.pure' (congrArg (Prod.mk 0) (by decide)))))) .pure) ?_
  refine .bind (.same (v := fun p => ((out p).1 1 + 0, 0 + 0)) fun p => gets_hashes (ora _) _) (.bind (.test ⟨rfl, by decide⟩) ?_)
  refine .bind (.same (v := fun _ => unpack20 (0 + 0)) fun p => gets_hashes (ora _) _) ?_
  rw [show f.add (fun _ : Fin 4 => unpack20 (0 + 0)) = 0 from by simp [Form.add, unpack_zero], ← ev_signature ok _ 0 0 1 (att f π 0 1) rfl]
  exact gets_hashes (ora _) _
theorem played : 0 < (game Signed).chance (slotted S 3 2 1) := by
  have e : game (Γ := π.Γ) Signed = .on Ora.law (do let a ← sample (unif (Rho × Mat)); let x ← sample π.Γ.D.piece; pure (a, a, x, (State.start : State true π.Γ)))
      host fun o s => s.2.2.key.elim (pure false) fun k => wins Signed (.of s.1 (vector s.1.2 k)) s.2.2.log o := by
    unfold game; congr 1; funext x s; rcases x with z | x <;> rfl
  rw [e]
  refine chance_pos (zeros_mem (π := π)) ⟨(0, 0, some 0, .start), _, ⟨_, mem_unif _, _, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩, run_all.path,
    AllLive.Witness.path_true ?_⟩
  simp only [stt, Option.elim_some, Prod.snd_zero, vector_zero]
  exact signed (π := π) fun u => u ⟨⟨S 0, 0, r⟩, by simp [logOf, List.finRange_succ], rfl, fun l _ =>
    List.mem_reverse.2 (List.mem_map.2 ⟨l, by fin_cases l <;> decide, rfl⟩)⟩
end Slots
theorem slotted_played : Slotted := ⟨Slots.π.Γ, Slots.S, rfl, rfl, fun A _ => ⟨_, rfl, .inr fun p => by
  rw [image_second]; simp only [RimeCapped.OnGrid, Common.modq]; decide +kernel, Slots.value15 A⟩, by decide, Slots.played⟩
end Ogive.Witness.Runs
