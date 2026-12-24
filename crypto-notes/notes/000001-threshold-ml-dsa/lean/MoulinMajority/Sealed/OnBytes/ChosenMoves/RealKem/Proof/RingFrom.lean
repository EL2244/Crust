import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.RingRoute
/-! # From true keys in the game of the KEM to the tables at each choice of keys -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
open Halves (sz)
variable {G : Setup} {α β : Type} {K : MoulinMajority.Kem} {a b : Party G → Dig} {m : ℕ}

namespace From
def Free : WideAt G → Prop | .inl (.inl (.inr (.sent ..))) => False | _ => True
/-- The tables agree beside the ciphertexts, which the left side keeps in its list. -/
structure Tabs (s : Ringed G) (T T' : Tab (Wide G)) : Prop where
  (same : ∀ z, Free z → T z = T' z) (sent : ∀ i u t j, T' (sz i u t j) = s.1.sent.lookup (i, u, t, j))
theorem Tabs.keep {s : Ringed G} (T T' : Tab (Wide G)) (z v) (p : Free z) (h : Tabs s T T') : Tabs s (put T z v) (put T' z v) := by
  refine ⟨fun y u => ?_, fun i u t j => by rw [put_ne _ _ fun e => by subst e; exact p]; exact h.sent ..⟩
  by_cases c : y = z
  · subst c; rw [put_self, put_self]
  · rw [put_ne _ _ c, put_ne _ _ c]; exact h.same y u
theorem Tabs.add {s : Ringed G} {T T' : Tab (Wide G)} (h : Tabs s T T') (i u t j c l) : Tabs (s.sent (i, u, t, j) c l) T (put T' (sz i u t j) c) := by
  refine ⟨fun y p => by rw [put_ne _ _ fun e => by subst e; exact p]; exact h.same y p, fun i' u' t' j' => ?_⟩
  rw [lookup_sent]; split_ifs with e
  · cases e; exact put_self ..
  · rw [put_ne _ _ fun c => e (by cases c; rfl)]; exact h.sent ..
variable (K a b m)
abbrev sec (j : Party G) (c : Ct) : Short := decaps K (mixed a b j) c
def left (z : Prim G) (s : Ringed G) : Wides G (z.Ans × Ringed G) := (ringHost K true m true z s).via (route'' true (sec K a b))
def right (z : Prim G) (l : Learnt G) : Wides G (z.Ans × Learnt G) := (learning z l).via (direct 6)
def Rel (n : ℕ) (s : Ringed G) (T : Tab (Wide G)) (l : Learnt G) (T' : Tab (Wide G)) : Prop :=
  True' K a b s ∧ s.2.2.length + n ≤ m ∧ l = @known (keyData K (mixed a b)) G ∧ Tabs s T T'
variable {K a b m}
theorem step (z : Sized K) (x : Prim G) (n s T l T') (W : x.Ans × Ringed G → Wides G Bool) (W' : x.Ans × Learnt G → Wides G Bool) (d : ℝ≥0∞) (no : ¬ Prim.kems x)
    (r : Rel K a b m (n + x.sends.toNat) s T l T') (u : ∀ y s T l T', Rel K a b m n s T l T' →
      lazy (@wideLaw (keyData K (mixed a b)) G) (W (y, s)) T true ≤ lazy (@wideLaw (keyData K (mixed a b)) G) (W' (y, l)) T' true + d) :
    lazy (@wideLaw (keyData K (mixed a b)) G) (left K a b m x s >>= W) T true ≤
      lazy (@wideLaw (keyData K (mixed a b)) G) (right x l >>= W') T' true + (d + x.sends.toNat * fails K (mixed a b)) := by
  obtain ⟨tr, len, hl, tb⟩ := r
  have same (q : Wides G x.Ans) (o : Only Free q) (e : left K a b m x s = (·, s) <$> q) (e' : right x l = (·, l) <$> q) :
      lazy (@wideLaw (keyData K (mixed a b)) G) (left K a b m x s >>= W) T true ≤
        lazy (@wideLaw (keyData K (mixed a b)) G) (right x l >>= W') T' true + (d + x.sends.toNat * fails K (mixed a b)) := by
    rw [e, e']
    exact (same_step (fun T T' y p (h : Tabs s T T') => h.same y p) Tabs.keep o (fun y T T' h => u y s T l T' ⟨tr, by omega, hl, h⟩) tb).trans
      (add_le_add le_rfl (add_le_add le_rfl (by simp)))
  have one (w : WideAt G) (p : Free w) : Only Free (.ask w .ret : Wides G _) := ⟨p, fun _ => trivial⟩
  cases x with
  | ora y | side y => exact same _ (one (.inl (.inr y)) trivial) rfl rfl
  | ask y => exact same _ (one (.inl (.inl (.inl (.base y)))) trivial) rfl rfl
  | nonce i y => exact same _ (one (.inl (.inl (.inl (.nonce i y)))) trivial) rfl rfl
  | seeds i y th => exact same _ (one (.inl (.inl (.inl (.seeds i y th)))) trivial) rfl rfl
  | encaps | reveal => exact absurd rfl no
  | more y =>
    cases y with
    | half k i j h =>
      refine same (route'' true (sec K a b) (.inl (.inl (.inr (.half k i j h))))) ?_ ?_ ?_
      · rw [route_half]; split_ifs <;> exact one _ trivial
      · show route'' true (sec K a b) (.inl (.inl (.inr (.half k i j h)))) >>= (fun y => pure (y, s)) = _
        exact bind_pure_comp ..
      · rw [route_half, right, learning, hl]
        by_cases c : j ∉ G.corrupt ∧ k = sec K a b j (h.from i j)
        · rw [if_pos ⟨c.1, (@mem_known G (keyData K (mixed a b)) ..).2 ((opens_eq ..).trans (congrArg some c.2.symm))⟩, if_pos ⟨rfl, c⟩]; rfl
        · rw [if_neg fun v => c ⟨v.1, (Option.some.inj ((opens_eq ..).symm.trans ((@mem_known G (keyData K (mixed a b)) ..).1 v.2))).symm⟩, if_neg fun v => c v.2]; rfl
    | source c => exact same _ (one (.inl (.inl (.inr (.base (.source c))))) trivial) rfl rfl
    | pad k rid n => exact same _ (one (.inl (.inl (.inr (.base (.pad k rid n))))) trivial) rfl rfl
    | context ps ρ ρ' => exact same _ (one (.inl (.inl (.inr (.base (.context ps ρ ρ'))))) trivial) rfl rfl
    | coins v t i j => exact same _ (one (.inl (.inl (.inr (.base (.coins v t i j))))) trivial) rfl rfl
    | wide v => exact same _ (one (.inl (.inl (.inr (.base (.wide v))))) trivial) rfl rfl
    | cohort v ρ => exact same _ (one (.inl (.inl (.inr (.base (.cohort v ρ))))) trivial) rfl rfl
  | half i j h =>
    refine same (atExtra (.half i j h)) (one _ trivial) ?_ rfl
    rw [left, ring_half, Hop.via_map, ringHalf, tr.secret]
    refine congrArg _ ?_
    show route'' true (sec K a b) (.inl (.inl (.inr (.half _ i j h)))) >>= pure = _
    rw [bind_pure, route_half, if_pos ⟨rfl, by simpa [Prim.kems] using no, rfl⟩]
  | eval h v R =>
    cases h with
    | none => rcases v with (_ | _ | _) | _ <;> exact same (direct 6 (.eval none _ R)) ⟨trivial, fun _ => one _ trivial⟩ rfl rfl
    | some h => rcases v with (_ | _ | _) | _ <;> exact same (direct 6 (.eval (some h) _ R)) ⟨trivial, fun _ => one _ trivial⟩ rfl rfl
  | send i y t j =>
    have hr : right (.send i y t j) l >>= W' = .ask (sz i y t j) fun c => W' (c, l) := rfl
    rw [hr]
    rcases e : s.1.sent.lookup (i, y, t, j) with _ | c
    swap
    · rw [left, ring_again K s e, lazy_ask_some _ ((tb.sent ..).trans e), ← add_assoc]
      exact le_add_right (u c s T l T' ⟨tr, by omega, hl, tb⟩)
    rw [lazy_new _ ((tb.sent ..).trans e)]
    replace len : s.2.2.length + (n + 1) ≤ m := len
    by_cases c : j ∈ G.corrupt
    · rw [show @wideLaw (keyData K (mixed a b)) G (sz i y t j) = _ from sent_bad (mixed a b) c, avg_map, left, ring_corrupt K s e c]
      refine (lazy_drawn ..).trans_le ?_
      rw [← add_assoc, ← avg_plus]
      refine le_add_right (avg_le_avg fun v _ => u _ _ T l _ ⟨tr.add _ _ nofun, ?_, hl, tb.add ..⟩)
      show (s.2.2 ++ []).length + n ≤ m
      rw [List.append_nil]; omega
    · have ej : mixed a b j = a j := if_neg c
      rw [show @wideLaw (keyData K (mixed a b)) G (sz i y t j) = _ from sent_eq (mixed a b) c, avg_map, left, ring_challenge K s e c (by omega), tr.ring, ej]
      refine (lazy_drawn ..).trans_le ?_
      rw [Shared.Gauss.Tool.Hyb.avg_prod]
      refine avg_fail (d := a j) (fun v => avg_one _ fun _ => lazy_le_one ..) (fun v nf => (avg_le_avg fun w _ => ?_).trans_eq (avg_const ..)) (ej ▸ failAt_le_fails (K := K) (mixed a b) j)
      refine u _ _ T l _ ⟨tr.add _ _ fun q mq => ?_, ?_, hl, tb.add ..⟩
      · rw [List.mem_singleton.1 mq]; exact good_of z nf
      · show (s.2.2 ++ [_]).length + n ≤ m
        rw [List.length_append, List.length_singleton]; omega
theorem told_eq (D : Data) (p : Prims G Bool) : (primed G 6).chance ((learner G).run fun _ => p) =
    (lazy (wideLaw G) (p.serve right (known G) >>= fun r => pure r.1) (fun _ => none) true).toReal := by
  have e : (learner G).run (fun _ => p) () = p.serve learning (known G) >>= fun r => pure r.1 := by
    refine Eq.trans ?_ (show Hop.play (pure ((), known G)) learning (fun b _ => pure b) (fun _ => p) = _ from rfl)
    rw [← aside_alone (learner G).ν (Hop.play ..), alone, via_play]; rfl
  rw [primed, chance_on]
  refine congrArg (fun p => (lazy (wideLaw G) p (fun _ => none) true).toReal) ?_
  show ((learner G).run (fun _ => p) ()).serve _ () >>= (fun r => pure r.1) = _
  rw [serve_plain, bind_map_left, e]
  refine (bind_pure _).trans ?_
  rw [Hop.via_bind, Hop.via_serve]; rfl
end From
theorem fromRing : FromRing := fun G K C m e f z P => by
  rw [ring_eq, meanR]
  refine real_le z (avg_one _ fun x => ENNReal.ofReal_le_one.2 (chance_le_one ..)) ?_
  rw [← KemHyb.avg_mul_left', ← avg_sum]
  refine le_trans ?_ (avg_mixed _).le
  refine avg_le_avg fun a _ => avg_le_avg fun b _ => ?_
  rw [From.told_eq, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← @lazy_route G true (From.sec K a b) (keyData K (mixed a b)), Hop.via_bind, Hop.via_serve]
  exact counted_budget (l := fun b _ => b) (l' := fun b _ => b) (Rel := From.Rel K a b m) (From.step z) (fun _ _ _ _ _ _ _ => rfl) _ m _ _ _ _ (P.sends _) (P.kems _)
    ⟨⟨rfl, rfl, nofun⟩, (Nat.zero_add m).le, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
