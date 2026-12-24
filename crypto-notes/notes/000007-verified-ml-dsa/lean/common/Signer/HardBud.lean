import Signer.Mid
import Quant.Tools
/-! Budgets and requests of the wrapper and of the simulator. -/
namespace MlDsa.Signer
open Skel Skel.Q Classical Spec
open Problems (Y Env Key Rho Mat Sol bytesOf)
open Quant (PAsks QAsks)
open Cover (Rets)
variable {G : Reg XQ Y} {Q A Q' A' α β τ : Type}

namespace Hop.Hard
theorem bud_map {c : Q → Nat} {T : Prog Q A α} {n : Nat} (h : Prog.Budget c T n) (f : α → β) : Prog.Budget c (T.map f) n :=
  h.bind (m := 0) fun _ => trivial
theorem asks_bind {p : Q → Prop} {T : Prog Q A α} {f : α → Prog Q A β} (h : PAsks p T) (hf : ∀ a, PAsks p (f a)) :
    PAsks p (T.bind f) := by
  induction T with
  | ret x => exact hf x
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem asks_map {p : Q → Prop} {T : Prog Q A α} (h : PAsks p T) (f : α → β) : PAsks p (T.map f) := asks_bind h fun _ => trivial
theorem upTo_budget {c : Q → Nat} {stops : α → Bool} {f : Nat → Prog Q A α} {m : Nat} (h : ∀ κ, Prog.Budget c (f κ) m) (n κ : Nat) :
    Prog.Budget c (upTo stops f n κ) (m * n) := by
  induction n generalizing κ with
  | zero => trivial
  | succ n ih =>
    refine ((h κ).bind (m := m * n) fun p => ?_).mono (by rw [Nat.mul_succ]; omega)
    split
    · trivial
    · exact bud_map (ih _) _
theorem upTo_asks {p : Q → Prop} {stops : α → Bool} {f : Nat → Prog Q A α} (h : ∀ κ, PAsks p (f κ)) (n κ : Nat) :
    PAsks p (upTo stops f n κ) := by
  induction n generalizing κ with
  | zero => trivial
  | succ n ih =>
    refine asks_bind (h κ) fun p => ?_
    split
    · trivial
    · exact asks_map (ih _) _
/-- The state holds a reserve φ of queries. -/
theorem via_pot {c : Q → Nat} {c' : Q' → Nat} {cq n : Nat} {f : τ → Q → Prog Q' A' (A × τ)} (u : τ → Table XQ Y) (φ : τ → Nat)
    (hf : ∀ t q, ∃ m, m ≤ c q + φ t ∧ Prog.Budget c' (f t q) m ∧ Rets (fun r => m + φ r.2 ≤ c q + φ t) (f t q))
    {T : QP G Q A α} (hT : T.Budget c cq n) (t : τ) : (T.via f u t).Budget c' cq (n + φ t) := by
  induction T generalizing n t with
  | ret x => trivial
  | ask q k ih =>
    obtain ⟨m, a, b, d⟩ := hf t q
    have := hT.1
    exact (Quant.budget_bind_rets (m := n + φ t - m) b d fun r hr => (ih r.1 (hT.2 r.1) r.2).mono (by omega)).mono (by omega)
  | coin d k ih => exact fun b hb => ih b (hT b hb) t
  | meas I k ih => exact fun o => ih o (hT o) t
  | qry v k ih => have := hT.1; exact ⟨by omega, (ih hT.2 t).mono (by omega)⟩
theorem land_budget (E : Env) (pad : Orc.Pad) {c : Q → Nat} {cq n : Nat} {T : QP G Q A α} (h : T.Budget c cq n) :
    (land E pad T).Budget c cq n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
  | meas I k ih => exact fun o => ih o (h o)
  | qry v k ih => exact fun _ => ⟨h.1, ih h.2⟩

theorem askH_budget {c : Low → Nat} {m : Nat} (p : XQ) (h : c (.inl p) ≤ m) : Prog.Budget c (askH p) m :=
  ⟨h, fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
theorem askR_budget {c : Low → Nat} {m : Nat} (r : Req) (h : c (.inr r) ≤ m) : Prog.Budget c (askR r) m :=
  ⟨h, fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
theorem askH_asks (p : XQ) : PAsks Low.bare (askH p) := ⟨trivial, fun a => by cases a <;> first | trivial | exact fun b => b.elim⟩
theorem askR_asks (μ : Bytes) : PAsks Low.bare (askR { μ }) :=
  ⟨⟨rfl, rfl⟩, fun a => by cases a <;> first | trivial | exact fun b => b.elim⟩

variable (E : Env) (pad : Orc.Pad) (k : Key)
/-- a bounds the cost of a query to the oracle, b that of an attempt. -/
theorem sign_budget {c : Low → Nat} {a b : Nat} (ha : ∀ p, c (.inl p) ≤ a) (hb : ∀ r, c (.inr r) ≤ b) (w : Top) (g quick ext msg rnd) :
    Prog.Budget c (wrap E pad k w (.sign g quick ext msg rnd)) (a + b * 1024) := by
  simp only [wrap]
  split
  · split
    · trivial
    · refine Prog.Budget.bind (n := a) ?_ fun μ => bud_map ?_ _
      · split
        · trivial
        · exact bud_map (askH_budget _ (ha _)) _
      · cases w.memo.lookup (rnd, μ) with
        | none => exact upTo_budget (fun _ => askR_budget _ (hb _)) _ _
        | some l => trivial
  · trivial
theorem xof_budget {c : Low → Nat} {a : Nat} (ha : ∀ p, c (.inl p) ≤ a) (w : Top) (p) : Prog.Budget c (wrap E pad k w (.xof p)) a := by
  simp only [wrap]
  refine bud_map ?_ _
  cases Orc.known E pad p with
  | none => exact askH_budget _ (ha _)
  | some y => trivial
theorem make_budget {c : Low → Nat} {a : Nat} (ha : ∀ p, c (.inl p) ≤ a) (w : Top) :
    Prog.Budget c (wrap E pad k w .make) (if w.made then 0 else a) := by
  simp only [wrap]
  split
  · trivial
  · intro ss _
    dsimp only
    split
    · trivial
    · exact bud_map (askH_budget _ (ha _)) _
theorem wrap_made (w : Top) (q : Cmd) : Rets (fun r => r.2.made = (w.made || q.isMake == 1)) (wrap E pad k w q) := by
  cases q with
  | xof p => exact Cover.rets_map _ fun _ => (Bool.or_false _).symm
  | make =>
    simp only [wrap]
    split
    · next h => exact (Bool.or_eq_true _ _).mpr (.inl h) ▸ h
    · intro ss _
      dsimp only
      split
      · exact (Bool.or_true _).symm
      · exact Cover.rets_map _ fun _ => (Bool.or_true _).symm
  | sign g quick ext msg rnd =>
    simp only [wrap]
    split
    · split
      · exact (Bool.or_false _).symm
      · exact Cover.rets_bind _ fun _ => Cover.rets_map _ fun _ => (Bool.or_false _).symm
    · exact (Bool.or_false _).symm
  | again g | expose g => exact Cover.rets_fail _
theorem wrap_asks (w : Top) (q : Cmd) : PAsks Low.bare (wrap E pad k w q) := by
  cases q with
  | xof p =>
    simp only [wrap]
    refine asks_map ?_ _
    cases Orc.known E pad p with
    | none => exact askH_asks _
    | some y => trivial
  | make =>
    simp only [wrap]
    split
    · trivial
    · intro ss _
      dsimp only
      split
      · trivial
      · exact asks_map (askH_asks _) _
  | sign g quick ext msg rnd =>
    simp only [wrap]
    split
    · split
      · trivial
      · refine asks_bind ?_ fun μ => asks_map ?_ _
        · split
          · trivial
          · exact asks_map (askH_asks _) _
        · cases w.memo.lookup (rnd, μ) with
          | none => exact upTo_asks (fun _ => askR_asks _) _ _
          | some l => trivial
    · trivial
  | again g | expose g => exact fun b => b.elim
theorem claim_budget {c : Low → Nat} {a : Nat} (ha : ∀ p, c (.inl p) ≤ a) (r) : Prog.Budget c (claim E k r) a := by
  unfold claim
  split
  · exact bud_map (askH_budget _ (ha _)) _
  · exact budget_fail _ _
theorem read_budget (l : Book) (p : XQ) : Prog.Budget (fun _ => 1) (l.read p) 1 := by
  unfold Book.read
  cases look l.ov p with
  | none => exact ⟨Nat.le_refl 1, fun _ => trivial⟩
  | some y => trivial
theorem sim_budget (A chal t) (l : Book) (q : Low) : Prog.Budget (fun _ => 1) (simStep A chal t l q) q.isXof := by
  cases q with
  | inl p => exact bud_map (read_budget l p) _
  | inr r => exact fun _ _ _ _ => trivial
end Hop.Hard
open Hop.Hard

theorem lowered_bare (E pad k) (A : AdvQ G) : Quant.QAsks Low.bare (lowered E pad k A) :=
  Quant.qasks_bind (Quant.qasks_via (p := fun _ => True) (I := fun _ => True) _ (fun _ _ _ _ => Cover.rets_true _)
    (fun t q _ _ => wrap_asks E pad k t q) (Quant.qasks_true _) trivial) fun r => Quant.qasks_ofProg (by
      unfold claim
      split
      · exact asks_map (askH_asks _) _
      · exact fun b => b.elim)
theorem lowered_req (E pad k) {A : AdvQ G} {n : Nat} (hn : A.Budget Cmd.isSign 0 n) :
    (lowered E pad k A).Budget Low.isReq 0 (1024 * n) :=
  (QP.Budget.via (c := fun q => 1024 * q.isSign) _ (fun w q => by
    cases q with
    | xof p => exact xof_budget E pad k (a := 0) (fun _ => Nat.le_refl 0) w p
    | make => exact (make_budget E pad k (a := 0) (fun _ => Nat.le_refl 0) w).mono (by split <;> exact Nat.zero_le _)
    | sign g quick ext msg rnd => exact sign_budget E pad k (a := 0) (b := 1) (fun _ => Nat.le_refl 0) (fun _ => Nat.le_refl 1) ..
    | again g | expose g => exact budget_fail _ _)
    (land_budget E pad (hn.scale 1024)) _).bind (m := 0) fun r => .ofProg (claim_budget E k (fun _ => Nat.le_refl 0) r)
theorem lowered_xof (E pad k) {A : AdvQ G} {cq q n : Nat} (hq : A.Budget Cmd.isXof cq q) (hn : A.Budget Cmd.isSign 0 n) :
    (lowered E pad k A).Budget Low.isXof cq (q + n + 2) :=
  (via_pot (c := fun x => x.isXof + x.isSign) _ (fun w : Top => if w.made then 0 else 1) (fun w x => by
    have r := wrap_made E pad k w x
    cases x with
    | xof p => exact ⟨1, Nat.le_add_right .., xof_budget E pad k (fun _ => Nat.le_refl 1) w p, r.mono fun a e => by
        rw [e]; cases w.made <;> exact Nat.le_refl _⟩
    | make => exact ⟨_, Nat.le_add_left .., make_budget E pad k (fun _ => Nat.le_refl 1) w, r.mono fun a e => by
        rw [e]; cases w.made <;> exact Nat.le_refl _⟩
    | sign g quick ext msg rnd =>
      exact ⟨1, Nat.le_add_right .., sign_budget E pad k (a := 1) (b := 0) (fun _ => Nat.le_refl 1) (fun _ => Nat.le_refl 0) ..,
        r.mono fun a e => by rw [e]; cases w.made <;> exact Nat.le_refl _⟩
    | again g | expose g => exact ⟨0, Nat.zero_le _, budget_fail _ _, Cover.rets_fail _⟩)
    (land_budget E pad (hq.add hn)) {}).bind (m := 1) fun r => .ofProg (claim_budget E k (fun _ => Nat.le_refl 1) r)
theorem Hop.Hard.simulate_budget {A : AdvQ G} {q n : Nat} (hq : A.Budget Cmd.isXof 1 q) (hn : A.Budget Cmd.isSign 0 n) (x t) :
    (simulateQ A x t).Budget (fun _ => 1) 1 (q + n + 2) :=
  QP.Budget.via _ (sim_budget _ _ _) (lowered_xof _ _ _ hq hn) _
theorem hard_budget {A : AdvQ G} {q n : Nat} (hq : A.Budget Cmd.isXof 1 q) (hn : A.Budget Cmd.isSign 0 n) (M : Mat) :
    ((hardQ A).short M).Budget (fun _ => 1) 1 (q + n + 3) ∧ ∀ t, ((hardQ A).dist M t).Budget (fun _ => 1) 1 (q + n + 3) ∧
      ∀ sb, ((hardQ A).solve sb M t).Budget (fun _ => 1) 1 (q + n + 3) :=
  ⟨fun _ _ _ _ => ((simulate_budget hq hn _ _).map _).mono (Nat.le_succ _), fun t => ⟨fun x _ =>
    (simulate_budget hq hn x t).bind (m := 1) fun r => .ofProg (by
      unfold free
      split
      · trivial
      · exact ⟨Nat.le_refl 1, fun _ => trivial⟩), fun _ _ _ => ((simulate_budget hq hn _ _).map _).mono (Nat.le_succ _)⟩⟩
end MlDsa.Signer
