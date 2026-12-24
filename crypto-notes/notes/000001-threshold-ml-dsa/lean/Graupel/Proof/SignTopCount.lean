import Graupel.Proof.SignBase
import Graupel.Proof.SignLockParts
import Graupel.Proof.SignLockServe
open Common.Hop
noncomputable section
namespace Graupel.Proof.Sign
open Classical Function Graupel.Proof.Games Common
open Graupel.Proof.Hops.Keygen (leaves_fmap leaves_mono)
open Common.Law (Calls Spends)
open Graupel.Proof.Sign.Boxed (calls_digest calls_forges calls_read calls_written calls_fresh)
attribute [local irreducible] Signer.least offsetPoint firstGood
variable {Q Z β γ ρ σ κ : Type} {R : Q → Type} {V : Z → Type} {mark : Q → Bool} {d a w : ℕ} {C : Caps} {E : Engine}

theorem drawn {α : Type} {p : PMF α} {f : α → Prog Q R β} (h : ∀ y, Calls mark (f y) w) : Calls mark (sample p >>= f) w :=
  fun y _ => h y
theorem leaves_drawn {α : Type} {p : PMF α} {f : α → Prog Q R β} {P : β → Prop} (h : ∀ y, Leaves P (f y)) :
    Leaves P (sample p >>= f) := h
structure Counts (c : Code R V β γ ρ σ) (mark : Q → Bool) (d a w : ℕ) : Prop where
  (hash : ∀ s y, Calls mark (c.hash s y) d) (more : ∀ x n s, Calls mark (c.more x n s) w)
  (split : ∀ x b, Calls mark (c.split x b) w) (opens : ∀ x mu b s, Calls mark (c.opens x mu b s) a)
  (closes : ∀ x h, Calls mark (c.closes x h) w) (room : 2 * d + a ≤ w ∧ 6 * d ≤ w)
theorem use_calls {c : Code R V β γ ρ σ} (hh : ∀ s y, Calls mark (c.hash s y) d) (hs : ∀ x b, Calls mark (c.split x b) w)
    (ho : ∀ x mu b s, Calls mark (c.opens x mu b s) a) (hc : ∀ x h, Calls mark (c.closes x h) w) (room : 2 * d + a ≤ w)
    (pk u s) : Calls mark (c.serve C pk (.use u) s) w := by
  obtain ⟨t, s⟩ := s
  rcases u with x | x
  · by_cases h : ∃ b, Ready C x t b
    swap; · rw [serve_refused _ _ _ _ (not_exists.1 h)]; trivial
    obtain ⟨b, h⟩ := h
    cases m : x.m with
    | none => rw [serve_split _ _ _ _ h m]; exact Law.calls_map.2 (hs ..)
    | some m' => rw [serve_opens _ _ _ _ h m]; exact calls_le (calls_digest (hh s) _) (fun _ => Law.calls_map.2 (ho ..)) room
  · by_cases h : ∃ n a z, t.stage x.τ = .ready n a z
    · obtain ⟨n, a, z, h⟩ := h; rw [serve_lock _ _ _ _ h]; exact Law.calls_map.2 (hc ..)
    · rw [serve_locked _ _ _ _ fun n a z e => h ⟨n, a, z, e⟩]; trivial
theorem Counts.serve {c : Code R V β γ ρ σ} (h : Counts c mark d a w) (pk) (x : Call Z γ) (hx : ¬ x.isOra) (s) :
    Calls mark (c.serve C pk x s) w := by
  rcases x with z | x | u
  exacts [(hx rfl).elim, Law.calls_map.2 (h.more ..), use_calls h.hash h.split h.opens h.closes h.room.1 ..]
theorem Counts.forges {c : Code R V β γ ρ σ} (h : Counts c mark d a w) (pk o s) : Calls mark (c.forges pk o s) w :=
  Law.calls_mono (calls_forges h.hash o s) h.room.2
theorem Counts.hosting {code : κ → Code R V β γ ρ σ} {key : κ → PK} {Inv : κ × Tries β × σ → Prop}
    (h : ∀ k, Counts (code k) mark d a w) (x : Call Z γ) (hx : ¬ x.isOra) (s)
    (keep : Leaves (fun r => Inv (s.1, r.2)) ((code s.1).serve C (key s.1) x s.2)) :
    Law.Spends mark (Sign.hosting C code key x s) w fun y _ => Inv y.2 :=
  Law.spends_map.2 (spends_of ((h s.1).serve _ x hx s.2) keep)
variable {up : (z : Inner) → Prog Q R z.Ans} (h : ∀ z, Calls mark (up z) d)
include h
theorem calls_covered (x z sd) : Calls mark (covered up x z sd) d := Law.calls_map.2 (h _)
theorem real_counts {ora : σ → (z : Z) → Prog Q R (V z)} {more : γ → ℕ → σ → Prog Q R (Option (ρ × List E.Block × σ))}
    (hm : ∀ x n s, Calls mark (more x n s) w) (l : 35 * d ≤ w) (k) : Counts (real C E up ora more k) mark d (33 * d) w where
  hash _ _ := h _
  more := hm
  split _ _ _ _ := trivial
  opens x mu b s := drawn fun y => calls_le (m := 17 * d) (calls_each fun _ => h _) (fun o => calls_le (m := d)
    (Law.calls_map.2 (calls_each fun _ => Law.calls_map.2 (h _))) (fun a => Law.calls_map.2 (by
      cases a; exacts [trivial, Law.calls_map.2 (h _)])) (by omega)) (by omega)
  closes x _ := drawn fun sd => calls_le (m := d) (calls_each fun _ => h _)
    (fun _ => drawn fun _ => Law.calls_map.2 (calls_covered h ..)) (by omega)
  room := ⟨by omega, by omega⟩
theorem simulated_counts (l : 18 * d ≤ w) (k) : Counts (simulated C E up k) mark d (16 * d) w where
  hash s := calls_read s h
  more _ _ _ := Law.calls_mono (calls_fresh ..) (Nat.zero_le _)
  split _ _ _ _ := trivial
  opens x mu b s := drawn fun o => calls_le (m := 0) (calls_each fun _ => Law.calls_map.2 (calls_read s h _)) (fun c =>
    calls_le (n := 0) (m := 0) (by cases firstGood c; exacts [fun _ _ => trivial, fun _ _ _ _ => trivial]) (fun _ => trivial) le_rfl)
    le_rfl
  closes x y := drawn fun sd => drawn fun v => Law.calls_map.2 (calls_ite (fun _ _ => trivial) (Law.calls_mono (calls_covered h ..) (by omega)))
  room := ⟨by omega, by omega⟩
omit h
theorem calls_batch {label : (z : Label) → Prog Q R z.Ans} (h : ∀ z, Calls mark (label z) d) (K x n) (s : σ) :
    Calls mark (batch C E label K x n s) (17 * d) := calls_ite (drawn fun _ => calls_le (m := 16 * d) (h _) (fun _ =>
  calls_le (m := 0) (calls_each (n := d + d) fun _ => calls_add (h _) fun _ => Law.calls_map.2 (h _)) (fun _ => trivial)
    (by have := x.nb.2; nlinarith)) (by omega)) trivial
theorem calls_rewrite {make : Prog Q R (Streams × β)} (h : Calls mark make d) (x T) :
    Calls mark (rewrite make x T) ((x.nb + 1) * d) := drawn fun _ =>
  calls_le (m := 0) (calls_each fun _ => drawn fun _ => Law.calls_map.2 h) (fun _ => trivial) le_rfl
theorem real_keeps {ora : σ → (z : Z) → Prog Q R (V z)} {more : γ → ℕ → σ → Prog Q R (Option (ρ × List E.Block × σ))}
    (k pk u s) : Leaves (fun r => r.2.1.blocks = s.1.blocks ∧ r.2.2 = s.2) ((real C E up ora more k).serve C pk (.use u) s) := by
  obtain ⟨t, s⟩ := s
  rcases u with x | x
  · by_cases h : ∃ b, Ready C x t b
    swap; · rw [serve_refused _ _ _ _ (not_exists.1 h)]; exact ⟨rfl, rfl⟩
    obtain ⟨b, h⟩ := h
    cases m : x.m with
    | none => rw [serve_split _ _ _ _ h m]; exact leaves_map _ fun _ => ⟨rfl, rfl⟩
    | some m' =>
      rw [serve_opens _ _ _ _ h m]
      exact leaves_bind (leaves_true _) fun mu _ => leaves_bind (P := fun r => r.2.2 = s) (leaves_drawn fun _ =>
        leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl) fun r e => ⟨rfl, e⟩
  · by_cases h : ∃ n a z, t.stage x.τ = .ready n a z
    · obtain ⟨n, a, z, h⟩ := h; rw [serve_lock _ _ _ _ h]; exact leaves_map _ fun _ => ⟨rfl, rfl⟩
    · rw [serve_locked _ _ _ _ fun n a z e => h ⟨n, a, z, e⟩]; exact ⟨rfl, rfl⟩
theorem rewrite_few (make : Prog Q R (Streams × β)) (x : Batch) (T : Marks) : Leaves (fun r => r.2.1.length = x.nb.val + 1 ∧
    {z | r.2.2 z ≠ none}.encard ≤ {z | T z ≠ none}.encard + (3 * (x.nb.val + 1) : ℕ)) (rewrite make x T) := by
  have one (T : Marks) (z v) : {y | update T z v y ≠ none}.encard ≤ {y | T y ≠ none}.encard + 1 := by
    refine (Set.encard_le_encard (t := insert z {y | T y ≠ none}) fun y hy => ?_).trans (Set.encard_insert_le ..)
    exact or_iff_not_imp_left.2 fun e => by simpa only [Set.mem_ofPred_eq, update_of_ne e] using hy
  have all {ι : Type} (f : Marks → ι → Marks) (two : ∀ T b, {y | f T b y ≠ none}.encard ≤ {y | T y ≠ none}.encard + 2)
      (l : List ι) (T : Marks) : {y | l.foldl f T y ≠ none}.encard ≤ {y | T y ≠ none}.encard + (2 * l.length : ℕ) := by
    induction l generalizing T with
    | nil => simp
    | cons b l ih => exact (ih _).trans ((add_le_add_left (two T b) _).trans_eq (by push_cast [List.length_cons]; ring))
  refine leaves_drawn fun u => leaves_bind (leaves_true _) fun r _ => ⟨List.length_ofFn, (all _ (fun T b => (one ..).trans
    ((add_le_add_left (one ..) _).trans_eq (by rw [add_assoc]; rfl))) _ _).trans ((add_le_add_left (one ..) _).trans ?_)⟩
  rw [add_assoc, List.length_finRange]
  exact add_le_add_right (by exact_mod_cast (by omega : 1 + 2 * (x.nb.val + 1) ≤ 3 * (x.nb.val + 1))) _
end Graupel.Proof.Sign
