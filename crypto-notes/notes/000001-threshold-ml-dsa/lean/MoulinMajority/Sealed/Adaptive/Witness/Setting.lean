import MoulinMajority.Sealed.Adaptive.Witness.Course
import MoulinMajority.Sealed.Adaptive.Witness.Falls
import MoulinMajority.Sealed.Adaptive.Witness.Met
/-! # The set-up, the tables and the course of the runs -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Witness
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sealed.Seen (whole none')
open MoulinMajority.Sealed.Seen.Any (request g₁)
open MoulinMajority.Witness (L)
open MoulinMajority.Witness.Keyed (s₁ A₁)
open Shared.Games Moulin.Proof
variable {G : Setup}

/-- The stores on the static side. -/
def stores (l : Shares G) (K : Party G × Party G → Dig) (h : Party G → Dig) (i : Party G) : MoulinMajority.Sealed.Store (Old G) :=
  ((mine l i).map fun y => (y.1, y.2.1.down, y.2.2), fun j => K (pairOf i j), h i)
theorem kept_stores (l : Shares G) (K h i) : upKept (stores l K h i).1 = mine l i := by simp [upKept, stores, comp_def]
/-- H and ExpandA from g₁, run keys 1, the streams T' under the key 0 and T under each other key, dithers 0, and some answer at each other point. -/
def table (T T' : MoulinMajority.Table (Old G)) : Tables G
  | .inl z => g₁ z
  | .inr (.keyed _ (.run ..)) => (1 : Dig)
  | .inr (.streams k a b) => if k = 0 then upTable T' a b else upTable T a b
  | .inr (.dither _ _ _ i _) => (MoulinMajority.Sealed.ditherAt_onto (G := Old G) i (Moulin.Proof.Chain.zero_dither _)).choose
  | .inr x => x.law.support_nonempty.some
theorem alike_table (K) (T T' : MoulinMajority.Table (Old G)) : Alike K (table T T') (table T T') := ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
theorem Alike.streams {K} {T T' : MoulinMajority.Table (Old G)} {o} (h : Alike K (table T T') o) (rid a b) :
    o (.inr (.streams (o (.inr (.keyed (K (pairOf a b)) (.run rid (pairOf a b))))) a b)) = upTable T a b := (h.2.1 rid a b).trans (by rw [table, if_neg fun e => absurd (congrFun e 0) (by decide)])
theorem setting' (hG : Single G) : ∃ (D : Form G Unit) (F : MoulinMajority.Sealed.Form (Old G) Unit) (dec : _) (key : MoulinMajority.KeyInfo) (l : Shares G) (v : _) (T T' : _) (r : _)
    (N : ℕ) (κ : _) (p : _) (cw cz : _) (P : _), Matches F D ∧ Undoes D.wire (fun b => upInner (dec b)) ∧ v 0 = keyAndGram (G.params 0).row s₁ ∧
    (∀ j, ∀ k < 2816, (κ.out j ⟨fun i => (T' j i, T' i j), (MoulinMajority.Witness.own' (whole (Old G) key 4) T none' j).received, 0⟩ .keyMask k).1 = 0) ∧
    ∀ K o, Alike K (table T T') o → Made D o l key.up s₁ ∧ ∀ h, MoulinMajority.Sealed.Seen.Any.Scene F (down o) K (stores l K h) dec key v T r N κ p cw cz P (l.map (·.2.1.down)) := by
  obtain ⟨xs, key, l, made⟩ := key_made hG g₁
  obtain ⟨W, dec, W', hW, hW', code⟩ := undoes hG
  obtain ⟨-, -, ⟨home, -⟩, -, v, v0, sh⟩ := made W' (table 0 0) fun _ => rfl
  have ok := single_ok hG
  obtain ⟨T, r, N, κ, p, cw, cz, P, plays⟩ := MoulinMajority.Sealed.Seen.Any.plays (G := Old G) key.down v ok rfl hG.2.1 hG.2.2.1 home v0
  obtain ⟨T', other⟩ := plays.other
  have hok := MoulinMajority.Sealed.Seen.Any.whole_ok (G := Old G) (key := key.down) ok hG.2.1 hG.2.2.1 home
  have nar := (MoulinMajority.Sealed.decodes (Old G) ok (single_le hG)).2 univ key.down 4
  refine ⟨form xs key W', ⟨.ret ((), fun _ => false), fun _ _ => G.threshold 0, W⟩, dec, key.down, l, v, T, T', r, N, κ, p, cw, cz, P, ⟨fun _ => rfl, code⟩, hW', v0, other,
    fun K o al => ⟨made W' o al.1, fun h => ?_⟩⟩
  have sh' (j) : MoulinMajority.Sessions.share (stores l K h j).1 (whole (Old G) key.down 4) j = some (curve (whole (Old G) key.down 4).f v (G.point j)) := by
    rw [← up_kept, kept_stores, show (whole (Old G) key.down 4).f = G.f key.committee from rfl, home]
    exact (share_own ..).trans (sh j)
  refine ⟨⟨fun _ _ => rfl, rfl, fun x y z i c => ?_, fun k a b => ?_, plays.calm, fun n => ?_, hW, fun i => (nar i hok).1, fun i => (nar i hok).2,
    fun i => ⟨hok, rfl, mem_univ _, congrArg Option.isSome (sh' i)⟩⟩, plays, funext al.1, sh', fun i => ?_⟩
  · exact (congrArg _ (al.2.2 x y z i c)).trans (MoulinMajority.Sealed.ditherAt_onto (G := Old G) i (Moulin.Proof.Chain.zero_dither _)).choose_spec
  · funext u; exact (congrFun (al.streams k a b) u.up).trans (congrArg (T a b) (use_down_up u))
  · rw [plays.named]; split_ifs <;> rfl
  · simp only [stores, mine, List.map_map]; refine List.map_congr_left fun y _ => ?_; dsimp only [comp]; split_ifs <;> rfl
section
variable {O O' Q Q' β β' : Type} {R : Q → Type} {R' : Q' → Type}
theorem after_up {d : O' → O} {q : Q → Q'} {r : ∀ x, R' (q x) → R x} {f : β → β'} {b : β} (more) :
    ∀ (γ : List (MoulinMajority.Broadcast (Old G))) (p : MoulinMajority.PartySteps (Old G) O Q R β), p.after (γ.map fun r => (r, r.list)) = .done b →
    (p.up d q r f).after ((γ.map (·.up) ++ more).map fun r : Broadcast G => (r, r.list)) = .done (f b)
  | [], p, h => by
    rw [List.map_nil, MoulinMajority.PartySteps.after_nil] at h; subst h
    cases more <;> rfl
  | x :: γ, .send _ k, h => after_up more γ (k x x.list) h
  | _ :: _, .done _, h => by cases h; rfl
  | _ :: _, .fail, h | _ :: _, .ask .., h => nomatch h
end
variable {F : MoulinMajority.Sealed.Form (Old G) Unit} {o : Tables G} {K : Party G × Party G → Dig}
  {st : Party G → MoulinMajority.Sealed.Store (Old G)} {dec : Bytes → MoulinMajority.Sealed.Inner (Old G)} {key : MoulinMajority.KeyInfo} {v : ℕ → Vals} {T : MoulinMajority.Table (Old G)}
  {r : ℕ → MoulinMajority.Broadcast (Old G)} {N n : ℕ} {κ : MoulinMajority.PrepResult (Old G)} {p : Party G → MoulinMajority.ReadyBatch} {cw cz : ℕ → Vals} {P : Moulin.Proof.Pick}
  {l : List MoulinMajority.KeyInfo} {c : Config (MoulinMajority.Sealed.layered F)} {x : Held G} {j₀ : Party G}
attribute [local irreducible] MoulinMajority.Plan.party MoulinMajority.Task.plan Plan.party Task.plan in
theorem Facts.ended (S : MoulinMajority.Sealed.Seen.Any.Plays key v T r N κ p cw cz P) (f : Facts (F := F) o K st dec key v T r N κ p l n c x) (h : N < n) :
    ended (course F dec key N l j₀) x = some κ.up := by
  obtain ⟨more, past, -⟩ := f.past
  rw [min_eq_right (by omega)] at past
  have done := S.done j₀
  have len := MoulinMajority.Witness.L_length (whole (Old G) key 4) T none' r N
  have long := S.long
  generalize L (whole (Old G) key 4) T none' r N = γ at past done len
  match γ, len with
  | a :: b :: γ, _ =>
    rw [MoulinMajority.Sealed.Seen.Any.after_two, ← MoulinMajority.Sealed.Seen.Any.after_two key j₀ {} b] at done
    have := after_up (d := PartyState.down ∅) (q := id) (r := fun _ => id) (R' := fun _ => Unit) (f := MoulinMajority.PrepResult.up) more ({} :: b :: γ)
      ((whole (Old G) key 4).plan.party (whole (Old G) key 4) j₀) done
    rw [show MoulinMajority.PartySteps.up _ _ _ _ _ = _ from up_party .., ← up_plan] at this
    rw [Witness.ended, past]
    split
    · rename_i e; cases this.symm.trans e; rfl
    · rename_i e; exact (e _ this).elim
  | [], e | [_], e => simp at e; omega
end MoulinMajority.Adaptive.Sealed.Witness
