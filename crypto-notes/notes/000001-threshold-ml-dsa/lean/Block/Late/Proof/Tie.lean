import Block.Late.Statement.Sets
import Block.Signer.Proof.Numbers.Points
import Moulin.IdealSigner.Proof.View
/-! # The kit's signer with its book is the late game of the signer for blocks -/
noncomputable section
namespace Block.Late
open Common Moulin Classical Function
open IdealSigner (Oracle Attempt)
open Joined (Params kit)
open BlockSigner (Name Repeats point)
set_option linter.unusedSectionVars false
variable (d : Digit) [p : Params]

def named {β : Type} (l : List (ℕ × β)) : List (Name × β) := l.map fun b => ((b.1, d.set), b.2)
def up (σ : MoulinTracked.Signer.State) : BlockSigner.State := ⟨σ.runs, σ.published, σ.key, named d σ.blocks, σ.log, named d σ.drawn, fun _ => []⟩
def upBook (B : Signed) : BlockSigner.Book := ⟨fun x => if x.1.2 = d.set then B.opened (x.1.1, x.2) else none, B.released⟩
omit p in
theorem lookup_named {β : Type} (l : List (ℕ × β)) (n : ℕ) : (named d l).lookup (n, d.set) = l.lookup n := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨k, v⟩ := b
    by_cases e : n = k
    · subst e; simp [named]
    · have e' : (n, d.set) ≠ (k, d.set) := fun c => e (Prod.mk.inj c).1
      simpa only [named, List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.2 e, beq_eq_false_iff_ne.2 e'] using ih
theorem up_attempt (σ : MoulinTracked.Signer.State) (n j) : (up d σ).attempt (n, d.set) j = σ.attempt n j :=
  congrArg (Option.map fun f : Fin 238 → Attempt => f j) (lookup_named d σ.blocks n)
theorem up_set (σ : MoulinTracked.Signer.State) (n j τ) : (up d σ).setAttempt (n, d.set) j τ = up d (σ.setAttempt n j τ) := by
  simp only [up, BlockSigner.State.setAttempt, MoulinTracked.Signer.State.setAttempt, named, List.map_map]; congr 1
  refine List.map_congr_left fun b _ => ?_
  simp only [comp, Prod.mk.injEq, and_true]; split_ifs <;> rfl
omit p in
theorem blocks_eq (C : IdealSigner.Caps) : (onSets C).blocks d.keySet = C.blocks := by cases d <;> exact Finset.sum_singleton ..
theorem up_draws (C) (σ : MoulinTracked.Signer.State) (n) : (up d σ).Draws d.keySet (onSets C) (n, d.set) ↔ σ.Draws C n := by
  have a : d.set ∈ d.keySet.sets := by cases d <;> exact Finset.mem_singleton_self _
  have b : (named d σ.drawn).countP (·.1.2 = d.set) = σ.drawn.length := by
    rw [List.countP_eq_length.2 fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact decide_eq_true rfl, named, List.length_map]
  simp only [BlockSigner.State.Draws, MoulinTracked.Signer.State.Draws, up, lookup_named, a, true_and]
  exact and_congr_right' (and_congr_right' (iff_of_eq (congrArg (· < C.blocks) b)))
theorem up_makes (C) (σ : MoulinTracked.Signer.State) (n) : (up d σ).Makes d.keySet (onSets C) (n, d.set) ↔ σ.Makes C n := by
  simp only [BlockSigner.State.Makes, MoulinTracked.Signer.State.Makes, up, lookup_named, blocks_eq, named, List.length_map]
  rw [← lookup_named d]; rfl
omit p in
theorem pick_plain {Q : Type} {V : Q → Type} (h : Bytes → Prog Q V Out) (f A mu w) :
    BlockSigner.pick d.keySet (BlockSigner.moved d.keySet unread f A w) h mu = pick h A mu w := by
  have e : d.keySet ≠ .four := by cases d <;> nofun
  rw [BlockSigner.moved, if_neg e, BlockSigner.pick, if_neg fun c => e c.1, BlockSigner.point_plain, BlockSigner.ranked_plain]; rfl
theorem note_up (B : Signed) (l) (n j m r q w) : (upBook d B).note l (.commit (n, d.set) j m r q) (some w) =
    upBook d (B.note l (.commit n j m r q) (some w)) := by
  simp only [BlockSigner.Book.note, Signed.note, upBook]; congr 1
  funext ⟨⟨a, k⟩, i⟩
  by_cases c : ((a, k), i) = ((n, d.set), j)
  · cases c; simp
  · rw [update_of_ne c]; dsimp only; split_ifs with e
    · subst e; exact (update_of_ne (fun z => c (by cases z; rfl)) ..).symm
    · rfl
omit p
/-- One call on each side. -/
theorem step_up (C s) : letI := d.params; ∀ (x : MoulinTracked.Signer.Call) (σ : MoulinTracked.Signer.State) (B : Signed),
    (relay d x).serve (fun x (u : Pair × BlockSigner.State × BlockSigner.Book) => (fun y => (y.1, u.1, y.2, u.2.2.note y.2.log.head? x y.1)) <$>
      BlockSigner.answer d.keySet unread (onSets C) u.1 x u.2.1) (s, up d σ, upBook d B) =
    (fun y => (y.1, s, up d y.2, upBook d (B.note y.2.log.head? x y.1))) <$> MoulinTracked.Signer.answer C s x σ := by
  letI := d.params
  have rw₁ : d.set.row.d₁ = kit.d₁ ∧ d.set.row.d₂ = kit.d₂ ∧ (∀ x E r a e, d.set.attempt x E r a e = Attempt.make kit.size x E r a e) ∧
      (∀ x, cross d.set.row x s = cross MoulinTracked.Signer.row x s) ∧ gram d.set.row s = gram MoulinTracked.Signer.row s ∧
      ∀ v r, Accepts d.set.row v r = Accepts MoulinTracked.Signer.row v r := by
    cases d <;> exact ⟨rfl, rfl, fun _ _ _ _ _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl⟩
  intro x σ B
  cases x <;> simp only [relay] <;> erw [serve_call] <;> simp only [BlockSigner.answer, MoulinTracked.Signer.answer]
  case oracle => rfl
  case mask n sid =>
    rw [show (up d σ).Starts (onSets C) n = σ.Starts C n from rfl]; split_ifs <;> rfl
  case seed n => rw [show (up d σ).runs = σ.runs from rfl]; rcases σ.runs.lookup n with _ | ⟨_, _ | _, _⟩ <;> rfl
  case sums n => rw [show (up d σ).runs = σ.runs from rfl]; rcases σ.runs.lookup n with _ | ⟨_, _ | _, _ | _⟩ <;> rfl
  case publish =>
    rw [show (up d σ).runs = σ.runs from rfl, show (up d σ).published = σ.published from rfl]
    rcases σ.runs.lookup 0 with _ | ⟨_, _ | _, _⟩ <;> cases σ.published <;> rfl
  case draw n =>
    simp only [up_draws]; split_ifs
    · simp only [_root_.map_bind, map_pure, up, named, List.map_append]; rfl
    · rfl
  case block n a =>
    rw [show (up d σ).coins.lookup (n, d.set) = _ from lookup_named d σ.drawn n]
    rcases σ.drawn.lookup n with _ | k
    · rfl
    simp only [up_makes, rw₁.1, rw₁.2.1, rw₁.2.2.1]; split_ifs
    swap; · rfl
    simp only [_root_.map_bind, map_pure, up, named, List.map_append, BlockSigner.State.addBlock, update_eq_self_iff.2 rfl]; rfl
  case commit n j m r q =>
    rw [up_attempt, show (up d σ).key = σ.key from rfl, show (up d σ).log = σ.log from rfl]
    rcases σ.key with _ | ⟨pk, t⟩
    · rfl
    rcases σ.attempt n j with _ | ⟨x, E, r', a, e, y, _ | _ | _ | _⟩ <;> try rfl
    simp only [pick_plain, up_set, show (onSets C).attempts = C.attempts from rfl]; split_ifs
    · simp only [_root_.map_bind, map_pure, note_up]; rfl
    · rfl
  case test n j c =>
    rw [up_attempt]
    rcases σ.attempt n j with _ | ⟨x, E, r', a, e, y, _ | _ | _ | _⟩ <;> try rfl
    simp only [up_set, rw₁.2.2.2.1, rw₁.2.2.2.2.1]; rfl
  case release n j =>
    rw [up_attempt]
    rcases σ.attempt n j with _ | ⟨x, E, r', a, e, y, _ | _ | ⟨_ | k, c, v⟩ | _⟩ <;> try rfl
    simp only [up_set, rw₁.2.2.2.2.2]; split_ifs <;> simp only [map_pure, BlockSigner.Book.note, Signed.note, upBook, if_true] <;> rfl
theorem tie : Tie := fun d C new A => by
  letI := d.params
  rw [signerGame, BlockSigner.lateGame, Hop.chance_on, Hop.chance_on]
  refine congrArg (fun q => (lazy Oracle.law q (fun _ => none) true).toReal) (congrArg (Prog.draw _) (funext fun s => ?_))
  suffices h : ∀ (q : Prog MoulinTracked.Signer.Call MoulinTracked.Signer.Call.Reply IdealSigner.Output) σ (B : Signed),
      (q.serve (fun x (u : Pair × MoulinTracked.Signer.State × Signed) => (fun y => (y.1, u.1, y.2, u.2.2.note y.2.log.head? x y.1)) <$>
        MoulinTracked.Signer.answer C u.1 x u.2.1) (s, σ, B) >>= fun r => MoulinTracked.Signer.wins (call <| Oracle.hash ·) new r.1 { r.2.2.1 with log := r.2.2.2.released }) =
      ((q.via (relay d)).serve (fun x (u : Pair × BlockSigner.State × BlockSigner.Book) => (fun y => (y.1, u.1, y.2, u.2.2.note y.2.log.head? x y.1)) <$>
        BlockSigner.answer d.keySet unread (onSets C) u.1 x u.2.1) (s, up d σ, upBook d B) >>= fun r =>
        BlockSigner.wins (call <| Oracle.hash ·) new r.1 { r.2.2.1 with log := r.2.2.2.released }) by
    refine (h (A ()) .empty ⟨fun _ => none, []⟩).trans ?_
    rw [show upBook d ⟨fun _ => none, []⟩ = .empty from congrArg (BlockSigner.Book.mk · []) (funext fun _ => ite_self _)]; rfl
  intro q
  induction q with
  | ret a => exact fun _ _ => rfl
  | draw e k ih => exact fun σ B => congrArg (Prog.draw e) (funext fun b => ih b σ B)
  | ask x k ih =>
    intro σ B
    change ((_ >>= _) >>= _) = (Prog.serve _ (relay d x >>= fun r => (k r).via (relay d)) _ >>= _)
    rw [serve_seq, step_up, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, bind_map_left, bind_map_left]
    exact congrArg _ (funext fun y => ih y.1 y.2 _)
end Block.Late
