import Rime.Proof.Lists.Spec
import Rime.Proof.OpenSessions.TriesShape
open Common Common.Hop Rime.Sess
noncomputable section
namespace Rime.Lists
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open Rime.Sess
variable {ℓ : Line} {W : World ℓ.n} {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} (C' : PieceSet (setting ℓ W))
theorem leaves_via {P : α → Prop} {p : Prog Q R α} (r : (x : Q) → Prog Q' R' (R x)) (h : Leaves P p) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (leaves_true _) fun a _ => ih a (h a)
theorem post_lift {P P'} {p : M ℓ W (Common.Two (Tries.Call.Reply (ℓ := ℓ)) (Own.Ans (W := W))) α} (h : Post P p P') : Post P (lift p) P' :=
  fun K k => leaves_via _ (h K k)
theorem post_any (P) (p : M ℓ W R α) : Post P p fun _ _ => True := fun _ _ => leaves_true _
abbrev tally (l : List (Note (setting ℓ W))) : ℕ := l.countP (· matches .commit)
theorem no_commit {m : Sim ℓ W R} (g a room) (x : Req ℓ W) (s) (hx : x ≠ .offer ∧ ∀ u salt S, x ≠ .commit u salt S) :
    Post (fun _ => True) (Sess.step m C' g a room x s) fun r _ => tally r.1.2.2 = 0 := by
  obtain ⟨so, st⟩ := s
  cases x with
  | offer => exact absurd rfl hx.1
  | commit u salt S => exact absurd rfl (hx.2 u salt S)
  | reveal u pick cms sealed ctx M' =>
    rcases st with _ | ⟨k, _ | c⟩ <;> [exact Post.pure fun _ _ => rfl; skip; exact Post.pure fun _ _ => rfl]
    refine Post.ite (fun _ => Post.ite (fun _ => Post.bind (post_any _ _) fun mu => Post.bind (post_any _ _) fun ct =>
      Post.ite (fun _ => Post.bind (post_any _ _) fun sig => ?_) fun _ => Post.pure fun _ _ => rfl) fun _ => Post.pure fun _ _ => rfl)
      fun _ => Post.pure fun _ _ => rfl
    rcases sig with _ | sig
    · exact Post.pure fun _ _ => rfl
    refine Post.ite (fun _ => Post.bind (post_any _ _) fun r => ?_) fun _ => Post.bind (post_any _ _) fun r => ?_ <;>
      rcases r with _ | k'
    any_goals exact Post.pure fun _ _ => rfl
    all_goals exact Post.bind (post_any _ _) fun _ => Post.pure fun _ _ => rfl
  | sign u sd sig =>
    rcases st with _ | ⟨k, _ | c⟩ <;> [exact Post.pure fun _ _ => rfl; exact Post.pure fun _ _ => rfl; skip]
    exact Post.ite (fun _ => Post.bind (post_any _ _) fun o => Post.ite (fun _ => Post.bind (post_any _ _) fun _ =>
      Post.bind (post_any _ _) fun _ => Post.bind (post_any _ _) fun _ => Post.ite
        (fun _ => Post.bind (post_any _ _) fun _ => Post.pure fun _ _ => rfl) fun _ => Post.pure fun _ _ => rfl)
      fun _ => Post.pure fun _ _ => rfl) fun _ => Post.pure fun _ _ => rfl
theorem offer_size (n : ℕ∞) : Post (·.size ≤ n) (offer (ℓ := ℓ) (W := W)) fun _ K => K.size ≤ n :=
  Post.bind (P' := fun _ K => K.size ≤ n) (fun _ h => h) fun _ => Post.bind (Post.up _) fun _ => Post.pure fun _ h => h
theorem step_keeps (g a room x) (s : Sess.Link ℓ W) (j) (n : ℕ∞) : Post (·.size ≤ n) (step C' g a room x s j) fun r K =>
    K.size + r.1.1.2.1.owed ≤ n + s.owed + ((ℓ.K + 5) * tally r.1.1.2.2 : ℕ) ∧ tally r.1.1.2.2 ≤ room.commit.toNat := by
  have same {b : Bool} {y : Option x.Rep} {o} {l : List (Note (setting ℓ W))} {i : ℕ} (e : tally l ≤ room.commit.toNat) :
      Post (·.size ≤ n) (pure (((y, { s with offer := o }, l), b), i) : M ℓ W (Front ℓ W) _) fun r K =>
      K.size + r.1.1.2.1.owed ≤ n + s.owed + ((ℓ.K + 5) * tally r.1.1.2.2 : ℕ) ∧ tally r.1.1.2.2 ≤ room.commit.toNat :=
    Post.pure fun _ h => ⟨(add_le_add h le_rfl).trans le_self_add, e⟩
  have other (hx : x ≠ .offer ∧ ∀ u salt S, x ≠ .commit u salt S) : Post (·.size ≤ n) ((·, j) <$> lift (Sess.step caller C' g a room x s))
      fun r K => K.size + r.1.1.2.1.owed ≤ n + s.owed + ((ℓ.K + 5) * tally r.1.1.2.2 : ℕ) ∧ tally r.1.1.2.2 ≤ room.commit.toNat :=
    Post.map (post_lift fun K h => leaves_and (step_size caller_thin C' g a n room x s K h)
      (leaves_mono (no_commit C' g a room x s hx K trivial) fun _ e => e.le.trans (Nat.zero_le _)))
  obtain ⟨so, st⟩ := s
  cases x with
  | offer => exact Post.ite (fun _ => Post.bind (offer_size n) fun _ => same (Nat.zero_le _)) fun _ => same (Nat.zero_le _)
  | commit u salt S =>
    rcases so with _ | o
    · exact same (Nat.zero_le _)
    refine Post.ite (fun c => Post.bind (Post.up _) fun _ => Post.bind (post_lift (commit_size caller_thin C' g a n _ salt S)) fun r => ?_)
      fun _ => same (Nat.zero_le _)
    have one : 1 ≤ room.commit.toNat := by rw [c.2.2.2]; rfl
    rcases r with _ | k
    · exact same one
    · exact Post.bind (offer_size n) fun _ => Post.pure fun _ h => ⟨add_le_add (h.trans le_self_add) (by simp [Link.owed]), one⟩
  | reveal u pick cms sealed ctx M' => exact other ⟨nofun, nofun⟩
  | sign u sd sig => exact other ⟨nofun, nofun⟩
def Lean (s : Held ℓ W) : Prop := s.1.Slim ∧ commits s.1 ≤ W.qC
theorem commits_answer (x) (hx : ∀ i l f y, x ≠ .request i l f y) (s : Sess.State ℓ W) :
    Leaves (·.2.log = s.log) (Sess.answer caller C' x s) := by
  cases x with
  | s x => exact leaves_map _ fun _ => rfl
  | f y => exact leaves_map _ fun _ => rfl
  | tries => simp only [Sess.answer]; split <;> [exact leaves_map _ fun _ => rfl; exact rfl]
  | deal img => simp only [Sess.answer]; split <;> [exact leaves_map _ fun _ => rfl; exact rfl]
  | load i E k =>
    simp only [Sess.answer]; split <;> [skip; exact rfl]
    split_ifs <;> first
      | exact rfl
      | (refine leaves_bind (leaves_true _) fun _ _ => ?_
         show Sess.State.log (Prod.snd (ite _ _ _)) = _; split <;> rfl)
  | name gid vs =>
    show Sess.State.log _ = _; simp only; split <;> [skip; rfl]
    split <;> rfl
  | request i l free x => exact absurd rfl (hx _ _ _ _)
theorem lean_answer (x) {s : Held ℓ W} (h : Lean s) : Leaves (Lean ·.2) (answer C' x s) := by
  obtain ⟨s, t⟩ := s
  have other (hx : ∀ i l f y, x ≠ .request i l f y) : Leaves (Lean ·.2) ((fun r => (r.1, r.2, t)) <$> (Sess.answer caller C' x s).via embed) :=
    leaves_fmap (leaves_via _ (leaves_mono (leaves_and (slim_answer caller_thin C' x h.1) (commits_answer C' x hx s)) fun r e =>
      ⟨e.1, (congrArg (List.countP _) e.2).le.trans h.2⟩))
  cases x with
  | request i l free x =>
    simp only [answer]; split <;> [skip; exact h]
    refine leaves_fmap (leaves_mono (step_keeps C' _ _ _ x _ _ _ _ le_rfl) fun r ⟨mv, few⟩ => ?_)
    have cc : commits { s with log := r.1.1.1.2.2.map (i, ·) ++ s.log } = tally r.1.1.1.2.2 + commits s := by
      simp only [commits, List.countP_append, List.countP_map]; rfl
    refine ⟨fun L => ?_, le_trans cc.le ?_⟩
    · have old := h.1 (insert (i, l) (L.erase (i, l)))
      rw [sum_insert (notMem_erase _ _)] at old
      have new : ∑ y ∈ L, (update s.links (i, l) r.1.1.1.2.1 y).owed ≤ r.1.1.1.2.1.owed + ∑ y ∈ L.erase (i, l), (s.links y).owed := by
        refine (sum_le_sum_of_subset (t := insert (i, l) (L.erase (i, l))) (subset_insert_iff.2 (by simp))).trans (le_of_eq ?_)
        rw [sum_insert (notMem_erase _ _), update_self]
        exact congrArg _ (sum_congr rfl fun y hy => by rw [update_of_ne (ne_of_mem_erase hy)])
      refine le_trans ?_ (le_of_eq (congrArg (fun k => (((ℓ.K + 5) * k : ℕ) : ℕ∞)) cc).symm)
      refine (add_le_add le_rfl (Nat.cast_le.2 new)).trans ?_
      rw [Nat.cast_add, ← add_assoc, Nat.mul_add, Nat.cast_add]
      refine (add_le_add mv le_rfl).trans ?_
      rw [add_right_comm, add_comm]; refine add_le_add le_rfl ?_
      rwa [Nat.cast_add, ← add_assoc] at old
    · have old : commits s ≤ W.qC := h.2
      have few' : tally r.1.1.1.2.2 ≤ (decide (commits s < W.qC)).toNat := (room_commit s _) ▸ few
      show tally r.1.1.1.2.2 + commits s ≤ W.qC
      by_cases c : commits s < W.qC
      · rw [decide_eq_true c] at few'; exact (Nat.add_le_add_right few' _).trans (by show 1 + _ ≤ _; omega)
      · rw [decide_eq_false c] at few'; exact (Nat.add_le_add_right few' _).trans (by show 0 + _ ≤ _; omega)
  | _ => exact other nofun

variable {c : (Tries.Call ℓ ⊕ Call (Digests ℓ)) ⊕ Sess.Own ℓ W → Bool}
def pulled (c : (Tries.Call ℓ ⊕ Call (Digests ℓ)) ⊕ Sess.Own ℓ W → Bool) (side : Bool) : Tries.Call ℓ ⊕ Sess.Own ℓ W → Bool :=
  Sum.elim (fun x => c (.inl (.inl x))) fun _ => side
theorem calls_embed {side : Bool} (hs : ∀ z, c (.inr z) → side) (ha : ∀ l, c (.inl (.inr (.ask l))) → side) {p : CallerProg ℓ W α} {n}
    (h : Law.Calls (pulled c side) p n) : Law.Calls c (p.via embed) n := by
  refine Law.calls_mono (calls_via (k := 1) h ?_) (Nat.one_mul n).le
  have le {a b : Bool} (i : a → b) : a.toNat ≤ 1 * b.toNat := by cases a <;> simp_all
  rintro (x | x | _)
  · exact calls_call _ (le id)
  · cases x <;> first | exact calls_call _ (le (hs _)) | exact calls_call _ (le (ha _))
  · exact calls_call _ (le (hs _))
theorem calls_answer {side : Bool} {b e d w : ℕ} (hs : ∀ z, c (.inr z) → side) (ha : ∀ l, c (.inl (.inr (.ask l))) → side)
    (hb : ∀ y, (c (.inl (.inl (.f y)))).toNat ≤ b) (he : ∀ x : Tries.Call ℓ, ¬ x.isOra → (c (.inl (.inl x))).toNat ≤ e)
    (hd : ∀ y, (c (.inl (.inr y))).toNat ≤ d ∨ y.isOra) (h1 : (ℓ.K + 8) * (side.toNat + side.toNat) + 2 * d ≤ w)
    (h2 : 2 * b + (side.toNat + side.toNat) + 0 + (ℓ.n * side.toNat + e) ≤ w)
    (h3 : ℓ.n * (side.toNat + side.toNat) + ℓ.K * (side.toNat + side.toNat) + max e (ℓ.K * (16 * b)) ≤ w) (h4 : 2 ^ ℓ.n * e ≤ w)
    (x) (hx : ¬ isOra x) (s) : Law.Calls c (answer C' x s) w := by
  have pr := caller_costs (c := pulled c side) (a := side.toNat) (fun _ => le_rfl) hb he
  have h1' : 2 * (side.toNat + side.toNat) + (ℓ.K + 4) * (side.toNat + side.toNat) + 6 * 0 + (ℓ.K + 4) * (0 + 0) +
      2 * (side.toNat + side.toNat) ≤ w := by rw [Nat.add_mul] at h1 ⊢; omega
  have mk : Cost c (offer (ℓ := ℓ) (W := W)) d := ((Cost.number _).bind fun _ => (Cost.up (calls_call _ ((hd .make).resolve_right nofun))).bind
    (n' := 0) fun _ => Cost.pure _).mono (by simp)
  obtain ⟨s, t⟩ := s
  cases x with
  | request i l free x =>
    simp only [answer]; split <;> [skip; trivial]
    refine Law.calls_map.2 ?_
    generalize s.links (i, l) = y
    obtain ⟨so, st⟩ := y
    cases x with
    | offer => exact Cost.ite ((mk.bind (n' := 0) fun _ => Cost.pure _).mono (by omega)) (Cost.pure _) _
    | commit u salt S =>
      rcases so with _ | o
      · trivial
      refine Cost.ite (((Cost.up (calls_call _ ((hd (.take _)).resolve_right nofun))).bind fun _ => Cost.bind (n' := d)
        (fun K => calls_embed hs ha (pr.commit C' _ _ _ salt S K)) fun k => ?_).mono (by rw [Nat.add_mul] at h1 ⊢; omega)) (Cost.pure _) _
      rcases k with _ | k
      · exact Cost.pure _
      · exact mk.bind (n' := 0) fun _ => Cost.pure _
    | _ => exact Cost.map _ (fun K => calls_embed hs ha (pr.step C' _ _ _ _ _ h1' h2 h3 K)) _
  | _ => exact Law.calls_map.2 (calls_embed hs ha (pr.answer C' _ hx s h1' h2 h3 h4))
end Rime.Lists
