import Refine.GyreHelpedBatch.Proof.Play.Slots
import GyreHelped.Engine.Proof.Carry.Step.AcceptFacts
/-! # Facts for the steps of a signer before its rounds -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {O : Oracles} {key : Keys c} {ω : Table c.p lock} {T : Tab c} {k k' : Book c} {s s' : Rec c} {x x' : Code c}

theorem take_rounds {p : Setup} {L} (E : Rho → Mat) (sl : Key.Slots L) (plant : Plant p L) (ω : Table p L) (mv : Move p L) (n : PId)
    (s : Engine.State p L) : Leaves (fun y => y.2.msg1 = s.msg1 ∧ y.2.v3 = s.v3)
      (procStep (Q := Empty) (R := fun _ => Unit) E sl plant ω mv n s) := by
  unfold procStep
  split
  · split
    · split
      · exact leaves_map' fun _ => ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · split
    · split
      · refine leaves_map' fun _ => ?_
        dsimp only
        split
        · split <;> exact ⟨rfl, rfl⟩
        · split <;> exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      · split
        · refine leaves_pure' ?_
          split <;> exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
theorem take_answer_v3 {p : Setup} {L} (H) (E : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (mv : Move p L) (s : Engine.State p L)
    (hs : ∀ a j, (s.v3 a j).isSome → (s.msg1 a j).isSome) : Leaves (fun y => ∀ a j, (y.2.v3 a j).isSome → (y.2.msg1 a j).isSome)
      (answer (Q := Empty) (R := fun _ => Unit) H E sl ω mv s) := by
  have keep : ∀ {α : Type} {c : Act p L Empty (fun _ => Unit) (α × Engine.State p L)},
      Leaves (fun y => y.2.msg1 = s.msg1 ∧ y.2.v3 = s.v3) c →
      Leaves (fun y => ∀ a j, (y.2.v3 a j).isSome → (y.2.msg1 a j).isSome) c := fun h =>
    leaves_mono h fun y hy a j h => by rw [hy.1]; rw [hy.2] at h; exact hs a j h
  cases mv with
  | round1 a j msg =>
    simp only [answer, answerWith]
    split
    · split
      · refine leaves_bind' _ fun _ => leaves_bind' _ fun _ => leaves_pure' fun a' j' h => ?_
        have := hs a' j' h
        dsimp only
        by_cases ha : a' = a
        · subst ha
          by_cases hj : j' = j
          · subst hj; simp
          · simpa [update_of_ne hj] using this
        · simpa [update_of_ne ha] using this
      · exact hs
    · exact hs
  | round3 a j psi psi' =>
    simp only [answer, answerWith]
    split
    · rename_i hm _ _
      split
      · have E (a' j') (h : (update s.v3 a (update (s.v3 a) j (some (psi, psi'))) a' j').isSome) : (s.msg1 a' j').isSome := by
          by_cases ha : a' = a
          · subst ha
            by_cases hj : j' = j
            · subst hj; simp [hm]
            · exact hs _ _ (by simpa [update_of_ne hj] using h)
          · exact hs _ _ (by simpa [update_of_ne ha] using h)
        refine leaves_bind' _ fun _ => ?_
        split_ifs
        · exact leaves_bind' _ fun _ => leaves_bind' _ fun _ => leaves_bind' _ fun _ => leaves_bind' _ fun _ => E
        · exact E
      · exact hs
    · exact hs
  | deal n nm => refine keep ?_; simp only [answer, answerWith]; exact take_rounds E sl _ ω _ n s
  | take n nm got => refine keep ?_; simp only [answer, answerWith]; exact take_rounds E sl _ ω _ n s
  | send n => refine keep ?_; simp only [answer, answerWith]; exact take_rounds E sl _ ω _ n s
  | shown n o => refine keep ?_; simp only [answer, answerWith]; exact take_rounds E sl _ ω _ n s
  | echo n => refine keep ?_; simp only [answer, answerWith]; exact take_rounds E sl _ ω _ n s
  | pass n => refine keep ?_; simp only [answer, answerWith]; exact take_rounds E sl _ ω _ n s
  | lists n Ls => refine keep ?_; simp only [answer, answerWith]; exact take_rounds E sl _ ω _ n s
  | sealed n Ls => refine keep ?_; simp only [answer, answerWith]; exact take_rounds E sl _ ω _ n s
  | toss n => refine keep ?_; simp only [answer, answerWith]; exact take_rounds E sl _ ω _ n s
  | _ =>
    refine keep ?_
    simp only [answer, answerWith]
    repeat' (first
      | exact leaves_pure' ⟨rfl, rfl⟩
      | exact ⟨rfl, rfl⟩
      | refine leaves_map' fun _ => ?_
      | refine leaves_bind' _ fun _ => ?_
      | split
      | refine leaves_pure' ?_)
/-- A signer that has not taken a label has sent no round on its attempts. -/
theorem take_unsent (h : Reach ω s) {a i} (no : s.took a i = none) : s.msg1 a i = none ∧ s.e2 a i = none ∧ s.v3 a i = none := by
  have v3 : ∀ a j, (s.v3 a j).isSome → (s.msg1 a j).isSome := by
    clear no
    induction h with
    | refl => intro a j h; simp [Engine.State.empty] at h
    | tail _ hn ih => obtain ⟨mv, r, hr⟩ := hn; exact Leaves.of_possible (take_answer_v3 _ _ _ ω mv _ ih) hr
  have m : s.msg1 a i = none := Option.not_isSome_iff_eq_none.1 fun t => by simpa [no] using (h.basic.sent a i t).2
  exact ⟨m, Option.not_isSome_iff_eq_none.1 fun t => by simpa [m] using e2_msg1 _ _ _ ω s h a i t,
    Option.not_isSome_iff_eq_none.1 fun t => by simpa [m] using v3 a i t⟩

/-- The nonces of a reached state are numbered below the cap. -/
theorem take_cap (h : Reach ω s) : s.nonces.length ≤ 2 ^ 512 := by
  induction h with
  | refl => simp [Engine.State.empty]
  | @tail s₁ s₂ _ hn ih =>
    obtain ⟨mv, r, hr⟩ := hn
    refine Leaves.of_possible (P := fun y : mv.Reply × Rec c => y.2.nonces.length ≤ 2 ^ 512) ?_ hr
    have proc (mv n) : Leaves (fun y => y.2.nonces.length ≤ 2 ^ 512)
        (procStep (Q := Empty) (R := fun _ => Unit) GyreHelped.expand slots (fun _ _ _ _ v => v) ω mv n s₁) := by
      unfold procStep
      repeat' (first | exact ih | refine leaves_map' fun _ => ?_ | split | refine leaves_pure' ?_ | dsimp only)
    cases mv <;> simp only [answer, answerWith] <;> first
      | exact proc _ _
      | (split_ifs with t
         · exact (show (s₁.nonces ++ [_]).length ≤ _ by have := t.2; simp only [List.length_append, List.length_singleton]; omega)
         · exact ih)
      | repeat' (first
        | exact ih
        | exact (show (List.set _ _ _).length ≤ _ by rw [List.length_set]; exact ih)
        | refine leaves_map' fun _ => ?_
        | refine leaves_bind' _ fun _ => ?_
        | split
        | refine leaves_pure' ?_)

theorem take_congr {P : Setting} {O O' : Oracles} (e : ∀ p, O'.digest (label "attempt") p = O.digest (label "attempt") p ∧
    O'.digest (label "reply") p = O.digest (label "reply") p) {y} {z : Signer P} (h : IsSigner O y z) : IsSigner O' y z := by
  have e1 : firstLink O' = firstLink O := by funext n m; simp only [firstLink, (e _).1]
  have e2 : nextLink O' = nextLink O := by funext n m; simp only [nextLink, (e _).2]
  exact ⟨h.key, h.nonces, h.held.imp fun a b r => ⟨r.share, r.mine, by simpa only [e1, e2] using r.stage⟩, h.issued⟩
theorem take_setDigest {l : String} (h : label l ≠ label "attempt" ∧ label l ≠ label "reply") (O : Oracles) (p v q) :
    (setDigest O (label l, p) v).digest (label "attempt") q = O.digest (label "attempt") q ∧
      (setDigest O (label l, p) v).digest (label "reply") q = O.digest (label "reply") q :=
  ⟨if_neg fun e => h.1 (congrArg Prod.fst e).symm, if_neg fun e => h.2 (congrArg Prod.fst e).symm⟩

/-- How an attempt of the specification stands to the book's. -/
abbrev Tied (O : Oracles) (key : Keys c) (T : Tab c) (k : Book c) (s : Rec c) (i : Fin c.N) (r : Run c.p) {pk}
    (u : Attempt (c.setting r pk) × GyreHelped.Stage) (h : GyreHelped.Name × List (Fin c.N) × GyreHelped.Stage) : Prop :=
  u.1.id = h.1 ∧ u.1.S = h.2.1 ∧ u.2 = h.2.2 ∧ ∀ a d, HeldOk O key T k s i r h a d →
    u.1.d = d ∧ u.1.share.flat h.2.1 = Share.flat h.2.1 (shareAt T a i (namedAt O key i r h.2.1 h.1.1))
theorem take_held {i r} {l : List (GyreHelped.Name × List (Fin c.N) × GyreHelped.Stage)} (k1 : k'.labels = k.labels)
    (tk : s.takes <+: s'.takes) (st : s'.msg1 = s.msg1 ∧ s'.e2 = s.e2 ∧ s'.v3 = s.v3) (h : ∀ u ∈ l, ∃ a d, HeldOk O key T k s i r u a d) :
    (∀ u ∈ l, ∃ a d, HeldOk O key T k' s' i r u a d) ∧ ∀ pk (v : List (Attempt (c.setting r pk) × GyreHelped.Stage)),
      List.Forall₂ (Tied O key T k s i r) v l → List.Forall₂ (Tied O key T k' s' i r) v l := by
  refine ⟨fun u hu => let ⟨a, d, H⟩ := h u hu; ⟨a, d, H.frame (k1 ▸ List.prefix_rfl) tk (by simp [st.1, st.2.1, st.2.2])⟩, fun pk v t => ?_⟩
  induction t with
  | nil => exact .nil
  | cons t _ ih =>
    refine .cons ⟨t.1, t.2.1, t.2.2.1, fun a d H' => ?_⟩ (ih fun u hu => h u (List.mem_cons_of_mem _ hu))
    obtain ⟨a₀, d₀, H⟩ := h _ List.mem_cons_self
    obtain ⟨rfl, rfl⟩ := H.unique H' (k1 ▸ List.prefix_rfl)
    exact t.2.2.2 _ _ H
/-- The invariant after a change to one signer, its nonces and its takes. -/
theorem take_put (h : Good O key ω T k s x) (rc : Reach ω s' ∧ Extends s s') {i r z'} (b : s.batches <+: s'.batches)
    (same : s'.spent = s.spent ∧ s'.said = s.said) (st : s'.msg1 = s.msg1 ∧ s'.e2 = s.e2 ∧ s'.v3 = s.v3) (cp : x'.procs = x.procs)
    (cx : ∀ i' r', (i', r') ≠ (i, r) → x'.signers i' r' = x.signers i' r')
    (nn : ∀ i' r', (i', r') ≠ (i, r) → ∀ z ∈ k.signers i' r', ∀ m, ofFn (dig m) ∈ z.live → s.nonces[m]? = some (i', true) →
      s'.nonces[m]? = some (i', true))
    (new : HolderOk O key ω T (k.put i r z') s' x' i r z')
    (apart : ∀ r', r' ≠ r → ∀ z ∈ k.signers i r', ∀ b ∈ z'.live, b ∉ z.live) : Good O key ω T (k.put i r z') s' x' := by
  have at' : (k.put i r z').signers i r = some z' := by simp [Book.put]
  have off (i' r') (ne : (i', r') ≠ (i, r)) : (k.put i r z').signers i' r' = k.signers i' r' := by
    by_cases e : i' = i
    · subst e; simp only [Book.put, update_self]; exact update_of_ne (fun e => ne (by rw [e])) _ _
    · simp only [Book.put, update_of_ne e]
  refine ⟨rc.1, h.procs.frame h.reach rc.2 b same.1 (by simp [same.2]) rfl rfl cp, h.labels.frame (by simp [same.2]) rfl rfl,
    fun i' r' z hz => ?_, fun i' r' hz => ?_, fun i' r₁ r₂ z₁ h₁ z₂ h₂ ne => ?_, fun i' r' hs => ?_⟩
  · by_cases e : (i', r') = (i, r)
    · cases e; obtain rfl := Option.some.inj (at'.symm.trans hz); exact new
    · rw [off _ _ e] at hz
      exact (h.signers.ok _ _ z hz).frame h.reach rc.2 List.prefix_rfl (nn _ _ e z hz) (by simp [st.1, st.2.1, st.2.2]) (cx _ _ e)
  · have e : (i', r') ≠ (i, r) := fun e => by cases e; simp [at'] at hz
    rw [cx _ _ e]; exact h.signers.none _ _ (off _ _ e ▸ hz)
  · by_cases e₁ : (i', r₁) = (i, r)
    · cases e₁
      obtain rfl := Option.some.inj (at'.symm.trans h₁)
      exact apart _ ne.symm z₂ (off _ _ (fun e => ne (congrArg Prod.snd e).symm) ▸ h₂)
    · by_cases e₂ : (i', r₂) = (i, r)
      · cases e₂
        obtain rfl := Option.some.inj (at'.symm.trans h₂)
        exact fun b hb hb' => apart _ ne z₁ (off _ _ e₁ ▸ h₁) b hb' hb
      · exact h.signers.apart _ _ _ z₁ (off _ _ e₁ ▸ h₁) z₂ (off _ _ e₂ ▸ h₂) ne
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h.signers.stored i' r' hs)
    rw [Links.holderKey_stable h.reach.core rc.2 hv]; rfl
/-- The parties after a call of one signer. -/
def Code.withSigner (x : Code c) (i : Fin c.N) (r : Run c.p) (y : gyre_helped.key.Public × sign.Signer) : Code c :=
  { x with signers := update x.signers i (update (x.signers i) r (some y)) }
theorem Code.withSigner_at {i r y} : (x.withSigner i r y).signers i r = some y := by simp [Code.withSigner]
theorem Code.withSigner_off {i r y} (i' r') (ne : (i', r') ≠ (i, r)) : (x.withSigner i r y).signers i' r' = x.signers i' r' := by
  by_cases e : i' = i
  · subst e; simp only [Code.withSigner, update_self]; exact update_of_ne (fun e => ne (by rw [e])) _ _
  · simp only [Code.withSigner, update_of_ne e]
end Refine.GyreHelpedBatch.Play
