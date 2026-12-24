import Nilas.Statement.Scheme
import Nilas.Proof.Calls
import Nilas.Proof.Collides
import Nilas.Proof.SplitTools
import Common.Ladder.Proof.Law
import Common.Threshold.Main
/-! # A forgery at level 4 is a win of the one-more form

No step notes a key, so a key that counts is a given list, and only that holding can excuse a message. A certificate that
passes names `T` distinct keys of the list. If each honest one among them approved the request for the message, the
message is excused at level 4. -/
noncomputable section
namespace Nilas.Shared
open Common ShortLived Classical Function Nilas.Plan Nilas.Split
open scoped ENNReal

section General
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem leaves_out {E : α → Prop} {p : Prog Q R α} (l : Leaves E p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun y => E y.1) (p.serve h s) := by
  induction p generalizing s with
  | ret x => exact l
  | draw q k ih => exact fun x => ih x (l x) s
  | ask x k ih => exact Hop.leaves_bind (p := h x s) (Hop.leaves_true _) fun r _ => ih r.1 (l r.1) r.2
theorem leaves_state {E : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, E s → Leaves (fun y => E y.2) (h x s)) (p : Prog Q R α) {s : σ} (e : E s) :
    Leaves (fun y => E y.2) (p.serve h s) := by
  induction p generalizing s with
  | ret x => exact e
  | draw q k ih => exact fun x => ih x e
  | ask x k ih => exact Hop.leaves_bind (p := h x s) (hh x s e) fun r hr => ih r.1 hr
theorem leaves_after {E : β → Prop} (p : Prog Q R α) {k : α → Prog Q R β} (h : ∀ a, Leaves E (k a)) : Leaves E (p >>= k) :=
  Hop.leaves_bind (Hop.leaves_true _) fun a _ => h a
theorem leaves_mapped {E : β → Prop} (p : Prog Q R α) {f : α → β} (h : ∀ a, E (f a)) : Leaves E (f <$> p) :=
  Hop.leaves_bind (p := p) (Hop.leaves_true _) fun a _ => h a
theorem serve_mapped (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (f : α → β) (p : Prog Q R α) (s : σ) :
    (f <$> p).serve h s = (fun y => (f y.1, y.2)) <$> p.serve h s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun x => ih x s)
  | ask x k ih =>
    refine Eq.trans ?_ (Law.bind_assoc ..).symm
    exact congrArg (Prog.bind (h x s)) (funext fun r : R x × σ => ih r.1 r.2)
theorem map_after (f : β → σ) (p : Prog Q R α) (k : α → Prog Q R β) : (p >>= fun a => f <$> k a) = f <$> (p >>= k) :=
  (Law.bind_assoc ..).symm
end General

variable {P : Params} {I : SigScheme Bytes fun _ => Out} [Inhabited I.PK] {n : ℕ}

/-! ## No step notes a key -/
omit [Inhabited I.PK] in
theorem released_noKey (x : Except Abort (Vec 5 ℤ)) (k) : Threshold.Note.key k ∉ released (I := I) (n := n) x := by
  cases x <;> simp [released]
omit [Inhabited I.PK] in
theorem act_noKey (i : Fin n) (run : ℕ) (x : Threshold.Command (types I n) ⊕ Input P I) (m : Machine P I n) :
    Leaves (fun y => ∀ k, Threshold.Note.key k ∉ y.1.2) (act i run x m) := by
  have nil : ∀ k, Threshold.Note.key k ∉ ([] : List (Threshold.Note (types I n))) := fun _ => List.not_mem_nil
  unfold act
  split
  · split_ifs
    · exact leaves_after _ fun _ => leaves_after _ fun _ => leaves_after _ fun _ => nil
    · exact nil
  · exact nil
  · split_ifs
    · exact leaves_mapped _ fun _ => nil
    · exact nil
  · exact nil
  · exact leaves_mapped _ fun _ => nil
  · exact leaves_after _ fun _ => leaves_after _ fun _ => leaves_mapped _ fun _ => nil
  · refine leaves_after _ fun _ => ?_
    split
    · exact leaves_mapped _ fun _ => nil
    · exact nil
  · split
    · split_ifs
      · exact leaves_mapped _ fun _ => nil
      · exact nil
    · exact nil
  · split
    · exact leaves_mapped _ fun _ => released_noKey _
    · exact nil
  · exact fun k h => by simp at h
/-- The log holds no note of a key. -/
def NoKey (w : Threshold.Log (scheme P I n)) : Prop := ∀ i run k, ¬ w.Noted i run (.key k)
theorem NoKey.add {w : Threshold.Log (scheme P I n)} (h : NoKey w) {e : Threshold.Event (scheme P I n)}
    (he : ∀ i run x o l k, e = .step i run x o l → Threshold.Note.key k ∉ l) : NoKey (w.add e) := by
  rintro i run k ⟨x, o, l, mem, hk⟩
  rcases List.mem_cons.1 mem with e' | mem
  · exact he i run x o l k e'.symm hk
  · exact h i run k ⟨x, o, l, mem, hk⟩
variable (M : Threshold.Model (scheme P I n))
theorem answer_noKey (x : Threshold.Move (scheme P I n)) (g : Threshold.Config (scheme P I n)) (h : NoKey g.log) :
    Leaves (fun y => NoKey y.2.log) (M.answer x g) := by
  cases x with
  | oracle x => exact leaves_mapped _ fun _ => h
  | step i run x =>
    unfold Threshold.Model.answer
    dsimp only
    split_ifs
    · refine leaves_after _ fun c => Hop.leaves_bind (leaves_out (leaves_via (act_noKey i run x (g.state i)) _) _ _) fun y hy => ?_
      obtain ⟨⟨y, s⟩, z⟩ := y
      exact h.add fun _ _ _ _ _ k e => by cases e; exact hy k
    · exact h
  | corrupt i =>
    unfold Threshold.Model.answer
    show NoKey (Threshold.Config.log (Prod.snd (ite _ _ _)))
    split_ifs
    · exact h.add fun _ _ _ _ _ _ e => by cases e
    · exact h
  | ideal c x => exact x.elim
theorem play_noKey {α : Type} (C : Finset (Fin n)) (A : Forger P I n α) : Leaves (fun y => NoKey y.2.log) (M.play C A) := by
  refine leaves_after _ fun y => ?_
  obtain ⟨pub, state, shared⟩ := y
  refine leaves_state (E := fun g : Threshold.Config (scheme P I n) => NoKey g.log) (answer_noKey M) _ ?_
  rintro i run k ⟨x, o, l, mem, -⟩
  simp at mem

/-! ## The signers of a certificate that passes -/
/-- What a passed check says of the list and the signer set. -/
def Shaped (T : ℕ) (L : Committee I.PK) (S : List ℕ) : Prop :=
  L.Ok ∧ L.t = T ∧ S.length = T ∧ S.Pairwise (· < ·) ∧ ∀ j ∈ S, 1 ≤ j ∧ j ≤ L.n
omit [Inhabited I.PK] in
theorem check_shaped (a : Rho × Mat) (L : Committee I.PK) (m : Message) (vs : List I.Sig) (sigs : List Sig) :
    Leaves (fun ok => ok → Shaped P.T L m.S) (check P a L m vs sigs) := by
  refine Hop.leaves_bind (p := verifier P I a (output L m vs sigs)) (P := fun ok : Prop => ok → Shaped P.T L m.S) ?_
    fun ok h h' => h h'.1
  unfold verifier
  split_ifs
  · exact leaves_after _ fun _ => leaves_after _ fun _ => leaves_after _ fun _ h =>
      ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1⟩
  · exact False.elim
omit [Inhabited I.PK] in
theorem signers_sub (L : Committee I.PK) (S : List ℕ) : signers L S ⊆ L.keys.toFinset := by
  intro x hx
  obtain ⟨j, -, hj⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 hx)
  unfold Committee.key at hj
  split_ifs at hj
  exact List.mem_toFinset.2 (List.mem_of_getElem? hj)
omit [Inhabited I.PK] in
theorem card_signers {T : ℕ} {L : Committee I.PK} {S : List ℕ} (h : Shaped T L S) (nd : L.keys.Nodup) :
    (signers L S).card = T := by
  obtain ⟨ok, -, len, rise, inside⟩ := h
  have some (j : ℕ) (hj : j ∈ S) : (L.key j).isSome := by
    obtain ⟨h1, h2⟩ := inside j hj
    have : j - 1 < L.keys.length := by have := ok.2.2.2.2; omega
    simp only [Committee.key, if_neg (show ¬ j = 0 by omega), List.getElem?_eq_getElem this, Option.isSome_some]
  have nodup : (S.filterMap L.key).Nodup := by
    refine List.Nodup.filterMap (fun j j' x hj hj' => ?_) (rise.imp ne_of_lt)
    unfold Committee.key at hj hj'
    simp only [Option.mem_def] at hj hj'
    split_ifs at hj hj' with z z'
    obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 hj
    obtain ⟨l', e'⟩ := List.getElem?_eq_some_iff.1 hj'
    have := (List.Nodup.getElem_inj_iff nd).1 (e.trans e'.symm)
    omega
  rw [signers, List.toFinset_card_of_nodup nodup, ← len]
  exact List.filterMap_length_eq_length.2 some

/-! ## The last test -/
theorem short_of {w : Threshold.Log (scheme P I n)} (nk : NoKey w) {f : Threshold.Forgery (types I n)}
    (sh : Shaped P.T f.origin.key f.msg.S) (pr : M.Protects w (Threshold.strictAt 4) f.origin)
    (new : M.New w w.Approved false 4 f) :
    (scheme P I n).given w.pub f.origin ∧ ∃ x ∈ signers f.origin.key f.msg.S,
      M.Honest w f.origin x ∧ approvals w x (request I n f.origin.key f.msg) < 1 := by
  have given : (scheme P I n).given w.pub f.origin := by
    rcases pr.1 with h | ⟨c, -, i, -, run, aux, -, h⟩
    · exact h
    · exact (nk _ _ _ h).elim
  refine ⟨given, ?_⟩
  by_contra none
  have did : ∀ x ∈ signers f.origin.key f.msg.S, M.Honest w f.origin x → w.Approved x (request I n f.origin.key f.msg) := by
    intro x hx hon
    by_contra c
    refine none ⟨x, hx, hon, ?_⟩
    have : {u : Fin n × ℕ | (scheme P I n).card w.pub u.1 = x ∧
        w.Started u.1 u.2 (.sign (request I n f.origin.key f.msg)) ∧ Revealed w u.1 u.2} = ∅ :=
      Set.eq_empty_of_forall_notMem fun u hu => c ⟨u.1, hu.1, u.2, hu.2.1⟩
    rw [approvals, this, Set.ncard_empty]; exact one_pos
  refine new f.origin .first ⟨request I n f.origin.key f.msg, ⟨given.1.symm, rfl⟩, ?_, did, fun h => by cases h⟩
  have eT : f.origin.com.T = P.T := by rw [given.1]; exact sh.2.1
  have eP : f.origin.com.parties = f.origin.key.keys.toFinset := congrArg (·.com.parties) given.1
  unfold Threshold.Model.Enough
  rw [eT, ← card_signers sh given.2]
  refine Finset.card_le_card fun x hx => Finset.mem_filter.2 ⟨eP ▸ signers_sub _ _ hx, ?_⟩
  by_cases hon : M.Honest w f.origin x
  · exact .inl (did x hx hon)
  · exact .inr hon
theorem last_le (γ : (x : Point I.PK P.b) → x.Ans) (f : Threshold.Forgery (types I n)) (g : Threshold.Config (scheme P I n))
    (nk : NoKey g.log) : fixed γ (M.unapproved 4 f g) True ≤
      fixed γ (short M ⟨f.origin, f.msg, f.sig.1, [f.sig.2]⟩ g) True := by
  rw [← mean_ind_true, ← mean_ind_true]
  simp only [Threshold.Model.unapproved, Threshold.Model.forged, Threshold.Model.valid, short, Split.fixed_seq,
    Split.fixed_pure, mean_bind, mean_pure]
  refine mean_mono _ fun ok hok => ind_mono fun h => ?_
  obtain ⟨⟨pass, pr⟩, new⟩ := h
  have := short_of M nk (fixed_leaves γ (check_shaped _ _ _ _ _) ok hok pass) pr new
  exact ⟨pass, List.nodup_singleton _, this.1, this.2⟩

theorem four_le (C : Finset (Fin n)) (A : Forger P I n (Threshold.Forgery (types I n))) :
    M.adv (.random Point.law) C (M.unapproved 4) A ≤ M.adv (.random Point.law) C (short M) (single A) := by
  unfold Threshold.Model.adv Env.Pr
  rw [Ladder.law_random, Ladder.law_random]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := le_sum_of_fixed Point.law {()} (M.game C (M.unapproved 4) A) (fun _ => M.game C (short M) (single A)) fun γ => by
    have e : M.play C (single A) =
        (fun y => ((⟨y.1.origin, y.1.msg, y.1.sig.1, [y.1.sig.2]⟩ : Claim I n), y.2)) <$> M.play C A := by
      simp only [Threshold.Model.play, single, serve_mapped]
      exact map_after ..
    rw [Finset.sum_singleton, ← mean_ind_true, ← mean_ind_true]
    simp only [Threshold.Model.game, e, bind_map_left, Split.fixed_seq, mean_bind]
    simp only [mean_ind_true]
    exact mean_mono _ fun y hy => last_le M γ y.1 y.2 (fixed_leaves γ (play_noKey M C A) y hy)
  simpa using this
theorem levelFour : LevelFour := fun _ _ _ _ M C A => ⟨four_le M C A, fun h l =>
  ((Threshold.hierarchy _ _ _ _ M _ C A ⟨fun _ _ _ _ => pure (), Eq⟩ h).1 l 4 (Fin.le_last l)).trans (four_le M C A)⟩
end Nilas.Shared
