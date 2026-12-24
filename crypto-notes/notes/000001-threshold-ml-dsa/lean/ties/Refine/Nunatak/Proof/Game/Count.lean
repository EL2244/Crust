import Refine.Nunatak.Proof.Game.Frames
import Refine.Nunatak.Proof.Party.Plan
import Refine.Nunatak.Proof.Moves
/-! # A noted forgery stays, and the count of signing requests -/
noncomputable section
namespace Refine.Nunatak.Code
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function Finset
open nunatak (Abort)

variable {cnt : Bool} (mac : Mac) (c : Corruption) (rho : Rho)
theorem spends_ask {x : Protocol.Ask etaMac} (h : x.isRequest = false) (n : ℕ) :
    Spends cnt (askModel x) n fun _ m => m = n := ⟨by simp [marked, h], fun _ => show n - (cnt && x.isRequest).toNat = n by simp [h]⟩
theorem spends_mapM {α β : Type} (l : List α) {f : α → Below β} (h : ∀ a n, Spends cnt (f a) n fun _ m => m = n) (n : ℕ) :
    Spends cnt (l.mapM f) n fun _ m => m = n := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons]
    refine (h a n).bind fun _ _ e => ?_
    subst e
    refine ih.bind fun _ _ e => ?_
    exact e
/-- The names after a batch. -/
def grown (N : Names) (roles : Roles) (sid : Bytes) (plan : nunatak.engine.Plan) : Names :=
  ⟨N.batches ++ [sid], N.nonces ++ ((List.range plan.fresh.val).map (sid, ·)).map (·, roles),
    N.attempts ++ (List.range plan.attempts.val.length).map (sid, ·), N.plans ++ [(roles, plan)]⟩
theorem spends_prepare (N roles sid plan v) (n : ℕ) :
    Spends cnt (prepare N roles sid plan v) n fun r m => m = n ∧ r.2 = grown N roles sid plan := by
  refine (spends_ask rfl n).bind fun _ _ e => ?_
  subst e
  refine Spends.bind (spends_mapM _ (fun _ _ => ?_) _) fun _ _ e => ?_
  · exact spends_ask rfl _
  subst e
  refine Spends.bind (spends_mapM _ (fun _ _ => ?_) _) fun _ _ e => ?_
  · exact spends_ask rfl _
  exact ⟨e, rfl⟩
theorem spends_play {α : Type} {I J : Notes → ℕ → Prop} {prog : Run α} (p) (h : Keeps cnt I J prog) {N n} (i : I N n)
    (j : J N n) : Spends cnt (play c rho p N prog) n fun r m => J r.2 m := by
  unfold play
  split
  · rw [← bind_pure_comp]; exact (h N n i).bind fun _ _ x => x
  · exact j
variable {I : Notes → ℕ → Prop} (h : ∀ w, Plain w I) (pays : Pays cnt I) (f : Forgets I)
include h pays f in
/-- Each call of signing keeps I. -/
theorem spends_step (ap : ∀ N l n, I N n → I { N with approvals := l } n) (m : Step) {N n} (i : I N n) :
    Spends cnt (relayStep mac c rho m N) n fun r k => I r.2 k := by
  cases m with
  | sign p roles ctx msg width =>
    simp only [relayStep]; split; exacts [i, spends_play c rho p ((h (p, 0)).sign mac p pays _ _ _ _) i i]
  | signing p reply => simp only [relayStep]; split; exacts [i, spends_play c rho p ((h (p, 0)).signing mac c p pays f _) i i]
  | approve p roles ctx msg =>
    simp only [relayStep]
    split
    · exact i
    · refine spends_play c rho p ?_ i i
      split
      exacts [Keeps.throw_bind _ _, .modify fun N n i => ap N _ n i]
  | cosign p k x =>
    simp only [relayStep]
    split
    · exact i
    · split; exacts [i, spends_play c rho p (Plain.cosign mac c p pays f _ _ _ _ _ (h _)) i i]
  | abandon p => exact spends_play c rho p ((h (p, 0)).abandon p f) i i
  | discard p roles => exact spends_play c rho p ((h (p, 0)).discard p f roles) i i
include h pays f in
/-- Each move but a batch and a keep keeps I. -/
theorem spends_relay (ap : ∀ N l n, I N n → I { N with approvals := l } n) (m : Move) (hb : m.isBatch = false)
    (hk : ∀ sid i, m ≠ .keep sid i) {N n} (i : I N n) :
    Spends cnt (relay mac c rho m N) n fun r k => I r.2 k := by
  cases m with
  | batch => cases hb
  | keep => exact absurd rfl (hk _ _)
  | drop p plan =>
    refine spends_play c rho p (Keeps.modify fun N n i => ?_) i i
    have := f _ n p ((h (p, 0)).upd p (f := fun n => dropPlan plan { n with working := none })
      (fun n => mild_dropPlan plan { n with working := none }) N n i)
    rwa [upd_upd] at this
  | work p y => exact spends_play c rho p ((h (p, 0)).change p (by exact fun _ => ⟨rfl, rfl, rfl⟩)) i i
  | step m => exact spends_step mac c rho h pays f ap m i

theorem forged_step (m : Step) {N : Notes} (i : N.forged = true) : Leaves (·.2.forged = true) (relayStep mac c rho m N) :=
  (spends_step (cnt := false) (n := 0) (I := fun N _ => N.forged = true) mac c rho (fun _ => ⟨fun _ _ _ x => x.forged, fun _ _ _ _ => id⟩)
    (fun _ _ _ _ _ x => ⟨Nat.zero_le _, x⟩) (fun _ _ _ x => x) (fun _ _ _ x => x) m i).leaves
theorem forged_stays (m : Move) {N : Notes} (i : N.forged = true) : Leaves (·.2.forged = true) (relay mac c rho m N) := by
  have h (w) : Plain w fun N _ => N.forged = true := ⟨fun _ _ _ x => x.forged, fun _ _ _ _ => id⟩
  refine Spends.leaves (cnt := false) (n := 0) ?_
  by_cases hb : m.isBatch = true
  · cases m with
    | batch roles sid plan v =>
      simp only [relay]
      split
      exacts [fun _ => (spends_prepare _ _ _ _ _ 0).bind fun _ _ _ => i, i]
    | _ => cases hb
  by_cases hk : ∃ sid i, m = .keep sid i
  · obtain ⟨sid, j, rfl⟩ := hk
    simp only [relay]
    split
    · exact i
    · split
      · exact i
      refine spends_play c rho _ (I := fun N _ => N.forged = true) (J := fun N _ => N.forged = true)
        (keeps_thenForget _ (fun _ _ _ x => x) (((h (0, 0)).change _ (by exact fun _ => ⟨rfl, rfl, rfl⟩)).bind fun _ =>
          (Keeps.me _).bind fun _ => ?_)) i i
      split
      exacts [fun _ _ x => x, fun _ _ x => x]
  · exact spends_relay mac c rho h (fun _ _ _ _ _ x => ⟨Nat.zero_le _, x⟩) (fun _ _ _ x => x) (fun _ _ _ x => x) m
      (by simpa using hb) (fun a b e => hk ⟨a, b, e⟩) i

/-- The pairs of a batch and a signer that has not kept it. -/
def waiting (M : Names) (kept : List (Bytes × Party)) : Finset (Bytes × Party) :=
  @Finset.filter _ (fun x => x ∉ kept ∧ ∃ y ∈ M.plans[M.batch x.1]?, ∃ i, y.1 (roleOf i) = x.2)
    (fun _ => propDecidable _) (M.batches.toFinset ×ˢ univ)
theorem mem_waiting {M kept} {x : Bytes × Party} : x ∈ waiting M kept ↔ x.1 ∈ M.batches ∧ x ∉ kept ∧
    ∃ y ∈ M.plans[M.batch x.1]?, ∃ i, y.1 (roleOf i) = x.2 := by
  simp only [waiting, mem_filter, mem_product, List.mem_toFinset, mem_univ, and_true]
/-- The attempts that a party may still use, and 64 for each batch that a signer has not kept. -/
def left (N : Notes) : ℕ :=
  ∑ p, (N.party p).attempts.countP (!·.used) + 64 * #(waiting N.names N.kept)
def Room (B : ℕ) (N : Notes) (n : ℕ) : Prop := left N + 128 * B ≤ n ∧ N.names.plans.length = N.names.batches.length ∧
  ∀ y ∈ N.names.plans, y.2.attempts.val.length ≤ 64
theorem room_plain (B : ℕ) (w) : Plain w (Room B) := by
  refine ⟨fun N N' n a i => ?_, fun N n m x i => ⟨i.1.trans x, i.2⟩⟩
  unfold Room left at *
  simp only [(a.party _).1, a.names.1, a.names.2.2]; exact i
theorem room_pays (B : ℕ) : Pays true (Room B) := by
  intro N n p t u i
  have e : ((N.party p).use t).attempts.countP (!·.used) + 1 = (N.party p).attempts.countP (!·.used) := by
    have a := count_use u.1 u.2
    have b := List.length_eq_countP_add_countP (l := (N.party p).attempts) (·.used)
    have d := List.length_eq_countP_add_countP (l := ((N.party p).use t).attempts) (·.used)
    simp only [use_length, decide_not, Bool.decide_eq_true] at b d
    have : ((N.party p).use t).attempts.countP (·.used) = _ := a
    omega
  have s : left (N.upd p (·.use t)) + 1 = left N := by
    unfold left
    rw [upd_names, show (N.upd p (·.use t)).kept = N.kept from rfl, ← Finset.add_sum_erase _ _ (mem_univ p), ← Finset.add_sum_erase _ _ (mem_univ p), upd_party,
      Finset.sum_congr rfl fun p' y => by rw [upd_party_ne _ _ _ (Finset.ne_of_mem_erase y)]]
    omega
  have := i.1
  exact ⟨by simp; omega, by simp; omega, i.2⟩
theorem room_batch {B N n roles sid plan} (r : Runnable N.names roles sid plan) (l) (i : Room (B + 1) N n) :
    Room B { N with names := grown N.names roles sid plan, link := l } n := by
  obtain ⟨a, b, d⟩ := i
  refine ⟨le_trans ?_ a, by simp [grown, b], fun y hy => ?_⟩
  · have : #(waiting (grown N.names roles sid plan) N.kept) ≤ #(waiting N.names N.kept) + 2 := by
      refine le_trans (card_le_card (t := _ ∪ {(sid, roles 1), (sid, roles 2)}) fun x hx => ?_)
        ((card_union_le _ _).trans (Nat.add_le_add_left card_le_two _))
      obtain ⟨x₁, x₂, y, hy, j, x₃⟩ := mem_waiting.1 hx
      simp only [grown, Names.batch] at x₁ hy
      rcases List.mem_append.1 x₁ with x₁ | x₁
      · refine mem_union_left _ (mem_waiting.2 ⟨x₁, x₂, y, ?_, j, x₃⟩)
        rw [List.idxOf_append_of_mem x₁, List.getElem?_append_left (b ▸ List.idxOf_lt_length_iff.2 x₁)] at hy
        exact hy
      · obtain rfl : x.1 = sid := by simpa using x₁
        rw [List.idxOf_append_of_notMem r.2.1, ← b] at hy
        obtain rfl : (roles, plan) = y := by simpa using hy
        refine mem_union_right _ ?_
        obtain ⟨s, p⟩ := x
        fin_cases j <;> simp_all [roleOf]
    unfold left
    dsimp only
    omega
  · rcases List.mem_append.1 hy with x | x
    · exact d y x
    · obtain rfl : y = (roles, plan) := by simpa using x
      exact (plan_valid r.2.2.2.1).2.2.2.1
/-- A party's note changes, and holds at most e more unused attempts. -/
theorem left_upd (N : Notes) (p : Party) (g : Note → Note) {e : ℕ}
    (h : (g (N.party p)).attempts.countP (!·.used) ≤ (N.party p).attempts.countP (!·.used) + e) : left (N.upd p g) ≤ left N + e := by
  unfold left
  rw [upd_names, show (N.upd p g).kept = N.kept from rfl, ← Finset.add_sum_erase _ _ (mem_univ p),
    ← Finset.add_sum_erase _ _ (mem_univ p), upd_party,
    Finset.sum_congr rfl fun p' y => by rw [upd_party_ne _ _ _ (Finset.ne_of_mem_erase y)]]
  omega
theorem room_forgets (B : ℕ) : Forgets (Room B) := fun N n p i => by
  refine ⟨le_trans (Nat.add_le_add_right (left_upd N p Note.forget (e := 0) ?_) _) i.1, i.2⟩
  unfold Note.forget
  split
  · exact le_rfl
  · dsimp only
    rw [List.countP_map]
    exact (List.filter_sublist.countP_le)
theorem room_kept {B N n sid roles plan i} (e : N.names.plans[N.names.batch sid]? = some (roles, plan))
    (new : (sid, roles (roleOf i)) ∉ N.kept) (r : Room B N n) :
    left { N with kept := (sid, roles (roleOf i)) :: N.kept } + 64 ≤ left N := by
  have mem : sid ∈ N.names.batches := List.idxOf_lt_length_iff.1 (r.2.1 ▸ (List.getElem?_eq_some_iff.1 e).1)
  have lt : #(waiting N.names ((sid, roles (roleOf i)) :: N.kept)) < #(waiting N.names N.kept) := by
    refine card_lt_card ((ssubset_iff_of_subset fun x hx => ?_).2 ⟨(sid, roles (roleOf i)), ?_, fun x => ?_⟩)
    · obtain ⟨x₁, x₂, x₃⟩ := mem_waiting.1 hx
      exact mem_waiting.2 ⟨x₁, fun y => x₂ (List.mem_cons_of_mem _ y), x₃⟩
    · exact mem_waiting.2 ⟨mem, new, _, e, i, rfl⟩
    · exact (mem_waiting.1 x).2.1 List.mem_cons_self
  unfold left
  dsimp only
  omega
theorem keep_count {sid plan n n'} (k : keep sid plan n = .ok n') :
    n'.attempts.countP (!·.used) ≤ n.attempts.countP (!·.used) + plan.attempts.val.length := by
  unfold keep at k
  cases o : List.mapM (findNonce n plan.roles) (plan.old.val.map oldName) with
  | error => rw [o] at k; cases k
  | ok old =>
    rw [o] at k; cases k
    rw [List.countP_append]
    exact Nat.add_le_add_left (List.countP_le_length.trans (by simp)) _
theorem room_run {β : Type} (A : Prog Move Move.Reply β) {B N n} (hA : A.Calls Move.isBatch B) (r : Room B N n) :
    Spends true (A.serve (relay mac c rho) N) n fun _ _ => True := by
  induction A generalizing B N n with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hA b) r
  | ask m k ih =>
    refine Spends.bind (P := fun y j => Room (B - m.isBatch.toNat) y.2 j) ?_ fun y j x => ih y.1 (hA.2 y.1) x
    by_cases hb : m.isBatch = true
    · have := hA.1
      rw [hb] at this ⊢
      obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le' this
      cases m with
      | batch roles sid plan v =>
        simp only [relay]
        split
        · rename_i run
          exact fun _ => (spends_prepare _ _ _ _ _ n).bind fun y _ e => by
            obtain ⟨rfl, e⟩ := e
            show Room B { N with names := y.2, link := _ } _
            rw [e]; exact room_batch run _ r
        · exact ⟨le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _) r.1, r.2⟩
      | _ => cases hb
    rw [Bool.not_eq_true] at hb
    rw [hb]
    by_cases hk : ∃ sid i, m = .keep sid i
    · obtain ⟨sid, j, rfl⟩ := hk
      simp only [relay]
      split
      · exact r
      · rename_i roles plan e
        split
        · exact r
        rename_i new
        have lt := room_kept e new r
        have r' : Room B { N with kept := (Rust.bytes sid.val, roles (roleOf j)) :: N.kept } n := ⟨by have := r.1; omega, r.2⟩
        have P := room_plain B (0, 0)
        let J (N' : Notes) (m : ℕ) := Room B N' m ∧ left N' + 64 + 128 * B ≤ m
        refine spends_play c rho _ (I := J) (J := Room B) (keeps_thenForget _ (room_forgets B)
          (Keeps.modify_bind (J := J) (fun N' m i => ?_) (Keeps.readMe fun y => ?_))) ⟨r', by have := r.1; omega⟩ r'
        · have a := left_upd N' (roles (roleOf j)) ({ · with working := none }) (e := 0) le_rfl
          exact ⟨P.upd _ (f := ({ · with working := none })) (fun _ => ⟨rfl, rfl, rfl⟩) N' m i.1,
            le_trans (Nat.add_le_add_right (Nat.add_le_add_right a _) _) i.2⟩
        split
        · rename_i n' k
          rintro N' m ⟨rfl, i, b⟩
          have a := left_upd N' _ (fun _ => n') ((keep_count k).trans (Nat.add_le_add_left (r.2.2 _ (List.mem_of_getElem? e)) _))
          exact ⟨le_trans (Nat.add_le_add_right a _) b, i.2⟩
        · exact fun N' m i => P.upd _ (mild_dropPlan plan) N' m i.2.1
    · exact spends_relay mac c rho (room_plain B) (room_pays B) (room_forgets B) (fun _ _ _ x => x) m hb
        (fun a b e => hk ⟨a, b, e⟩) r
theorem counted : Counted := fun mac c A B h x =>
  (room_run mac c x.2 (A.rest x.1) (h x.1) ⟨by simp [left, waiting, noNotes], rfl, by simp [noNotes]⟩).calls.map

end Refine.Nunatak.Code
