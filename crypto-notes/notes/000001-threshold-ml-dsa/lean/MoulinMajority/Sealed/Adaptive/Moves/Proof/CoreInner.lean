import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreKeyRun
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreTied
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreLens
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (Passes' echoIn madeBy scriptOf lockAt)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (sendP eval_send eval_hear took_word step_cases tookEarly tookLate face_echo face_echo₀)
variable {g : Fix G} {K : Lens G} {i : Party G} {κ : Ring G}

/-! ## Values at a fixed table -/
theorem ora_narrow : OnBytes.Core.ora (narrow g) = ora g := rfl
theorem ora_seen : OnBytes.Core.ora (seenBy g K i κ) = ora g := rfl
theorem seen_key (j : Party G) (rid) : seenBy g K i κ (.inl (.key rid (pairOf i j))) = K.tag i j (κ j) κ.new (.run rid (pairOf i j)) := by
  have : (if (pairOf i j).1 = i then (pairOf i j).2 else (pairOf i j).1) = j := by
    unfold pairOf; rcases le_total i j with u | u
    · simp [min_eq_left u, max_eq_right u]
    · simp only [min_eq_right u, max_eq_left u]; split_ifs with e <;> simp [*]
  simp only [seenBy, this]

/-! ## The inner steps over the service -/
theorem no_calls {Q : Type} {R : Q → Type} (p : Prog Q R α) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem none_bind {c : Need G → Bool} {p : Code G α} {q : α → Code G β} (h : Law.Calls c p 0) (h' : ∀ a, Law.Calls c (q a) 0) : Law.Calls c (p >>= q) 0 := by
  show Law.Calls c (p.bind q) 0
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact ⟨h.1, fun r => by simpa using ih r (by simpa using h.2 r)⟩
theorem none_each {c : Need G → Bool} {n : ℕ} {q : Fin n → Code G α} (h : ∀ j, Law.Calls c (q j) 0) : Law.Calls c (each n q) 0 := by
  induction n with
  | zero => trivial
  | succ n ih => exact none_bind (h 0) fun _ => none_bind (ih fun j => h j.succ) fun _ => trivial
theorem streamless_send {O Q γ : Type} {R : Q → Type} (t late) (a : Run G O O Q R γ) (p) : Law.Calls (· matches .stream ..) (send t late a p) 0 := by
  cases p <;> unfold send <;> try trivial
  dsimp only; split_ifs
  exacts [none_bind (none_each fun j => ⟨le_rfl, fun _ => trivial⟩) fun _ => trivial, trivial]
theorem streamless_hear {O Q γ : Type} {R : Q → Type} (t late) (a : Run G O O Q R γ) (r h tags) : Law.Calls (· matches .stream ..) (hear t late a r h tags) 0 := by
  unfold hear; split
  exacts [none_bind (none_each fun j => ⟨le_rfl, fun _ => trivial⟩) fun _ => trivial, trivial]
theorem streamless_ora {γ : Type} (p : X γ) : Law.Calls (· matches .stream ..) (p.via (R' := Need.Ans) fun z => call (Need.ora (G := G) z)) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem streamless_step (level) {m : Memory G} (l c k) (y : Command (types G Unit) ⊕ In G) (ns : m.batch.isSome) :
    Law.Calls (· matches .stream ..) (Sessions.step level i l c m k y) 0 := by
  have pr (t a p) : Law.Calls (· matches .stream ..) (proceed (G := G) t a p) 0 := none_bind (streamless_ora _) fun _ => streamless_send ..
  rcases step_cases i level k y with e | ⟨t, rfl, e⟩ | ⟨r, h, tags, rfl⟩ | ⟨n, r, ts, rfl, e⟩ | e
  · rw [e]; trivial
  · rw [e]; unfold Sessions.begin; rw [if_neg fun w => by simp [w.1] at ns]; trivial
  · obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 ns
    simp only [Sessions.step, e]
    split; · trivial
    split
    · refine none_bind (streamless_hear ..) fun y => ?_
      rcases y with _ | y | y
      exacts [trivial, trivial, none_bind (pr ..) fun _ => trivial]
    split; swap; · trivial
    refine none_bind (streamless_hear ..) fun y => ?_
    rcases y with _ | y | y
    · trivial
    · trivial
    cases y with
    | done => show Law.Calls _ (commit ..) 0; unfold commit; dsimp only; split; exacts [none_bind (pr ..) fun _ => trivial, trivial]
    | _ => exact none_bind (streamless_send ..) fun _ => trivial
  · rw [e]; rcases m.batch with _ | a
    · trivial
    rcases m.phases 0 with _ | b
    · trivial
    show Law.Calls _ (Sessions.sign ..) 0; unfold Sessions.sign; split
    · split_ifs
      exacts [none_bind (pr ..) fun _ => trivial, trivial]
    · trivial
  · rw [e]; cases m.batch <;> trivial
theorem streamless_replied (t m share rid wd r h tags) : Law.Calls (· matches .stream ..) (replied i t m share rid wd r h tags) 0 := by
  have on' (m a p) : Law.Calls (· matches .stream ..) (onward t m a p) 0 := none_bind (streamless_ora _) fun _ => none_bind (streamless_send ..) fun _ => trivial
  unfold replied; split
  · refine none_bind (streamless_hear ..) fun y => ?_
    split; exacts [on' .., trivial]
  · refine none_bind (streamless_hear ..) fun y => ?_
    split; swap; · trivial
    dsimp only; split
    · unfold entered; dsimp only; split; exacts [on' .., on' .., trivial]
    · exact none_bind (streamless_send ..) fun _ => trivial
  · trivial
variable (W) in
/-- The tags that an answer y makes on the hash v, under their names. -/
def madeOn (i : Party G) (κ : Ring G) (v : Dig) (k : ℕ) (y : Out G × Memory G) : List (Option (Handle G) × Party G × Party G × Dig × Tagged) :=
  (madeBy (formOf W) i v k y).map fun x => (κ x.2.1, x)
variable (W g K) in
/-- The answer y with its tags on the hash v. -/
def retag (i : Party G) (κ : Ring G) (v : Dig) (k : ℕ) (y : Out G × Memory G) : Out G × Memory G :=
  ((y.1.1, match y.1.1 with | .sent b => tagsOn W g K i κ v (faceOf y.2 k) b | _ => 0), y.2)
variable (W g K) in
/-- The tests on the hash u in the run f, where made lists the tags that have left. -/
abbrev passing (made : List (Option (Handle G) × Party G × Party G × Dig × Tagged)) (i : Party G) (κ : Ring G) (u : Dig) (f : Face G) :
    Party G → Vals → Mac → Bool := fun j e y => decide ((j ∈ G.corrupt ∨ (κ j, j, i, u, W.said f j e) ∈ made) ∧ y = echo g K i κ j false u (W.said f j e))
variable (W) in
/-- The answers of the service to steps that read no stream. -/
def leftAns (g : Fix G) (K : Lens G) (i : Party G) (κ : Ring G) (σ : Streams G) (u : Dig) (f : Face G) (s : Mid G) : (x : Need G) → x.Ans :=
  answers (ora g) σ (fun _ _ => 0) (passing W g K s.made i κ u f)
section Left
variable {σ : Streams G} {rid u v : Dig} {k : ℕ} {c : Face G} {f : (x : Need G) → Acts G x.Ans}
theorem L_bind (p : Code G α) (q : α → Code G β) (s) :
    lefts W g i ((p >>= q).via f) s = lefts W g i ((q (lefts W g i (p.via f) s).1).via f) (lefts W g i (p.via f) s).2 := by
  rw [Hop.via_bind]; exact runs_bind ..
theorem L_still (F : ∀ x, ¬ x matches .stream .. → f x = old κ (OnBytes.needs i (formOf W) rid u c x)) {p : Code G α} (h : Still p)
    (n : Law.Calls (· matches .stream ..) p 0) (s : Mid G) (sees : Sees W g s K i κ) : lefts W g i (p.via f) s = (Hop.eval (leftAns W g K i κ σ u c s) p, s) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact h.1.elim
  | ask x k ih =>
    have one : runs W g true true true i (f x) s = (leftAns W g K i κ σ u c s x, s) := by
      cases x with
      | ora z => rw [F (.ora z) Bool.false_ne_true]; rfl
      | stream => cases n.1
      | tag t j late past e => rw [F (.tag t j late past e) Bool.false_ne_true]; rfl
      | check t j late past e y => rw [F (.check t j late past e y) Bool.false_ne_true]; exact (runs_wish ..).trans ((does_check ..).trans (by rw [sees.2]; rfl))
    refine (runs_bind W g true true true i s (f x) _).trans ?_
    rw [one]; exact ih _ ⟨h.1 _⟩ (by simpa using n.2 _)
/-- The tags on a message leave last. -/
theorem lefts_tags (a : Seat G) (m : Memory G) (k b) (x : Party G → Mac) (s : Mid G) (sees : Sees W g s K i a.ring) : lefts W g i (a.tags W i (faceOf m k) v b) s =
    (tagsOn W g K i a.ring v (faceOf m k) b, { s with made := madeOn W i a.ring v k ((.sent b, x), m) ++ s.made }) := by
  unfold Seat.tags tagsOn madeOn madeBy
  dsimp only
  rw [← face_echo]
  split_ifs
  · have := runs_tags (W := W) (g := g) (guard := true) (hid := true) (ideal := true) (i := i) (κ := a.ring) (s := s) id v fun j => W.said (faceOf m k) i (b.entry j)
    simp only [sees.2, id] at this
    rw [List.map_reverse, List.map_map]; exact this
  · rfl
end Left
theorem Owned.batched {m : Memory G} (own : Owned i m) {k} (h : (m.phases k).isSome) : m.batch.isSome :=
  Option.isSome_iff_ne_none.2 fun e => by simp [own.2.2 e k] at h
/-- An inner step of a batch or an online phase, after the start. -/
theorem lefts_inner (a : Proc G) (σ l c u v k y) (ns : a.memory.batch.isSome) (s : Mid G) (sees : Sees W g s K i κ) :
    let r := Hop.eval (leftAns W g K i κ σ u (faceOf a.memory k) s) (Sessions.step (formOf W).level i l c a.memory k y)
    lefts W g i (old κ (a.inner i (formOf W) l c u v k y)) s = (retag W g K i κ v k r, { s with made := madeOn W i κ v k r ++ s.made }) := by
  intro r
  rw [Proc.inner, old_bind]
  refine (runs_bind ..).trans ?_
  rw [show runs W g true true true i (old κ _) s = (r, s) from (congrArg (lefts W g i · s) (OnBytes.Core.via_via ..)).trans
    (L_still (rid := a.rid) (fun _ _ => rfl) (still_step ..) (streamless_step _ l c k y ns) s sees)]
  rcases r with ⟨⟨_ | b | _ | _, x⟩, m⟩
  · rfl
  · have := lefts_tags (g := g) (i := i) (v := v) (W := W) ⟨a, κ, 0, 0⟩ m k b x s sees
    unfold Seat.tags at this
    dsimp only at this ⊢
    split_ifs at this ⊢
    · rw [old_bind, old_each]; exact (runs_bind ..).trans (by erw [show runs W g true true true i _ s = _ from this]; rfl)
    · exact (congrArg (fun z => (((Response.sent b, z.1), m), z.2)) this :)
  · rfl
  · rfl
/-- An inner step of a key run from round 2 on. Its tags follow by lefts_tags. -/
theorem lefts_replied (a : Seat G) {m} (σ t share rid wd r h tags u) (s : Mid G) (sees : Sees W g s K i a.ring) :
    lefts W g i ((replied i t m share rid wd r h tags).via (a.needs W i u)) s =
      (Hop.eval (leftAns W g K i a.ring σ u (faceOf a.proc.memory 0) s) (replied i t m share rid wd r h tags), s) :=
  L_still (rid := a.proc.rid) (fun x n => by cases x <;> first | rfl | exact (n rfl).elim) (still_replied ..) (streamless_replied ..) s sees

/-! ## The inner steps of a shadow -/
theorem rights_still {r : (x : Need G) → Deeds G x.Ans} {ans : (x : Need G) → x.Ans} {σ} {c : Need G → Bool} (h : ∀ x, ¬ c x → rights g (r x) σ = .pure (ans x, σ))
    {p : Code G α} (s : Still p) (n : Law.Calls c p 0) : rights g (p.via r) σ = .pure (Hop.eval ans p, σ) := by
  induction p with
  | ret a => exact PMF.pure_map ..
  | draw q k ih => exact s.1.elim
  | ask x k ih =>
    have u : ¬ c x := fun u => by simpa [u] using n.1
    exact (rights_then (p := r x) _ (h x u)).trans (ih _ ⟨s.1 _⟩ (by simpa [u] using n.2 _))
theorem rights_oracle (z : Ora) (σ : Under G) : rights g (deed (.ora z)) σ = .pure (ora g z, σ) := by
  obtain ⟨d, z', u, used⟩ := σ
  exact PMF.pure_map ..
/-- The answers of the books to a shadow. -/
def rightAns (g : Fix G) (K : Lens G) (b : Books W) (i : Party G) (κ : Ring G) (u : Dig) (f : Face G) : (x : Need G) → x.Ans :=
  answers (ora g) 0 (fun _ _ => 0) (passing W g K b.made i κ u f)
/-! ## Code of a shadow over the chest -/
section Mocks
variable {b : Books W} {c c' : Chest G} {σ σ' : Under G}
theorem mocks_pure (b : Books W) (a : α) (c σ) : mocks g b i (pure a) c σ = .pure ((a, c), σ) := rights_pure ..
theorem mocks_then {p : Acts G α} {a} (f : α → Acts G β) (h : mocks g b i p c σ = .pure ((a, c'), σ')) : mocks g b i (p >>= f) c σ = mocks g b i (f a) c' σ' := by
  unfold mocks at h ⊢; rw [serve_bind']; exact rights_then _ h
theorem mocks_map {p : Acts G α} {a} (f : α → β) (h : mocks g b i p c σ = .pure ((a, c'), σ')) : mocks g b i (f <$> p) c σ = .pure ((f a, c'), σ') :=
  (mocks_then _ h).trans (mocks_pure ..)
theorem mocks_wish (x : Wish G) : mocks g b i (wish x) c σ = rights g (b.mock i x c) σ :=
  congrArg (rights g · σ) (show b.mock i x c >>= (fun r => pure (r.1, r.2)) = _ from bind_pure _)
theorem mocks_mapM {f : α → Acts G β} {v : α → β} (l : List α) (h : ∀ a ∈ l, mocks g b i (f a) c σ = .pure ((v a, c), σ)) :
    mocks g b i (l.mapM f) c σ = .pure ((l.map v, c), σ) := by
  induction l with
  | nil => exact mocks_pure ..
  | cons a l ih => rw [List.mapM_cons, mocks_then _ (h a (.head _)), mocks_then _ (ih fun b m => h b (.tail _ m))]; exact mocks_pure ..
theorem mocks_each {n : ℕ} {f : Fin n → Acts G β} {v : Fin n → β} (h : ∀ a, mocks g b i (f a) c σ = .pure ((v a, c), σ)) :
    mocks g b i (each n f) c σ = .pure ((v, c), σ) := by
  induction n with
  | zero => exact (mocks_pure ..).trans (congrArg (fun v => PMF.pure ((v, c), σ)) (funext fun j => j.elim0))
  | succ n ih => rw [each, mocks_then _ (h 0), mocks_then _ (ih fun j => h j.succ)]; exact (mocks_pure ..).trans (congrArg (fun v => PMF.pure ((v, c), σ)) (Fin.cons_self_tail v))
theorem mocks_still {r : (x : Need G) → Acts G x.Ans} {ans : (x : Need G) → x.Ans} {k : Need G → Bool} (h : ∀ x, ¬ k x → mocks g b i (r x) c σ = .pure ((ans x, c), σ))
    {p : Code G α} (s : Still p) (n : Law.Calls k p 0) : mocks g b i (p.via r) c σ = .pure ((Hop.eval ans p, c), σ) := by
  induction p with
  | ret a => exact mocks_pure ..
  | draw q k ih => exact s.1.elim
  | ask x k' ih =>
    have u : ¬ k x := fun u => by simpa [u] using n.1
    exact (mocks_then (p := r x) _ (h x u)).trans (ih _ ⟨s.1 _⟩ (by simpa [u] using n.2 _))
theorem mocks_hash (x) : mocks g b i (wish (.old κ (.hash x))) c σ =
    .pure ((base g (.hash x.raw), { c with seen := (.inl x, base g (.hash x.raw)) :: c.seen }), σ) :=
  (mocks_wish ..).trans (rights_map _ (rights_cell ..))
theorem mocks_none {n : ℕ} {f : Fin n → Acts G Mac} (h : ∀ j, mocks g b i (f j) c σ = .pure ((0, c), σ)) : mocks g b i (each n f) c σ = .pure ((0, c), σ) := mocks_each h
/-- A shadow makes no tag. -/
theorem rights_tags (a : Seat G) (f v y) : mocks g b i (a.tags W i f v y) c σ = .pure ((0, c), σ) := by
  unfold Seat.tags; split_ifs
  exacts [mocks_none fun _ => (mocks_wish (.old a.ring (.tag ..))).trans (rights_pure ..), mocks_pure ..]
end Mocks
section Right
variable {b : Books W} (shown : Lit g b K)
include shown
theorem rights_markAt {j} (en : Entered b.chest i j (κ j)) (l out v σ) : rights g (b.mark i κ l j out v) σ = .pure (mark g K i κ l j out v, σ) := by
  cases out
  exacts [shown i j _ _ (.mark l j i v) en (pair_comm ..) nofun σ, shown i j _ _ (.mark l i j v) en rfl nofun σ]
theorem rights_echoAt {j} (en : Entered b.chest i j (κ j)) (out v e σ) : rights g (b.echo i κ j out v e) σ = .pure (echo g K i κ j out v e, σ) := by
  cases out
  exacts [shown i j _ _ (.echo j i v e) en (pair_comm ..) nofun σ, shown i j _ _ (.echo i j v e) en rfl nofun σ]
theorem rights_need (en : ∀ j, Entered b.chest i j (κ j)) (rid u f c σ) (x : Need G) (n : ¬ x matches .stream ..) :
    mocks g b i (old κ (OnBytes.needs i (formOf W) rid u f x)) c σ = .pure ((rightAns g K b i κ u f x, c), σ) := by
  cases x with
  | ora z => exact (mocks_wish (.old κ (.ora z))).trans (rights_map _ (rights_oracle z σ))
  | stream => exact (n rfl).elim
  | tag => exact mocks_pure ..
  | check t' j late past e y =>
    refine (mocks_wish (.old κ (.check j u (W.said f j e) y))).trans ?_
    simp only [Books.mock, rightAns, answers]
    split_ifs with w
    · exact (rights_map _ (rights_map _ (rights_echoAt shown (en j) ..))).trans (congrArg (fun v => PMF.pure ((v, c), σ)) (decide_eq_decide.2 (and_iff_right w).symm))
    · exact (rights_map _ (rights_pure ..)).trans (congrArg (fun v => PMF.pure ((v, c), σ)) (decide_eq_false fun v => w v.1).symm)
theorem rights_inner (en : ∀ j, Entered b.chest i j (κ j)) (a : Proc G) (ns : a.memory.batch.isSome) (l d u v k y c) (σ : Under G) :
    let r := Hop.eval (rightAns g K b i κ u (faceOf a.memory k)) (Sessions.step (formOf W).level i l d a.memory k y)
    mocks g b i (old κ (a.inner i (formOf W) l d u v k y)) c σ = .pure ((((r.1.1, 0), r.2), c), σ) := by
  intro r
  have first : mocks g b i (old κ ((Sessions.step (formOf W).level i l d a.memory k y).via (OnBytes.needs i (formOf W) a.rid u (faceOf a.memory k)))) c σ =
      .pure ((r, c), σ) := by
    rw [old, OnBytes.Core.via_via]
    exact mocks_still (k := (· matches .stream ..)) (fun x n => rights_need shown en _ _ _ _ _ x n) (still_step ..) (streamless_step _ l d k y ns)
  rw [Proc.inner, old_bind]
  refine (mocks_then _ first).trans ?_
  rcases r with ⟨⟨_ | m | _ | _, _⟩, μ⟩
  · exact mocks_pure ..
  · dsimp only
    split_ifs
    · rw [old_bind, old_each]; exact (mocks_then _ (mocks_none fun _ => (mocks_wish (.old κ (.tag ..))).trans (rights_pure ..))).trans (mocks_pure ..)
    · exact mocks_pure ..
  · exact mocks_pure ..
  · exact mocks_pure ..
theorem rights_replied (a : Seat G) (en : ∀ j, Entered b.chest i j (a.ring j)) (t m share rid wd r h tags u c) (σ : Under G) :
    mocks g b i ((replied i t m share rid wd r h tags).via (a.needs W i u)) c σ =
      .pure ((Hop.eval (rightAns g K b i a.ring u (faceOf a.proc.memory 0)) (replied i t m share rid wd r h tags), c), σ) := by
  refine mocks_still (k := (· matches .stream ..)) (fun x w => ?_) (still_replied ..) (streamless_replied ..)
  cases x <;> first | exact (w rfl).elim | exact rights_need shown en a.proc.rid u _ c σ _ w
end Right
theorem Shadow.public {a a' : Seat G} (h : Shadow a a') : a'.proc.depth = a.proc.depth ∧ a'.proc.waits = a.proc.waits ∧
    ready a'.proc.memory = ready a.proc.memory ∧ commits a'.proc.memory = commits a.proc.memory ∧ echoOf a'.proc.memory = echoOf a.proc.memory ∧
    (a'.proc.memory.phases 0).isSome = (a.proc.memory.phases 0).isSome := h.2.2.public
theorem Shadow.mended {a a' : Seat G} (h : Shadow a a') (b : Books W) : Shadow a (b.mended i a') := by
  have told' {O Q γ : Type} {R : Q → Type} {c c' : Run G O O Q R γ} (l : Like c c') (y) : Like c (told y c') ∧ (told y c').own = c'.own :=
    ⟨⟨l.1, l.2, l.3, l.4, Eq.trans (by unfold told; dsimp only; split <;> simp_all) l.5⟩, rfl⟩
  obtain ⟨e₁, e₂, e, sb, sp⟩ := h
  refine ⟨e₁, e₂, by rw [Books.mended]; dsimp only; rw [e], ?_, fun k => ?_⟩
  · obtain ⟨u, u'⟩ | ⟨c, c', u, u', lk, rc⟩ := sb
    · exact .inl ⟨u, by simp [Books.mended, u']⟩
    · exact .inr ⟨c, _, u, by simp only [Books.mended, u']; rfl, (told' lk _).1, rc⟩
  · obtain ⟨u, u'⟩ | ⟨c, c', u, u', lk⟩ := sp k
    · exact .inl ⟨u, by simp [Books.mended, u']⟩
    · exact .inr ⟨c, _, u, by simp only [Books.mended, u']; rfl, (told' lk _).1⟩
theorem mended_streams (a : Seat G) (b : Books W) : ∀ c ∈ (b.mended i a).proc.memory.batch, ∃ c₀ ∈ a.proc.memory.batch, c.own = c₀.own := fun c m => by
  obtain ⟨c₀, u, rfl⟩ := Option.map_eq_some_iff.1 m; exact ⟨c₀, u, rfl⟩
/-- The shadow's last message is the open one. -/
theorem lastOf_mended {a a' : Seat G} (h : Shadow a a') {b : Books W} {y} (e : lastOf a.proc.memory 0 = some y)
    (s : b.said.lookup (a.proc.th, i) = some y.2.2.2) : lastOf (b.mended i a').proc.memory 0 = lastOf a.proc.memory 0 := by
  have told' {O Q γ : Type} {R : Q → Type} {c c' : Run G O O Q R γ} (l : Like c c')
      (e : c.log.head?.map (fun y => (y.1.echo, y.1.lists, y.1.spread, y.2)) = some y) :
      (told (some y.2.2.2) c').log.head?.map (fun y => (y.1.echo, y.1.lists, y.1.spread, y.2)) = some y := by
    have := l.5
    rcases u : c.log with _ | ⟨⟨s, d⟩, _⟩ <;> rcases u' : c'.log with _ | ⟨⟨s', d'⟩, _⟩ <;> simp_all [told]
    obtain rfl := this; rw [← e]
  have th : a'.proc.th = a.proc.th := by rw [h.2.2.1]
  rw [e]
  obtain ⟨-, -, -, sb, sp⟩ := h
  obtain ⟨v, v'⟩ | ⟨c, c', v, v', lc⟩ := sp 0
  · obtain ⟨u, u'⟩ | ⟨c, c', u, u', lc, -⟩ := sb
    · simp [lastOf, u, v] at e
    · simp only [lastOf, u, v, if_true] at e
      simp only [lastOf, Books.mended, u', v', th, s, Option.map_none, Option.map_some, if_true]; exact told' lc e
  · simp only [lastOf, v] at e
    simp only [lastOf, Books.mended, v', th, s, Option.map_some, if_true]; exact told' lc e

/-! ## The true states of a run of either kind -/
variable {o o' : Origin G} {H H' : Path G}
/-- The number of replies after which the echo before the commit point is formed. -/
def lock (t : Task G) : ℕ := if isBatch t then lockAt t else lockK t
theorem flat_length : (flat H).length = H.length := List.length_map _
theorem flat_cons {e} : flat (e :: H) = (e.1, e.2.1) :: flat H := rfl
theorem flat_fst : (flat H).map (·.1) = H.map (·.1) := by simp [flat]
theorem flat_nil : flat H = [] ↔ H = [] := List.map_eq_nil_iff
theorem run_batch (b : isBatch o.t) : runAt W g K o H = batchAt (formOf W) (seenBy g K o.x.i o.ring) noKeys o.recs o.t o.x (flat H) :=
  if_pos (isBatch_iff.symm.trans b)
theorem run_key (b : ¬ isBatch o.t) : runAt W g K o H = ((keyRun g o (streams g K o) H).1, (keyRun g o (streams g K o) H).2.1) :=
  if_neg fun u => b (isBatch_iff.trans u)
theorem wrote_batch (b : isBatch o.t) : wrote g K o H = none := if_pos (isBatch_iff.symm.trans b)
theorem wrote_key (b : ¬ isBatch o.t) : wrote g K o H = (keyRun g o (streams g K o) H).2.2 := if_neg fun u => b (isBatch_iff.trans u)
theorem streams_batch (b : isBatch o.t) : streams g K o = OnBytes.Core.streams (seenBy g K o.x.i o.ring) noKeys o.x.i o.x.rid := if_pos (isBatch_iff.symm.trans b)
theorem streams_key (b : ¬ isBatch o.t) : streams g K o = early K o.x.i o.x.rid + shift K o :=
  (if_neg fun u => b (isBatch_iff.trans u)).trans (add_sub_cancel ..).symm
theorem streams_real (b : ¬ isBatch o.t) : streams g K o = fun j => K.real o.x.i j (o.ring j) o.x.rid := if_neg fun u => b (isBatch_iff.trans u)
theorem msg_batch (b : isBatch o.t) : msgAt W g K o H = OnBytes.Core.msgAt (formOf W) (seenBy g K o.x.i o.ring) noKeys o.recs o.t o.x (flat H) := by
  rw [msgAt, run_batch b]; rfl
theorem sent_batch (b : isBatch o.t) : Sent W g K o H ↔ OnBytes.Core.Sent (formOf W) (seenBy g K o.x.i o.ring) noKeys o.recs o.t o.x (flat H) := by
  rw [Sent, run_batch b]; rfl
theorem sent_key (b : ¬ isBatch o.t) : Sent W g K o H ↔ Goes g o (streams g K o) H := by rw [Sent, run_key b]; rfl
theorem everyone_batch {t : Task G} (b : isBatch t) : everyone t = t.parties := by cases t <;> first | exact union_empty _ | cases b
theorem tagging_batch {t : Task G} (b : isBatch t) (n) : tagging t n = taggers t n := by cases t <;> first | rfl | cases b
theorem writes_iff {t : Task G} {j} (b : ¬ isBatch t) (m : j ∈ everyone t) : Writes t j ↔ j ∈ storers t := by
  cases t with
  | batch => exact (b rfl).elim
  | keygen ρ => exact iff_of_true (.inl rfl) ((everyone_keygen (G := G) ρ).subset m)
  | reshare => exact or_iff_right nofun
theorem mine_recs : mine o.recs o.x.i = o.recs := by
  unfold mine Origin.recs; cases keyIn o.t <;> simp
theorem admits (b : isBatch o.t) (ok : o.t.Ok) (mem : o.x.i ∈ everyone o.t) : Admits o.x.i (mine o.recs o.x.i) o.t := by
  rw [everyone_batch b] at mem
  refine ⟨ok, isBatch_iff.symm.trans b, mem, ?_⟩
  rw [mine_recs]
  rcases o with ⟨t, x, _, sh, _, _⟩
  cases t <;> first | cases b | skip
  simp only [share, State.share, Origin.recs, keyIn] at mem ⊢
  rw [if_pos mem]; simp
theorem run_nil (b : isBatch o.t) (e : o'.t = o.t) (e₁ : o'.x.i = o.x.i) (e₂ : o'.x.rid = o.x.rid) (e₃ : o'.ring = o.ring ∧ o'.share = o.share) :
    runAt W g K o' [] = runAt W g K o [] := by
  rw [run_batch b, run_batch (e ▸ b)]
  simp only [flat, List.map_nil, batchAt, Origin.recs, e, e₁, e₂, e₃.1, e₃.2]
theorem dealt_batch (b : isBatch o.t) : dealtAt W g K o = msgAt W g K o [] := if_pos (isBatch_iff.symm.trans b)
theorem dealt_key (b : ¬ isBatch o.t) : dealtAt W g K o = { deal := fun c => o.t.plan.entry o.t o.x.i ⟨early K o.x.i o.x.rid, 0, 0⟩ c } :=
  (if_neg fun u => b (isBatch_iff.trans u)).trans (congrArg (fun y : Out G => bodyOf y.1) (dealt_eval b).2.1)
/-- The deal of the game's run reads the task, the party and the identifier, and in a batch the names of the keys. -/
theorem dealt_congr (e : o'.t = o.t) (e₁ : o'.x.i = o.x.i) (e₂ : o'.x.rid = o.x.rid) (e₃ : isBatch o.t → o'.ring = o.ring ∧ o'.share = o.share) :
    dealtAt W g K o' = dealtAt W g K o := by
  by_cases b : isBatch o.t
  · rw [dealt_batch b, dealt_batch (e ▸ b), msgAt, msgAt, run_nil b e e₁ e₂ (e₃ b)]
  · rw [dealt_key b, dealt_key (e ▸ b), e, e₁, e₂]
/-- The deal of a key run is the deal of the game's run plus the deal on the shifted streams. -/
theorem msg_nil (b : ¬ isBatch o.t) : msgAt W g K o [] = { deal := (dealtAt W g K o).deal + fun c => o.t.plan.entry o.t o.x.i ⟨shift K o, 0, 0⟩ c } ∧
    (o.x.i ∉ o.t.dealers → (dealtAt W g K o).deal = 0) := by
  rw [dealt_key b, msgAt, run_key b]
  refine ⟨(congrArg (fun y : Out G => bodyOf y.1) (dealt_eval b).2.1).trans ?_, fun u => funext fun c => entry_new _ u ..⟩
  rw [streams_key b]
  exact congrArg (fun d => ({ deal := d } : Message G)) (funext fun c => entry_add ..)
variable (ok : o.t.Ok) (mem : o.x.i ∈ everyone o.t)
include ok mem
theorem owned_at : Owned o.x.i (runAt W g K o H).2 := by
  by_cases b : isBatch o.t
  · rw [run_batch b]; exact OnBytes.Core.owned_at (admits b ok mem)
  · rw [run_key b]; exact key_owned
theorem sent_nil : Sent W g K o [] := by
  by_cases b : isBatch o.t
  exacts [(sent_batch b).2 (OnBytes.Core.sent_nil (admits b ok mem)), (sent_key b).2 (goes_nil b ok mem)]
theorem Sent.tail {e} (h : Sent W g K o (e :: H)) : Sent W g K o H := by
  by_cases b : isBatch o.t
  exacts [(sent_batch b).2 (((sent_batch b).1 h).tail (admits b ok mem)), (sent_key b).2 ((sent_key b).1 h).tail]
/-- The stage follows from the depth. -/
theorem Sent.stage (h : Sent W g K o H) : let m := (runAt W g K o H).2
    ((m.phases 0).isSome ↔ lock o.t < H.length + 1) ∧ (commits m ↔ H.length + 1 = lock o.t) ∧ (isBatch o.t → H.length + 1 ≤ lock o.t + 2) ∧ ¬ ready m ∧
    m.batch.isSome ∧ (∀ k, m.phases (k + 1) = none) ∧ ({ t := o.t, source := o.x.s, nonce := o.x.nonce, memory := m } : Proc G).waits ∧
    echoOf m ⊆ tagging o.t (H.length + 1) ∧ echoIn m 0 = echoOf m ∧ (∃ y ∈ lastOf m 0, y.2.2.2 = msgAt W g K o H) ∧
    (H = [] → echoOf m = ∅) ∧ (isBatch o.t → lock o.t < H.length + 1 → o.x.i ∈ o.t.signers) ∧
    ((wrote g K o H).isSome ↔ ¬ isBatch o.t ∧ H.length + 1 = writeK o.t) := by
  by_cases b : isBatch o.t
  · obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, s₁₀, s₁₁, s₁₂⟩ := ((sent_batch b).1 h).stage (admits b ok mem)
    rw [flat_length] at s₁ s₂ s₃ s₈ s₁₂
    rw [run_batch b, msg_batch b, wrote_batch b, lock, if_pos b, tagging_batch b]
    exact ⟨s₁, s₂, fun _ => s₃, s₄, s₅, s₆, s₇, s₈, s₉, s₁₀, fun e => s₁₁ (flat_nil.2 e), fun _ => s₁₂, by simp [b]⟩
  · obtain ⟨s₁, s₂, -, s₄, s₅, s₆, s₇, s₈, s₉, s₁₀, s₁₁, s₁₂, -⟩ := ((sent_key b).1 h).stage b ok mem
    rw [msgAt, run_key b, wrote_key b, lock, if_neg b]
    exact ⟨s₁, s₂, fun c => (b c).elim, s₄, s₅, s₆, s₇, s₈, s₉, s₁₀, s₁₁, fun c => (b c).elim, s₁₂.trans (and_iff_right b).symm⟩
theorem wrote_sent {y} (w : wrote g K o H = some y) : ¬ isBatch o.t ∧ Sent W g K o H ∧ msgAt W g K o H = {} := by
  have b : ¬ isBatch o.t := fun b => by rw [wrote_batch b] at w; cases w
  obtain ⟨s, -, -, e, -⟩ := key_wrote b ok mem ((wrote_key b).symm.trans w)
  exact ⟨b, (sent_key b).2 s, by rw [msgAt, run_key b]; exact congrArg bodyOf e⟩
theorem script_eq (e₀ : o'.t = o.t) (mem' : o'.x.i ∈ everyone o.t) (e : H'.map (·.1) = H.map (·.1))
    (s : Sent W g K o H ∨ isBatch o.t ∧ ready (runAt W g K o H).2) (s' : Sent W g K o' H' ∨ isBatch o.t ∧ ready (runAt W g K o' H').2) :
    scriptOf (runAt W g K o' H').2 = scriptOf (runAt W g K o H).2 := by
  by_cases b : isBatch o.t
  swap
  · rw [run_key b, run_key (e₀ ▸ b)]
    exact (key_script b ok mem e₀ mem' e ((sent_key b).1 (s.resolve_right fun u => b u.1)) ((sent_key (e₀ ▸ b)).1 (s'.resolve_right fun u => b u.1))).1
  have one {o : Origin G} {H : Path G} (b : isBatch o.t) (ok : o.t.Ok) (mem : o.x.i ∈ everyone o.t) :
      (Sent W g K o H → H.length < lockAt o.t + 2 ∧ scriptOf (runAt W g K o H).2 = some (OnBytes.Core.script o.t (H.map (·.1)))) ∧
      (ready (runAt W g K o H).2 → lockAt o.t + 2 ≤ H.length ∧
        scriptOf (runAt W g K o H).2 = some (OnBytes.Core.script o.t ((H.map (·.1)).drop (H.length - (lockAt o.t + 2))))) := by
    have ad := admits b ok mem
    rw [sent_batch b, run_batch b, ← flat_fst, ← flat_length]
    refine ⟨fun s => ⟨s.short ad, ?_⟩, fun s => ?_⟩
    · rcases s.cases ad with ⟨len, p, a, s, k, ba, tr, -⟩ | ⟨-, -, -, c, s, k, p, tr, -⟩
      · simp only [scriptOf, p, ba, tr, OnBytes.Core.script, List.length_map, if_pos len]
      · simp only [scriptOf, p, tr]
    · obtain ⟨len, -, -, c, pool, p, tr, -⟩ := OnBytes.Core.ready_cases ad s
      exact ⟨len, by simp only [scriptOf, p, tr]⟩
  have len : H'.length = H.length := by simpa using congrArg List.length e
  have x := one (H := H) b ok mem
  have x' := one (H := H') (o := o') (e₀ ▸ b) (e₀ ▸ ok) (e₀ ▸ mem')
  rw [e₀, e, len] at x'
  rcases s with s | s <;> rcases s' with s' | s'
  · rw [(x.1 s).2, (x'.1 s').2]
  · have := (x.1 s).1; have := (x'.2 s'.2).1; omega
  · have := (x'.1 s').1; have := (x.2 s.2).1; omega
  · rw [(x.2 s.2).2, (x'.2 s'.2).2]
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
