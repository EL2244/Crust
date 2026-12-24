import Refine.MoulinHelped.Proof.Coordinator.Pure
open MoulinMajority MoulinHelped MoulinHelped.ByteBlame
/-! # The game's coordinator is its rounds in a row -/
noncomputable section
namespace Refine.Helped.Coordinator
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Refine.Helped (Tables)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α β : Type} (X : Tables)

theorem lookup_map {α β : Type} [DecidableEq α] (l : List α) (f : α → β) (a : α) :
    (l.map fun x => (x, f x)).lookup a = if a ∈ l then some (f a) else none := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases e : a = b
    · subst e; simp
    · rw [List.map_cons, List.lookup_cons, show (a == b) = false by simpa using e, ih]; simp [e]
theorem lookup_snd {β γ : Type} (l : List (ℕ × β)) (f : ℕ → β → γ) (c : ℕ) :
    (l.map fun y => (y.1, f y.1 y.2)).lookup c = (l.lookup c).map (f c) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨b, x⟩ := b
    by_cases e : c = b
    · subst e; simp
    · simp only [List.map_cons, List.lookup_cons, show (c == b) = false by simpa using e, ih]

theorem gives_cond {c : Prop} [Decidable c] {p q : ByteBlame.Coordinator G α} {a : α} (h : c → Gives X p a) (g : ¬ c → Gives X q a) :
    Gives X (if c then p else q) a := by split_ifs with e; exacts [h e, g e]
theorem unfolds_ending (l : Link G) (h : ByteBlame.RoundLog G) (c μ) : atTables X (h.discloseAndReplay l c μ) =
    atTables X (((fun y => identified X l h y.1) <$> ByteBlame.gather l {} false fun j => .abort (c j) : ByteBlame.Coordinator G _) μ) := by
  rw [map_eq_pure_bind]
  unfold ByteBlame.RoundLog.discloseAndReplay
  refine bind_congr' X _ (fun ⟨w, _⟩ => (?_ : Gives X _ (identified X l h w))) μ
  refine gives_cond X (fun e => (gives_pure _).of_eq (if_pos e).symm) fun e => ?_
  have thenp {α β : Type} {p : ByteBlame.Coordinator G α} {a} (hp : Gives X p a) (f : α → β) : Gives X (p >>= fun x => pure (f x)) (f a) :=
    hp.bind (gives_pure _)
  refine Gives.bind (gives_filterM (fun i => Gives.bind (gives_mapM (fun j => (gives_gAt _ _).map _) _)
    (thenp (gives_fails _ _ _ _) _)) _) ?_
  unfold identified
  simp only [(gives_fails _ _ _ _).val]
  refine gives_cond X (fun e' => (gives_pure _).of_eq ((if_neg e).trans (if_pos e')).symm) fun e' => ?_
  refine Gives.bind (gives_each _ fun i => gives_ite (fun _ => gives_own _ _ _ _ _) fun _ => gives_pure _) ((gives_pure _).of_eq ?_)
  refine Eq.symm ((if_neg e).trans ((if_neg e').trans ?_))
  congr 1
  refine List.filter_congr fun i hi => ?_
  have own (j) (hj : j ∈ l.task.parties) : heldBy X l h w j = if j ∈ l.task.parties then ownOf X l h j (seedsOf l w j) (keyOf l w j) else ⟨0, 0, 0⟩ := by
    rw [if_pos hj, heldBy, (gives_own _ _ _ _ _).val]
  have hi' : i ∈ l.task.parties := (mem_sort _).1 hi
  simp only [decide_eq_decide]
  rw [own i hi']
  refine and_congr Iff.rfl (forall₂_congr fun j hj => ?_)
  rw [own j hj]; rfl

/-- The coordinator's word in an early round, and the round on a given word. -/
def wordAt (key : KeyInfo) (l : Link G) (h : ByteBlame.RoundLog G) (r : Broadcast G) (z : Bytes) (m : Party G → ByteBlame.Parts G) : Bytes :=
  let t := l.task; let A := X.ora (.a key.rho)
  if l.n = 1 ∨ l.n = 2 then z else if l.n = (if t.slots = 0 then 3 else 6) then
      MoulinHelped.pack [(true, 1536 * t.attempts)] (if t.slots ≠ 0 then (typed t h).word t A else ofQ fun k =>
        nth (imageOf A (after (2816 * candidateOf t r (k / 1536)) ((typed t h).roundingSum t))) (k % 1536))
    else MoulinHelped.pack [(false, t.slots * Packed.openedIn t 11)] ((typed t h).clear t fun j => (m j).body t j)
def viewOn (l : Link G) (h : ByteBlame.RoundLog G) (m : Party G → ByteBlame.Parts G) (word : Bytes) : ByteBlame.View G :=
  ByteBlame.formReply l m word ((typed l.task h).gives l.task (l.n + 1) fun j => (m j).body l.task j)
def seedsTold (l : Link G) (m : Party G → ByteBlame.Parts G) (i : Party G) : List (ℕ × Bytes) := (l.audited.sort (· ≤ ·)).zip (m i).octets
def falseSeeds (l : Link G) (h : ByteBlame.RoundLog G) (m : Party G → ByteBlame.Parts G) : List (Party G) := (l.task.rounders.sort (· ≤ ·)).filter fun i =>
  (seedsTold l m i).any fun y => seedCom X l.task h i y.1 y.2 ≠ (h.octets 0 i).getD y.1 []
def Audited (l : Link G) (h : ByteBlame.RoundLog G) (r : Broadcast G) (m : Party G → ByteBlame.Parts G) : Prop := ((typed l.task h).audit l.task r fun i =>
  { toCoordinator := (m i).toCoordinator, seeds := fun c => if i ∈ l.task.rounders.sort (· ≤ ·) then ((seedsTold l m i).lookup c).map (ditherAt X l i c) else none }).2
def roundOn (l : Link G) (h : ByteBlame.RoundLog G) (r : Broadcast G) (m : Party G → ByteBlame.Parts G) (word : Bytes) : Early' G :=
  let v := viewOn l h m word; let y := tookAt X l v; let h' : ByteBlame.RoundLog G := h ++ [(l, m, v, y.2.1)]
  if l.n = 2 ∧ ¬ (typed l.task h).SquaresOk l.task (fun j => (m j).body l.task j) then .disclose l h'
  else if l.n = 3 ∧ falseSeeds X l h m ≠ [] then .found { blamed := falseSeeds X l h m }
  else if l.n = 3 ∧ ¬ Audited X l h r m then .disclose l h'
  else .reply v y.1 h' y.2.1 (X.gOf "audit" [y.1.sid, y.2.2.word])
theorem earlyRound_eq (key l h r z) (m : Party G → ByteBlame.Parts G) : earlyRound X key l h r z m = roundOn X l h r m (wordAt X key l h r z m) := by
  unfold earlyRound
  simp only [(gives_taking _ _).val, (gives_fails _ _ _ _).val, (gives_dithers _ _ _ _).val]
  rfl
/-- The game's steps after the word is fixed. -/
def afterWord (key : KeyInfo) (task : Bytes) (k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (l : Link G) (h : ByteBlame.RoundLog G) (r : Broadcast G)
    (c : Party G → ℕ) (m : Party G → ByteBlame.Parts G) (word : Bytes) : ByteBlame.Coordinator G (Finding G ⊕ PrepResult G × Link G × ByteBlame.RoundLog G × (Party G → ℕ)) := do
  let t := l.task; let n := l.n
  let v' := viewOn l h m word; let (l', r', _) ← taking l v'; let h' : ByteBlame.RoundLog G := h ++ [(l, m, v', r')]
  if n = 2 ∧ ¬ (typed t h).SquaresOk t (fun j => (m j).body t j) then return .inl (← h'.discloseAndReplay l c)
  if n = 3 then
    let R := t.rounders.sort (· ≤ ·)
    let names ← R.filterM fun i => h.fails l i (seedsTold l m i)
    if names ≠ [] then return .inl { blamed := names }
    let d ← R.mapM fun i => (i, ·) <$> (seedsTold l m i).mapM fun (c, x) => (c, ·) <$> dithers l i c x
    if ¬ ((typed t h).audit t r fun i => { toCoordinator := (m i).toCoordinator, seeds := fun c => ((d.lookup i).getD []).lookup c }).2 then
      return .inl (← h'.discloseAndReplay l c)
  ByteBlame.coordBeforeCommit key task (k r' r'.list) l' h' v' r' c
theorem afterWord_eq (key task k) (l : Link G) (h r c m word μ) : atTables X (afterWord key task k l h r c m word μ) =
    atTables X ((match roundOn X l h r m word with
    | .found y => pure (.inl y) | .disclose l h => .inl <$> h.discloseAndReplay l c
    | .reply v l h r _ => ByteBlame.coordBeforeCommit key task (k r r.list) l h v r c : ByteBlame.Coordinator G _) μ) := by
  unfold afterWord roundOn
  dsimp only
  rw [(gives_taking _ _).then]
  by_cases h1 : l.n = 2 ∧ ¬ (typed l.task h).SquaresOk l.task (fun j => (m j).body l.task j)
  · rw [if_pos h1, if_pos h1]; dsimp only; rw [map_eq_pure_bind]
  rw [if_neg h1, if_neg h1]
  by_cases h3 : l.n = 3
  swap
  · rw [if_neg h3, if_neg fun x => h3 x.1, if_neg fun x => h3 x.1]
  rw [if_pos h3, (gives_filterM (fun i => gives_fails l h i _) _).then]
  by_cases h4 : falseSeeds X l h m ≠ []
  · rw [if_pos (show l.n = 3 ∧ _ from ⟨h3, h4⟩)]; exact congrArg _ (congrFun (if_pos h4) _)
  rw [if_neg (show ¬ (l.n = 3 ∧ falseSeeds X l h m ≠ []) from fun x => h4 x.2)]
  refine (congrArg _ (congrFun (if_neg h4) _)).trans ?_
  rw [(gives_mapM (fun i => (gives_mapM (fun y : ℕ × Bytes => (gives_dithers l i y.1 y.2).map fun x => (y.1, x)) _).map fun x => (i, x)) _).then]
  have e (i c) : List.lookup c ((List.lookup i ((l.task.rounders.sort (· ≤ ·)).map fun i =>
      (i, (seedsTold l m i).map fun y => (y.1, ditherAt X l i y.1 y.2)))).getD []) =
      if i ∈ l.task.rounders.sort (· ≤ ·) then ((seedsTold l m i).lookup c).map (ditherAt X l i c) else none := by
    rw [lookup_map]; split_ifs
    exacts [lookup_snd _ _ _, rfl]
  simp only [e]
  by_cases h5 : Audited X l h r m
  · rw [if_neg (show ¬ (l.n = 3 ∧ ¬ Audited X l h r m) from fun x => x.2 h5)]; exact congrArg _ (congrFun (if_neg (not_not.2 h5)) _)
  · rw [if_pos (show l.n = 3 ∧ _ from ⟨h3, h5⟩)]; dsimp only; rw [map_eq_pure_bind]; exact congrArg _ (congrFun (if_pos h5) _)

theorem unfolds_early (key task s k) (l : Link G) (h v r c μ) : atTables X (ByteBlame.coordBeforeCommit key task (.send s k) l h v r c μ) = atTables X ((do
    let (w, at') ← ByteBlame.gather l v (l.n = 0) fun j => if l.n = 0 then .start j task else .reply (c j) v.common (v.own j)
    let c := if l.n = 0 then at' else c
    if (formal l w).Nonempty then return .inl (formal l w)
    let z ← if l.n = 1 ∨ l.n = 2 then ByteBlame.drawn 64 else pure []
    match earlyRound X key l h r z (cutAll l w) with
    | .found y => pure (.inl y) | .disclose l h => .inl <$> h.discloseAndReplay l c
    | .reply v l h r _ => ByteBlame.coordBeforeCommit key task (k r r.list) l h v r c : ByteBlame.Coordinator G _) μ) := by
  rw [ByteBlame.coordBeforeCommit]
  refine bind_congr' X _ (fun ⟨w, at'⟩ μ => ?_) μ
  show atTables X ((if (formal l w).Nonempty then _ else if l.n = 1 ∨ l.n = 2 then ByteBlame.drawn 64 >>= afterWord key task k l h r _ (cutAll l w)
    else if l.n = (if l.task.slots = 0 then 3 else 6) then _ >>= afterWord key task k l h r _ (cutAll l w)
    else _ >>= afterWord key task k l h r _ (cutAll l w) : ByteBlame.Coordinator G _) μ) = _
  simp only [earlyRound_eq, wordAt]
  split_ifs with e h1 h2 h3 h4
  all_goals first
    | rfl
    | exact bind_congr' X _ (fun z μ => afterWord_eq ..) μ
theorem unfolds_ask (S) (p : PostCommit G β) (l : Link G) (v x new opens c due s μ) :
    atTables X (ByteBlame.coordAfterCommit S p l v x new opens c due μ) = atTables X (ByteBlame.coordAfterCommit S (settled X l p s).1 l v x new opens c due μ) := by
  induction p generalizing s with
  | ask z k ih =>
    rw [ByteBlame.coordAfterCommit, (gives_oracles (drawless_serve _ _ z)).then, ← answer_eq, settled]
    exact ih _ _
  | _ => rfl
theorem ite_congr' (c : Prop) [Decidable c] {p q p' q' : ByteBlame.Coordinator G α} {μ} (h : atTables X (p μ) = atTables X (p' μ))
    (g : atTables X (q μ) = atTables X (q' μ)) : atTables X ((if c then p else q) μ) = atTables X ((if c then p' else q') μ) := by
  split_ifs; exacts [h, g]
theorem lateRound_eq (S) (s : Outgoing G OutputShares) (k : _ → _ → PostCommit G β) (l : Link G) (t : MoulinHelped.Task G) (et : t = l.task) (c due) (m : Party G → ByteBlame.Parts G) (μ) :
    atTables X ((do
    let points (j : Party G) := if s.spread ∨ s.echo = ∅ then (m j).toCoordinator else (m j).values fun f => some (f.entry t j)
    let names := t.partyList.filter fun j => ∃ d ∈ due, points j ≠ codeword t.f d (G.point j)
    if names ≠ [] then return .inl { blamed := names }
    let some f := if s.lists ∨ s.echo = ∅ then fit G.point t.parties t.f points else some 0 | return .inl { misfit := points }
    if s.echo = ∅ then return .inr (none, l, c)
    let v := ByteBlame.formReply l m []; let (l', r, _) ← taking l v
    ByteBlame.coordAfterCommit S (k r (if s.spread then fun j => codeword t.f (points j) (G.point l.party) else r.list))
      { l' with taken := (List.range l.live).countP fun n => (f 0 n).1 = 1 } v (fun j => .reply (c j) v.common (v.own j))
      false false c (if s.spread then f 0 else none) : ByteBlame.Coordinator G (Finding G ⊕ Option β × Link G × (Party G → ℕ))) μ) =
    atTables X ((match lateRound X l s due m with
    | .found y => pure (.inl y) | .opened _ => pure (.inr (none, l, c))
    | .reply v l r lst _ due => ByteBlame.coordAfterCommit S (k r lst) l v (fun j => .reply (c j) v.common (v.own j)) false false c due : ByteBlame.Coordinator G _) μ) := by
  subst et
  unfold lateRound
  simp only [(gives_taking _ _).val]
  generalize (if s.lists ∨ s.echo = ∅ then fit G.point l.task.parties l.task.f _ else some (0 : ℕ → Vals)) = o
  generalize List.filter _ l.task.partyList = names
  by_cases h1 : names ≠ []
  · rw [if_pos h1, if_pos h1]
  rw [if_neg h1, if_neg h1]
  cases o with
  | none => rfl
  | some f =>
    dsimp only
    by_cases h2 : s.echo = ∅
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2, (gives_taking _ _).then]
theorem unfolds_late (S s) (k : _ → _ → PostCommit G β) (l : Link G) (v x new opens c due μ) :
    atTables X (ByteBlame.coordAfterCommit S (.send s k) l v x new opens c due μ) = atTables X ((do
    let l := lively l s
    let (w, at') ← ByteBlame.gather l v opens x
    let c := if new then at' else c
    if (formal l w S).Nonempty then return .inl (formal l w S)
    match lateRound X l s due (cutAll l w) with
    | .found y => pure (.inl y) | .opened _ => pure (.inr (none, l, c))
    | .reply v l r lst _ due => ByteBlame.coordAfterCommit S (k r lst) l v (fun j => .reply (c j) v.common (v.own j)) false false c due : ByteBlame.Coordinator G _) μ) := by
  rw [ByteBlame.coordAfterCommit]
  have et : l.task = (lively l s).task := by unfold lively; split <;> rfl
  refine bind_congr' X _ (fun ⟨w, at'⟩ μ => ?_) μ
  exact ite_congr' X _ rfl (lateRound_eq X S s k (lively l s) l.task et _ due (cutAll (lively l s) w) μ)
theorem unfolds_briefAsk (S) (p : PostCommit G β) (l : Link G) (v x new c s μ) :
    atTables X (ByteBlame.fastSession S p l v x new c μ) = atTables X (ByteBlame.fastSession S (settled X l p s).1 l v x new c μ) := by
  induction p generalizing s with
  | ask z k ih =>
    rw [ByteBlame.fastSession, (gives_oracles (drawless_serve _ _ z)).then, ← answer_eq, settled]
    exact ih _ _
  | _ => rfl
theorem unfolds : Unfolds X G := ⟨unfolds_early X, unfolds_ending X, fun _ => unfolds_ask X, fun _ => unfolds_late X,
  fun _ _ _ _ _ _ _ _ _ _ _ => by rw [ByteBlame.coordAfterCommit.eq_def]; rfl,
  fun _ => unfolds_briefAsk X, fun _ _ _ _ _ _ _ _ _ _ => by rw [ByteBlame.fastSession]; rfl⟩
end Refine.Helped.Coordinator
