import Ogive.Proof.Shared.EvalBase
/-! # The steps of a keeper at fixed tables -/
noncomputable section
namespace Ogive
open Classical Finset Function Common Common.Hop
variable {f : Form} {Γ : Setting} {X Y : Type} (g : Table f Γ) (A : Mat) (i : Γ.Party) (k : Keeper f Γ X Y) (pid : Hash) (S : Seats f Γ)

/-! ## No draws -/
theorem noDraw_stream (c : Fin f.groups) (x : Use Γ) : NoDraw (stream pid S c x) := noDraw_bind (noDraw_F _) fun _ => noDraw_H _
theorem noDraw_nonce (toss j) (c : Fin f.groups) : NoDraw (nonce A pid S toss j c) := noDraw_map _ (noDraw_stream _ _ _ _)
theorem noDraw_drawn (toss j) (c : Fin f.groups) : NoDraw (drawn A pid S toss j c).run := by
  refine noDraw_optionBind (noDraw_nonce _ _ _ _ _ _) fun _ => ?_
  dsimp only; split_ifs
  exacts [noDraw_optionBind (noDraw_discard (noDraw_mk (noDraw_stream _ _ _ _))) fun _ => trivial, trivial]
theorem noDraw_sdOf (a K : ℕ) : NoDraw (sdOf i pid a K : Code f Γ _) := noDraw_bind (noDraw_H _) fun _ => noDraw_F _
theorem noDraw_commit (a K : ℕ) : NoDraw (commit A i k pid a K) :=
  noDraw_elim trivial fun _ => noDraw_bind (noDraw_sdOf _ _ _ _) fun _ => noDraw_bind (noDraw_H _) fun _ => noDraw_elim trivial fun _ =>
    noDraw_bind (noDraw_optionEach fun _ => noDraw_optionEach fun _ => noDraw_optionIte (noDraw_drawn _ _ _ _ _ _) trivial) fun _ => trivial
theorem noDraw_open (a K : ℕ) (cm sum) : NoDraw («open» i k pid a K cm sum) :=
  noDraw_orElse <| noDraw_optionBind trivial fun _ => noDraw_optionBind (noDraw_up (noDraw_sdOf _ _ _ _)) fun _ =>
    noDraw_optionBind (noDraw_up (noDraw_H _)) fun _ => noDraw_optionBind trivial fun _ => noDraw_optionBind (noDraw_up (noDraw_H _)) fun _ =>
    noDraw_optionBind (noDraw_up (noDraw_each fun _ => noDraw_ite (noDraw_F _) trivial)) fun _ =>
    noDraw_optionBind (noDraw_up (noDraw_each fun _ => noDraw_ite (noDraw_F _) trivial)) fun _ => trivial
theorem noDraw_takeBlock (a K : ℕ) (sd) : NoDraw (takeBlock k pid a K sd) := by
  refine noDraw_orElse <| noDraw_optionBind trivial fun _ => ?_
  split
  · exact noDraw_optionBind trivial fun _ => noDraw_optionBind (noDraw_optionEach fun _ => noDraw_optionBind (noDraw_up (noDraw_H _)) fun _ =>
      noDraw_optionBind trivial fun _ => trivial) fun _ => trivial
  · trivial
theorem noDraw_list (pk r ready start) : NoDraw (list pk k r ready start).run :=
  noDraw_optionBind trivial fun _ => noDraw_optionBind trivial fun _ => noDraw_optionBind trivial fun _ => noDraw_optionBind trivial fun _ =>
    noDraw_optionBind (noDraw_up (noDraw_digest noDraw_fips _ _)) fun _ => noDraw_optionBind (noDraw_up (noDraw_H _)) fun _ =>
    noDraw_optionBind trivial fun _ => trivial
theorem noDraw_halfOf (d₁) (c : Fin f.groups) (l) : NoDraw (halfOf pid S d₁ c l) := noDraw_stream _ _ _ _
theorem noDraw_halves (d₁) (c : Fin f.groups) : NoDraw (halves pid S d₁ c) := noDraw_map _ (noDraw_each fun _ => noDraw_ite (noDraw_halfOf _ _ _ _ _) trivial)
theorem noDraw_pick (t d₁) (l : Listed Y) (coin : Fin f.groups → Key) (n) : NoDraw (pick (Γ := Γ) A t d₁ l coin n).run :=
  noDraw_optionBind trivial fun _ => noDraw_optionBind (noDraw_H _) fun _ => noDraw_optionBind (noDraw_steer noDraw_fips _ _ _ _ _ _ _) fun _ => trivial
theorem noDraw_picks (t d₁) (l : Listed Y) (coin : Fin f.groups → Key) (start n) : NoDraw (picks (Γ := Γ) A t d₁ l coin start n) :=
  noDraw_map _ (noDraw_mapM fun _ => noDraw_map _ (noDraw_pick _ _ _ _ _ _))
theorem noDraw_wins (new : Goal f Γ) (pk log o) : NoDraw (wins new pk log o) := noDraw_map _ (noDraw_accepts noDraw_fips _ _ _ _)

/-! ## Streams and nonces -/
theorem eval_stream (c : Fin f.groups) (x : Use Γ) :
    eval g (stream pid S c x) = g (.inr (.inl (.stream (g (.inr (.inr (.pool (S.group c) pid)))) pid (S.group c) x))) := eval_bind g _ _
theorem eval_nonce (toss j) (c : Fin f.groups) : eval g (nonce A pid S toss j c) = Γ.D.nonce A (eval g (stream pid S c (.nonce toss j))) := eval_map g _ _
theorem eval_drawn (toss j) (c : Fin f.groups) : eval g (drawn A pid S toss j c).run = (eval g (nonce A pid S toss j c)).bind fun y =>
    if f = .three ∧ (eval g (stream pid S c (.noise toss j)) : Option Γ.D.Noise) = none then none else some (Γ.ρ.value (image A y)) := by
  simp only [drawn, eval_optionBind, eval_mk]
  congr 1; funext y
  by_cases h : f = .three
  · simp only [h, if_true, eval_optionBind, eval_discard, eval_mk, eval_optionPure, true_and]
    subst h
    cases (eval g (stream pid S c (.noise toss j)) : Option Γ.D.Noise) <;> simp
  · simp only [h, if_false, eval_optionBind, eval_optionPure, false_and, Option.bind_some]
theorem eval_sdOf (a K : ℕ) : eval g (sdOf i pid a K) = g (.inr (.inr (.tag i (g (.inr (.inl (.token pid a K i))))))) := eval_bind g _ _
theorem eval_halfOf (d₁) (c : Fin f.groups) (l) : eval g (halfOf pid S d₁ c l) = eval g (stream pid S c (.half d₁ (S l))) := rfl
theorem eval_halves (d₁) (c : Fin f.groups) : eval g (halves pid S d₁ c) = ∑ l, if f.Holds l c then eval g (halfOf pid S d₁ c l) else 0 := by
  simp only [halves, eval_map, eval_each, eval_ite, eval_pure]

/-! ## Blocks -/
/-- The digest and the pads that the party i reads for a block. -/
def ownCell (a K : ℕ) : Hash × Pads Γ := g (.inr (.inl (.commit pid a K i (eval g (sdOf i pid a K)))))
/-- The values of the nonces of the own groups for a block, or none if a draw fails. -/
def ownValues (P : Pool f Γ X) (a K : ℕ) : Option (Fin 64 → Fin f.groups → Γ.ρ.Value) :=
  whole fun t => whole fun c => if t.val < K ∧ f.Holds P.p c then eval g (drawn A pid P.S P.toss (a + t) c).run else some 0
/-- (B0). -/
def Pool.Room (P : Pool f Γ X) (a K : ℕ) : Prop := 1 ≤ K ∧ K ≤ 64 ∧ P.next ≤ a ∧ a + K ≤ P.J
theorem eval_commit {P : Pool f Γ X} {a K : ℕ} (hP : k.pools pid = some P) (h : P.Room a K) : eval g (commit A i k pid a K) =
    (padsOf K (ownCell g i pid a K).2).elim (none, k.setPool pid { P with next := a + K }) fun pad =>
      (ownValues g A pid P a K).elim (none, (k.setPool pid { P with next := a + K }).drop pid) fun v =>
        (some ((ownCell g i pid a K).1, below K fun t => Γ.ρ.part f (v t) P.p + pad t),
          (k.setPool pid { P with next := a + K }).setBlock (pid, a) (some (.committed K))) := by
  rw [commit, hP, Option.filter_some, if_pos (by rw [decide_eq_true_eq]; exact h)]
  simp only [Option.elim_some, eval_elim, eval_bind, eval_pure, eval_H, eval_optionEach, eval_optionIte, eval_optionPure]; rfl
theorem eval_commit_none {a K : ℕ} (h : ∀ P, k.pools pid = some P → ¬ P.Room a K) : eval g (commit A i k pid a K) = (none, k) := by
  rw [commit]
  rcases e : k.pools pid with _ | P
  · rfl
  · rw [Option.filter_some, if_neg (by rw [decide_eq_true_eq]; exact h P e)]; rfl
/-- The content of a block, and the gate of the giver l for the other holder m. -/
def contentOf (a K : ℕ) (cm : Fin f.places → Hash) (sum : Fin 64 → Γ.ρ.Wrap) : Hash := g (.inr (.inl (.content pid S a K cm sum)))
def gateOf (l m : Γ.Party) (ct : Hash) : Salt := g (.inr (.inr (.gate l m ct)))
/-- (B1). -/
def Opens (P : Pool f Γ X) (a K : ℕ) (cm : Fin f.places → Hash) (sum : Fin 64 → Γ.ρ.Wrap) : Prop :=
  k.blocks (pid, a) = some (.committed K) ∧ sum = below K sum ∧ cm P.p = (ownCell g i pid a K).1
theorem eval_open {P : Pool f Γ X} {a K : ℕ} {cm sum} (hP : k.pools pid = some P) (h : Opens g i k pid P a K cm sum) :
    eval g («open» i k pid a K cm sum) = let ct := contentOf g pid P.S a K cm sum
      (some (eval g (sdOf i pid a K) + ∑ l, (if f.Partners P.p l then gateOf g (P.S l) i ct else 0),
        fun l => if f.Partners P.p l then gateOf g i (P.S l) ct else 0), k.setBlock (pid, a) (some (.opened K cm sum ct))) := by
  simp only [«open», eval_orElse, eval_optionBind, eval_need, eval_up, eval_test, Option.bind_some, eval_H, eval_each, eval_ite, eval_F, eval_pure,
    eval_optionPure, hP]
  rw [if_pos (by exact h)]; rfl
theorem eval_open_none {a K : ℕ} {cm sum} (h : ∀ P, k.pools pid = some P → ¬ Opens g i k pid P a K cm sum) :
    eval g («open» i k pid a K cm sum) = (none, k.setBlock (pid, a) none) := by
  simp only [«open», eval_orElse, eval_optionBind, eval_need, eval_up, eval_test, Option.bind_some, eval_H]
  rcases e : k.pools pid with _ | P
  · rfl
  · simp only [Option.bind_some]; rw [if_neg (by exact h P e)]; rfl
/-- The pads that a Take reads from the strings sd, or none if a test fails. -/
def takenPads (a K : ℕ) (cm : Fin f.places → Hash) (sd : Fin f.places → Salt) : Option (Fin f.places → Fin 64 → Γ.ρ.Half) :=
  whole fun l => let x : Hash × Pads Γ := g (.inr (.inl (.commit pid a K (S l) (sd l)))); if x.1 = cm l then padsOf K x.2 else none
/-- The attempts that a Take frees. -/
def blockOf (toss : Hash) (a K : ℕ) (sum : Fin 64 → Γ.ρ.Wrap) (ct : Hash) (pad : Fin f.places → Fin 64 → Γ.ρ.Half) : List Attempt :=
  ((List.finRange 64).filter (·.val < K)).map fun t : Fin 64 => ⟨pid, a + t, toss, Γ.ρ.opened (sum t - f.add fun l => pad l t), ct⟩
theorem eval_takeBlock {P : Pool f Γ X} {a K : ℕ} {cm sum ct} (sd) (hP : k.pools pid = some P) (hb : k.blocks (pid, a) = some (.opened K cm sum ct)) :
    eval g (takeBlock k pid a K sd) = (takenPads g pid P.S a K cm sd).elim (none, k.setBlock (pid, a) none) fun pad =>
      (some (), (k.setBlock (pid, a) none).release (blockOf pid P.toss a K sum ct pad)) := by
  simp only [takeBlock, eval_orElse, eval_optionBind, eval_need, hP, hb, Option.bind_some, eval_test, if_true, eval_optionEach, eval_up, eval_H,
    eval_optionPure]
  rcases e : takenPads g pid P.S a K cm sd with _ | pad
  · obtain ⟨l, e⟩ := whole_eq_none.1 e
    rw [show whole _ = none from whole_eq_none.2 ⟨l, ?_⟩]
    · rfl
    · dsimp only at e ⊢; split_ifs at e ⊢ <;> first | exact e | rfl
  · rw [show whole _ = some pad from whole_eq_some.2 fun l => ?_]
    · rfl
    · have e := whole_eq_some.1 e l
      dsimp only at e ⊢; split_ifs at e ⊢; exact e
theorem eval_takeBlock_none {a K : ℕ} (sd) (h : k.pools pid = none ∨ ∀ cm sum ct, k.blocks (pid, a) ≠ some (.opened K cm sum ct)) :
    eval g (takeBlock k pid a K sd) = (none, k.setBlock (pid, a) none) := by
  simp only [takeBlock, eval_orElse, eval_optionBind, eval_need]
  rcases e : k.pools pid with _ | P
  · rfl
  simp only [Option.bind_some]
  split
  · rename_i K' cm sum ct e'
    have : K' ≠ K := fun m => (h.resolve_left (by simp [e])) cm sum ct (m ▸ e')
    simp only [eval_optionBind, eval_test, if_neg this]; rfl
  · rfl

/-! ## Lists -/
/-- The tests of (L1) and (L2) that read no hash. -/
def Admits (r : Ask f Γ) (ready : X → Prop) (P : Pool f Γ X) (l : List Attempt) : Prop :=
  k.pools r.pid = some P ∧ (1 ≤ r.places.length ∧ r.places.length ≤ 64 ∧ r.S = P.S ∧ r.approvers ⊆ univ.image P.S ∧ #r.approvers = Γ.T ∧
    f.Slots r.w ∧ ready P.more) ∧ r.places.mapM k.free = some l ∧ r.places.Nodup ∧ ∀ x ∈ r.places, ∃ P' ∈ k.pools x.1, P'.S = P.S
/-- The digest d₁ of a list. -/
def nameOf (pk : PK) (r : Ask f Γ) (l : List Attempt) : Hash :=
  g (.inr (.inl (.list r.pid r.S r.approvers r.w (eval g (digest fips pk r.msg)) (l.map fun x => (x.j, x.ct)))))
/-- The keeper after List. -/
def Keeper.listed (r : Ask f Γ) (d₁ : Hash) (mu : Bytes) (l : List Attempt) (y : Y) : Keeper f Γ X Y :=
  { k.setList d₁ (some ⟨r.pid, mu, l, y⟩) with free := fun x => if x ∈ r.places then none else k.free x }
theorem eval_list {pk r ready} {start : Hash → Y} {d₁ P k'} : eval g (list pk k r ready start).run = some (d₁, P, k') ↔
    ∃ l, Admits k r ready P l ∧ d₁ = nameOf g pk r l ∧ k.lists d₁ = none ∧ k' = k.listed r d₁ (eval g (digest fips pk r.msg)) l (start d₁) := by
  simp only [list, eval_optionBind, eval_need, eval_test, eval_up, eval_H, eval_optionPure, Option.bind_some, Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some, and_true, exists_const, Option.some.injEq, Prod.mk.injEq, Admits, nameOf, Keeper.listed]
  constructor
  · rintro ⟨P, h₁, h₂, l, h₃, h₄, h₅, rfl, rfl, rfl⟩
    exact ⟨l, ⟨h₁, h₂, h₃, h₄⟩, by rw [h₂.2.2.1], h₅, rfl⟩
  · rintro ⟨l, ⟨h₁, h₂, h₃, h₄⟩, rfl, h₅, rfl⟩
    rw [h₂.2.2.1] at h₅ ⊢
    exact ⟨P, h₁, ⟨h₂.1, h₂.2.1, rfl, h₂.2.2.2⟩, l, h₃, h₄, h₅, rfl, rfl, rfl⟩
theorem eval_pick (t d₁) (l : Listed Y) (coin : Fin f.groups → Key) (n) : eval g (pick A t d₁ l coin n).run =
    l.places[n]?.bind fun x => (g (.inr (.inl (.shift coin d₁ n))) : Option (Vec 5 ℤ)).bind fun y =>
      (eval g (Γ.ρ.steer f fips A t l.mu x.w y)).map (x, ·) := by
  simp only [pick, eval_optionBind, eval_need, eval_mk, eval_H, eval_optionPure, Option.map_eq_bind]; rfl
theorem eval_picks (t d₁) (l : Listed Y) (coin : Fin f.groups → Key) (start n) : eval g (picks A t d₁ l coin start n) =
    (List.range' start n).filterMap fun m => (eval g (pick A t d₁ l coin m).run).map (m, ·) := by
  simp only [picks, eval_map, eval_mapM, List.reduceOption, List.filterMap_map]; rfl
theorem eval_wins (new : Goal f Γ) (pk log) (o : Forgery) :
    eval g (wins new pk log o) = decide (eval g (accepts fips 55 pk o.1 o.2) ∧ new log o.1) := eval_map g _ _
end Ogive
