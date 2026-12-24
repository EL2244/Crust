import Ogive.Proof.Adaptive.Twin
/-! # The keeper of one party in two settings, and the shared steps -/
noncomputable section
namespace Ogive.Adaptive
open Classical Finset Function Common Common.Hop
variable {f : Form} {Γ : Setting} {j : Γ.Party} {X X' Y Y' : Type}

def blockTo (j : Γ.Party) : Block f Γ → Block f (Γ.beside j) | .committed K => .committed K | .opened K cm sum ct => .opened K cm sum ct
def poolTo (j : Γ.Party) (P : Pool f Γ X) (x : X') : Pool f (Γ.beside j) X' := ⟨P.S, P.p, P.toss, P.J, P.next, x⟩
variable (RX : Hash → Seats f Γ → X → X' → Prop) (RY : Y → Y' → Prop)
/-- The pools are equal but for what the form adds, and the party u of Γ sits at its place. -/
def PoolRel (pid : Hash) (P : Pool f Γ X) (P' : Pool f (Γ.beside j) X') : Prop :=
  P' = poolTo j P P'.more ∧ P.S P.p = Γ.u ∧ Seated f P.S ∧ RX pid P.S P.more P'.more
def ListRel (l : Listed Y) (l' : Listed Y') : Prop := l' = ⟨l.pid, l.mu, l.places, l'.more⟩ ∧ RY l.more l'.more
structure Sim (k : Keeper f Γ X Y) (k' : Keeper f (Γ.beside j) X' Y') : Prop where
  seen : k'.seen = k.seen
  pools : ∀ pid, Option.Rel (PoolRel RX pid) (k.pools pid) (k'.pools pid)
  blocks : ∀ x, k'.blocks x = (k.blocks x).map (blockTo j)
  free : k'.free = k.free
  lists : ∀ d, Option.Rel (ListRel RY) (k.lists d) (k'.lists d)
variable {RX RY} {k : Keeper f Γ X Y} {k' : Keeper f (Γ.beside j) X' Y'}
theorem sim_empty : Sim (j := j) RX RY .empty .empty := ⟨rfl, fun _ => .none, fun _ => rfl, rfl, fun _ => .none⟩
theorem rel_update {ι α β : Type} [DecidableEq ι] {R : ι → α → β → Prop} {a : ι → α} {b : ι → β} (h : ∀ i, R i (a i) (b i)) (i : ι) {x y} (e : R i x y) (m : ι) :
    R m (update a i x m) (update b i y m) := by
  by_cases c : m = i
  · subst c; rwa [update_self, update_self]
  · rw [update_of_ne c, update_of_ne c]; exact h m
namespace Sim
variable (h : Sim RX RY k k')
include h
theorem setPool {pid P P'} (e : PoolRel RX pid P P') : Sim RX RY (k.setPool pid P) (k'.setPool pid P') := by
  constructor <;> dsimp only [Keeper.setPool]
  exacts [h.seen, rel_update (R := fun pid => Option.Rel (PoolRel RX pid)) h.pools pid (.some e), h.blocks, h.free, h.lists]
theorem setBlock (x b) : Sim RX RY (k.setBlock x b) (k'.setBlock x (b.map (blockTo j))) := by
  constructor <;> dsimp only [Keeper.setBlock]
  exacts [h.seen, h.pools, rel_update (R := fun _ a b => b = Option.map (blockTo j) a) h.blocks x rfl, h.free, h.lists]
theorem setList (d) {l l'} (e : Option.Rel (ListRel RY) l l') : Sim RX RY (k.setList d l) (k'.setList d l') := by
  constructor <;> dsimp only [Keeper.setList]
  exacts [h.seen, h.pools, h.blocks, h.free, rel_update (R := fun _ => Option.Rel (ListRel RY)) h.lists d e]
theorem close (d) : Sim RX RY (k.setList d none) (k'.setList d none) := h.setList d .none
theorem release (l) : Sim RX RY (k.release l) (k'.release l) := by
  constructor <;> dsimp only [Keeper.release]
  exacts [h.seen, h.pools, h.blocks, by rw [h.free], h.lists]
theorem drop (pid) : Sim RX RY (k.drop pid) (k'.drop pid) := by
  constructor <;> dsimp only [Keeper.drop]
  exacts [h.seen, rel_update (R := fun pid => Option.Rel (PoolRel RX pid)) h.pools pid .none, fun x => by rw [h.blocks]; split_ifs <;> rfl, by rw [h.free],
    fun d => rel_filter (h.lists d) fun l l' e => by rw [e.1]]
theorem keep {pid P P'} (e : PoolRel RX pid P P') : Sim RX RY (k.keep pid P) (k'.keep pid P') := by
  unfold Keeper.keep; rw [h.seen]
  split_ifs
  · exact h
  · constructor <;> dsimp only
    exacts [rel_update (R := fun pid => Option.Rel (PoolRel RX pid)) h.pools pid (.some e), h.blocks, h.free, h.lists]
theorem block_iff (x) (b : Block f Γ) : k.blocks x = some b ↔ k'.blocks x = some (blockTo j b) := by
  rw [h.blocks]
  rcases k.blocks x with _ | b'
  · simp
  · cases b <;> cases b' <;> simp [blockTo]
theorem list_none (d) : k.lists d = none ↔ k'.lists d = none := by
  have := h.lists d
  generalize k.lists d = a, k'.lists d = b at this
  cases this <;> simp
theorem pool_set (pid) (S : Seats f Γ) : (∃ P ∈ k.pools pid, P.S = S) ↔ ∃ P ∈ k'.pools pid, P.S = S := by
  have := h.pools pid
  generalize k.pools pid = a, k'.pools pid = b at this
  cases this with
  | some e => simp only [Option.mem_def, Option.some.injEq, exists_eq_left']; rw [e.1]; rfl
  | none => simp
end Sim
theorem PoolRel.next {pid} {P : Pool f Γ X} {x : X'} (e : PoolRel (j := j) RX pid P (poolTo j P x)) (n : ℕ) :
    PoolRel RX pid { P with next := n } { poolTo j P x with next := n } := ⟨rfl, e.2⟩
theorem PoolRel.own {pid} {P : Pool f Γ X} {P'} (e : PoolRel (j := j) RX pid P P') {c : Fin f.groups} (h : f.Holds P.p c) : Γ.u ∈ P.S.group c :=
  e.2.1 ▸ mem_group h
theorem PoolRel.cases {pid} {P : Pool f Γ X} {P'} (e : PoolRel (j := j) RX pid P P') : ∃ x, P' = poolTo j P x := ⟨_, e.1⟩
theorem ListRel.cases {l : Listed Y} {l' : Listed Y'} (e : ListRel RY l l') : ∃ y, l' = ⟨l.pid, l.mu, l.places, y⟩ ∧ RY l.more y := ⟨_, e.1, e.2⟩

variable {g : Table f Γ} {g' : Table f (Γ.beside j)} (a : Agree j g g') (A : Mat) (pid : Hash) {S : Seats f Γ} {c : Fin f.groups}
include a
theorem tw_nonce (own : Γ.u ∈ S.group c) (toss n) : Tw g g' (nonce A pid S toss n c) (nonce (Γ := Γ.beside j) A pid S toss n c) Eq :=
  Tw.onto (a.onStream pid S c own (.nonce toss n)) fun _ => rfl
theorem tw_drawn (own : Γ.u ∈ S.group c) (toss n) : TwO g g' (drawn A pid S toss n c) (drawn (Γ := Γ.beside j) A pid S toss n c) Eq :=
  TwO.next (TwO.mk (tw_nonce a A pid own toss n)) fun _ => TwO.ite Iff.rfl
    (fun _ => TwO.next (TwO.discard (TwO.mk (a.onStream pid S c own (.noise toss n)))) fun _ => TwO.pure rfl) fun _ => TwO.pure rfl
theorem tw_sdOf (b K) : Tw g g' (sdOf Γ.u pid b K) (sdOf (Γ := Γ.beside j) Γ.u pid b K) Eq :=
  Tw.next (a.onH (.token pid b K Γ.u)) fun l => a.onF (.tag Γ.u l) rfl
theorem tw_halfOf (own : Γ.u ∈ S.group c) (d₁ l) : Tw g g' (halfOf pid S d₁ c l) (halfOf (Γ := Γ.beside j) pid S d₁ c l) Eq :=
  a.onStream pid S c own (.half d₁ (S l))
theorem tw_halves (own : Γ.u ∈ S.group c) (d₁) : Tw g g' (halves pid S d₁ c) (halves (Γ := Γ.beside j) pid S d₁ c) Eq :=
  Tw.onto (Tw.each fun l => Tw.ite Iff.rfl (fun _ => tw_halfOf a pid own d₁ l) fun _ => Tw.pure rfl) fun _ => rfl
theorem tw_picks (t d₁) (l : Listed Y) (y : Y') (coin start n) :
    Tw g g' (picks A t d₁ l coin start n) (picks (Γ := Γ.beside j) A t d₁ (⟨l.pid, l.mu, l.places, y⟩ : Listed Y') coin start n) Eq :=
  Tw.onto (Tw.mapM fun m => Tw.onto (Tw.run (TwO.next (TwO.need (rel_eq.2 rfl)) fun _ => TwO.next (TwO.mk (a.onH (.shift coin d₁ m))) fun _ =>
    TwO.next (TwO.mk (Tw.steer a.onFips ..)) fun _ => TwO.pure rfl)) fun _ => rfl) fun _ => rfl
variable (h : Sim RX RY k k')
include h
theorem tw_commit (b K) : Tw g g' (commit A Γ.u k pid b K) (commit (Γ := Γ.beside j) A Γ.u k' pid b K) fun r r' => r.1 = r'.1 ∧ Sim RX RY r.2 r'.2 := by
  refine Tw.elim (rel_filter (h.pools pid) fun P P' e => by rw [e.1]; rfl) (Tw.pure ⟨rfl, h⟩) fun P P' e => ?_
  obtain ⟨x, rfl⟩ := e.cases
  have h₁ := h.setPool (e.next (b + K))
  refine Tw.next (tw_sdOf a pid b K) fun sd => Tw.next (a.onH (.commit pid b K Γ.u sd)) fun y => Tw.elim' _ (Tw.pure ⟨rfl, h₁⟩) fun pad _ =>
    Tw.next (Tw.run (TwO.each fun t => TwO.each fun c => TwO.ite Iff.rfl (fun m => tw_drawn a A pid (e.own m.2) _ _) fun _ => TwO.pure rfl)) fun v => Tw.pure ?_
  cases v
  exacts [⟨rfl, h₁.drop pid⟩, ⟨rfl, h₁.setBlock _ (some (.committed K))⟩]
theorem tw_open (b K cm sum) :
    Tw g g' («open» Γ.u k pid b K cm sum) («open» (Γ := Γ.beside j) Γ.u k' pid b K cm sum) fun r r' => r.1 = r'.1 ∧ Sim RX RY r.2 r'.2 := by
  refine Tw.orElse (h.setBlock _ none) (TwO.bind (TwO.need (h.pools pid)) fun P P' e => ?_)
  obtain ⟨x, rfl⟩ := e.cases
  exact TwO.next (TwO.up (tw_sdOf a pid b K)) fun sd => TwO.next (TwO.up (a.onH (.commit pid b K Γ.u sd))) fun y =>
    TwO.test (and_congr (h.block_iff _ (.committed K)) Iff.rfl) fun _ => TwO.next (TwO.up (a.onH (.content pid P.S b K cm sum))) fun ct =>
    TwO.next (TwO.up (Tw.each fun l => Tw.ite Iff.rfl (fun _ => a.onF (.gate (P.S l) Γ.u ct) (.inr rfl)) fun _ => Tw.pure rfl)) fun _ =>
    TwO.next (TwO.up (Tw.each fun l => Tw.ite Iff.rfl (fun _ => a.onF (.gate Γ.u (P.S l) ct) (.inl rfl)) fun _ => Tw.pure rfl)) fun _ =>
    TwO.pure ⟨rfl, h.setBlock _ (some (.opened K cm sum ct))⟩
theorem tw_takeBlock (b K sd) : Tw g g' (takeBlock k pid b K sd) (takeBlock k' pid b K sd) fun r r' => r.1 = r'.1 ∧ Sim RX RY r.2 r'.2 := by
  refine Tw.orElse (h.setBlock _ none) (TwO.bind (TwO.need (h.pools pid)) fun P P' e => ?_)
  obtain ⟨x, rfl⟩ := e.cases
  rw [h.blocks]
  rcases k.blocks (pid, b) with _ | _ | ⟨K', cm, sum, ct⟩
  · exact TwO.fail
  · exact TwO.fail
  · exact TwO.test Iff.rfl fun _ => TwO.next (TwO.each fun l => TwO.next (TwO.up (a.onH (.commit pid b K (P.S l) (sd l)))) fun _ =>
      TwO.test Iff.rfl fun _ => TwO.need (rel_eq.2 rfl)) fun _ => TwO.pure ⟨rfl, (h.setBlock _ none).release _⟩
theorem tw_list (pk) (r : Ask f Γ) {ready : X → Prop} {ready' : X' → Prop} {start : Hash → Y} {start' : Hash → Y'}
    (hr : ∀ pid S x x', RX pid S x x' → (ready x ↔ ready' x')) (hs : ∀ d, RY (start d) (start' d)) :
    TwO g g' (list pk k r ready start) (list pk k' (r.recast j) ready' start') fun y y' => y.1 = y'.1 ∧ PoolRel RX r.pid y.2.1 y'.2.1 ∧ Sim RX RY y.2.2 y'.2.2 := by
  refine TwO.bind (TwO.need (h.pools r.pid)) fun P P' e => ?_
  obtain ⟨x, rfl⟩ := e.cases
  refine TwO.test (by rw [hr _ _ _ _ e.2.2.2]; rfl) fun _ => TwO.next (TwO.need (rel_eq.2 (by rw [h.free]; rfl))) fun l =>
    TwO.test (and_congr Iff.rfl (forall₂_congr fun y _ => h.pool_set y.1 P.S)) fun _ => TwO.next (TwO.up (Tw.digest a.onFips ..)) fun mu =>
    TwO.next (TwO.up (a.onH (.list r.pid P.S r.approvers r.w mu _))) fun d₁ => TwO.test (h.list_none d₁) fun _ => TwO.pure ⟨rfl, e, ?_⟩
  have := h.setList d₁ (l := some ⟨r.pid, mu, l, start d₁⟩) (l' := some ⟨r.pid, mu, l, start' d₁⟩) (.some ⟨rfl, hs d₁⟩)
  constructor <;> dsimp only
  exacts [this.seen, this.pools, this.blocks, by rw [h.free]; rfl, this.lists]
end Ogive.Adaptive
