import SeedEngine.Proof.Game.MidSteps
/-! What a start does in the middle game and in the protocol. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {i : G.H} {x : G.Name} {priv : G.Priv} {y : G.Request} {rid : G.Dg}

namespace Start

/-- The addresses that the functionality holds for a party. -/
def addr (F : G.Func) (i : G.H) (g : G.Dg) (k : G.S) (o : G.Out k) : Option G.Address :=
  if F.holds i g then ((F.made g).bind (· k o)).bind (·.1) else none

/-- The record of the name, new or old. -/
def recordOf (F : G.Func) (x : G.Name) (y : G.Request) (rid : G.Dg) : G.Record := (F.records rid).getD ⟨x, y,
  fun k c => ((y.prog.reads k c).bind fun _ => ((F.made (y.source k c).1).bind (· k (y.source k c).2)).map (·.2)).getD 0,
  F.store.at none, fun _ => none, 0, 0, fun _ _ => none, fun _ _ => none, fun _ => none, False, none⟩

/-- The track of the name, new or old. -/
def trackOf (s : G.Sim) (y : G.Request) (rid : G.Dg) : G.Track := (s.tracks rid).getD
  ⟨fun l k c => (((y.prog.reads k c).map fun _ => s.made (y.source k c).1 k (y.source k c).2).map (·.1 l)).getD 0,
    fun k c => ((y.prog.reads k c).map fun _ => s.made (y.source k c).1 k (y.source k c).2).bind (·.2),
    fun _ => none, ⟨rid, []⟩, False, 0, 0, fun _ => none, none⟩

/-- The MACs that the simulator sends. -/
def macs (s : G.Sim) (i : G.H) (y : G.Request) (rid : G.Dg) (u : G.H → G.Mac) : G.H → G.Mac := fun v =>
  if v ∈ y.prog.targets ∧ v ≠ i then (if v ∈ G.corrupt then (s.table y.prog).join rid i v else u v) else 0

def newB (F : G.Func) (i : G.H) (x : G.Name) (priv : G.Priv) (y : G.Request) (rid : G.Dg) : G.Record :=
  { recordOf F x y rid with priv := update (recordOf F x y rid).priv i (some priv) }

def newT (s : G.Sim) (i : G.H) (y : G.Request) (rid : G.Dg) (a : G.H → G.Mac) : G.Track :=
  { trackOf s y rid with macs := update (trackOf s y rid).macs i (some a) }

def newF (F : G.Func) (i : G.H) (x : G.Name) (priv : G.Priv) (y : G.Request) (rid : G.Dg) : G.Func :=
  { Func.note { F with salt := update F.salt i none } rid (newB F i x priv y rid) with
    stand := put F.stand i (F.count i) (.joined rid) }

/-- The helper's state with a new state of the functionality after a call of an honest party. -/
def repin (M : G.Program → G.Matching) (V : Vault G) (F : G.Func) : Vault G :=
  { V with
    F := F
    pin := fun rid => (V.pin rid).or ((F.records rid).map fun B => (M B.req.prog).rest (F.streams B.req.prog rid))
    foul := V.foul ∨ ¬ True }

def newS (s : G.Sim) (i : G.H) (n : ℕ) (y : G.Request) (rid : G.Dg) (a : G.H → G.Mac) : G.Sim :=
  { s.note rid (newT s i y rid a) with runs := put s.runs i n (.joining ⟨y, ⟨rid, []⟩, 0, fun _ => none⟩) }

/-- The state after a start with the MACs `a`. -/
def after (M : G.Program → G.Matching) (m : Mid G) (i : G.H) (x : G.Name) (priv : G.Priv) (y : G.Request) (rid : G.Dg)
    (a : G.H → G.Mac) : Mid G :=
  (newS m.1 i (m.2.1.F.count i) y rid a, repin M m.2.1 (newF m.2.1.F i x priv y rid), m.2.2)

/-- The new run in the protocol. -/
def live (mem : G.Dg → (s : G.S) → G.Out s → Option (G.Held s)) (store : G.Store) (i : G.H) (priv : G.Priv) (y : G.Request)
    (rid : G.Dg) : G.Live :=
  ⟨y, priv, fun k c => ((y.prog.reads k c).bind fun _ => mem (y.source k c).1 k (y.source k c).2).bind (·.value),
    fun k c => (((y.prog.reads k c).bind fun _ => mem (y.source k c).1 k (y.source k c).2).map (·.point)).getD 0,
    store.at (some i), ⟨rid, []⟩, 0, fun _ => none⟩

def past (m : Mid G) (Γ : Ghost G) (i : G.H) (x : G.Name) (priv : G.Priv) (y : G.Request) (rid : G.Dg) : Past G :=
  ⟨x, live (Γ.mem i) m.2.1.F.store i priv y rid, 0, fun _ => none⟩

theorem inner_start (V : Vault G) (T : Tape G) : inner X M true (.inl (.inl (.start i x priv))) (V, T) =
    (lawWith (tape X) (lift (user X (.start i x priv) V.F)) T).map fun r => (r.1.1, repin M V r.1.2, r.2) := by
  simp only [inner, under, vault, vault₀, lawWith_map, PMF.map_comp]
  rfl

theorem mid_eq (m : Mid G) : mid X M true (.start i x priv) m =
    (lawWith (tape X) (lift (user X (.start i x priv) m.2.1.F)) m.2.2).bind fun r =>
      match r.1.1 with
      | none => .pure (none, m.1, repin M m.2.1 r.1.2, r.2)
      | some a => (lawWith (inner X M true) (plain (simulator X M (.started i a.2 x a.1) m.1)) (repin M m.2.1 r.1.2, r.2)).map
          fun o => (some (a.1, o.1.1), o.1.2, o.2) := by
  obtain ⟨s, V, T⟩ := m
  simp only [mid, under, front₀, front, via_bind, via_call]
  rw [lawWith_call_seq, inner_start, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  rcases h : r.1.1 with _ | ⟨rid, n⟩
  · simp [h, PMF.pure_map]
  · simp only [Function.comp, h, via_map, acts, via_via, via_call, lawWith_map, PMF.map_comp]
    rfl

theorem mid_none (hp : ∀ y, X.parse x = some y → ¬ y.Fits i (m.2.1.F.salt i) priv (addr m.2.1.F i) (m.2.1.F.stood i)) :
    mid X M true (.start i x priv) m = .pure (none, m.1, repin M m.2.1 m.2.1.F, m.2.2) := by
  rw [mid_eq]
  have : user X (.start i x priv) m.2.1.F = pure (none, m.2.1.F) := by
    simp only [user]
    split
    · rfl
    · rename_i y hy
      exact if_neg (hp y hy)
  rw [this]
  simp [lift, PMF.pure_bind]

theorem mid_some (hy : X.parse x = some y) (hf : y.Fits i (m.2.1.F.salt i) priv (addr m.2.1.F i) (m.2.1.F.stood i)) :
    mid X M true (.start i x priv) m = (tape X (.hash (.name x)) m.2.2).bind fun r =>
      if (recordOf m.2.1.F x y r.1).x = x ∧ (recordOf m.2.1.F x y r.1).priv i = none then
        (unif (G.H → G.Mac)).map fun u => (some (r.1, macs m.1 i y r.1 u),
          after M (m.1, m.2.1, r.2) i x priv y r.1 (macs m.1 i y r.1 u))
      else .pure (none, m.1, repin M m.2.1 { m.2.1.F with salt := update m.2.1.F.salt i none }, r.2) := by
  rw [mid_eq]
  have : user X (.start i x priv) m.2.1.F = (call (Hash.name x) : Prog G.Hash (Hash.Ans G) G.Dg) >>= fun rid =>
      pure (if (recordOf m.2.1.F x y rid).x = x ∧ (recordOf m.2.1.F x y rid).priv i = none then
        (some (rid, m.2.1.F.count i), newF m.2.1.F i x priv y rid)
        else (none, { m.2.1.F with salt := update m.2.1.F.salt i none })) := by
    simp only [user, hy]
    exact if_pos hf
  rw [this]
  simp only [lift, via_bind, via_call, via_pure]
  rw [lawWith_call_seq, PMF.bind_bind]
  refine congrArg _ (funext fun r => ?_)
  simp only [lawWith_pure, PMF.pure_bind]
  split_ifs with hc
  · simp only [simulator, hy, plain, via_bind, via_sample, via_pure, lawWith_sample_seq, lawWith_pure,
      PMF.map_bind, PMF.pure_map]
    rfl
  · rfl

theorem real_none {R : G.Real} {T : Tape G}
    (hp : ∀ y, X.parse x = some y → ¬ y.Fits i (R.salt i) priv (fun g k o => (R.memory i g k o).bind (·.address)) (R.stood i)) :
    realHost X (.start i x priv) (R, T) = .pure (none, R, T) := by
  have : engine X (.start i x priv) R = pure (none, R) := by
    simp only [engine]
    split
    · rfl
    · rename_i y hy
      exact if_neg (hp y hy)
  simp [realHost, under, engine₀, this, lift, PMF.pure_map]

theorem real_some {R : G.Real} {T : Tape G} (hy : X.parse x = some y)
    (hf : y.Fits i (R.salt i) priv (fun g k o => (R.memory i g k o).bind (·.address)) (R.stood i)) :
    realHost X (.start i x priv) (R, T) = (tape X (.hash (.name x)) T).map fun r =>
      (some (r.1, fun v => if v ∈ y.prog.targets ∧ v ≠ i then (R.table y.prog).join r.1 i v else 0),
        { R with
          salt := update R.salt i none
          runs := put R.runs i (R.count i) (.joining (live (R.memory i) R.store i priv y r.1)) }, r.2) := by
  have : engine X (.start i x priv) R = (call (Hash.name x) : Prog G.Hash (Hash.Ans G) G.Dg) >>= fun rid =>
      pure (some (rid, fun v => if v ∈ y.prog.targets ∧ v ≠ i then (R.table y.prog).join rid i v else 0),
        { R with
          salt := update R.salt i none
          runs := put R.runs i (R.count i) (.joining (live (R.memory i) R.store i priv y rid)) }) := by
    simp only [engine, hy]
    exact if_pos hf
  simp only [realHost, under, engine₀, this, lift, via_bind, via_call, via_pure]
  rw [lawWith_call_seq, PMF.map_bind]
  simp only [lawWith_pure, PMF.pure_map]
  rfl

end Start

end SeedEngine.Proof.Game
