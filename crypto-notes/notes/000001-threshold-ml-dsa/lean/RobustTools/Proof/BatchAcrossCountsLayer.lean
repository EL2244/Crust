import RobustTools.Proof.BatchAcrossCountsTools
/-! The cost of each act of the layer, and of each call of the environment. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts residues lagrange)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen]
open SeedEngine.Proof.Game.ToIdeal SeedEngine.Proof.Game.Count
variable {E : Extra G} {X : G.Profile} {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {J : ℕ → σ → Prop}

section Front
variable {τ : Type} {hash : (z : G.Hash) → Prog Q R (Setting.Hash.Ans G z)} {hash' : E.Hash → Prog Q R G.Dg} {core : E.Core Q R τ}
  {strict : Prop} {Ok : τ → Prop} {b d go rep : ℕ}
variable (h J core Ok d go rep) in
/-- The costs of the acts of a core, the start aside. -/
structure Costs : Prop where
  fix : ∀ k k' x, Ok x → Tri h J (core.fix k k' x) 0 Ok
  draw : ∀ i x, Ok x → Tri h J (core.draw i x) d fun r => Ok r.2
  go : ∀ i n x, Ok x → Tri h J (core.go i n x) go fun r => Ok r.2
  reply : ∀ i n e x, Ok x → Tri h J (core.reply i n e x) rep fun r => Ok r.2
  entry : ∀ m i n c u x, Ok x → Tri h J (core.entry m i n c u x) 0 fun r => Ok r.2
  finish : ∀ i n x, Ok x → Tri h J (core.finish i n x) 0 Ok
  result : ∀ i n x, Tri h J (core.result i n x) 0 fun _ => True
  shows : ∀ m i n u x, Ok x → Tri h J (core.shows m i n u x) 0 fun r => Ok r.2

theorem tri_commits (k : Costs h J core Ok d go rep) (h' : ∀ z, Tri h J (hash' z) 0 fun _ => True) (m i n c u) {x : τ} (hx : Ok x) :
    Tri h J (commits' X hash' core m i n c u x) 0 fun r => Ok r.2.2 := by
  unfold commits'
  dsimp only
  split
  · exact (k.entry _ _ _ _ _ _ hx).first fun y hy => (Tri.free (fun z => h' (.inl z)) _).first fun _ _ => .pure hy
  · exact .pure hx

theorem tri_latches (h' : ∀ z, Tri h J (hash' z) 0 fun _ => True) (m : E.Mem) (a : E.locks.Act) :
    Tri h J (latches hash' strict m a) 0 fun _ => True := (Tri.free (fun z => h' (.inr z)) _).map fun _ _ => trivial

/-- The weight of a call of the environment, the start aside. -/
def weigh (b d go rep : ℕ) : E.Call → ℕ
  | .inl (.inl _) => b
  | .inr (.draw _) => d
  | .inr (.list ..) => go
  | .inr (.reply ..) => rep
  | _ => 0

theorem tri_front (up : ∀ k k' s, k ≤ k' → J k s → J k' s) (k : Costs h J core Ok d go rep)
    (h₀ : ∀ z, Tri h J (hash z) b fun _ => True) (h' : ∀ z, Tri h J (hash' z) 0 fun _ => True) (c : E.Call)
    (hc : ∀ i x p, c ≠ .inr (.start i x p)) (m : E.Mem) {x : τ} (hx : Ok x) :
    Tri h J (Extra.front X hash hash' core strict c (m, x)) (weigh b d go rep c) fun r => Ok r.2.2 := by
  have no {n : ℕ} {a : E.Answer} {m' : E.Mem} : Tri h J (pure (a, m', x) : Prog Q R (E.Answer × E.Mem × τ)) n fun r => Ok r.2.2 :=
    (Tri.pure (post := fun r : E.Answer × E.Mem × τ => Ok r.2.2) hx).mono up (Nat.zero_le _)
  have run {n : ℕ} {o : Option (Course G)} {f : Course G → Prog Q R (E.Answer × E.Mem × τ)}
      (hf : ∀ u, Tri h J (f u) n fun r => Ok r.2.2) : Tri h J (o.elim (pure (.refused, m, x)) f) n fun r => Ok r.2.2 := by
    cases o; exacts [no, hf _]
  rcases c with (z | z) | c
  · exact (h₀ z).map fun _ _ => hx
  · exact (h' z).map fun _ _ => hx
  cases c with
  | fix kn mk => exact (k.fix _ _ _ hx).map fun _ h => h
  | draw i => exact (k.draw _ _ hx).map fun _ h => h
  | start i y p => exact absurd rfl (hc i y p)
  | root i n ρ => exact run fun u => by split; exacts [no, no]
  | list i n l =>
    refine run fun u => ?_
    split
    · refine (Tri.free (fun z => h' (.inl z)) _).first fun r _ => ?_
      dsimp only
      split
      · exact no
      · split
        · exact no
        · split
          · refine Tri.mono up (Tri.map (tri_latches h' _ _) fun _ _ => ?_) (Nat.zero_le _)
            exact hx
          · exact (tri_latches h' _ _).first fun _ _ => (k.go _ _ _ hx).last fun _ hy => .pure hy
    · exact no
  | reply i n e =>
    refine run fun u => .ite (fun _ => .ite (fun _ => no) fun _ => (k.reply _ _ _ _ hx).last fun y hy => ?_) fun _ => no
    rcases y with ⟨_ | ⟨v, _ | y⟩, x'⟩
    · exact .pure hy
    · exact Tri.map (tri_commits k h' _ _ _ _ _ hy) fun _ h => h
    · exact .pure hy
  | ready i n pre =>
    refine run fun u => ?_
    split
    · refine (tri_latches h' _ _).first fun r _ => ?_
      split
      · exact (k.finish _ _ _ hx).map fun _ h => h
      · exact no
    · exact no
  | «open» i n =>
    refine run fun u => ?_
    split
    · exact (k.shows _ _ _ _ _ hx).map fun _ h => h
    · exact no
  | pads i n r => exact run fun u => by split; exacts [no, no]
  | entry i n => exact run fun u => by split; exacts [no, no]
  | result i n => exact (k.result _ _ _).map fun _ _ => hx
end Front

/-- The trees of the program lie within the bound on their depth. -/
def Deep (P : G.Program) : Prop := ∀ j ∈ P.dealers, P.layers j ≤ G.deep
def Looks (runs : G.H → ℕ → G.Mirror) : Prop := ∀ i n c, copied (runs i n) = some c → Deep c.req.prog
/-- All runs of the layer have such programs. -/
def Fair' (s : E.Sim) : Prop := (∀ i n L, s.runs i n = some L → Deep L.req.prog) ∧ Looks s.base.runs

theorem speaks_calls {L : G.Live} (hP : Deep L.req.prog) (t : G.Table) (j : G.H) :
    (speaks (E := E) X L t j).Calls (fun _ => true) (parts G.deep) ∧ Common.Leaves (fun o => o.2.req = L.req) (speaks (E := E) X L t j) := by
  unfold speaks Live.send
  dsimp only
  split
  · refine ⟨Prog.Calls.map ?_, Ends.map' (P := fun o => o.2.req = L.req) ?_ fun _ h => h⟩
    · split
      · next k =>
        refine calls_last (Prog.Calls.map ((calls_grow (k := 1) (fun z => .call_one z) _ _ (fun _ _ => Prog.Calls.pure _ _) _).mono ?_)) fun _ => trivial
        simpa using Count.parts_mono (hP j k.2)
      · trivial
    · split
      · exact Ends.seq _ fun _ => rfl
      · rfl
  · exact ⟨trivial, rfl⟩

theorem hears_calls {L : G.Live} (hP : Deep L.req.prog) (t : G.Table) (j : G.H) (e : G.Str) :
    (hears (E := E) X L t j e).Calls (fun _ => true) (stepCalls G) ∧ Common.Leaves (fun o => o.2.req = L.req) (hears (E := E) X L t j e) := by
  unfold hears
  refine ⟨(calls_advance (k := 1) (fun z => .call_one z) hP _ _ _ _).bind_le (b := parts G.deep) (fun o => ?_) (le_of_eq (by ring)),
    Ends.seq _ fun o => ?_⟩
  · cases o with
    | none => trivial
    | some v => exact (speaks_calls (L := { L with view := v }) hP t j).1.map
  · cases o with
    | none => rfl
    | some v => exact Ends.map' (speaks_calls (L := { L with view := v }) hP t j).2 fun _ h => h

theorem Fair'.put {s : E.Sim} (hs : Fair' s) (i n) {L : G.Live} (hL : Deep L.req.prog) :
    Fair' { s with runs := Setting.put s.runs i n (some L) } := ⟨fun j k L' e => by
  by_cases c : j = i ∧ k = n
  · obtain ⟨rfl, rfl⟩ := c
    rw [show ({ s with runs := Setting.put s.runs j k (some L) } : E.Sim).runs j k = some L from Plain.put_self ..] at e
    cases e; exact hL
  · exact hs.1 j k L' ((Plain.put_ne _ _ c).symm.trans e), hs.2⟩

section Layer
variable {up : (c : Plus G) → Prog Q R c.Ans} {b d : ℕ}
/-- The weight of a call of the wider engine, the start aside. -/
def weighP (b d : ℕ) : Plus G → ℕ
  | .hash _ => b
  | .draw _ => d
  | .enter .. => parts G.deep * b
  | .hear .. => stepCalls G * b
  | _ => 0
variable (mono : ∀ k k' s, k ≤ k' → J k s → J k' s)
  (hu : ∀ c, (∀ i x p, c ≠ .start i x p) → Tri h J (up c) (weighP b d c) fun _ => True) (hl : Tri h J (up .look) 0 Looks)
include hu hl in
theorem tri_fresh {s : Lay E} (hs : ∀ i n L, s.1.runs i n = some L → Deep L.req.prog) : Tri h J (fresh up s) 0 fun r => Fair' r.1 :=
  hl.first fun _ k => (hu .clash nofun).first fun _ _ => .pure ⟨hs, k⟩
include mono hu in
theorem tri_keep (i : G.H) {s : E.Sim} (hs : Fair' s) (o) {P : G.Program} (hP : Deep P) :
    Tri h J (keep up i s o P) (parts G.deep * b) Fair' := by
  rcases o with _ | ⟨v, _ | m⟩
  · exact (Tri.pure hs).mono mono (Nat.zero_le _)
  · exact (Tri.pure hs).mono mono (Nat.zero_le _)
  · refine Tri.map (P := fun _ => True) ?_ fun _ _ => hs
    split
    · next k =>
      rw [grow_pure (fun z => up (.hash z)) _ (fun k _ => m.part i k)]
      refine Tri.map ((Tri.via mono (fun z => hu (.hash z) nofun) (calls_grow (k := 1) (fun z => .call_one z) _ _ (fun _ _ => Prog.Calls.pure _ _) _)
        (Ends.triv _)).mono mono ?_) fun _ _ => trivial
      exact Nat.mul_le_mul_right _ (by simpa using Count.parts_mono (hP i k.2))
    · exact (Tri.pure trivial).mono mono (Nat.zero_le _)
include hu in
theorem tri_spoils {M} (y rid T) {s : E.Sim} (hs : Fair' s) : Tri h J (spoilsL X M up y rid T s) 0 Fair' := by
  unfold spoilsL
  dsimp only
  split
  · exact .pure hs
  · refine (hu (.spoil _ _) nofun).first fun o _ => ?_
    rcases o with _ | ⟨car, priv⟩
    · exact .pure hs
    · refine (Tri.sample _).first fun u _ => .pure ⟨fun j n L e => ?_, hs.2⟩
      dsimp only at e
      cases e₁ : s.runs j n with
      | some L' => rw [e₁] at e; cases e; exact hs.1 j n _ e₁
      | none =>
        rw [e₁] at e
        obtain ⟨c, hc, e⟩ := Option.bind_eq_some_iff.1 e
        split at e
        · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 e
          exact hs.2 j n c hc
        · cases e
include hu in
theorem tri_closes {M} (i u) {s : E.Sim} (hs : Fair' s) : Tri h J (closesL X M up i u s) 0 fun r => Fair' r.2 := by
  unfold closesL
  dsimp only
  split
  · exact .pure hs
  · refine (hu (.track _ _) nofun).first fun o _ => ?_
    rcases o with _ | T
    · exact .pure hs
    · refine (hu (.probe _ _ _) nofun).first fun ok _ => ?_
      split
      · exact .pure hs
      · refine Tri.map (P := Fair') (tri_spoils (M := M) hu _ _ _ ?_) fun _ h => h
        exact hs
include mono hu hl in
theorem costs_layer {M} : Costs h J (layer X M up) (fun s : Lay E => Fair' s.1) d (2 * parts G.deep * b) ((stepCalls G + parts G.deep) * b) := by
  have done {α : Type} {n : ℕ} (t : Prop) {p : Prog Q R (α × E.Sim)} (hp : Tri h J p n fun r => Fair' r.2) :
      Tri h J (p >>= fun r => (r.1, ·) <$> fresh up (r.2, t)) n fun r => Fair' r.2.1 :=
    hp.last fun r hr => (tri_fresh hu hl (s := (r.2, t)) hr.1).map fun _ h => h
  have zero {α : Type} {n : ℕ} {a : α} {s : E.Sim} (hs : Fair' s) : Tri h J (pure (a, s)) n fun r => Fair' r.2 :=
    (Tri.pure (post := fun r : α × E.Sim => Fair' r.2) hs).mono mono (Nat.zero_le _)
  refine ⟨fun k k' s hs => (hu (.fix k) nofun).first fun _ _ => tri_fresh hu hl hs.1,
    fun i s hs => done _ ((hu (.draw i) nofun).map fun _ _ => hs), fun i n s hs => done _ ?_, fun i n e s hs => done _ ?_,
    fun m i n c u s hs => ?_, fun i n s hs => Tri.map (done _ ?_) fun _ h => h, fun i n s => hu (.result i n) nofun,
    fun m i n u s hs => done _ ?_⟩
  · rcases e : s.1.runs i n with _ | L
    · rcases e' : s.1.base.runs i n with _ | c | c | _
      case joining =>
        refine .ite (fun _ => zero hs) fun _ => Tri.mono mono (Tri.bind (hu (.enter i n) nofun) fun o _ =>
          Tri.map (tri_keep mono hu i hs o (hs.2 i n c (by rw [e']; rfl))) fun _ h => h) (le_of_eq (by simp only [weighP]; ring))
      all_goals exact zero hs
    · have k := speaks_calls (E := E) (X := X) (hs.1 i n L e) (s.1.table L.req.prog L.view.rid) i
      refine Tri.mono mono (Tri.map (Tri.via mono (fun z => hu (.hash z) nofun) k.1 k.2) fun o ho => ?_) (Nat.mul_le_mul_right _ (by omega))
      exact hs.put i n (ho ▸ hs.1 i n L e)
  · rcases e₀ : s.1.runs i n with _ | L
    · rcases e' : s.1.base.runs i n with _ | c | c | _
      case live =>
        refine .ite (fun _ => zero hs) fun _ => Tri.mono mono (Tri.bind (hu (.hear i n e) nofun) fun o _ =>
          Tri.map (tri_keep mono hu i hs o (hs.2 i n c (by rw [e']; rfl))) fun _ h => h) (le_of_eq (by simp only [weighP]; ring))
      all_goals exact zero hs
    · have k := hears_calls (E := E) (X := X) (hs.1 i n L e₀) (s.1.table L.req.prog L.view.rid) i e
      refine Tri.mono mono (Tri.map (Tri.via mono (fun z => hu (.hash z) nofun) k.1 k.2) fun o ho => ?_) (Nat.mul_le_mul_right _ (by omega))
      exact hs.put i n (ho ▸ hs.1 i n L e₀)
  · refine Tri.first (done _ ?_) fun y hy => (Tri.sample _).first fun _ _ => .pure hy
    split
    · exact tri_closes hu _ _ hs
    · exact .pure hs
  · split
    · split
      · exact (hu (.finish i n) nofun).map fun _ _ => hs
      · exact .pure hs
    · exact .pure hs
  · refine (hu (.track _ _) nofun).first fun T _ => Tri.first (P := Fair') ?_ fun s' hs' => (Tri.sample _).first fun _ _ => .pure hs'
    cases T with
    | none => exact .pure hs
    | some T => exact tri_spoils (M := M) hu _ _ _ hs
end Layer

end RobustTools.Proof.Batch
