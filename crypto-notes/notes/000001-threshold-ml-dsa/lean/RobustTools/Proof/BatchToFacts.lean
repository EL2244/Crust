import RobustTools.Proof.BatchToPlan
import RobustTools.Proof.WordsSpan
/-! What a sane state of the parties gives: one request and one run for each name, views that the table holds, and carried wires that
their values and the points of the chosen set fix. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting Points)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {s : G.Real × Tape G} {i j : G.H} {n n' : ℕ}
  {L L' : G.Live} {P : G.Program} {rid : G.Dg}

/-- The copies of the runs. -/
abbrev mirrors (s : G.Real) : G.H → ℕ → G.Mirror := fun j k => mirror (s.runs j k)
theorem copied_mirror {r : G.Run} {c : G.Copy} : c ∈ copied (mirror r) ↔ ∃ L, living r = some L ∧ c = copy L := by
  cases r <;> simp [mirror, copied, living, eq_comm]
/-- The track that the parties give. -/
def trackOf (s : G.Real) (P : G.Program) (rid : G.Dg) : G.Track :=
  thin rid (fun l k b => if (P.reads k b).isSome then carAt s P rid k b ((G.kind k).pts.x l) else 0)
    (P.open' fun k b => (P.reads k b).map fun _ => carOf s P rid k b)

theorem wipe_eq {a b : Tape G} (e : Swap.wipe a = Swap.wipe b) : a.bad = b.bad ∧ a.tab = b.tab :=
  ⟨(congrArg Tape.bad e :), (congrArg Tape.tab e :)⟩
theorem Sane.good (h : Sane X M s) : ¬ s.2.bad := by
  obtain ⟨m, Γ, u, k, -, e⟩ := h
  exact (wipe_eq e).1 ▸ k.base.good
theorem Sane.tidy (h : Sane X M s) : Tidy X s.2.tab := by
  obtain ⟨m, Γ, u, k, -, e⟩ := h
  exact (wipe_eq e).2 ▸ k.tidy

theorem hist_of_living {m : Mid G} {Γ : Ghost G} (e : living (realRun m Γ i n) = some L) : ∃ h, Γ.hist i n = some h ∧ h.L = L := by
  unfold realRun at e
  split at e
  · exact ⟨_, ‹_›, Option.some.inj e⟩
  · exact ⟨_, ‹_›, Option.some.inj e⟩
  · split at e <;> cases e
  · cases e

/-- A run has a parsed name, a view that the table holds, and an honest party among its targets. -/
theorem Sane.run (h : Sane X M s) (e : living (s.1.runs i n) = some L) : ∃ x, X.parse x = some L.req ∧
    s.2.tab (.name x) = some L.view.rid ∧ Leads X s.2.tab L.req.prog L.view.rid L.view ∧ i ∉ G.corrupt ∧ i ∈ L.req.prog.targets ∧
    s.1.known.isSome := by
  obtain ⟨m, Γ, u, k, e₁, e₂⟩ := h
  rw [← (congrArg Real.runs e₁ : realRun m Γ = s.1.runs)] at e
  obtain ⟨h, hh, rfl⟩ := hist_of_living e
  obtain ⟨B, T, -, -, r⟩ := k.run i n h hh
  rw [← (wipe_eq e₂).2, ← (congrArg Real.known e₁ : m.1.known = s.1.known)]
  exact ⟨h.x, r.name.1, r.name.2.1, r.leads, r.honest.1, r.honest.2.2.1, r.honest.2.1⟩

theorem Sane.same_req (h : Sane X M s) (e : living (s.1.runs i n) = some L) (e' : living (s.1.runs j n') = some L')
    (q : L.view.rid = L'.view.rid) : L.req = L'.req := by
  obtain ⟨x, a, b, -⟩ := h.run e
  obtain ⟨x', a', b', -⟩ := h.run e'
  obtain rfl := h.tidy.name_eq b (q ▸ b')
  exact Option.some.inj (a.symm.trans a')

theorem Sane.same_run (hX : X.Ok M) (h : Sane X M s) (e : living (s.1.runs i n) = some L) (e' : living (s.1.runs i n') = some L')
    (q : L.view.rid = L'.view.rid) : n = n' ∧ L = L' := by
  obtain ⟨m, Γ, u, k, e₁, -⟩ := h
  rw [← (congrArg Real.runs e₁ : realRun m Γ = s.1.runs)] at e e'
  obtain ⟨h, hh, rfl⟩ := hist_of_living e
  obtain ⟨h', hh', rfl⟩ := hist_of_living e'
  obtain ⟨a, b⟩ := k.same_run hX hh hh' q
  exact ⟨a, by rw [b]⟩

theorem Sane.runOn (hX : X.Ok M) (h : Sane X M s) (e : living (s.1.runs i n) = some L) : runOn s.1 L.view.rid i = some L := by
  have ex : ∃ L', (∃ n, living (s.1.runs i n) = some L') ∧ L'.view.rid = L.view.rid := ⟨L, ⟨n, e⟩, rfl⟩
  obtain ⟨⟨n', e'⟩, q⟩ := ex.choose_spec
  rw [Batch.runOn, dif_pos ex, (h.same_run hX e' e q).2]

theorem AllIn.run (a : AllIn (mirrors s.1) P rid) (hj : j ∈ P.preparers \ G.corrupt) :
    ∃ n L, living (s.1.runs j n) = some L ∧ L.req.prog = P ∧ L.view.rid = rid := by
  obtain ⟨n, c, hc, p, q⟩ := a.2 j hj
  obtain ⟨L, e, rfl⟩ := copied_mirror.1 hc
  exact ⟨n, L, e, p, q⟩

/-- The program of a name on which all run is that of a parsed request. -/
theorem Sane.parsed (h : Sane X M s) (a : AllIn (mirrors s.1) P rid) : ∃ x y, X.parse x = some y ∧ y.prog = P := by
  obtain ⟨j, hj⟩ := a.1
  obtain ⟨n, L, e, p, -⟩ := a.run hj
  obtain ⟨x, k, -⟩ := h.run e
  exact ⟨x, _, k, p⟩

theorem many_honest (ok : G.Ok) (h : 2 * G.f + 1 ≤ #P.preparers) : G.f < #(P.preparers \ G.corrupt) := by
  have a := card_le_card ok.within
  have b := le_card_sdiff G.corrupt P.preparers
  rw [G.plus.2] at a
  omega

/-- The values and points that stand behind the runs on a name. -/
theorem Sane.behind (ok : G.Ok) (hX : X.Ok M) (h : Sane X M s) (a : AllIn (mirrors s.1) P rid) :
    (∀ k b, carOf s.1 P rid k b ∈ (G.kind k).W) ∧ ∀ j n L, living (s.1.runs j n) = some L → L.view.rid = rid → L.req.prog = P ∧
      (L.vals = fun k b => if j ∈ P.knows k b then some (carOf s.1 P rid k b) else none) ∧
      L.car = fun k b => ((P.reads k b).map fun c => (G.kind k).pts.fill ((G.kind k).slot c.slot) G.plus.1 (carOf s.1 P rid k b)
        ((trackOf s.1 P rid).car · k b) j).getD 0 := by
  obtain ⟨x, y, hy, rfl⟩ := h.parsed a
  have many := many_honest ok (hX.good x y hy).1.shape.preparers.2
  have h₀ := h
  obtain ⟨m, Γ, u, k, e₁, e₂⟩ := h
  have runs : realRun m Γ = s.1.runs := congrArg Real.runs e₁
  obtain ⟨j₀, hj₀⟩ := a.1
  obtain ⟨n₀, L₀, e₀, p₀, rfl⟩ := a.run hj₀
  obtain ⟨h₁, hh₁, rfl⟩ := hist_of_living (runs ▸ e₀)
  obtain ⟨B, T, hB, hT, r₁⟩ := k.run _ _ h₁ hh₁
  have each (j n L) (e : living (s.1.runs j n) = some L) (q : L.view.rid = h₁.L.view.rid) : L.req.prog = y.prog ∧ ∀ c b,
      L.car c b = ((y.prog.reads c b).map fun a => (G.kind c).pts.fill ((G.kind c).slot a.slot) G.plus.1 (B.car c b) (T.car · c b) j).getD 0 ∧
      L.vals c b = if j ∈ y.prog.knows c b then some (B.car c b) else none := by
    have p : L.req.prog = y.prog := (congrArg (·.prog) (h₀.same_req e e₀ q)).trans p₀
    obtain ⟨h, hh, rfl⟩ := hist_of_living (runs ▸ e)
    have := (k.runAt hh (B := B) (T := T) (by rw [show h.rid = h₁.rid from q]; exact hB) (by rw [show h.rid = h₁.rid from q]; exact hT)).car
    exact ⟨p, by rw [← p]; exact this⟩
  have at' (c b a') (e : y.prog.reads c b = some a') : ∃ g : Polynomial (G.kind c).P, g.eval ((G.kind c).slot a'.slot) = B.car c b ∧
      (∀ l ∈ G.plus.1, g.eval ((G.kind c).pts.x l) = T.car l c b) ∧ ∀ z, carAt s.1 y.prog h₁.L.view.rid c b z = g.eval z := by
    obtain ⟨g, hd, hv, hp⟩ := Points.shares_fill ((G.kind c).isSlot a'.slot) Set.univ G.plus.1 (B.car c b) (T.car · c b)
    refine ⟨g, hv, fun l hl => (hp l trivial).trans (Points.fill_mem ((G.kind c).isSlot a'.slot) _ _ hl), fun z => ?_⟩
    rw [G.plus.2] at hd
    refine Word.lagrange_eq _ _ ((G.kind c).pts.apart_on _) (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.2 (hd.trans_lt many)))
      (fun l hl => ?_) z
    obtain ⟨n, L, e', -, q⟩ := a.run hl
    rw [← q, h₀.runOn hX e', Option.map_some, Option.getD_some, ((each l n L e' q).2 c b).1, e, hp l trivial]
    rfl
  have name := k.nameAt hB hT
  have req : B.req.prog = y.prog := (congrArg (·.prog) r₁.record.2.1).trans p₀
  have car : carOf s.1 y.prog h₁.L.view.rid = B.car := funext fun c => funext fun b => by
    unfold carOf
    cases e : y.prog.reads c b with
    | none =>
      have := name.carries
      cases this with
      | mk _ _ _ _ _ _ z => exact (z c b (req ▸ e)).symm
    | some a' => obtain ⟨g, hv, -, hz⟩ := at' c b a' e; exact (hz _).trans hv
  refine ⟨fun c b => car ▸ (name.values.1 c b).1, fun j n L e q => ?_⟩
  obtain ⟨p, k'⟩ := each j n L e q
  refine ⟨p, funext fun c => funext fun b => by rw [car]; exact (k' c b).2, funext fun c => funext fun b => ?_⟩
  rw [(k' c b).1, car]
  cases e : y.prog.reads c b with
  | none => rfl
  | some a' =>
    obtain ⟨g, -, hp, hz⟩ := at' c b a' e
    exact congrFun (Points.fill_congr _ _ _ fun l hl => by simp only [trackOf, thin, if_pos hl, e, Option.isSome_some, if_true, hz, hp l hl]) j

/-- The run that is built from values is the true one. -/
theorem Sane.rebuilt (ok : G.Ok) (hX : X.Ok M) (h : Sane X M s) (a : AllIn (mirrors s.1) P rid) (e : living (s.1.runs j n) = some L)
    (q : L.view.rid = rid) (las : L.las = 0) : rebuilt (trackOf s.1 P rid) (carOf s.1 P rid) j (copy L) L.priv = L := by
  obtain ⟨rfl, v, c⟩ := (h.behind ok hX a).2 j n L e q
  obtain ⟨req, priv, vals, car, las', view, sent, got⟩ := L
  dsimp only at v c las
  subst las
  rw [v, c]
  rfl

/-- Runs that are built from values share them, on any streams. -/
theorem spread_rebuilt (T : G.Track) {car : G.Cars} (hc : ∀ k b, car k b ∈ (G.kind k).W) (t : G.Table) (c : G.H → G.Copy) (x : G.H → G.Priv)
    (S : Set G.H) (hS : ∀ j ∈ S, (c j).req.prog = P ∧ (c j).view.rid = rid) :
    Spread P (Extra.values P rid t car) (fun j => (rebuilt T car j (c j) (x j)).world t) S := by
  refine ⟨⟨fun k b => ⟨hc k b, rfl⟩, fun k l => zero_mem _⟩, fun j hj U _ => ?_, fun j hj k b hb => ?_, fun k b a ha => ?_⟩
  · simp only [Live.world, rebuilt, (hS j hj).2, Extra.values, and_self]
  · obtain ⟨a, ha⟩ : ∃ a, P.reads k b = some a := by
      cases e : P.reads k b with
      | none => simp [Program.knows, e] at hb
      | some a => exact ⟨a, rfl⟩
    simp only [Live.world, rebuilt, (hS j hj).1, Extra.values, if_pos hb, ha, Option.map_some]
  · have := Points.shares_fill ((G.kind k).isSlot a.slot) S G.plus.1 (car k b) (T.car · k b)
    rw [G.plus.2] at this
    exact this.congr (fun j hj => by simp only [Live.world, rebuilt, (hS j hj).1, ha, Option.map_some, Option.getD_some]) rfl

/-- Honest runs that are built from values, with the members of the chosen set on the known streams `t'`, share these values. -/
theorem spread_both (T : G.Track) {car : G.Cars} (hc : ∀ k b, car k b ∈ (G.kind k).W) (hv : T.vals = P.open' fun k b => (P.reads k b).map fun _ => car k b)
    {t t' : G.Table} (ht : ∀ U, U ≠ G.plus → t'.src rid U = t.src rid U ∧ t'.side rid U = t.side rid U) (c : G.H → G.Copy) (x : G.H → G.Priv)
    (C : Finset G.H) (hC : C ⊆ G.plus.1) (S : Set G.H) (hS : ∀ j ∈ S, j ∉ C → (c j).req.prog = P ∧ (c j).view.rid = rid) :
    Spread P (Extra.values P rid t car) (fun j => if j ∈ C then T.world t' rid 0 j else (rebuilt T car j (c j) (x j)).world t) S := by
  have one := spread_rebuilt T hc t c x {j | j ∈ S ∧ j ∉ C} fun j hj => hS j hj.1 hj.2
  refine ⟨one.values, fun j hj U hU => ?_, fun j hj k b hb => ?_, fun k b a ha => ?_⟩
  · split_ifs with e
    · exact ht U fun q => hU (q ▸ hC e)
    · exact one.t j ⟨hj, e⟩ U hU
  · split_ifs with e
    · simp only [Track.world, hv, Program.open', Extra.values]
      exact if_pos ⟨j, hC e, hb⟩
    · exact one.vals j ⟨hj, e⟩ k b hb
  · have := Points.shares_fill ((G.kind k).isSlot a.slot) S G.plus.1 (car k b) (T.car · k b)
    rw [G.plus.2] at this
    refine this.congr (fun j hj => ?_) rfl
    split_ifs with e
    · exact Points.fill_mem ((G.kind k).isSlot a.slot) _ _ (hC e)
    · simp only [Live.world, rebuilt, (hS j hj e).1, ha, Option.map_some, Option.getD_some]

end RobustTools.Proof.Batch
