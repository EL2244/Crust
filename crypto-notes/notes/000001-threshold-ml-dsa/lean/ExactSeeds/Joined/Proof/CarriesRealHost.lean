import ExactSeeds.Joined.Proof.CarriesViewEnd
import ExactSeeds.Joined.Proof.CarriesDefs
import ExactSeeds.Joined.Proof.SignsReal
/-! # One batch of the honest coordinator on the real engine: the plan and the acts -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry.View
open Classical Finset Function Common Setup
open Shares (Engine)
open SeedEngine.Setting (Call Hash Live Run Program advance)
open SeedEngine.Proof.Honest
open SeedEngine.Proof.Game (Tb Grown grows_update)
open Prep.Design (program)
open OnEngine (Top put put_engine put_pure mem_engine law_hash put_party no_target sent sent_holder mem_prep)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}
  {streams : J.State → G.H → G.Streams} {x : J.Session} {A : Mat} {k' : ℕ}

variable (J) in
/-- Salts, sources, carried values and points, and the number of the run. -/
structure Extra where
  (ν : J.E.H → J.E.Dg) (src : (s : J.E.S) → J.E.Car s → J.E.Dg × J.E.Out s) (lead : J.E.H) (car : J.E.Cars)
  (pts : J.E.H → J.E.Cars) (run : ℕ)
/-- The plan of the batch. -/
def Extra.plan (c : Extra J) (x : J.Session) : Later J.E := ⟨OnEngine.plan x c.ν c.src c.lead, c.car, c.pts, c.run⟩
/-- The premises on the set-up and the program. -/
structure Met (x : J.Session) (A : Mat) (C : Finset G.H) (k' : ℕ) : Prop where
  setup : J.Fits A C k'
  shape : (program x.y).Shape J.X
  separates : (program x.y).Separates
  targets : (program x.y).targets = (program x.y).preparers
  unpacked : ∀ p, x.y.frame.bundle p = none
  honest : Disjoint (J.preparers x.y) C
  read : ∀ r m, 1 ≤ r → r ≤ (program x.y).last → (program x.y).keep r m = m → J.X.read (program x.y) r (x.write r m) = some m
/-- Carried wires are sharings that nobody knows. -/
def Shared (x : J.Session) (car : J.E.Cars) (pts : J.E.H → J.E.Cars) : Prop := (∀ s c, car s c ∈ (J.E.kind s).W) ∧
  ∀ s c a, (program x.y).reads s c = some a → a.knows = ∅ ∧
    (J.E.kind s).pts.Shares ((J.E.kind s).slot a.slot) _root_.Set.univ J.E.f (fun j => pts j s c) (car s c)
variable {c : Extra J}
theorem Met.fits (M : Met x A C k') (S : Shared x c.car c.pts) : (c.plan x).Fits :=
  ⟨S.1, S.2, fun _ _ => trivial, fun _ l => l.elim, fun _ l => l.elim,
    fun p b e => by rw [show (c.plan x).prog.bundle p = none from M.unpacked p] at e; cases e⟩
theorem Met.target (M : Met x A C k') {j : G.H} : J.holder j ∈ (program x.y).targets ↔ j ∈ J.preparers x.y := by
  rw [M.targets, mem_prep]
theorem Met.free (M : Met x A C k') {j : G.H} (hj : j ∈ J.preparers x.y) : J.holder j ∉ J.E.corrupt := by
  rw [M.setup.sets.2.1]
  simpa using disjoint_left.1 M.honest hj
theorem Met.sums (M : Met x A C k') {v e} {o : G.H → J.Answer} : sums (c.plan x) v e (sent o) = ∑ j, (o j).engine.msg := by
  have (y : J.E.Spot) : ∑ l, (sent o l).msg y = (∑ j, (o j).engine.msg) y := by
    rw [Finset.sum_apply, ← J.holder.sum_comp]; simp only [sent_holder]
  funext y
  cases y <;> try exact this _
  rename_i z
  refine Eq.trans ?_ (this _)
  show (if _ then _ else _) = _
  split_ifs
  · rfl
  · rw [show (c.plan x).prog.bundle z = none from M.unpacked z]; rfl
open Prep.Proof.Rules in
/-- On replies of honest code all ties hold. -/
theorem gap_zero (ok : J.D.Ok) (sh : (program x.y).Shape J.X) {t a} (h : (c.plan x).Follows t a (program x.y).span) :
    (program x.y).gap ((c.plan x).hand t) ((program x.y).inView a) = 0 := by
  have view : (program x.y).inView a = a := funext fun p => if_pos (no_target _ p)
  funext ι
  obtain ⟨_, d | l, rfl⟩ := ι
  · by_cases hc : J.D.Used x.y.r d
    · rw [gap_column x.y _ _ ok.times hc]
      exact sub_eq_zero.2 (entered_honest x.y _ _ ok.times hc (fun _ => ()) fun p value e =>
        plain_true (p := c.plan x) sh h (.inr (.inl ⟨_, _, e⟩)))
    · exact gap_column' x.y _ _ hc
  · by_cases hl : l < 1536 * x.y.r.gates
    · obtain ⟨d, -, hd⟩ := follows_iff.1 h
      obtain ⟨e₁, e₂⟩ := (hd (.sum l) (sh.places _).2).sum _ _ _ _ _ (role_sum x.y hl)
      have e₃ : a (.sum l) = ∑ j ∈ insert (x.y.further l) (univ.map (x.y.leader l)), d j (.sum l) :=
        e₂.trans ((sum_ite_mem univ _ _).trans (by rw [univ_inter]; rfl))
      rw [gap_gate x.y _ _ ok.times hl]
      refine sub_eq_zero.2 (eq_sub_of_add_eq ?_)
      refine Eq.trans ?_ (congrFun view (.sum l)).symm
      rw [e₃, e₁]
      refine congrArg (· + _) ?_
      simp only [Program.privately, show (c.plan x).prog = program x.y from rfl, role_sum x.y hl]
      rw [← sum_fiberwise_of_maps_to (s := univ) (g := x.y.leader l) (t := insert (x.y.further l) (univ.map (x.y.leader l))) (by simp)]
      refine sum_congr rfl fun j _ => sum_congr rfl fun d hd => ?_
      rw [(mem_filter.1 hd).2]
      rfl
    · exact gap_gate' x.y _ _ hl

variable (J) in
/-- The outputs in the memory of a party. -/
abbrev Stored := J.E.Dg → (s : J.E.S) → J.E.Out s → Option (J.E.Held s)
variable (J) in
abbrev Here := J.Party × Loc J.E × Stored J
/-- What belongs to one party. -/
def here (u : Top J) (j : G.H) : Here J := (u.1.party j, loc u.2.2.1 (J.holder j), u.2.2.1.memory (J.holder j))
variable {u : Top J}
theorem toAll_each (P : Finset G.H) (y : G.H → J.Ask) (I : Top J → Prop) (A : G.H → Here J → Prop)
    (B : G.H → J.Answer → Here J → Tb J.E → Prop)
    (mono : ∀ j b l T T', SeedEngine.Proof.Game.Grows T T' → B j b l T → B j b l T')
    (step : ∀ j ∈ P, ∀ u, I u → A j (here u j) → ∀ r ∈ (lawWith (OnEngine.top H C a s streams) (put (y j)) u).support,
      I r.2 ∧ SeedEngine.Proof.Game.Grows u.2.2.2 r.2.2.2.2 ∧ B j r.1 (here r.2 j) r.2.2.2.2 ∧ ∀ l ≠ j, here r.2 l = here u l)
    (hs : I u) (hA : ∀ j ∈ P, A j (here u j)) : ∀ r ∈ (lawWith (OnEngine.top H C a s streams) (toAll P y) u).support,
      I r.2 ∧ ∀ j, (j ∈ P → B j (r.1 j) (here r.2 j) r.2.2.2.2) ∧ (j ∉ P → r.1 j = .refused) :=
  each_support _ I (fun j u => j ∈ P → A j (here u j))
    (fun j b u => (j ∈ P → B j b (here u j) u.2.2.2) ∧ (j ∉ P → b = .refused)) (fun j u hs ha r hr => by
    split_ifs at hr with c
    · obtain ⟨i, g, b, k⟩ := step j c u hs (ha c) r hr
      refine ⟨i, ⟨fun _ => b, fun n => absurd c n⟩, fun l ne => ?_⟩
      rw [k l ne]
      exact ⟨id, fun _ h => ⟨fun c => mono _ _ _ _ _ g (h.1 c), h.2⟩⟩
    · obtain rfl := mem_lawWith_pure.1 hr
      exact ⟨hs, ⟨fun n => absurd n c, fun _ => rfl⟩, fun _ _ => ⟨id, fun _ => id⟩⟩) hs hA
theorem here_ne {j l : G.H} (ne : l ≠ j) {st : J.State} {q : J.Party} {T T' : Tape G} {e e' : J.E.Real} {t t' : Tb J.E}
    (k : ∀ i ≠ J.holder j, loc e' i = loc e i ∧ e'.memory i = e.memory i) : here (st.put j q, T', e', t') l = here (st, T, e, t) l := by
  simp only [here, State.put, update_of_ne ne, k _ (J.holder.injective.ne ne)]
theorem here_ne' {j l : G.H} (ne : l ≠ j) {st : J.State} {T T' : Tape G} {e e' : J.E.Real} {t t' : Tb J.E}
    (k : ∀ i ≠ J.holder j, loc e' i = loc e i ∧ e'.memory i = e.memory i) : here (st, T', e', t') l = here (st, T, e, t) l := by
  simp only [here, k _ (J.holder.injective.ne ne)]

variable {st : J.State} {j : G.H} {b n : ℕ}
/-- The party waits on its batch `b`, which took its salt `n`. -/
def Waits (b n : ℕ) (q : J.Party) : Prop := ∃ B, q.books[b]? = some B ∧ B.run = n ∧ q.mind.joined b = some true
theorem host_join (w : Waits b n (st.party j)) (y) : ∃ K, host H C a s streams (.inr (.join j b y)) st =
    engine (.join (J.holder j) n y fun _ => ()) >>= K ∧ ∀ m, m ≠ .stop → K m = pure (.batch m, st) := by
  obtain ⟨B, e, run, joined⟩ := w
  rw [← run]
  simp only [host, if_pos joined, e, Option.elim_some]
  exact ⟨_, rfl, fun m ne => by cases m <;> first | rfl | exact absurd rfl ne⟩
theorem host_round (w : Waits b n (st.party j)) (y) : ∃ K, host H C a s streams (.inr (.round j b y)) st =
    engine (.reply (J.holder j) n y ()) >>= K ∧ ∀ m, m ≠ .stop → K m = pure (.batch m, st) := by
  obtain ⟨B, e, run, joined⟩ := w
  rw [← run]
  simp only [host, if_pos joined, e, Option.elim_some]
  exact ⟨_, rfl, fun m ne => by cases m <;> first | rfl | exact absurd rfl ne⟩
theorem host_verdict (w : Waits b n (st.party j)) (y) : ∃ K : Option J.E.Result → J.Code (J.Answer × J.State),
    host H C a s streams (.inr (.verdict j b y)) st =
      (engine (.verdict (J.holder j) n y) >>= fun _ => engine (.result (J.holder j) n) >>= K) ∧
    ∀ out, ∃ o q B, K out = pure (o, st.put j q) ∧ (st.party j).books[b]? = some B ∧
      q.books = (st.party j).books.set b { B with out := out } ∧ q.salts = (st.party j).salts := by
  obtain ⟨B, e, run, joined⟩ := w
  rw [← run]
  simp only [host, if_pos joined, e, Option.elim_some]
  exact ⟨_, rfl, fun out => ⟨_, _, B, ends_eq out joined e, rfl, rfl, rfl⟩⟩
/-- A start is refused with no call, or it calls the engine. -/
theorem host_start (name : J.E.Name) : host H C a s streams (.inr (.start j name)) st = pure (.refused, st) ∨
    ∃ K, host H C a s streams (.inr (.start j name)) st = engine (.start (J.holder j) name ()) >>= K ∧ K none = pure (.refused, st) ∧
      ∀ rid macs, ∃ q B, K (some (rid, macs)) = pure (.named rid macs, st.put j q) ∧ q.books = (st.party j).books ++ [B] ∧
        B.rid = rid ∧ q.salts = (st.party j).salts ∧ Waits (st.party j).books.length (st.party j).salts q := by
  simp only [host]
  cases e : J.request name (st.party j).books.length (byName (st.party j).books) with
  | none => exact .inl rfl
  | some r =>
    have l : (st.party j).books.length = (st.party j).mem.reqs.length := by simp [Party.mem]
    simp only [Option.elim_some]
    rw [l, rules_join, ← l, pure_bind]
    split_ifs with m
    · exact .inr ⟨_, rfl, rfl, fun rid macs => ⟨_, _, rfl, rfl, rfl, rfl, ⟨name, (st.party j).salts, rid, r, none⟩, by simp, rfl, by simp [ExactSeeds.Proof.joinAt]⟩⟩
    · exact .inl rfl
end ExactSeeds.Joined.Proof.Carry.View
