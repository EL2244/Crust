import Graupel.Adaptive.Keygen.Proof.Back.Void
/-! # The way back: the lower layers of the forger that makes no guess are one host -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Common (Layer)
open Common.Hop (leaves_map)
open scoped ENNReal
section
variable {I Q α I' Q' α' σ τ : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## Starts and calls that pass through -/
/-- The input and the state after the first step of L, from those of the floor below. -/
def Floor.begin (G : Floor R' α') (L : Layer I R α I' R' α') (μ : PMF (I' × G.σ)) : PMF (I × (G.bear L).σ) :=
  μ.bind fun y => (lawWith (G.side L.ν) (L.first y.1) (fun _ => none, y.2)).map fun z => (z.1.1, z.1.2, z.2)
theorem Floor.mean_begin (G : Floor R' α') (L : Layer I R α I' R' α') (μ : PMF (I' × G.σ)) (X : I → Prog Q R α) :
    (mean μ fun y => G.worth (L.run X y.1) y.2) = mean (G.begin L μ) fun y => (G.bear L).worth (X y.1) y.2 := by
  rw [Floor.begin, mean_bind]
  exact congrArg _ (funext fun y => (G.worth_run ..).trans (Eq.symm (mean_map ..)))
theorem under_ask {g : (y : Q') → τ → PMF (R' y × τ)} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {x s y} {f : R' y → R x × σ}
    (e : k x s = .ask y fun r => .ret (f r)) (u : τ) : under g k x (s, u) = (g y u).map fun r => ((f r.1).1, (f r.1).2, r.2) := by
  rw [under, e]
  exact (congrArg _ (PMF.bind_pure_comp (fun r : R' y × τ => (f r.1, r.2)) _)).trans (PMF.map_comp ..)
theorem Floor.law_pass (G : Floor R' α') (L : Layer I R α I' R' α') {x s y} {f : R' y → R x}
    (e : L.host x s = .ask (.inl y) fun r => .ret (f r, s)) (t u) :
    (G.bear L).law x (s, t, u) = (G.law y u).map fun r => (f r.1, s, t, r.2) :=
  by
  have side : G.side L.ν (.inl y) (t, u) = (G.law y u).map fun r => (r.1, t, r.2) :=
    under_ask (k := keeps L.ν) (x := .inl y) (y := y) (f := (·, t)) rfl u
  refine (under_ask (g := G.side L.ν) e _).trans ?_
  rw [side, PMF.map_comp]; rfl
theorem Floor.side_private {Z : Type} {V : Z → Type} (G : Floor R' α') (ν : (z : Z) → PMF (V z)) (z : Z) (t : Tab V) (u : G.σ) :
    G.side ν (.inr z) (t, u) = (t z).elim ((ν z).map fun v => (v, update t z (some v), u)) fun v => .pure (v, t, u) := by
  show PMF.map _ (lawWith G.law (keeps ν (.inr z) t) u) = _
  simp only [keeps]
  cases t z
  · exact (congrArg _ ((lawWith_map ..).trans ((congrArg _ (lawWith_sample ..)).trans (PMF.map_comp ..)))).trans (PMF.map_comp ..)
  · exact PMF.pure_map ..
/-- The calls c z give the answer that seen holds, and they add their answers to it. -/
structure Memo (G : Floor R α) (c : Sign.Fixed → Q) (into : (z : Sign.Fixed) → z.Ans Graupel.engine.toEngine → R (c z))
    (seen : G.σ → Tab (Sign.Fixed.Ans Graupel.engine.toEngine)) : Prop where
  recalls : ∀ z u a, seen u z = some a → G.law (c z) u = .pure (into z a, u)
  learns : ∀ z u, ∀ r ∈ (G.law (c z) u).support, (∃ a, r.1 = into z a ∧ seen r.2 z = some a) ∧ ∀ z' a, seen u z' = some a → seen r.2 z' = some a
theorem Memo.bear {G : Floor R' α'} {c into seen} (m : Memo G c into seen) (L : Layer I R α I' R' α') (c' : Sign.Fixed → Q)
    (f : ∀ z, R' (c z) → R (c' z)) (e : ∀ z s, L.host (c' z) s = .ask (.inl (c z)) fun r => .ret (f z r, s)) :
    Memo (G.bear L) c' (fun z a => f z (into z a)) fun u => seen u.2.2 := by
  refine ⟨fun z ⟨s, t, u⟩ a h => ?_, fun z ⟨s, t, u⟩ r h => ?_⟩
  · rw [G.law_pass L (e z s), m.recalls z u a h, PMF.pure_map]
  · rw [G.law_pass L (e z s), PMF.mem_support_map_iff] at h
    obtain ⟨w, h, rfl⟩ := h
    obtain ⟨⟨a, e1, e2⟩, e3⟩ := m.learns z u w h
    exact ⟨⟨a, congrArg _ e1, e2⟩, e3⟩
end

/-! ## The table with uniform halves -/
section
variable (J : Floor (Tamper.Named (Signer.MidReply caps) (Fin 128 → ℝ)) Sign.Output)
def plant : (After.toCore exactly).σ → Sign.Plant Graupel.engine.toEngine | .inl s => s.2.2 | .inr s => s.2
/-- The written value at its point. -/
def written (P : Sign.Plant Graupel.engine.toEngine) : Tab (Sign.Fixed.Ans Graupel.engine.toEngine)
  | .a ρ => if ρ = P.rho then some P.A else none
  | .main y => if y = P.seed then some P.main else none
  | .sub y => if y = P.seed then some P.sub else none
theorem core_host (z : Sign.Fixed) (s) : (After.toCore exactly).host (.inl (.inl (.ora (.inr z)))) s =
    (written (plant s) z).elim (.ask (.inr z) fun v => .ret (v, s)) fun v => .ret (v, s) := by
  rcases s with ⟨b, w, P⟩ | ⟨b, P⟩ <;> rcases z with y | y | y <;> simp only [written, plant] <;> split_ifs with e
  all_goals
    simp only [After.toCore, After.staged, After.oracles, Signer.Call.isOra, Tamper.wider, Signer.toCore, Sign.Plant.read, if_true, e, if_false]
    rfl
def known (u : (J.bear (After.toCore exactly)).σ) : Tab (Sign.Fixed.Ans Graupel.engine.toEngine) :=
  fun z => (written (plant u.1) z).elim (u.2.1 z) some
theorem core_memo : Memo (J.bear (After.toCore exactly)) (fun z => .inl (.inl (.ora (.inr z)))) (fun _ a => a) (known J) := by
  have law (z s t u) : (J.bear (After.toCore exactly)).law (.inl (.inl (.ora (.inr z)))) (s, t, u) = (known J (s, t, u) z).elim
      ((Sign.Fixed.dist _ z).map fun v => (v, s, update t z (some v), u)) fun v => .pure (v, s, t, u) := by
    have e := core_host z s
    unfold known
    cases w : written (plant s) z <;> rw [w] at e
    · refine (under_ask e _).trans ?_
      refine (congrArg _ (J.side_private _ z t u)).trans ?_
      show _ = Option.elim (t z) _ _
      cases t z
      exacts [PMF.map_comp .., PMF.pure_map ..]
    · show PMF.map _ (lawWith _ ((After.toCore exactly).host _ s) _) = _
      rw [e]; exact PMF.pure_map ..
  refine ⟨fun z ⟨s, t, u⟩ a h => by rw [law, h]; rfl, fun z ⟨s, t, u⟩ r h => ?_⟩
  rw [law] at h
  cases w : known J (s, t, u) z <;> rw [w] at h
  · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    have no : written (plant s) z = none := by unfold known at w; cases q : written (plant s) z; exacts [rfl, by rw [q] at w; cases w]
    refine ⟨⟨v, rfl, by unfold known; rw [no]; exact update_self (β := fun z => Option (Sign.Fixed.Ans _ z)) z _ t⟩, fun z' a q => ?_⟩
    by_cases same : z' = z
    · subst same; exact nomatch w.symm.trans q
    · exact (congrArg (Option.elim _ · some) (update_of_ne (f := t) same _)).trans q
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact ⟨⟨_, rfl, w⟩, fun _ _ => id⟩
end

/-! ## The three layers above -/
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)
def expanding : Sign.Fixed → Oracle | .a ρ => .expandA ρ | .main y => .halvesSk y | .sub y => .halvesOk y
def expanded : (z : Sign.Fixed) → z.Ans Graupel.engine.toEngine → (expanding z).Ans | .a _, v => v | .main _, v => v | .sub _, v => v
theorem stack_memo (x) {G : Floor (After.Signing After.ideal) Sign.Output} {seen}
    (m : Memo G (fun z => .inl (.inl (.ora (.inr z)))) (fun _ a => a) seen) :
    Memo (stack F T N x G) (fun z => .inl (.inl (.oracle (.inl (expanding z))))) expanded fun u => seen u.2.2.2.2.2.2 :=
  ((m.bear (toSign E T x) (fun z => .inl (.inl (.ora (.inr z)))) (fun _ a => a) fun z s => by rcases s with s | s <;> rfl).bear
    (After.imitate After.ideal F T N) (fun z => .inl (.inl (.ora (.inl (expanding z))))) expanded fun z s => by
      rcases s with s | s <;> cases z <;> rfl).bear (After.front After.ideal F T N)
      (fun z => .inl (.inl (.oracle (.inl (expanding z))))) (fun _ a => a) fun z s => by
        rcases s with s | s <;> rfl
/-- The log of the layer front, and the parties that it names as fallen. -/
def logOf : (After.front After.ideal F T N).σ → Log (scheme F T N) | .inl s => s.2 | .inr s => s.2.log
def struck (w : Log (scheme F T N)) : Finset Party := {j | w.Corrupt j}
def down (s : (After.front After.ideal F T N).σ) : Finset Party := struck F T N (logOf F T N s)
variable {F T N}
theorem room_iff (s i) : (model F T N).corruptible (logOf F T N s) i ∧ ¬ (logOf F T N s).Corrupt i ↔
    i ∉ down F T N s ∧ #(down F T N s) + 1 < T := by
  rw [and_comm, down, struck, mem_filter_univ]; rfl
theorem mem_struck {w : Log (scheme F T N)} {j : Party} : j ∈ struck F T N w ↔ Event.corrupt j ∈ w.events := mem_filter_univ _
theorem corrupt_add (w : Log (scheme F T N)) (i : Party) : struck F T N (w.add (.corrupt i)) = insert i (struck F T N w) := by
  ext j; rw [mem_insert, mem_struck, mem_struck]; simp [Log.add]
theorem front_refuses {s i} (e : ¬ (i ∉ down F T N s ∧ #(down F T N s) + 1 < T)) :
    (After.front After.ideal F T N).host (.inl (.inl (.corrupt i))) s = pure (none, s) := by
  rw [← room_iff] at e
  rcases s with ⟨b, w⟩ | ⟨b, g⟩
  · exact congrArg (fun p : Falls.Lower E _ => _ <$> p.via After.widen) (if_neg e : After.waiting F T N (.corrupt i) w = _)
  · exact congrArg (fun p : Falls.Lower E _ => _ <$> p.via After.widen) (if_neg e : After.fronting F T N (.corrupt i) g = _)
theorem front_serves {s i} (e : i ∉ down F T N s ∧ #(down F T N s) + 1 < T) :
    Leaves (fun r => r.1.isSome ∧ down F T N r.2 = insert i (down F T N s)) ((After.front After.ideal F T N).host (.inl (.inl (.corrupt i))) s) := by
  rw [← room_iff] at e
  rcases s with ⟨b, w⟩ | ⟨b, g⟩
  · refine Shown.leaves_under (P := fun r => r.1.isSome ∧ r.2 = w.add (.corrupt i)) (Shown.leaves_through _ ?_)
      fun r u => ⟨u.1, (congrArg (struck F T N) u.2 : struck F T N r.2 = _).trans (corrupt_add w i)⟩
    rw [show After.waiting F T N (.corrupt i) w = _ from if_pos e]
    exact leaves_map _ fun _ => ⟨rfl, rfl⟩
  · refine Shown.leaves_under (P := fun r => r.1.isSome ∧ r.2.log = g.log.add (.corrupt i)) (Shown.leaves_through _ ?_)
      fun r u => ⟨u.1, (congrArg (struck F T N) u.2 : struck F T N r.2.log = _).trans (corrupt_add g.log i)⟩
    rw [show After.fronting F T N (.corrupt i) g = _ from if_pos e]
    exact leaves_map _ fun _ => ⟨rfl, rfl⟩
theorem front_keeps {y} (hy : ∀ i, y ≠ .inl (.inl (.corrupt i))) (s) :
    Leaves (fun r => down F T N r.2 = down F T N s) ((After.front After.ideal F T N).host y s) := by
  rcases y with ((z | ⟨i, run, x⟩ | i | ⟨_, x⟩) | d) | c
  · rcases s with s | s <;> exact fun _ => rfl
  · rcases s with s | ⟨b, g⟩
    · rfl
    refine Shown.leaves_under (P := fun r => struck F T N r.2.log = struck F T N g.log) (Shown.leaves_through _ ?_) fun _ => id
    simp only [After.fronting]
    split_ifs
    · exact leaves_map _ fun _ => by ext j; rw [mem_struck, mem_struck]; simp [Log.add]
    · rfl
  · exact (hy i rfl).elim
  · exact x.elim
  all_goals rcases s with ⟨_ | _, w⟩ | s <;> first | rfl | exact fun _ => rfl

/-! ## The exchange of seeds -/
variable (F T N)
/-- The layer exchange, with the two seeds in its state. -/
def swapping (y : After.Call After.ideal F T N) (k : (Key × Table) × After.Bodies) :
    Prog _ (After.Reply After.ideal F T N) (After.Reply After.ideal F T N y × (Key × Table) × After.Bodies) :=
  (fun r => (r.1, k.1, r.2)) <$> exchange T N F k.1.1 k.1.2 y k.2
variable {F T N} (G : Floor (After.Reply After.ideal F T N) (Forgery types))
theorem worth_reseeded (B : After.Adversary After.ideal F T N) (y u) : G.worth (reseeded T N F B y) u = mean (Keygen.Whole.seeds y.1.ρ) fun s =>
    mean (lawWith (under G.law (swapping F T N)) (B (IdealKeygen.seeded s y.1, fun _ => none)) (((s, y.1), 0), u)) fun r => G.fin r.1 r.2.2 := by
  refine (G.worth_sample ..).trans (congrArg _ (funext fun s => (mean_lawWith_map ..).trans (Eq.trans ?_
    (mean_lawWith_serve G.law (swapping F T N) _ ((s, y.1), 0) u fun r => G.fin r.1.1 r.2))))
  rw [show Prog.serve (swapping F T N) _ ((s, y.1), 0) = _ from Key.serve_carry (fun k : Key × Table => exchange T N F k.1 k.2) ..,
    mean_lawWith_map]
/-- The call that goes below, when it is no fall. -/
theorem swapping_other {y} (hy : ∀ i, y ≠ .inl (.inl (.corrupt i))) (k) : ∃ (y' : After.Call After.ideal F T N) (f : _ → _),
    (∀ i, y' ≠ .inl (.inl (.corrupt i))) ∧ swapping F T N y k = .ask y' fun r => .ret (f r) := by
  rcases y with (((z | z) | _ | i | _) | _) | _
  on_goal 4 => exact (hy i rfl).elim
  on_goal 1 => cases z
  all_goals refine ⟨_, _, fun _ e => ?_, rfl⟩; cases e
def recalled {σ : Type} (seen : σ → Tab (Sign.Fixed.Ans Graupel.engine.toEngine)) (u : ((Key × Table) × After.Bodies) × σ) :
    (z : Oracle) → Option z.Ans
  | .expandA ρ => seen u.2 (.a ρ)
  | .halvesSk y => seen u.2 (.main (Equiv.swap u.1.1.1 u.1.1.2.seed y))
  | .halvesOk y => seen u.2 (.sub (Equiv.swap u.1.1.1 u.1.1.2.seed y))
  | _ => none
variable (F T N)
/-- The host over a floor J for the calls of the ideal signer. -/
def hosting (x : Party → RQ) (J : Floor (After.Signing After.ideal) Sign.Output) (one : ∀ a u, J.fin a u ≤ 1) (v : Void J) {seen}
    (m : Memo J (fun z => .inl (.inl (.ora (.inr z)))) (fun _ a => a) seen) : Under T N F where
  σ := ((Key × Table) × After.Bodies) × (stack F T N x J).σ
  answer := under (stack F T N x J).law (swapping F T N)
  wins f u := (stack F T N x J).fin f u.2
  le_one _ _ := Floor.bear_le _ _ (Floor.bear_le _ _ (Floor.bear_le _ _ one)) ..
  spoilt f u := stack_spoilt v f u.2
  fallen u := down F T N u.2.1
  falls i := fun ⟨k, u⟩ r h => by
    rw [under_ask (y := .inl (.inl (.corrupt i))) rfl, PMF.mem_support_map_iff] at h
    obtain ⟨w, h', rfl⟩ := h
    obtain ⟨a, h, rfl⟩ := (PMF.mem_support_map_iff ..).1 h'
    by_cases e : i ∉ down F T N u.1 ∧ #(down F T N u.1) + 1 < T
    · obtain ⟨e1, e2⟩ := lawWith_leaves (front_serves e) _ a h
      have e1 : (a.1.1.map fun u => (reseat k.1.1 u.1, u.2.map (reseat k.1.1))).isSome := Option.isSome_map.trans e1
      exact ⟨iff_of_true e1 e, e2.trans (if_pos e1).symm⟩
    · rw [front_refuses e, mem_lawWith_pure] at h
      subst h
      exact ⟨iff_of_false nofun e, rfl⟩
  refuses i := fun ⟨k, s, u⟩ e => by
    rw [under_ask (y := .inl (.inl (.corrupt i))) rfl]
    show PMF.map _ (PMF.map _ (lawWith _ ((After.front After.ideal F T N).host _ s) _)) = _
    rw [front_refuses e]
    exact (PMF.map_comp ..).trans (PMF.pure_map ..)
  keeps y := fun ⟨k, u⟩ hy r h => by
    obtain ⟨y', f, hy', e⟩ := swapping_other hy k
    rw [under_ask e, PMF.mem_support_map_iff] at h
    obtain ⟨w, h', rfl⟩ := h
    obtain ⟨a, h, rfl⟩ := (PMF.mem_support_map_iff ..).1 h'
    exact lawWith_leaves (front_keeps hy' u.1) _ a h
  seen := recalled fun u => seen u.2.2.2.2.2.2
  recalls z := fun ⟨k, u⟩ a h => by
    have m := (stack_memo F T N x m).recalls
    cases z <;> try cases h
    · exact (under_ask rfl _).trans ((congrArg _ (m (.a _) u a h)).trans (PMF.pure_map ..))
    · exact (under_ask rfl _).trans ((congrArg _ (m (.main _) u a h)).trans (PMF.pure_map ..))
    · exact (under_ask rfl _).trans ((congrArg _ (m (.sub _) u a h)).trans (PMF.pure_map ..))
  learns z := fun ⟨k, u⟩ ex r h => by
    have m := (stack_memo F T N x m).learns
    have go {u' : (stack F T N x J).σ} (e : ∀ z a, seen u.2.2.2.2.2.2 z = some a → seen u'.2.2.2.2.2.2 z = some a) (z' a)
        (q : recalled (fun u : (stack F T N x J).σ => seen u.2.2.2.2.2.2) (k, u) z' = some a) :
        recalled (fun u : (stack F T N x J).σ => seen u.2.2.2.2.2.2) (k, u') z' = some a := by
      cases z' <;> first | exact e _ _ q | cases q
    cases z <;> try exact ex.elim
    all_goals
      rw [under_ask rfl, PMF.mem_support_map_iff] at h
      obtain ⟨w, h, rfl⟩ := h
    · exact let ⟨⟨_, e1, e2⟩, e3⟩ := m (.a _) u w h; ⟨e2.trans (congrArg some e1.symm), go e3⟩
    · exact let ⟨⟨_, e1, e2⟩, e3⟩ := m (.main _) u w h; ⟨e2.trans (congrArg some e1.symm), go e3⟩
    · exact let ⟨⟨_, e1, e2⟩, e3⟩ := m (.sub _) u w h; ⟨e2.trans (congrArg some e1.symm), go e3⟩
/-- The start of this host, from that of J. -/
def opening (x : Party → RQ) (J : Floor (After.Signing After.ideal) Sign.Output) (μ : PMF (After.Public Graupel.engine × J.σ)) :
    PMF (Table × ((Key × Table) × After.Bodies) × (stack F T N x J).σ) :=
  (Floor.begin _ (After.front After.ideal F T N) (Floor.begin _ (After.imitate After.ideal F T N) (J.begin (toSign E T x) μ))).bind fun y =>
    (Keygen.Whole.seeds y.1.1.ρ).map fun s => (IdealKeygen.seeded s y.1.1, ((s, y.1.1), 0), y.2)
theorem opening_fallen {x J μ} : ∀ y ∈ (opening F T N x J μ).support, down F T N y.2.2.1 = ∅ := fun y h => by
  obtain ⟨a, h₁, h₂⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₂
  obtain ⟨b, -, h₃⟩ := (PMF.mem_support_bind_iff ..).1 h₁
  obtain ⟨w, h₄, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₃
  have l : Leaves (fun r => down F T N r.2 = ∅) ((After.front After.ideal F T N).first b.1) :=
    fun _ _ _ => eq_empty_of_forall_notMem fun _ m => List.not_mem_nil (mem_struck.1 m)
  exact lawWith_leaves l _ w h₄
theorem mean_opening (x J μ) (B : After.Adversary After.ideal F T N) :
    (mean μ fun y => J.worth (central F T N x (reseeded T N F B) y.1) y.2) = mean (opening F T N x J μ) fun y =>
      mean (lawWith (under (stack F T N x J).law (swapping F T N)) (B (y.1, fun _ => none)) y.2) fun r => (stack F T N x J).fin r.1 r.2.2 := by
  refine (J.mean_begin (toSign E T x) μ _).trans ((Floor.mean_begin _ (After.imitate After.ideal F T N) _ _).trans
    ((Floor.mean_begin _ (After.front After.ideal F T N) _ (reseeded T N F B)).trans ?_))
  rw [opening, mean_bind]
  exact congrArg _ (funext fun y => (worth_reseeded _ B y.1 y.2).trans (Eq.symm (mean_map ..)))
/-- The layers below the table, over judge. -/
theorem judged_floor (rel : Bool) : let J := ((Floor.ofGame (judge rel)).bear (After.toStatic exactly)).bear (After.toInner exactly)
    ∃ μ : PMF (Sign.Given × J.σ), ∀ X, .ofReal ((judge rel).chance (fresh X)) = mean μ fun y => J.worth (X y.1) y.2 := by
  refine ⟨Floor.begin _ (After.toInner exactly) ((Floor.ofGame (judge rel)).begin (After.toStatic exactly)
    ((lazyT (judge rel).ν (Hop.raise ((judge rel).first ())) fun _ => none).map fun y => (y.1.1, y.1.2, y.2))), fun X => ?_⟩
  rw [← Floor.mean_begin, ← Floor.mean_begin, mean_map]
  exact Floor.chance_eq ..
theorem hosts : Hosts := fun T N E F c κ => by
  obtain ⟨μ, e⟩ := judged_floor c.late
  refine ⟨hosting F T N (fun _ => ringElement κ.ok) _ (Floor.bear_le _ _ (Floor.bear_le _ _ (Floor.bear_le _ _ fun _ _ => PMF.coe_le_one ..)))
      ((void_base c.late).bear _ fun _ s e => staged_blank (fun _ => by exact e) s) (core_memo _),
    opening F T N _ _ (Floor.begin _ (After.toCore exactly) μ), opening_fallen F T N, fun B => ?_⟩
  exact (e _).trans ((Floor.mean_begin _ (After.toCore exactly) μ _).trans (mean_opening F T N _ _ _ B))
end Graupel.Adaptive.Keygen.Back
