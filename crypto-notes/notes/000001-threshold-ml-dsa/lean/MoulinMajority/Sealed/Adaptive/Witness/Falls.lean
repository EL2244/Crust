import MoulinMajority.Sealed.Adaptive.Witness
import MoulinMajority.Sealed.Adaptive.Proof.NodesStill
import MoulinMajority.Sealed.Adaptive.Proof.Inner.SessionsEarly
import MoulinMajority.Sealed.Adaptive.Same.Proof.Maps
import MoulinMajority.Sealed.Witness.Controls
import MoulinMajority.Sealed.Witness.Decodes
import MoulinMajority.Sealed.Witness.Eval
import MoulinMajority.Adaptive.Witness.Thief
import MoulinMajority.Adaptive.Witness.Tie.Game
import Common.Threshold.Refused.Proof.Counts
/-! # What falls show, the bound on falls, and the moves of the network -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Witness
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Still)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V} {o : Tables G}

/-! ## Steps draw nothing -/
theorem still_real (i : Party G) (keys hedge) (x : Want G) : Still (x.real i keys hedge) := by
  have a (x : Point G) : Still (at' x) := ⟨fun _ => trivial⟩
  have m {γ δ : Type} {f : γ → Prog (Oracle G) (Oracle.Ans G) δ} (h : ∀ c, Still (f c)) (l : List γ) : Still (l.mapM f) := ⟨noDraw_mapM (fun c => (h c).1) l⟩
  cases x with
  | ora z => exact ⟨fun _ => trivial⟩
  | hash | pub | runKey | tag => exact a _
  | nonce => exact (a _).bind fun _ => a _
  | seeds => exact (a _).bind fun _ => (a _).bind fun _ => a _
  | check | expects => exact (a _).map _
  | due => exact Still.map _ (m (fun _ => by exact a (.keyed _ (.mark ..))) _)
  | close l v s last b =>
    refine Still.bind (m (fun _ => by exact a (.keyed _ (.mark ..))) _) fun _ => Still.bind (m (fun _ => by exact a (.keyed _ (.mark ..))) _) fun _ => ?_
    cases last
    exacts [(Still.ret _).bind fun _ => (a _).bind fun _ => .ret _, Still.bind (m (fun _ => by exact a (.markHash ..)) _) fun _ => (a _).bind fun _ => .ret _]
theorem noDraw_step (D : Form G V) (i : Party G) (l keys hedge) (d : Desk G V) (x) : NoDraw ((d.step i D l x).via (Want.real i keys hedge)) :=
  ((still_desk i D l d x).via (still_real i keys hedge)).1
theorem noDraw_rerun (i s l) : NoDraw (rerun D i s l) := by
  unfold rerun; generalize ({} : Desk G V) = d
  induction l generalizing d with
  | nil => trivial
  | cons x l ih => rw [List.foldlM_cons]; exact noDraw_bind (noDraw_map _ (noDraw_step ..)) ih
variable (o D) in
/-- The step of machine i in the state s. -/
def stepOf (i : Party G) (s : Store G × Desk G V) (x : Command (types G V) ⊕ Order G V) : Said G × Desk G V :=
  eval o ((s.2.step i D s.1.1 x).via (Want.real i s.1.2.1 s.1.2.2))
theorem fixed_link (bad i) (p : Prog (Oracle G) (Oracle.Ans G) α) (z : (layered D).Shared) :
    fixed o ((onOracles p).serve ((layered D).link bad i) z) = (fixed o p).map (·, z) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, z) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact ih _
theorem fixed_step {g : Config (layered D)} {i run x} : fixed o ((model D).answer (.step i run x) g) = .pure
    (if ¬ g.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t) then (some ((stepOf D o i (g.state i) x).1, []),
      ⟨g.log.add (.step i run x (stepOf D o i (g.state i) x).1 []), update g.state i ((g.state i).1, (stepOf D o i (g.state i) x).2), g.shared⟩) else (none, g)) := by
  split_ifs with h
  · rw [Model.answer, if_pos ⟨h.1, trivial, h.2⟩, fixed_bind]
    show (PMF.bind (PMF.bind (PMF.pure ()) _) _) = _
    rw [PMF.pure_bind]
    show (PMF.bind (PMF.pure ()) _) = _
    rw [PMF.pure_bind, fixed_bind, fixed_link, fixed_map, fixed_eval o (noDraw_step ..), PMF.pure_map, PMF.pure_map, PMF.pure_bind]
    exact congrArg PMF.pure (by unfold stepOf; congr; exact Subsingleton.elim ..)
  · rw [Model.answer, if_neg fun u => h ⟨u.1, u.2.2⟩]; rfl
theorem answer_fall {g : Config (layered D)} {i} (h : ¬ g.log.Corrupt i) :
    (model D).answer (.corrupt i) g = pure (some (g.state i), { g with log := g.log.add (.corrupt i) }) := by rw [Model.answer, if_pos ⟨trivial, h⟩]
/-- A property that steps and falls keep holds on each path. -/
theorem kept_path {I : Config (layered D) → Prop} (fall : ∀ g i, I g → I { g with log := g.log.add (.corrupt i) })
    (step : ∀ g i run x, I g → ¬ g.log.Corrupt i → I ⟨g.log.add (.step i run x (stepOf D o i (g.state i) x).1 []),
      update g.state i ((g.state i).1, (stepOf D o i (g.state i) x).2), g.shared⟩) (p : Net D α) : ∀ g, I g → ∀ y ∈ outcomes o p g, I y.2 := by
  induction p with
  | ret a => intro g h y m; cases (PMF.mem_support_pure_iff ..).1 m; exact h
  | draw q k ih => intro g h y m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b g h y m
  | ask x k ih =>
    intro g h y m
    have m : y ∈ (fixed o ((model D).answer x g >>= fun r => (k r.1).serve (model D).answer r.2)).support := m
    rw [fixed_bind] at m
    obtain ⟨r, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    refine ih r.1 r.2 ?_ y m
    cases x with
    | oracle z => cases (PMF.mem_support_pure_iff ..).1 u; exact h
    | ideal _ x => exact x.elim
    | corrupt i =>
      cases (PMF.mem_support_pure_iff ..).1 u
      split_ifs; exacts [fall g i h, h]
    | step i run x =>
      rw [fixed_step] at u
      cases (PMF.mem_support_pure_iff ..).1 u
      split_ifs with c; exacts [step g i run x h c.1, h]
theorem swap (a b : Party G) : pairOf a b = pairOf b a := by rw [pairOf, pairOf, min_comm, max_comm]
theorem owners (l : Shares G) (i) : (mine l i).map (·.1) = l.map (·.1) := by
  rw [mine, List.map_map]; exact List.map_congr_left fun y _ => by dsimp only [comp]; split_ifs <;> rfl
theorem fallShows : FallShows := by
  refine fun G V D => ⟨fun g i => answer_fall, fun g i run x h => by rw [Model.answer, if_neg fun u => u.1 h], fun α o A y m => ?_⟩
  rw [play, fixed_bind] at m
  obtain ⟨⟨pub, state, C⟩, ms, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  have key := kept_path (o := o) (D := D) (I := fun g => (∀ i j, (g.state i).1.2.1 j = (g.state j).1.2.1 i) ∧
      (∀ i j, (g.state i).1.1.map (·.1) = (g.state j).1.1.map (·.1)) ∧ ∀ i, eval o (rerun D i (g.state i).1 (inputs g.log i)) = (g.state i).2)
    (fun g i h => ⟨h.1, h.2.1, fun j => by simpa [inputs, Log.add] using h.2.2 j⟩) (fun g i run x h _ => ?_) _ _ ?_ y m
  · refine fun i => ⟨key.1 i, by rw [fixed_eval o (noDraw_rerun ..), key.2.2], ?_⟩
    rintro c no P ⟨z, mz, ez⟩ ⟨j, hj, z', mz', ez', -⟩
    have e := congrArg (·[no]?) (key.2.1 i j)
    simp only [List.getElem?_map, Option.mem_def.1 mz, Option.mem_def.1 mz', Option.map_some, Option.some.injEq] at e
    exact hj ((ez.symm.trans (e.trans ez')) ▸ c)
  · have st (j) : (update g.state i ((g.state i).1, (stepOf D o i (g.state i) x).2) j).1 = (g.state j).1 := by
      by_cases u : j = i
      · subst u; rw [update_self]
      · rw [update_of_ne u]
    refine ⟨fun a b => by simp only [st]; exact h.1 a b, fun a b => by simp only [st]; exact h.2.1 a b, fun j => ?_⟩
    simp only [st]
    by_cases u : j = i
    · subst u
      have : inputs (g.log.add (.step j run x (stepOf D o j (g.state j) x).1 [])) j = inputs g.log j ++ [x] := by simp [inputs, Log.add]
      rw [this, update_self, rerun, List.foldlM_append, eval_bind, ← rerun, h.2.2]
      simp only [List.foldlM_cons, List.foldlM_nil, eval_bind, eval_map, eval_pure]; rfl
    · have : inputs (g.log.add (.step i run x (stepOf D o i (g.state i) x).1 [])) j = inputs g.log j := by simp [inputs, Log.add, Ne.symm u]
      rw [this, update_of_ne u]; exact h.2.2 j
  · have ms : (pub, state, C) ∈ (fixed o (_ >>= _)).support := ms
    rw [fixed_bind] at ms
    obtain ⟨⟨⟨v, keep⟩, z⟩, -, ms⟩ := (PMF.mem_support_bind_iff ..).1 ms
    obtain ⟨K, -, ms⟩ := (PMF.mem_support_bind_iff ..).1 ms
    obtain ⟨h, -, ms⟩ := (PMF.mem_support_bind_iff ..).1 ms
    cases (PMF.mem_support_pure_iff ..).1 ms
    have own (i) : (if i ∈ z.falls then (z.s.stored.filter (keep ·.2.1)).map fun y => (y.1, y.2.1, (0 : Vals)) else mine (z.s.stored.filter (keep ·.2.1)) i).map (·.1) =
        (z.s.stored.filter (keep ·.2.1)).map (·.1) := by
      split_ifs
      exacts [by rw [List.map_map]; rfl, owners ..]
    refine ⟨fun i j => congrArg K (swap i j), fun i j => (own i).trans (own j).symm, fun i => ?_⟩
    have : inputs (D := D) ⟨((z.s.stored.filter (keep ·.2.1)).map (·.2.1), v), z.falls.map .corrupt⟩ i = [] := by
      simp [inputs, List.filterMap_map]
    exact (congrArg (fun l => eval o (rerun D i _ l)) this).trans rfl

/-! ## Shares, and the bound on falls -/
theorem joined_curve (fit : G.Fit) {ρ : ℕ} {F : Finset (Party G)} (sub : F ⊆ G.members ρ) {f : ℕ} (many : f + 1 ≤ #F) {r : Row} {s : Pair} (rng : InRange s)
    {c : ℕ → Vals} (zero : c 0 = keyAndGram r s) {v : Party G → Vals} (h : ∀ j ∈ F, ∀ k < 2816, (v j k).1 = (curve f c (G.point j) k).1) : joined F v = s := by
  have e : MoulinMajority.through G.point F (fun j => curve f c (G.point j)) 0 = c 0 := by
    rw [through_curve (x := G.point) (s := F) ((fit.2 ρ).1.injOn.mono sub) (fun a _ => (fit.1 a).2) many]; simp [curve, sum_range_succ']
  have at' (k) (hk : k < 2816) : (MoulinMajority.through G.point F v 0 k).1 = (keyAndGram r s k).1 := by
    rw [← zero, ← e]
    simp only [MoulinMajority.through, Finset.sum_apply, Prod.fst_sum, Pi.smul_apply, smul_eq_mul, Prod.fst_mul]
    exact sum_congr rfl fun j m => by rw [h j m k hk]
  rw [← Adaptive.Witness.key_back r rng]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> have := k.2
  · exact congrArg ZMod.valMinAbs (at' k (by omega))
  · exact congrArg ZMod.valMinAbs (at' (1280 + k) (by omega))
theorem share_own (l : Shares G) (t : Task G) (i) : share (mine l i) t i = share l t i := by
  rw [share_mine]
  cases t with
  | keygen => rfl
  | batch S key K | reshare S key K =>
    simp only [share, State.share, List.find?_filter]
    congr 3; funext y
    by_cases u : y.1 = i <;> simp [u]
/-- The place of a share of party j. -/
theorem place_of {l : Shares G} {key : KeyInfo} {j v} (h : share l (.batch univ key 4) j = some v) : ∃ no : ℕ, l[no]? = some (j, key, v) := by
  simp only [share, State.share, Task.parties, mem_univ, if_true, Option.map_eq_some_iff] at h
  obtain ⟨⟨a, b, c⟩, e, rfl⟩ := h
  have u := List.find?_some e
  obtain ⟨rfl, rfl⟩ : a = j ∧ b = key := of_decide_eq_true u
  exact List.getElem?_of_mem (List.mem_of_find?_eq_some e)
theorem found_key {D : Form G Unit} {l key s} (h : Made D o l key s) {z : Config (layered D)} (pub : z.log.pub.1 = l.map (·.2.1)) {j}
    (st : (z.state j).1.1 = mine l j) (hj : ¬ z.log.Corrupt j) : ∃ no, fixed o (found (.key no s) z) = .pure True := by
  obtain ⟨f, v, -, sh⟩ := h.shared
  obtain ⟨no, e⟩ := place_of (sh j)
  refine ⟨no, ?_⟩
  show fixed o (z.log.pub.1[no]?.elim _ _) = _
  rw [pub, List.getElem?_map, e]
  exact congrArg PMF.pure (eq_true ⟨f, j, hj, _, by rw [st, mine, List.getElem?_map, e]; exact congrArg some (if_pos rfl), rfl, trivial⟩)
theorem serve_seq (p : Net D α) (k : α → Net D β) (g) : (p >>= k).serve (model D).answer g = p.serve (model D).answer g >>= fun r => (k r.1).serve (model D).answer r.2 :=
  Law.serve_bind ..
theorem eval_fall {g : Config (layered D)} {i} (h : ¬ g.log.Corrupt i) :
    eval o ((fall D i).serve (model D).answer g) = (some (g.state i), { g with log := g.log.add (.corrupt i) }) :=
  (eval_bind ..).trans (by rw [answer_fall h]; rfl)
theorem eval_each_fall {n : ℕ} (e : Fin n → Party G) (inj : Injective e) (F : Finset (Party G)) (g : Config (layered D)) (h : ∀ j, ¬ g.log.Corrupt (e j)) :
    ∃ w : List (Event (layered D)), eval o ((each n fun j => if e j ∈ F then fall D (e j) else pure none).serve (model D).answer g) =
      (fun j => if e j ∈ F then some (g.state (e j)) else none, { g with log := ⟨g.log.pub, w ++ g.log.events⟩ }) ∧
      ∀ x, x ∈ w ↔ ∃ j, e j ∈ F ∧ x = .corrupt (e j) := by
  induction n generalizing g with
  | zero => exact ⟨[], Prod.ext (Subsingleton.elim _ _) rfl, by simp⟩
  | succ n ih =>
    have ne (j : Fin n) : e j.succ ≠ e 0 := fun u => Fin.succ_ne_zero j (inj u)
    rw [each, serve_seq, eval_bind]
    by_cases c : e 0 ∈ F
    · obtain ⟨w, u, m⟩ := ih (fun j => e j.succ) (fun _ _ u => Fin.succ_injective _ (inj u)) { g with log := g.log.add (.corrupt (e 0)) }
        fun j u => (List.mem_cons.1 u).elim (fun u => ne j (by injection u)) (h _)
      refine ⟨w ++ [.corrupt (e 0)], ?_, fun x => ?_⟩
      · rw [if_pos c, eval_fall (h 0)]
        dsimp only
        rw [serve_seq, eval_bind, u]
        refine Prod.ext (funext fun j => ?_) (by simp [Log.add])
        refine Fin.cases (if_pos c).symm (fun _ => rfl) j
      · rw [List.mem_append, m, List.mem_singleton, Fin.exists_fin_succ, or_comm]; simp [c]
    · obtain ⟨w, u, m⟩ := ih (fun j => e j.succ) (fun _ _ u => Fin.succ_injective _ (inj u)) g fun j => h _
      refine ⟨w, ?_, fun x => ?_⟩
      · rw [if_neg c]
        show eval o ((_ >>= _ : Net D _).serve (model D).answer g) = _
        rw [serve_seq, eval_bind, u]
        refine Prod.ext (funext fun j => ?_) rfl
        refine Fin.cases (if_neg c).symm (fun _ => rfl) j
      · rw [m, Fin.exists_fin_succ]; simp [c]
/-- The machines of F fall, where none has fallen before. -/
theorem eval_fallAll (F : Finset (Party G)) (g : Config (layered D)) (h : ∀ j, ¬ g.log.Corrupt j) :
    ∃ w : List (Event (layered D)), eval o ((fallAll D F).serve (model D).answer g) =
      (fun j => if j ∈ F then some (g.state j) else none, { g with log := ⟨g.log.pub, w ++ g.log.events⟩ }) ∧ ∀ x, x ∈ w ↔ ∃ j ∈ F, x = .corrupt j :=
  eval_each_fall id injective_id F g h
theorem threshold_le (hG : Single G) : 3 ≤ G.threshold 0 ∧ G.threshold 0 ≤ G.n ∧ G.params 0 = .c32 := by
  obtain e | e := (hG.1.2 0).2.2
  · obtain ⟨-, all, pos, -⟩ := hG
    exact absurd (mem_univ (⟨0, pos⟩ : Party G)) (all.symm.trans e ▸ notMem_empty _)
  · rwa [hG.2.1, card_univ, Fintype.card_fin] at e
theorem pastBound : PastBound := by
  refine ⟨fun G V D w ρ h b => absurd (b.1 ρ) (not_le.2 h), fun G hG D o l key s h K hedge F hF => ?_⟩
  obtain ⟨w, e, m⟩ := eval_fallAll (o := o) F (opening D l K hedge) nofun
  obtain ⟨f, v, zero, sh⟩ := h.shared
  have run := MoulinMajority.Sealed.Seen.eval_mem o ((thief D key F).serve (model D).answer (opening D l K hedge))
  have js : joined F (fun i => ((if i ∈ F then some ((opening D l K hedge).state i) else none).bind fun y => share y.1.1 (.batch univ key 4) i).getD 0) = s :=
    joined_curve hG.1 (hG.2.1 ▸ subset_univ F) hF.ge f.1 zero fun j u k _ => by
      rw [if_pos u, Option.bind_some, show ((opening D l K hedge).state j).1.1 = mine l j from rfl, share_own, sh, Option.getD_some]
  rw [show eval o ((thief D key F).serve (model D).answer (opening D l K hedge)) = (s, ⟨⟨(opening D l K hedge).log.pub, w ++ (opening D l K hedge).log.events⟩,
    (opening D l K hedge).state, (opening D l K hedge).shared⟩) from (congrArg (Hop.eval o) (serve_seq ..)).trans ((eval_bind ..).trans (by rw [e]; exact Prod.ext js rfl))] at run
  have fl : fallen (D := D) ⟨(opening D l K hedge).log.pub, w ++ (opening D l K hedge).log.events⟩ = F := by
    ext j; simp [fallen, Log.Corrupt, opening, m]
  obtain ⟨j, hj⟩ : Fᶜ.Nonempty := by
    have := threshold_le hG
    rw [← card_pos, card_compl, Fintype.card_fin, hF, Setup.f]; omega
  refine ⟨_, run, fl, fun b => ?_, found_key h rfl (j := j) rfl fun c => mem_compl.1 hj (fl ▸ mem_filter.2 ⟨mem_univ _, c⟩)⟩
  have : #(G.members 0 ∩ fallen _) ≤ G.f 0 := b.1 0
  rw [hG.2.1, univ_inter, fl] at this
  omega

/-! ## A code that decodes -/
theorem single_ok (hG : Single G) : (G.static ∅).Ok := tie_ok.1 hG.1
theorem single_le (hG : Single G) : G.n ≤ 128 := by
  have := MoulinMajority.Packed.card_on_le (single_ok hG) 0
  rwa [show (G.static ∅).members 0 = univ from hG.2.1, card_univ, Fintype.card_fin] at this
theorem undoes (hG : Single G) : ∃ (W : MoulinMajority.Sealed.Wire (G.static ∅)) (dec : _) (W' : Wire G), W.Undoes dec ∧ Undoes W' (fun b => ((dec b).1.up, (dec b).2)) ∧
    ∀ t i past y, List.ofFn (W'.code t.up i (past.map (·.up)) (y.1.up, y.2)) = List.ofFn (W.code t i past y) := by
  obtain ⟨W, dec, h⟩ := MoulinMajority.Sealed.undoes (G := G.static ∅) (single_le hG)
  let F : MoulinMajority.Sealed.Form (G.static ∅) Unit := ⟨.ret ((), fun _ => false), fun _ _ => 0, W⟩
  refine ⟨W, dec, (F.up (.ret ((), fun _ => false))).wire, h, fun t i past x n s => ?_, (matches_up F _).code⟩
  have := h (t.down ∅) i (past.map (·.down ∅)) (x.1.down ∅, x.2) n s
  exact congrArg (fun y : MoulinMajority.Sealed.Inner (G.static ∅) => ((y.1.up, y.2) : Inner G)) this

/-! ## The moves of the network -/
section
variable (c : Course G V)
abbrev Few (p : Net D α) (n : ℕ) : Prop := Law.Calls (!·.isOracle) p n
theorem few_tell (i run x) : Few (tell D i run x) 1 := ⟨le_rfl, fun _ => trivial⟩
theorem few_point (x) : Few (point D x) 0 := ⟨le_rfl, fun _ => trivial⟩
theorem few_oracles {Q : Type} {R : Q → Type} (p : Prog Q R α) {r : (x : Q) → Net D (R x)} (h : ∀ x, Few (r x) 0) : Few (p.via r) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact calls_add (p := r x) (m := 0) (h x) ih
theorem few_hashing (p : X α) : Few (hashing D p) 0 := few_oracles p fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem few_each {f : Party G → Net D α} {n} (h : ∀ i, Few (f i) n) : Few (each G.n f) (n * G.n) := Nat.mul_comm .. ▸ calls_each h
theorem few_toAll (x) : Few (toAll D x) G.n := (one_mul G.n).le |> Law.calls_mono (few_each fun i => few_tell i 0 _)
theorem few_turn (x n) : Few (turn D c x n) G.n := by
  have tells {f : Party G → ℕ × (Command (types G V) ⊕ Order G V)} : Few (each G.n fun i => tell D i (f i).1 (f i).2) G.n := by
    simpa using few_each fun i => few_tell (D := D) i (f i).1 (f i).2
  have none {β : Type} {f : Party G → Net D β} (h : ∀ i, Few (f i) 0) : Few (each G.n f) 0 := by simpa using few_each h
  unfold turn; split_ifs
  · exact Law.calls_map.2 (tells (f := fun _ => (0, _)))
  · exact calls_le (few_point _) (fun _ => calls_le (few_point _) (fun _ => calls_le (few_point _) (fun _ =>
      calls_add (m := 0) (few_toAll _) fun _ => trivial) le_rfl) le_rfl) (by omega)
  · refine calls_le (none fun i => ?_) (fun _ => calls_le (few_hashing _) (fun _ => calls_add (m := 0) (n := G.n) ?_ fun _ => trivial) le_rfl) (by omega)
    · unfold opened; split
      exacts [trivial, Law.calls_map.2 (few_point _), trivial]
    · exact calls_le (none fun _ => few_point _) (fun _ => calls_le (few_point _) (fun _ => calls_add (m := 0) (few_toAll _) fun _ => trivial) le_rfl) (by omega)
  · exact Law.calls_map.2 (tells (f := fun _ => (1, _)))
  · exact Law.calls_map.2 (few_toAll _)
  all_goals exact Law.calls_map.2 (few_toAll _)
theorem few_before (T n) : Few (before D T n) (3 * G.n) := by
  refine few_each fun i => ?_
  have one {β : Type} {p : Net D β} (h : Few p 1) : Few (discard p) 1 := Law.calls_map.2 h
  have fl : Few (fall D i) 1 := ⟨le_rfl, fun _ => trivial⟩
  have last : Few (if T.stop i = some n then discard (tell D i 0 (.inr (.give 1 .stop))) else pure ()) 1 := calls_ite (one (few_tell ..)) trivial
  have mid : Few (if n = 2 ∧ i ∈ T.copied then discard (tell D i 0 (.inr (.copy 0 1))) >>= fun _ =>
      (if T.stop i = some n then discard (tell D i 0 (.inr (.give 1 .stop))) else pure ()) else
      (if T.stop i = some n then discard (tell D i 0 (.inr (.give 1 .stop))) else pure ())) 2 :=
    calls_ite (calls_add (one (few_tell ..)) fun _ => last) (Law.calls_mono last (by omega))
  exact calls_ite (calls_add (one fl) fun _ => mid) (Law.calls_mono mid (by omega))
theorem few_turns (T) : ∀ n, Few (turns D c T n) (4 * G.n * n)
  | 0 => trivial
  | n + 1 => calls_le (few_turns T n) (fun x => calls_add (few_before T n) fun _ => few_turn c x n) (le_of_eq (by ring))
theorem few_acting (z d) : Few (acting D z d) (1 * (!z.isOracle).toNat) := by
  cases z with
  | oracle z => exact ⟨le_rfl, fun _ => trivial⟩
  | ideal _ x => exact x.elim
  | corrupt i => exact Law.calls_map.2 ⟨le_rfl, fun _ => trivial⟩
  | step i run z =>
    rw [acting]; cases d i
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact Law.calls_map.2 (Law.calls_mono (few_oracles _ fun _ => ⟨le_rfl, fun _ => trivial⟩) (Nat.zero_le _))
theorem moves_le (h : c.N ≤ 30) (T) : Law.Calls (!·.isOracle) (network D c T) (160 * G.n) :=
  Law.calls_map.2 (Law.calls_mono (Threshold.Refused.Proof.calls_serve few_acting (calls_add (m := 0) (few_turns c T _) fun _ => few_hashing _) _)
    (by nlinarith))
end

/-! ## A message that stays shut -/
theorem fixed_at (x : Point G) : fixed o (at' x) = .pure (o (.inr x)) := rfl
theorem fixed_marks (f : α → Dig) (l : Label) (a b : α → Party G) (v : Dig) (x : List α) :
    fixed o (x.mapM fun j => at' (.keyed (f j) (.mark l (a j) (b j) v))) = .pure (x.map fun j => o (.inr (.keyed (f j) (.mark l (a j) (b j) v)))) :=
  MoulinMajority.Sealed.fixed_mapM o _ _ (fun j => fixed_at (.keyed (f j) (.mark l (a j) (b j) v))) x
theorem fixed_close (i keys hedge l v s) (last : Bool) (m : Bytes) : fixed o ((Want.close l v s last m).real i keys hedge) =
    let due := (others s i).map fun j => o (.inr (.keyed (keys j) (.mark l j i v)))
    .pure ((others s i).map fun j => o (.inr (.keyed (keys j) (.mark l i j v))),
      if last then ((others s i).zip due).map fun x => o (.inr (.markHash v x.1 i x.2)) else [],
      under (o (.inr (.cover l (total due) v i))) (List.replicate 48 0 ++ m)) := by
  rw [Want.real, fixed_bind, fixed_marks keys l (fun _ => i) (fun j => j), PMF.pure_bind, fixed_bind, fixed_marks keys l (fun j => j) (fun _ => i),
    PMF.pure_bind]
  cases last
  · rfl
  · simp only [if_true]
    rw [fixed_bind, MoulinMajority.Sealed.fixed_mapM o _ (fun x : Party G × Mark => o (.inr (.markHash v x.1 i x.2))) (fun x => fixed_at (.markHash v x.1 i x.2)), PMF.pure_bind]; rfl
theorem staysShut : StaysShut := by
  intro G o i keys hedge l v s last m m' len fits z
  let p := List.replicate 48 0 ++ m; let p' := List.replicate 48 0 ++ m'
  refine ⟨fun k => p'.getD k 0 ^^^ (p.getD k 0 ^^^ o z k), ?_⟩
  rw [fixed_close, fixed_close]
  generalize hy : (fun k : Fin (2 ^ 25) => p'.getD k 0 ^^^ (p.getD k 0 ^^^ o z k) : Oracle.Ans G z) = y
  have off (k u) : update o z y (.inr (.keyed k u)) = o (.inr (.keyed k u)) := update_of_ne (fun e => by cases Sum.inr.inj e) ..
  have off' (a b c d) : update o z y (.inr (.markHash a b c d)) = o (.inr (.markHash a b c d)) := update_of_ne (fun e => by cases Sum.inr.inj e) ..
  have due : ((others s i).map fun j => update o z y (.inr (.keyed (keys j) (.mark l j i v)))) =
      (others s i).map fun j => o (.inr (.keyed (keys j) (.mark l j i v))) := List.map_congr_left fun j _ => off ..
  have give : ((others s i).map fun j => update o z y (.inr (.keyed (keys j) (.mark l i j v)))) =
      (others s i).map fun j => o (.inr (.keyed (keys j) (.mark l i j v))) := List.map_congr_left fun j _ => off ..
  have hash (x : List (Party G × Mark)) : (x.map fun x => update o z y (.inr (.markHash v x.1 i x.2))) =
      x.map fun x => o (.inr (.markHash v x.1 i x.2)) := List.map_congr_left fun j _ => off' ..
  dsimp only
  rw [due, give, hash]
  refine congrArg (fun b => PMF.pure (_, _, b)) ?_
  refine Eq.trans ?_ (congrArg (under · _) (update_self z y o).symm)
  subst hy
  show under (o z) p = under _ p'
  have e : p.length = p'.length := by simp only [p, p', List.length_append, len]
  have le : p.length ≤ 2 ^ 25 := by rw [List.length_append, List.length_replicate]; exact fits
  refine List.ext_getElem (by simp only [under, List.length_mapIdx]; exact e) fun k h h' => ?_
  simp only [under, List.length_mapIdx] at h h'
  have lt : k < 2 ^ 25 := lt_of_lt_of_le h le
  simp only [under, List.getElem_mapIdx, Moulin.Engine.nth, dif_pos lt]
  rw [List.getD_eq_getElem _ _ h', List.getD_eq_getElem _ _ h, MoulinMajority.Sealed.xor_twice]
end MoulinMajority.Adaptive.Sealed.Witness
