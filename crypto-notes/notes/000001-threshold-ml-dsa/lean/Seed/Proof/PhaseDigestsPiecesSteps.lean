import Seed.Proof.PhaseDigestsPiecesReplay
/-! # Each step on digests is the image of the step on objects -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct Hs α β : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
  {kem : Kem Sd Cn EK DK Ct K} {x : Secrets F Bs Sd Cn EK f} {c : Code w.toCore Hs} {z : Oracles w.toCore} {e : Hashes w.toCore Hs}
  {h h' : In w.toCore Hs → Hs} {L L' : Finset (In w.toCore Hs)} {J J' : Finset Hs} {j : F} {m : Member F w.τ}

variable {v : Step → F → Option (Got F w.τ)}
variable (kem x c z e L j m v) in
/-- What the steps ask of the member, the delivery and the hashed inputs. -/
structure Sees : Prop where
  zero : (0 : F) ∉ w.base.committee
  inj : Set.InjOn e.1 L
  agrees : Agrees c L z e
  me : j ∈ w.base.committee
  held : ∀ i d, m.held i = some d →
    i ∈ w.base.committee ∧ BackP e.1 c L d.1 ∧ inId e.1 c (runOf (qO kem x z) m, i, d) ∈ L
  heard : Read e.1 c L j v
  run : .run (runOf (qO kem x z) m) ∈ L
  counted : inCounted e.1 c (countedOf (qO kem x z) m) ∈ L
  go : inGo e.1 c (countedOf (qO kem x z) m, (m.squares <|> decoded (qO kem x z) m v).getD 0) ∈ L

theorem dg_slices (u : Slot w.τ → F) : dgList h c .slice c.read' (fun l => (qO kem x z).slice
    (slices (active (qO kem x z) m) u l)) = fun l => h (.slice (slices (active (qO kem x z) m) u l)) :=
  dgList_plain (slices_plain sdiff_subset _)
theorem receive_deal {τ : Types} {q : Plan F τ} {H e m x i r} (a : receive q H e m x i = some r) :
    ∃ u, x .deal i = some (.deal r.1, u) := by
  unfold receive at a
  split_ifs at a
  all_goals split at a <;> first | (split_ifs at a <;> cases a <;> exact ⟨_, ‹_›⟩) | (cases a; exact ⟨_, ‹_›⟩) | cases a
theorem came_dg {d a u} : Came (qD kem x z e) d a u ↔ e.1 (.slice u) = d :=
  came_iff (q := qD kem x z e) fun _ t => Eq.symm t
theorem came_obj {d a u} : Came (qO kem x z) d a u ↔ u = d := came_iff (q := qO kem x z) fun _ t => Eq.symm t
theorem void_dg (hm : Tidy m) : void (qD kem x z e) (dgM e.1 c m) = dgOut e.1 c (void (qO kem x z) m) :=
  post_dg hm .decide (.decide none) _ _
theorem reveal_dg (hm : Tidy m) : reveal (qD kem x z e) ((gD kem x z e).env j) (dgM e.1 c m) =
    dgOut e.1 c (reveal (qO kem x z) ((gO kem x z).env j) m) := post_dg hm .reveal (.reveal _) _ _
theorem decoded_dg : decoded (qD kem x z e) (dgM e.1 c m) (dgV e.1 c v) = decoded (qO kem x z) m v :=
  congrArg (fun t => ((qO kem x z).decCol none t).map (trim (qO kem x z))) resultsIn_dg
theorem ite_out {p p' : Prop} {i : Decidable p} {i' : Decidable p'} (a : p' ↔ p) {u v : Out F w.τ} {u' v'}
    (b : p → u' = dgOut h c u) (d : ¬ p → v' = dgOut h c v) : @ite _ p' i' u' v' = dgOut h c (@ite _ p i u v) := by
  by_cases t : p
  · rw [if_pos t, if_pos (a.2 t), b t]
  · rw [if_neg t, if_neg (mt a.1 t), d t]
theorem bind_out {β : Type} (o : Option β) {u : β → Out F w.τ} {u'} (b : ∀ a, o = some a → u' a = dgOut h c (u a)) :
    o.bind u' = dgOut h c (o.bind u) := by
  cases o with
  | none => rfl
  | some a => exact b a rfl

variable (hs : Sees kem x c z e L j m v)
include hs
theorem Sees.tidy : Tidy m := fun i d a => ⟨fun b => hs.zero (b ▸ (hs.held i d a).1), (hs.held i d a).2.1.zero hs.zero⟩
theorem Sees.neat : Neat e.1 c L (countedOf (qO kem x z) m) := ⟨hs.run, fun i u a => by
  obtain ⟨d, b, rfl⟩ := Option.map_eq_some_iff.1 a
  exact ⟨(hs.held i d b).1, hs.run, (hs.held i d b).2⟩⟩
theorem Sees.receive (i : F) :
    receive (qD kem x z e) (mD kem x z e m) ((gD kem x z e).env j) (dgM e.1 c m) (dgV e.1 c v) i =
      (receive (qO kem x z) (mO kem x z m) ((gO kem x z).env j) m v i).map fun a => (dgD e.1 c a.1, a.2) := by
  unfold Phase.receive
  by_cases h1 : i ∉ active (qO kem x z) m
  · rw [if_pos h1, if_pos (show i ∉ active (qD kem x z e) (dgM e.1 c m) from h1)]; rfl
  rw [if_neg h1, if_neg (show ¬ i ∉ active (qD kem x z e) (dgM e.1 c m) from h1), dgV]
  rcases hx : v .deal i with _ | ⟨b, p, u⟩
  · rfl
  cases b with
  | deal d =>
    have e1 := sharing_dg (kem := kem) (x := x) (i := i) (s := x.1 (nameOf (qO kem x z) m) j) hs.agrees hs.run
    have e2 := checked_dg (kem := kem) (x := x) (i := i) hs.agrees hs.run (BackB.deal.1 (hs.heard.first _ _ _ hx).2.1)
    have e3 := part_test hs.inj hs.me hs.heard (mem_sdiff.1 (not_not.1 h1)).1 hx
    simp only [Option.map_some, dgB]
    by_cases h4 : i = j
    · rw [if_pos (show i = ((gO kem x z).env j).me from h4), if_pos (show i = ((gD kem x z e).env j).me from h4)]
      exact congrArg (fun t => some (dgD e.1 c d, some fun κ => (t κ i).1, true)) e1
    rw [if_neg (show ¬ i = ((gO kem x z).env j).me from h4), if_neg (show ¬ i = ((gD kem x z e).env j).me from h4)]
    by_cases h5 : p = d.1 j
    · rw [if_pos (show (qO kem x z).part p = d.1 ((gO kem x z).env j).me from h5),
        if_pos (show (qD kem x z e).part p = (dgD e.1 c d).1 ((gD kem x z e).env j).me from e3.2 h5)]
      exact congrArg (fun t => some (dgD e.1 c d, p.bind (t j (x.1 (nameOf (qO kem x z) m) j)), true)) e2
    · rw [if_neg (show ¬ (qO kem x z).part p = d.1 ((gO kem x z).env j).me from h5),
        if_neg (show ¬ (qD kem x z e).part p = (dgD e.1 c d).1 ((gD kem x z e).env j).me from mt e3.1 h5)]
      rfl
  | _ => rfl
theorem Sees.state :
    state (qD kem x z e) (mD kem x z e m) ((gD kem x z e).env j) (dgM e.1 c m) (dgV e.1 c v) =
      dgOut e.1 c (state (qO kem x z) (mO kem x z m) ((gO kem x z).env j) m v) := by
  unfold Phase.state post
  simp only [hs.receive]
  refine congrArg some (Prod.ext ?_ (congrArg some (Prod.ext rfl (Prod.ext ?_ rfl))))
  · simp only [dgM, Member.mk.injEq, true_and, and_true]
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩ <;>
      cases Phase.receive (qO kem x z) (mO kem x z m) ((gO kem x z).env j) m v i <;> rfl
  · refine congrArg (Body.state (τ := τ w.toCore Hs)) (funext fun i => ?_)
    beta_reduce
    cases ha : Phase.receive (qO kem x z) (mO kem x z m) ((gO kem x z).env j) m v i with
    | none => simp only [Option.map_none, Option.bind_none]
    | some a =>
      obtain ⟨u, h2⟩ := receive_deal ha
      simp only [Option.map_some, Option.bind_some]
      split_ifs
      · exact congrArg (fun t => some (a.2.1.isSome, t)) (dgId_of (a := (runOf (qO kem x z) m, i, a.1))
          ((BackB.deal.1 (hs.heard.first _ _ _ h2).2.1).zero hs.zero)).symm
      · simp only [Option.map_none]
theorem Sees.allSaid : AllSaid (qD kem x z e) (dgM e.1 c m) (dgV e.1 c v) ↔ AllSaid (qO kem x z) m v := by
  refine forall₂_congr fun i _ => and_congr_right fun _ => ?_
  have key : ∀ d, m.held i = some d → ∀ l, (∃ u a, (dgV e.1 c v) .state l = some (.state u, a) ∧ u i = some (true,
      (qD kem x z e).id (runOf (qD kem x z e) (dgM e.1 c m)) i (dgD e.1 c d))) ↔
      ∃ u a, v .state l = some (.state u, a) ∧ u i = some (true, (runOf (qO kem x z) m, i, d)) := fun d hd l => by
    have b := up_id (a := (runOf (qO kem x z) m, i, d)) hs.zero hs.inj hs.run (hs.held i d hd).2.1 (hs.held i d hd).2.2
    rw [show (qD kem x z e).id (runOf (qD kem x z e) (dgM e.1 c m)) i (dgD e.1 c d) = _ from
      (dgId_of (a := (runOf (qO kem x z) m, i, d)) (hs.tidy i d hd).2).symm]
    refine ⟨fun ⟨u, a, t, r⟩ => ?_, fun ⟨u, a, t, r⟩ => ⟨_, a, (got_iff hs.heard (hs.heard.first _ _ _ t).2.1).2 t,
      (entry_iff (fun _ _ => (hs.heard.first _ _ _ t).2.1.state) b).2 r⟩⟩
    obtain ⟨⟨b', a'⟩, t1, t2⟩ := Option.map_eq_some_iff.1 t
    cases b' <;> cases t2
    exact ⟨_, _, t1, (entry_iff (fun _ _ => (hs.heard.first _ _ _ t1).2.1.state) b).1 r⟩
  refine ⟨fun ⟨_, a, t⟩ => ?_, fun ⟨d, a, t⟩ => ⟨_, Option.mem_map_of_mem _ a, fun l hl => (key d a l).2 (t l hl)⟩⟩
  obtain ⟨d, a1, rfl⟩ := Option.map_eq_some_iff.1 a
  exact ⟨d, a1, fun l hl => (key d a1 l).1 (t l hl)⟩
theorem Sees.spread :
    spread (qD kem x z e) (dgM e.1 c m) (dgV e.1 c v) = dgOut e.1 c (spread (qO kem x z) m v) := by
  refine ite_out hs.allSaid (fun _ => ?_) fun _ => void_dg hs.tidy
  refine Eq.trans ?_ (post_dg (m := { m with values := some (valuesOf (qO kem x z) (active (qO kem x z) m) m.shares) })
    hs.tidy _ (.spread _) _ _)
  simp only [dgB]
  rw [dg_slices]
  rfl
theorem Sees.allCame : AllCame (qD kem x z e) ((gD kem x z e).env j) (dgM e.1 c m) (dgV e.1 c v) ↔
    AllCame (qO kem x z) ((gO kem x z).env j) m v := by
  refine forall₂_congr fun i hi => ⟨fun ⟨u, a, r, t, s⟩ => ?_, fun ⟨u, a, r, t, s⟩ =>
    ⟨_, a, r, (got_iff hs.heard (hs.heard.first _ _ _ t).2.1).2 t,
      came_dg.2 ((slice_test hs.inj hs.me hs.heard (mem_sdiff.1 hi).1 t).2 (came_obj.1 s))⟩⟩
  obtain ⟨⟨b', a'⟩, t1, t2⟩ := Option.map_eq_some_iff.1 t
  cases b' <;> cases t2
  exact ⟨_, _, _, t1, came_obj.2 ((slice_test hs.inj hs.me hs.heard (mem_sdiff.1 hi).1 t1).1 (came_dg.1 s))⟩
theorem Sees.gather : gather (qD kem x z e) ((gD kem x z e).env j) (dgM e.1 c m) (dgV e.1 c v) =
    dgOut e.1 c (gather (qO kem x z) ((gO kem x z).env j) m v) := by
  refine Eq.trans (congrArg (fun t => post (qD kem x z e) (dgM e.1 c m) .gather (.gather t)) ?_)
    (post_dg hs.tidy _ (.gather _) _ _)
  by_cases t : AllCame (qO kem x z) ((gO kem x z).env j) m v
  · rw [if_pos (by exact hs.allCame.2 t), if_pos (by exact t)]
    refine congrArg some (Prod.ext ((congrArg ((qD kem x z e).read _) headsIn_dg).trans (read_dg hs.tidy _)) ?_)
    refine congrArg (result (τ := w.τ) (active (qO kem x z) m)) (funext fun i => ?_)
    rw [dgV]
    cases v .spread i <;> rfl
  · rw [if_neg (by exact mt hs.allCame.1 t), if_neg (by exact t), Option.map_none]
theorem Sees.voids : votes (qD kem x z e) (dgM e.1 c m) (dgV e.1 c v) none = votes (qO kem x z) m v none :=
  votes_dg hs.heard back_none
theorem Sees.follow : follow (qD kem x z e) ((gD kem x z e).env j) (dgM e.1 c m) (dgV e.1 c v) =
    dgOut e.1 c (follow (qO kem x z) ((gO kem x z).env j) m v) := by
  unfold Phase.follow
  rw [hs.voids, decoded_dg]
  refine ite_out Iff.rfl (fun _ => reveal_dg hs.tidy) fun _ => ?_
  have k := hs.go
  rw [show (dgM e.1 c m).values = m.values from rfl, show (dgM e.1 c m).squares = m.squares from rfl]
  generalize (m.squares <|> decoded (qO kem x z) m v) = o at k ⊢
  have tidy := hs.tidy
  rcases hv : m.values with _ | a
  · rfl
  rcases o with _ | s
  · rfl
  have b : BackB e.1 c L (.decide (some (countedOf (qO kem x z) m, s))) :=
    congrArg (fun t => Body.decide (τ := w.τ) (some t))
      (up_go hs.zero hs.inj (a := (countedOf (qO kem x z) m, s)) hs.neat hs.counted k)
  dsimp only
  rw [← hv]
  refine ite_out ?_ (fun _ => post_dg (m := { m with squares := some s, went := true }) tidy _ (.digits _) _ _)
    fun _ => rfl
  rw [go_dg hs.tidy]
  exact iff_of_eq (congrArg (_ ≤ ·) (votes_dg hs.heard b))
theorem Sees.decide : decide (qD kem x z e) ((gD kem x z e).env j) (dgM e.1 c m) (dgV e.1 c v) =
    dgOut e.1 c (decide (qO kem x z) ((gO kem x z).env j) m v) := by
  unfold Phase.decide
  rw [decoded_dg]
  cases decoded (qO kem x z) m v with
  | some s =>
    refine Eq.trans ?_ (post_dg (m := { m with squares := some s }) hs.tidy _ (.decide (some _)) _ _)
    dsimp only
    rw [go_dg hs.tidy]
    rfl
  | none =>
    refine ite_out (and_congr Iff.rfl (exists_congr fun _ => and_congr Iff.rfl ?_)) (fun _ => hs.follow) fun _ =>
      void_dg hs.tidy
    exact Option.map_eq_none_iff
theorem Sees.spreadKeys : spreadKeys (qD kem x z e) ((gD kem x z e).env j) (dgM e.1 c m) (dgV e.1 c v) =
    dgOut e.1 c (spreadKeys (qO kem x z) ((gO kem x z).env j) m v) := by
  refine Eq.trans (congrArg (fun t => ((qO kem x z).decDigits t).bind _) digitsIn_dg)
    (bind_out _ fun W _ => bind_out m.values fun a _ => bind_out m.squares fun s _ => ?_)
  refine Eq.trans ?_ (post_dg (m := { m with digits := some (W 0) }) hs.tidy _ (.spreadKeys _) _ _)
  simp only [dgB]
  rw [show ((gD kem x z e).env j).tails = ((gO kem x z).env j).tails from rfl]
  cases ((gO kem x z).env j).tails with
  | none => rfl
  | some t =>
    simp only [Option.map_some, Option.getD_some]
    rw [dg_slices]
    rfl
theorem Sees.keySlices : keySlicesIn (qD kem x z e) ((gD kem x z e).env j) (dgM e.1 c m) (dgV e.1 c v) =
    keySlicesIn (qO kem x z) ((gO kem x z).env j) m v := by
  funext i
  show (if i ∈ active (qO kem x z) m then _ else _) = if _ then _ else _
  split_ifs with hi
  swap
  · rfl
  rw [dgV]
  rcases t : v .spreadKeys i with _ | ⟨b, p, u⟩
  · rfl
  rcases b with _ | _ | _ | _ | _ | _ | _ | _ | (_ | d) | _ | _ | _ <;> try rfl
  rcases u with _ | u
  · rfl
  simp only [Option.map_some, dgB, Option.filter_some]
  exact if_congr (by
    simp only [decide_eq_true_eq]
    exact keys_test hs.inj hs.me hs.heard (mem_sdiff.1 hi).1 t) rfl rfl
theorem Sees.gatherKeys : gatherKeys (qD kem x z e) ((gD kem x z e).env j) (dgM e.1 c m) (dgV e.1 c v) =
    dgOut e.1 c (gatherKeys (qO kem x z) ((gO kem x z).env j) m v) := by
  have e1 : (qD kem x z e).decCol (dgM e.1 c m).squares (keySlicesIn (qD kem x z e) ((gD kem x z e).env j) (dgM e.1 c m)
      (dgV e.1 c v)) = (qO kem x z).decCol m.squares (keySlicesIn (qO kem x z) ((gO kem x z).env j) m v) :=
    congrArg ((qO kem x z).decCol m.squares) hs.keySlices
  refine ite_out (and_congr Iff.rfl (iff_of_eq (congrArg (· = none) e1))) (fun _ => rfl) fun _ => ?_
  exact (congrArg (fun t => post (qD kem x z e) (dgM e.1 c m) .gatherKeys (.gatherKeys (t.map (· 0)))) e1).trans
    (post_dg hs.tidy _ (.gatherKeys _) _ _)
theorem Sees.show : «show» (qD kem x z e) (dgM e.1 c m) (dgV e.1 c v) = dgOut e.1 c («show» (qO kem x z) m v) :=
  Eq.trans (congrArg (fun t => ((qO kem x z).decCol m.squares t).bind _) keyResultsIn_dg)
    (bind_out _ fun W _ => bind_out m.squares fun _ _ => bind_out m.digits fun _ _ =>
      post_dg (m := { m with opened := some (listOf W) }) hs.tidy _ (.show _) _ _)
theorem Sees.lacking (s : Step) : Lacking (qD kem x z e) ((gD kem x z e).env j) (dgM e.1 c m) (dgV e.1 c v) s ↔
    Lacking (qO kem x z) ((gO kem x z).env j) m v s := by
  refine exists_congr fun i => and_congr_right fun hi => ?_
  rw [dgV]
  rcases t : v s i with _ | ⟨b, p, u⟩
  · rfl
  have st := (hs.heard.first _ _ _ t).1
  cases b <;> cases st <;> try rfl
  · exact not_congr (part_test hs.inj hs.me hs.heard (mem_sdiff.1 hi).1 t)
  · exact not_congr (came_dg.trans ((slice_test hs.inj hs.me hs.heard (mem_sdiff.1 hi).1 t).trans came_obj.symm))
end Seed.Phase.Real
