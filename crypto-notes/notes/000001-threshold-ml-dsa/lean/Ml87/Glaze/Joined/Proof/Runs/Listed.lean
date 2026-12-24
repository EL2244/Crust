import Ml87.Glaze.Joined.Proof.Honest.PoolRounds
import Ml87.Glaze.Joined.Proof.Runs.Desk
-- A copy of `Glaze.Joined.Proof.Runs.Listed` at the constants of ML-DSA-87.
/-! # The honest run over the argument: List, and rounds of the pool -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
variable {Γ : Setting} {X Z α : Type} (g : Table₂ Γ) (R : Rig Γ X) (J : Job Γ) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) (last : Party Γ.ρ)

/-- What a member draws at List: entries, the mask of its tie, its commitment and its secret. -/
abbrev Draw₃ := (Fin J.B.size → Item) × Four × Joined.Made × B32
instance : Nonempty (Draw₃ J) := ⟨default, 0, ⟨0, 0, ⟨0, 0, fun _ => none⟩, fun _ => none, ⟨0, 0, 0⟩, ⟨.leaf 0, 0⟩, [], 0⟩, 0⟩
def rooted (a : Draw₃ J) : Draw J := (a.1, a.2.1, (fun b => a.2.2.1.listed.1.getD b 0, a.2.2.1.listed.2), a.2.2.2)
def kappaOf (e : Fin J.B.size → Item) : Fin 128 → ℤ := ((numbered e 0).map fun e => (⟨e.1, 0, 0⟩ : Leaf)).elim 0 (·.entry.κ)
def drawOne (coins : ℕ → Quartet) (i : Party Γ.ρ) (x : X) : PMF (Draw₃ J × X) := (each _ fun _ => listed (Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i))).bind fun e =>
  (Common.unif Four).bind fun ν => (R (.commit J.id i J.B.K J.B.blocks (kappaOf J e, ν) (leavesOf J coins e)) x).bind fun r => (Common.unif B32).map fun s => ((e, ν, r.1, s), r.2)
def drawStep (coins : Party Γ.ρ → ℕ → Quartet) (i : Party Γ.ρ) : StateT X PMF (Draw₃ J) := fun x =>
  if i ∈ J.S then drawOne R J d (coins i) i x else .pure (Classical.arbitrary _, x)
/-- The draws of all members, in turn. -/
def drawAll (coins : Party Γ.ρ → ℕ → Quartet) (x : X) : PMF (J.S → Draw₃ J) := (each _ (drawStep R J d coins) x).map fun r i => r.1 i
def coins₃ (x : ℕ → Quartet) (i : Party Γ.ρ) : ℕ → Quartet := (sessionOf J last ∅ none fun _ => none).share x i + padsAt g J K i
variable {g R J d K last} {k : Public} {bad : Party Γ.ρ → Prop} {τ : Testing} {i : Party Γ.ρ} {Qa Qs : ℕ} {os : Proofs Γ} {z : Sess Γ} {x₀ : X}
theorem sum_coins₃ (hl : last ∈ J.S) (x q) : ∑ i ∈ J.S, coins₃ g J K last x i q = x q := by
  simpa [coinsOf, coins₃, ← Pi.zero_def, ← Prod.zero_eq_mk] using sum_coinsOf (g := g) (K := K) (δ := 0) hl x q
theorem move_one₃ {s tk x v} (fits : J.Fits Qa Qs) (some' : 0 < J.B.blocks) (hc : z J.id = some (sessionOf J last tk x v)) (hi : i ∈ J.S) (new : i ∉ tk)
    (h : Approved J k d K i s.1.1) (fresh : s.1.1.2.1.pools J.id = none) : move₃ (tell bad) g R os (.inr (.list J.id J.S J.B)) i s (z, x₀) =
    (x.elim (sessionOf J last tk x v).deal pure).bind fun x => (drawOne R J d (coins₃ g J K last x i) i x₀).map fun a =>
      let m := a.1.2.2.1
      let p : Round Γ := { first g J (coins₃ g J K last x i) (padsAt g J K i) i (a.1.1, a.1.2.1, 0, a.1.2.2.2) with own := ⟨m.listed.1, m.listed.2, g.G (.tossCommit J.id i a.1.2.2.2)⟩ }
      (((.listed p.own, none), ((seated g J 0 0 i s.1 (a.1.1, 0)).2.1, update s.1.2 J.id (some p)), update s.2.1 J.id J.B.K, update s.2.2 J.id (some m)),
        update z J.id (some (sessionOf J last (insert i tk) (some x) v)), a.2) := by
  have take : low₃ (tell bad) g R os i (.inr (.inl (.take J.id J.S J.B.bare))) ((s.2, none), z, x₀) = (x.elim (sessionOf J last tk x v).deal pure).map fun x =>
      (some ((sessionOf J last ∅ none fun _ => none).share x i), ((update s.2.1 J.id J.B.K, s.2.2), none), update z J.id (some (sessionOf J last (insert i tk) (some x) v)), x₀) := by
    rw [low₃_take]
    simp only [hc, Option.elim_some]
    rw [if_pos ⟨rfl, rfl, hi, new⟩, PMF.map_comp]; rfl
  rw [move₃, move_list (L := low₃ (tell bad) g R os) fits some' take hi h fresh]
  simp only [drawOne, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun e => congrArg (PMF.bind _) (funext fun ν => ?_)))
  rw [low₃_commit, PMF.bind_map, show (update s.2.1 J.id J.B.K, s.2.2).1 J.id = J.B.K from update_self ..]
  refine congrArg (PMF.bind _) (funext fun r => (PMF.map_comp ..).trans ?_)
  rw [PMF.map_comp]
  rfl
variable (D : Rigged J τ R)
/-- **List**: the values are dealt, and then each member draws and commits. -/
theorem round_list₃ (fits : J.Fits Qa Qs) (some' : 0 < J.B.blocks) (hl : last ∈ J.S) {st : Seats Γ} (hW : ∀ i ∈ J.S, Approved J k d K i (st i).1.1 ∧ (st i).1.1.2.1.pools J.id = none)
    (hc : z J.id = some (sessionOf J last ∅ none fun _ => none)) (free : D.toMarks.Fresh J x₀) :
    Cpl (fun r a => (∀ i : J.S, let p := first g J (coins₃ g J K last (padWith 0 a.1) i) (padsAt g J K i) i (rooted J (a.2 i))
        r.1 i = some (.listed p.own) ∧ Has J k d K i (a.2 i).1 p (r.2.2.1 i).1 ∧ Holding D i (p.κ, p.ν) (leavesOf J p.coins (a.2 i).1) p.own (r.2.2.1 i).2 r.2.2.2.2 ∧
        ∀ n, ((a.2 i).1 n).1.κ = Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i) ∧ ((a.2 i).1 n).1.d = 1) ∧
        (∃ tk, r.2.2.2.1 J.id = some (sessionOf J last tk (some (padWith 0 a.1)) fun _ => none)) ∧ D.toMarks.Fresh J r.2.2.2.2)
      (upper (tell bad) J.S g R (.round (.inr (.list J.id J.S J.B))) (os, st, z, x₀))
      ((each _ fun _ => J.B.line.quartet).bind fun x : Values J => (drawAll R J d (coins₃ g J K last (padWith 0 x)) x₀).map (x, ·)) := by
  refine Cpl.map_left ?_
  rw [each_early (stepBy _ J.S) (each _ fun _ => J.B.line.quartet) (fun x : Values J => (st, update z J.id (some (sessionOf J last ∅ (some (padWith 0 x)) fun _ => none)), x₀))
    _ none (· ∈ J.S) ⟨last, hl⟩ (fun i hi => ?_) fun i hi _ => if_neg hi]
  swap
  · simp only [stepBy, if_pos hi]
    rw [move_one₃ fits some' hc hi (notMem_empty _) (hW i hi).1 (hW i hi).2, ← PMF.map_bind]
    refine congrArg _ ((PMF.bind_map ..).trans (congrArg _ (funext fun x => ?_)))
    rw [move_one₃ fits some' (update_self ..) hi (notMem_empty _) (hW i hi).1 (hW i hi).2]
    simp only [update_idem, Option.elim_some]
    erw [PMF.pure_bind]; rfl
  refine Cpl.draw _ fun x _ => Cpl.map_right (Cpl.map_right ((cpl_each₄ _ _
    (fun n s t => s.2.2 = t ∧ D.toMarks.Fresh J t ∧ (∃ tk, s.2.1 J.id = some (sessionOf J last tk (some (padWith 0 x)) fun _ => none) ∧ ∀ j : Party Γ.ρ, n ≤ j → j ∉ tk) ∧
      ∀ j : Party Γ.ρ, n ≤ j → s.1 j = st j)
    (fun i y a s t => i ∈ J.S → let p := first g J (coins₃ g J K last (padWith 0 x) i) (padsAt g J K i) i (rooted J a)
      y.map (·.1) = some (.listed p.own) ∧ Has J k d K i a.1 p (s.1 i).1 ∧ Holding D i (p.κ, p.ν) (leavesOf J p.coins a.1) p.own (s.1 i).2 t ∧
      ∀ n, (a.1 n).1.κ = Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i) ∧ (a.1 n).1.d = 1)
    (fun i s t s' t' => (∀ j, j ≠ i → s'.1 j = s.1 j) ∧ D.toMarks.Keeps none t t') ?_
    (fun i j _ _ _ _ _ _ ne fr h hj => fr.1 j ne.symm ▸ ⟨(h hj).1, (h hj).2.1, (h hj).2.2.1.keep D fr.2, (h hj).2.2.2⟩)
    ⟨rfl, free, ⟨∅, update_self .., fun _ _ => notMem_empty _⟩, fun _ _ => rfl⟩).imp
      fun r a ⟨h, e, free, ⟨tk, hc, _⟩, _⟩ => ⟨fun i => e ▸ h i i.2, ⟨tk, hc⟩, e ▸ free⟩))
  rintro i ⟨s, z, _⟩ t ⟨rfl, free, ⟨tk, hc, new⟩, old⟩
  unfold stepBy drawStep
  split_ifs with hi
  swap
  · exact Coupled.pure ⟨fun h => (hi h).elim, ⟨rfl, free, ⟨tk, hc, fun j hj => new j (by omega)⟩, fun j hj => old j (by omega)⟩, fun _ _ => rfl,
      fun _ _ _ _ => id, fun _ => id, fun _ _ => id⟩
  obtain ⟨h, fresh⟩ := old i le_rfl ▸ hW i hi
  rw [move_one₃ fits some' hc hi (new i le_rfl) h fresh, Option.elim_some]
  erw [PMF.pure_bind, PMF.map_comp]
  refine Cpl.graph _ _ fun a ha => ?_
  simp only [drawOne, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ha
  obtain ⟨e, he, ν, -, ⟨m, t⟩, hm, sd, -, rfl⟩ := ha
  obtain ⟨onn, len, keeps⟩ := D.commit _ _ _ _ _ hm
  have nodes : List.ofFn (fun b : Fin J.B.blocks => m.listed.1.getD b 0) = m.listed.1 :=
    List.ext_getElem (by simpa using len.symm) fun n _ lt => by simp [List.getElem?_eq_getElem lt]
  rw [← pi_eq_each, PMF.mem_support_iff, pi_apply, prod_ne_zero_iff] at he
  refine ⟨fun _ => ?_, ⟨rfl, fun j hj => ⟨keeps.2.2 _ nofun (free j hj).1, fun b hb => keeps.2.2 _ nofun ((free j hj).2 b hb)⟩,
    ⟨_, update_self .., fun j hj m => (mem_insert.1 m).elim (fun e => by subst e; omega) (new j (by omega))⟩,
    fun j hj => (update_of_ne (fun e => by subst e; omega) ..).trans (old j (by omega))⟩, fun j ne => update_of_ne ne .., keeps⟩
  simp only [Function.comp, update_self, first, rooted, lineOf, nodes]
  exact ⟨rfl, ⟨⟨h.pub, h.approved, h.key, h.pair⟩, update_self .., fun n => if_pos rfl, update_self ..⟩, ⟨update_self .., m, update_self .., onn, rfl⟩,
    fun n => listed_spec (he n (mem_univ _))⟩
omit D
section Any
variable {V : Type} {bad : Teller Γ V}
/-- A round whose draws do not matter. -/
theorem upper_any {x} {st : Seats Γ} {z : V × X} (Pre : J.S → State₂ Γ × Kept → V × X → Prop) (Post : J.S → Said₃ Γ → State₂ Γ × Kept → V × X → Prop)
    (I : V × X → Prop) (Le : J.S → V × X → V × X → Prop)
    (one : ∀ (i : J.S) s z, I z → Pre i s z → ∀ r ∈ (move₃ bad g R (heard os x) x i s z).support, Post i r.1.1 r.1.2 r.2 ∧ I r.2 ∧ Le i z r.2)
    (keep : ∀ i j s z z', i ≠ j → Le i z z' → (Pre j s z → Pre j s z') ∧ ∀ y, Post j y s z → Post j y s z') (hI : I z) (hP : ∀ i : J.S, Pre i (st i) z) :
    Cpl (fun r _ => (∀ i : J.S, ∃ y, r.1 i = some y ∧ Post i (y, r.2.1 i) (r.2.2.1 i) r.2.2.2) ∧ I r.2.2.2) (upper bad J.S g R (.round x) (os, st, z)) (.pure ()) :=
  Cpl.map_left (((stepBy_cpl (fun _ => .pure ()) Pre (fun i _ => Post i) I Le (fun i s z a b => Cpl.of_left fun r hr _ => one i s z a b r hr)
    (fun i j s z z' ne le => ⟨(keep i j s z z' ne le).1, fun _ => (keep i j s z z' ne le).2⟩) (w := (st, z)) hI hP).trans (any _)).imp
    fun _ _ ⟨_, h, _⟩ => ⟨fun i => let ⟨y, e, p⟩ := h.1 i; ⟨y.1, by simp only [e, Option.map_some], by simpa only [e, Option.bind_some] using p⟩, h.2⟩)
/-- A round that leaves the session, the host and what the members keep. -/
theorem upper_still {x} {st : Seats Γ} {z : V × X} (Post : J.S → Said₂ Γ → State₂ Γ → Prop)
    (one : ∀ i : J.S, ∃ y s, move (low₃ bad g R (heard os x)) x i (st i).1 (((st i).2, none), z) = .pure ((y, s), ((st i).2, none), z) ∧ Post i y s) :
    Cpl (fun r _ => (∀ i : J.S, ∃ y, r.1 i = some y ∧ Post i y (r.2.2.1 i).1 ∧ (r.2.2.1 i).2 = (st i).2) ∧ r.2.2.2 = z) (upper bad J.S g R (.round x) (os, st, z)) (.pure ()) :=
  upper_any (fun i s _ => s = st i) (fun i y s _ => Post i y.1 s.1 ∧ s.2 = (st i).2) (· = z) (fun _ _ _ => True) (fun i s z a b r hr => by
    obtain ⟨y, s, e, h⟩ := one i
    rw [a, b, move₃, e, PMF.pure_map] at hr
    cases (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨⟨h, rfl⟩, rfl, trivial⟩) (fun _ _ _ _ _ _ _ => ⟨id, fun _ => id⟩) rfl fun _ => rfl
end Any
/-- Link, where the proof on the key block is drawn. -/
theorem next_link₃ {L : Low Γ Z} [Tabled g L] {id tr} {p : Round Γ} {z : Z} {secrets seed q key} (hq : q = linked g i p secrets seed) (hk : p.own.key = key) (h : p.step = 2) (opens : ∀ l ∈ p.set, g.G (.tossCommit id l (secrets l)) = (p.lines l).commit)
    (hs : seedOf₂ g tr id p secrets = seed) (opened : ∀ x y z, L (.inr (.inl (.open id x y))) z = .pure ((), z)) :
    lawWith L (p.next tr i (.link id secrets)) z = (L (.inr (.inr (.proveKey (id, i, key) ⟨seed, g.G (.tie seed i), q.tie⟩))) z).map fun r =>
      (if r.1 = true then some (.links ((List.range q.order.quartets).map q.link) q.tie, q) else none, r.2) := by
  subst hs hq hk
  simp only [Round.next]
  rw [lawWith_seq, reads_members (reads_still L z) (f := fun l => ora₂ (.tossCommit id l (secrets l))) (v := fun l => g.G (.tossCommit id l (secrets l))) fun _ _ => low_ora _,
    PMF.pure_bind, if_pos ⟨h, fun l hl => (if_pos hl).trans (opens l hl)⟩]
  simp only [lawWith_seq, low_ora, PMF.pure_bind, low_post]
  refine congrArg (PMF.bind _) (funext ?_)
  rintro ⟨_ | _, u⟩
  · rfl
  · rw [if_pos rfl, lawWith_seq, low_run, opened, PMF.pure_bind]; rfl

end Glaze.Game.Joined.Run
