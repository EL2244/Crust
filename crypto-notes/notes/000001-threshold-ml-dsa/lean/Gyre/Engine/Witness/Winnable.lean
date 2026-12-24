import Gyre.Engine.Proof.ProgressRun
import Gyre.Engine.Proof.LuckLog
import Gyre.Engine.Proof.Sum
import Gyre.Engine.Proof.Core
import Gyre.Engine.Witness.Controls
/-! # Control: a forger that may search for a signature wins the game -/
noncomputable section
namespace Gyre.Engine.Witness
open Common Gyre.Circuit Classical Finset Polynomial Progress
variable {p : Setup} {α : Type} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p}

/-- The result under fixed oracles can occur under lazy ones. -/
theorem val_occurs (g : Oracle p) (c : Act p Empty (fun _ => Unit) α) (T) (hT : ∀ z r, T z = some r → g (.inr z) = r) :
    ∃ T', (val g c, T') ∈ (lawWith (tableHost Ask.law) c T).support := by
  induction c generalizing T with
  | ret a => exact ⟨T, (PMF.mem_support_pure_iff _ _).2 rfl⟩
  | draw l k ih =>
    obtain ⟨T', h⟩ := ih l.support_nonempty.some T hT
    exact ⟨T', (PMF.mem_support_bind_iff _ _ _).2 ⟨_, l.support_nonempty.some_mem, h⟩⟩
  | ask x k ih =>
    rcases x with e | z
    · exact e.elim
    cases hz : T z with
    | some v =>
      obtain ⟨T', h⟩ := ih (g (.inr z)) T hT
      exact ⟨T', (PMF.mem_support_bind_iff _ _ _).2 ⟨(g (.inr z), T), by simp only [tableHost, hz, hT z v hz]; exact (PMF.mem_support_pure_iff _ _).2 rfl, h⟩⟩
    | none =>
      obtain ⟨T', h⟩ := ih (g (.inr z)) (Function.update T z (some (g (.inr z)))) fun z' r e => by
        by_cases ez : z' = z
        · subst ez; simpa using e
        · exact hT z' r (by rwa [Function.update_of_ne ez] at e)
      refine ⟨T', (PMF.mem_support_bind_iff _ _ _).2 ⟨(g (.inr z), _), ?_, h⟩⟩
      simp only [tableHost, hz]
      refine (PMF.mem_support_map_iff _ _ _).2 ⟨g (.inr z), ?_, rfl⟩
      rcases z with z | z <;> exact PMF.mem_support_uniformOfFintype _
theorem paths_val (g : Oracle p) {b} {c : Act p Empty (fun _ => Unit) α} {l P} (h : Luck.Paths b c l P)
    (hl : ∀ x ∈ l, x.2 = hashVal g x.1) : ∃ l', P (val g c) l' ∧ ∀ x ∈ l', x.2 = hashVal g x.1 := by
  induction c generalizing l with
  | ret a => exact ⟨l, h, hl⟩
  | draw q k ih => exact ih _ (h _) hl
  | ask x k ih =>
    rcases x with e | x | x
    · exact e.elim
    · refine ih _ (h (hashVal g x)) ?_
      split
      · exact hl
      · exact fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ rfl) (hl y)
    · exact ih _ (h _) hl
/-- If the hash never gives zero, no process reads the challenge zero. -/
theorem no_zero (g : Oracle p) (hg : ∀ x, hashVal g x ≠ 0) (c : Lead p α) : ¬ ZeroCoin (go H E ω g c blank).2 := by
  have key (c : Lead p α) (s : State p) (l) (hs : Luck.Logged (s, ()) l) (hl : ∀ x ∈ l, x.2 = hashVal g x.1) :
      ∃ l', Luck.Logged ((go H E ω g c s).2, ()) l' ∧ ∀ x ∈ l', x.2 = hashVal g x.1 := by
    induction c generalizing s l with
    | ret a => exact ⟨l, hs, hl⟩
    | draw q k ih => exact ih _ s l hs hl
    | ask x k ih =>
      obtain ⟨l', h1, h2⟩ := paths_val g (Luck.host_logged gyre H E ω x (s, ()) l hs) hl
      show ∃ l', Luck.Logged ((go H E ω g (call (R := fun _ => List Fq) x >>= k) s).2, ()) l' ∧ _
      rw [go_bind, go_call]
      exact ih _ _ l' h1 h2
  obtain ⟨l, h1, h2⟩ := key c blank [] (fun _ h => by cases h) (fun _ h => by cases h)
  rintro ⟨x, hx, h0⟩
  obtain ⟨V, W, e⟩ := List.append_of_mem h0
  rcases hM : x.members with _ | M
  · rw [(h1 x hx).1.1 hM] at h0; cases h0
  · exact hg _ (h2 _ (((h1 x hx).2 M hM).2 V 0 ⟨W, by rw [e]; simp⟩)).symm
theorem mean_ne_zero {β : Type} {l : PMF β} {f : β → ENNReal} {a} (ha : a ∈ l.support) (h : f a ≠ 0) : mean l f ≠ 0 :=
  fun e => mul_ne_zero ha h (ENNReal.tsum_eq_zero.1 e a)
variable (H E) in
/-- The coordinator leads a key generation, and then searches for a signature on `m` under the new key. -/
def searcher (J : Finset (Party p)) (m : Bytes) : Adversary p := (fun y =>
  let name : Name p := match outline H E (.keygen, Progress.listing J 0) J y.2.1 with
    | .store rho t _ => ⟨Progress.listing J 0, .dealt J y.1 :: y.2.1, rho, t⟩
    | _ => ⟨fun _ => none, [], 0, 0⟩
  (name, m, epsilon (Valid H (name.rho, E name.rho) name.t m))) <$> batchOf H E J 0 .keygen [] 23
attribute [local irreducible] keyPrepare keyFinish in
/-- Control: with no bound on its work, a forger wins with a positive chance, so the game's conditions can all be met. -/
theorem winnable (H E) (hp : Roomy p) (hu : ∀ n, p.used (some 0) n = p.used none n) : ∃ m NG, 0 < (World.plain H E).Pr (game gyre H E NG 0 (searcher H E (honest p) m)) := by
  obtain ⟨⟨Ψ, hΨ⟩, hF⟩ := Main.generates
  obtain ⟨o, k₀, hk₀, -⟩ := key_fits
  let k : KeyDraw := (fun _ => 4, fun _ => 4, fun _ => 0)
  have hκ := hΨ (fun _ => low) k
  rw [hk₀] at hκ
  obtain ⟨c, hc⟩ := realize hp.ok.1 fun y => nth (Ψ (fun _ => low, k)).1 (y - 2944)
  let rank (j : Party p) := #{i ∈ honest p | i < j}
  let ω : Coins p := fun n => ∑ i ∈ honest p, if rank i = n.val then c i else 0
  have lt {i j} (hi : i ∈ honest p) (h : i < j) : rank i < rank j :=
    card_lt_card ⟨fun a ha => mem_filter.2 ⟨(mem_filter.1 ha).1, (mem_filter.1 ha).2.trans h⟩,
      fun x => lt_irrefl i (mem_filter.1 (x (mem_filter.2 ⟨hi, h⟩))).2⟩
  have hω : ∀ i ∈ honest p, ω.of ((Progress.listing (honest p) 0 i).getD 0) = c i := fun i hi => by
    have : rank i < #(honest p) := card_lt_card ⟨filter_subset _ _, fun x => lt_irrefl i (mem_filter.1 (x hi)).2⟩
    have := hp.procs
    simp only [Progress.listing, if_pos hi, Option.getD_some, Coins.of, zero_add]
    refine (Gyre.Engine.nth_lt ω (rank i) (by omega)).trans ?_
    refine (sum_eq_single_of_mem i hi fun j hj ne => if_neg ?_).trans (if_pos rfl)
    rcases lt_or_gt_of_ne ne with h | h
    exacts [(lt hj h).ne, (lt hi h).ne']
  let g : Oracle p := fun | .inl e => e.elim | .inr (.inl _) => Ext.of 1 | .inr (.inr _) => 0
  have en : Enough (honest p) 0 := ⟨hp.ok, disjoint_compl_left, ⟨hp.quorum, hp.cap, hp.procs⟩, hp.key _,
    by rw [hu]; exact le_trans (by omega) (hp.key _), by omega⟩
  have spec := key_spec (H := H) (E := E) (ω := ω) (g := g) en [] 23 le_rfl (k := k.material) (by
    refine (congrArg (fun κ => (keyPrepare κ).run.2) (funext fun i => ?_)).trans (congrArg Prod.snd hκ)
    have := hc ω .keygen _ hω (2944 + i) (lt_of_lt_of_le (by have := i.2; omega) (hp.key _))
    rw [Nat.add_sub_cancel_left, nth_val] at this
    refine Eq.trans (congrArg (eval 0) (sum_congr rfl fun j hj => congrArg _ (congrArg (nth · _) (funext fun t => ?_)))) this
    simp only [rowPoly, batOf, whole, if_pos hj, header])
  obtain z | ⟨rho, t, s1, h1, h2, -, h4, h5, -⟩ := spec
  · exact (no_zero g (fun _ x => by simpa [Ext.of] using congrFun (show Ext.of (1 : Fq) = 0 from x) 0) _ z).elim
  set y := go H E ω g (batchOf H E (honest p) 0 .keygen [] 23) blank
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (y.2.said.filterMap fun x => match x.2.2 with
    | .vouch V => (match V.getLast? with | some (.message m) => some m | _ => none) | _ => none).toFinset
  refine ⟨m, y.2.born.length, ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)⟩
  rw [show (World.plain H E).env.law _ True = _ from game_mean _ _ _]
  obtain ⟨T, hT⟩ := val_occurs g ((searcher H E (honest p) m).serve (Progress.host H E ω) (blank, ())) (fun _ => none) nofun
  refine mean_ne_zero (a := ω) (PMF.mem_support_uniformOfFintype _) (mean_ne_zero (a := _)
    (by rw [real, law_aside]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, hT, rfl⟩) ?_)
  have e := go_map (H := H) (E := E) (ω := ω) (g := g) (s := blank) (fun y =>
    let name : Name p := match outline H E (.keygen, Progress.listing (honest p) 0) (honest p) y.2.1 with
      | .store rho t _ => ⟨Progress.listing (honest p) 0, .dealt (honest p) y.1 :: y.2.1, rho, t⟩
      | _ => ⟨fun _ => none, [], 0, 0⟩
    (name, m, epsilon (Valid H (name.rho, E name.rho) name.t m))) (batchOf H E (honest p) 0 .keygen [] 23)
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  rw [ind_pos]
  · exact one_ne_zero
  have e1' : (val g ((searcher H E (honest p) m).serve (Progress.host H E ω) (blank, ()))).1 = _ := e1
  have e2' : (val g ((searcher H E (honest p) m).serve (Progress.host H E ω) (blank, ()))).2.1 = y.2 := e2
  dsimp only
  rw [e1', e2']
  simp only [show (go H E ω g (batchOf H E (honest p) 0 .keygen [] 23) blank) = y from rfl, h1]
  rw [hF] at h2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  obtain ⟨j₀, hj₀⟩ : (honest p).Nonempty := card_pos.1 (by have := hp.ok.2.1.trans hp.quorum; omega)
  refine ⟨epsilon_spec (p := Valid H _ _ m) ?_, ⟨j₀, by rw [(h4 0 0 _ _ _ rfl).2 j₀ hj₀]; rfl⟩, ?_, le_rfl, h5.le⟩
  · have hs : Online.Short k.key := ⟨by simp [k, KeyDraw.key, Common.size], by simp [k, KeyDraw.key, Common.size]⟩
    obtain ⟨x, σ, h⟩ := Online.zero_accepted H (E k.2.2) hs 0 (muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) m)
    have := Online.passOut_valid (a := (k.2.2, E k.2.2)) hs (Online.forward hs Online.inRange_zero h).1
    rw [accepts_eq] at this
    exact ⟨σ, of_eq_true (by injection this)⟩
  · rintro ⟨w, B, M, V, h⟩
    obtain ⟨j, hj⟩ := card_pos.1 (Nat.pos_of_ne_zero fun e => by
      rw [e] at h; have := hp.ok.2.1; have := hp.ok.2.2.2; omega : 0 < #{j | (j, (Task.sign ⟨Progress.listing (honest p) 0,
        .dealt (honest p) y.1.1 :: y.1.2.1, k.2.2, image (E k.2.2) k.key⟩ w B, M), Statement.vouch (V ++ [.message m])) ∈ y.2.said})
    exact hm (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, (mem_filter.1 hj).2, by simp⟩))
/-- At 3 of 4 with one corrupt party. -/
theorem winnable_four (H E) : ∃ m NG, 0 < (World.plain H E).Pr (game gyre H E NG 0 (searcher H E (honest four) m)) :=
  winnable H E roomy_four fun _ => rfl
end Gyre.Engine.Witness
