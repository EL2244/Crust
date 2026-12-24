import MoulinUnaided.Proof.EngineWitness.PathCells
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredNetState
import MoulinUnaided.Proof.Whole.Committees.PlayLowKey
open Common MoulinUnaided.Box MoulinUnaided.Whole.PadLayer MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Wit
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Box.Calm MoulinUnaided.Layout MoulinUnaided.Proof.Names MoulinUnaided.Join
open MoulinUnaided.Box.Wit (key1 signs1 block0 made_member sum_first spread lift)
open Shared.Games
open Moulin.Engine (Task)
variable {G : Setup} {f : Party G → MoulinUnaided.Layout.Out → Fp}
variable {z} {h : Party G} {e : Entered G} {V : View} {s : MoulinUnaided.Box.State G} {key : StoredShare} {k : Pair} {ρ no : ℕ} {rid : Dig}
theorem born_apart (hG : G.Ok) (hC : Disjoint (G.on ρ) G.C) (hh : h ∈ G.on ρ) (E : Entry z pattern ⟨.make ρ⟩ h e V) (hs : s.made < G.R) :
    ∃ f s₀ qm ω, MoulinUnaided.Join.enter rid e s = pure (some f, s₀) ∧ Calm.Born s₀ s.runs.length s.made ρ rid f key1 qm ω 0 ∧
      s₀.runs.length = s.runs.length + 1 ∧ s₀.batches = s.batches ∧ s₀.reshares = s.reshares ∧ s₀.requests = s.requests ∧ s₀.met = s.met := by
  obtain ⟨e1, e2, e3, e4⟩ := E.task
  obtain ⟨ε, x, tk, β, qm, β', t₁, t₂, t₃, f1, f2, f3⟩ := made_form E.true.1 hG E.signs.squares (E.true.2 (e2 ▸ nofun)) e2 e3
  have Δ (p) : V.sh (.Δ p) = _ := E.true.1.2 (.inr (.Δ p)) ⟨e2, nofun⟩
  have key : keyOf ε = key1 := by
    rw [← Wit.key_one']
    refine modP_inj (Alg.inRange_keyOf _) (Alg.inRange_keyOf _) ?_
    have a : Auth.v (fun p => (cellsOf z V.k).φ V.k () (Auth.of V.v (alpha .tag) V.tags p)) = MoulinUnaided.Box.plain (G.cls ρ).row (keyOf ε) :=
      congrArg Auth.v (funext fun p => sub_left_inj.1 (((map_sub ..).symm.trans (Δ p).symm).trans (congrFun f1 p)))
    have b := congrArg KeyVec.s a
    rw [MoulinUnaided.Box.plain, Alg.s_of] at b
    have tr (i : Trit) : (cellsOf z V.k).φ V.k () (V.trit i) = if i = (.inl 0, 0) then 1 else 0 := by
      have v : (cellsOf z V.k).val () (.source i) = if i = (.inl 0, 0) then unity else 1 := by
        show z ((placing V.k).spot _) = _
        rw [show V.k = .keygen from e2]; exact E.sources i
      have o3 : unity ^ 3 = 1 := by unfold unity; decide +kernel
      have og : unity - unity ^ 2 ≠ 0 := by unfold unity; decide +kernel
      have y : V.sh (.cube i) = 1 := by
        rw [show V.sh (.cube i) = _ from E.true.1.2 (.inr (.cube i)) ⟨e2, nofun⟩, View.told, cube_eq E.signs.aux e2, v]
        split_ifs; exacts [o3, one_pow 3]
      have a := φ_name (cellsOf z V.k) (k := V.k) (x := .source i) e2 ()
      have q := φ_prod (cellsOf z V.k) (k := V.k) (p := .sq i) ⟨e2, e2⟩ ()
      simp only [Pr.sides] at q
      rw [View.trit, y, cubeRoot, one_pow, inv_one, one_pow, one_smul, one_smul, map_smul, map_sub, q, a, v, smul_eq_mul]
      split_ifs
      exacts [by rw [← sq, inv_mul_cancel₀ og], by rw [mul_one, sub_self, mul_zero]]
    rw [← b, Wit.key_one', show modP key1 = keyOn fun i : Trit => (cellsOf z V.k).φ V.k () (V.trit i) from by
      simp only [tr]
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [modP, key1, keyOn]]
    refine Eq.trans (map_s ((cellsOf z V.k).φ V.k ()) V.v).symm ?_
    rw [show V.v = .of V.s V.gm from if_pos e2, Alg.s_of]
    simp only [View.s, keyOn, Prod.map, map_smul, map_add, comp_def]
  rw [key] at f1 f2 f3
  have M := move_shared E.sum f2
  have T : TeeShared (G.on ρ) (fun j => teeFrom V.sh (unlisted (e.shares j))) (G.cls ρ).row key1 qm :=
    ⟨⟨_, _, shared_row E.sum (congrArg (·.bits) f3)⟩, fun i => ⟨_, _, shared_row E.sum (congrArg (·.tz i) f3)⟩⟩
  have en : MoulinUnaided.Join.enter rid e s = pure (s.addKeygen ρ rid True (fun j => ((madeOf e).1 j, upMv (e.given j).2)) (madeOf e).2
      fun j => ((madeOf e).2 j).1.sent (Least (G.on ρ) j) (upMv (e.wide j))) := by
    rw [MoulinUnaided.Join.enter, e1, if_pos (by exact hs)]
  have held := Wit.keep_held (s := s) True fun j => ((madeOf e).1 j, upMv (e.given j).2)
  have mem := (PMF.mem_support_pure_iff _ (s.addKeygen ρ rid True (fun j => ((madeOf e).1 j, upMv (e.given j).2)) (madeOf e).2
    fun j => ((madeOf e).2 j).1.sent (Least (G.on ρ) j) (upMv (e.wide j)))).2 rfl
  refine ⟨_, _, qm, _, en, ⟨List.getElem?_concat_length, ⟨_, _, _, _, _, M, T, fun j hj => (made_member mem hj).trans (by
      rw [madeOf, e4]), congrArg (Item.sums _ _) ((add_zero _).trans ((sum_first _ _ _).trans ?_))⟩, ⟨tk, ?_⟩, ?_⟩,
    List.length_append, rfl, rfl, rfl, rfl⟩
  · rw [show (Run.keygen s.made ρ rid).parties \ G.C = G.on ρ from honest_of hC, madeOf, e4]
    exact E.sent hh M
  · refine (onCurve_const hG _).congr rfl fun j hj => (congrArg (·.1) (congrFun held j)).trans (funext fun p => ?_)
    show upPlaces (e.given j).1 (.inl p) + unlisted e.told (Lab.Δ p) = _
    rw [e4, (E.given j (mem_sdiff.1 hj).1).1, congrFun f1 p, Pi.sub_apply, View.base,
      φ_name _ (by rw [e2]; exact .inl rfl)]
    exact add_sub_cancel _ _
  · exact curved_zero hG fun j hj => (congrArg (·.2) (congrFun held j)).trans (by rw [(E.given j hj).2]; rfl)
end Moulin.Proof.Wit

namespace Moulin.Proof.Late.Wit.Few
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Box.Wit (key1 ones)
open Moulin.Proof.Wit (calm_path enter_made born_apart strOf cells cells_sign lives_one no_wrap pattern)
variable {G : MoulinUnaided.Box.Setup} {k : Kit G} {ρ₀ : ℕ} {dr : MoulinUnaided.Whole.Pairwise.Drawn k.N}
theorem two_le (ok : G.Ok) (ht : (task (G := G) ρ₀).Ok) : 2 ≤ #(G.on ρ₀) := (ok.2 ρ₀).2.1.trans (ht.1 ρ₀ rfl)
theorem good_of (ok : G.Ok) (ht : (task (G := G) ρ₀).Ok) (hC : Disjoint (G.on ρ₀) G.C) (hn : #(G.on ρ₀) ≤ k.nb)
    (cap : ∀ i j, 0 < k.N.cap i j) (hk : ∀ a, k.K.key (dr.pk a))
    (hc : ∀ s, k.K.ct (dr.table s).1 ∧ k.K.dec (dr.sk (k.N.host s.receiver)) (dr.table s).1 = (dr.table s).2) :
    ∃ sl, Good k ρ₀ dr sl := by
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.1 (two_le ok ht)
  refine ⟨fun j i => if c : j ∉ G.C ∧ i ∉ G.C ∧ j ≠ i then ⟨⟨(j, i), c⟩, ⟨0, cap j i⟩⟩ else
      ⟨⟨(a, b), disjoint_left.1 hC ha, disjoint_left.1 hC hb, ne⟩, ⟨0, cap _ _⟩⟩,
    by rw [old_new, union_self]; exact hC, hn, hk, hc, fun j hj i hi u hu => ?_⟩
  have a : j ∉ G.C ∧ i ∉ G.C ∧ j ≠ i :=
    ⟨disjoint_left.1 hC hj, disjoint_left.1 hC (mem_all.1 (mem_erase.1 hi).2), (mem_erase.1 hi).1.symm⟩
  simp only [Notes.slot, hu, dif_pos a]
  exact dif_pos ⟨a, cap j i⟩
theorem stored_state (ok : G.Ok) (ht : (task (G := G) ρ₀).Ok) (hR : 0 < G.R) (hc : 0 < G.coins) (K) {sl} (g : Good k ρ₀ dr sl)
    (OK : (y : Box.Ora) → y.Ans) (hA : ∀ r, OK (.a r) = ones) : let s := strOf Wit.cells G
    ∃ vals : Echo → Val (E G), ∃ no, ∀ OG : Point (E G) → Val (E G), (∀ x n, OG (x, n, 0) = vals n) →
      ∃ cs L X z key a s₀, Goes K dr OK OG s (zero K) (empty k) z X ∧ Beyond k ρ₀ dr sl cs L X ∧
        (∀ j ∈ G.on ρ₀, (j, no, a) ∈ X.b.names) ∧ recOf no = key ∧ (∀ d, z.2.2.2.pads d = none) ∧
        Wrote ρ₀ OK s₀ (inside z) key key1 ∧ s₀.stored = [] ∧ s₀.reports = [] ∧ s₀.fair = [0] ∧ s₀.runs.length = 1 ∧
        s₀.batches = 0 ∧ s₀.reshares = 0 ∧ s₀.requests = [] ∧ s₀.met = 0 := by
  intro s
  obtain ⟨h, hh⟩ : (G.on ρ₀).Nonempty := card_pos.1 (two_pos.trans_le (two_le ok ht))
  obtain ⟨a, out, mem, ho, en⟩ := calm_path (z := Wit.cells) (σ := pattern) ok ht hh k.nb (cells_sign (by simp [MoulinUnaided.Layout.kindOf]))
    ⟨fun _ _ _ => rfl, Wit.cells_source⟩
  obtain ⟨vals, e, he, go⟩ := gateOpens _ k ρ₀ K dr sl OK s a out ok ht hc g mem ho
  obtain ⟨V, E₀⟩ := en e he
  obtain ⟨f, s₀, qm, ω, ent, B, a1, a2, a3, a4, a5⟩ := born_apart (s := .init) (rid := ridAt k ρ₀) ok g.apart hh E₀ hR
  obtain ⟨b1, b2, b3⟩ := enter_made E₀.task.1 hR ent
  have gen : s₀.runs.getLast? = some (.keygen 0 ρ₀ (ridAt k ρ₀)) := by rw [List.getLast?_eq_getElem?, a1]; exact B.run
  let rho := rhoOf (omegaOf (Wit.valW ω))
  refine ⟨vals, Function.invFun recOf ⟨0, 0, ρ₀, rho, reduced (Proof.opened (OK (.a rho)) key1 qm), 0, key1.1 - 0⟩,
    fun OG hG => ?_⟩
  obtain ⟨y, p, w, hp, hw⟩ : ∃ y p, Walk OK (MoulinUnaided.Whole.PadLayer.enter true (ridAt k ρ₀) e ⟨(.init, []), fun _ => none, 0⟩) (some y, p) ∧
      p.pads = (fun _ => none) ∧ p.w.1 = s₀ := by
    rw [MoulinUnaided.Whole.PadLayer.enter, ent]
    exact ⟨_, _, (Walk.unif 0).map _, rfl, shared_gen gen _⟩
  obtain ⟨X, cs, π, hB, st₁⟩ := go OG hG y _ (w.map _)
  have ins : inside ((MoulinUnaided.Whole.BaseLayer.side k.pk).refinal (task (G := G) ρ₀).old π (K, (zero K).2.1, (zero K).2.2.1, p)).2 = s₀ :=
    (congrArg (shared · _) hw).trans (shared_gen gen _)
  obtain ⟨L, X', z', key, no, a', st₂, hB', pads, wr, hno, rfl, named⟩ := key_steps (K := K) (OK := OK) (OG := OG) (s := s) netPasses g ok
    ⟨_, hh⟩ (ins.symm ▸ B) (Wit.key_one' ▸ Alg.inRange_keyOf _) (by rw [hA]; exact lives_one _ qm) (no_wrap _) hB
  exact ⟨cs, L, X', z', key, a', s₀, st₁.trans st₂, hB', named, hno, fun d => congrFun (pads.trans hp) d, ins ▸ wr, b1, b2, b3,
    a1, a2, a3, a4, a5⟩
end Moulin.Proof.Late.Wit.Few
