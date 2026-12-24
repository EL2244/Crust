import MoulinUnaided.Proof.EngineWire.RelayLoop
import MoulinUnaided.Witness.Joined
/-! # A relayed key generation passes on real messages: the proof -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Engine.Witness.Small
open _root_.Common Common.Coin Moulin.Engine Classical Finset
/-- The path of `Reaches` starts from a string whose escrow matrices are 0. -/
theorem reaches_flat (G : Setup) (t : Moulin.Engine.Task G) (L n g) (fresh : Spot → Moulin.Engine.Fq) (hG : G.Ok) (ht : t.Ok) (hL : L.Fits t)
    (hP : Plain t L n) : ∃ s ∈ (Shared.Circuit.Stock.lawH 0 (crs (G := G))).support, s.W = 0 ∧ ∃ τ c,
    let D : Scene G := ⟨s, t, L, 0, 0, 0, 0⟩; let X : Crew G := ⟨τ, c, g⟩
    Start D ∧ (∀ j, τ j ∈ (lawD false (taped j)).support) ∧ X.fresh D = fresh ∧
      ∀ j ∈ t.old, (τ j).Goes (X.late D) j (challenge (X.coins D).2.2) := by
  obtain ⟨i, hi⟩ := old_nonempty hG ht
  let y (k : Fin 176) : O := uncell fun c => fresh (k, c)
  have mem (j : Moulin.Engine.Party G) : (if j = i then 1 else 0 : ℤ) ∈ ({0, 1} : Set ℤ) := by split_ifs <;> simp
  refine ⟨lone y, lone_mem y, rfl, fun j => plainTape (if j = i then 1 else 0) 0, fun _ _ => (0, 0, 1, 0),
    ⟨hG, ht, ⟨hL, n, hP⟩, rfl, fun _ _ => In_zero (by norm_num), fun _ _ _ => In_zero (by norm_num)⟩,
    fun j => (nulls G j 0 rfl _ (mem j)).1, funext fun x => ?_, fun j _ => ?_⟩
  · refine (sum_congr rfl (g := fun j => if j = i then fresh x else 0) fun j _ => ?_).trans (by rw [sum_ite_eq', if_pos hi])
    refine (congrArg (cell · x.2) (phase_plain ⟨lone y, t, L, 0, 0, 0, 0⟩ (y := y) rfl
      (fun k => (size_uncell _).trans (by norm_num [Moulin.Engine.q])) (j = i) 0 x.1)).trans ?_
    split_ifs
    · exact cell_uncell _ _
    · exact cell_zero _
  · exact goes_plain _ j (by rw [late_c1, coins_plain _ _ rfl]) (late_lane _ _ (coins_plain _ _ rfl)) (mem j) _ _
theorem matrix_zero : (0 : EngineWire.Matrix) ∈ EngineWire.matrix.support := by
  rw [EngineWire.matrix, lawM_eq]
  exact Can.family fun _ => Can.family fun _ => Can.elt_zero (by norm_num) (Can.below ⟨le_rfl, by norm_num⟩)
end MoulinUnaided.Engine.Witness.Small

namespace MoulinUnaided.EngineWire.Witness
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine.Witness
open MoulinUnaided.Engine.Witness.Enter (Hops Stop landed sentOf crew echoAt Ahead together_round obeys_crew)
variable {G : Setup} {Γ : Suite G} {ρ : Rules G} {s : Crs G} {L : Limits} {β : Type}
attribute [local irreducible] ZMod

theorem path_draws {Q : Type} {R : Q → Type} {g : (x : Q) → R x} (p : M β) : ∀ a ∈ (distM 0 p).support, Path g (draws p) a := by
  induction p with
  | ret b => intro a h; cases (PMF.mem_support_pure_iff ..).1 h; exact .ret _
  | coin n k ih => intro a h; obtain ⟨i, hi, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact .draw i hi (ih i a h)
  | ask x k ih =>
    intro a h
    cases x with
    | hash x => exact ih _ a h
    | gauss s c => obtain ⟨i, hi, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact .draw i hi (ih i a h)
    | pick μ => obtain ⟨i, hi, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact .draw i hi (ih i a h)
theorem play_open {n h} {r : Party G → Stop G (Option (Kept G))} (ht : (made L G).Ok) (hC : Disjoint (made L G).old G.C)
    (hh : (order L G).head? = some h) (h0 : 0 < G.R) (hL : 0 < L.tries) (hn : G.n ≤ ρ.nb)
    (hr : ∀ j ∈ (made L G).old, Hops (crew (scene ρ s (made L G)) j) (r j) ∧ r j ≠ .inl none ∧ echoOf (r j) = none) :
    ∃ a st₁ y st, Mv ρ s L (turn (order L G) false fun _ j => call (Move.start j (made L G)))
      (⟨fun _ => none, fun _ => {}, fun _ => [], fun _ => none⟩, ⟨[], [], 0⟩, .init _) a st₁ ∧
      Mv ρ s L (turn (order L G) none fun c _ => call (Move.begin c (nonces (made L G)))) st₁ y st ∧
      Board (Γ := Γ) L n h [] (fun _ => 0) r y st := by
  have nd : (order L G).Nodup := sort_nodup ..
  have mem {c j} (hc : (order L G)[c]? = some j) : j ∈ (made L G).old := (mem_sort _).1 (List.mem_of_getElem? hc)
  let Q (c : ℕ) (st : Spot Γ) := ∀ j, (order L G)[c]? = some j → (∃ a, st.2.1.runs[c]? = some (landed a (r j)) ∧ a.party = j ∧
    a.dg = (made L G, []) ∧ a.given = 0) ∧ st.1.first c = (sentOf (r j)).body
  refine Exists.elim (play_turn (ρ := ρ) (s := s) (L := L) nd false (fun _ j => call (Move.start j (made L G)))
    (fun c st => st.2.1.runs.length = c ∧ st.2.1.passed = [] ∧ st.2.2 = .init _ ∧ st.1.nonces = fun _ => none) (fun c _ => Q c)
    (st := (⟨fun _ => none, fun _ => {}, fun _ => [], fun _ => none⟩, ⟨[], [], 0⟩, .init _)) ?_ ⟨rfl, rfl, rfl, rfl⟩) ?_
  · rintro c j ⟨D, p, z⟩ hc ⟨i1, i2, i3, i4⟩
    dsimp only at i1
    have lt := (List.getElem?_eq_some_iff.1 hc).1
    obtain ⟨x, own, g⟩ := play_start (Γ := Γ) (ρ := ρ) (s := s) (h := p) (z := z) (D := D) ht (mem_sdiff.2 ⟨mem hc, disjoint_left.1 hC (mem hc)⟩)
      (i1 ▸ (lt.trans_le (nd.length_le_card.trans_eq (Fintype.card_fin _))).trans_le hn) (fun e => by
        rw [Moulin.Engine.honest, hC.sdiff_eq_left, hh] at e
        obtain rfl := Option.some.inj e
        refine List.eq_nil_of_length_eq_zero (i1.trans ?_)
        rw [List.head?_eq_getElem?] at hh
        obtain ⟨_, e1⟩ := List.getElem?_eq_some_iff.1 hh
        obtain ⟨_, e2⟩ := List.getElem?_eq_some_iff.1 hc
        exact nd.getElem_inj_iff.1 (e2.trans e1.symm)) h0 hL (hr j (mem hc)).1 (hr j (mem hc)).2.1
    refine ⟨_, (_, _, z), mv_call g, ⟨by simp [i1], i2, i3, i4⟩, fun j' hj' => ?_, fun c' hc' _ hq j' hj' => ?_⟩
    · obtain rfl := Option.some.inj (hc.symm.trans hj')
      exact ⟨⟨_, by simp [← i1]; rfl, rfl, rfl, rfl⟩, by simp [← i1]⟩
    · dsimp only
      rw [List.getElem?_append_left (i1 ▸ hc'), update_of_ne (by omega)]
      exact hq j' hj'
  rintro a ⟨st₁, g1, ⟨i1, i2, i3, i4⟩, q1⟩
  refine Exists.elim (play_turn (ρ := ρ) (s := s) (L := L) nd none (fun c _ => call (Move.begin c (nonces (made L G))))
    (fun c st => st.2.1 = st₁.2.1 ∧ Flat st.2.2 (fun _ _ => False) ∧ st.1.first = st₁.1.first ∧ ∀ c' ≥ c, st.1.nonces c' = none)
    (fun c y st => ∀ j, (order L G)[c]? = some j → Placed L [] 0 (r j) y st c j) (st := st₁) ?_
    ⟨rfl, i3 ▸ ⟨nofun, nofun, fun _ => rfl, nofun⟩, rfl, fun _ _ => by rw [i4]⟩) ?_
  · rintro c j ⟨D, p, z⟩ hc ⟨rfl, j2, j3, j4⟩
    obtain ⟨⟨b, hb, pb, db, gb⟩, fb⟩ := q1 c j hc j hc
    have land : (landed b (r j)).party = j ∧ (landed b (r j)).dg = (made L G, []) := by rcases r j with _ | _ <;> exact ⟨pb, db⟩
    obtain ⟨z', hz', g⟩ := play_begin (Γ := Γ) (ρ := ρ) (s := s) (D := D) (ns := nonces (made L G)) j2 hb land.2 ⟨j4 c le_rfl, by
      obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 hc
      rw [land.1, nonces, if_pos (mem hc), ← e, nd.idxOf_getElem], fun i k e => by
        unfold nonces at e; split_ifs at e with o; cases e
        exact i1 ▸ List.idxOf_lt_length_iff.2 ((mem_sort _).2 o)⟩
    refine ⟨_, (_, _, z'), mv_call g, ⟨rfl, hz', j3, fun c' hc' => (update_of_ne (by omega) ..).trans (j4 c' (by omega))⟩,
      fun j' hj' => ?_, fun c' hc' y hq j' hj' => (hq j' hj').keep rfl (update_of_ne (by omega) ..) rfl (update_of_ne (by omega) ..)⟩
    obtain rfl := Option.some.inj (hc.symm.trans hj')
    have e0 := (hr j (mem hc)).2.2
    refine ⟨⟨b, hb, pb, db, gb⟩, update_self .., by simp [e0], _, ?_, update_self .., by simp [e0], fun _ k => ?_⟩
    · simp only [expected, e0]; rw [show D.first = _ from j3, fb]
    · rw [List.getD, List.getElem?_replicate]; split_ifs <;> rfl
  rintro y ⟨st, g2, ⟨j1, j2, -⟩, q2⟩
  exact ⟨a, st₁, y, st, g1, g2, j1 ▸ i2, ⟨j2.com, j2.vowed, j2.done, fun s m v e => (j2.toss s m v e).elim⟩, fun _ _ _ => rfl,
    fun c j hc => q2 c j hc j hc⟩
theorem mem_each' {α : Type} {n : ℕ} {P : Fin n → PMF α} {v : Fin n → α} (h : ∀ i, v i ∈ (P i).support) : v ∈ (each n P).support := by
  rw [PMF.mem_support_iff, each_apply]; exact prod_ne_zero_iff.2 fun i _ => h i
attribute [local irreducible] matrix in
theorem matrices_zero : (0 : Matrices) ∈ (each 128 fun _ => matrix).support := mem_each' fun _ => Small.matrix_zero
attribute [local irreducible] crs matrix Common.each in
theorem relay_passes {n} (hG : G.Ok) (ht : (made L G).Ok) (hn : G.n ≤ ρ.nb) (hC : Disjoint (made L G).old G.C) (h0 : 0 < G.R) (hL : 0 < L.tries)
    (hF : (ρ.lay (made L G)).Fits (made L G)) (hP : Plain (made L G) (ρ.lay (made L G)) n) (hV : Lives (made L G) (ρ.lay (made L G))) :
    0 < chance ρ L (later ρ.lay) (relay (Γ := Γ) (made L G) (ρ.lay (made L G)) (n + 7) ()) := by
  obtain ⟨z, hz⟩ := hV
  obtain ⟨s, hs, hW, τ', c, hD, hτ, hf, hg⟩ := Small.reaches_flat G _ (ρ.lay (made L G)) n 0 z hG ht hF hP
  obtain ⟨out, ho⟩ := Option.ne_none_iff_exists'.1 (hz _ 0 (fun j => (τ' j).x) hD rfl rfl hf)
  obtain ⟨a, hk, -, -, -, ha⟩ := calm_holds ownR sums_hold G _ ⟨τ', c, 0⟩ hD (fun j _ => rangedOf G j _ (hτ j)) out ho hg
  let k (j : Party G) := if j ∈ (made L G).old ∪ (made L G).new then some (a j) else none
  have hk' : k ∈ (honestRun (scene ρ s (made L G)) 0 fun j => do (scene ρ s (made L G)).party j (← drawn j)).support := by
    rw [lifts, PMF.mem_support_bind_iff]
    refine ⟨τ', by rw [lawD_eq]; exact (mem_support_family _).2 fun j => lawD_eq false (taped j) ▸ hτ j, ?_⟩
    rw [PMF.mem_support_bind_iff]
    exact ⟨c, PMF.mem_support_uniformOfFintype c, (congrArg (_ ∈ PMF.support ·) hk).mpr ((PMF.mem_support_pure_iff _ _).2 rfl)⟩
  have up {j} (hj : j ∈ (made L G).old) : j ∈ (made L G).old ∪ (made L G).new := mem_union_left _ hj
  have hs' : ∀ j ∈ (made L G).old ∪ (made L G).new, (k j).isSome := fun j hj => by simp only [k, if_pos hj]; rfl
  obtain ⟨h, hh⟩ : ∃ h, (order L G).head? = some h := by
    obtain ⟨j, hj⟩ := Small.old_nonempty hG ht
    exact Option.isSome_iff_exists.1 (List.isSome_head?.2 (List.ne_nil_of_mem ((mem_sort _).2 hj)))
  have hm : h ∈ (made L G).old := (mem_sort _).1 (List.mem_of_mem_head? hh)
  have hS : #(made L G).old ≤ 256 := by
    have := card_le_card_of_injOn (s := G.on L.first) (t := Icc 1 128) G.point (fun j _ => by simpa using hG.1 j) (hG.2 _).1.injOn
    exact this.trans (by simp)
  obtain ⟨r, h1, h2⟩ := together_round (p := crew (scene ρ s (made L G))) ⟨h, up hm⟩ hk' hs'
  have h3 := fun j hj => (obeys_crew (D := scene ρ s (made L G)) hF hP hj).hops (h1 j hj)
  obtain ⟨b, st₁, y, st, p1, p2, B⟩ := play_open (Γ := Γ) (ρ := ρ) (s := s) (n := n) (r := r) ht hC hh h0 hL hn fun j hj =>
    ⟨h1 j (up hj), Ahead.ne h2 hs' (up hj), by
      have := h3 j (up hj)
      have ne := Ahead.ne h2 hs' (up hj)
      rcases e : r j with (_ | o) | ⟨m, f⟩ <;> rw [e] at this ne
      · exact absurd rfl ne
      · simpa [List.range'] using (this o rfl).1
      · obtain ⟨_, e', -⟩ := this
        exact (List.cons.inj e').1.symm.trans (by simp [echoAt])⟩
  obtain ⟨y', ⟨D, p, z'⟩, cs, giv, r', p3, B', q⟩ := play_loop (ρ := ρ) (s := s) (n := n) hC hS hh hs' (List.range (n + 7)) [] (fun _ => [])
    r y st B h2 fun j hj => ⟨rfl, by rw [List.length_range]; exact h3 j (up hj)⟩
  obtain ⟨⟨b', hb, e1, e2, -⟩, -⟩ := B'.seat 0 h (by rwa [← List.head?_eq_getElem?])
  have fin (j) (hj : j ∈ (made L G).old) : r' j = .inl (some (a j)) := by rw [q j hj]; simp only [k, if_pos (up hj)]
  rw [fin h hm] at hb
  obtain ⟨p', p4⟩ := play_pass (Γ := Γ) (ρ := ρ) (s := s) (D := D) (h := p) (z := z') (tags := tagsFor (made L G) y' h) hC hS hb
    (congrArg Prod.fst e2) (by simpa [Run.Leads, landed, e1, e2, Moulin.Engine.honest, hC.sdiff_eq_left] using hh) rfl (ha h hm).1
    (by rw [show p.passed = [] from B'.passed]; simp) fun j hj => by
      rw [show (landed b' (.inl (some (a h)))).party = h from e1] at hj ⊢
      rw [show (landed b' (.inl (some (a h)))).dg = _ from e2]
      have f : echoOf (r' j) = some .final := by rw [fin j (mem_of_mem_erase hj)]; rfl
      obtain ⟨c, hc⟩ := seat_of (mem_of_mem_erase hj)
      obtain ⟨-, -, -, x, e, -, e0, -⟩ := B'.seat c j hc
      rw [(B'.tags hm hj f).1, e, Option.elim_some, (expected_body ..).2, e0 f]
  have all : Mv ρ s L (relay (Γ := Γ) (made L G) (ρ.lay (made L G)) (n + 7) () ((), s)) _ true (D, p', z') :=
    p1.bind (p2.bind (p3.bind (by rw [hh]; exact Mv.bind (mv_call (b := (D, p', z')) p4) (.pure _ _))))
  refine chance_pos (Path.bind (a := s) (Path.bind (path_draws _ s (by rwa [lawM_string])) (Path.bind (a := 0) (.sample ?_) ?_))
    (Path.bind (a := ((), (), [])) (.ret _) (Path.bind ((Go.map Prod.fst all) _ _) ?_)))
  · exact matrices_zero
  · have : (fun j => nth (0 : Matrices) (G.point j - 1)) = s.W := by rw [hW]; funext j; unfold nth; split_ifs <;> rfl
    rw [this]; exact .ret _
  · exact (congrArg (Path (oracle Γ ρ.lay) (.ret (true = true))) (eq_self true)).mp (.ret _)
theorem relayed : Relayed := fun Z C R n ρ Γ L ok hR hn ht hd e hL => by
  subst e
  exact relay_passes (ρ := Joined.rules n) (n := 14) (Joined.setup_ok ok) ht hn hd hR hL (Joined.rules_ok n _ ht)
    (Joined.Witness.programs ht).1 (Joined.Witness.programs ht).2
end MoulinUnaided.EngineWire.Witness
