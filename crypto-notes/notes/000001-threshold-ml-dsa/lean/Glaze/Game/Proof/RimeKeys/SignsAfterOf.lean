import Glaze.Game.Proof.RimeKeys.SignsAfterInside
import Glaze.Game.Proof.RimeKeys.SignsAfterRelay
import Glaze.Game.Proof.Generated.SignsAfter
/-! # A key from Rime's key generation signs -/
noncomputable section
namespace Glaze.Game.RimeKeys
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map game
open Common.Threshold Common.Threshold.Witness Common.Subgaussian Function Classical JointTest Game.Run
open Finset hiding image pi
open Generated (shift begun₃ begun Checks)
open Generated.After (Goes start signs_from only_network world_law inputs later₃ later₂ later_empty)
namespace After
variable {Γ : Setting} {tests : ℕ → Pair → Prop} {hides : Prop} {α : Type} (G : Table₄ Γ) (M : Model (scheme₇ Γ tests hides))

/-- What the network holds at the start, and the state of the game. -/
def first (C : Finset (Party Γ.ρ)) : Held₇ Γ tests hides × Config (scheme₇ Γ tests hides) :=
  (fun i => if i ∈ C then some (fun _ => (none, {}), fun _ => none, fun _ => none) else none,
    ⟨⟨(), C.toList.map .corrupt⟩, fun _ => (fun _ => (none, {}), fun _ => none, fun _ => none), {}⟩)
theorem play_eq (C) (A : Adversary (scheme₇ Γ tests hides) α) : M.play C A = (A ((), (first C).1)).serve M.answer (first C).2 := by
  simp only [Model.play, first, pure_bind]
/-- A table for the oracles of sessions, beside random oracles for key generation. -/
def host (y : _ ⊕ Ora₇ Γ.ρ) (T : (z : Ora₇ Γ.ρ) → Option z.Ans) : PMF (Hashes₇ Γ y × ((z : Ora₇ Γ.ρ) → Option z.Ans)) :=
  fixed G (Common.keeps Ora₇.law y T)
theorem fixed_host (p : Prog _ (Hashes₇ Γ) α) : fixed G (aside Ora₇.law p) = (lawWith (host G) p fun _ => none).map (·.1) := by
  rw [aside, fixed_map, Run.fixed_serve]; rfl
theorem host_oracles (p : Run.Code₄ Γ α) (T) : lawWith (host G) (onOracles p) T = (fixed G p).map (·, T) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, T) a).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact (PMF.pure_bind ..).trans (ih _)
/-- The states that the honest network can end in under random oracles come under each table, in a game that mirrors the dealt start. -/
theorem relay_mem {C k d K p} (last : Party Γ.ρ) (h : some (start C k d K).state ∈
    (lazy laws₃ (aside Ora₇.law ((fun r => ended p r.1.2 r.2) <$> M.play C (relay p))) fun _ => none).support) :
    ∃ r ∈ (lawWith (host G) ((relay p ((), (first C).1)).serve M.answer (first C).2) fun _ => none).support, r.1.1.1.k = k ∧
      (fun i => (r.1.1.2 i).bind (·.2.2 (r.1.1.1, p))) = (fun i => if i ∈ C then some ((start C k d K).state i) else none) ∧
      Mirrors r.1.1.1 (Nat.pair p (0 + 2)) r.1.2 (start C k d K) := by
  have quiet (y : _ ⊕ Ora₇ Γ.ρ) (T) (h : y.isRight) (_ : True) :
      Goes (R := Hashes₃ Γ) (fun _ => False) (fun _ => True) (Common.keeps Ora₇.law y T) := by
    rcases y with _ | z
    · cases h
    rw [Common.keeps]
    cases T z
    exacts [(Goes.sample _).all fun _ => trivial, trivial]
  have blank (i) : held (first C).1 (first (tests := tests) (hides := hides) C).2 i = (fun _ => (none, {}), fun _ => none, fun _ => none) := by
    simp only [held, first]; split_ifs <;> rfl
  have run := goes_relay M (C := C) (p := p) (st := (first C).1) (c := (first C).2) ⟨fun i => by rw [blank], fun i => by simp [first], rfl,
    fun i => by simp [first, Log.Corrupt], fun _ _ _ _ _ m => by simp [first] at m⟩
  rw [play_eq, aside, Goes.closed (P := fun _ => True) (g := G)
    (((Goes.map (T := fun _ => True) run fun _ _ => trivial).serve quiet trivial).map fun _ _ => trivial), ← aside,
    fixed_host, lawWith_map, PMF.map_comp] at h
  obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 h
  have fresh := run.support _ _ r hr
  obtain ⟨y, sure, has⟩ : ∃ y, r.1.2.shared.Certified y ∧ ∀ i, (held r.1.1.2 r.1.2 i).2.2 (y, p) = some ((start C k d K).state i) := by
    simp only [Function.comp, ended, anyOf] at e
    split_ifs at e with c
    exact Option.some.inj e ▸ c.choose_spec
  obtain ⟨(rfl : y = r.1.1.1), key⟩ := fresh.loaded last _ _ (has last)
  have bad (i) : (start C k d K).log.Corrupt i ↔ i ∈ C := by simp [start, Log.Corrupt]
  refine ⟨r, hr, key.symm, funext fun i => ?_, fun i hi => ?_,
    ⟨congrFun fresh.coins _, sure⟩, funext fun i => propext ((fresh.corrupt i).trans (bad i).symm), ?_,
    fun i => ⟨fun ⟨_, _, _, m⟩ => ((fresh.log _ _ _ _ _ m).1 rfl).elim, fun ⟨_, _, _, m⟩ => by simp [start] at m⟩⟩
  · have := has i
    have kept := fresh.kept i
    rcases e : r.1.1.2 i with _ | s <;> simp only [held, e] at this kept
    · rw [if_neg (kept.1 trivial)]; rfl
    · rw [if_pos (by simpa using kept)]; exact this
  · have := has i
    rw [held, (fresh.kept i).2 (mt (bad i).2 hi)] at this
    rw [process, Nat.unpair_pair, iterate_fixed (by simp only [start, dealt, later₃, later₂, later_empty])]
    exact this
  · have : (under r.1.1.1 r.1.2.log).events = [] := List.filterMap_eq_nil_iff.2 fun e he => by
      split
      exacts [((fresh.log _ _ _ _ _ he).2 _ _ rfl).elim, rfl]
    rw [inputs, this]
    simp [inputs, start]

/-! ## One piece a party -/
variable {ρ : Row} (row : ρ ∈ rows) (eq : ρ.T = ρ.N)
include row eq
theorem set_eq {U : PieceSet ρ} {i} (h : i ∉ U.1) : U.1 = univ.erase i := eq_of_subset_of_card_le
  (fun l hl => mem_erase.2 ⟨fun e => h (e ▸ hl), mem_univ l⟩) (by rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, U.2, eq])
theorem sum_without (i : Party ρ) (f : PieceSet ρ → Pair) (x : Pair) (h : ∀ U : PieceSet ρ, U.1 = univ.erase i → f U = x) :
    ∑ U with i ∉ U.1, f U = x := by
  let U : PieceSet ρ := ⟨univ.erase i, by rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, eq]⟩
  rw [sum_eq_single U (fun V hV ne => (ne (Subtype.ext (set_eq row eq (mem_filter.1 hV).2))).elim) (by simp [U]), h U rfl]
theorem secret_dealOf (s : Party ρ → Pair) : (dealOf s).secret = ∑ i, s i := by
  have e (U : PieceSet ρ) : ∑ i ∈ U.1ᶜ, s i = ∑ i, if i ∉ U.1 then s i else 0 := by rw [← sum_filter]; exact sum_congr (by ext; simp) fun _ _ => rfl
  simp only [Deal.secret, dealOf, Pi.zero_apply, sub_zero, e]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← sum_filter]; exact sum_without row eq i _ _ fun _ _ => rfl
theorem rest_dealOf {Δ : Dealer ρ} (cut : ∀ S i e, Δ.cut S i e = 0) (s : Party ρ → Pair) {S : Finset (Party ρ)} (hS : #S = ρ.T) (i) :
    Δ.rest (dealOf s) S i = s i := by
  obtain rfl : S = univ := eq_univ_of_card _ (by rw [hS, eq, Fintype.card_fin])
  have D : ρ.D = 1 := by simp [Row.D, Row.m, eq]
  rw [Dealer.rest, cut, sub_zero, Deal.share]
  refine sum_without row eq i _ _ fun U e => ?_
  simp [Deal.heldBy, dealOf, e, D, sdiff_erase (mem_univ i)]
theorem square (L) : Square (ρ.written L) := ⟨row, eq, fun S i e => by
  have none := (by decide +kernel : ∀ ρ ∈ rows, ρ.T = ρ.N → weights.lookup (ρ.T, ρ.N) = none) ρ row eq
  show ρ.cut S i e = 0
  simp [Row.cut, Row.weight, none, Prod.ext_iff, funext_iff]⟩
omit row eq in
theorem mem_redrawn {test : Pair → Prop} {s : Party ρ → Pair} (h : ∀ i, test (s i)) : (fun i => some (s i)) ∈ (redrawn test ρ).support := by
  rw [redrawn, indep_eq_pi]
  refine mem_pi.2 fun i => (PMF.mem_support_map_iff ..).2 ⟨fun _ => s i, mem_each fun _ => ?_, by simp [piece, List.ofFn_succ, h i]⟩
  exact (PMF.mem_support_bind_iff ..).2 ⟨_, mem_each fun _ => (Gauss.gauss_pos (by norm_num) ..).ne',
    (PMF.mem_support_bind_iff ..).2 ⟨_, mem_each fun _ => (Gauss.gauss_pos (by norm_num) ..).ne', (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
omit row eq in
/-- **Pieces that pass give a key that signs**, in each setting with the printed rotation. -/
theorem signs_pieces (law : Completes) {test runs Qa Qs Qr C p} {J : Job Γ} {last} (sq : Square Γ) (spec : Γ.R = .spec)
    (checks : Checks Γ.Δ test) (pos : ∀ i, 0 < runs i) (fits : J.Fits Qa Qs) (B : 0 < J.B) (cap : Γ.ρ.T ≤ Qr) (hl : last ∈ J.S)
    (good : last ∉ C) {a : Rho × Mat} (even : Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 a.2) {s : Party Γ.ρ → Pair} (pass : ∀ i, test (s i)) :
    0 < (world₃ Γ).Pr (aside Ora₇.law ((model₇ Γ (fun _ => test) True runs Qa Qs Qr).game C (fun y g => y.elim (pure False) fun y => do
      pure ((← onOracles (accepts (world₃ Γ).hash 55 y.1.k.pk J.M y.2)) ∧ g.shared.Certified y.1 ∧ y.1.k = (a, image a.2 (∑ i, s i))))
      (signingAfter p J last))) := by
  have hx : ((a, fun i => some (s i), 0) : Made Γ.ρ) ∈ (making (redrawn test Γ.ρ)).support :=
    (PMF.mem_support_bind_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff ..).2 ⟨_, mem_redrawn pass,
      (PMF.mem_support_bind_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩
  obtain ⟨G, sup, σ, valid, mem⟩ := signs_from (k := (a, image a.2 (∑ i, s i))) (d := dealOf s) sq.1 spec fits cap B hl good even
    (fun i _ => checks _ ((rest_dealOf sq.1 sq.2.1 sq.2.2 s fits.1 i).symm ▸ pass i)) 0
  have began : (begun₃ (Made.drawn (a, fun i => some (s i), 0)) 0).2.1 = (start C (a, image a.2 (∑ i, s i)) (dealOf s) 0).state := by
    have e : shift (dealOf s) 0 = dealOf s := by simp [shift, dealOf]
    simp only [begun₃, begun, Made.drawn, Pieces.deal, Option.getD_some, e, secret_dealOf sq.1 sq.2.1, start]
  obtain ⟨r, hr, pub, bad, m⟩ := relay_mem G (model₇ Γ (fun _ => test) True runs Qa Qs Qr) (k := (a, image a.2 (∑ i, s i))) (d := dealOf s) (K := 0)
    (p := p) (C := C) last (by
      refine (congrArg (fun q : PMF _ => _ ∈ q.support) ((world_law _).symm.trans (law Γ test C runs Qa Qs Qr p sq pos))).mpr ?_
      exact (PMF.mem_support_map_iff ..).2 ⟨_, hx, (if_pos fun i => Option.some_ne_none (s i)).trans (congrArg some began)⟩)
  obtain ⟨u, hu, sure⟩ := inside_mem (runs := runs) G (h := host G) (fun _ _ => rfl) (only_network _) (u := (r.1.2, r.2)) m mem
  refine ENNReal.toReal_pos (fun z => pos_of_fixed sup _ True ?_ ((congrFun (congrArg DFunLike.coe (world_law _)) True).symm.trans z))
    (PMF.apply_ne_top _ _)
  refine (fixed_host G _).symm ▸ ?_
  rw [Model.game, play_eq]
  refine (PMF.mem_support_map_iff ..).2 ⟨(True, u.2), mem_lawWith_seq.2 ⟨((some (r.1.1.1, σ), u.1), u.2), ?_, ?_⟩, rfl⟩
  · rw [signingAfter, serve_seq]
    refine mem_lawWith_seq.2 ⟨r, hr, ?_⟩
    simp only [pub, bad]
    rw [serve_map, lawWith_map, lawWith_serve', PMF.map_comp]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, hu, rfl⟩
  · simp only [Option.elim_some]
    rw [lawWith_seq, host_oracles, pub, valid]
    erw [PMF.pure_map, PMF.pure_bind]
    exact mem_lawWith_pure.2 (by simp [sure])
end After

theorem signsAfter_of : Completes → SignsAfter := fun law _ _ _ _ _ _ _ _ _ _ sq spec checks pos fits B cap hl good _ even _ pass =>
  After.signs_pieces law sq spec checks pos fits B cap hl good even pass

end Glaze.Game.RimeKeys
