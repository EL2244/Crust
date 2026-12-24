import Refine.GlazeNamed.Argument.Proof.Exact.Climb
import Refine.GlazeNamed.Argument.Proof.Game
/-! # The verdict on a table that reads the hash -/
noncomputable section
namespace Refine.Glaze.Argument
open Classical Rust Finset
open Common (Bytes Seed Dig fixed each Prog)
open Fips204.Keccak (encodeString leftEncode)
open _root_.Glaze.Game hiding Proof entry digit slack
variable {Γ : Glaze.Game.Setting}

theorem pure_same {α : Type} {a b : α} (e : (PMF.pure a : PMF α) = .pure b) : a = b :=
  (PMF.mem_support_pure_iff _ _).1 (e ▸ (PMF.mem_support_pure_iff _ _).2 rfl)
theorem carries_by (m : Message) (h : Shaped level192 m) (shown) : Carries { carriedBy m with shown } m := by
  obtain ⟨n1, n2, -⟩ := numbers192
  refine ⟨(ofFn_fix 48 _ h.root).symm, (flat_of_list _ ?_ _).symm, (listed_of _ h.later).symm, (rows_of_list _ h.q1.1 h.q1.2 _).symm,
      (rows_of_list _ h.q2.1 h.q2.2 _).symm, (flat_of_list _ ?_ _).symm, (cube_of_list _ h.vbar _).symm, rfl⟩
  · rw [h.test, n2]; rfl
  · rw [h.v, n1]; rfl
theorem decode_nonce {L : Level} {B : Bytes} {M : Message} (h : decode L B = some M) : M.nonce < 2 ^ 64 := by
  obtain ⟨⟨m, a⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  swap; · cases h
  cases h
  unfold parse at e
  obtain ⟨_, -, e⟩ := reads_some e; obtain ⟨_, -, e⟩ := reads_some e; obtain ⟨_, -, e⟩ := reads_some e
  obtain ⟨_, -, e⟩ := reads_some e; obtain ⟨_, -, e⟩ := reads_some e; obtain ⟨_, -, e⟩ := reads_some e
  obtain ⟨_, -, e⟩ := reads_some e; obtain ⟨_, e8, e⟩ := reads_some e; obtain ⟨_, -, e⟩ := reads_some e
  obtain ⟨_, -, e⟩ := reads_some e; obtain ⟨n, -, e⟩ := reads_some e
  by_cases c : L.queries * 13 < n.1
  · rw [if_pos c] at e; cases e
  rw [if_neg c] at e
  obtain ⟨_, -, e⟩ := reads_some e
  cases e
  unfold bits at e8
  split at e8 <;> cases e8
  exact Nat.mod_lt _ (by norm_num)
/-- The value of the game's check on a table. -/
theorem fixed_check (g : (z : Ora₃ Γ) → z.Ans) (π : Glaze.Game.Proof) (b s d x) :
    let t : Start Γ := (b, s, d, x, π.root, π.test, π.later); let w := g (.finish t π.q π.v π.nonce)
    fixed g (π.check b s d x) = .pure ((∀ k, |s.2.2.1 k| ≤ 1) ∧ g (.block b π.root π.test) = d ∧ w.1 = 0 ∧
      (∀ p ∈ w.2, ((if p ∈ w.2 then π.shown p else none).bind fun y => rootOf (fun l r => g (.node l r)) 13 p (g (.leaf b p
        (Glaze.Game.leafValues (g (.degree b π.root)) π.test (g (.points t π.q)) π.v p y.1) y.2.1)) y.2.2) = some π.root) ∧
      Identities t (g (.mix t)) π.q (g (.points t π.q)) π.v.1) := by
  intro t w
  unfold Glaze.Game.Proof.check
  rw [fixed_ora, fixed_ora]
  dsimp only
  rw [fixed_ora, fixed_ora, fixed_ora, fixed_bind g _ _ _ (fixed_each g 8192 _ (fun p => (if p ∈ w.2 then π.shown p else none).bind fun y =>
    rootOf (fun l r => g (.node l r)) 13 p (g (.leaf b p (Glaze.Game.leafValues (g (.degree b π.root)) π.test (g (.points t π.q)) π.v p y.1)
      y.2.1)) y.2.2) fun p => ?_)]
  · rfl
  · show fixed g ((if p ∈ w.2 then π.shown p else none).elim _ _) = _
    cases (if p ∈ w.2 then π.shown p else none) with
    | none => rfl
    | some y => rw [Option.elim_some, fixed_ora, fixed_climb]; rfl
/-- Challenges at rows with no rule do not matter. -/
theorem identities_ruled {t : Start Γ} {γ γ' : Fin 5 → Mix} (h : ∀ j i, Ruled i → γ j i = γ' j i) (q e v) :
    Identities t γ q e v ↔ Identities t γ' q e v := by
  have laws (j) : (γ j).laws (Γ.row (Shown.size t.2.1)) t.2.1 = (γ' j).laws (Γ.row (Shown.size t.2.1)) t.2.1 := sum_congr rfl fun l _ => by rw [h j (.inr l) trivial]
  have rules (j) (p : Fin 146 → Score) : (γ j).rules p = (γ' j).rules p := sum_congr rfl fun r _ => by
    by_cases c : Ruled (.inl r)
    · rw [h j _ c]
    · have := rule_eq r fun n => if k : n < 146 then p ⟨n, k⟩ else 0
      rw [if_neg fun k => c (.inl k), if_neg fun k => c (.inr k)] at this
      simp only [Fin.is_lt, dif_pos, Fin.eta] at this
      rw [show rule r p = 0 from this, smul_zero, smul_zero]
  simp only [Identities, laws, rules]
/-- The verdict when all draws end. -/
theorem accepts_eq {H : Hash} {L : Level} {s : Input} {B : Bytes} {m γt γ e drawn} (hw : WellFormed s) (hm : decode L B = some m) {T T' T'' : Bytes}
    (t1 : T = statement L s ++ tagged "root" m.root ++ taggedF "test" m.test ++ taggedF "post" m.later)
    (t2 : T' = T ++ (m.q1 ++ m.q2).flatMap (taggedF "q"))
    (t3 : T'' = T' ++ taggedF "evaluations" m.v ++ taggedF "masked evaluations" m.vbar ++ taggedN "nonce" m.nonce)
    (h1 : matrix (challenges H "glaze-proof/block" (tagged "context" s.context ++ tagged "root" m.root) "degree test") L.tests L.nr = some γt)
    (h2 : matrix (challenges H "glaze-proof/transcript" T "combination") L.reps 762 = some γ)
    (h3 : distinct (sample (challenges H "glaze-proof/transcript" T' "points")) (2 ^ 20 ≤ ·.val) L.points = some e)
    (h5 : distinct (position (challenges H "glaze-proof/transcript" T'' "positions")) (fun _ => True) L.queries = some drawn) :
    accepts H L s B = some (decide (digest H L "glaze-proof/block-commitment" (encodeString s.context ++ m.root ++ elements m.test) =
      s.block.take L.hash ∧ number (Mldsa.read (challenges H "glaze-proof/transcript" T'' "grind") 0 8) % 2 ^ 12 = 0 ∧
      Opens H L s.context m γt e ((List.range (2 ^ 13)).filter (· ∈ drawn)) ∧ Checks L s m γ e)) := by
  unfold accepts verify
  rw [if_neg (not_not.2 hw), hm]
  dsimp only
  rw [← t1, ← t2]
  split
  · rename_i c; exact congrArg some (decide_eq_decide.2 ⟨nofun, fun k => (c k.1).elim⟩)
  rename_i c
  simp only [h1, h2, h3, Option.bind_eq_bind, Option.bind_some, ← t3, h5]
  split_ifs with c1 c2 c3
  · exact congrArg some (decide_eq_decide.2 ⟨nofun, fun k => (c1 k.2.1).elim⟩)
  · exact congrArg some (decide_eq_decide.2 ⟨fun _ => ⟨not_not.1 c, not_not.1 c1, c2, c3⟩, fun _ => rfl⟩)
  · exact congrArg some (decide_eq_decide.2 ⟨nofun, fun k => (c3 k.2.2.2).elim⟩)
  · exact congrArg some (decide_eq_decide.2 ⟨nofun, fun k => (c2 k.2.2.1).elim⟩)

theorem verdict : Verdict := by
  intro Γ H K g b s d x more B row R hb hn hO
  have no (h : ∀ π, fixed g (rebuilt b s d x B) = .pure (some π) → fixed g (π.check b s d x) ≠ .pure True) :
      some false = some (decide (∃ π, fixed g (rebuilt b s d x B) = .pure (some π) ∧ fixed g (π.check b s d x) = .pure True)) :=
    congrArg some (decide_eq_false fun ⟨π, a, c⟩ => h π a c).symm
  by_cases hc : ∀ k, |s.2.2.1 k| ≤ 1
  swap
  · refine Eq.trans ?_ (no fun π _ e => hc (of_eq_true (pure_same ((fixed_check g π b s d x).symm.trans e))).1)
    unfold accepts verify
    rw [if_pos fun w => hc fun k => by
      have := w.2.2.2.2.1
      dsimp only at this
      rw [challenge_of] at this
      exact abs_le.2 (this _ (List.mem_ofFn.2 ⟨k, rfl⟩))]
    exact congrArg some (decide_eq_false nofun)
  have hw : WellFormed { inputOf K b s d x with block := .ofFn d ++ more } := by
    obtain ⟨n, ct, c, O, δ, δ', lam, o, ℓ, sz⟩ := s
    unfold WellFormed
    dsimp only [inputOf]
    refine ⟨by rw [listed, List.length_map, lengths.1], flat_length _, ZMod.val_lt δ, ZMod.val_lt δ', fun y hy => ?_,
      (row_small row).2.2, (row_small row).2.1⟩
    rw [List.mem_ofFn] at hy
    obtain ⟨k, rfl⟩ := hy
    exact abs_le.1 (hc k)
  rcases hm : decode level192 B with _ | m
  · refine Eq.trans ?_ (no fun π e _ => by rw [rebuilt, hm] at e; cases pure_same e)
    unfold accepts verify
    rw [if_neg (not_not.2 hw), hm]
    exact congrArg some (decide_eq_false nofun)
  have sM := decode_shaped hm
  let π₀ := carriedBy m
  have hπ := carries_by m sM
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ : Carries π₀ m := hπ π₀.shown
  let t : Start Γ := (b, s, d, x, π₀.root, π₀.test, π₀.later)
  have ft : FormedStart (Shown.size s) t := ⟨hb, hn, hc, hO, rfl⟩
  have t1 : atMix K t = statement level192 { inputOf K b s d x with block := .ofFn d ++ more } ++ tagged "root" m.root ++
      taggedF "test" m.test ++ taggedF "post" m.later := by rw [same_statement _ d more rfl, c1, c2, c3]; rfl
  have t2 : atPoints K t π₀.q = atMix K t ++ (m.q1 ++ m.q2).flatMap (taggedF "q") := by rw [c4, c5]; rfl
  have t3 : atFinish K t π₀.q π₀.v π₀.nonce = atPoints K t π₀.q ++ taggedF "evaluations" m.v ++
      taggedF "masked evaluations" m.vbar ++ taggedN "nonce" m.nonce := by rw [c6, c7, c8]; rfl
  have h1 : matrix (challenges H "glaze-proof/block" (tagged "context" (K.context b) ++ tagged "root" m.root) "degree test")
      level192.tests level192.nr = some (.ofFn fun j => flat (g (.degree b π₀.root) j)) := by rw [c1]; exact R (.degree b π₀.root) hb
  obtain ⟨γ, h2, g3⟩ : ∃ γ ∈ matrix (challenges H "glaze-proof/transcript" (atMix K t) "combination") 5 762,
    ∀ j i, Ruled i → g (.mix t) j i = mixOf (γ.getD j []) i := R (.mix t) ft
  have h3 : distinct (sample (challenges H "glaze-proof/transcript" (atPoints K t π₀.q) "points")) (2 ^ 20 ≤ ·.val) 6 =
    some (.ofFn (g (.points t π₀.q))) := R (.points t π₀.q) ft
  obtain ⟨h4, drawn, h5, g6⟩ : (g (.finish t π₀.q π₀.v π₀.nonce)).1.val =
      number (Mldsa.read (challenges H "glaze-proof/transcript" (atFinish K t π₀.q π₀.v π₀.nonce) "grind") 0 8) % 2 ^ 12 ∧
      ∃ l ∈ distinct (position (challenges H "glaze-proof/transcript" (atFinish K t π₀.q π₀.v π₀.nonce) "positions")) (fun _ => True) 27,
        (g (.finish t π₀.q π₀.v π₀.nonce)).2 = univ.filter (·.val ∈ l) := R (.finish t π₀.q π₀.v π₀.nonce) ⟨ft, decode_nonce hm⟩
  rw [accepts_eq hw hm t1 t2 t3 h1 h2 h3 h5, ← h4]
  have hp := positions_of (L := level192) h5
  generalize hpos : (List.range (2 ^ 13)).filter (· ∈ drawn) = pos at hp
  generalize hγ : (List.ofFn fun j => flat (g (.degree b π₀.root) j)) = γt
  generalize he : List.ofFn (g (.points t π₀.q)) = e at h3
  have g2 : g (.degree b π₀.root) = fun (j : Fin 20) (k : Fin 4) (r : Fin 22) => (γt.getD j []).getD (22 * k + r) 0 := by
    funext j k r
    rw [← hγ, List.getD_eq_getElem (List.ofFn _) _ (by rw [List.length_ofFn]; exact j.2), List.getElem_ofFn, Nat.mul_comm, flat_getD _ _ _ k.2 r.2]
  have g4 : g (.points t π₀.q) = fun i : Fin 6 => e.getD i 0 := funext fun i => by
    rw [← he, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  let w := g (.finish t π₀.q π₀.v π₀.nonce)
  let places := (List.finRange 8192).filter (· ∈ w.2)
  let top (n : ℕ) (k : Fin 4) (r : Fin 16) : Score := m.cols.getD ((n * 4 + k) * 16 + r) 0
  let salt (n : ℕ) : B24 := fix 24 (part m.salts (n * 24) 24)
  let leaf (p : Fin 8192) (n : ℕ) : Common.Seed := g (.leaf b p
    (Glaze.Game.leafValues (g (.degree b π₀.root)) π₀.test (g (.points t π₀.q)) π₀.v p (top n)) (salt n))
  have pp : places.map Fin.val = pos := by
    rw [← hpos, show 2 ^ 13 = 8192 from rfl, ← List.map_coe_finRange_eq_range, List.filter_map]
    exact congrArg _ (List.filter_congr fun p _ => decide_eq_decide.2 (by rw [show w.2 = _ from g6, mem_filter, and_iff_right (mem_univ _)]))
  have lp : places.length = 27 := by rw [← List.length_map Fin.val, pp]; exact hp.1
  have inp : ∀ p, p ∈ places ↔ p ∈ w.2 := fun p => by rw [List.mem_filter, decide_eq_true_iff, and_iff_right (List.mem_finRange p)]
  let leaves : List (ℕ × Bytes) := .ofFn fun n : Fin 27 => ((places.getD n 0).val, .ofFn (leaf (places.getD n 0) n))
  have same : leaves = pos.zipIdx.map fun (p, n) => (p, digest H level192 "glaze-proof/leaf" (encodeString (K.context b) ++ le 4 p ++
      elements (leafValues level192 m e γt n (point p)) ++ part m.salts (n * level192.salt) level192.salt)) := by
    refine List.ext_getElem (by simp [leaves, ← pp, lp]) fun n k1 k2 => ?_
    have hn : n < 27 := by simpa [leaves] using k1
    have ls : (part m.salts (n * 24) 24).length = 24 := by
      have : m.salts.length = 27 * 24 := sM.salts
      simp only [part, List.length_take, List.length_drop]; omega
    have at' : pos[n]'(by rw [hp.1]; exact hn) = (places.getD n 0).val := by
      simp only [← pp, List.getElem_map, List.getD_eq_getElem _ _ (lp ▸ hn : n < places.length)]
    simp only [leaves, List.getElem_ofFn, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, at']
    refine Prod.ext rfl ((R (.leaf b _ _ _) hb).trans ?_)
    show digest H level192 _ (_ ++ elements _ ++ List.ofFn (salt n)) = _
    rw [ofFn_fix 24 _ ls, g2, g4, ← leaf_values _ m (hπ π₀.shown) sM.cols γt e n hn (places.getD n 0)]
    rfl
  have len : ∀ y ∈ leaves, y.2.length = 48 := fun y hy => by obtain ⟨n, rfl⟩ := List.mem_ofFn.1 hy; exact List.length_ofFn
  have nd (l r : Bytes) (hl : l.length = 48) (hr : r.length = 48) : digest H level192 "glaze-proof/node" (l ++ r) = nodeAt g l r := by
    rw [nodeAt, show List.ofFn (g (.node (fix 48 l) (fix 48 r))) = digest H level192 "glaze-proof/node" (.ofFn (fix 48 l) ++ .ofFn (fix 48 r)) from
      R (.node _ _) trivial, ofFn_fix 48 _ hl, ofFn_fix 48 _ hr]
  have leads : Opens H level192 (K.context b) m γt e pos ↔ LeadsTo (nodeAt g) leaves m.nodes m.root := by
    unfold Opens
    rw [← same]
    exact ⟨leadsTo_congr _ _ (fun l r => digest_48 H _ _) nd _ _ _ len sM.nodes.2,
      leadsTo_congr _ _ (fun l r => List.length_ofFn) (fun l r hl hr => (nd l r hl hr).symm) _ _ _ len sM.nodes.2⟩
  let shown (p : Fin 8192) : Option Column := if p ∈ places then
    some (top (places.idxOf p), salt (places.idxOf p), (pathOf (nodeAt g) 13 (leaves, m.nodes) p).map (fix 48)) else none
  let π : Glaze.Game.Proof := { π₀ with shown }
  have built : fixed g (rebuilt b s d x B) = .pure (if LeadsTo (nodeAt g) leaves m.nodes m.root then some π else none) := by
    have up := fixed_rising g (List.range 13) (leaves, m.nodes)
    rw [List.length_range] at up
    rw [rebuilt, hm, Option.elim_some, fixed_ora, fixed_ora, fixed_ora, if_neg (not_not.2 lp),
      fixed_bind g _ _ _ (fixed_each g 27 _ (fun n => leaf (places.getD n 0) n) fun n => rfl), fixed_bind g _ _ _ up]
    refine congrArg PMF.pure ?_
    unfold LeadsTo
    cases (List.range 13).foldlM (fun s _ => climb (nodeAt g) s.1 s.2) (leaves, m.nodes) with
    | none => rw [if_neg nofun]; rfl
    | some r => simp only [Option.map_some, Option.bind_some, Option.some.injEq]; rfl
  have blk : digest H level192 "glaze-proof/block-commitment" (encodeString (K.context b) ++ m.root ++ elements m.test) =
      (List.ofFn d ++ more).take level192.hash ↔ g (.block b π₀.root π₀.test) = d := by
    rw [List.take_append_of_le_length (by simp [level192]), List.take_of_length_le (by simp [level192]), c1, c2,
      ← show List.ofFn (g (.block b π₀.root π₀.test)) = digest H level192 "glaze-proof/block-commitment" (encodeString (K.context b) ++
        List.ofFn π₀.root ++ elements (flat π₀.test)) from R (.block b π₀.root π₀.test) hb, List.ofFn_inj]
  have ids : Checks level192 { inputOf K b s d x with block := .ofFn d ++ more } m γ e ↔
      Identities t (g (.mix t)) π₀.q (g (.points t π₀.q)) π₀.v.1 := by
    rw [checks_block, identities_ruled g3, g4]
    exact identities_iff K b s d x _ m (hπ π₀.shown) γ (matrix_sized h2) e (points_of (L := level192) h3)
  refine congrArg some (decide_eq_decide.2 ?_)
  show (digest H level192 _ (encodeString (K.context b) ++ m.root ++ elements m.test) = (List.ofFn d ++ more).take _ ∧ _ ∧ Opens H level192 (K.context b) m γt e pos ∧ _) ↔ _
  rw [blk, leads, ids, built]
  constructor
  · rintro ⟨a1, a2, a3, a4⟩
    refine ⟨π, by rw [if_pos a3], (fixed_check g π b s d x).trans (congrArg PMF.pure (eq_true ⟨hc, a1, Fin.ext a2, fun p hp' => ?_, a4⟩))⟩
    have fst : leaves.map Prod.fst = pos := by rw [same, List.map_map]; simp [Function.comp_def]
    have c := (inp p).2 hp'
    have k : places.idxOf p < 27 := lp ▸ List.idxOf_lt_length_iff.2 c
    have back : places.getD (places.idxOf p) 0 = p := by rw [List.getD_eq_getElem _ _ (lp ▸ k), List.getElem_idxOf]
    have := paths_up (fun l r => g (.node l r)) m.root (List.range 13) (leaves, m.nodes) (fst ▸ hp.2.1) a3
      (p.val, .ofFn (leaf p (places.idxOf p))) (List.mem_ofFn.2 ⟨⟨_, k⟩, by simp only [back]⟩) (by rw [List.length_range]; exact p.2)
    rw [List.length_range, fix_ofFn] at this
    rw [if_pos hp']
    simp only [π, shown, if_pos c, Option.bind_some]
    exact this
  · rintro ⟨π', a, c⟩
    have a := pure_same a
    by_cases k : LeadsTo (nodeAt g) leaves m.nodes m.root
    swap; · rw [if_neg k] at a; cases a
    rw [if_pos k] at a
    cases a
    obtain ⟨-, a1, a2, -, a4⟩ := of_eq_true (pure_same ((fixed_check g π b s d x).symm.trans c))
    exact ⟨a1, congrArg Fin.val a2, k, a4⟩

end Refine.Glaze.Argument
