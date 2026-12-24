import Freshet.Dealing.Proof.NamingVotes
/-! # The second layer of the reduction loses little (proof of `NamingStep`)

The game with no name in the digests and the views game behind the second layer are coupled move by move. Their states are
equal and their tables are related (`Naming.Tabs`). Each `tab` that an honest party holds is noted under the session of its
key, so the renamed input of a vote's digest is the one that the views game hashes. Each of the `n` moves that may draw a
digest breaks the coupling with chance at most `n/2^512`. -/
set_option exponentiation.threshold 600
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function
open scoped ENNReal
namespace Naming

variable {G : Setting} {n m : ℕ} {names : Bytes → ℕ} {s : VS G} {T T' : TV G} {a : Rho × Mat}

/-! ## Tables -/
theorem owner_within {j : ℕ} {ents : Ents G} (h : G.Within j ents) {k : Fin G.L} (e : ents j k ≠ none) :
    G.owner ents = j / G.K := by
  have ex : ∃ j n, ents j n ≠ none := ⟨j, k, e⟩
  obtain ⟨k', e'⟩ := Nat.find_spec ex
  rw [Setting.owner, dif_pos ex]
  exact h _ k' e'
theorem hV_table (extra : Bytes) (ents : Ents G) : hV a (.oracle (.table extra ents)) (s, T') =
    (roV (tableAt extra ents) T').map fun r : Dig × TV G => (r.1, s, r.2) := by
  show (lawWith roV ((·, s) <$> call (tableAt extra ents)) T').map _ = _
  rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem run_noted (extra : Bytes) (ents : Ents G) : lawWith (hV a) (noted extra ents names) (s, T') =
    (roV (tableAt extra ents) T').map fun r : Dig × TV G =>
      ((r.1, update names (List.ofFn r.1) (G.owner ents)), s, r.2) := by
  rw [noted, lawWith_map, vcall, lawWith_call, hV_table, PMF.map_comp]; rfl
theorem Held.noted (h : Held s names T) {ents : Ents G} {m' : ℕ} {r r' : Dig × TV G} (e : Noted n m' names T ents r r') :
    Held s (update names (List.ofFn r.1) (G.owner ents)) r.2 := fun i j tab ent c =>
  have ⟨b1, b2, b3⟩ := h i j tab ent c
  ⟨b1, e.sub b2, fun k hk => (e.keep tab b2).trans (b3 k hk)⟩
/-- **A call of a table's digest.** -/
theorem table_step (h : Inv n m (s, T) (names, s, T')) (hm : 1 ≤ m) (extra : Bytes) (ents : Ents G) :
    Coupled (After n (m - 1)) 1 (n * (1 / 2 ^ 512)) (under roV (bareStep a) (.oracle (.table extra ents)) (s, T))
      (under (hV a) naming (.oracle (.table extra ents)) (names, s, T')) := by
  show Coupled _ _ _ (hV a (.oracle (.table extra ents)) (s, T)) ((lawWith (hV a) (noted extra ents names) (s, T')).map _)
  rw [hV_table, run_noted, PMF.map_comp]
  refine Coupled.map ((call_table h.tabs hm extra ents).mono (fun r r' e => ?_) le_rfl le_rfl)
  have e1 := e.same
  refine ⟨e1, rfl, ?_, h.shape, ?_⟩
  · show Tabs n (m - 1) (update names (List.ofFn r'.1) (G.owner ents)) r.2 r'.2
    rw [← e1]; exact e.tabs
  · show Held s (update names (List.ofFn r'.1) (G.owner ents)) r.2
    rw [← e1]; exact h.held.noted e
/-- The state after party `i` took a table for key `j`. -/
def entered (s : VS G) (i : Party G) (j : ℕ) (ents : Ents G) (tab : Dig) : VS G :=
  { s with tabs := update s.tabs i (update (s.tabs i) j (some (tab, ents j))) }
/-- **A table for an honest party.** -/
theorem entry_step (h : Inv n m (s, T) (names, s, T')) (hm : 1 ≤ m) (i : Party G) (j : ℕ) (extra : Bytes) (ents : Ents G) :
    Coupled (After n (m - 1)) 1 (n * (1 / 2 ^ 512)) (under roV (bareStep a) (.entry i j extra ents) (s, T))
      (under (hV a) naming (.entry i j extra ents) (names, s, T')) := by
  have refuse : Coupled (After n (m - 1)) 1 (n * (1 / 2 ^ 512)) (PMF.pure (false, s, T)) (PMF.pure (false, names, s, T')) :=
    (Coupled.pure ⟨rfl, rfl, h.tabs.mono (Nat.sub_le _ _), h.shape, h.held⟩).mono (fun _ _ e => e) le_rfl zero_le
  by_cases hw : G.Within j ents
  swap
  · simp only [under, bareStep, naming, if_neg hw, lawWith_pure, PMF.pure_map]; exact refuse
  have eL : under roV (bareStep a) (.entry i j extra ents) (s, T) = hV a (.entry i j extra ents) (s, T) := by
    simp only [under, hV, bareStep, if_pos hw]
  have eR : under (hV a) naming (.entry i j extra ents) (names, s, T') =
      ((hV a (.entry i j extra ents) (s, T')).bind fun r : Bool × VS G × TV G => lawWith (hV a)
        (if r.1 then (fun r => (true, r.2)) <$> noted extra ents names else pure (false, names)) r.2).map
          fun r => (r.1.1, r.1.2, r.2) := by
    simp only [under, naming, if_pos hw]; rfl
  rw [eL, eR]
  by_cases c : i ∉ G.views.C ∧ (s.nonces j 0).isSome ∧ s.tabs i j = none ∧ Views.Rising (St := G.views) (ents j)
  swap
  · have e : ∀ U, hV a (.entry i j extra ents) (s, U) = PMF.pure (false, s, U) := fun U => by
      have es : Views.step G.views a (.entry i j extra ents) s = pure (false, s) := if_neg c
      show (lawWith roV (Views.step G.views a (.entry i j extra ents) s) U).map _ = _
      rw [es, lawWith_pure, PMF.pure_map]
    rw [e, e, PMF.pure_bind, if_neg Bool.false_ne_true, lawWith_pure, PMF.pure_map]
    exact refuse
  have e : ∀ U, hV a (.entry i j extra ents) (s, U) =
      (roV (tableAt extra ents) U).map fun r : Dig × TV G => (true, entered s i j ents r.1, r.2) := fun U => by
    have es : Views.step G.views a (.entry i j extra ents) s =
        call (tableAt extra ents) >>= fun tab : Dig => pure (true, entered s i j ents tab) := if_pos c
    show (lawWith roV (Views.step G.views a (.entry i j extra ents) s) U).map _ = _
    rw [es, lawWith_call_seq, PMF.map_bind]
    simp only [lawWith_pure, PMF.pure_map]; rfl
  have e2 : ((hV a (.entry i j extra ents) (s, T')).bind fun r : Bool × VS G × TV G => lawWith (hV a)
        (if r.1 then (fun r => (true, r.2)) <$> noted extra ents names else pure (false, names)) r.2) =
      (roV (tableAt extra ents) T').map fun r : Dig × TV G =>
        ((true, update names (List.ofFn r.1) (G.owner ents)), entered s i j ents r.1, r.2) := by
    rw [e, PMF.bind_map]
    refine bind_congr_support _ fun r hr => ?_
    have e3 : r.2 (tableAt extra ents) = some r.1 := by rw [(mem_ro _ hr).1, update_self]
    simp only [Function.comp_def, if_true]
    rw [lawWith_map, run_noted, roV, ro_some _ e3, PMF.pure_map, PMF.pure_map]
  rw [e2, e, PMF.map_comp]
  refine Coupled.map ((call_table h.tabs hm extra ents).mono (fun r r' nt => ?_) le_rfl le_rfl)
  have e1 := nt.same
  refine ⟨rfl, congrArg (entered s i j ents) e1, ?_, h.shape, ?_⟩
  · show Tabs n (m - 1) (update names (List.ofFn r'.1) (G.owner ents)) r.2 r'.2
    rw [← e1]; exact nt.tabs
  · show Held (entered s i j ents r.1) (update names (List.ofFn r'.1) (G.owner ents)) r.2
    rw [← e1]
    intro i' j' tab ent c'
    by_cases hi : i' = i ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := hi
      simp only [entered, update_self, Option.some.injEq] at c'
      have c1 : r.1 = tab := congrArg Prod.fst c'
      have c2 : ents j' = ent := congrArg Prod.snd c'
      subst c1 c2
      exact ⟨h.shape.2 j' 0 (Option.isSome_iff_ne_none.1 c.2.1), nt.mem, fun k hk => by rw [update_self, owner_within hw hk]⟩
    · refine h.held.noted nt i' j' tab ent (Eq.trans ?_ c')
      by_cases hi' : i' = i
      · subst hi'; simp only [entered, update_self, update_of_ne fun e => hi ⟨rfl, e⟩]
      · simp only [entered, update_of_ne hi']

/-! ## Keys, nonces and locks -/
theorem key_keeps (j : ℕ) (r : ZMod 512) (o : Vec 6 Fq) : Leaves (Keeps s) (Views.step G.views a (.key j r o) s) := by
  simp only [Views.step]
  split_ifs with c
  · refine fun _ _ => ⟨rfl, fun h => ⟨fun j' e => ?_, h.2⟩⟩
    by_cases e' : j' = j
    · exact e' ▸ c.1
    · exact h.1 j' (by simpa only [update_of_ne e'] using e)
  · exact keeps_refl _
theorem table_keeps (j : ℕ) (g : Fin G.views.L → ZMod 512) : Leaves (Keeps s) (Views.step G.views a (.table j g) s) := by
  simp only [Views.step]
  split_ifs with c
  · refine fun _ _ => ⟨rfl, fun h => ⟨h.1, fun j' k e => ?_⟩⟩
    by_cases e' : j' = j
    · exact e' ▸ h.1 j (Option.isSome_iff_ne_none.1 c.1)
    · exact h.2 j' k (by simpa only [update_of_ne e'] using e)
  · exact keeps_refl _
theorem deal_keeps (v : ℕ) (ψ) : Leaves (Keeps s) (Views.step G.views a (.deal v ψ) s) := by
  simp only [Views.step]
  split_ifs
  exacts [fun _ => ⟨rfl, id⟩, keeps_refl _]

/-- **Each move is coupled.** -/
theorem move_step (x : VMove G) (u : VS G × TV G) (u' : (Bytes → ℕ) × VS G × TV G) (hx : (drawsDigest x).toNat ≤ m)
    (h : Inv n m u u') : Coupled (After n (m - (drawsDigest x).toNat)) 1 ((drawsDigest x).toNat * (n * (1 / 2 ^ 512)))
      (under roV (bareStep a) x u) (under (hV a) naming x u') := by
  obtain ⟨s, T⟩ := u
  obtain ⟨names, s', T'⟩ := u'
  obtain rfl : s = s' := h.same
  have quiet : ∀ y : VMove G, (Views.step G.views a y s).Calls marked 0 → Leaves (Keeps s) (Views.step G.views a y s) → ∀ k ε,
      Coupled (After n (m - k)) 1 ε (hV a y (s, T))
        ((lawWith (hV a) ((·, names) <$> vcall y) (s, T')).map fun r => (r.1.1, r.1.2, r.2)) := fun y h1 h2 k ε =>
    (passed h (even_quiet (h.tabs.mono (Nat.sub_le m k)) h1) h2).mono (fun _ _ e => e) le_rfl zero_le
  cases x with
  | hash x => exact quiet (.hash x) (hashH_quiet x).map (fun _ => keeps_refl _) _ _
  | key j r o =>
    refine quiet (.key j r o) ?_ (key_keeps j r o) _ _
    simp only [Views.step]; exact Prog.Calls.ite (fun _ _ => trivial) trivial
  | table j g =>
    refine quiet (.table j g) ?_ (table_keeps j g) _ _
    simp only [Views.step]; exact Prog.Calls.ite (fun _ _ => trivial) trivial
  | deal v ψ =>
    refine quiet (.deal v ψ) ?_ (deal_keeps v ψ) _ _
    simp only [Views.step]; exact Prog.Calls.ite (fun _ => trivial) trivial
  | entry i j extra ents => exact (entry_step h hx i j extra ents).mono (fun _ _ e => e) le_rfl (by simp [drawsDigest])
  | notarize i v M =>
    exact (passed (y := .notarize i v M) h (notarize_even h hx i v M) (notarize_keeps _ i v M)).mono (fun _ _ e => e)
      le_rfl zero_le
  | finalize i v M φ listed chks =>
    exact (passed (y := .finalize i v M φ listed chks) h (finalize_even h hx i v M φ listed chks)
      (finalize_keeps _ i v M φ listed chks)).mono (fun _ _ e => e) le_rfl zero_le
  | oracle z =>
    cases z
    case table extra ents => exact (table_step h hx extra ents).mono (fun _ _ e => e) le_rfl (by simp [drawsDigest, Views.Move.isG])
    case digest x =>
      exact (passed (y := .oracle (.digest (namedInput names x))) h
        (even_digest (K := fun d => pure (d, s)) h.tabs hx rfl fun _ => trivial) fun _ => keeps_refl _).mono (fun _ _ e => e)
        le_rfl zero_le
    all_goals exact quiet (.oracle _) (hashG_quiet rfl).map (fun _ => keeps_refl _) _ _

/-! ## The two games -/
theorem inv_start : Inv n n ((.empty, fun _ => none) : VS G × TV G) (fun _ => G.U, .empty, fun _ => none) := by
  refine ⟨rfl, ⟨fun _ _ => rfl, fun _ => rfl, fun _ e => absurd rfl e, fun _ _ _ e => ?_, ?_⟩,
    ⟨fun _ e => absurd rfl e, fun _ _ e => absurd rfl e⟩, fun _ _ _ _ e => ?_⟩
  · cases e
  · have : Used (fun _ => none : TV G) = ∅ := by ext d; simp [Used]
    simp [this]
  · cases e
/-- The test at the end of either game. -/
def endV (a : Rho × Mat) (F : Views.Forgery) (w : VS G × TV G) : ℝ≥0∞ :=
  mean (lawWith roV (Views.valid a w.1 F) w.2) fun o => ind (o.1 ∧ Views.fewFinal w.1 F.M)
theorem valid_quiet (F : Views.Forgery) : (Views.valid a s F).Calls marked 0 := by
  unfold Views.valid
  split
  · trivial
  · exact bind0 (Prog.Calls.accepts hashH_quiet _ _ _ _) fun _ => trivial
theorem lazy_true (p : Views.O G.views Prop) :
    lazy Views.Point.law p (fun _ => none) True = mean (lawWith roV p fun _ => none) fun r => ind r.1 := by
  rw [lazy_eq_lawWith, ← mean_ind_true, mean_map]; rfl
theorem bareChance_eq (𝔅 : Views.Adversary G.views) : bareChance 𝔅 = (mean (unif (Rho × Mat)) fun a =>
    mean (lawWith (under roV (bareStep a)) (𝔅 a) (.empty, fun _ => none)) fun r => endV a r.1 r.2).toReal := by
  unfold bareChance bareGame
  rw [lazy_true, mean_lawWith_sample_seq]
  congr 2; funext a
  rw [mean_lawWith_seq, mean_lawWith_serve]
  congr 1; funext r
  simp only [mean_lawWith_seq, mean_lawWith_pure, endV]
theorem behindChance_eq (𝔅 : Views.Adversary G.views) : Views.chance G.views Views.fewFinal (behind 𝔅) =
    (mean (unif (Rho × Mat)) fun a => mean (lawWith (under (hV a) naming) (𝔅 a) (fun _ => G.U, .empty, fun _ => none))
      fun r => endV a r.1 r.2.2).toReal := by
  unfold Views.chance Views.game
  rw [lazy_true, mean_lawWith_sample_seq]
  congr 2; funext a
  rw [mean_lawWith_seq, mean_lawWith_serve]
  unfold behind
  rw [mean_lawWith_map, mean_lawWith_serve]
  congr 1; funext r
  simp only [mean_lawWith_seq, mean_lawWith_pure, endV]
end Naming

open Naming in
/-- **The second layer.** -/
theorem namingStep : NamingStep := by
  intro G 𝔅 n hn
  have le1 : ∀ a F (w : VS G × TV G), endV a F w ≤ 1 := fun _ _ _ => mean_le_one _ fun _ => ind_le_one _
  have e : ((n : ℝ≥0∞) * (n * (1 / 2 ^ 512))).toReal = (n : ℝ) ^ 2 / 2 ^ 512 := by
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]
    ring
  rw [bareChance_eq, behindChance_eq, ← e]
  refine toReal_le_add (mean_ne_top _ fun _ => mean_le_one _ fun _ => le1 ..)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp))) ?_
  rw [← mean_add_const]
  refine mean_mono _ fun a _ => ?_
  have c := Coupled.run (Inv := Inv n) (c := fun x => (drawsDigest x).toNat) (κ := 1) (δ := n * (1 / 2 ^ 512)) le_rfl
    (fun x u u' m hx h => by rw [one_pow]; exact move_step (a := a) x u u' hx h) (Prog.Spent.of_calls (hn a)) inv_start
  rw [one_pow] at c
  have := c (fun r => endV a r.1 r.2) (fun r => endV a r.1 r.2.2) (fun _ => le1 ..) fun r r' ⟨e1, m, i⟩ => by
    have q := run_quiet i.tabs (valid_quiet (a := a) (s := r.2.1) r.1)
      (fun o => ind (o.1 ∧ Views.fewFinal r.2.1 r.1.M)) (fun o => ind (o.1 ∧ Views.fewFinal r.2.1 r.1.M))
      (fun _ => ind_le_one _) fun o o' e => by rw [e.1]
    rw [one_mul, add_zero] at q
    unfold endV
    rw [← e1, ← i.same]
    exact q
  rwa [one_mul] at this
end Freshet.Dealing
