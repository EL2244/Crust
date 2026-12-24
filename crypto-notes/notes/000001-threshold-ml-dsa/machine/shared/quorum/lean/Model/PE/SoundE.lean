import Model.PE.SoundD
set_option linter.unusedSectionVars false
namespace E2E.PE.Snd
open Lean.Grind MM MM.Pg Fields Classical
attribute [local irreducible] keygen keygenShape Par.rounds Par.plc Par.zp Par.log

theorem tab_getD {α : Type} {n k : Nat} (g : Nat → α) (d : α) (h : k < n) : (tab n g).getD k d = g k := by
  simp [tab, List.getD_eq_getElem?_getD, h]
theorem tab_len {α : Type} (n : Nat) (g : Nat → α) : (tab n g).length = n := by simp [tab]
theorem getD_left {α : Type} (a b : List α) (d : α) {k : Nat} (h : k < a.length) : (a ++ b).getD k d = a.getD k d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_right {α : Type} (a b : List α) (d : α) {n : Nat} (h : a.length = n) (k : Nat) :
    (a ++ b).getD (n + k) d = b.getD k d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (show a.length ≤ n + k by omega), h]
section
variable {F E : Type} [Field F] [Field E] (X : Ext F E)
theorem coords_getD (x : E) {k : Nat} (h : k < X.dim) : (coords X x).getD k 0 = X.coord x k := tab_getD _ _ h
theorem opens_at {pt : Id → F} {f : Nat} {G H : List Id} (hG : Distinct pt G) (hl : f + 1 ≤ G.length) {e : Id → List F}
    {lo hi : Nat} (fit : FitAll pt f G e lo hi) (o : Nat) (h1 : lo ≤ o) (h2 : o + X.dim ≤ hi) {own : Id → E}
    (hown : ∀ j ∈ H, ∀ k, k < X.dim → (e j).getD (o + k) 0 = X.coord (own j) k) :
    Opens (fun i => X.emb (pt i)) f G H own (eltAt X (valAt pt G e) o) := by
  refine ⟨fun j => eltAt X ((e j).getD · 0) o, fun j hj => ?_, X.fit_ofCoords fun k hk => ?_⟩
  · exact (X.ofCoords_congr (hown j hj)).trans (X.ofCoords_coord _)
  · obtain ⟨v, hv⟩ := (fit (o + k) (by omega) (by omega)).fit
    have := hv.eq_interp hG hl
    subst this; exact hv
theorem comb_congr {V V' : Type} {b : Nat → V} {b' : Nat → V'} {n : Nat} {w : Nat → V} {w' : Nat → V'} (γ : E) {s : V → F}
    {s' : V' → F} (h1 : ∀ k, k < X.dim → s (b k) = s' (b' k)) (h2 : ∀ t, t < n → s (w t) = s' (w' t)) :
    comb X b n w γ s = comb X b' n w' γ s' := by
  unfold comb
  rw [X.ofCoords_congr h1, lsum_congr fun t ht => by rw [h2 t (List.mem_range.1 ht)]]
end

section
variable {R : Par} (h : R.Ok) [Plain R] (hk : R.kind ≠ .reshare) {ω : Om} {t : RunSt} {c0 : List Common}
  (st : Struct R t c0) (ow : Owned R ω t c0)
omit h hk in
theorem shP_head (v : View) (j : Id) {a b : List Reply} (e : a <+: b) (h1 : 1 ≤ a.length) :
    R.shP v j a = R.shP v j b ∧ R.shQ v j a = R.shQ v j b := by
  obtain ⟨u, rfl⟩ := e
  cases a with
  | nil => cases h1
  | cons x a => exact ⟨by funext y; cases y <;> rfl, by funext y; cases y <;> rfl⟩
include h hk st ow
theorem ent_at {r : Nat} {L : Lst} (hr : r < R.k + 6) (h1 : 1 ≤ r) (e : R.lst r = some L) {j : Id} (hj : j ∈ R.hon L.snd) :
    ∃ tr : List Reply, tr.length = r ∧ tr.map (·.com) = c0.take r ∧ R.shP (R.viewAt ω t j) j tr = shAtP R ω t j ∧
      R.shQ (R.viewAt ω t j) j tr = shAtQ R ω t j ∧ (c0.getD r .nil).ents j = (R.sendKB (R.viewAt ω t j) j tr).ent := by
  have hS : j ∈ R.hon R.S := mem_hon.2 ⟨lst_snd h hk e (mem_hon.1 hj).1, (mem_hon.1 hj).2⟩
  have l := st.long hS
  have l' : ((t.tr j).take r).length = r := by rw [List.length_take]; omega
  have p := shP_head (R := R) (R.viewAt ω t j) j (List.take_prefix r (t.tr j)) (by omega)
  refine ⟨(t.tr j).take r, l', ?_, p.1, p.2, ow r L hr e j hj⟩
  rw [← st.coms j hS, List.take_take, List.map_take, Nat.min_eq_left (by omega)]
theorem ent_coin {c : Nat} (hc : c ≤ 2) {j : Id} (hj : j ∈ R.hon R.D) :
    ((c0.getD (R.k + 2 * c) .nil).ents j).p = coords XP (R.layout.elt c (shAtP R ω t j)) ∧
    (c = 0 → ((c0.getD R.k .nil).ents j).q = tab 32 fun k => shAtQ R ω t j (.inl k)) := by
  have z := (sz h hk).k_ge
  have hD := (mem_hon.1 hj).1
  have e : ∃ L, R.lst (R.k + 2 * c) = some L ∧ L.snd = R.D := by
    unfold Par.lst
    rw [if_neg (npk R), if_neg (by omega), if_neg hk]
    by_cases c0 : c = 0
    · rw [if_pos (by omega)]; exact ⟨_, rfl, rfl⟩
    · rw [if_neg (by omega), if_pos (by omega)]; exact ⟨_, rfl, rfl⟩
  obtain ⟨L, e, e'⟩ := e
  obtain ⟨tr, a1, -, a3, a4, a5⟩ := ent_at h hk st ow (by omega) (by omega) e (e' ▸ hj)
  unfold Par.sendKB at a5
  simp only [a1, a3, a4] at a5
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (fun x => x hD)] at a5
  have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases this with rfl | rfl | rfl
  · rw [if_pos (by omega)] at a5
    exact ⟨congrArg Vec.p a5, fun _ => congrArg Vec.q a5⟩
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)] at a5
    exact ⟨congrArg Vec.p a5, fun x => nomatch x⟩
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)] at a5
    exact ⟨congrArg Vec.p a5, fun x => nomatch x⟩
theorem ent_gate {j : Id} (hj : j ∈ R.hon R.S) :
    (c0.getD (R.k + 5) .nil).ents j = R.gate j c0 (shAtP R ω t j) (shAtQ R ω t j) := by
  have z := (sz h hk).k_ge
  have e : ∃ L, R.lst (R.k + 5) = some L ∧ L.snd = R.S := by
    unfold Par.lst
    rw [if_neg (npk R), if_neg (by omega), if_neg hk, if_neg (by omega), if_neg (by omega), if_pos rfl]; exact ⟨_, rfl, rfl⟩
  obtain ⟨L, e, e'⟩ := e
  obtain ⟨tr, a1, a2, a3, a4, a5⟩ := ent_at h hk st ow (by omega) (by omega) e (e' ▸ hj)
  unfold Par.sendKB at a5
  simp only [a1, a2, a3, a4] at a5
  rw [if_neg (by omega), if_pos trivial] at a5
  have e2 : R.s2 (c0.take (R.k + 5)) = R.s2 c0 := by funext x; unfold Par.s2; rw [getD_take' _ (by omega)]
  have e4 : R.s4 (c0.take (R.k + 5)) = R.s4 c0 := by funext x; unfold Par.s4; rw [getD_take' _ (by omega)]
  have ec : ∀ r, r < R.k + 5 → R.coinAt (c0.take (R.k + 5)) r = R.coinAt c0 r := fun r hr => by
    unfold Par.coinAt; rw [getD_take' _ hr]
  have eq : R.coinQ (c0.take (R.k + 5)) = R.coinQ c0 := by unfold Par.coinQ; rw [getD_take' _ (by omega)]
  rw [a5]
  simp only [Par.gate, e2, e4, eq, ec R.k (by omega), ec (R.k + 2) (by omega), ec (R.k + 4) (by omega), List.take_take,
    Nat.min_eq_left (show R.k ≤ R.k + 5 by omega)]
omit ow in
theorem test_at {r : Nat} (hr : r < R.k + 6) : ∃ cs : List Common, cs.length = r ∧ R.testKB cs (c0.getD r .nil) :=
  ⟨c0.take r, by rw [List.length_take, st.len]; omega, (st.tests r hr).1⟩

theorem passP (s : {v // InP R v} → Id → FP) (hs : ∀ j ∈ R.hon R.S, ∀ v, s v j = shAtP R ω t j v.1) :
    (staticS h hk).PassAt s (logS R (c0.take R.k)) (R.s2 c0) (R.s4 c0) := by
  have dD : Distinct ptP R.D := distinct_sub h hpP (D_nodup h) (D_sub h)
  have dS : Distinct ptP R.S := distinct_sub h hpP (S_nodup h) fun _ x => x
  have lD : R.f + 1 ≤ R.D.length := by have := D_len h; omega
  have lS : R.f + 1 ≤ R.S.length := by have := h.S_len; omega
  have dim : XP.dim = 12 := Setting.dimP
  have cl : ∀ x, (coords XP x).length = 12 := fun x => (tab_len _ _).trans dim
  have hs' : ∀ j ∈ R.hon R.D, (fun v => s v j) = fun v => shAtP R ω t j v.1 := fun j hj => funext (hs j (HD_HS h hk hj))
  obtain ⟨a0, l0, t0⟩ := test_at h hk st (r := R.k) (by omega)
  obtain ⟨a2, l2, t2⟩ := test_at h hk st (r := R.k + 2) (by omega)
  obtain ⟨a4, l4, t4⟩ := test_at h hk st (r := R.k + 4) (by omega)
  obtain ⟨a5, l5, t5⟩ := test_at h hk st (r := R.k + 5) (by omega)
  have f0 := (t0.2.2.2.1 l0).1
  have f2 := t2.2.2.2.2.1 l2
  have f4 := t4.2.2.2.2.2.1 l4
  have f5 := t5.2.2.2.2.2.2 l5
  have coin : ∀ c, c ≤ 2 → ∀ j ∈ R.hon R.D, ∀ k, k < XP.dim → ((c0.getD (R.k + 2 * c) .nil).ents j).p.getD (0 + k) 0 =
      XP.coord ((layS R).elt c fun v => s v j) k := fun c hc j hj k hk' => by
    rw [(ent_coin h hk st ow hc hj).1, Nat.zero_add, coords_getD _ _ hk', hs' j hj]; rfl
  have gD : ∀ j ∈ R.hon R.D, ∃ a, ((c0.getD (R.k + 5) .nil).ents j).p = coords XP a ++
      (coords XP ((layS R).X2 (logS R (c0.take R.k)) (R.coinAt c0 R.k) (R.coinAt c0 (R.k + 2)) (fun v => s v j) (R.coinAt c0 (R.k + 4))) ++
      (coords XP ((layS R).Y2 (logS R (c0.take R.k)) (R.coinAt c0 (R.k + 2)) (fun v => s v j) (R.coinAt c0 (R.k + 4))) ++
      (coords XP ((layS R).z2 (logS R (c0.take R.k)) (R.coinAt c0 R.k) (R.s2 c0) (R.coinAt c0 (R.k + 2)) (R.s4 c0)
        (R.coinAt c0 (R.k + 4)) fun v => s v j) ++
      coords XP (comb XP (R.layout.el R.layout.eblind) (R.c1 - 12) .inl (R.coinAt c0 R.k) (shAtP R ω t j))))) := fun j hj => by
    rw [ent_gate h hk st ow (HD_HS h hk hj), hs' j hj, ← X2_ren, ← Y2_ren, ← z2_ren, ren_logS h hk, ren_layS]
    unfold Par.gate
    simp only [(mem_hon.1 hj).1, if_true, List.append_assoc]
    exact ⟨_, rfl⟩
  refine ⟨R.coinAt c0 R.k, R.coinAt c0 (R.k + 2), R.coinAt c0 (R.k + 4), _, _, _, _, _,
    opens_at XP dD lD f0 0 (by omega) (by omega) (coin 0 (by omega)),
    opens_at XP dD lD f2 0 (by omega) (by omega) (coin 1 (by omega)),
    opens_at XP dD lD f4.1 0 (by omega) (by omega) (coin 2 (by omega)), f4.2,
    opens_at XP dD lD f5.2.2.1 12 (by omega) (by omega) fun j hj k hk' => ?_,
    opens_at XP dD lD f5.2.2.1 24 (by omega) (by omega) fun j hj k hk' => ?_,
    opens_at XP dD lD f5.2.2.1 36 (by omega) (by omega) fun j hj k hk' => ?_,
    opens_at XP dD lD f5.2.2.1 48 (by omega) (by omega) fun j hj k hk' => ?_,
    opens_at XP dS lS f5.1 0 (by omega) (by omega) fun j hj k hk' => ?_, f5.2.2.2⟩
  · obtain ⟨a, ea⟩ := gD j hj
    rw [ea, getD_right _ _ _ (cl _), getD_left _ _ _ (by rw [cl]; omega), coords_getD _ _ hk']
    exact congrArg (XP.coord · k) rfl
  · obtain ⟨a, ea⟩ := gD j hj
    rw [ea, show 24 + k = 12 + (12 + k) by omega, getD_right _ _ _ (cl _), getD_right _ _ _ (cl _),
      getD_left _ _ _ (by rw [cl]; omega), coords_getD _ _ hk']
    exact congrArg (XP.coord · k) rfl
  · obtain ⟨a, ea⟩ := gD j hj
    rw [ea, show 36 + k = 12 + (12 + (12 + k)) by omega, getD_right _ _ _ (cl _), getD_right _ _ _ (cl _),
      getD_right _ _ _ (cl _), getD_left _ _ _ (by rw [cl]; omega), coords_getD _ _ hk']
    exact congrArg (XP.coord · k) rfl
  · obtain ⟨a, ea⟩ := gD j hj
    rw [ea, show 48 + k = 12 + (12 + (12 + (12 + k))) by omega, getD_right _ _ _ (cl _), getD_right _ _ _ (cl _),
      getD_right _ _ _ (cl _), getD_right _ _ _ (cl _), coords_getD _ _ hk']
    refine congrArg (XP.coord · k) (comb_congr XP _ (fun k _ => (hs j (HD_HS h hk hj) ((layS R).el (layS R).eblind k)).symm) fun u hu => ?_)
    rw [hs j (HD_HS h hk hj)]
    exact congrArg (fun n => shAtP R ω t j (.inl n)) (Nat.mod_eq_of_lt (by omega)).symm
  · rw [ent_gate h hk st ow hj]
    unfold Par.gate
    dsimp only
    rw [Nat.zero_add, getD_left _ _ _ (by rw [cl]; omega), coords_getD _ _ hk']
    refine congrArg (XP.coord · k) (comb_congr XP _ (fun k hk' => ?_) fun u hu => ?_) <;> rw [hs j hj]
    · exact congrArg (fun n => shAtP R ω t j (.inr (R.nP + n))) (Nat.mod_eq_of_lt (by omega)).symm
    · exact congrArg (fun n => shAtP R ω t j (.inr n)) (Nat.mod_eq_of_lt (by omega)).symm
theorem passQ (adv : Skel.Hist RunIn RunOut → RunIn) (N : Nat)
    (hs : ∀ j ∈ R.hon R.S, ∀ v, (KQ h hk adv N).sh ω v j = shAtQ R ω t j v.1) : (KQ h hk adv N).Pass ω := by
  have dD : Distinct ptQ R.D := distinct_sub h hpQ (D_nodup h) (D_sub h)
  have dS : Distinct ptQ R.S := distinct_sub h hpQ (S_nodup h) fun _ x => x
  have lD : R.f + 1 ≤ R.D.length := by have := D_len h; omega
  have lS : R.f + 1 ≤ R.S.length := by have := h.S_len; omega
  have dim : XQ.dim = 32 := Setting.dimQ
  obtain ⟨a0, l0, t0⟩ := test_at h hk st (r := R.k) (by omega)
  obtain ⟨a5, l5, t5⟩ := test_at h hk st (r := R.k + 5) (by omega)
  refine ⟨R.coinQ c0, _, opens_at XQ dD lD (t0.2.2.2.1 l0).2 0 (by omega) (by omega) fun j hj k hk' => ?_,
    opens_at XQ dS lS (t5.2.2.2.2.2.2 l5).2.1 0 (by omega) (by omega) fun j hj k hk' => ?_⟩
  · rw [(ent_coin h hk st ow (c := 0) (by omega) hj).2 rfl, Nat.zero_add, tab_getD _ _ (by omega)]
    refine .trans ?_ (XQ.coord_ofCoords _ k hk').symm
    rw [hs j (HD_HS h hk hj)]
    exact congrArg (fun n => shAtQ R ω t j (.inl n)) (Nat.mod_eq_of_lt (by omega)).symm
  · rw [ent_gate h hk st ow hj]
    unfold Par.gate
    dsimp only
    rw [Nat.zero_add, coords_getD _ _ hk']
    refine congrArg (XQ.coord · k) (comb_congr XQ _ (fun k hk' => ?_) fun u hu => ?_) <;> rw [hs j hj]
    · exact congrArg (fun n => shAtQ R ω t j (.inr (R.nq + n))) (Nat.mod_eq_of_lt (by omega)).symm
    · exact congrArg (fun n => shAtQ R ω t j (.inr n)) (Nat.mod_eq_of_lt (by omega)).symm
end

end E2E.PE.Snd
