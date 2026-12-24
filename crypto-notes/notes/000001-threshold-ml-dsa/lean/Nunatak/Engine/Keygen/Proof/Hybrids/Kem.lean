import Nunatak.Engine.Keygen.Proof.Hybrids.Shared
/-! # ML-KEM, run by run

The coins of the honest pair's key pair and encapsulation in run `k`, and its uniform secret, may be drawn at the start of
the game. With these values fixed, the game in which run `k` is real is the game with the challenge planted and the real
secret, unless decapsulation fails on these coins; and the game in which run `k` takes the uniform secret is the game with
the challenge planted and that secret (`kem_step`). The link between the two honest parties carries the encapsulation key
and the ciphertext unchanged (`Carried`), so no other ciphertext is decapsulated. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Hybrids
open Classical Function Common Common.Channels Nunatak.Protocol
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Yb ω : Type}

/-- The honest party of the lower number. -/
def lo (c : Party) : Party := if c = 0 then 1 else 0
/-- The honest party of the higher number. -/
def hi (c : Party) : Party := if c = 2 then 1 else 2
theorem lo_lt_hi : ∀ c, lo c < hi c := by decide
theorem pair_up : ∀ c i j : Party, i ≠ c → i < j → third i j = c → i = lo c ∧ j = hi c := by decide
theorem pair_down : ∀ c i j : Party, i ≠ c → j < i → third i j = c → i = hi c ∧ j = lo c := by decide
theorem peer_up : ∀ c i : Party, i ≠ c → i < third i c → i = lo c ∧ third i c = hi c := by decide
theorem peer_down : ∀ c i : Party, i ≠ c → ¬ i < third i c → i = hi c ∧ third i c = lo c := by decide
theorem third_lo_hi : ∀ c : Party, third (lo c) (hi c) = c := by decide
theorem third_hi_lo : ∀ c : Party, third (hi c) (lo c) = c := by decide
theorem third_hi : ∀ c : Party, third (hi c) c = lo c := by decide
theorem third_ne : ∀ c i : Party, i ≠ c → third i c ≠ c := by decide

/-- The coins with the value `a` for party `i` toward party `j`. -/
def setCoin {X : Type} (cs : Party → Party → X) (i j : Party) (a : X) : Party → Party → X :=
  fun i' j' => if i' = i ∧ j' = j then a else cs i' j'
theorem mean_setCoin {X : Type} [Fintype X] [Nonempty X] (i j : Party) (g : (Party → Party → X) → ℝ≥0∞) :
    mean (unif (Party → Party → X)) g = mean (unif X) fun a => mean (unif (Party → Party → X)) fun cs => g (setCoin cs i j a) := by
  have inv : Involutive fun y : X × (Party → Party → X) => (y.2 i j, setCoin y.2 i j y.1) := fun y => by
    refine Prod.ext (by simp [setCoin]) (funext₂ fun a b => ?_)
    by_cases h : a = i ∧ b = j
    · simp [setCoin, h]
    · simp [setCoin, h]
  have e := mean_unif_equiv inv.toPerm fun y => g y.2
  rw [mean_unif_prod, mean_unif_prod] at e
  exact (mean_const (unif X) _).symm.trans e.symm

/-- The coins of the honest pair's key pair and encapsulation, and its uniform secret. -/
abbrev Plant (κ : Kem) := κ.Coins × κ.Coins × Str32
variable (c : Party) (z : Plant κ)
/-- The run with the planted values. -/
def plant (r : Run G κ Yb) : Run G κ Yb :=
  { r with coins := setCoin (setCoin r.coins (lo c) (hi c) z.1) (hi c) (lo c) z.2.1, key := z.2.2 }
/-- The encapsulation key of the planted coins. -/
def Plant.ek : κ.EK := (κ.keygen z.1).1
/-- The ciphertext of the planted coins. -/
def Plant.ct : κ.CT := (κ.encaps z.ek z.2.1).1
theorem plant_up (r : Run G κ Yb) : (plant c z r).coins (lo c) (hi c) = z.1 := by
  simp [plant, setCoin, (lo_lt_hi c).ne]
theorem plant_down (r : Run G κ Yb) : (plant c z r).coins (hi c) (lo c) = z.2.1 := by simp [plant, setCoin]
theorem plant_other (r : Run G κ Yb) {i j : Party} (h : third i j ≠ c) : (plant c z r).coins i j = r.coins i j := by
  have a : ¬ (i = hi c ∧ j = lo c) := fun x => h (by rw [x.1, x.2, third_hi_lo])
  have b : ¬ (i = lo c ∧ j = hi c) := fun x => h (by rw [x.1, x.2, third_lo_hi])
  simp only [plant, setCoin, if_neg a, if_neg b]
/-- The honest pair's link carries the planted encapsulation key and ciphertext. -/
def Carried (r : Run G κ Yb) : Prop := Named r ∧
  (∀ h, r.sent 0 (lo c) (hi c) = some (.hello h) → PState.ekFor h (hi c) (lo c) = some z.ek) ∧
  (∀ h, (r.party (hi c)).heard₀ (lo c) = some h → PState.ekFor h (hi c) (lo c) = some z.ek) ∧
  ∀ cs, r.sent 1 (hi c) (lo c) = some (.cts cs) → cs[(lo c : ℕ)]? = some z.ct
/-- What a step of party `i` at the stage `s` must give to keep `Carried`. -/
def Carries (i : Party) (s : ℕ) (o : Option (Outbox G κ × PState G κ)) : Prop := ∀ x, o = some x → x.2.me = i ∧
  (s = 0 → i = lo c → ∀ h, x.1 (hi c) = some (.hello h) → PState.ekFor h (hi c) (lo c) = some z.ek) ∧
  (i = hi c → ∀ h, x.2.heard₀ (lo c) = some h → PState.ekFor h (hi c) (lo c) = some z.ek) ∧
  (s = 1 → i = hi c → ∀ cs, x.1 (lo c) = some (.cts cs) → cs[(lo c : ℕ)]? = some z.ct)
variable {c z}
theorem Carried.after {r : Run G κ Yb} (h : Carried c z r) {i : Party} {s : ℕ} {o : Option (Outbox G κ × PState G κ)}
    (e : Carries c z i s o) : Carried c z (r.after i s o) := by
  refine ⟨h.1.after s fun x hx => (e x hx).1, ?_⟩
  rcases o with _ | ⟨out, st⟩ <;> simp only [Run.after]
  · refine ⟨h.2.1, ?_, h.2.2.2⟩
    by_cases a : hi c = i
    · subst a; rw [update_self]; exact h.2.2.1
    · rw [update_of_ne a]; exact h.2.2.1
  obtain ⟨-, e₁, e₂, e₃⟩ := e _ rfl
  refine ⟨?_, ?_, ?_⟩
  · by_cases a : 0 = s
    · subst a
      rw [update_self]
      by_cases b : lo c = i
      · subst b; rw [update_self]; exact e₁ rfl rfl
      · rw [update_of_ne b]; exact h.2.1
    · rw [update_of_ne a]; exact h.2.1
  · by_cases a : hi c = i
    · subst a; rw [update_self]; exact e₂ rfl
    · rw [update_of_ne a]; exact h.2.2.1
  · by_cases a : 1 = s
    · subst a
      rw [update_self]
      by_cases b : hi c = i
      · subst b; rw [update_self]; exact e₃ rfl rfl
      · rw [update_of_ne b]; exact h.2.2.2
    · rw [update_of_ne a]; exact h.2.2.2
theorem inbox_peer {r : Run G κ Yb} {i : Party} (hi : i ≠ c) {bad : Option (Msg G κ)} {honest : Bool} {m : Msg G κ}
    (h : inboxOf c r i bad honest (third i c) = some m) : r.sent ((r.party i).stage - 1) (third i c) i = some m := by
  simp only [inboxOf, if_neg (third_ne c i hi), if_true] at h
  split at h
  exacts [h, nomatch h]
theorem hello₀_congr (st : PState G κ) {f g : Party → κ.EK} (h : ∀ j, st.me < j → f j = g j) : hello₀ st f = hello₀ st g := by
  unfold hello₀
  rw [List.map_congr_left fun j hj => h j (by simpa using hj)]

variable [Fintype Yb] [Nonempty Yb] (F : Str32 → Name → Yb × KRec G) (expandA : Rho → Mat)
  (o : (x : Call G κ) → ω → PMF (x.Reply × ω))
/-- The left mode of ML-KEM gives both honest parties the secret `K` on the planted values. -/
def Fits (km : KemMode G κ Empty fun e => e.elim) (K : Str32) (z : Plant κ) : Prop :=
  (km = .real ∧ (κ.encaps z.ek z.2.1).2 = K ∧ κ.decaps (κ.keygen z.1).2 z.ct = K) ∨ (km = .uniform ∧ z.2.2 = K)
/-- The modes with a uniform secret before run `k`, the mode `km` of ML-KEM in run `k`, and real runs after it. -/
def modeL (k : ℕ) (km : KemMode G κ Empty fun e => e.elim) (j : ℕ) : Mode G κ Yb Empty fun e => e.elim :=
  if j < k then modeU else if j = k then ⟨km, .byF, .byF⟩ else .real

/-- A step of an honest party in the run that holds the challenge. -/
theorem tie_planted {km : KemMode G κ Empty fun e => e.elim} {K : Str32} (fits : Fits km K z)
    (g : (y : κ.CT) → Unit → PMF (Option Str32 × Unit)) (dec : κ.CT → GProg G κ κ.CT (fun _ => Option Str32) Str32)
    {r : Run G κ Yb} (inv : Carried c z r) {i : Party} (hc : i ≠ c) (bad : Option (Msg G κ)) (honest : Bool) (w : ω) (t t' : Unit) :
    (plainSides o noCalls g).Tie (fun a u a' u' => a = a' ∧ u.1 = u'.1 ∧ Carries c z i (r.party i).stage a.1)
      (((r.party i).step (fun _ => none) expandA (inboxOf c r i bad honest)).run.serve
        (answer F c ⟨km, .byF, .byF⟩ (plant c z r) i) r.tables) (w, t)
      (((r.party i).step (fun _ => none) expandA (inboxOf c r i bad honest)).run.serve
        (answer F c ⟨.planted z.ek z.ct K dec, .byF, .byF⟩ r i) r.tables) (w, t') := by
  have ho : Oracles (plainSides o noCalls g) := oracles_of rfl rfl
  obtain ⟨nm, i₁, i₂, i₃⟩ := inv
  have peer {m : Msg G κ} := inbox_peer (r := r) hc (bad := bad) (honest := honest) (m := m)
  generalize inboxOf c r i bad honest = ib at peer ⊢
  have me := nm i
  have late (st : PState G κ) (q : Prog (PCall G κ) PCall.Reply (Option (Outbox G κ × PState G κ))) w T (hst : st.me = i)
      (hh : st.heard₀ = (r.party i).heard₀) (h2 : 2 ≤ (r.party i).stage) : (plainSides o noCalls g).Tie
      (fun a u a' u' => a = a' ∧ u.1 = u'.1 ∧ Carries c z i (r.party i).stage a.1)
      ((fun o => (o.1.map (settle st), o.2)) <$> q.serve (lateAns F c ⟨km, .byF, .byF⟩ (plant c z r) i st.keys st.sid) T) (w, t)
      ((fun o => (o.1.map (settle st), o.2)) <$>
        q.serve (lateAns F c ⟨.planted z.ek z.ct K dec, .byF, .byF⟩ r i st.keys st.sid) T) (w, t') := by
    refine (tie_late ho (Inv := fun T _ T' _ => T = T') ?_ q rfl).map ?_
    · rintro p w T t _ _ rfl
      simp only [answer, valsRec, map_pure, ite_self]
      exact .pure ⟨rfl, rfl, rfl⟩
    · rintro ⟨a, T⟩ u ⟨_, _⟩ u' ⟨rfl, e, rfl⟩
      refine ⟨rfl, e, fun x hx => ?_⟩
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hx
      refine ⟨hst, fun h => by omega, fun e h hh' => i₂ h ?_, fun h => by omega⟩
      rw [← e, ← hh]; exact hh'
  have en₁ (i j : Party) (ek : κ.EK) : (en c (⟨km, .byF, .byF⟩ : Mode G κ Yb _ _) (plant c z r) i j ek).1 =
      (κ.encaps ek ((plant c z r).coins i j)).1 := by
    rcases fits with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp only [en] <;> split <;> rfl
  rcases (by omega : (r.party i).stage = 0 ∨ (r.party i).stage = 1 ∨ (r.party i).stage = 2 ∨ 3 ≤ (r.party i).stage)
    with h | h | h | h
  · rw [step_zero (h := h), step_zero (h := h)]
    have e : hello₀ (r.party i) (kp c (⟨km, .byF, .byF⟩ : Mode G κ Yb _ _) (plant c z r) i) =
        hello₀ (r.party i) (kp c (⟨.planted z.ek z.ct K dec, .byF, .byF⟩ : Mode G κ Yb _ _) r i) := by
      refine hello₀_congr _ fun j hj => ?_
      have : kp c (⟨km, .byF, .byF⟩ : Mode G κ Yb _ _) (plant c z r) i j = (κ.keygen ((plant c z r).coins i j)).1 := by
        rcases fits with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
      rw [this]
      simp only [kp]
      split
      · rename_i e
        obtain ⟨rfl, rfl⟩ := pair_up c i j hc (me ▸ hj) e
        rw [plant_up]; rfl
      · rename_i e
        rw [plant_other c z r e]
    rw [e]
    refine .pure ⟨rfl, rfl, fun x hx => ?_⟩
    cases hx
    refine ⟨me, fun _ e h hh => ?_, fun e h hh => i₂ h ?_, fun x => by omega⟩
    · subst e
      simp only [out₀, me, if_neg (lo_lt_hi c).ne'] at hh
      cases hh
      have := ekFor_hello₀ (r.party (lo c)) (kp c (⟨.planted z.ek z.ct K dec, .byF, .byF⟩ : Mode G κ Yb _ _) r (lo c))
        (j := hi c) (by rw [me]; exact lo_lt_hi c)
      rw [me] at this
      rw [this]
      simp only [kp, third_lo_hi, if_true]
    · subst e
      simp only [out₀, me] at hh
      rwa [update_of_ne (lo_lt_hi c).ne] at hh
  · rw [step_one (h := h), step_one (h := h)]
    have hd (e : i = hi c) (x : Hello κ) (hx : heard (r.party i) ib (lo c) = some x) :
        PState.ekFor x (hi c) (lo c) = some z.ek := by
      subst e
      rw [third_hi, h] at peer
      simp only [heard, me, if_neg (lo_lt_hi c).ne] at hx
      split at hx
      · rename_i y hy
        cases hx
        exact i₁ _ (peer hy)
      · cases hx
    have e : cts₁ (r.party i) ib (fun j ek => (en c (⟨km, .byF, .byF⟩ : Mode G κ Yb _ _) (plant c z r) i j ek).1) =
        cts₁ (r.party i) ib fun j ek => (en c (⟨.planted z.ek z.ct K dec, .byF, .byF⟩ : Mode G κ Yb _ _) r i j ek).1 := by
      refine cts₁_congr _ _ fun j ek hj hek => ?_
      rw [en₁]
      simp only [en]
      split
      · rename_i e
        obtain ⟨e₁, rfl⟩ := pair_down c i j hc (me ▸ hj) e
        obtain ⟨x, hx, hx'⟩ := Option.bind_eq_some_iff.1 hek
        rw [me, e₁, hd e₁ x hx] at hx'
        cases hx'
        rw [e₁, plant_down]; rfl
      · rename_i e
        rw [plant_other c z r e]
    rw [e]
    refine .pure ⟨rfl, rfl, fun x hx => ?_⟩
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.1 hx
    refine ⟨me, fun x => by omega, hd, fun _ e cs' hh => ?_⟩
    subst e
    simp only [out₁, me, if_neg (lo_lt_hi c).ne] at hh
    cases hh
    obtain ⟨ek, -, hek⟩ := cts₁_get hcs (j := lo c) (by rw [me]; exact lo_lt_hi c)
    rw [hek]
    simp only [en, third_hi_lo, if_true]
  · have n₂ : third i (third i c) = c := (by decide : ∀ i c : Party, third i (third i c) = c) _ _
    have hct (ct : κ.CT) (lt : i < third i c) (hx : (heardCts (r.party i) ib (third i c)).bind (·[(i : ℕ)]?) = some ct) :
        ct = z.ct := by
      obtain ⟨cs, h₁, h₂⟩ := Option.bind_eq_some_iff.1 hx
      simp only [heardCts, me, if_neg lt.ne'] at h₁
      split at h₁
      · rename_i y hy
        cases h₁
        have s := peer hy
        obtain ⟨e₁, e₂⟩ := peer_up c i hc lt
        rw [h, e₂, e₁] at s
        rw [e₁, i₃ _ s] at h₂
        exact (Option.some.inj h₂).symm
      · cases h₁
    rw [step_two (h := h) (hme := me) (hi := hc) (K := K), step_two (h := h) (hme := me) (hi := hc) (K := K),
      plant_other c z r (third_ne c i hc)]
    · cases other₂ c (r.party i) ib (r.coins i c) with
      | none => exact .pure ⟨rfl, rfl, nofun⟩
      | some so =>
        refine ho.bind fun sid w => ?_
        simp only [answer, if_true, pairRec, map_pure, pure_bind]
        exact .of_eq (tail_late₀ ..) (tail_late₀ ..) (late _ _ w _ me rfl h.ge)
    · intro ct T lt hx
      simp only [answer, n₂, if_true, hct ct lt hx, map_pure]
    · intro ek _ _
      simp only [en, n₂, if_true]
    · intro ct T lt hx
      obtain ⟨e₁, e₂⟩ := peer_up c i hc lt
      rw [hct ct lt hx, e₂, e₁]
      rcases fits with ⟨rfl, -, e⟩ | ⟨rfl, e⟩ <;> simp only [answer, third_lo_hi, if_true, map_pure, plant_up]
      · rw [e]
      · rw [← e]; rfl
    · intro ek lt hx
      obtain ⟨e₁, e₂⟩ := peer_down c i hc lt
      obtain ⟨x, h₁, h₂⟩ := Option.bind_eq_some_iff.1 hx
      rw [e₂, e₁] at h₁ h₂
      rw [i₂ x h₁] at h₂
      cases h₂
      rw [e₂, e₁]
      rcases fits with ⟨rfl, e, -⟩ | ⟨rfl, e⟩ <;> simp only [en, third_hi_lo, if_true, plant_down]
      · exact e
      · exact e
  · exact .of_eq (step_late₀ (h := h) ..) (step_late₀ (h := h) ..) (late _ _ w _ me rfl (by omega))

/-- Every answer of a run in which ML-KEM is real or uniform, on both sides. -/
theorem tie_unplanted {X' τ' : Type} {RX' : X' → Type} (g : (y : X') → τ' → PMF (RX' y × τ')) (b : Prop) [Decidable b]
    (r : Run G κ Yb) (i : Party) (x : PCall G κ) (w : ω) (T : Tables G Yb) (t : Unit) (t' : τ') :
    (plainSides o noCalls g).Tie (fun a u a' u' => a.1 = a'.1 ∧ u.1 = u'.1 ∧ a.2 = a'.2)
      (answer F c (if b then modeU else .real) r i x T) (w, t) (answer F c (if b then modeU else .real) r i x T) (w, t') := by
  have ho : Oracles (plainSides o noCalls g) := oracles_of rfl rfl
  cases x with
  | oracle x => exact tie_oracle ho (Inv := fun T _ T' _ => T = T') x rfl
  | derive p ss s =>
    split <;> simp only [answer, pairRec, Mode.real, map_pure, ite_self] <;> exact .pure ⟨rfl, rfl, rfl⟩
  | seed p k s =>
    split <;> simp only [answer, valsRec, Mode.real, map_pure, ite_self] <;> exact .pure ⟨rfl, rfl, rfl⟩
  | decaps j ct =>
    split <;> simp only [answer, Mode.real] <;> split <;> exact .pure ⟨rfl, rfl, rfl⟩
  | _ => split <;> exact .pure ⟨rfl, rfl, rfl⟩

variable (c z) in
/-- Run `k` holds the planted values on the left, and the other runs are equal. -/
def KemLoc (k j : ℕ) (r : Run G κ Yb) (_ : Unit) (r' : Run G κ Yb) (_ : Unit) : Prop :=
  if j = k then r = plant c z r' ∧ Carried c z r' else r = r'

theorem kem_plan {k : ℕ} {km : KemMode G κ Empty fun e => e.elim} {K : Str32} (fits : Fits km K z)
    (g : (y : κ.CT) → Unit → PMF (Option Str32 × Unit)) (P : ℕ → Prop) :
    Plan (fun n _ _ => P n) (KemLoc c z k) F c expandA (plainSides o noCalls g) (modeL k km) (ccaModes k z.ek z.ct K) := by
  have kp {n j : ℕ} (h : P n) (t t' v v' : Unit) : Keeps (fun n _ _ => P n) (KemLoc (G := G) (Yb := Yb) c z k) n j t t' v v' :=
    ⟨h, fun _ _ _ _ _ l => l⟩
  refine ⟨oracles_of rfl rfl, ?_, ?_, ?_⟩
  · intro j r t r' t' l
    unfold KemLoc at l
    split at l
    · rw [l.1]; exact .of_eq rfl rfl
    · rw [l]; exact .of_eq rfl rfl
  · intro n j r t r' t' w i bad honest lt gl l hc
    unfold KemLoc at l ⊢
    by_cases e : j = k
    · subst e
      simp only [if_true] at l ⊢
      obtain ⟨rfl, inv⟩ := l
      simp only [modeL, ccaModes, lt_irrefl, if_false, if_true]
      refine (tie_planted F expandA o fits g _ inv hc bad honest w t t').map ?_
      rintro ⟨a, T⟩ u _ u' ⟨rfl, e, h⟩
      refine ⟨rfl, e, ⟨?_, Carried.after (r := { r' with tables := T }) inv h⟩, kp gl ..⟩
      cases a <;> rfl
    · simp only [if_neg e] at l ⊢
      subst l
      simp only [modeL, ccaModes, if_neg e]
      refine (tie_same (Inv := fun T _ T' _ => T = T') ?_ _ rfl).map ?_
      · rintro x w T t _ t' rfl
        exact tie_unplanted F o g _ r i x w T t t'
      · rintro ⟨a, T⟩ u ⟨_, _⟩ u' ⟨rfl, e, rfl⟩
        exact ⟨rfl, e, rfl, kp gl ..⟩
  · intro n j r t r' t' w i x lt gl l hc _
    have a : (modeL (G := G) (Yb := Yb) k km j).vals = .byF := by unfold modeL; split_ifs <;> rfl
    have b : (ccaModes (G := G) (Yb := Yb) k z.ek z.ct K j).vals = .byF := by unfold ccaModes; split_ifs <;> rfl
    rw [a, b]
    refine .pure ⟨?_, rfl, l, kp gl ..⟩
    unfold KemLoc at l
    split at l
    · rw [l.1]; rfl
    · rw [l]

omit [Fintype Yb] [Nonempty Yb] in
theorem eq_of_rel {k : ℕ} {s s' : List (Run G κ Yb)} {u u' : ω × Unit}
    (h : Rel (fun n _ _ => n ≤ k) (KemLoc c z k) s u s' u') : s = s' ∧ u = u' ∧ s.length ≤ k := by
  refine ⟨List.ext_getElem h.2.1 fun j h₁ h₂ => ?_, Prod.ext h.1 rfl, h.2.2.1⟩
  have l := h.2.2.2 j _ _ (List.getElem?_eq_getElem h₁) (List.getElem?_eq_getElem h₂)
  have := h.2.2.1
  rwa [KemLoc, if_neg (by omega)] at l
omit [Fintype Yb] [Nonempty Yb] in
theorem rel_self {k : ℕ} {P : ℕ → Prop} {s : List (Run G κ Yb)} (hs : s.length ≤ k) (hP : P s.length) (w : ω) :
    Rel (fun n _ _ => P n) (KemLoc c z k) s (w, ()) s (w, ()) := by
  refine ⟨rfl, rfl, hP, fun j r r' a b => ?_⟩
  have := (List.getElem?_eq_some_iff.1 a).1
  rw [KemLoc, if_neg (by omega)]
  exact Option.some.inj (a.symm.trans b)

variable (c) in
/-- **The values of run `k` drawn at the start.** The chance in the game with the mode `km` in run `k` is a mean over the
planted values, of chances that equal those of the game with the challenge planted wherever `km` fits its secret. -/
theorem kem_step (k : ℕ) (km : KemMode G κ Empty fun e => e.elim) (K : Plant κ → Str32)
    (g : Plant κ → (y : κ.CT) → Unit → PMF (Option Str32 × Unit)) (A : Adversary G κ Yb) (w : ω) :
    ∃ f : Plant κ → ℝ≥0∞, wins (both o noCalls) (playWith F c expandA (modeL k km) A) (w, ()) = mean (unif _) f ∧
      (∀ z, f z ≤ 1) ∧ ∀ z, Fits km (K z) z →
        f z = wins (both o (g z)) (playWith F c expandA (ccaModes k z.ek z.ct (K z)) A) (w, ()) := by
  simp only [playWith, wins_serve]
  refine early_mix (unif _) _ (fun s => s.1.length ≤ k) (fun x s => (∃ ρ, x = .inr (.start ρ)) ∧ s.1.length = k) ?_ ?_ A
    (Nat.zero_le k)
  · rintro x ⟨s, w, ⟨⟩⟩ hs nt
    have tie (z : Plant κ) (km' : KemMode G κ Empty fun e => e.elim) (K : Str32) (fits : Fits km' K z)
        (g : (y : κ.CT) → Unit → PMF (Option Str32 × Unit)) : (plainSides o noCalls g).Tie
        (fun a u a' u' => a = a' ∧ u = u' ∧ a.2.length ≤ k) (host F c expandA (modeL k km') x s) (w, ())
        (host F c expandA (ccaModes k z.ek z.ct K) x s) (w, ()) := by
      by_cases hx : ∀ ρ, x ≠ .inr (.start ρ)
      · refine ((kem_plan F expandA o fits g (· ≤ k)).ask x hx (rel_self hs hs w)).mono ?_
        rintro ⟨a, s⟩ u ⟨_, s'⟩ u' ⟨rfl, h⟩
        obtain ⟨rfl, e⟩ := eq_of_rel h
        exact ⟨rfl, e⟩
      · obtain ⟨ρ, rfl⟩ : ∃ ρ, x = .inr (.start ρ) := by simpa using hx
        have : s.length ≠ k := fun e => nt ⟨⟨ρ, rfl⟩, e⟩
        simp only [host, Run.draw, bind_assoc, pure_bind]
        refine .sample _ fun _ => .sample _ fun _ => .sample _ fun _ => .pure ⟨rfl, rfl, ?_⟩
        simp only [List.length_append, List.length_singleton]
        dsimp only at hs
        omega
    have modes : host F c expandA (modeL k km) x s = host F c expandA (modeL k .uniform) x s :=
      host_congr F c expandA x fun j hj => by simp only [modeL, if_pos (lt_of_lt_of_le hj hs)]
    refine ⟨fun z fits => ext_mean fun φ => ?_, fun r hr => ?_⟩
    · simp only [under, mean_map]
      exact (tie z km _ fits (g z) _ _ (fun _ => trivial) (by rintro _ _ _ _ ⟨rfl, rfl, -⟩; rfl)).symm
    · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      let z : Plant κ := Classical.arbitrary _
      have := tie z .uniform _ (.inr ⟨rfl, rfl⟩) (g z) (fun y => ind (¬ y.1.2.length ≤ k)) (fun _ => 0) (fun _ => trivial)
        (by rintro _ _ _ _ ⟨rfl, rfl, h⟩; exact ind_neg (not_not.2 h))
      rw [mean_const, mean_ind_eq_zero, ← modes] at this
      exact not_not.1 (this y hy)
  · rintro _ ⟨s, w, ⟨⟩⟩ - ⟨⟨ρ, rfl⟩, hk⟩ q
    dsimp only at hk
    let run (fresh : Party → Str32) (coins : Party → Party → κ.Coins) (key : Str32) : Run G κ Yb :=
      ⟨ρ, coins, fun i => .init i ρ (fresh i), key, fun _ _ _ => none, (fun _ => none, fun _ _ => none)⟩
    refine ⟨fun z => mean (unif (Party → Str32)) fun fresh => mean (unif (Party → Party → κ.Coins)) fun coins =>
      mean (unif Str32) fun key => wins (under (both o noCalls) (host F c expandA (modeL k km))) (q ())
        (s ++ [plant c z (run fresh coins key)], w, ()), ?_,
      fun z => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => wins_le_one _ _, fun z fits => ?_⟩
    · simp only [under, host, Run.draw, bind_assoc, pure_bind, mean_map, mean_lawWith_sample_seq, mean_lawWith_pure]
      rw [mean_comm (unif (Plant κ))]
      refine mean_congr _ fun fresh _ => ?_
      rw [mean_setCoin (hi c) (lo c), mean_unif_prod]
      simp only [mean_unif_prod]
      rw [mean_comm (unif κ.Coins) (unif κ.Coins)]
      refine mean_congr _ fun b _ => ?_
      rw [mean_setCoin (lo c) (hi c)]
      refine mean_congr _ fun a _ => ?_
      rw [mean_comm]
      exact mean_congr _ fun u _ => mean_congr _ fun cs _ => (mean_const (unif Str32) _).symm
    · simp only [under, host, Run.draw, bind_assoc, pure_bind, mean_map, mean_lawWith_sample_seq, mean_lawWith_pure]
      refine mean_congr _ fun fresh _ => mean_congr _ fun coins _ => mean_congr _ fun key _ => ?_
      refine (wins_serve ..).symm.trans (Eq.trans ?_ (wins_serve ..))
      refine (kem_plan F expandA o fits (g z) (k < ·)).wins_eq (fun ρ s s' w t t' h => ?_) (q ()) ?_
      · unfold Run.draw
        have := h.2.2.1
        refine .sample _ fun _ => .sample _ fun _ => .sample _ fun _ => .pure (h.append (by omega) ?_ fun _ _ _ _ l => l)
        rw [KemLoc, if_neg (by omega)]
      · have base : Rel (fun n _ _ => True) (KemLoc c z k) s (w, ()) s (w, ()) := rel_self (P := fun _ => True) hk.le trivial w
        have := base.append (v := ()) (v' := ()) trivial (r := plant c z (run fresh coins key)) (r' := run fresh coins key)
          (by rw [KemLoc, if_pos hk]; exact ⟨rfl, fun _ => rfl, nofun, nofun, nofun⟩) fun _ _ _ _ l => l
        exact ⟨this.1, this.2.1, by simp [hk], this.2.2.2⟩

end Nunatak.Engine.Keygen.Hybrids
