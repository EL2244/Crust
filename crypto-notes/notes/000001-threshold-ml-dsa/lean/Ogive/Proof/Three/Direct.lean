import Ogive.Proof.Three.DirectLists
/-! # Verdicts are fixed at the opening -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Common.Hop Three.Front Naming
open scoped ENNReal
namespace Directing
variable {Γ : Setting} {g : Table Γ} {a : Rho × Mat} {w : Written Γ} {x₀ : Option Pair} {β : Books Γ} {e : Extra Γ} {lv : Hash → Option (List Bool)} {pl : List (Hash × ℕ)}

theorem map_lift {α γ : Type} (p : C Γ γ) {f f' : γ → Both Γ α} (h : ∀ y w, (f' y, w) = lift lv pl (f y, w)) :
    onG .split a.2 g w (f' <$> p) = (onG .split a.2 g w (f <$> p)).map (lift lv pl) := by
  rw [onG_map, onG_map, PMF.map_comp]; exact congrArg₂ PMF.map (funext fun y => h y.1 y.2) rfl
/-- The calls whose results need no more than their shape. -/
theorem plain_same (s : Sane g) (Y : Tidy parted β e) (I : Inv g a.2 w x₀ β e lv) {x : Op Γ} (pre : Pre β e x) (p : Plainly x) :
    onG .split a.2 g w (step (direct 2) a x₀ x (relive β lv) (replace e pl)) = (onG .split a.2 g w (step parted a x₀ x β e)).map (lift lv pl) := by
  have seat (i pid) : (relive β lv).seat i pid = β.seat i pid := rfl
  have at' (i d) : (relive β lv).at i d = β.at i d := rfl
  cases x with
  | ora z => exact map_lift _ fun _ _ => by simp only [lift]
  | deal => exact lift_pure (by simp only [lift])
  | toss => exact map_lift _ fun _ _ => by simp only [lift]
  | name => exact map_lift _ fun _ _ => by simp only [lift]
  | commit | coin | score | list => exact p.elim
  | «open» i pid b K cm sum =>
    simp only [step, seat]
    rcases h : β.seat i pid with _ | P
    · exact lift_pure rfl
    refine open_same s fun ct C t ht c hc => ?_
    obtain ⟨P₀, h₀, e₀, -⟩ := seat_p h
    obtain ⟨o, ho, hK, -⟩ := C c ((hidden_iff _ _).1 hc).1
    have eS : P.S = P₀.S := by rw [e₀]
    have : ∃ x, β.sent (P.S c, pid, b) = some (K, x) := by
      by_cases eq : P.S c = i
      · rw [eq]; exact pre.1
      · obtain ⟨x, -, hs, -⟩ := Y.blocks.opens _ _ _ o ((update_of_ne (by simpa using eq) _ _).symm.trans ho)
        exact ⟨x, hK ▸ hs⟩
    obtain ⟨x, hx⟩ := this
    have := I.fail _ _ _ _ _ P₀ hx h₀ t ht c (by rw [eS]) (eS ▸ hc)
    rwa [eS, show P.toss = P₀.toss by rw [e₀]]
  | take i pid b K sd =>
    simp only [step, seat]
    rcases β.seat i pid with _ | P
    · exact lift_pure rfl
    rcases β.opens (i, pid, b) with _ | o
    · exact lift_pure rfl
    · exact take_same
  | release i d n told =>
    simp only [step, at']
    rcases β.key with _ | k
    · exact lift_pure rfl
    rcases h : β.at i d with _ | ⟨l, P⟩
    · exact lift_pure rfl
    refine release_same fun c y hc hy q => ?_
    obtain ⟨-, st, hon, hS, -⟩ := at_facts Y h
    rw [List.getLast?_eq_getElem?] at hc
    obtain ⟨z, hz, e₁, -⟩ := (Y.closed rfl).closed i d l _ c (at_some h).1 hc P.p (by rw [hS, st]; exact hon)
    rw [hS, st] at hz
    exact whole_listed Y I h (List.mem_of_getElem? ((Y.lists.stage i d l _ z (at_some h).1 hz).2.2.2.2.2.2.1 y (e₁ ▸ List.mem_of_getElem? hy)).2.2) q
  | shows i d value =>
    simp only [step, at']
    rcases β.at i d with _ | ⟨l, P⟩
    · exact lift_pure rfl
    · exact shows_same
/-- One step in both games. -/
theorem step_same (s : Sane g) (Y : Tidy parted β e) (I : Inv g a.2 w x₀ β e lv) {x : Op Γ} (pre : Pre β e x)
    (keep : ∀ y ∈ (onG .split a.2 g w (step parted a x₀ x β e)).support, ∀ z, Settled β (pt z) → y.2 z = w z) : ∃ lv' pl',
    onG .split a.2 g w (step (direct 2) a x₀ x (relive β lv) (replace e pl)) = (onG .split a.2 g w (step parted a x₀ x β e)).map (lift lv' pl') ∧
      ∀ y ∈ (onG .split a.2 g w (step parted a x₀ x β e)).support, y.1.2.2.Fine → Inv g a.2 y.2 x₀ y.1.2.1 y.1.2.2 lv' := by
  have seat (i pid) : (relive β lv).seat i pid = β.seat i pid := rfl
  have at' (i d) : (relive β lv).at i d = β.at i d := rfl
  have idle {r : x.Reply} : ∃ lv' pl', onG .split a.2 g w (pure (r, relive β lv, replace e pl)) = (onG .split a.2 g w (pure (r, β, e))).map (lift lv' pl') ∧
      ∀ y ∈ (onG .split a.2 g w (pure (r, β, e) : C Γ (Both Γ x.Reply))).support, y.1.2.2.Fine → Inv g a.2 y.2 x₀ y.1.2.1 y.1.2.2 lv' :=
    ⟨lv, pl, lift_pure rfl, fun y hy _ => by rw [onG_pure, PMF.mem_support_pure_iff] at hy; exact hy ▸ I⟩
  by_cases p : Plainly x
  · exact ⟨lv, pl, plain_same s Y I pre p, fun y hy f => (I.table (keep y hy) Y).next rfl Y pre p (leaves_onG _ _ _ _ (lv_step ..) y hy) f⟩
  cases x with
  | commit i pid b K =>
    simp only [step, seat]
    rcases h : β.seat i pid with _ | P
    · exact idle
    refine ⟨lv, pl, ?_, fun y hy _ => ?_⟩
    · simp only [Option.elim, on_commit (v := direct 2) s rfl, on_commit (v := parted) s rfl, PMF.map_comp, commitV_lift]; rfl
    · simp only [Option.elim, on_commit (v := parted) s rfl, PMF.mem_support_map_iff] at hy
      obtain ⟨x, -, rfl⟩ := hy; exact I.commit Y h pre
  | coin i d c =>
    simp only [step, at']
    rcases h : β.at i d with _ | ⟨l, P⟩
    · exact idle
    refine ⟨lv, pl, ?_, fun y hy _ => ?_⟩
    · simp only [Option.elim, on_coin, PMF.pure_map, coinR_lift (I.iso d)]
    · simp only [Option.elim, on_coin, PMF.mem_support_pure_iff] at hy
      exact hy ▸ I.coinR Y h
  | score i d rq =>
    simp only [step, at']
    rcases hk : β.key with _ | k
    · exact idle
    rcases h : β.at i d with _ | ⟨l, P⟩
    · exact idle
    let first := firstOf ((lv d).getD []) (picked g a.2 w β i k.2 d l rq)
    have left := on_score (v := parted) (x₀ := x₀) (e := e) (first := first) rfl rfl fun T c => (on_first_left fun z hz q =>
      whole_listed Y I h (List.mem_of_getElem? (mem_picked hz)) q).trans (by rw [(closing_first Y (Y.closed rfl) I hk h pre c).1])
    have right := on_score (g := g) (A := a.2) (w := w) (v := direct 2) (x₀ := x₀) (β := relive β lv) (e := replace e pl) (i := i) (P := P) (r := k.1) (t := k.2) (d := d)
      (l := l) (rq := rq) (first := first) rfl rfl fun _ _ => rfl
    refine ⟨lv, pl, ?_, fun y hy _ => ?_⟩
    · simp only [left, right, PMF.map_comp, scoreV_lift]; rfl
    · simp only [left, PMF.mem_support_map_iff] at hy
      obtain ⟨X, -, rfl⟩ := hy
      exact I.score Y (Y.closed rfl) h pre fun T c => (closing_first Y (Y.closed rfl) I hk h pre c).2
  | list i r places =>
    simp only [step, seat] at keep ⊢
    rcases hk : β.key with _ | k
    · exact idle
    rcases h : β.seat i r.pid with _ | P
    · exact idle
    have left := on_list (g := g) (A := a.2) (w := w) (β := β) (e := e) (i := i) (P := P) (s := allOf k.1 x₀) (t := k.2) (pk := .of a k.2) (r := r) (places := places)
      (v := parted) (y := fun _ => []) fun _ => rfl
    simp only [hk, h, left, PMF.mem_support_pure_iff, forall_eq] at keep
    obtain ⟨lv', pl', e₁, e₂⟩ := I.list (pl := pl) Y (Y.closed rfl) hk h pre keep
    refine ⟨lv', pl', ?_, fun y hy _ => ?_⟩
    · rw [left, PMF.pure_map, ← e₁]; exact on_list (v := direct 2) fun w₁ => on_verdicts _ _ _
    · rw [left, PMF.mem_support_pure_iff] at hy; exact hy ▸ e₂
  | _ => exact (p trivial).elim
/-- The states of both games. -/
def Rel (g : Table Γ) (s t : All Γ) : Prop := ∃ lv pl, t = (s.1, s.2.1, relive s.2.2.1 lv, replace s.2.2.2.1 pl, s.2.2.2.2) ∧ Tidy parted s.2.2.1 s.2.2.2.1 ∧
  Inv g s.1.2 s.2.2.2.2 s.2.1 s.2.2.1 s.2.2.2.1 lv
theorem allowed_same (x : Op Γ) : Allowed (relive β lv) (replace e pl) 2 x ↔ Allowed β e 2 x := by
  simp only [Allowed, show ¬ 3 ≤ 2 by decide, false_imp_iff, and_true]
  cases x <;> exact Iff.rfl
theorem inv_start : Inv g a.2 (fun _ => none) x₀ (.start : Books Γ) .start fun _ => none :=
  ⟨fun _ => by simp [Books.start], by simp [Books.start], by simp [Books.start], by simp [Books.start], by simp [Books.start], by simp [Books.start]⟩
theorem verdict_same (h : ∀ d, (lv d).isSome = (β.live d).isSome) (o : Forgery) : verdict (direct 2) a x₀ o (relive β lv) (replace e pl) = verdict parted a x₀ o β e := by
  have sg : ∀ mu, Signed (relive β lv) mu = Signed β mu := fun mu => by simp only [Signed, h]
  have md : (direct 2).mode = parted.mode := rfl
  have un : Unopened' (relive β lv) o.1 = Unopened' β o.1 := by simp only [Unopened']
  simp only [verdict, sg, md, un]
end Directing
open Directing in
theorem directs (h : Tidies) (h' : Settles) : Directs := by
  intro Γ B
  refine hop_sane (v := parted) (v' := direct 2) rfl B Rel (fun g a x => ⟨fun _ => none, [], by simp only [first, Books.start, Extra.start], (h Γ _).1, inv_start⟩) ?_ ?_
  · rintro g o ⟨a, x₀, β, e, w⟩ _ ⟨lv, pl, rfl, -, I⟩ -
    rw [fixed_final, fixed_final]; exact (congrArg (fun p => (onG .split a.2 g w p).map Prod.fst true) (verdict_same (pl := pl) I.iso o)).ge
  · rintro g x ⟨a, x₀, β, e, w⟩ _ F F' s ⟨lv, pl, rfl, Y, I⟩ live W
    have m : parted.mode ≠ .plain := by decide
    have f : e.Fine := not_not.1 (mt (lost_iff m (a, x₀, β, e, w)).2 live)
    have tidy := leaves_onG .split a.2 g w (((h Γ parted).2 a x₀ x β e).2 (by decide) Y)
    have keep (y) (hy : y ∈ (onG .split a.2 g w (answer parted a x₀ x β e)).support) (z) (hz : Settled β (pt z)) : y.2 z = w z :=
      ((leaves_fixed g (h' Γ parted x (a, x₀, β, e, w) (by decide) Y) (y.1.1, a, x₀, y.1.2.1, y.1.2.2, y.2)
        (by rw [host_eq, fixed_map]; exact (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩)).2.2 z hz).1
    rw [fixed_host, fixed_host]
    change avg (onG .split a.2 g w (answer parted a x₀ x β e)) _ ≤ avg (onG .split a.2 g w (answer (direct 2) a x₀ x (relive β lv) (replace e pl))) _
    rw [answer_fine _ _ _ _ _ f] at tidy keep ⊢
    rw [answer_fine _ _ _ _ _ (show (replace e pl).Fine from f)]
    by_cases al : Allowed β e 2 x
    · rw [if_pos (show Allowed β e parted.level x from al)] at tidy keep ⊢
      rw [if_pos (show Allowed _ _ (direct 2).level x from (allowed_same x).2 al)]
      obtain ⟨lv', pl', e₁, e₂⟩ := step_same (pl := pl) s Y I (al.1 (by decide)) keep
      rw [e₁, avg_map]
      refine avg_le_avg fun y hy => ?_
      by_cases fy : y.1.2.2.Fine
      · exact W.rel _ _ _ ⟨lv', pl', rfl, tidy y hy fy, e₂ y hy fy⟩
      · exact (W.lost _ _ ((lost_iff m _).2 fy)).trans_le zero_le
    · rw [if_neg (show ¬ Allowed β e parted.level x from al), onG_pure, avg_pure]
      exact (W.lost _ _ ((lost_iff m _).2 fun c => c.2 trivial)).trans_le zero_le
end Ogive.Three.Proof
