import Frm.ConCom
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sig Frm.Lss
open Frm.Mod (smul)

inductive StA (Lab V : Type) | commit (l : Lab) (v : V) | opn (h : Nat) | read
/-- The label of a commitment, and its value once it is open. -/
def Com.view {Lab Y : Type} (c : Com Lab Y) : Lab × Option Y := (c.lab, if c.opened then some c.val else none)
/-- A call of the adversary, on the commitments and the numbers of its own. -/
def stdAdv {Lab V Y : Type} (f : V → Y) (s : List (Com Lab Y) × List Nat) :
    StA Lab V → (Nat ⊕ List (Lab × Option Y)) × (List (Com Lab Y) × List Nat)
  | .commit l v => (.inl s.1.length, (s.1 ++ [⟨l, f v, false⟩], s.1.length :: s.2))
  | .opn h => (.inr [], if h ∈ s.2 then (s.1.modify h fun c => { c with opened := true }, s.2) else s)
  | .read => (.inr (s.1.map Com.view), s)
/-- **Standard ideal commitments.** As coms, but the commitments of the adversary start closed, it opens them when it likes or
never, and it reads all labels and all opened values. -/
noncomputable def comsStd (Lab : Type) {V Y : Type} (f : V → Y) :
    Res (CH Lab Y) (Nat ⊕ Bool) (StA Lab V) (Nat ⊕ List (Lab × Option Y)) where
  σ := List (Com Lab Y) × List Nat
  init := .pure ([], [])
  hon s q := ((coms Lab f).hon s.1 q).map fun r => (r.1, (r.2, s.2))
  adv s q := .pure (stdAdv f s q)

variable {K X Y V In HX HY Pt A C : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
  (early : Bool) (lam : List Pt → Pt → K) (P : Pol Pt) (f : V → Y) (uY : List HY)
/-- The signers of rounds on standard commitments. -/
noncomputable def roundsStd (R : Res Pt (Option (PK Pt Y × X)) A C) :=
  (signers S early lam P).on (R.par ((comsStd (CLab Pt In) f).par ((tags P.cor (Echo Pt In)).par (oracle uY))))

abbrev Lists (Pt In : Type) := Pt → Sess Pt In → Option (Pt → Nat)
/-- A copy of the commitments, with 0 for the values that are hidden, and the list that each signer has accepted. -/
abbrev Copy (Pt In Y : Type) := (Cs Pt In Y × List Nat) × Lists Pt In
/-- A request for a response on a list with a closed commitment becomes a request that the signer refuses. -/
noncomputable def fwd (t : Copy Pt In Y) (i : Pt) : NA Pt In Y → NA Pt In Y
  | .resp s B => if ∃ L, t.2 i s = some L ∧ ∃ j ∈ s.2.1, ∃ e, t.1.1[L j]? = some e ∧ e.opened = false then .list s fun _ => 0
      else .resp s B
  | x => x
noncomputable def track (t : Copy Pt In Y) (i : Pt) : NA Pt In Y → NC X Y → Copy Pt In Y
  | .begin s, .handle _ => ((t.1.1 ++ [⟨(i, s), smul (0 : K) 0, false⟩], t.1.2), t.2)
  | .list s L, .tag => (t.1, put t.2 i (put (t.2 i) s (some L)))
  | .opn s, .img y => ((t.1.1.modify (((t.2 i s).getD fun _ => 0) i) fun c => { c with val := y, opened := true }, t.1.2), t.2)
  | _, _ => t
abbrev SdA (Pt In V Y HX A : Type) := (Pt × NA Pt In Y) ⊕ (A ⊕ (StA (CLab Pt In) V ⊕ (Unit ⊕ HX)))
abbrev SdC (Pt In X Y HY C : Type) := NC X Y ⊕ (C ⊕ ((Nat ⊕ List (CLab Pt In × Option Y)) ⊕ (Tg Pt In ⊕ HY)))
/-- **The simulator** keeps the copy, answers openings and reads from it, and passes all else on. -/
noncomputable def simStdCom : Simu (SdA Pt In V Y HX A) (SdC Pt In X Y HY C)
    ((Pt × NA Pt In Y) ⊕ (A ⊕ ((CLab Pt In × V) ⊕ (Unit ⊕ HX)))) (NC X Y ⊕ (C ⊕ (Nat ⊕ (Tg Pt In ⊕ HY)))) where
  τ := Copy Pt In Y
  t0 := (([], []), fun _ _ => none)
  step t q := match q with
    | .inl (i, x) => (inL (call (i, fwd t i x))).map fun o => (.inl o, track (K := K) t i (fwd t i x) o)
    | .inr (.inl a) => (inR (inL (call a))).map fun c => (.inr (.inl c), t)
    | .inr (.inr (.inl q)) => (match q with
        | .commit l v => (inR (inR (inL (call (l, v))))).map fun _ => ()
        | _ => .ret ()).map fun _ => (.inr (.inr (.inl (stdAdv f t.1 q).1)), ((stdAdv f t.1 q).2, t.2))
    | .inr (.inr (.inr z)) => (inR (inR (inR (call z)))).map fun c => (.inr (.inr (.inr c)), t)

def upC (c : Cs Pt In Y) (m : List Nat) : Cs Pt In Y := c.mapIdx fun h e => { e with opened := e.opened || decide (h ∈ m) }
def hideC (z : Y) (c : Cs Pt In Y) (m : List Nat) : Cs Pt In Y :=
  c.mapIdx fun h e => if e.opened || decide (h ∈ m) then e else { e with val := z }
def Rnd.took : Rnd Pt X → Option (Pt → Nat) | .listed _ L => some L | .shown _ L => some L | .done L => some L | _ => none
def Rnd.hold (i : Pt) : Rnd Pt X → Option (X × Nat) | .com k h => some (k, h) | .listed k L => some (k, L i) | _ => none
def lsOf (p : NPS Pt In X) : Lists Pt In := fun i s => ((p i).2 s).took
def copyOf (p : NPS Pt In X) (c : Cs Pt In Y) (m : List Nat) : Copy Pt In Y := ((hideC (smul (0 : K) 0) c m, m), lsOf p)
structure SInv (p : NPS Pt In X) (c : Cs Pt In Y) (m : List Nat) : Prop where
  lt : ∀ h ∈ m, h < c.length
  val : ∀ i s k h, ((p i).2 s).hold i = some (k, h) → c[h]?.map (·.val) = some (S.φ k)

section lists
variable {c : Cs Pt In Y} {m : List Nat} {z : Y}
theorem up_len : (upC c m).length = c.length := by simp [upC]
theorem hide_len : (hideC z c m).length = c.length := by simp [hideC]
theorem not_len (h : ∀ h ∈ m, h < c.length) : c.length ∉ m := fun x => Nat.lt_irrefl _ (h _ x)
theorem up_hon (h : ∀ h ∈ m, h < c.length) (l y) : upC (c ++ [⟨l, y, false⟩]) m = upC c m ++ [⟨l, y, false⟩] := by
  simp [upC, List.mapIdx_concat, not_len h]
theorem hide_hon (h : ∀ h ∈ m, h < c.length) (l y) : hideC z (c ++ [⟨l, y, false⟩]) m = hideC z c m ++ [⟨l, z, false⟩] := by
  simp [hideC, List.mapIdx_concat, not_len h]
theorem up_adv (l y) : upC (c ++ [⟨l, y, false⟩]) (c.length :: m) = upC c m ++ [⟨l, y, true⟩] := by
  simp only [upC, List.mapIdx_concat]; congr 1
  · exact List.ext_getElem (by simp) fun n a _ => by
      have : n ≠ c.length := by simp at a; omega
      simp [this]
  · simp
theorem hide_adv (l y) : hideC z (c ++ [⟨l, y, false⟩]) (c.length :: m) = hideC z c m ++ [⟨l, y, false⟩] := by
  simp only [hideC, List.mapIdx_concat]; congr 1
  · exact List.ext_getElem (by simp) fun n a _ => by
      have : n ≠ c.length := by simp at a; omega
      simp [this]
  · simp
theorem up_open (h : Nat) : upC (c.modify h fun e => { e with opened := true }) m =
    (upC c m).modify h fun e => { e with opened := true } := List.ext_getElem? fun n => by
  simp only [upC, List.getElem?_mapIdx, List.getElem?_modify]
  cases c[n]? <;> by_cases e : h = n <;> simp [e]
theorem up_own {h : Nat} (hm : h ∈ m) : upC (c.modify h fun e => { e with opened := true }) m = upC c m :=
  List.ext_getElem? fun n => by
    simp only [upC, List.getElem?_mapIdx, List.getElem?_modify]
    cases c[n]? <;> by_cases e : h = n <;> simp [e]
    subst e; simp [hm]
theorem hide_own {h : Nat} (hm : h ∈ m) : hideC z (c.modify h fun e => { e with opened := true }) m =
    (hideC z c m).modify h fun e => { e with opened := true } := List.ext_getElem? fun n => by
  simp only [hideC, List.getElem?_mapIdx, List.getElem?_modify]
  cases c[n]? <;> by_cases e : h = n <;> simp [e]
  subst e; simp [hm]
theorem hide_open {h : Nat} {y : Y} (hv : c[h]?.map (·.val) = some y) : hideC z (c.modify h fun e => { e with opened := true }) m =
    (hideC z c m).modify h fun e => { e with val := y, opened := true } := List.ext_getElem? fun n => by
  simp only [hideC, List.getElem?_mapIdx, List.getElem?_modify]
  by_cases e : h = n
  · subst e
    cases w : c[h]? with
    | none => simp
    | some a => rw [w] at hv; cases hv; simp; split <;> rfl
  · cases c[n]? <;> simp [e]
theorem hide_view : (hideC z c m).map Com.view = c.map Com.view := List.ext_getElem? fun n => by
  simp only [hideC, List.getElem?_mapIdx, List.getElem?_map]
  cases c[n]? with
  | none => rfl
  | some a => obtain ⟨l, y, _ | _⟩ := a <;> simp [Com.view]; split <;> simp
theorem up_lab (n : Nat) : (upC c m)[n]?.map (·.lab) = c[n]?.map (·.lab) := by
  simp only [upC, List.getElem?_mapIdx]; cases c[n]? <;> rfl
theorem hide_shut (n : Nat) : (∃ e, (hideC z c m)[n]? = some e ∧ e.opened = false) ↔ ∃ e, c[n]? = some e ∧ e.opened = false := by
  simp only [hideC, List.getElem?_mapIdx]
  cases c[n]? with
  | none => simp
  | some a => obtain ⟨l, y, _ | _⟩ := a <;> simp; split <;> simp
theorem up_val {n : Nat} (h : ¬ ∃ e, c[n]? = some e ∧ e.opened = false) : (upC c m)[n]? = c[n]? := by
  simp only [upC, List.getElem?_mapIdx]
  cases w : c[n]? with
  | none => rfl
  | some a => obtain ⟨l, y, _ | _⟩ := a
              · exact absurd ⟨_, w, rfl⟩ h
              · simp
theorem val_open (h n : Nat) : (c.modify h fun e => { e with opened := true })[n]?.map (·.val) = c[n]?.map (·.val) := by
  simp only [List.getElem?_modify]; cases c[n]? <;> by_cases e : h = n <;> simp [e]
theorem val_app {n : Nat} {y : Y} (e) (h : c[n]?.map (·.val) = some y) : (c ++ [e])[n]?.map (·.val) = some y := by
  cases w : c[n]? with
  | none => rw [w] at h; cases h
  | some a => rw [app_keep _ w]; exact w ▸ h
end lists

theorem ls_put (p : NPS Pt In X) (i s) (g : Rnd Pt X) :
    lsOf (put p i ((p i).1, put (p i).2 s g)) = put (lsOf p) i (put (lsOf p i) s g.took) := by
  funext j t; unfold lsOf
  by_cases e : j = i
  · subst e; by_cases e' : t = s
    · subst e'; simp only [put_self]
    · simp only [put_self, put_ne _ _ e']
  · simp only [put_ne _ _ e]
theorem ls_keep (p : NPS Pt In X) (i s) {g : Rnd Pt X} (h : g.took = ((p i).2 s).took) :
    lsOf (put p i ((p i).1, put (p i).2 s g)) = lsOf p := by
  rw [ls_put, h]; exact (congrArg _ (put_id (lsOf p i) s)).trans (put_id _ _)
theorem SInv.step {p : NPS Pt In X} {c c' : Cs Pt In Y} {m} (h : SInv S p c m) (i s) (g : Rnd Pt X) (hl : c.length ≤ c'.length)
    (hv : ∀ (n : Nat) y, c[n]?.map (·.val) = some y → c'[n]?.map (·.val) = some y)
    (hg : ∀ k n, g.hold i = some (k, n) → c'[n]?.map (·.val) = some (S.φ k)) : SInv S (put p i ((p i).1, put (p i).2 s g)) c' m := by
  refine ⟨fun n a => Nat.lt_of_lt_of_le (h.lt n a) hl, fun j t k n => ?_⟩
  by_cases e : j = i
  · subst e; by_cases e' : t = s
    · subst e'; simp only [put_self]; exact hg k n
    · simp only [put_self, put_ne _ _ e']; exact fun a => hv _ _ (h.val j t k n a)
  · simp only [put_ne _ _ e]; exact fun a => hv _ _ (h.val j t k n a)

theorem std_act {p : NPS Pt In X} {c : Cs Pt In Y} {m} (h : SInv S p c m) (l τ) (i : Pt) (y : Y) (x : X) (q : NA Pt In Y) (F F')
    (hf : ∀ o st c' lo, SInv S (put p i ((p i).1, st)) c' m →
      track (K := K) (copyOf (K := K) p c m) i (fwd (copyOf (K := K) p c m) i q) o = copyOf (K := K) (put p i ((p i).1, st)) c' m →
      F ((o, st), (c', lo)) ≤ F' ((o, st), (upC c' m, lo))) :
    ((signer S early lam P.ok i y x (p i).1 (p i).2 q).run (lowH P f uY) (c, (l, τ))).E F ≤
      ((signer S early lam P.ok i y x (p i).1 (p i).2 (fwd (copyOf (K := K) p c m) i q)).run (lowH P f uY) (upC c m, (l, τ))).E F' := by
  have no := hf .no (p i).2 c (l, τ) ((fillP_same p i).symm ▸ h) (by
    rw [fillP_same]; cases fwd (copyOf (K := K) p c m) i q <;> rfl)
  have NO : ((Prog.ret (NC.no, (p i).2)).run (lowH P f uY) (c, (l, τ))).E F ≤
      ((Prog.ret (NC.no, (p i).2)).run (lowH P f uY) (upC c m, (l, τ))).E F' := le2 (E_ret _ _ _ _) (E_ret _ _ _ _) no
  cases q with
  | begin s =>
    simp only [fwd, signer] at hf ⊢
    split
    · next a =>
      rw [E_coin, E_coin]
      refine E_mono _ fun k => ?_
      rw [E_run_map, E_run_map, low_com, low_com]
      refine le2 (E_pure _ _) (E_pure _ _) ?_
      have := hf (.handle c.length) (put (p i).2 s (.com k c.length)) (c ++ [⟨(i, s), S.φ k, false⟩]) (l, τ)
        (h.step S i s _ (by simp) (fun _ _ => val_app _) fun k' n e => by cases e; simp)
        (by simp only [track, copyOf]; rw [hide_hon h.lt, ls_keep p i s (by rw [a.1]; rfl)])
      rw [up_hon h.lt] at this; rw [up_len]; exact this
    · exact NO
  | list s L =>
    simp only [fwd, signer] at hf ⊢
    cases w : (p i).2 s <;> simp only [] <;> try exact NO
    next k n =>
    rw [E_run_bind, E_run_bind, low_labels P f uY c l τ _ _ _ decide_eq_true_iff,
      low_labels P f uY (upC c m) l τ _ _ _ (decide_eq_true_iff.trans (by simp only [up_lab]; rfl))]
    dsimp only; split
    · next a =>
      rw [E_run_map, E_run_map, low_send, low_send]
      exact hf _ _ c _ (h.step S i s _ (Nat.le_refl _) (fun _ _ => id) fun k' n' e => by
        cases e; exact h.val i s k _ (by rw [w, a.2]; rfl)) (by simp only [track, copyOf]; rw [ls_put]; rfl)
    · exact NO
  | opn s =>
    simp only [fwd, signer] at hf ⊢
    cases w : (p i).2 s <;> simp only [] <;> try exact NO
    next k L =>
    rw [E_run_bind, E_run_bind, low_echo P f uY c l τ _ _ _ _ _ decide_eq_true_iff,
      low_echo P f uY (upC c m) l τ _ _ _ _ _ decide_eq_true_iff]
    dsimp only; split
    · rw [E_run_map, E_run_map, low_com, low_com]
      refine le2 (E_pure _ _) (E_pure _ _) ?_
      dsimp only; rw [← up_open]
      exact hf _ _ _ _ (h.step S i s _ (by simp) (fun n _ e => (val_open _ n).trans e) fun _ _ e => by cases e) (by
        simp only [track, copyOf]
        rw [ls_keep p i s (by rw [w]; rfl), hide_open (h.val i s k _ (by rw [w]; rfl))]
        simp only [lsOf, w, Rnd.took, Option.getD_some])
    · exact NO
  | resp s B =>
    simp only [fwd] at hf ⊢
    by_cases a : ∃ L, (copyOf (K := K) p c m).2 i s = some L ∧ ∃ j ∈ s.2.1, ∃ e, (copyOf (K := K) p c m).1.1[L j]? = some e ∧ e.opened = false
    · rw [if_pos a]
      obtain ⟨L, a, j, hj, b⟩ := a
      obtain ⟨e, b, b'⟩ := (hide_shut _).1 b
      simp only [signer]
      cases w : (p i).2 s <;> simp only [copyOf, lsOf, w, Rnd.took] at a ⊢ <;> first | exact NO | cases a | skip
      rw [E_run_bind, low_echo P f uY c l τ _ _ _ _ _ decide_eq_true_iff, E_run_bind,
        low_values P f uY c l τ _ _ false ⟨nofun, fun z => by
          obtain ⟨_, z⟩ := z _ (List.mem_map_of_mem hj); rw [b] at z; cases z; cases b'⟩]
      dsimp only; rw [if_neg (by simp)]; exact NO
    · rw [if_neg a] at hf ⊢
      simp only [signer]
      cases w : (p i).2 s <;> simp only [] <;> try exact NO
      next k L =>
      have u : ∀ j ∈ s.2.1, (upC c m)[L j]? = c[L j]? := fun j hj => up_val fun z =>
        a ⟨L, by simp only [copyOf, lsOf, w, Rnd.took], j, hj, (hide_shut _).2 z⟩
      rw [E_run_bind, E_run_bind, low_echo P f uY c l τ _ _ _ _ _ decide_eq_true_iff,
        low_echo P f uY (upC c m) l τ _ _ _ _ _ decide_eq_true_iff, E_run_bind, E_run_bind,
        low_values P f uY c l τ _ _ _ decide_eq_true_iff,
        low_values P f uY (upC c m) l τ _ _ _ ((decide_eq_true_iff (p := ∀ z ∈ s.2.1.map fun j => (L j, B j), ∃ b, c[z.1]? = some ⟨b, z.2, true⟩)).trans (by
          simp only [List.forall_mem_map]; exact forall_congr' fun j => forall_congr' fun hj => by rw [u j hj]))]
      dsimp only; split
      · rw [E_run_map, E_run_map, low_hash, low_hash]
        exact E_mono _ fun r => hf _ _ c _ (h.step S i s _ (Nat.le_refl _) (fun _ _ => id) fun _ _ e => by cases e)
          (by simp only [track, copyOf]; rw [ls_keep p i s (by rw [w]; rfl)])
      · exact NO

section main
attribute [local irreducible] Dist.bind
variable (R : Res Pt (Option (PK Pt Y × X)) A C)
noncomputable def stH : Step (Cs Pt In Y × List Nat) (CH (CLab Pt In) Y) (Nat ⊕ Bool) := (comsStd (CLab Pt In) f).hon
noncomputable def midS := both R.hon (both (stH (Pt := Pt) (In := In) f) (both (Lss.tgH (Z := Echo Pt In) P.cor) (lazy (X := HX) uY)))
noncomputable def midI := both R.hon (lowH (In := In) (HX := HX) P f uY)
theorem passive {α : Type} (T : Prog (Pt ⊕ NH Pt In Y HX) (Option (PK Pt Y × X) ⊕ ((Nat ⊕ Bool) ⊕ (Bool ⊕ HY))) α) (r c m lo G) :
    (T.run (midS P f uY R) (r, ((c, m), lo))).E G =
      (T.run (midI P f uY R) (r, (c, lo))).E fun z => G (z.1, (z.2.1, ((z.2.2.1, m), z.2.2.2))) := by
  induction T generalizing r c lo with
  | ret x => rw [E_ret, E_ret]
  | coin d k ih => rw [E_coin, E_coin]; exact E_congr _ fun b => ih b r c lo
  | ask q k ih =>
    rw [E_ask, E_ask]
    rcases q with q | q | q
    · refine (E_map _ _ _).trans (Eq.trans ?_ (E_map _ _ _).symm)
      exact E_congr _ fun z => ih _ _ _ _
    · refine (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans (Eq.trans ?_ ((E_map _ _ _).trans (E_map _ _ _)).symm)))
      exact E_congr _ fun z => ih _ _ _ _
    · refine (E_map _ _ _).trans ((E_map _ _ _).trans (Eq.trans ?_ ((E_map _ _ _).trans (E_map _ _ _)).symm))
      exact E_congr _ fun z => ih _ _ _ _
noncomputable abbrev StR := roundsStd (In := In) (HX := HX) S early lam P f uY R
noncomputable abbrev StI := rounds (In := In) (HX := HX) S early lam P f uY R
theorem hS_eq : (R.par ((comsStd (CLab Pt In) f).par ((tags P.cor (Echo Pt In)).par (oracle (HX := HX) uY)))).hon = midS P f uY R := by
  rw [par_hon, par_hon, par_hon]; rfl
theorem hI_eq : (R.par ((coms (CLab Pt In) f).par ((tags P.cor (Echo Pt In)).par (oracle (HX := HX) uY)))).hon = midI P f uY R := by
  rw [par_hon, par_hon, par_hon]; rfl
noncomputable def tgoA : Step (Tg Pt In × Table HX HY) (Unit ⊕ HX) (Tg Pt In ⊕ HY) := ((tags P.cor (Echo Pt In)).par (oracle uY)).adv
noncomputable def cmA : Step (Cs Pt In Y) (CLab Pt In × V) Nat := (coms (CLab Pt In) f).adv
noncomputable def aI := onAdv (signers S early lam P).net (midI P f uY R)
  (both R.adv (both (cmA (Pt := Pt) (In := In) f) (tgoA (In := In) (HX := HX) P uY)))
theorem aI_eq : (StI S early lam P f uY R).adv = aI S early lam P f uY R := by
  unfold StI rounds; rw [on_adv, hI_eq, par_adv, par_adv]; rfl
theorem aI_l (q) (u G) : ((inL (call q)).run (aI S early lam P f uY R) u).E G =
    (((signers S early lam P).net u.1 q).run (midI P f uY R) u.2).E fun r => G (r.1.1, (r.1.2, r.2)) :=
  (E_inL (s1 := wrap (signers S early lam P).net (midI P f uY R)) id (fun _ _ _ => E_map _ _ _) _ u G).trans
    ((E_call _ _ _ _).trans (E_wrap _ _ _ _ _ _))
theorem aI_r {α : Type} (T : Prog _ _ α) (p u G) : ((inR T).run (aI S early lam P f uY R) (p, u)).E G =
    (T.run (both R.adv (both (cmA f) (tgoA P uY))) u).E fun r => G (r.1, (p, r.2)) :=
  E_inR (st := aI S early lam P f uY R) (fun u => (p, u)) (fun _ _ _ => E_map _ _ _) _ u G
noncomputable def stA : Step (Cs Pt In Y × List Nat) (StA (CLab Pt In) V) (Nat ⊕ List (CLab Pt In × Option Y)) :=
  fun s q => .pure (stdAdv f s q)
theorem aS_eq : (StR S early lam P f uY R).adv =
    onAdv (signers S early lam P).net (midS P f uY R) (both R.adv (both (stA f) (tgoA P uY))) := by
  unfold StR roundsStd; rw [on_adv, hS_eq, par_adv, par_adv]; rfl

/-- **Standard commitments give the adversary nothing more**: the signers on them realize rounds with error 0. -/
theorem std_realizes : Realizes 0 (roundsStd S early lam P f uY R) (simStdCom (K := K) f) (rounds S early lam P f uY R) := by
  refine Le.of_sim (R := StR S early lam P f uY R) (R' := (simStdCom (K := K) f).on (StI S early lam P f uY R))
    (fun s t => ∃ p r c m lo, SInv S p c m ∧ s = (p, (r, ((c, m), lo))) ∧ t = (copyOf (K := K) p c m, (p, (r, (upC c m, lo)))))
    (fun F F' hf _ => ?_) (fun s t q r F F' hf _ => ?_) fun s t q r F F' hf _ => ?_
  · refine le2 ((E_map _ _ _).trans (E_bind _ _ _)) ((E_map _ _ _).trans ((E_map _ _ _).trans (E_bind _ _ _))) (E_mono _ fun r => ?_)
    iterate 2 refine le2 ((E_map _ _ _).trans ((E_bind _ _ _).trans (E_pure _ _))) ((E_map _ _ _).trans ((E_bind _ _ _).trans (E_pure _ _))) ?_
    exact le2 ((E_map _ _ _).trans (E_pure _ _)) ((E_map _ _ _).trans (E_pure _ _))
      (hf _ _ ⟨_, r, [], [], _, ⟨nofun, fun _ _ _ _ e => by cases e⟩, rfl, rfl⟩)
  · obtain ⟨p, r, c, m, ⟨l, τ⟩, h, rfl, rfl⟩ := r
    refine le2 (E_wrap _ _ _ _ _ _) ((E_map _ _ _).trans (E_wrap _ _ _ _ _ _)) ?_
    rw [hS_eq, hI_eq]
    refine le2 (passive P f uY R _ _ _ _ _ _) rfl ?_
    cases q with
    | hash x =>
      refine le2 ((E_run_map _ _ _ _ _).trans ((E_bothR _ _ _ _ _ _).trans (low_hash P f uY c l τ _ _)))
        ((E_run_map _ _ _ _ _).trans ((E_bothR _ _ _ _ _ _).trans (low_hash P f uY _ l τ _ _))) ?_
      exact E_mono _ fun z => hf _ _ _ ⟨p, r, c, m, _, h, rfl, rfl⟩
    | approve a =>
      have e : ∀ i, (put p a.1 (a :: (p a.1).1, (p a.1).2) i).2 = (p i).2 := put_keep Prod.snd p a.1 rfl
      refine le2 (E_ret _ _ _ _) (E_ret _ _ _ _) (hf _ _ _ ⟨_, r, c, m, _, ⟨h.lt, fun i => by rw [e]; exact h.val i⟩, rfl, ?_⟩)
      have : lsOf p = lsOf (put p a.1 (a :: (p a.1).1, (p a.1).2)) := by funext i s; simp only [lsOf, e]
      simp only [copyOf, ← this]; rfl
    | key i =>
      refine le2 ((E_run_map _ _ _ _ _).trans ((E_bothL _ _ _ _ _ _).trans (E_call _ _ _ _)))
        ((E_run_map _ _ _ _ _).trans ((E_bothL _ _ _ _ _ _).trans (E_call _ _ _ _))) ?_
      exact E_mono _ fun z => hf _ _ _ ⟨p, _, c, m, _, h, rfl, rfl⟩
  · obtain ⟨p, r, c, m, ⟨l, τ⟩, h, rfl, rfl⟩ := r
    refine le2 (by rw [aS_eq])
      ((E_wrap _ _ _ _ _ _).trans (by rw [aI_eq])) ?_
    rcases q with ⟨i, x⟩ | a | q | z
    · refine le2 ((E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans (passive P f uY R _ _ _ _ _ _)))
        ((E_run_map _ _ _ _ _).trans (aI_l S early lam P f uY R _ _ _)) ?_
      have no : ∀ r', F (.inl .no, (p, (r', ((c, m), (l, τ))))) ≤ F' (.inl .no,
          (track (K := K) (copyOf (K := K) p c m) i (fwd (copyOf (K := K) p c m) i x) (NC.no : NC X Y), (p, (r', (upC c m, (l, τ)))))) :=
        fun r' => hf _ _ _ ⟨p, r', c, m, _, h, rfl, by cases fwd (copyOf (K := K) p c m) i x <;> rfl⟩
      simp only [signers]
      by_cases w : P.cor i = true
      · rw [if_pos w, if_pos w]; exact le2 (E_ret _ _ _ _) (E_ret _ _ _ _) (no r)
      · rw [if_neg w, if_neg w]
        refine le2 ((E_run_bind _ _ _ _ _).trans ((E_bothL _ _ _ _ _ _).trans (E_call _ _ _ _)))
          ((E_run_bind _ _ _ _ _).trans ((E_bothL _ _ _ _ _ _).trans (E_call _ _ _ _))) (E_mono _ fun ⟨o, r'⟩ => ?_)
        cases o with
        | none => exact le2 (E_ret _ _ _ _) (E_ret _ _ _ _) (no r')
        | some k =>
          refine le2 ((E_run_map _ _ _ _ _).trans (E_bothR _ _ _ _ _ _)) ((E_run_map _ _ _ _ _).trans (E_bothR _ _ _ _ _ _)) ?_
          exact std_act S early lam P f uY h l τ i k.1.1 k.2 x _ _ fun o st c' lo h' e =>
            hf _ _ _ ⟨_, r', c', m, lo, h', rfl, by rw [← e]; rfl⟩
    · refine le2 ((E_map _ _ _).trans (E_map _ _ _)) ((E_run_map _ _ _ _ _).trans ((aI_r S early lam P f uY R _ _ _ _).trans
        ((E_bothL _ _ _ _ _ _).trans (E_call _ _ _ _)))) ?_
      exact E_mono _ fun z => hf _ _ _ ⟨p, _, c, m, _, h, rfl, rfl⟩
    · refine le2 ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans (E_pure _ _)))) (E_run_map _ _ _ _ _) ?_
      cases q with
      | commit a v =>
        refine le2 rfl ((E_run_map _ _ _ _ _).trans ((aI_r S early lam P f uY R _ _ _ _).trans ((E_bothR _ _ _ _ _ _).trans
          ((E_bothL _ _ _ _ _ _).trans ((E_call _ _ _ _).trans (E_pure _ _)))))) ?_
        simp only [stdAdv, copyOf, hide_len, ← hide_adv, ← up_adv]
        refine hf _ _ _ ⟨p, r, _, _, _, ⟨fun n e => ?_, fun i s k n e => val_app _ (h.val i s k n e)⟩, rfl, rfl⟩
        rcases List.mem_cons.1 e with e | e
        · simp [e]
        · have := h.lt n e; simp; omega
      | opn n =>
        refine le2 rfl (E_ret _ _ _ _) ?_
        simp only [stdAdv, copyOf]
        by_cases e : n ∈ m
        · simp only [e, if_true, ← hide_own e]
          rw [← up_own (c := c) e]
          exact hf _ _ _ ⟨p, r, _, m, _, ⟨fun a b => by simpa using h.lt a b, fun i s k a b => (val_open _ a).trans (h.val i s k a b)⟩,
            rfl, rfl⟩
        · simp only [e, if_false]; exact hf _ _ _ ⟨p, r, c, m, _, h, rfl, rfl⟩
      | read =>
        refine le2 rfl (E_ret _ _ _ _) ?_
        simp only [stdAdv, copyOf, hide_view]
        exact hf _ _ _ ⟨p, r, c, m, _, h, rfl, rfl⟩
    · refine le2 ((E_map _ _ _).trans ((E_map _ _ _).trans (E_map _ _ _))) ((E_run_map _ _ _ _ _).trans
        ((aI_r S early lam P f uY R _ _ _ _).trans ((E_bothR _ _ _ _ _ _).trans ((E_bothR _ _ _ _ _ _).trans (E_call _ _ _ _))))) ?_
      exact E_mono _ fun z => hf _ _ _ ⟨p, r, c, m, _, h, rfl, rfl⟩
end main

/-- Calls of H at either interface and responses, and openings by honest signers. -/
def sHash : SH Pt In HX ⊕ SdA Pt In V Y HX (DA Pt) → Nat
  | .inl (.hash _) => 1 | .inr (.inl (_, .resp _ _)) => 1 | .inr (.inr (.inr (.inr (.inr _)))) => 1 | _ => 0
def sOpen : SH Pt In HX ⊕ SdA Pt In V Y HX (DA Pt) → Nat | .inr (.inl (_, .opn _)) => 1 | _ => 0
omit [Mod K X] in
theorem simStdCom_cost {C : Type} (c' : SdA Pt In V Y HX (DA Pt) → Nat) (c : NetA Pt In V Y HX → Nat)
    (h1 : ∀ i x, c (.inl (i, x)) = c' (.inl (i, x))) (h2 : ∀ i s L, c (.inl (i, .list s L)) = 0) (h3 : ∀ a, c (.inr (.inl a)) = 0)
    (h4 : ∀ a, c (.inr (.inr (.inl a))) = 0) (h5 : ∀ z, c (.inr (.inr (.inr z))) = c' (.inr (.inr (.inr z)))) :
    (simStdCom (K := K) (X := X) (HY := HY) (C := C) f).Cost c' c := fun t q => by
  rcases q with ⟨i, x⟩ | a | q | z
  · refine budget_map (budget_inL ((budget_call _ _).mono ?_)) _
    cases x <;> simp only [fwd] <;> first | exact Nat.le_of_eq (h1 _ _) | skip
    split
    · rw [h2]; exact Nat.zero_le _
    · exact Nat.le_of_eq (h1 _ _)
  · exact budget_map (budget_inR (budget_inL ((budget_call _ _).mono (by rw [h3]; exact Nat.zero_le _)))) _
  · refine budget_map ?_ _
    cases q
    · exact budget_map (budget_inR (budget_inR (budget_inL ((budget_call _ _).mono (by rw [h4]; exact Nat.zero_le _))))) _
    all_goals trivial
  · exact budget_map (budget_inR (budget_inR (budget_inR ((budget_call _ _).mono (Nat.le_of_eq (h5 z)))))) _
omit [Mod K X] in
/-- The simulator adds no call of H, no response and no opening. -/
theorem std_budget {C α : Type} {T : Prog (SH Pt In HX ⊕ SdA Pt In V Y HX (DA Pt)) (SB (Pub Pt Y) HY ⊕ SdC Pt In X Y HY C) α}
    {qH qS : Nat} (h1 : Budget sHash T qH) (h2 : Budget sOpen T qS) :
    Budget nHash ((simStdCom (K := K) f).absorb T) qH ∧ Budget nOpen ((simStdCom (K := K) f).absorb T) qS :=
  ⟨Simu.Cost.absorb (c' := sHash) (simStdCom_cost f _ _ (fun _ x => by cases x <;> rfl) (fun _ _ _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun z => by cases z <;> rfl) (fun x => by cases x <;> exact Nat.le_refl _) h1,
   Simu.Cost.absorb (c' := sOpen) (simStdCom_cost f _ _ (fun _ x => by cases x <;> rfl) (fun _ _ _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun _ => rfl) (fun _ => Nat.zero_le _) h2⟩

variable (Z : Shr Pt K) {D : Dist (Y × (Pt → X))} {DA' : Dist (Pt → X)} {p : Rat}
/-- **The bound of rounds_ko holds on standard commitments.** -/
theorem std_ko (hS : S.Fit p) (hY : uY ≠ []) (hg : S.gen.mass = 1) (hZ : Z.Ok X P)
    (hs : Splits P.cor D (linSplit S.gen S.φ Z.μ) DA' fun a j => a j) {qH qS : Nat} (T)
    (h1 : Budget sHash T qH) (h2 : Budget sOpen T qS) :
    forge P true S.vf (roundsStd S early Z.lam P id uY (dealer (withImages S D) P.cor)) T ≤
      ko S uY (toKoO S uY ((simCr S P Z).absorb ((simNetD S early P Z DA' id 0).absorb ((simStdCom (K := K) id).absorb T)))) +
        ((qS * (qH + qS) : Nat) : Rat) * p := by
  have a := Ev.forge_mono P true S.vf (std_realizes S early Z.lam P id uY (dealer (withImages S D) P.cor)) T
  rw [Rat.add_zero, Ev.forge_absorb] at a
  have b := std_budget (K := K) id h1 h2
  exact Rat.le_trans a (rounds_ko S early P Z uY hS hY hg hZ hs _ b.1 b.2)
/-- **On standard commitments with proofs of knowledge the protocol realizes the single-party signer.** -/
theorem std_alg (hS : S.Fit p) (hY : uY ≠ []) (hg : S.gen.mass = 1) (hZ : Z.Ok X P)
    (hs : Splits P.cor D (linSplit S.gen S.φ Z.μ) DA' fun a j => a j) :
    Realizes 0 (roundsStd S early Z.lam P S.φ uY (dealer (withImages S D) P.cor))
      ((simStdCom (K := K) S.φ).comp ((simNetD S early P Z DA' S.φ 0).comp ((simK S P Z).comp (simP S))))
      ((S.alg (Pt := Pt)).res P true uY) :=
  ((std_realizes S early Z.lam P S.φ uY _).trans (rounds_alg S early P Z uY hS hY hg hZ hs)).mono (by decide +kernel)
/-- The same holds key by key, with one simulator. -/
theorem std_alg_key (hS : S.Fit p) (hY : uY ≠ []) (hZ : Z.Ok X P) (x : X)
    (hs : Splits P.cor D (linSplit (.pure x) S.φ Z.μ) DA' fun a j => a j) :
    Realizes 0 (roundsStd S early Z.lam P S.φ uY (dealer (withImages S D) P.cor))
      ((simStdCom (K := K) S.φ).comp ((simNetD S early P Z DA' S.φ 0).comp ((simK S P Z).comp (simP S))))
      (((S.alg (Pt := Pt)).at x).res P true uY) :=
  ((std_realizes S early Z.lam P S.φ uY _).trans (rounds_alg_key S early P Z uY hS hY hZ x hs)).mono (by decide +kernel)
/-- **With proofs of knowledge, a forgery on standard commitments is an EUF-CMA forgery**, with no loss, for each dealing that splits. -/
theorem std_cma (hS : S.Fit p) (hY : uY ≠ []) (hg : S.gen.mass = 1) (hZ : Z.Ok X P)
    (hs : Splits P.cor D (linSplit S.gen S.φ Z.μ) DA' fun a j => a j) (T) :
    forge P true S.vf (roundsStd S early Z.lam P S.φ uY (dealer (withImages S D) P.cor)) T ≤
      cma S.alg S.vf uY (Ev.toCma (((simNetD S early P Z DA' S.φ 0).comp ((simK S P Z).comp (simP S))).absorb
        ((simStdCom (K := K) S.φ).absorb T))) := by
  have a := Ev.forge_mono P true S.vf (std_realizes S early Z.lam P S.φ uY (dealer (withImages S D) P.cor)) T
  rw [Rat.add_zero, Ev.forge_absorb] at a
  exact Rat.le_trans a (Rat.add_zero (cma _ _ _ _) ▸ Ev.realizes_cma P true S.vf S.alg uY (rounds_alg S early P Z uY hS hY hg hZ hs) _)
/-- The forger of std_cma calls H at most qH times and the signer at most qS times. -/
theorem std_cma_budget {qH qS : Nat} {T} (h1 : Budget sHash T qH) (h2 : Budget sOpen T qS) (y : Pub Pt Y) :
    let B := Ev.toCma (((simNetD S early P Z DA' S.φ 0).comp ((simK S P Z).comp (simP S))).absorb ((simStdCom (K := K) S.φ).absorb T)) y
    Budget (Sum.elim (fun _ => 1) fun _ => 0) B qH ∧ Budget (Sum.elim (fun _ => 0) fun _ => 1) B qS :=
  rounds_cma_budget S early P Z (std_budget (K := K) S.φ h1 h2).1 (std_budget (K := K) S.φ h1 h2).2 y
/-- The forger of std_ko calls H at most qH times. -/
theorem std_ko_budget {qH qS : Nat} {T} (h1 : Budget sHash T qH) (h2 : Budget sOpen T qS) (y : Y) :
    Budget (fun _ => 1)
      (toKoO S uY ((simCr S P Z).absorb ((simNetD S early P Z DA' id 0).absorb ((simStdCom (K := K) id).absorb T))) y) qH :=
  rounds_ko_budget S early P Z uY (std_budget (K := K) id h1 h2).1 (std_budget (K := K) id h1 h2).2 y

/-- Commit and open at once. -/
def openNow (Lab V Y : Type) : Simu (Lab × V) Nat (StA Lab V) (Nat ⊕ List (Lab × Option Y)) :=
  ⟨Unit, (), fun _ q => .ask (.commit q.1 q.2) fun a => match a with
    | .inl h => .ask (.opn h) fun _ => .ret (h, ()) | .inr _ => Prog.fail⟩
theorem coms_std {Lab : Type} : Realizes 0 (coms Lab f) (openNow Lab V Y) (comsStd Lab f) := by
  refine Le.of_sim (fun s t => s = t.2.1) (fun F F' hf _ => ?_) (fun s t q r F F' hf _ => ?_) fun s t q r F F' hf _ => ?_
  · exact le2 (E_pure _ _) ((E_map _ _ _).trans (E_pure _ _)) (hf _ _ rfl)
  · subst r; exact le2 rfl ((E_map _ _ _).trans 
      (E_map (fun r : (Nat ⊕ Bool) × List (Com Lab Y) => (r.1, (r.2, t.2.2))) ((coms Lab f).hon t.2.1 q) _))
      (E_mono _ fun z => hf _ _ _ rfl)
  · subst r
    refine le2 (E_pure _ _) ((E_wrap _ _ _ _ _ _).trans ((E_ask _ _ _ _ _).trans ((E_pure _ _).trans
      ((E_ask _ _ _ _ _).trans ((E_pure _ _).trans (E_ret _ _ _ _)))))) (hf _ _ _ ?_)
    simp only [stdAdv, List.mem_cons, true_or, if_true]
    refine List.ext_getElem? fun n => ?_
    rw [List.getElem?_modify]
    rcases Nat.lt_trichotomy n t.2.1.length with e | e | e
    · rw [List.getElem?_append_left e, List.getElem?_append_left e]; simp [Nat.ne_of_gt e]
    · subst e; simp
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]; rfl
/-- **Correctness on standard commitments**: the session of rounds_runs, with the commitments of corrupt members opened at once,
ends in a valid signature. -/
theorem std_runs (s : Sess Pt In) (D : Dist (PK Pt Y × (Pt → X))) (hX : S.uX ≠ []) (hY : uY ≠ []) (ho : P.ok s.2.1) (hn : s.2.1.Nodup)
    (hm : D.mass = 1) (hD : ∀ k, D.Supp k → S.φ (msum K s.2.1 fun i => smul (lam s.2.1 i) (k.2 i)) = k.1.1) :
    1 ≤ ((((((openNow _ Y Y).left _ _).right _ _).right _ _).absorb (run1 S lam P s)).out (roundsStd S early lam P id uY (dealer D P.cor)).sys).Pr id := by
  have a := (((coms_std (Lab := CLab Pt In) (id : Y → Y)).parL ((tags P.cor (Echo Pt In)).par (oracle (HX := HX) uY))).parR
    (dealer D P.cor)).under (signers S early lam P)
  have b := a _ (run1 S lam P s) _ (test_ind id)
  rw [Rat.add_zero, out_absorb] at b
  exact rounds_runs S early lam P s D uY hX hY ho hn hm hD ▸ b

end Frm.Con
