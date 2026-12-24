import Model.AS.PDefs
import Model.AB.Base
import Model.AB.Eng
import Model.AB.Hist
import Model.PC.VInv
/-! The outputs of ideal runs fit, and a resharing reads keys that fit. -/
namespace E2E.AS
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AL E2E.AD E2E.AD.UB E2E.AB
open E2E.PB (supp_ret supp_ofD supp_pmap lz)
open E2E.PB.Tr (FitS.add FitS.congr fitS_at Sec.ext' hon_distP hon_distQ hon_len)
attribute [local irreducible] unifT Par.step keyDraw extS secOf

def KB (r : VS) : Prop := r.1.R.kind ≠ .reshare → r.1.cs.isSome → ∃ a, FitS r.1.R.f olds r.2.O a ∧
  (r.1.R.kind = .keygen → ∃ a0 w0 d, keyDraw.Supp d ∧ a = newK a0 w0 d)
/-- J: the places that have joined. -/
def RS (J : Id → Prop) (r : VS) : Prop := r.1.md ≠ none → ∀ K a, FitS r.1.R.f olds K a →
  (∀ i ∈ r.1.R.S, J i → (r.2.key i).sec = K i) → r.1.md = some true ∧ r.2.κ = a.vec.sec
def Jd (g : VH) (n : Nat) (i : Id) : Prop := ∃ src, g.Joined n i src
structure Val (g : VH) (s : S1) : Prop where
  kb : ∀ (n : Nat) r, s.runs[n]? = some r → KB r
  rs : ∀ (n : Nat) r, s.runs[n]? = some r → RS (Jd g n) r

theorem zeroS_fit {R : Par} (ok : R.Ok) (cs u) (G : List Id) : FitS R.f G (zeroS R cs u) .zero := by
  have k : ∀ {F : Type} [Field F] (pt : Id → F) (o : Prop) [Decidable o] (c : Nat → F),
      Fit pt R.f G (fun j => if o then 0 else zero1 pt R.f R.cOld c (pt j)) 0 := fun pt o _ c => by
    split
    · exact Fit.const _ _ _ _
    · exact ⟨_, AW.zero1_poly pt ok.S_cor c, fun _ _ => rfl, by unfold AW.zero1; grind⟩
  exact ⟨fun n => k ptP _ _, fun n => k ptQ _ _⟩
theorem add_zero' (a : Sec) : a.add .zero = a :=
  Sec.ext' (fun m => by show a.p m + 0 = _; grind) fun m => by show a.q m + 0 = _; grind
structure Nx (s s' : VS) : Prop where
  R : s'.1.R = s.1.R
  md : s'.1.md = s.1.md
  key : s'.2.key = s.2.key
  κ : s'.2.κ = s.2.κ
  kb : KB s → KB s'
theorem Nx.refl (s : VS) : Nx s s := ⟨rfl, rfl, rfl, rfl, id⟩
theorem Nx.rs {s s' : VS} (x : Nx s s') {J} (y : RS J s) : RS J s' := by
  unfold RS; rw [x.R, x.md, x.key, x.κ]; exact y
theorem pass_nx {s : VS} (ok : s.1.R.Ok) {i o cs f y} (h : (passV lawV s i o cs f).Supp y) : Nx s y.2 := by
  unfold passV at h
  dsimp only at h
  split at h
  · exact (PB.supp_zero h).elim
  split at h
  · rename_i k
    split at h
    · rw [supp_pure h]; exact .refl s
    split at h
    · exact (PB.supp_zero h).elim
    obtain ⟨s', a, b⟩ := supp_bind h
    have e : y.2 = s' := by
      split at b
      · rw [supp_pure b]
      · exact (PB.supp_zero b).elim
    rw [e]
    split at a
    · rw [supp_pure a]; exact .refl s
    · obtain ⟨u, -, rfl⟩ := supp_map a
      exact ⟨rfl, rfl, rfl, rfl, fun _ c => absurd k c⟩
  · obtain ⟨s', a, rfl⟩ := supp_map h
    split at a
    · split at a
      · rw [supp_pure a]; exact .refl s
      · exact (PB.supp_zero a).elim
    split at a
    case isFalse => exact (PB.supp_zero a).elim
    rename_i ft
    obtain ⟨d, hd, a⟩ := supp_bind a
    obtain ⟨u, -, rfl⟩ := supp_map a
    refine ⟨rfl, rfl, rfl, rfl, fun _ _ _ => ⟨d.1, ?_, fun kg => ?_⟩⟩
    · have := FitS.add (FitS.add ft (fitS_at ok.S_cor olds (d.1.sub (s.1.a0 (cs.take (s.1.R.k + 6))))))
        (zeroS_fit ok (cs.take (s.1.R.k + 6)) u olds)
      rw [add_zero', PC.add_sub_sec] at this
      exact this
    · unfold lawV Par.fresh at hd
      rw [if_pos (show s.1.R.kind = .keygen from kg)] at hd
      obtain ⟨d0, s0, rfl⟩ := supp_map hd
      exact ⟨_, _, d0, s0, rfl⟩
theorem load_snd (s : VS) (x : RunIn) : (load s x).2.O = s.2.O ∧ (load s x).2.κ = s.2.κ ∧
    ∀ j, (∀ J, x ≠ .join j J) → (load s x).2.key j = s.2.key j := by
  cases x with
  | join i J =>
    unfold load; dsimp only; split
    · exact ⟨rfl, rfl, fun _ _ => rfl⟩
    · exact ⟨rfl, rfl, fun j c => PA.upd_ne _ _ fun e => c J (by rw [e])⟩
  | _ => exact ⟨rfl, rfl, fun _ _ => rfl⟩
theorem act_val {s : VS} (ok : s.1.R.Ok) {x y} (h : (actV lawV s x).Supp y) {J J' : Id → Prop} (sub : ∀ i, J i → J' i)
    (jn : ∀ i, (s.1.t.join i).isSome → J i) (nw : ∀ i K, x = .join i K → ¬ J i) (kb : KB s) (rs : RS J s) : KB y.2 ∧ RS J' y.2 := by
  unfold actV at h
  split at h
  · exact (PB.supp_zero h).elim
  rename_i al
  obtain ⟨l1, l2, l3⟩ := load_snd s x
  have l0 : (load s x).1 = s.1 := load_fst
  have k1 : KB (load s x) := by unfold KB; rw [l0, l1]; exact kb
  have r1 : RS J' (load s x) := by
    unfold RS; rw [l0, l2]
    exact fun m K a f e => rs m K a f fun i hi j => by rw [← l3 i fun K c => nw i K c j]; exact e i hi (sub i j)
  rw [← l0] at al ok jn
  generalize load s x = s1 at *
  have m : (mode s1 x).1.R = s1.1.R ∧ KB (mode s1 x) ∧ RS J' (mode s1 x) := by
    rcases mode_cases s1 x with ⟨_, e⟩ | ⟨tn, c⟩
    · rw [e]; exact ⟨rfl, k1, r1⟩
    have fit : ∀ K a, FitS s1.1.R.f olds K a → (∀ i ∈ s1.1.R.S, J' i → (s1.2.key i).sec = K i) → _ := fun K a f e =>
      ext_fit (o := fun j => (s1.2.key j).sec) f (fun j m => mem_olds.2 (ok.S_old j (PA.mem_hon.1 m).1)) (hon_distP ok) (hon_distQ ok)
        (hon_len ok) fun j m => e j (PA.mem_hon.1 m).1 (sub j (jn j (byContradiction (fun z => al ⟨tn, z⟩) j
          (PA.mem_hon.2 ⟨List.mem_append_left _ (PA.mem_hon.1 m).1, (PA.mem_hon.1 m).2⟩))))
    rcases c with ⟨_, e⟩ | ⟨c, e⟩ <;> rw [e]
    · exact ⟨rfl, k1, fun _ K a f e => ⟨rfl, congrArg (·.vec.sec) (fit K a f e).2⟩⟩
    · exact ⟨rfl, k1, fun _ K a f e => (c (by rw [(fit K a f e).2]; exact FitS.congr f (fit K a f e).1)).elim⟩
  dsimp only at h
  rw [← m.1] at ok
  generalize mode s1 x = s2 at *
  split at h
  · have := pass_nx (s := ((s2.1.go (keys s2) x).2, s2.2)) ok h
    exact ⟨this.kb m.2.1, this.rs m.2.2⟩
  · rw [supp_pure h]; exact m.2

variable {G : End} {E : Env} {nC : Nat} {cap : Caps} {h : VHA} {s s' : S1} {g g' : VH}
theorem par_of (B : Base G E nC cap h s) {n : Nat} {r} (e : s.runs[n]? = some r) : (flat h).pars[n]? = some r.1.R := by
  rw [← B.pars, List.getElem?_map, e]; rfl
theorem run_of (B : Base G E nC cap h s) {n : Nat} {R} (e : (flat h).pars[n]? = some R) : ∃ r, s.runs[n]? = some r ∧ r.1.R = R := by
  rw [← B.pars, List.getElem?_map] at e; exact Option.map_eq_some_iff.1 e
theorem RS.mono {J J' : Id → Prop} (sub : ∀ i, J i → J' i) {r} (x : RS J r) : RS J' r :=
  fun m K a f e => x m K a f fun i hi j => e i hi (sub i j)
theorem jd_cons {n i} (x : VQ × VA) : Jd g n i → Jd (x :: g) n i := fun ⟨src, y⟩ => ⟨src, (Le.cons g x).joined y⟩
theorem Val.same (V : Val g s) (x : VQ × VA) (e : s'.runs = s.runs) : Val (x :: g) s' :=
  ⟨fun n r c => V.kb n r (e ▸ c), fun n r c => (V.rs n r (e ▸ c)).mono fun _ => jd_cons x⟩
theorem val_act (B : Base G E nC cap h s) (V : Val (flat h) s) (e : s'.runs = s.runs) {j n x y} (q : VQ)
    (nw : ∀ i K, x = .join i K → ¬ Jd (flat h) n i) (c : (act1 none j s' n x).Supp y) : Val ((q, y.1) :: flat h) y.2 := by
  unfold act1 at c
  split at c
  · exact (PB.supp_zero c).elim
  rename_i r er
  rw [e] at er
  obtain ⟨z, hz, rfl⟩ := supp_map c
  have k := fun a => act_val (B.legal.hs.ok n _ (par_of B er)) hz (fun _ => jd_cons (q, a)) (B.run n r er).join nw (V.kb n r er) (V.rs n r er)
  refine ⟨fun m r' c => ?_, fun m r' c => ?_⟩ <;> dsimp only at c <;> rw [e] at c <;> rcases PA.set_cases c with ⟨rfl, rfl⟩ | ⟨_, c⟩
  · exact (k (.bit true)).1
  · exact V.kb m r' c
  · exact (k _).2
  · exact (V.rs m r' c).mono fun _ => jd_cons _
theorem val_step (B : Base G E nC cap h s) (V : Val (flat h) s) {X j q τ y} (L : LegalA G E nC cap h q)
    (c : ((AB.core1 X G E none j s q).run lz τ).Supp y) : Val (flat ((q, y.1.1) :: h)) y.1.2 := by
  cases q with
  | corruption pl ps =>
    rw [supp_ret c]
    refine ⟨fun n r' e => ?_, fun n r' e => ?_⟩ <;> obtain ⟨r, a, b1, b2, b3, b4, -⟩ := (moves_get trueT pl s.runs).2 n r' e
    · unfold KB; rw [b1, b2, b3]; exact V.kb n r a
    · unfold RS; rw [b1, b2, b4]; exact (V.rs n r a).mono fun _ ⟨src, z⟩ => ⟨src, remark_joined.2 z⟩
  | q x N =>
    replace c := supp_pmap c
    obtain ⟨z, c, rfl⟩ := c
    show Val ((x, z.1.1) :: flat h) z.1.2
    cases x with
    | hash => obtain ⟨_, -, rfl⟩ := supp_pmap c; exact V.same _ rfl
    | forge => obtain ⟨_, -, rfl⟩ := supp_pmap c; exact V.same _ rfl
    | encResp => obtain ⟨_, -, rfl⟩ := supp_pmap c; exact V.same _ rfl
    | guess => rw [supp_ret c]; exact V.same _ rfl
    | form => rw [supp_ret c]; exact V.same _ rfl
    | store => rw [supp_ret c]; exact V.same _ rfl
    | new R =>
      obtain ⟨r, a, e⟩ := supp_map (supp_ofD c).1
      obtain ⟨v, -, rfl⟩ := supp_map a
      rw [e]
      have k : ∀ (n : Nat) r, (s.runs ++ [(({ R := R, v := v }, {}) : VS)])[n]? = some r → s.runs[n]? = some r ∨ (r.1.cs = none ∧ r.1.md = none) :=
        fun n r c => by
          by_cases l : n < s.runs.length
          · rw [List.getElem?_append_left l] at c; exact .inl c
          · rw [List.getElem?_append_right (by omega)] at c
            rw [List.mem_singleton.1 (List.mem_of_getElem? c)]; exact .inr ⟨rfl, rfl⟩
      exact ⟨fun n r c => (k n r c).elim (V.kb n r) fun z _ y => (by rw [z.1] at y; cases y),
        fun n r c => (k n r c).elim (fun z => (V.rs n r z).mono fun _ => jd_cons _) fun z y => absurd z.2 y⟩
    | join n i l kn src =>
      obtain ⟨_, _, _, _, _, _, _, nj, _⟩ := L.1
      exact val_act (s' := s.join n i src) B V rfl _ (fun _ _ e ⟨src', z⟩ => by cases e; exact nj src' z) (supp_ofD c).1
    | reply => exact val_act B V rfl _ (by intro _ _ e; cases e) (supp_ofD c).1
    | fin => exact val_act B V rfl _ (by intro _ _ e; cases e) (supp_ofD c).1
    | peek => exact val_act B V rfl _ (by intro _ _ e; cases e) (supp_ofD c).1
/-- The invariant of the ideal vault. -/
def VInv (E : Env) (nC : Nat) (cap : Caps) (s : VHA × S1) : Prop := Base .one E nC cap s.1 s.2 ∧ Val (flat s.1) s.2
theorem vinv_init : VInv E nC cap ([], {}) := ⟨base_init .., nofun, nofun⟩
theorem vinv_keeps : Keeps (gv E nC cap) (VInv E nC cap) := fun s q τ r I c => ⟨base_keeps _ _ _ _ _ _ _ s q τ r I.1 c, by
  obtain ⟨L, y, sy, rfl⟩ := supp_guarded c
  exact val_step I.1 I.2 L sy⟩

end E2E.AS
