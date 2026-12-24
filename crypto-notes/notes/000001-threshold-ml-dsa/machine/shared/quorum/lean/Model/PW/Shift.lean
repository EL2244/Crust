import Model.PW.ShiftA
/-! A uniform table is a uniform table plus the hidden values. -/
namespace E2E.PW.Sh
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2
attribute [local irreducible] tbLaw cellLaw keyTab batchDraw wsOf FKey.kr pickP rowsOf psiAns ans0 serveY form tab xOf

section
variable {Q A : Type} (S : Src Q A) (E : Env) (k : FKey) (sh : Nat → Fq) (s : SD) (b : Nat) (B : HBat) (V : Views) (c : Nat → List FP) (i : Id)
theorem serve_some {w : Job} {y : Dat} (h : (s.at b w.codes).bind (·.1.y) = some y) (hl : w.Late) :
    serve S E k sh s b B V c i w = (S.late B V b y i w).map fun r => (r.1, s.back b w.codes r.2) := by
  cases w with
  | psi I M => exact False.elim hl
  | test I cs => exact False.elim hl
  | _ => simp only [serve, h, hl, not_true_eq_false, if_false]
theorem serve_fail {w : Job} (h1 : ∀ I M, w ≠ .psi I M) (h2 : ∀ I cs, w ≠ .test I cs)
    (h : (s.at b w.codes).bind (·.1.y) = none ∨ ¬ w.Late) : serve S E k sh s b B V c i w = Prog.fail := by
  cases w with
  | psi I M => exact absurd rfl (h1 I M)
  | test I cs => exact absurd rfl (h2 I cs)
  | _ =>
    simp only [serve]; split
    · next e => exact if_pos (h.resolve_left fun z => by rw [z] at e; cases e)
    · rfl
end
theorem xOf_T (V : Views) (I : List Nat) (y : Dat) (T : Tb) : xOf V I { y with T := T } = xOf V I y := by
  funext i j; unfold xOf; rfl
theorem shift_law (V : Views) (I : List Nat) (y : Dat) (d : Id × Nat → List FP) (G : Tb → Rat) :
    tbLaw.E G = tbLaw.E fun T => G (shiftT V I { y with T := T } d) := by
  rw [← tb_shift (shiftT V I { y with T := fun _ _ _ => 0 } d) G]
  refine E_congr _ fun T => congrArg G (funext fun l => funext fun k => funext fun n => ?_)
  simp only [shiftT, xOf_T]
  by_cases h : n < 60
  · rw [if_pos h, AddCommMonoid.zero_add]
  · rw [if_neg h, if_neg fun c => h c.2]

variable {O : Bytes → Y} {E : Env} {k : FKey} {n : Nat} {κ : Kp} {s : SD} {m : Mm} (h : Inv n s m)
  {sh : Nat → Fq} {b : Nat} {B : HBat} {V : Views} {c : Nat → List FP} {i : Id} (hb : s.bats[b]? = some B) (hr : s.rd b = some (V, c))
theorem mv_eq {rd : Rd} (hr : rd b = some (V, c)) (I y) : mv κ rd b I y = { y with T := shiftT V I y fun z => κ ((b, phNo I), z) } := by
  unfold mv; rw [hr]
include h hr in
theorem job_psi (I M) : Sim O n κ (serve (src0 O) E k sh (up κ s) b B V c i (.psi I M)) (serve (srcV datOf) E k sh s b B V c i (.psi I M)) m := by
  simp only [serve, at_up]
  cases e : s.at b I with
  | some x =>
    obtain ⟨φ, u⟩ := x
    show Sim O n κ (if φ.M = M then _ else _) (if φ.M = M then _ else _) m
    by_cases z : φ.M = M
    · rw [if_pos z, if_pos z]; exact sim_ret h
    · rw [if_neg z]; exact sim_fail
  | none =>
    have q : ((up κ s).phs.map fun φ => (φ.b, φ.I)) = s.phs.map fun φ => (φ.b, φ.I) := List.map_map ..
    rw [q]
    show Sim O n κ (if ¬ NewOk b V I _ s.ret then _ else _) (if ¬ NewOk b V I _ s.ret then _ else _) m
    by_cases z : NewOk b V I (s.phs.map fun φ => (φ.b, φ.I)) s.ret
    · rw [if_neg (not_not_intro z), if_neg (not_not_intro z)]
      refine sim_of (iid kitDraw (nonces I).length) (fun _ => psiAns E V I i M (c (phNo I)))
        (fun er => { s with phs := s.phs ++ [{ b := b, I := I, M := M, er := er }], msgs := M :: s.msgs }) (fun _ => m) (fun f => ?_) (fun F => ?_)
        fun er => h.add M er (by rw [hr]; nofun) z
      · rw [← iid_take kit_mass (shape_le z.1).1, ← E_cell_er, fr_map]
        refine (fr_read _ b (phNo I, 0) _).trans (E_congr _ fun x => (fr_ret _ _).trans (congrArg f (congrArg _ ?_)))
        unfold up; dsimp only; rw [List.map_append]; rfl
      · rw [evR_map]
        exact (evR_coin _ _ _).trans (E_congr _ fun x => evR_ret _ _)
    · rw [if_pos z]; exact sim_fail
include h hb hr in
theorem job_test (hB : StBits) (I cs) :
    Sim O n κ (serve (src0 O) E k sh (up κ s) b B V c i (.test I cs)) (serve (srcV datOf) E k sh s b B V c i (.test I cs)) m := by
  simp only [serve, at_up]
  cases e : s.at b I with
  | none => exact sim_fail
  | some x =>
    obtain ⟨⟨b', I', M, er, oy⟩, u⟩ := x
    obtain ⟨hu, rfl, rfl⟩ := SD.at_some e
    refine sim_up (pickP E k sh B V M (c (phNo I')) I') fun o => ?_
    by_cases z : o ≠ some cs
    · rw [if_pos z]; exact sim_fail
    · rw [if_neg z, if_neg z]
      cases oy with
      | some y =>
        show Sim O n κ (if (mv κ s.rd b' I' y).cs = cs then .ret (vAns E B V I' (mv κ s.rd b' I' y) i, up κ s) else Prog.fail)
          (if y.cs = cs then .ret (vAns E B V I' y i, s) else Prog.fail) m
        rw [mv_eq hr]
        by_cases p : y.cs = cs
        · rw [if_pos p, if_pos p]; exact sim_ret h
        · rw [if_neg p]; exact sim_fail
      | none =>
        have sp := (h.ph _ (List.mem_of_getElem? hu)).1
        refine sim_of tbLaw (fun T => vAns E B V I' (datOf cs (rowsOf k B I' (tsOf I') er cs) T) i)
          (fun T => { s with phs := s.phs.set u ⟨b', I', M, er, some (datOf cs (rowsOf k B I' (tsOf I') er cs) T)⟩ })
          (fun T => ((b', phNo I'), T) :: m) (fun f => ?_) (fun F => ?_) fun T => h.set hu (hB k B I' _ er cs T)
        · refine ((fr_map _ _ _).trans ((fr_read _ b' (phNo I', 1) _).trans (E_congr _ fun x => fr_ret _ _))).trans ?_
          refine (E_cell_T fun T => f (vAns E B V I' (datOf cs (rowsOf k B I' (tsOf I') er cs) T) i, { up κ s with
            phs := (up κ s).phs.set u ⟨b', I', M, er, some (datOf cs (rowsOf k B I' (tsOf I') er cs) T)⟩ })).trans ?_
          rw [shift_law V I' (datOf cs (rowsOf k B I' (tsOf I') er cs) fun _ _ _ => 0) fun z => κ ((b', phNo I'), z)]
          refine E_congr _ fun T => congrArg f (Prod.ext rfl ?_)
          unfold up; dsimp only
          rw [List.map_set]
          show _ = ({ s with phs := List.set _ u ⟨b', I', M, er, some (mv κ s.rd b' I' _)⟩ } : SD)
          rw [mv_eq hr]; rfl
        · refine (evR_map _ _ _).trans ((evR_read (mem_ix (h.lt hb) (shape_le sp).2) (h.unread hu rfl) _ _).trans ?_)
          exact E_congr _ fun T => evR_ret _ _
include h hb hr in
theorem job_late (hA : StAlg) (hS : StServe) (hκ : ∀ b p i s, b < n / 8 → p < 32 → s < 9 → (κ ((b, p), i, s)).length = 10) (hi : i ∈ B.H)
    {w : Job} (h1 : ∀ I M, w ≠ .psi I M) (h2 : ∀ I cs, w ≠ .test I cs) :
    Sim O n κ (serve (src0 O) E k sh (up κ s) b B V c i w) (serve (srcV datOf) E k sh s b B V c i w) m := by
  by_cases hl : w.Late
  · cases e : s.at b w.codes with
    | none => rw [serve_fail _ _ _ _ _ _ _ _ _ _ h1 h2 (.inl (by rw [at_up, e]; rfl))]; exact sim_fail
    | some x =>
      obtain ⟨⟨b', I', M, er, oy⟩, u⟩ := x
      obtain ⟨hu, rfl, eI⟩ := SD.at_some e
      cases oy with
      | none => rw [serve_fail _ _ _ _ _ _ _ _ _ _ h1 h2 (.inl (by rw [at_up, e]; rfl))]; exact sim_fail
      | some y =>
        have eI : I' = w.codes := eI
        subst eI
        obtain ⟨sp, -, p⟩ := h.ph _ (List.mem_of_getElem? hu)
        obtain ⟨p1, p2⟩ := p y rfl
        obtain ⟨B', a, ok⟩ := h.ok _ _ hr
        rw [hb] at a; cases a
        rw [serve_some _ _ _ _ _ _ _ _ _ _ (y := mv κ s.rd b' w.codes y) (by rw [at_up, e]; rfl) hl,
          serve_some _ _ _ _ _ _ _ _ _ _ (y := y) (by rw [e]; rfl) hl, mv_eq hr]
        intro f F _ hf
        have r := hS hA n O κ m B V b' y i w (h.bat B (List.mem_of_getElem? hb)) ok sp p1 hi hl p2
          (fun t ht => hκ _ _ _ _ (h.lt hb) (shape_le sp).2 ht) fun r => F ((r.1.1, s.back b' w.codes r.1.2), r.2)
        rw [evR_via] at r
        generalize ha : ans0 O B V { y with T := shiftT V w.codes y fun x => κ ((b', phNo w.codes), x) } i w = a at r
        have l : (up κ s).back b' w.codes a.2 = up κ (s.back b' w.codes a.2) := by cases a.2 <;> rfl
        refine Rat.le_trans (le_of_eq' ?_) (Rat.le_trans (hf a.1 _ m (h.back b' w.codes a.2)) (le_of_eq' ((evR_map _ _ _).trans r).symm))
        rw [← l, ← ha]
        exact (fr_map _ _ _).trans (fr_ret _ _)
  · rw [serve_fail _ _ _ _ _ _ _ _ _ _ h1 h2 (.inr hl)]; exact sim_fail

theorem sim_not {p q : Prop} {a : Decidable (¬ p)} {a' : Decidable (¬ q)} {T T'} (e : p → q) (h : q → Sim O n κ T T' m) :
    Sim O n κ (@ite _ (¬ p) a Prog.fail T) (@ite _ (¬ q) a' Prog.fail T') m := by
  by_cases z : p
  · rw [if_neg (not_not_intro z), if_neg (not_not_intro (e z))]; exact h (e z)
  · rw [if_pos z]; exact sim_fail
theorem up_bats : (up κ s).bats = s.bats := rfl
theorem up_rd : (up κ s).rd = s.rd := rfl
theorem up_kr : (up κ s).kr = s.kr := rfl
include h in
theorem at_sample (f K H xk) : Sim O n κ (deal (src0 O) E k n (up κ s) (.sample f K H xk)) (deal (srcV datOf) E k n s (.sample f K H xk)) m := by
  simp only [deal]
  refine sim_not (fun z => by rwa [up_bats, up_kr] at z) fun z => sim_coin (batchDraw f K) fun d => ?_
  exact sim_ret (s := { s with bats := s.bats ++ [⟨f, K, H, xk, d, fun _ => 0⟩] }) (h.sample xk d _ z)
include h in
theorem at_ready (b V) : Sim O n κ (deal (src0 O) E k n (up κ s) (.ready b V)) (deal (srcV datOf) E k n s (.ready b V)) m := by
  simp only [deal, up_bats]
  cases e : s.bats[b]? with
  | none => exact sim_fail
  | some B =>
    dsimp only
    refine sim_not (fun z => by rwa [up_rd] at z) fun z => sim_coin keyTab fun c f F _ hf => ?_
    obtain ⟨a, a'⟩ := h.ready (κ := κ) c e z.1 z.2
    have := hf (.vec .nil) _ m a
    rw [a'] at this
    exact Rat.le_trans (le_of_eq' ((fr_fill f b _).trans (fr_ret f _))) (Rat.le_trans this (le_of_eq' (evR_ret _ _).symm))
include h in
theorem at_job (hB : StBits) (hA : StAlg) (hS : StServe) (hκ : ∀ b p i s, b < n / 8 → p < 32 → s < 9 → (κ ((b, p), i, s)).length = 10)
    (b i w) : Sim O n κ (deal (src0 O) E k n (up κ s) (.job b i w)) (deal (srcV datOf) E k n s (.job b i w)) m := by
  simp only [deal, up_bats, up_rd, up_kr]
  split
  · next B x sh hb hr hs =>
    obtain ⟨V, c⟩ := x
    by_cases hi : i ∈ B.H
    · rw [if_pos hi, if_pos hi]
      by_cases h1 : ∃ I M, w = .psi I M
      · obtain ⟨I, M, rfl⟩ := h1; exact job_psi h hr I M
      · by_cases h2 : ∃ I cs, w = .test I cs
        · obtain ⟨I, cs, rfl⟩ := h2; exact job_test h hb hr hB I cs
        · exact job_late h hb hr hA hS hκ hi (fun I M e => h1 ⟨I, M, e⟩) fun I cs e => h2 ⟨I, cs, e⟩
    · rw [if_neg hi]; exact sim_fail
  · exact sim_fail
include h in
theorem at_all (hB : StBits) (hA : StAlg) (hS : StServe) (hκ : ∀ b p i s, b < n / 8 → p < 32 → s < 9 → (κ ((b, p), i, s)).length = 10) :
    ∀ q, Sim O n κ (deal (src0 O) E k n (up κ s) q) (deal (srcV datOf) E k n s q) m
  | .hash x => sim_up (askH x) fun _ => sim_ret h
  | .kg q => sim_coin (k.kr E s.kr q) fun r => sim_ret (s := { s with kr := r.2 }) ⟨h.bat, h.sum, h.cap, h.ok, h.ph, h.apart, h.tb⟩
  | .sample f K H xk => at_sample h f K H xk
  | .ready b V => at_ready h b V
  | .job b i w => at_job h hB hA hS hκ b i w

theorem main (hB : StBits) (hA : StAlg) (hS : StServe) (hκ : ∀ b p i s, b < n / 8 → p < 32 → s < 9 → (κ ((b, p), i, s)).length = 10)
    {α : Type} (g : α → KSt → List Bytes → Rat) (hg : ∀ a x y, 0 ≤ g a x y) (A : Prog QH AH α) : ∀ s m, Inv n s m →
    (fr (A.via (deal (src0 O) E k n) (up κ s))).E (fun r => g r.1 r.2.kr r.2.msgs) ≤
      evR O n κ (A.via (deal (srcV datOf) E k n) s) m fun r => g r.1.1 r.1.2.kr r.1.2.msgs := by
  induction A with
  | ret a => intro s m _; simp only [via, fr_ret, evR_ret]; exact Rat.le_refl
  | coin d c ih => intro s m h; simp only [via, fr_coin, evR_coin]; exact E_mono _ fun x => ih x s m h
  | ask q c ih =>
    intro s m h
    simp only [via, fr_bind, evR_bind]
    exact at_all h hB hA hS hκ q _ _ (fun _ => evR_nonneg _ fun _ => hg ..) fun a s' m' r => ih a s' m' r

theorem _root_.E2E.PW.shift : StShift := fun hB hA hS E k n A O => by
  have ms : (rowPool n).keys.mass = 1 := prodF_mass _ (fun _ => key_massK) _
  rw [← PF.E_one ms (valF _), realV, TPool.realGame, under_coin]
  refine E_mono_supp fun κ hκ => ?_
  have len : ∀ b p i s, b < n / 8 → p < 32 → s < 9 → (κ ((b, p), i, s)).length = 10 := fun b p i s hb hp hs => by
    have := prodF_at hκ ((b, p), i, s)
    have a : (i, s) ∈ (rowPool n).sx := List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩⟩
    have z : ((b, p), i, s) ∈ ((rowPool n).fix fun _ => (rowPool n).c0).ix :=
      List.mem_flatMap.2 ⟨(b, p), mem_ix hb hp, List.mem_map.2 ⟨(i, s), a, rfl⟩⟩
    rw [if_pos z] at this
    exact key10_len this
  have r0 : Inv n {} [] := ⟨nofun, rfl, Nat.zero_le _, nofun, nofun, nofun, fun _ c => absurd rfl c⟩
  have := main (O := O) (E := E) (k := k) hB hA hS len (fun o x y => (under O (finish E k x o y)).E ind)
    (fun _ _ _ => E_nonneg _ ind_nonneg) A {} [] r0
  refine Rat.le_trans (le_of_eq' ?_) (Rat.le_trans this (le_of_eq' ?_))
  · rw [valF, ← E_fr, play, fr_bind]
    exact E_congr _ fun r => fr_up _ _
  · rw [under_map, evR_via, play, evR_bind]
    exact congrArg _ (funext fun r => (evR_lift (O := O) (n := n) (κ := κ) (m := r.2) _ fun a => ind a.1).symm)

end E2E.PW.Sh
