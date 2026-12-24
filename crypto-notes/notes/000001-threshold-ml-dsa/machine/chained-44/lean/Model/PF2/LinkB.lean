import Model.PF2.LinkA
namespace E2E.PF2
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog
attribute [local instance] Semiring.natCast Ring.intCast
theorem phNo_def (I : List Nat) : phNo I = I.getLastD 0 - 1024 := rfl
attribute [local irreducible] phNo encRespProg

def B0 : HBat := ⟨0, 0, [], fun _ => 0, ⟨fun _ => 0, (fun _ => 0, fun _ => 0), fun _ _ => (fun _ => 0, fun _ => 0), fun _ => kit0, fun _ => 0⟩, fun _ => 0⟩
def batAt (l : List HBat) (b : Nat) : HBat := (l[b]?).getD B0
def keyFn (B : HBat) (lt : Ix → FP) (g : ChalIxIn) (p : Nat) (i : Id) (j : Nat) : List FP := ({ B with lt := lt } : HBat).keyAt g p i j
def ksOf (O : Bytes → Y) (H : List Id) (js : Option Nat) (κ : Id → Nat → List FP) : List (Id × List FP × List Y) :=
  match js with | some j => H.map fun i => (i, κ i j, (tab 49 (encRespPt (κ i j))).map O) | none => []
noncomputable def rows3 (_ : Env) (k : FKey) (B : HBat) (φ : LPh) : Option (List Row) :=
  φ.o.map (rowsOf k B φ.I φ.ts φ.er)
noncomputable def jsOf (E : Env) (k : FKey) (B : HBat) (φ : LPh) : Option Nat := firstChalIx (((rows3 E k B φ).getD []).map (·.2.1))
noncomputable def toP3 (O : Bytes → Y) (E : Env) (k : FKey) (l : List HBat) (φ : LPh) : P3 :=
  let B := batAt l φ.b
  ⟨φ.b, φ.I, φ.ts, rows3 E k B φ, φ.g.map fun x => ⟨x.1, jsOf E k B φ, ksOf O B.H (jsOf E k B φ) fun i j =>
    if i ∈ B.H ∧ j < 6 then keyFn B x.2.2 x.1 (phNo φ.I) i j else []⟩⟩
noncomputable def toS3 (O : Bytes → Y) (E : Env) (k : FKey) (s : StL) : S3 := (⟨s.bats, s.phs.map (toP3 O E k s.bats), s.ret⟩, s.kr, s.msgs)
def kf (φ : LPh) : Nat × Nat := (φ.b, phNo φ.I)
noncomputable def pickAt (B : HBat) (φ : LPh) (y : Option (Id × Nat)) : Option (List FP) :=
  match y, φ.g with
  | none, _ => some (tab 10 fun e => (φ.ψ e : FP))
  | some y, some x => if y.1 ∈ B.H ∧ y.2 < 6 then some (keyFn B x.2.2 x.1 (phNo φ.I) y.1 y.2) else none
  | _, none => none
noncomputable def fill (l : List HBat) (phs : List LPh) (κ : Kap) (x : Ix2) : List FP :=
  (((phs.find? fun z => decide (kf z = (x.1, x.2.1))).bind fun φ => pickAt (batAt l x.1) φ x.2.2)).getD (κ x)
noncomputable def cmp (O : Bytes → Y) (E : Env) (k : FKey) (n : Nat) (s : StL) : Dist (S3 × Kap) :=
  (pool n).keys.map fun κ => (toS3 O E k s, fill s.bats s.phs κ)
structure PhOk (len : Nat) (φ : LPh) : Prop where
  b : φ.b < len
  sh : Shape φ.I
  nd : φ.ts.Nodup
  ts : φ.ts.length = (nonces φ.I).length
  ol : (φ.o.getD []).length ≤ 6
structure InvK (n : Nat) (s : StL) : Prop where
  len : s.bats.length ≤ ((s.bats.map (·.K)).map (· / 4)).sum
  cap : ((s.bats.map (·.K)).map (· / 4)).sum ≤ n
  bat : ∀ B ∈ s.bats, B.H.Nodup ∧ 2 ≤ B.H.length
  ph : ∀ φ ∈ s.phs, PhOk s.bats.length φ
  nd : (s.phs.map kf).Nodup

variable {O : Bytes → Y} {E : Env} {k : FKey} {n : Nat}
theorem at_some {s : StL} {b : Nat} {I : List Nat} {B' : HBat} {φ : LPh} {u : Nat} (h : s.at b I = some (B', φ, u)) :
    ∃ B, s.bats[b]? = some B ∧ B' = φ.over B ∧ φ.b = b ∧ φ.I = I ∧ s.phs[u]? = some φ ∧
      (toS3 O E k s).1.at b I = some (B, toP3 O E k s.bats φ, u) := by
  unfold StL.at at h
  cases hb : s.bats[b]? with
  | none => rw [hb] at h; cases h
  | some B =>
    rw [hb, Option.bind_some] at h
    obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨x1, x2⟩ := x
    cases e
    have p := List.find?_some hx
    simp only [decide_eq_true_eq] at p
    refine ⟨B, rfl, rfl, p.1, p.2, List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some hx), ?_⟩
    show (s.bats[b]?).bind _ = _
    rw [hb, Option.bind_some]
    show Option.map _ ((s.phs.map (toP3 O E k s.bats)).zipIdx.find? _) = _
    rw [List.zipIdx_map, List.find?_map]
    have : ((fun x : P3 × Nat => decide (x.1.b = b ∧ x.1.I = I)) ∘ Prod.map (toP3 O E k s.bats) id) =
      fun x : LPh × Nat => decide (x.1.b = b ∧ x.1.I = I) := rfl
    rw [this, hx]; rfl
theorem over_z (φ : LPh) (B : HBat) (a : Nat) (y : Sig.NP Int) : (φ.over B).z k a y = B.z k a y := rfl
theorem row_congr (B B' : HBat) (a t : Nat) (y : Sig.NP Int) (hn : B.d.nonce = B'.d.nonce) (ht : B.d.nonceKit = B'.d.nonceKit) :
    B.v k a t y = B'.v k a t y ∧ B.bit k a t y = B'.bit k a t y := by
  unfold HBat.bit HBat.v; rw [hn, ht]; exact ⟨rfl, rfl⟩
attribute [local irreducible] HBat.v HBat.bit HBat.z in
theorem rows_eq (φ : LPh) (B B₀ : HBat) (hx : B.d.x = B₀.d.x) (ht : setKit B.d.nonceKit φ.ts φ.er = setKit B₀.d.nonceKit φ.ts φ.er)
    (hz : ∀ a y, (φ.over B).z k a y = B₀.z k a y) :
    φ.hph.rows.map (fun x => (((φ.over B).v k x.1 x.2.1 x.2.2, (φ.over B).bit k x.1 x.2.1 x.2.2, (φ.over B).z k x.1 x.2.2) : Row))
      = (rows3 E k B₀ φ).getD [] := by
  unfold rows3 HPh.rows LPh.hph
  cases φ.o with
  | none => simp [withKits]
  | some ys =>
    simp only [Option.getD_some, Option.map_some, rowsOf]
    refine List.map_congr_left fun x _ => ?_
    have e2 : (φ.over B).d.nonce = B₀.d.nonce := by funext a m; show rowL.nonce B.d.x _ _ = rowL.nonce B₀.d.x _ _; rw [hx]
    have q := row_congr (k := k) (φ.over B) { B₀ with d := { B₀.d with nonceKit := setKit B₀.d.nonceKit φ.ts φ.er } } x.1 x.2.1 x.2.2 e2 ht
    exact Prod.ext q.1 (Prod.ext q.2 (hz ..))
theorem st_over {φ : LPh} {x : ChalIxIn × (Nat → Nat) × (Ix → FP)} (hg : φ.g = some x) (B : HBat) (l : Lab) (a c : Id) {m : Nat}
    (hm : m % 262144 / 8192 = phNo φ.I) : (φ.over B).st l a c m = rdS x.2.2 (.inl ()) l a c m := by
  unfold HBat.st rdS
  split
  · show (match φ.g with | some y => if inPh _ _ then y.2.2 _ else _ | none => _) = _
    rw [hg]; exact if_pos hm
  · rfl
theorem xi_over {φ : LPh} {x : ChalIxIn × (Nat → Nat) × (Ix → FP)} (hg : φ.g = some x) (hp : phNo φ.I < 32) (B : HBat) (i : Id) {e : Nat}
    (he : e < 60) : (φ.over B).xi (phNo φ.I) i e = ({ B with lt := x.2.2 } : HBat).xi (phNo φ.I) i e := by
  unfold HBat.xi keyAmong
  refine MM.lsum_congr fun j _ => ?_
  rw [st_over hg B _ _ _ (by omega), st_over hg B _ _ _ (by omega)]; rfl
theorem key_over {φ : LPh} {x : ChalIxIn × (Nat → Nat) × (Ix → FP)} (hg : φ.g = some x) (hp : phNo φ.I < 32) (B : HBat) (i : Id) {j : Nat}
    (hj : j < 6) : (φ.over B).keyAt x.1 (phNo φ.I) i j = keyFn B x.2.2 x.1 (phNo φ.I) i j := by
  unfold keyFn HBat.keyAt tab
  exact List.map_congr_left fun e he => by rw [xi_over hg hp B i (by have := List.mem_range.1 he; omega)]
theorem pad_over {φ : LPh} {x : ChalIxIn × (Nat → Nat) × (Ix → FP)} (hg : φ.g = some x) (hp : phNo φ.I < 32) (B : HBat) (i : Id) {e : Nat}
    (he : e < 7680) : padAt (φ.over B).st .late B.H i (8192 * phNo φ.I + e) =
      padAt ({ B with lt := x.2.2 } : HBat).st .late B.H i (8192 * phNo φ.I + e) := by
  unfold padAt
  congr 1; funext a c; exact st_over hg B _ _ _ (by omega)
theorem first_lt {bs : List FP} {j : Nat} (h : firstChalIx bs = some j) : j < 6 := List.mem_range.1 (List.mem_of_find?_eq_some h)
theorem rows_len {len : Nat} {φ : LPh} (h : PhOk len φ) (B : HBat) : ((rows3 E k B φ).getD []).length ≤ 6 := by
  have := h.ol
  unfold rows3
  cases e : φ.o with
  | none => exact Nat.zero_le _
  | some ys => rw [e] at this; simp only [Option.map_some, Option.getD_some, rowsOf, List.length_map, wt_len]; exact this
theorem at_ks (g : ChalIxIn) (H : List Id) (j : Nat) (κ : Id → Nat → List FP) {i : Id} (h : i ∈ H) :
    (Gt.mk g (some j) (ksOf O H (some j) κ)).at i = (κ i j, (tab 49 (encRespPt (κ i j))).map O) := by
  unfold Gt.at ksOf
  simp only [List.find?_map]
  have : H.find? ((fun x : Id × List FP × List Y => decide (x.1 = i)) ∘ fun i => (i, κ i j, (tab 49 (encRespPt (κ i j))).map O)) = some i := by
    induction H with
    | nil => cases h
    | cons a H ih =>
      by_cases c : a = i
      · simp [c]
      · rw [List.find?_cons_of_neg (by simpa using c)]; exact ih ((List.mem_cons.1 h).resolve_left fun z => c z.symm)
  rw [this]; rfl
theorem batAt_eq {l : List HBat} {b : Nat} {B : HBat} (h : l[b]? = some B) : batAt l b = B := by unfold batAt; rw [h]; rfl
theorem batAt_append {l : List HBat} {b : Nat} (h : b < l.length) (B : HBat) : batAt (l ++ [B]) b = batAt l b := by
  unfold batAt; rw [List.getElem?_append_left h]
theorem fill_at {s : StL} (hI : InvK n s) {φ : LPh} (h : φ ∈ s.phs) (κ : Kap) (y : Option (Id × Nat)) :
    fill s.bats s.phs κ (φ.b, phNo φ.I, y) = (pickAt (batAt s.bats φ.b) φ y).getD (κ (φ.b, phNo φ.I, y)) := by
  unfold fill
  rw [show (fun z => decide (kf z = ((φ.b, phNo φ.I, y).1, (φ.b, phNo φ.I, y).2.1))) = fun z => decide (kf z = kf φ) from rfl,
    find_key kf hI.nd h]; rfl
theorem lt_n {s : StL} (hI : InvK n s) {b : Nat} (h : b < s.bats.length) : b < n := by have := hI.len; have := hI.cap; omega
theorem new_key {s : StL} (hI : InvK n s) {K b : Nat} {I ts : List Nat}
    (h : PsiOk K b I ts (s.phs.map fun φ => (φ.b, φ.I, φ.ts)) s.ret) : ∀ φ ∈ s.phs, kf φ ≠ (b, phNo I) := by
  intro φ hφ e
  have e1 : φ.b = b := congrArg Prod.fst e
  have e2 : phNo φ.I = phNo I := congrArg Prod.snd e
  have a := h.1; have c := (hI.ph φ hφ).sh
  have d := (h.2.2.2.2.2.2.1 _ (List.mem_map_of_mem hφ) e1).1
  have m : ∀ {J : List Nat}, 2 ≤ J.length → J.getLastD 0 ∈ J := fun {J} hJ => by
    cases J with
    | nil => cases hJ
    | cons x J => rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp)]; exact List.getLast_mem _
  have e3 : I.getLastD 0 = φ.I.getLastD 0 := by have := a.2.2.2.1; have := c.2.2.2.1; rw [phNo_def, phNo_def] at e2; omega
  exact d _ (m a.2.1) (e3 ▸ m c.2.1)

theorem invK_keep (s : StL) (q : Q2) (hI : InvK n s) : Only O (fun r => InvK n r.2) (funL E k n s q) := by
  cases q with
  | hash x => exact only_map _ fun _ => hI
  | kg q => exact fun _ _ => ⟨hI.len, hI.cap, hI.bat, hI.ph, hI.nd⟩
  | sample f K H xk =>
    simp only [funL]; split
    · exact only_fail
    · next c =>
      have c := Classical.not_not.1 c
      have hK : 1 ≤ K / 4 := by have := c.2.2.1; omega
      refine fun d _ => ⟨?_, ?_, fun B hB => ?_, fun φ hφ => ?_, hI.nd⟩
      · have := hI.len; simp only [List.map_append, List.sum_append, List.length_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, List.length_cons, List.length_nil] at this ⊢; omega
      · have := c.2.2.2.2.2.2; simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
      · rcases List.mem_append.1 hB with hB | hB
        · exact hI.bat B hB
        · rw [List.mem_singleton.1 hB]; exact ⟨c.2.2.2.2.1, c.2.2.2.2.2.1⟩
      · have := hI.ph φ hφ
        exact ⟨by have := this.b; simp only [List.length_append]; omega, this.sh, this.nd, this.ts, this.ol⟩
  | psi b I M kn ts =>
    simp only [funL]; split
    rotate_left
    · exact only_fail
    · next B sh hB _ =>
      split
      · exact only_fail
      · next c =>
        have c := Classical.not_not.1 c
        refine fun x _ er her => only_bind _ fun μ => only_bind' (only_pick _ _ _ _ _) fun o ho => InvK.mk hI.len hI.cap hI.bat (fun φ hφ => ?_) ?_
        · rcases List.mem_append.1 hφ with hφ | hφ
          · exact hI.ph φ hφ
          · rw [List.mem_singleton.1 hφ]
            have l1 := o_len o; have l3 := nonces_le3 c.1
            simp only [List.length_zipIdx, List.length_map] at ho
            exact ⟨(List.getElem?_eq_some_iff.1 hB).1, c.1, c.2.2.2.2.1, c.2.2.2.1, Nat.le_trans l1 (by omega)⟩
        · show ((s.phs ++ [_]).map kf).Nodup
          rw [List.map_append, List.nodup_append]
          refine ⟨hI.nd, by simp, fun a ha b' hb' => ?_⟩
          obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 ha
          rw [List.mem_singleton.1 hb']; exact new_key hI c φ hφ
  | test b I =>
    simp only [funL]; split
    · split
      · exact only_fail
      · exact hI
    · exact only_fail
  | chalIx b I g =>
    simp only [funL]; split
    · next B φ u h =>
      obtain ⟨B₀, -, -, -, -, hu, -⟩ := at_some (O := O) (E := E) (k := k) h
      split
      · exact only_fail
      · refine fun al _ lt _ => ⟨hI.len, hI.cap, hI.bat, fun ψ hψ => ?_, ?_⟩
        · rcases List.mem_or_eq_of_mem_set hψ with hψ | rfl
          · exact hI.ph ψ hψ
          · have := hI.ph φ (List.mem_of_getElem? hu); exact ⟨this.b, this.sh, this.nd, this.ts, this.ol⟩
        · show ((s.phs.set u _).map kf).Nodup
          obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 hu
          rw [List.map_set, show kf { φ with g := some (g, al, lt) } = (s.phs.map kf)[u]'(by simpa using hl) by simp [e, kf],
            List.set_getElem_self]
          exact hI.nd
    · exact only_fail
  | encResp b I i j =>
    simp only [funL]; split
    · split
      · split
        · exact only_fail
        · exact only_map _ fun _ => hI
      · exact only_fail
    · exact only_fail
  | key b I i j x =>
    simp only [funL]; split
    · split
      · split
        · exact only_fail
        · split
          · exact ⟨hI.len, hI.cap, hI.bat, hI.ph, hI.nd⟩
          · exact hI
      · exact only_fail
    · exact only_fail

end E2E.PF2
