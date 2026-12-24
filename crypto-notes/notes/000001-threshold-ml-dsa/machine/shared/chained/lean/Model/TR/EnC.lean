import Model.TR.SimR
import Model.PG.C
namespace E2E.TR.En
set_option linter.unusedSectionVars false
open MM Fields Classical Skel Skel.Prog E2E E2E.RO E2E.PG
attribute [local irreducible] unifT
variable {K : Kem1} [Tb K] {α β : Type}

def hcL : BQ K → Nat | .hash _ => 1 | _ => 0
abbrev NHL (P : α → Prop) (T : BP K α) : Prop := BI hcL P T 0
abbrev ttL : α → Prop := fun _ => True
theorem NHL.bind {P : α → Prop} {P' : β → Prop} {T : BP K α} {f : α → BP K β} (h : NHL P T) (hf : ∀ x, P x → NHL P' (f x)) :
    NHL P' (T.bind f) := BI.bind h hf
theorem NHL.bind' {P' : β → Prop} {T : BP K α} {f : α → BP K β} (h : NHL ttL T) (hf : ∀ x, NHL P' (f x)) : NHL P' (T.bind f) :=
  h.bind fun x _ => hf x
theorem NHL.map {P' : β → Prop} {T : BP K α} {f : α → β} (h : NHL ttL T) (hf : ∀ x, P' (f x)) : NHL P' (T.map f) := h.bind' hf
theorem nhL_each {f : α → BP K β} (h : ∀ a, NHL ttL (f a)) : ∀ l, NHL ttL (each f l)
  | [] => trivial
  | a :: l => (h a).bind' fun _ => (nhL_each h l).map fun _ => trivial
section
variable {q : BQ K} (hq : hcL q = 0)
include hq
theorem nhL_getBig : NHL ttL (getBig q) := ⟨Nat.le_of_eq hq, fun a => by cases a <;> first | trivial | exact bi_fail _⟩
theorem nhL_getH : NHL ttL (getH q) := ⟨Nat.le_of_eq hq, fun a => by cases a <;> first | trivial | exact bi_fail _⟩
theorem nhL_getBit : NHL ttL (getBit q) := ⟨Nat.le_of_eq hq, fun a => by cases a <;> first | trivial | exact bi_fail _⟩
theorem nhL_getCt : NHL ttL (getCt q) := ⟨Nat.le_of_eq hq, fun a => by cases a <;> first | trivial | exact bi_fail _⟩
theorem nhL_getBytes : NHL ttL (getBytes q) := ⟨Nat.le_of_eq hq, fun a => by cases a <;> first | trivial | exact bi_fail _⟩
end
theorem nhL_getEk (p : Party) : NHL ttL (getEk (K := K) p) := ⟨Nat.le_refl _, fun a => by cases a <;> first | trivial | exact bi_fail _⟩
theorem nhL_hashP (c : PCall) : NHL ttL (hashP (K := K) c) := (nhL_getBig rfl).map fun _ => trivial
theorem nhL_checks (pk i th nm snd e tags) : NHL ttL (checks (K := K) pk i th nm snd e tags) :=
  (nhL_each (fun _ => nhL_getBit rfl) _).map fun _ => trivial
theorem nhL_runChecks (R) (P : RProc K) (r x) : NHL ttL (runChecks R P r x) := by
  unfold runChecks; split
  · exact bi_ite (fun _ => nhL_checks ..) fun _ => trivial
  · trivial
theorem nhL_note (y : Y) : NHL ttL (note (K := K) y) := ⟨Nat.le_refl _, fun _ => trivial⟩
theorem nhL_keysUp (U cap) (s : RWorld K) (P ns cts rc) : NHL ttL (keysUp U cap s P ns cts rc) :=
  (nhL_each nhL_note _).bind' fun _ => (nhL_getBig rfl).bind' fun _ => bi_ite (fun _ => trivial) fun _ => (nhL_hashP _).bind' fun _ =>
    bi_ite (fun _ => bi_fail _) fun _ => (nhL_hashP _).bind' fun _ => (nhL_hashP _).bind' fun _ =>
      (nhL_each (fun _ => (nhL_getH rfl).bind' fun _ => (nhL_getH rfl).map fun _ => trivial) _).bind' fun _ =>
        (nhL_each (fun _ => (nhL_getH rfl).map fun _ => trivial) _).map fun _ => trivial
theorem nhL_binds (U) (P : RProc K) (rid th rk) : NHL ttL (binds U P rid th rk) :=
  (nhL_each (fun _ => nhL_getH rfl) _).bind' fun _ => (nhL_each (fun _ => (nhL_getBig rfl).map fun _ => trivial) _).bind' fun _ =>
    (nhL_each (fun _ => (nhL_getBig rfl).map fun _ => trivial) _).map fun _ => trivial
theorem nhL_hashes (P : RProc K) (y w G) : NHL ttL (tagHashes P y w G) :=
  nhL_each (fun _ => (nhL_getH rfl).bind' fun _ => (nhL_getBig rfl).map fun _ => trivial) _
theorem nhL_newSeed (P : RProc K) (th r) : NHL ttL (newSeed P th r) :=
  bi_ite (fun _ => (nhL_getH rfl).map fun _ => trivial) fun _ => trivial
theorem nhL_innerWord (R) (P : RProc K) (rid r w) : NHL ttL (innerWord R P rid r w) := by
  cases w <;> first | trivial | exact bi_ite (fun _ => (nhL_getBig rfl).map fun _ => trivial) fun _ => trivial
theorem nhL_radmits (s : RWorld K) (P : RProc K) (k nm m) : NHL ttL (radmits s P k nm m) :=
  bi_ite (fun _ => (nhL_hashP _).map fun _ => trivial) fun _ => trivial
theorem liftB_budL {T : Prog Bytes Y α} {n : Nat} (h : Budget (fun _ => 1) T n) : BI hcL ttL (liftB (K := K) T) n := by
  induction T generalizing n with
  | ret x => trivial
  | ask x k ih => exact ⟨h.1, fun a => by cases a <;> first | exact ih _ (h.2 _) | exact fun b => b.elim⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)

theorem askAllL_bud (l : List Bytes) : Budget (fun _ => 1) (askAll l) l.length := by
  induction l with
  | nil => trivial
  | cons x l ih => exact ((askH_bud _).bind fun _ => bud_map ih _).mono (by simp only [List.length_cons]; omega)
theorem ptsL_len (A : Mat) (μ : Y) (w) : (pickPts A μ w).length ≤ 32 := by
  unfold pickPts best32; rw [List.length_map]; exact List.length_take_le _ _
theorem seedL_bud (E : Env) (A : Mat) (μ : Y) (ψ : List FP) (l : List ((Nat → Fq) × Nat)) :
    Budget (fun _ => 1) (pickSeed E A μ ψ l) (33 * l.length) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    exact ((askH_bud _).bind fun _ => ((askAllL_bud _).mono (ptsL_len A μ _)).bind fun _ => bud_map ih _).mono (by simp only [List.length_cons]; omega)
theorem picksL_bud (E : Env) (A : Mat) (R cs wh μ ψ) {I : List Nat} (h : I.length ≤ 5) :
    Budget (fun _ => 1) (picksOf E A R cs wh μ ψ I) 132 :=
  (bud_map (seedL_bud E A μ ψ _) _).mono (by simp only [nonces, List.length_zipIdx, List.length_map, List.length_dropLast]; omega)
def PIL (P : RProc K) : Prop := P.hd.S.length ≤ 128 ∧ ∀ φ ∈ P.phases, φ.I.length ≤ 5
def WIL (l : List (RProc K)) : Prop := ∀ P ∈ l, PIL P
theorem WIL.set {l : List (RProc K)} (h : WIL l) (i : Nat) {P : RProc K} (hP : PIL P) : WIL (l.set i P) := fun Q hQ => by
  rcases List.mem_or_eq_of_mem_set hQ with a | a
  · exact h Q a
  · exact a ▸ hP
theorem WIL.get {l : List (RProc K)} (h : WIL l) {i : Nat} {P : RProc K} (e : l[i]? = some P) : PIL P := h P (List.mem_of_getElem? e)
theorem PIL.set {P : RProc K} (h : PIL P) (t : Nat) {ψ : RPhase} (hψ : ψ.I.length ≤ 5) :
    PIL { P with phases := P.phases.set t ψ } := ⟨h.1, fun χ hχ => by
  rcases List.mem_or_eq_of_mem_set hχ with a | a
  · exact h.2 χ a
  · exact a ▸ hψ⟩
theorem WIL.snoc {l : List (RProc K)} (h : WIL l) {P : RProc K} (hP : PIL P) : WIL (l ++ [P]) := fun Q hQ => by
  rcases List.mem_append.1 hQ with a | a
  · exact h Q a
  · rw [List.mem_singleton.1 a]; exact hP
theorem len_le (l : List (Fin 128)) (h : l.Pairwise (· < ·)) (k : Nat) (hk : ∀ x ∈ l, k ≤ x.val) (h1 : k ≤ 128) :
    l.length + k ≤ 128 := by
  induction l generalizing k with
  | nil => simpa using h1
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    have := ih h.2 (a.val + 1) (fun x hx => h.1 x hx) a.isLt
    have := hk a (List.mem_cons_self ..)
    simp only [List.length_cons]; omega
theorem W_le (hd : Head) : hd.W.length ≤ hd.S.length := by
  unfold Head.W; split
  · exact List.length_take_le' _ _
  · exact Nat.le_refl _
theorem places_le (U : Setup) {hd : Head} (h : hd.S.length ≤ 128) : (U.par hd).places.length ≤ 256 := by
  have : (U.com hd.newDesc).parties.length ≤ 128 := Nat.le_trans (List.length_filter_le ..) (by simp)
  have := W_le hd
  simp only [Par.places, Setup.par, List.length_append, List.length_map]
  split <;> simp only [List.length_map, List.length_drop] <;> omega
theorem places_batch (U : Setup) {hd : Head} (k : hd.kind = .batch) : (U.par hd).places.length = hd.S.length := by
  have := W_le hd
  simp only [Par.places, Setup.par, List.length_append, List.length_map, k, reduceCtorEq, if_false, List.length_drop]; omega
theorem hon_le (U : Setup) {hd : Head} (h : hd.S.length ≤ 128) : ((U.par hd).hon (U.par hd).S).length ≤ 128 :=
  Nat.le_trans (List.length_filter_le ..) (by simpa [Setup.par] using Nat.le_trans (W_le hd) h)
theorem nhL_rhello (U) {s : RWorld K} (hs : WIL s.procs) (p hd name per seed) (h : hd.S.length ≤ 128) :
    NHL (fun r => WIL r.2.procs) (rhello U s p hd name per seed) :=
  (nhL_getEk _).bind' fun _ => (nhL_getH rfl).bind' fun _ => (nhL_getH rfl).bind' fun _ => (nhL_getH rfl).bind' fun _ =>
    (nhL_each (fun _ => NHL.map (bi_ite (fun _ => by
      split
      · exact nhL_getCt rfl
      · exact bi_fail _) fun _ => nhL_getCt rfl) fun _ => trivial) _).bind' fun _ =>
    (nhL_getBig rfl).map fun _ => hs.snoc ⟨h, fun _ h => nomatch h⟩
theorem nhL_task (U : Setup) (cap : Caps) (E : Env) (np : Nat) (named) {s : RWorld K} (hs : WIL s.procs) (p hd name per seed) :
    NHL (fun r => WIL r.2.procs) (rstep U cap E np named s (.task p hd name per seed)) :=
  bi_ite (fun _ => hs) fun c => by
    have h : hd.S.length ≤ 128 := len_le hd.S (Classical.not_not.1 c).2.2.1.1 0 (fun _ _ => Nat.zero_le _) (Nat.zero_le _)
    refine bi_ite (fun _ => bi_fail _) fun _ => bi_ite (fun _ => nhL_rhello U hs _ _ _ _ _ h) fun _ => ?_
    split
    · exact nhL_rhello U (by exact hs) _ _ _ _ _ h
    · exact hs

def ccL (a b : Nat) : Cmd → Nat | .hash _ => a | _ => b
def cq (a b : Nat) : SQ K → Nat | .idl _ c => ccL a b c | _ => 0
structure MBL (a b : Nat) (P : α → Prop) (T : M K α) (n : Nat) : Prop where
  out : ∀ x, BI (cq a b) (fun r => P r.1) (T x) n
variable {a b : Nat}
theorem MBL.ret {P : α → Prop} {v : α} {n : Nat} (h : P v) : MBL (K := K) a b P (.ret v) n := ⟨fun _ => h⟩
theorem MBL.fail {P : α → Prop} {n : Nat} : MBL (K := K) a b P .fail n := ⟨fun _ => bi_fail _⟩
theorem MBL.mono {P : α → Prop} {T : M K α} {n m : Nat} (h : MBL a b P T n) (e : n ≤ m) : MBL a b P T m := ⟨fun x => (h.out x).mono e⟩
theorem MBL.bind {P : α → Prop} {P' : β → Prop} {T : M K α} {f : α → M K β} {n m : Nat} (h : MBL a b P T n)
    (hf : ∀ v, P v → MBL a b P' (f v) m) : MBL a b P' (T.bind f) (n + m) := ⟨fun x => BI.bind (h.out x) fun r hr => (hf r.1 hr).out r.2⟩
theorem MBL.then {P' : β → Prop} {T : M K α} {f : α → M K β} {m : Nat} (h : MBL a b ttL T 0) (hf : ∀ v, MBL a b P' (f v) m) :
    MBL a b P' (T.bind f) m := (h.bind fun v _ => hf v).mono (by omega)
theorem MBL.ite {P : α → Prop} {p : Prop} [Decidable p] {T T' : M K α} {n : Nat} (h : p → MBL a b P T n) (h' : ¬ p → MBL a b P T' n) :
    MBL a b P (if p then T else T') n := by
  split
  · exact h ‹_›
  · exact h' ‹_›
theorem MBL.get {P : α → Prop} {k : ISt K → M K α} {n : Nat} (h : ∀ s, MBL a b P (k s) n) : MBL a b P (.get k) n :=
  ⟨fun x => (h x.1).out x⟩
theorem MBL.last {P : α → Prop} {P' : β → Prop} {T : M K α} {f : α → M K β} {n : Nat} (h : MBL a b P T n)
    (hf : ∀ v, P v → MBL a b P' (f v) 0) : MBL a b P' (T.bind f) n := h.bind hf
theorem MBL.seq {P : α → Prop} {P' : β → Prop} {T : M K α} {f : α → M K β} {n k : Nat} (m : Nat) (h : MBL a b P T n)
    (e : n + m ≤ k) (hf : ∀ v, P v → MBL a b P' (f v) m) : MBL a b P' (T.bind f) k := (h.bind hf).mono e
theorem mb_gam (k : GK K) : MBL a b ttL (gam k) 0 := ⟨fun _ => ⟨Nat.le_refl _, fun r => by cases r <;> first | trivial | exact bi_fail _⟩⟩
theorem mb_free (k : GK K) : MBL a b ttL (free k) 0 := ⟨fun _ => ⟨Nat.le_refl _, fun _ => trivial⟩⟩
theorem mb_learn (k : GK K) (v : Big) : MBL a b ttL (learn k v) 0 := ⟨fun _ => ⟨Nat.le_refl _, fun _ => trivial⟩⟩
theorem mb_look (k : GK K) : MBL a b ttL (look' k) 0 := .ite (fun _ => mb_gam k) fun _ => (mb_free k).then fun _ => mb_gam k
theorem mb_idlP {pl} {q : Cmd} {n : Nat} (hq : ccL a b q = n) : MBL (K := K) a b ttL (idlP pl q) n := ⟨fun _ =>
  ⟨Nat.le_of_eq hq, fun r => by cases r <;> first | trivial | exact bi_fail _⟩⟩
theorem mb_idl {q : Cmd} {n : Nat} (hq : ccL a b q = n) : MBL (K := K) a b ttL (idl q) n := (mb_idlP hq).last fun _ _ => .ret trivial
theorem mb_idlMsg {pl} {q : Cmd} (hq : ccL a b q = b) : MBL (K := K) a b ttL (idlMsg pl q) b :=
  (mb_idlP hq).last fun v _ => by split; exact .ret trivial; exact .fail
theorem mb_eachM {f : α → M K β} {n : Nat} (h : ∀ v, MBL a b ttL (f v) n) : ∀ l : List α, MBL a b ttL (eachM f l) (n * l.length)
  | [] => .ret trivial
  | v :: l => ((h v).bind fun _ _ => (mb_eachM h l).last fun _ _ => .ret trivial).mono (by
      rw [List.length_cons, Nat.mul_succ]; omega)
theorem mb_each0 {f : α → M K β} (h : ∀ v, MBL a b ttL (f v) 0) (l : List α) : MBL a b ttL (eachM f l) 0 :=
  (mb_eachM h l).mono (by simp)
theorem locImpl_bud (cd nk cm sh) (x : SB K) (q : BQ K) : BI (cq a b) ttL (locImpl cd nk cm sh x q) (a * hcL q) := by
  have same : ∀ n, BI (cq a b) ttL (.coin (kst K cd nk cm x q) .ret : Prog (SQ K) (SA K) (BA K × SB K)) n := fun _ _ _ => trivial
  have g : ∀ (k : GK K) (f : Big → BA K) n, BI (cq a b) ttL (((gam k).bind fun z => .ret (f z)) x) n := fun k f n =>
    (((mb_gam k).last (P' := ttL) fun _ _ => .ret trivial).out x).mono (Nat.zero_le _)
  have g' : ∀ (k : GK K) (f : Big → BA K) n, BI (cq a b) ttL (((look' k).bind fun z => .ret (f z)) x) n := fun k f n =>
    (((mb_look k).last (P' := ttL) fun _ _ => .ret trivial).out x).mono (Nat.zero_le _)
  unfold locImpl
  split
  · exact (((mb_idl (n := a) rfl).last (P' := ttL) fun v _ => by split; exact .ret trivial; exact .fail).out x).mono (by simp [hcL])
  · exact bi_ite (fun _ => g' ..) fun _ => same _
  · exact bi_ite (fun _ => g' ..) fun _ => same _
  · exact bi_ite (fun _ => same _) fun _ => bi_ite (fun _ => g ..) fun _ => trivial
  · exact same _
theorem mb_loc {cd nk cm} {σ : Sh K} {P : α → Prop} {T : BP K α} {n : Nat} (h : BI hcL P T n) :
    MBL a b P (loc cd nk cm σ T) (a * n) := by
  induction T generalizing n with
  | ret v => exact ⟨fun _ => h⟩
  | coin d k ih => exact ⟨fun x c hc => (ih c (h c hc)).out x⟩
  | ask q k ih =>
    refine ⟨fun x => ?_⟩
    have h1 := h.1
    refine (BI.bind (locImpl_bud cd nk cm σ.shown x q) fun r _ => (ih r.1 (h.2 r.1)).out r.2).mono ?_
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left a (by omega)
theorem mb_loc0 {cd nk cm} {σ : Sh K} {P : α → Prop} {T : BP K α} (h : NHL P T) : MBL a b P (loc cd nk cm σ T) 0 := mb_loc h

end E2E.TR.En
