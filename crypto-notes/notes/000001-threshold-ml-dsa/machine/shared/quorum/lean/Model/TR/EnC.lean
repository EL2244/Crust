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
theorem nhL_runHash (k rid a b) : NHL ttL (runHash (K := K) k rid a b) := (nhL_getH rfl).bind' fun _ => nhL_getBig rfl
theorem nhL_agrees (k st) : NHL ttL (agrees (K := K) k st) := by
  unfold agrees; split
  · exact (nhL_getH rfl).bind' fun _ => (nhL_getBig rfl).map fun _ => trivial
  · exact nhL_getBit rfl
  · exact (nhL_runHash ..).map fun _ => trivial
  · exact (nhL_getBig rfl).map fun _ => trivial
theorem nhL_hear (b : ISt K) (U s p name y) : NHL ttL (rhearBy (agreesS b) U s p name y) := by
  have ag : ∀ k st, NHL ttL (agreesS b k st) := fun k st => by
    unfold agreesS; split
    · exact bi_ite (fun _ => nhL_agrees ..) fun _ => trivial
    · exact nhL_agrees ..
  have nt : ∀ pk cx me who G, NHL ttL (notes (K := K) pk cx me who G) := fun _ _ _ _ _ =>
    nhL_each (fun _ => (nhL_getBig rfl).map fun _ => trivial) _
  have vo : ∀ pk f cx me i G sl, NHL ttL (vouched (K := K) pk f cx me i G sl) := fun _ _ _ _ _ _ _ =>
    (nhL_each (fun _ => nhL_getBit rfl) _).map fun _ => trivial
  have pr : ∀ k st, NHL ttL (printed (K := K) k st) := fun _ _ => (nhL_runHash ..).map fun _ => trivial
  have tk : ∀ k st t, NHL ttL (ticketed (K := K) k st t) := fun _ _ _ => by
    unfold ticketed; split
    · exact nhL_getBit rfl
    · trivial
  unfold rhearBy; split
  · refine bi_ite (fun _ => ?_) fun _ => trivial
    cases y with
    | row =>
      exact (nhL_each (fun _ => (nhL_runHash ..).map fun _ => trivial) _).bind' fun _ => (nhL_hashP _).bind' fun _ =>
        (nhL_hashP _).bind' fun _ => (nt ..).map fun _ => trivial
    | accuse =>
      exact bi_ite (fun _ => trivial) fun _ => (tk ..).bind' fun _ => bi_ite (fun _ => trivial) fun _ => (ag ..).bind' fun _ =>
        bi_ite (fun _ => trivial) fun _ => (pr ..).bind' fun _ => bi_ite (fun _ => trivial) fun _ => (nhL_hashP _).bind' fun _ =>
          (nhL_hashP _).bind' fun _ => (nt ..).map fun _ => trivial
    | witness =>
      exact bi_ite (fun _ => trivial) fun _ => (nhL_hashP _).bind' fun _ => (nhL_getBit rfl).bind' fun _ =>
        bi_ite (fun _ => trivial) fun _ => (nt ..).map fun _ => trivial
    | «show» =>
      exact bi_ite (fun _ => trivial) fun _ => (nhL_hashP _).bind' fun _ => (nhL_hashP _).bind' fun _ => (vo ..).bind' fun _ =>
        bi_ite (fun _ => trivial) fun _ => (pr ..).bind' fun _ => bi_ite (fun _ => trivial) fun _ => (ag ..).bind' fun _ =>
          bi_ite (fun _ => trivial) fun _ => ⟨Nat.le_refl _, fun a => by cases a <;> trivial⟩
    | held =>
      exact bi_ite (fun _ => trivial) fun _ => (nhL_hashP _).bind' fun _ => (vo ..).map fun _ => trivial
  · trivial
theorem liftB_biL {P : α → Prop} {T : Prog Bytes Y α} {n : Nat} (h : BI (fun _ => 1) P T n) : BI hcL P (liftB (K := K) T) n := by
  induction T generalizing n with
  | ret x => exact h
  | ask x k ih => exact ⟨h.1, fun a => by cases a <;> first | exact ih _ (h.2 _) | exact fun b => b.elim⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem mapML_len : ∀ {o : List (Option (α × α))} {l}, o.mapM id = some l → (flatP l).length = 2 * o.length
  | [], _, h => by cases h; rfl
  | none :: _, _, h => by simp at h
  | some a :: o, l, h => by
    rw [List.mapM_cons] at h
    cases q : o.mapM id with
    | none => rw [q] at h; cases h
    | some r =>
      rw [q] at h; cases h
      have := mapML_len q
      show (a.1 :: a.2 :: flatP r).length = _
      simp only [List.length_cons]; omega
theorem picksL_bi (E : Env) (A : Mat) (R cs wh μ ψ) {I : List Nat} (h : I.length ≤ 5) :
    BI (fun _ => 1) (fun o => ∀ L, o = some L → L.length ≤ 8) (picksOf E A R cs wh μ ψ I) 132 := by
  have e : (((nonces I).map (wFull A R cs wh)).zipIdx).length ≤ 4 := by
    simp only [nonces, List.length_zipIdx, List.length_map, List.length_dropLast]; omega
  refine ((pickSeed_bi E A μ ψ _).map _ fun o ho L q => ?_).mono (by omega)
  obtain ⟨l, u, rfl⟩ := Option.map_eq_some_iff.1 q
  rw [mapML_len u]; omega
def PIL (P : RProc K) : Prop := P.hd.S.length ≤ 128 ∧ ∀ φ ∈ P.phases, φ.I.length ≤ 5 ∧ φ.picks.length ≤ 8
def WIL (l : List (RProc K)) : Prop := ∀ P ∈ l, PIL P
theorem WIL.set {l : List (RProc K)} (h : WIL l) (i : Nat) {P : RProc K} (hP : PIL P) : WIL (l.set i P) := fun Q hQ => by
  rcases List.mem_or_eq_of_mem_set hQ with a | a
  · exact h Q a
  · exact a ▸ hP
theorem WIL.get {l : List (RProc K)} (h : WIL l) {i : Nat} {P : RProc K} (e : l[i]? = some P) : PIL P := h P (List.mem_of_getElem? e)
theorem PIL.set {P : RProc K} (h : PIL P) (t : Nat) {ψ : RPhase} (hψ : ψ.I.length ≤ 5 ∧ ψ.picks.length ≤ 8) :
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
theorem S_le (U : Setup) {hd : Head} (h : hd.S.length ≤ 128) {l : List Id} (e : l.Sublist (U.par hd).S) : l.length ≤ 256 :=
  Nat.le_trans (e.trans (List.sublist_append_left ..)).length_le (places_le U h)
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
  · exact bi_ite (fun _ => same _) fun _ => g ..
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
