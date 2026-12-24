import Model.S2.SpCountD
import Model.SK.Fair2
namespace E2E.S2.Sp.Sz
open MM Fields Classical Skel Skel.Prog E2E E2E.RO E2E.PG
open E2E.TR.En (places_le len_le W_le)
attribute [local irreducible] unifT
variable {K : Kem1} {α β : Type}

abbrev C (P : α → Prop) (T : BP K α) (n : Nat) : Prop := BI BQ.isCall P T n
abbrev tt : α → Prop := fun _ => True
theorem seq {P : α → Prop} {P' : β → Prop} {T : BP K α} {f : α → BP K β} {n k : Nat} (m : Nat) (h : C P T n) (e : n + m ≤ k)
    (hf : ∀ x, P x → C P' (f x) m) : C P' (T.bind f) k := (BI.bind h hf).mono e
theorem cmap {P : α → Prop} {P' : β → Prop} {T : BP K α} {f : α → β} {n : Nat} (h : C P T n) (hf : ∀ x, P x → P' (f x)) :
    C P' (T.map f) n := BI.bind (m := 0) h hf
theorem c_each {f : α → BP K β} {n : Nat} (h : ∀ a, C tt (f a) n) : ∀ l : List α, C (fun r => r.length = l.length) (each f l) (n * l.length)
  | [] => rfl
  | a :: l => seq (n * l.length) (h a) (by rw [List.length_cons, Nat.mul_succ]; omega) fun _ _ =>
      cmap (c_each h l) fun _ e => congrArg (· + 1) e
theorem weak {P P' : α → Prop} {T : BP K α} {n : Nat} (h : C P T n) (e : ∀ x, P x → P' x) : C P' T n := by
  induction T generalizing n with
  | ret x => exact e x h
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun c hc => ih c (h c hc)
theorem c_eachLe {f : α → BP K β} {n b : Nat} (h : ∀ a, C tt (f a) n) {l : List α} (hl : l.length ≤ b) :
    C (fun r => r.length ≤ b) (each f l) (n * b) :=
  (weak (c_each h l) fun _ e => Nat.le_trans (Nat.le_of_eq e) hl).mono (Nat.mul_le_mul_left n hl)
section
variable {q : BQ K} {n : Nat} (hq : q.isCall ≤ n)
include hq
theorem c_getBig : C tt (getBig q) n := ⟨hq, fun a => by cases a <;> first | trivial | exact bi_fail _⟩
theorem c_getH : C tt (getH q) n := ⟨hq, fun a => by cases a <;> first | trivial | exact bi_fail _⟩
theorem c_getBit : C tt (getBit q) n := ⟨hq, fun a => by cases a <;> first | trivial | exact bi_fail _⟩
theorem c_getCt : C tt (getCt q) n := ⟨hq, fun a => by cases a <;> first | trivial | exact bi_fail _⟩
theorem c_getBytes : C tt (getBytes q) n := ⟨hq, fun a => by cases a <;> first | trivial | exact bi_fail _⟩
end
theorem le1 : 1 ≤ 1 := Nat.le_refl 1
theorem c_getEk (p : Party) : C tt (getEk (K := K) p) 1 := ⟨le1, fun a => by cases a <;> first | trivial | exact bi_fail _⟩
theorem c_hashP (c : PCall) : C tt (hashP (K := K) c) 1 := cmap (c_getBig (n := 1) (by exact le1)) fun _ _ => trivial
theorem c_note (y : Y) : C tt (note (K := K) y) 1 := ⟨le1, fun _ => trivial⟩
theorem c_liftB (T : Prog Bytes Y α) : C tt (liftB (K := K) T) 0 := by
  induction T with
  | ret x => trivial
  | ask x k ih => exact ⟨Nat.le_refl _, fun a => by cases a <;> first | exact ih _ | exact fun b => b.elim⟩
  | coin d k ih => exact fun b _ => ih b
theorem c_checks (pk i th nm) {snd : List Id} (e tags) (h : snd.length ≤ 256) : C tt (checks (K := K) pk i th nm snd e tags) 256 :=
  cmap (c_eachLe (n := 1) (fun _ => c_getBit (n := 1) (by exact le1)) (Nat.le_trans (List.length_filter_le ..) h)) fun _ _ => trivial
theorem sp (R : Par) : R.places.length = R.S.length + R.N.length := List.length_append
theorem D_le (R : Par) : R.D.length ≤ R.S.length := by
  unfold Par.D; split
  · exact Nat.le_refl _
  · exact List.length_take_le' _ _
theorem c_runChecks (R : Par) (h : R.places.length ≤ 256) (P : RProc K) (r x) : C tt (runChecks R P r x) 256 := by
  unfold runChecks; split
  · next e =>
    have := sp R
    refine bi_ite (fun _ => c_checks _ _ _ _ _ _ ?_) fun _ => trivial
    rcases (SK.F.lst_cases e).1 with c | c <;> rw [c] <;> omega
  · trivial
theorem c_hashes (P : RProc K) (y w) {G : List Id} (h : G.length ≤ 256) : C tt (tagHashes P y w G) 512 :=
  weak (c_eachLe (n := 2) (fun _ => seq 1 (c_getH (n := 1) (by exact le1)) (Nat.le_refl _) fun _ _ => cmap (c_getBig (n := 1) (by exact le1)) fun _ _ => trivial) h)
    fun _ _ => trivial
theorem c_newSeed (P : RProc K) (th r) : C tt (TR.newSeed P th r) 1 :=
  bi_ite (fun _ => cmap (c_getH (n := 1) (by exact le1)) fun _ _ => trivial) fun _ => trivial
theorem c_innerWord (R) (P : RProc K) (rid r w) : C tt (innerWord R P rid r w) 1 := by
  cases w <;> first | trivial | exact bi_ite (fun _ => cmap (c_getBig (n := 1) (by exact le1)) fun _ _ => trivial) fun _ => trivial
theorem c_runHash (k rid a b) : C tt (runHash (K := K) k rid a b) 2 :=
  seq 1 (c_getH (n := 1) (by exact le1)) (Nat.le_refl _) fun _ _ => c_getBig (n := 1) (by exact le1)
theorem c_agrees (k st) : C tt (agrees (K := K) k st) 2 := by
  unfold agrees; split
  · exact seq 1 (c_getH (n := 1) (by exact le1)) (Nat.le_refl _) fun _ _ => cmap (c_getBig (n := 1) (by exact le1)) fun _ _ => trivial
  · exact c_getBit (by exact Nat.le_succ 1)
  · exact cmap (c_runHash ..) fun _ _ => trivial
  · exact cmap (c_getBig (by exact Nat.le_succ 1)) fun _ _ => trivial
theorem c_notes (pk cx me who) {G : List Id} (h : G.length ≤ 128) : C tt (notes (K := K) pk cx me who G) 128 :=
  weak (c_eachLe (n := 1) (fun _ => cmap (c_getBig (n := 1) (by exact le1)) fun _ _ => trivial) h) fun _ _ => trivial
theorem c_vouched (pk f cx me i sl) {G : List Id} (h : G.length ≤ 128) : C tt (vouched (K := K) pk f cx me i G sl) 128 :=
  cmap (c_eachLe (n := 1) (fun _ => c_getBit (n := 1) (by exact le1)) h) fun _ _ => trivial
theorem c_hear (b : ISt K) (U) (s : RWorld K) (p name x) : C tt (rhearBy (TR.agreesS b) U s p name x) 400 := by
  have ag : ∀ k st, C tt (TR.agreesS b k st) 2 := fun k st => by
    unfold TR.agreesS; split
    · exact bi_ite (fun _ => c_agrees ..) fun _ => trivial
    · exact c_agrees ..
  have pr : ∀ k st, C tt (printed (K := K) k st) 2 := fun k st => cmap (c_runHash ..) fun _ _ => trivial
  have G : (fellows (U.com p.1) (oldId p.2)).length ≤ 128 := by
    refine Nat.le_trans (List.length_filter_le ..) ?_
    rw [List.length_map]; exact Nat.le_trans (List.length_filter_le ..) (by simp)
  unfold rhearBy; split
  case h_2 => trivial
  refine bi_ite (fun _ => ?_) fun _ => trivial
  cases x with
  | row =>
    exact seq 130 (c_eachLe (n := 2) (fun _ => cmap (c_runHash ..) fun _ _ => trivial) G) (by omega) fun _ _ =>
      seq 129 (c_hashP _) (by omega) fun _ _ => seq 128 (c_hashP _) (by omega) fun _ _ => cmap (c_notes _ _ _ _ G) fun _ _ => trivial
  | accuse st tk =>
    refine bi_ite (fun _ => trivial) fun _ => seq (P := tt) (n := 1) 134 ?_ (by omega) fun _ _ => bi_ite (fun _ => trivial) fun _ =>
      seq 132 (ag ..) (by omega) fun _ _ => bi_ite (fun _ => trivial) fun _ => seq 130 (pr ..) (by omega) fun _ _ =>
      bi_ite (fun _ => trivial) fun _ => seq 129 (c_hashP _) (by omega) fun _ _ => seq 128 (c_hashP _) (by omega) fun _ _ =>
        cmap (c_notes _ _ _ _ G) fun _ _ => trivial
    unfold ticketed; split
    · exact c_getBit (by exact le1)
    · trivial
  | witness i j dg t =>
    exact bi_ite (fun _ => trivial) fun _ => seq 129 (c_hashP _) (by omega) fun _ _ => seq 128 (c_getBit (n := 1) (by exact le1)) (by omega)
      fun _ _ => bi_ite (fun _ => trivial) fun _ => cmap (c_notes _ _ _ _ (by split <;> simp)) fun _ _ => trivial
  | «show» st sl =>
    exact bi_ite (fun _ => trivial) fun _ => seq 134 (c_hashP _) (by omega) fun _ _ => seq 133 (c_hashP _) (by omega) fun _ _ =>
      seq 5 (c_vouched _ _ _ _ _ _ G) (by omega) fun _ _ => bi_ite (fun _ => trivial) fun _ => seq 3 (pr ..) (by omega) fun _ _ =>
      bi_ite (fun _ => trivial) fun _ => seq 1 (ag ..) (by omega) fun _ _ => bi_ite (fun _ => trivial) fun _ =>
        ⟨le1, fun a => by cases a <;> trivial⟩
  | held i dg sl =>
    exact bi_ite (fun _ => trivial) fun _ => seq 128 (c_hashP _) (by omega) fun _ _ => cmap (c_vouched _ _ _ _ _ _ G) fun _ _ => trivial

def PI (P : RProc K) : Prop := P.hd.S.length ≤ 128 ∧ P.hd.K ≤ 32 ∧ P.cts.length ≤ 256 ∧ P.rk.length ≤ 256 ∧ P.seeds.length ≤ 64
def WI (l : List (RProc K)) : Prop := ∀ P ∈ l, PI P
theorem WI.set {l : List (RProc K)} (h : WI l) (i : Nat) {P : RProc K} (hP : PI P) : WI (l.set i P) := fun Q hQ => by
  rcases List.mem_or_eq_of_mem_set hQ with a | a
  · exact h Q a
  · exact a ▸ hP
theorem WI.get {l : List (RProc K)} (h : WI l) {i : Nat} {P : RProc K} (e : l[i]? = some P) : PI P := h P (List.mem_of_getElem? e)
theorem WI.snoc {l : List (RProc K)} (h : WI l) {P : RProc K} (hP : PI P) : WI (l ++ [P]) := fun Q hQ => by
  rcases List.mem_append.1 hQ with a | a
  · exact h Q a
  · rw [List.mem_singleton.1 a]; exact hP
theorem partners_le (R : Par) (h : R.places.length ≤ 256) (i : Id) : (partners R i).length ≤ 256 := by
  have := sp R; have := D_le R
  refine Nat.le_trans (List.length_filter_le ..) ?_
  split <;> omega
theorem keyPlaces_le (R : Par) (h : R.places.length ≤ 256) (i : Id) : (keyPlaces R i).length ≤ 256 := by
  have := sp R
  have a := List.length_filter_le (fun x => decide (x ≠ i)) R.S
  have b := List.length_filter_le (fun x => decide (x ≠ i)) R.places
  unfold keyPlaces; split
  · exact Nat.zero_le _
  · omega
  · split <;> omega
theorem c_keysUp (U cap) (s : RWorld K) {P : RProc K} (hP : PI P) (ns cts rc) :
    C (fun u => ∀ r, u = some r → r.2.2.2.length ≤ 256) (keysUp U cap s P ns cts rc) 1284 :=
  have pl := places_le U hP.1
  seq 1028 (c_eachLe (n := 1) (b := 256) c_note (by rw [List.length_map]; exact pl)) (by omega) fun _ _ =>
  seq 1027 (c_getBig (n := 1) (by exact le1)) (by omega) fun _ _ => bi_ite (fun _ _ e => nomatch e) fun _ => seq 1026 (c_hashP _) (by omega) fun _ _ =>
    bi_ite (fun _ => bi_fail _) fun _ => seq 1025 (c_hashP _) (by omega) fun _ _ => seq 1024 (c_hashP _) (by omega) fun _ _ =>
      seq 256 (c_eachLe (n := 3) (fun _ => seq 2 (c_getH (n := 1) (by exact le1)) (Nat.le_refl _) fun _ _ =>
        cmap (c_getH (n := 2) (by exact Nat.le_refl 2)) fun _ _ => trivial) hP.2.2.1) (by omega) fun _ _ =>
        cmap (c_eachLe (n := 1) (fun _ => cmap (c_getH (n := 1) (by exact le1)) fun _ _ => trivial) (partners_le _ pl _)) fun _ e _ z => by
          cases z; exact e
theorem c_binds (U) {P : RProc K} (hP : PI P) (rid th) {rk : List (Id × Nat)} (h : rk.length ≤ 256) :
    C (fun b => b.1.length ≤ 64) (binds U P rid th rk) 384 :=
  seq 320 (c_eachLe (n := 1) (b := 64) (fun _ => c_getH (n := 1) (by exact le1)) (by
      split
      · rw [List.length_range]; exact (SK.pairs_le (R := U.par P.hd) hP.2.1).2
      · exact Nat.zero_le _)) (by omega) fun _ e =>
    seq 256 (c_eachLe (n := 1) (b := 64) (fun _ => cmap (c_getBig (n := 1) (by exact le1)) fun _ _ => trivial) (by rw [List.length_zipIdx]; exact e))
      (by omega) fun _ _ =>
    cmap (c_eachLe (n := 1) (b := 256) (fun _ => cmap (c_getBig (n := 1) (by exact le1)) fun _ _ => trivial) (by
      split
      · exact h
      · exact Nat.zero_le _)) fun _ _ => e
theorem c_rhello (U) {s : RWorld K} (hs : WI s.procs) (p hd name per seed) (h : hd.S.length ≤ 128) (hK : hd.K ≤ 32) :
    C (fun r => WI r.2.procs) (rhello U s p hd name per seed) 261 :=
  seq 260 (c_getEk _) (by omega) fun _ _ => seq 259 (c_getH (n := 1) (by exact le1)) (by omega) fun _ _ => seq 258 (c_getH (n := 1) (by exact le1)) (by omega) fun _ _ =>
    seq 257 (c_getH (n := 1) (by exact le1)) (by omega) fun _ _ =>
    seq 1 (c_eachLe (n := 1) (fun _ => cmap (P := tt) (bi_ite (fun _ => by
      split
      · exact c_getCt (n := 1) (by exact le1)
      · exact bi_fail _) fun _ => c_getCt (n := 1) (by exact le1)) fun _ _ => trivial) (keyPlaces_le _ (places_le U h) _)) (by omega) fun _ e =>
    cmap (c_getBig (n := 1) (by exact le1)) fun _ _ => hs.snoc ⟨h, hK, e, Nat.zero_le _, Nat.zero_le _⟩
theorem c_task (U : Setup) (cap : Caps) (E : Env) (np : Nat) (named) {s : RWorld K} (hs : WI s.procs) (p hd name per seed) :
    C (fun r => WI r.2.procs) (rstep U cap E np named s (.task p hd name per seed)) 261 :=
  bi_ite (fun _ => hs) fun c => by
    have ad := (Classical.not_not.1 c).2.2.1
    have h : hd.S.length ≤ 128 := len_le hd.S ad.1 0 (fun _ _ => Nat.zero_le _) (Nat.zero_le _)
    have hK : hd.K ≤ 32 := by
      have a := ad.2.2.2
      split at a
      · rw [a.2.2.1]; exact Nat.zero_le _
      · have b := a.2.1
        omega
      · rw [a.1]; exact Nat.zero_le _
    refine bi_ite (fun _ => bi_fail _) fun _ => bi_ite (fun _ => c_rhello U hs _ _ _ _ _ h hK) fun _ => ?_
    split
    · exact c_rhello U (by exact hs) _ _ _ _ _ h hK
    · exact hs
theorem peers_le (U : Setup) {hd : Head} (h : hd.S.length ≤ 128) (i r) : (peers U hd i r).length ≤ 256 := by
  have := places_le U h
  have := sp (U.par hd)
  refine Nat.le_trans (List.length_filter_le ..) ?_
  unfold listed
  repeat' split
  all_goals omega
theorem S_le (U : Setup) {hd : Head} (h : hd.S.length ≤ 128) : (U.par hd).S.length ≤ 256 := by
  have := places_le U h
  have := sp (U.par hd)
  omega
theorem mates_le (U : Setup) {hd : Head} (h : hd.S.length ≤ 128) (i) : (mates U hd i).length ≤ 256 :=
  Nat.le_trans (List.length_filter_le ..) (S_le U h)
theorem bound_le (U : Setup) {hd : Head} (h : hd.S.length ≤ 128) (i ms) : (bound U hd i ms).length ≤ 256 :=
  Nat.le_trans (List.length_filter_le ..) (mates_le U h i)
theorem G_le (U : Setup) {P : RProc K} (h : PI P) : (P.at U).G.length ≤ 256 := by
  have := places_le U h.1
  have := sp (U.par P.hd)
  show (if _ then _ else _ : List Id).length ≤ _
  split <;> omega
theorem toG_le (U : Setup) {P : RProc K} (h : PI P) (nm) : (TR.toG U P nm).length ≤ 256 := by
  unfold TR.toG; rw [List.length_map]; exact Nat.le_trans (List.length_filter_le ..) (G_le U h)
theorem flat_le {γ δ : Type} {l : List γ} {f : γ → List δ} {n : Nat} (H : ∀ x, (f x).length = n) : (l.flatMap f).length = l.length * n :=
  SK.flat_len H
theorem fcalls_le (U : Setup) {P : RProc K} (h : PI P) : (TR.fcalls (U.par P.hd) P.i P.pk P.rk).length ≤ 2 ^ 14 := by
  have := places_le U h.1
  have := sp (U.par P.hd)
  have a := h.2.2.2.1
  unfold TR.fcalls
  rw [List.length_append, flat_le (n := 41) fun x => by simp [laneLabels, padLabels, tab]]
  split
  · rw [List.length_map]
    have := List.length_filter_le (fun x => decide (x ≠ P.i)) (U.par P.hd).S
    omega
  · rw [List.length_nil]; omega
theorem audited_le (U : Setup) {P : RProc K} (h : PI P) (m tr) : (audited (U.par P.hd) P m tr).length ≤ 32 := by
  unfold audited; split
  · exact Nat.zero_le _
  · rw [List.length_map]; exact Nat.le_trans (SK.aud_spec _ _).1 (SK.pairs_le (R := U.par P.hd) h.2.1).1
theorem mem_look {X Z : Type} [DecidableEq X] {l : List (X × Z)} {n : X} {e : Z} (q : look l n = some e) : (n, e) ∈ l := by
  induction l with
  | nil => cases q
  | cons u l ih =>
    obtain ⟨u1, u2⟩ := u; simp only [look] at q; split at q
    · rename_i g; cases q; rw [g]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih q)

end E2E.S2.Sp.Sz
