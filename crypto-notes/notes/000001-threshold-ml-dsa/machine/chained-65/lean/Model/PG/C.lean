import Model.PG.CSim
namespace E2E.PG
open MM Fields Classical Skel Skel.Dist Skel.Prog

def BI {Q A α : Type} (c : Q → Nat) (P : α → Prop) : Prog Q A α → Nat → Prop
  | .ret x, _ => P x
  | .ask q k, n => c q ≤ n ∧ ∀ a, BI c P (k a) (n - c q)
  | .coin d k, n => ∀ b, d.Supp b → BI c P (k b) n

section Generic
variable {Q A Q' A' α β τ : Type} {c : Q → Nat} {P : α → Prop}
theorem BI.mono {T : Prog Q A α} {n m : Nat} (h : BI c P T n) (hnm : n ≤ m) : BI c P T m := by
  induction T generalizing n m with
  | ret x => exact h
  | ask q k ih => exact ⟨Nat.le_trans h.1 hnm, fun a => ih a (h.2 a) (by omega)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb) hnm
theorem BI.of_budget {T : Prog Q A α} {n : Nat} (h : Budget c T n) : BI c (fun _ => True) T n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem BI.bind {P' : β → Prop} {T : Prog Q A α} {f : α → Prog Q A β} {n m : Nat} (h : BI c P T n)
    (hf : ∀ x, P x → BI c P' (f x) m) : BI c P' (T.bind f) (n + m) := by
  induction T generalizing n with
  | ret x => exact (hf x h).mono (by omega)
  | ask q k ih =>
    have h1 := h.1
    exact ⟨Nat.le_trans h1 (by omega), fun a => (ih a (h.2 a)).mono (by omega)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem BI.budget {T : Prog Q A α} {n : Nat} (h : BI c P T n) : Budget c T n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem BI.via {c' : Q' → Nat} {I : τ → Prop} {impl : τ → Q → Prog Q' A' (A × τ)}
    (hi : ∀ t q, I t → BI c' (fun r => I r.2) (impl t q) (c q)) {T : Prog Q A α} {n : Nat} (h : Budget c T n) (t : τ)
    (ht : I t) : BI c' (fun r => I r.2) (T.via impl t) n := by
  induction T generalizing n t with
  | ret x => exact ht
  | ask q k ih =>
    have a := h.1
    exact ((hi t q ht).bind fun r hr => ih r.1 (h.2 r.1) r.2 hr).mono (by omega)
  | coin d k ih => exact fun b hb => ih b (h b hb) t ht
theorem bi_fail (n : Nat) : BI c P (Prog.fail : Prog Q A α) n := fun b _ => b.elim
theorem bi_ite {p : Prop} [Decidable p] {a b : Prog Q A α} {n : Nat} (ha : p → BI c P a n) (hb : ¬ p → BI c P b n) :
    BI c P (if p then a else b) n := by
  split
  · exact ha ‹_›
  · exact hb ‹_›
end Generic

theorem BI.map {Q A α β : Type} {c : Q → Nat} {P : α → Prop} {P' : β → Prop} {T : Prog Q A α} {n : Nat} (h : BI c P T n) (g : α → β)
    (e : ∀ x, P x → P' (g x)) : BI c P' (T.map g) n := h.bind (m := 0) e
theorem pickSeed_bi (E : Env) (A : Mat) (μ : Y) (ψ : List FP) (l : List ((Nat → Fq) × Nat)) :
    BI (fun _ => 1) (fun o => o.length = l.length) (pickSeed E A μ ψ l) (33 * l.length) := by
  induction l with
  | nil => exact rfl
  | cons x l ih =>
    exact ((BI.of_budget (askH_bud _)).bind fun _ _ => (BI.of_budget (pick_bud A μ _)).bind fun _ _ =>
      ih.map _ fun o e => by simp only [List.length_cons, e]).mono (by simp only [List.length_cons]; omega)
theorem mapM_len {α : Type} {l : List (Option α)} {r : List α} (h : l.mapM id = some r) : r.length = l.length := by
  induction l generalizing r with
  | nil => cases h; rfl
  | cons x l ih =>
    cases x with
    | none => simp at h
    | some y =>
      cases e : l.mapM id with
      | none => simp [e] at h
      | some r' => simp [e] at h; subst h; simp [ih e]
theorem flatP_len {α : Type} (l : List (α × α)) : (flatP l).length = 2 * l.length := by
  unfold flatP
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]; omega
theorem nonces_len (I : List Nat) : (nonces I).length = I.length - 1 := by simp [nonces]
theorem picksOf_bi (E : Env) (A : Mat) (R : Par) (cs : List Common) (wh : List Fq) (μ : Y) (ψ : List FP) {I : List Nat} (h : I.length ≤ 4) :
    BI (fun _ => 1) (fun o => ∀ L, o = some L → L.length ≤ 6) (picksOf E A R cs wh μ ψ I) 99 := by
  have l := nonces_len I
  refine ((pickSeed_bi ..).map _ fun o e L x => ?_).mono (by simp only [List.length_zipIdx, List.length_map]; omega)
  obtain ⟨r, e1, rfl⟩ := Option.map_eq_some_iff.1 x
  simp only [List.length_zipIdx, List.length_map] at e
  rw [flatP_len, mapM_len e1]; omega
theorem locked_len (f pos m : Nat) (I : List Nat) (c : List (Sig.NP Int)) : (locked f pos m I c).length ≤ c.length :=
  Nat.le_trans (List.length_filter_le _ _) (by simp)

def PInv (P : Proc) : Prop := ∀ φ ∈ P.phases, φ.I.length ≤ 4 ∧ φ.picks.length ≤ 6
def LInv (l : List Proc) : Prop := ∀ P ∈ l, PInv P
theorem LInv.set {l : List Proc} (h : LInv l) (i : Nat) {P : Proc} (hP : PInv P) : LInv (l.set i P) := fun Q hQ => by
  rcases List.mem_or_eq_of_mem_set hQ with a | a
  · exact h Q a
  · exact a ▸ hP
theorem LInv.get {l : List Proc} (h : LInv l) {i : Nat} {P : Proc} (e : l[i]? = some P) : PInv P :=
  h P (List.mem_of_getElem? e)
theorem PInv.set {P : Proc} (h : PInv P) (t : Nat) {ψ : Phase} (hψ : ψ.I.length ≤ 4 ∧ ψ.picks.length ≤ 6) :
    PInv { P with phases := P.phases.set t ψ } := fun χ hχ => by
  rcases List.mem_or_eq_of_mem_set hχ with a | a
  · exact h χ a
  · exact a ▸ hψ

section
variable {a b g : Nat}
abbrev Good (a b g : Nat) (T : CP) (n : Nat) : Prop := BI (cv a b g) (fun r => LInv r.2.procs) T n

theorem liftV_bi {α : Type} {P : α → Prop} {T : Prog Bytes Y α} {n : Nat} (h : BI (fun _ => 1) P T n) :
    BI (cv a b g) P (liftV T) (a * n) := by
  induction T generalizing n with
  | ret x => exact h
  | ask x k ih =>
    have h1 : 1 ≤ n := h.1
    simp only [liftV]
    refine ⟨Nat.le_mul_of_pos_right a h1, fun r => ?_⟩
    cases r with
    | y y => exact (ih y (h.2 y)).mono (by show a * (n - 1) ≤ a * n - a; rw [Nat.mul_sub, Nat.mul_one]; omega)
    | _ => exact bi_fail _
  | coin d k ih => exact fun x hx => ih x (h x hx)
theorem liftV_bud {α : Type} {T : Prog Bytes Y α} {n : Nat} (h : Budget (fun _ => 1) T n) :
    BI (cv a b g) (fun _ => True) (liftV T) (a * n) := liftV_bi (.of_budget h)
theorem askEncResps_bud (n : Nat) (i : Id) (I : List Nat) (l : List (Sig.NP Int × Nat)) :
    BI (cv a b g) (fun _ => True) (askEncResps n i I l) ((a * 61 + b) * l.length) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    have e : (a * 61 + b) * (x :: l).length = (a * 61 + b) * l.length + (a * 61 + b) := by rw [List.length_cons, Nat.mul_succ]
    refine ⟨by show a * 61 + b ≤ _; omega, fun r => ?_⟩
    dsimp only
    split
    · exact (ih.map _ fun _ _ => trivial).mono (by show _ ≤ _ - (a * 61 + b); omega)
    · exact bi_fail _
theorem g_form' {n : Nat} {i : Id} {w : What} {k : Vec → CP} {m : Nat} (h : ∀ v, Good a b g (k v) m) :
    Good a b g (askVec (.form n i w) k) (b + m) :=
  ⟨Nat.le_add_right _ _, fun r => by
    cases r with
    | vec v => exact (h v).mono (by show m ≤ b + m - b; omega)
    | _ => exact bi_fail _⟩
theorem g_form {n : Nat} {i : Id} {w : What} {k : Vec → CP} {m : Nat} (h : ∀ v, Good a b g (k v) 0)
    (hm : b ≤ m := by omega) : Good a b g (askVec (.form n i w) k) m := (g_form' h).mono hm
theorem g_out {q : VQ} (hq : cv a b g q = b) {k : RunOut → CP} {n : Nat} (h : ∀ o, Good a b g (k o) n) :
    Good a b g (askOut q k) (b + n) :=
  ⟨by omega, fun r => by
    cases r with
    | out o => exact (h o).mono (by omega)
    | _ => exact bi_fail _⟩
variable {s : World} {h : Nat} {P : Proc} (hs : LInv s.procs) (hP : PInv P)
include hs hP
theorem g_refuse (j : Option Id) (n : Nat) : Good a b g (refuse s h P j) n := hs.set h hP
theorem g_onOk {v : Verdict} {k : (Id → Vec) → CP} {n : Nat} (hk : ∀ e, Good a b g (k e) n) : Good a b g (onOk s h P v k) n := by
  cases v with
  | drop => exact hs.set h hP
  | complain j => exact hs.set h hP
  | ok e => exact hk e
variable (U : Setup) (cap : Caps) (E : Env) (n : Nat) (ns : Id → Nat) (cs : List Common)
theorem g_write (k : Key) (d : Vec) (m : Nat) : Good a b g (write U s h P n ns cs k d) m :=
  bi_ite (fun _ => g_refuse hs hP _ _) fun _ => ⟨Nat.zero_le _, fun _ => hs.set h hP⟩
theorem g_passed (first : Vec) : Good a b g (passed U cap s h P n ns cs first) b := by
  unfold passed
  split
  · exact bi_ite (fun _ => bi_fail _) fun _ => hs.set h hP
  · exact bi_ite (fun _ => bi_fail _) fun _ => g_form fun _ => hs.set h hP
  · split
    · exact g_write hs hP ..
    · exact bi_fail _
theorem g_coordinator (o : RunOut) : Good a b g (coordinator U cap s h P n ns o) b := by
  cases o with
  | pass o cs first => exact g_passed hs hP ..
  | _ => exact hs
theorem g_lastEcho (x : Reply) (m : Nat) : Good a b g (lastEcho U s h P n cs x) m :=
  g_onOk hs hP fun _ => by
    split
    · exact hs.set h hP
    · exact bi_fail _
theorem g_keygenPost (x : Reply) : Good a b g (keygenPost U E s h P n ns cs x) b :=
  bi_ite (fun _ => bi_ite (fun _ => g_refuse hs hP _ _) fun _ => g_form fun _ => hs.set h hP) fun _ =>
  bi_ite (fun _ => g_onOk hs hP fun _ => g_form fun _ => hs.set h hP) fun _ =>
  bi_ite (fun _ => g_onOk hs hP fun _ => g_form fun _ => hs.set h hP) fun _ =>
  bi_ite (fun _ => g_onOk hs hP fun _ => bi_ite (fun _ => g_refuse hs hP _ _) fun _ => g_write hs hP ..) fun _ =>
  g_lastEcho hs hP ..
theorem g_batchPost (x : Reply) : Good a b g (batchPost U s h P n cs x) 0 :=
  bi_ite (fun _ => g_onOk hs hP fun _ => hs.set h hP) fun _ =>
  bi_ite (fun _ => g_onOk hs hP fun _ => hs.set h hP) fun _ => hs
theorem g_begin (k : Key) (I : List Nat) (M : Bytes) : Good a b g (begin U s h P n cs k I M) (a * 2) :=
  bi_ite (fun _ => hs) fun hc => (liftV_bud (muProg_bud k M)).bind (m := 0) fun μ _ => hs.set h fun φ hφ => by
    rcases List.mem_append.1 hφ with e | e
    · exact hP φ e
    · rw [List.mem_singleton.1 e]; exact ⟨(Classical.not_not.1 hc).2.2.2.1.2.2.1, Nat.zero_le _⟩
theorem g_online (k : Key) (t : Nat) (φ : Phase) (hφ : φ.I.length ≤ 4 ∧ φ.picks.length ≤ 6) (x : Reply) :
    Good a b g (online U E s h P n cs k t φ x) (a * 366 + b * 7) := by
  have put : ∀ ψ : Phase, ψ.I = φ.I → ψ.picks.length ≤ 6 → LInv (s.procs.set h { P with phases := P.phases.set t ψ }) :=
    fun ψ e e' => hs.set h (hP.set t ⟨e ▸ hφ.1, e'⟩)
  refine bi_ite (fun _ => hs) fun _ => bi_ite (fun _ => put _ rfl hφ.2) fun _ =>
    bi_ite (fun _ => g_onOk hs hP fun _ => g_form fun _ => put _ rfl hφ.2) fun _ => bi_ite (fun _ => g_onOk hs hP fun _ => ?_) fun _ => ?_
  · refine BI.mono (BI.bind (m := b) (liftV_bi (picksOf_bi _ _ _ _ _ _ _ hφ.1)) fun o ho => ?_) (by omega)
    cases o with
    | none => exact put _ rfl hφ.2
    | some L => exact g_form fun _ => put _ rfl (ho L rfl)
  · refine g_onOk hs hP fun _ => BI.mono (g_form' (m := (a * 61 + b) * 6) fun _ => ?_) (by omega)
    exact BI.mono (BI.bind (m := 0) (askEncResps_bud ..) fun _ _ => put _ rfl hφ.2)
      (Nat.mul_le_mul_left _ (Nat.le_trans (locked_len ..) hφ.2))
theorem g_first (intact : Id → Bool) (known : Strm) : Good a b g (firstReply U cap s h P ns intact known) (b + 0) := by
  refine bi_ite (fun _ => g_refuse hs hP _ _) fun _ => ?_
  split
  · exact g_out rfl fun _ => hs.set h hP
  · exact bi_ite (fun _ => bi_fail _) fun _ => ⟨Nat.zero_le _, fun _ => g_out rfl fun _ => hs.set h hP⟩
omit hP in
theorem g_keyed (t j : Nat) (x : List FP) : Good a b g (keyed s h t j x) b := by
  unfold keyed
  split
  · rename_i Q e
    have hQ := hs.get e
    split
    · exact bi_ite (fun _ => hs) fun _ => g_form fun _ => bi_ite (fun _ => hs) fun _ => hs.set h hQ
    · exact hs
  · exact hs
end

theorem ctrl_bud (a b g : Nat) (U : Setup) (cap : Caps) (E : Env) (named : Bool) (s : World) (q : Cmd) (hs : LInv s.procs) :
    Good a b g (ctrl U cap E named s q) (a * q.isHash + (a * 366 + b * 7) * q.isMsg) := by
  have snoc : ∀ P : Proc, P.phases = [] → LInv (s.procs ++ [P]) := fun P e Q hQ => by
    rcases List.mem_append.1 hQ with x | x
    · exact hs Q x
    · rw [List.mem_singleton.1 x]; intro φ hφ; rw [e] at hφ; cases hφ
  cases q with
  | hash x =>
    refine BI.mono (BI.bind (m := 0) (liftV_bud (askH_bud x)) fun _ _ => ?_) (by simp [Cmd.isHash])
    exact hs
  | okRun p x => exact hs
  | approve p x => exact bi_ite (fun _ => hs) fun _ => hs
  | withdraw p x => exact hs
  | holds r x => exact hs
  | peek hd name ns i link known =>
    refine BI.mono (n := b + 0) ?_ (by simp [Cmd.isMsg]; omega)
    simp only [ctrl, preview]
    refine bi_ite (fun _ => hs) fun _ => ?_
    split
    · exact g_out rfl fun _ => hs
    · exact bi_ite (fun _ => bi_fail _) fun _ => ⟨Nat.zero_le _, fun _ => g_out rfl fun _ => hs⟩
  | task p hd name =>
    refine bi_ite (fun _ => hs) fun _ => bi_ite (fun _ => snoc _ rfl) fun _ => ?_
    split
    · exact snoc _ rfl
    · exact hs
  | drop h =>
    simp only [ctrl]; split
    · rename_i e; have hP := hs.get e; exact hs.set h hP
    · exact hs
  | first h ns intact known =>
    simp only [ctrl]; split
    · exact bi_ite (fun _ => hs) fun _ => (g_first hs (hs.get ‹_›) ..).mono (by simp [Cmd.isMsg]; omega)
    · exact hs
  | fin h =>
    simp only [ctrl]; split
    · have hP := hs.get ‹_›
      split
      · exact (g_out rfl fun _ => g_coordinator hs hP ..).mono (by simp [Cmd.isMsg]; omega)
      · exact hs
    · exact hs
  | reply h x =>
    have le : b + b ≤ a * (Cmd.reply h x).isHash + (a * 366 + b * 7) * (Cmd.reply h x).isMsg := by simp [Cmd.isMsg]; omega
    simp only [ctrl]; split
    · have hP := hs.get ‹_›
      split
      · exact (g_out rfl fun _ => g_coordinator hs hP ..).mono le
      · split
        · exact (g_keygenPost hs hP ..).mono (by omega)
        · exact (g_batchPost hs hP ..).mono (Nat.zero_le _)
        · exact g_lastEcho hs hP ..
      · exact hs
    · exact hs
  | request h I M =>
    simp only [ctrl]; split
    · have hP := hs.get ‹_›
      split
      · exact (g_begin hs hP ..).mono (by simp [Cmd.isMsg]; omega)
      · exact hs
    · exact hs
  | phase h t x =>
    simp only [ctrl]; split
    · have hP := hs.get ‹_›
      split
      · rename_i e
        exact bi_ite (fun _ => hs) fun _ =>
          (g_online hs hP _ _ _ _ _ _ _ (hP _ (List.mem_of_getElem? e)) _).mono (by simp [Cmd.isMsg])
      · exact hs
    · exact hs
  | free h t j x => exact (g_keyed hs ..).mono (by simp [Cmd.isMsg]; omega)

theorem askBit_bud (c : VQ → Nat) (q : VQ) : Budget c (askBit q) (c q) :=
  ⟨Nat.le_refl _, fun r => by
    cases r with
    | bit x => trivial
    | _ => exact budget_fail _ _⟩

theorem prog_bud (a b g : Nat) (U : Setup) (cap : Caps) (named : Bool) (E : Env) {α : Type} (A : Adv α)
    (fin : α → World → Prog VQ VA Bool) (hf : ∀ o s, Budget (cv a b g) (fin o s) g) {qH qM : Nat}
    (hH : Budget Cmd.isHash (A E) qH) (hM : Budget Cmd.isMsg (A E) qM) :
    Budget (cv a b g) (prog U cap named A fin E) (a * qH + (a * 366 + b * 7) * qM + g) :=
  (BI.via (I := fun s : World => LInv s.procs) (ctrl_bud a b g U cap E named) ((hH.scale a).add (hM.scale (a * 366 + b * 7))) {}
    (fun _ h => nomatch h)).budget.bind fun _ => hf _ _

theorem forged_bud (a b g : Nat) (exc) (o) (s : World) : Budget (cv a b g) (forged exc o s) g := by
  unfold forged; split
  · exact bud_ite (fun _ => trivial) fun _ => (askBit_bud _ _).mono (Nat.zero_le _)
  · trivial
theorem guessed_bud (a b g : Nat) (o) (s : World) : Budget (cv a b g) (guessed o s) g := by
  unfold guessed; split
  · exact askBit_bud _ _
  · trivial

theorem both_bud (U : Setup) (cap : Caps) (named : Bool) (E : Env) (j : Nat) {α : Type} (A : Adv α)
    (fin : α → World → Prog VQ VA Bool) (hf : ∀ a b g o s, Budget (cv a b g) (fin o s) g) {qH qM : Nat}
    (hH : Budget Cmd.isHash (A E) qH) (hM : Budget Cmd.isMsg (A E) qM) :
    Budget Q2.isHash (simAdv E j (prog U cap named A fin E)) (qH + 384 * qM + 3) ∧
    Budget Q2.isMsg (simAdv E j (prog U cap named A fin E)) (8 * qM) :=
  ⟨cf_hash ▸ (simAdv_bud 1 0 E j (prog_bud _ _ _ U cap named E A fin (hf _ _ _) hH hM)).mono (by omega),
   cf_msg ▸ (simAdv_bud 0 1 E j (prog_bud _ _ _ U cap named E A fin (hf _ _ _) hH hM)).mono (by omega)⟩

theorem _root_.E2E.hopC : StmtC := fun U cap named E j _ _ =>
  ⟨fun A => both_bud U cap named E j A _ fun a b g => forged_bud a b g _,
   fun A => both_bud U cap named E j A _ guessed_bud⟩

end E2E.PG
