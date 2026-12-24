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

def PInv (_ : Proc) : Prop := True
def LInv (l : List Proc) : Prop := ∀ P ∈ l, PInv P
theorem LInv.set {l : List Proc} (h : LInv l) (i : Nat) {P : Proc} (hP : PInv P) : LInv (l.set i P) := fun Q hQ => by
  rcases List.mem_or_eq_of_mem_set hQ with a | a
  · exact h Q a
  · exact a ▸ hP
theorem LInv.get {l : List Proc} (h : LInv l) {i : Nat} {P : Proc} (e : l[i]? = some P) : PInv P :=
  h P (List.mem_of_getElem? e)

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
theorem g_form {n : Nat} {i : Id} {w : What} {k : Vec → CP} {m : Nat} (h : ∀ v, Good a b g (k v) 0)
    (hm : b + b ≤ m := by omega) : Good a b g (askVec (.form n i w) k) m :=
  ⟨hm, fun r => by
    cases r with
    | vec v => exact (h v).mono (Nat.zero_le _)
    | _ => exact bi_fail _⟩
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
theorem g_passed (first : Vec) : Good a b g (passed U cap s h P n ns cs first) (b + b) := by
  unfold passed
  split
  · exact bi_ite (fun _ => bi_fail _) fun _ => hs.set h hP
  · exact bi_ite (fun _ => bi_fail _) fun _ => g_form fun _ => hs.set h hP
  · split
    · exact g_write hs hP ..
    · exact bi_fail _
theorem g_coordinator (o : RunOut) : Good a b g (coordinator U cap s h P n ns o) (b + b) := by
  cases o with
  | pass o cs first => exact g_passed hs hP ..
  | _ => exact hs
theorem g_lastEcho (x : Reply) (m : Nat) : Good a b g (lastEcho U s h P n cs x) m :=
  g_onOk hs hP fun _ => by
    split
    · exact hs.set h hP
    · exact bi_fail _
theorem g_keygenPost (x : Reply) : Good a b g (keygenPost U E s h P n ns cs x) (b + b) :=
  bi_ite (fun _ => bi_ite (fun _ => g_refuse hs hP _ _) fun _ => g_form fun _ => hs.set h hP) fun _ =>
  bi_ite (fun _ => g_onOk hs hP fun _ => g_form fun _ => hs.set h hP) fun _ =>
  bi_ite (fun _ => g_onOk hs hP fun _ => g_form fun _ => hs.set h hP) fun _ =>
  bi_ite (fun _ => g_onOk hs hP fun _ => bi_ite (fun _ => g_refuse hs hP _ _) fun _ => g_write hs hP ..) fun _ =>
  g_lastEcho hs hP ..
theorem g_batchPost (x : Reply) : Good a b g (batchPost U s h P n cs x) 0 :=
  bi_ite (fun _ => g_onOk hs hP fun _ => hs.set h hP) fun _ =>
  bi_ite (fun _ => g_onOk hs hP fun _ => hs.set h hP) fun _ => hs
omit hP in
theorem g_online (k : Key) (x : Say) : Good a b g (online U E s P n cs k x) (a * 366 + b * 7) := by
  have go : ∀ (c : Prop) (w : What) m, b + b ≤ m → Good a b g (if ¬ c then quiet s else
      askVec (.form n P.i w) fun v => say { s with said := (n, P.i, w, v) :: s.said } { ent := v }) m :=
    fun c w m hm => bi_ite (fun _ => hs) fun _ => g_form (fun _ => hs) hm
  unfold online
  cases x <;> dsimp only
  · exact go _ _ _ (by omega)
  · refine bi_ite (fun _ => hs) fun c => BI.mono (BI.bind (m := b + b) (liftV_bi ((BI.of_budget (muProg_bud ..)).bind fun _ _ =>
      picksOf_bi _ _ _ _ _ _ _ (Classical.not_not.1 c).1.2.2.1)) fun o _ => ?_) (by omega)
    cases o with
    | none => exact hs
    | some L => exact go _ _ _ (Nat.le_refl _)
  · exact go _ _ _ (by omega)
  · rename_i I y
    refine bi_ite (fun _ => hs) fun c => ⟨?_, fun r => ?_⟩
    · have : shutLen y ≤ 366 := by
        cases y with
        | encResp => exact (by decide : 85 ≤ 366)
        | part G L j => have := (Classical.not_not.1 c).1; unfold shutLen; dsimp only; omega
      have := Nat.mul_le_mul_left a (show max 268 (shutLen y) ≤ 366 by omega)
      show a * max 268 (shutLen y) + b ≤ _; omega
    · cases r <;> first | exact bi_fail _ | exact hs
  · exact go _ _ _ (by omega)
  · exact go _ _ _ (by omega)
theorem g_first (intact : Id → Bool) (known : Strm) : Good a b g (firstReply U cap s h P ns intact known) (b + 0) := by
  refine bi_ite (fun _ => g_refuse hs hP _ _) fun _ => ?_
  split
  · exact g_out rfl fun _ => hs.set h hP
  · exact bi_ite (fun _ => bi_fail _) fun _ => ⟨Nat.zero_le _, fun _ => g_out rfl fun _ => hs.set h hP⟩
end

theorem ctrl_bud (a b g : Nat) (U : Setup) (cap : Caps) (E : Env) (named : Bool) (s : World) (q : Cmd) (hs : LInv s.procs) :
    Good a b g (ctrl U cap E named s q) (a * q.isHash + (a * 366 + b * 7) * q.isMsg) := by
  have snoc : ∀ P : Proc, LInv (s.procs ++ [P]) := fun _ _ _ => trivial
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
    refine bi_ite (fun _ => hs) fun _ => bi_ite (fun _ => snoc _) fun _ => ?_
    split
    · exact snoc _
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
    have le : b + (b + b) ≤ a * (Cmd.reply h x).isHash + (a * 366 + b * 7) * (Cmd.reply h x).isMsg := by simp [Cmd.isMsg]; omega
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
  | say h x =>
    simp only [ctrl]; split
    · split
      · exact bi_ite (fun _ => (g_online hs ..).mono (by simp [Cmd.isMsg])) fun _ => hs
      · exact hs
    · exact hs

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
    Budget QH.isHash (simAdv E j (prog U cap named A fin E)) (qH + 384 * qM + 3) ∧
    Budget QH.isMsg (simAdv E j (prog U cap named A fin E)) (8 * qM) :=
  ⟨cf_hash ▸ (simAdv_bud 1 0 E j (prog_bud _ _ _ U cap named E A fin (hf _ _ _) hH hM)).mono (by omega),
   cf_msg ▸ (simAdv_bud 0 1 E j (prog_bud _ _ _ U cap named E A fin (hf _ _ _) hH hM)).mono (by omega)⟩

theorem _root_.E2E.hopC : StmtC := fun U cap named E j _ _ =>
  ⟨fun A => both_bud U cap named E j A _ fun a b g => forged_bud a b g _,
   fun A => both_bud U cap named E j A _ guessed_bud⟩

end E2E.PG
