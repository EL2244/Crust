import Model.S2.SpCountS1
namespace E2E.S2.Sp.Sz
open MM Fields Classical Skel Skel.Prog E2E E2E.RO E2E.PG E2E.TS
open E2E.TR (GK SB Sh Rec PRec Sl toG)
open E2E.TR.En (places_le)
attribute [local irreducible] unifT
variable {K : Kem1} {α β : Type} {cd : Codec} {U : Setup} {cap : Caps} {np nk cm : Nat}

structure MB (P : α → Prop) (T : TS.M K α) (n : Nat) : Prop where
  out : ∀ x, BI cs (fun r => P r.1) (T x) n
theorem MB.ret {P : α → Prop} {v : α} {n : Nat} (h : P v) : MB (K := K) P (.ret v) n := ⟨fun _ => h⟩
theorem MB.fail {P : α → Prop} {n : Nat} : MB (K := K) P .fail n := ⟨fun _ => bi_fail _⟩
theorem MB.mono {P : α → Prop} {T : TS.M K α} {n m : Nat} (h : MB P T n) (e : n ≤ m) : MB P T m := ⟨fun x => (h.out x).mono e⟩
theorem MB.bind {P : α → Prop} {P' : β → Prop} {T : TS.M K α} {f : α → TS.M K β} {n m : Nat} (h : MB P T n)
    (hf : ∀ v, P v → MB P' (f v) m) : MB P' (T.bind f) (n + m) := ⟨fun x => BI.bind (h.out x) fun r hr => (hf r.1 hr).out r.2⟩
theorem MB.then {P' : β → Prop} {T : TS.M K α} {f : α → TS.M K β} {m : Nat} (h : MB tt T 0) (hf : ∀ v, MB P' (f v) m) :
    MB P' (T.bind f) m := (h.bind fun v _ => hf v).mono (by omega)
theorem MB.ite {P : α → Prop} {p : Prop} [Decidable p] {T T' : TS.M K α} {n : Nat} (h : p → MB P T n) (h' : ¬ p → MB P T' n) :
    MB P (if p then T else T') n := by
  split
  · exact h ‹_›
  · exact h' ‹_›
theorem MB.get {P : α → Prop} {k : ISt K → TS.M K α} {n : Nat} (h : ∀ s, MB P (k s) n) : MB P (.get k) n := ⟨fun x => (h x.1).out x⟩
theorem MB.last {P : α → Prop} {P' : β → Prop} {T : TS.M K α} {f : α → TS.M K β} {n : Nat} (h : MB P T n)
    (hf : ∀ v, P v → MB P' (f v) 0) : MB P' (T.bind f) n := h.bind hf
theorem MB.seq {P : α → Prop} {P' : β → Prop} {T : TS.M K α} {f : α → TS.M K β} {n k : Nat} (m : Nat) (h : MB P T n)
    (e : n + m ≤ k) (hf : ∀ v, P v → MB P' (f v) m) : MB P' (T.bind f) k := (h.bind hf).mono e
theorem mb_gam (k : GK K) : MB tt (gam k) 1 := ⟨fun _ => ⟨Nat.le_refl _, fun r => by cases r <;> first | trivial | exact bi_fail _⟩⟩
theorem mb_free (k : GK K) : MB tt (free k) 0 := ⟨fun _ => ⟨Nat.le_refl _, fun _ => trivial⟩⟩
theorem mb_learn (k : GK K) (v : Big) : MB tt (learn k v) 0 := ⟨fun _ => ⟨Nat.le_refl _, fun _ => trivial⟩⟩
theorem mb_look (k : GK K) : MB tt (look' k) 1 := .ite (fun _ => mb_gam k) fun _ => (mb_free k).then fun _ => mb_gam k
theorem mb_idlP {pl} {q : Cmd} : MB (K := K) tt (idlP pl q) 0 := ⟨fun _ =>
  ⟨Nat.le_refl _, fun r => by cases r <;> first | trivial | exact bi_fail _⟩⟩
theorem mb_idl {q : Cmd} : MB (K := K) tt (idl q) 0 := mb_idlP.last fun _ _ => .ret trivial
theorem mb_idlMsg {pl} {q : Cmd} : MB (K := K) tt (idlMsg pl q) 0 := mb_idlP.last fun v _ => by split; exact .ret trivial; exact .fail
theorem mb_eachM {f : α → TS.M K β} {n : Nat} (h : ∀ v, MB tt (f v) n) : ∀ l : List α, MB tt (eachM f l) (n * l.length)
  | [] => .ret trivial
  | v :: l => ((h v).bind fun _ _ => (mb_eachM h l).last fun _ _ => .ret trivial).mono (by
      rw [List.length_cons, Nat.mul_succ]; omega)
theorem mb_each0 {f : α → TS.M K β} (h : ∀ v, MB tt (f v) 0) (l : List α) : MB tt (eachM f l) 0 := (mb_eachM h l).mono (by simp)
theorem mb_each1 {f : α → TS.M K β} (h : ∀ v, MB tt (f v) 1) {l : List α} {b : Nat} (hl : l.length ≤ b) : MB tt (eachM f l) b :=
  (mb_eachM h l).mono (by omega)
theorem locImpl_bud (sh) (x : SB K) (q : BQ K) : BI cs tt (locImpl cd nk cm sh x q) (2 * q.isCall) := by
  have asBox : ∀ q : BQ K, 1 ≤ q.isCall → BI cs tt (Prog.ask (TS.SQ.box x q) fun a : TS.SA K => (match a with | .res r => .ret r | _ => Prog.fail :
      Prog (TS.SQ K) (TS.SA K) (BA K × SB K))) (2 * q.isCall) :=
    fun q h => ⟨by show q.isCall + 1 ≤ _; omega, fun a => by cases a <;> first | trivial | exact bi_fail _⟩
  have g : ∀ (k : GK K) (f : Big → BA K), BI cs tt (((gam k).bind fun z => .ret (f z)) x) 2 := fun k f =>
    (((mb_gam k).last (P' := tt) fun _ _ => .ret trivial).out x).mono (by omega)
  have g' : ∀ (k : GK K) (f : Big → BA K), BI cs tt (((look' k).bind fun z => .ret (f z)) x) 2 := fun k f =>
    (((mb_look k).last (P' := tt) fun _ _ => .ret trivial).out x).mono (by omega)
  unfold locImpl
  split
  · exact ((mb_idl.last (P' := tt) fun v _ => by split; exact .ret trivial; exact .fail).out x).mono (Nat.zero_le _)
  · exact bi_ite (fun _ => g' ..) fun _ => asBox _ le1
  · exact bi_ite (fun _ => g' ..) fun _ => asBox _ le1
  · exact bi_ite (fun _ => asBox _ le1) fun _ => bi_ite (fun _ => g ..) fun _ => trivial
  · next h _ _ _ =>
    refine asBox q ?_
    cases q <;> first | exact absurd rfl (h _) | (simp only [BQ.isCall]; omega)
theorem mb_loc {σ : Sh K} {P : α → Prop} {T : BP K α} {n : Nat} (h : C P T n) : MB P (loc cd nk cm σ T) (2 * n) := by
  induction T generalizing n with
  | ret v => exact ⟨fun _ => h⟩
  | coin d k ih => exact ⟨fun x c hc => (ih c (h c hc)).out x⟩
  | ask q k ih =>
    refine ⟨fun x => ?_⟩
    have h1 := h.1
    refine (BI.bind (locImpl_bud σ.shown x q) fun r _ => (ih r.1 (h.2 r.1)).out r.2).mono ?_
    omega

def Ok (σ : Sh K) : Prop := WI σ.w.procs ∧ (∀ e ∈ σ.frecs, e.2.2.S.length ≤ 128) ∧ WI σ.two ∧
  (∀ e ∈ σ.recs, PI e.2.P ∧ e.2.tl.length ≤ 256) ∧ ∀ e ∈ σ.precs, PI e.2.P
abbrev Gd (T : SP K) (n : Nat) : Prop := MB (fun r => Ok r.2) T n
theorem mb_sTags (P : RProc K) (th) {tl} (v) (h : tl.length ≤ 256) : MB tt (sTags U P th tl v) 256 :=
  .get fun _ => (mb_each1 mb_gam (by rw [List.length_map]; exact h)).last fun _ _ => .ret trivial
theorem mb_readS (s : ISt K) (rid) {calls} (h : calls.length ≤ 2 ^ 14) : MB tt (readS s rid calls) (2 ^ 15) := by
  unfold readS
  exact MB.seq (2 ^ 14) (mb_each1 (fun e => mb_look _) h) (by omega) fun _ _ => (mb_each1 (fun e => mb_look _) h).last fun _ _ => .ret trivial
theorem mb_fetchK (s : ISt K) {P : RProc K} (hP : PI P) (rid) : MB tt (fetchK U s P rid) (2 ^ 15) :=
  mb_readS s rid (Nat.le_trans (List.length_filter_le ..) (fcalls_le U hP))
theorem mb_teach (σ : Sh K) (v l) : MB tt (teach σ v l) 0 :=
  (mb_each0 (fun e => by split; exact mb_learn ..; exact .fail) _).then fun _ => .ret trivial
variable {σ : Sh K} (hs : Ok σ) {h : Nat} {P : RProc K} (hP : PI P)
include hs
theorem mb_join {P : RProc K} (hP : PI P) (rid : Y) : MB Ok (join U cap σ P rid) (2 ^ 15) :=
  .ite (fun _ => .ret hs) fun _ => .get fun _ => MB.then (.ite (fun _ => .ret trivial) fun _ => mb_idl) fun _ => mb_idl.then fun _ => by
    split
    · exact (mb_fetchK _ hP _).last fun _ _ => mb_idl.then fun _ => .ret hs
    · exact .fail
theorem mb_burn1 (rid : Y) (j : Id) : MB Ok (burn1 U cap rid σ j) (2 ^ 15) := by
  unfold burn1; split
  · exact .fail
  · next P e =>
    refine (mb_join hs (hs.2.2.1 P (List.mem_of_find?_eq_some e)) _).last fun τ hτ => mb_idl.then fun _ => ?_
    split
    · exact .get fun _ => (mb_teach ..).then fun _ => .ret hτ
    · exact .fail
omit hs in
theorem mb_burnAll (rid : Y) : ∀ (l : List Id) (σ : Sh K), Ok σ → MB Ok (burnAll U cap rid l σ) (2 ^ 15 * l.length)
  | [], _, hs => .ret hs
  | j :: l, _, hs => MB.seq (2 ^ 15 * l.length) (mb_burn1 hs rid j) (by rw [List.length_cons]; omega) (mb_burnAll rid l)
theorem mb_burn (rid : Y) {hd : Head} (hl : hd.S.length ≤ 128) : MB Ok (burn U cap σ rid hd) (2 ^ 23) :=
  .ite (fun _ => .ret hs) fun _ => .ite (fun _ => .fail) fun _ => MB.seq 0 (mb_burnAll rid _ σ hs) (by
    have e : ((U.par hd).hon (U.par hd).places).length ≤ 256 := Nat.le_trans (List.length_filter_le ..) (places_le U hl)
    omega) fun _ hr => .ret hr
theorem mb_advance (n : KN K) {ρ : Rec K} (hρ : PI ρ.P) (ht : ρ.tl.length ≤ 256) :
    MB (fun r => Ok r.2) (advance U cap σ n ρ) (2 ^ 16) := by
  unfold advance
  refine MB.seq (P := fun u : Msg × Sh K => Ok u.2) (n := 2 ^ 15 + 64) 256 ?_ (by omega) fun _ hu =>
    (mb_sTags _ _ _ ht).last fun _ _ => MB.then ⟨fun _ => trivial⟩ fun _ => .ret hu
  split
  · exact .ret hs
  · refine .ite (fun _ => .fail) fun _ => .ite (fun _ => .ite (fun _ => .fail) fun _ => MB.last (P := tt) ?_ fun _ _ => .ret hs) fun _ => ?_
    · exact .get fun _ => (mb_readS _ _ (Nat.le_trans (List.length_filter_le ..) (fcalls_le U hρ))).bind fun _ _ => (mb_each1 (fun _ => mb_look _) (by
        unfold TR.planD; rw [List.length_map, List.length_zipIdx]; exact hρ.2.2.2.2)).last fun _ _ => .ret trivial
    · exact MB.seq 0 (mb_join (by exact hs) hρ _) (by omega) fun τ hτ => .get fun _ => mb_idlMsg.then fun _ =>
        MB.then (.ite (fun _ => .ret trivial) fun _ => mb_teach ..) fun _ => .ret hτ
theorem mb_launch {hd k nm κ} : MB Ok (launch U cap σ hd k nm κ) 0 :=
  .ite (fun _ => .ret hs) fun _ => .ite (fun _ => .fail) fun _ => MB.then (mb_each0 (fun j =>
    MB.then (by unfold grant; dsimp only; split <;> exact mb_idl) fun _ => mb_idl) _) fun _ => .ret hs
theorem mb_phaseMsg {i κ r x} : MB (fun u => Ok u.2) (phaseMsg σ i κ r x) 0 := by
  unfold phaseMsg; split
  · exact .ret hs
  · exact mb_idlMsg.then fun _ => .ret hs
theorem mb_padvance (n : KN K) {ρ : PRec K} (hρ : PI ρ.P) : MB (fun r => Ok r.2) (padvance U cap σ n ρ) 256 :=
  MB.seq 256 (mb_launch hs) (by omega) fun _ hτ => MB.seq 256 (mb_phaseMsg hτ) (by omega) fun _ hu =>
    (mb_sTags _ _ _ (toG_le U hρ _)).last fun _ _ => MB.then ⟨fun _ => trivial⟩ fun _ => .ret hu
theorem mb_before (w : Wt) (n : KN K) : MB Ok (TS.before U cap σ w n) (2 ^ 23) := by
  rcases w with _ | _ | _ <;> simp only [TS.before] <;> split
  · next ρ e => exact MB.seq 0 (mb_padvance hs _ (hs.2.2.2.2 _ (mem_look e))) (by omega) fun _ hr => .ret hr
  · exact .fail
  · next ρ e =>
    have a := hs.2.2.2.1 _ (mem_look e)
    exact MB.seq 0 (mb_advance hs _ a.1 a.2) (by omega) fun _ hr => .ret hr
  · exact .fail
  · next e he => exact mb_burn hs _ (hs.2.1 _ (mem_look he))
  · exact .fail
omit hs in
theorem mb_vtags (P : RProc K) (y : Y) (w : Wt) (l : List Id) (σ : Sh K) (hs : Ok σ) :
    MB (fun r => Ok r.2) (sVtags cd U cap nk cm P y w l σ) (2 ^ 24 * l.length) := by
  induction l generalizing σ with
  | nil => exact .ret hs
  | cons j l ih =>
    refine .get fun s => MB.seq (P := Ok) (n := 2 ^ 23) (2 + 2 ^ 24 * l.length) ?_ (by rw [List.length_cons]; omega) fun σ' h' =>
      (mb_loc (c_getBig (n := 1) (by exact le1))).bind fun _ _ => (ih σ' h').last fun _ hr => .ret hr
    split
    · exact .ret hs
    · exact mb_before hs ..
    · exact .fail
theorem g_emit {ρ : Rec K} {ph : Msg} {l} (hρ : PI ρ.P) (ht : ρ.tl.length ≤ 256) (hl' : l.length ≤ 32) :
    Gd (sEmit cd U cap nk cm σ h ρ ph l) (2 ^ 33) := by
  have hl := peers_le U hρ.1 ρ.P.i (ρ.P.round + 1)
  unfold sEmit
  refine MB.seq (2 ^ 32 + 2 ^ 17) (mb_loc (c_hashes _ _ _ (by split; exact hl; exact Nat.zero_le _))) (by omega) fun _ _ =>
    MB.seq (2 ^ 17) (mb_vtags ρ.P _ false _ σ hs) (by omega) fun r hr =>
    MB.seq (2 ^ 16 + 68) (mb_loc (c_getH (n := 257) (by simp only [BQ.isCall, List.length_map]; omega))) (by omega) fun sk _ =>
      .get fun s => ?_
  have hw : ∀ (p : Prop) [Decidable p] (n : KN K) (ρ' : Rec K), PI ρ'.P → ρ'.tl.length ≤ 256 →
      Ok (if p then r.2 else { r.2 with recs := (n, ρ') :: r.2.recs }) := fun p _ n ρ' a b => by
    split
    · exact hr
    · exact ⟨hr.1, hr.2.1, hr.2.2.1, fun e he => (List.mem_cons.1 he).elim (fun q => q ▸ ⟨a, b⟩) (hr.2.2.2.1 e), hr.2.2.2.2⟩
  refine MB.bind (P := fun u : Inner × Sh K => Ok u.2) ?_ fun u hu =>
    (mb_loc (c_getBytes (n := 34) (by simp only [BQ.isCall]; omega))).last fun _ _ => .ret ⟨hu.1.set h hρ, hu.2⟩
  refine .ite (fun _ => .ret (hw _ _ _ hρ ht)) fun _ => ?_
  split
  · exact .ret (hw _ _ _ hρ ht)
  · exact mb_advance (by exact hw _ _ _ hρ ht) _ (by exact hρ) (by exact ht)
theorem mb_once {rid i x} : MB Ok (once σ rid i x) 0 := .ite (fun _ => .ret hs) fun _ => mb_idl.then fun _ => .ret hs
include hP
theorem g_fin {rid} : Gd (sFin cd U cap nk cm σ h P rid) (2 ^ 33) := by
  unfold sFin
  refine .ite (fun _ => .ret hs) fun c => ?_
  have hl : ((U.par P.hd).places.filter (· ≠ P.i)).length ≤ 256 := Nat.le_trans (List.length_filter_le ..) (places_le U hP.1)
  refine MB.seq (2 ^ 32 + 2 ^ 24) (mb_loc (c_hashes _ _ _ hl)) (by omega) fun _ _ =>
    MB.seq (2 ^ 24) (mb_vtags P _ true _ σ hs) (by omega) fun r hr =>
    MB.seq (2 ^ 23 + 644) (mb_loc (c_getH (n := 257) (by simp only [BQ.isCall, List.length_map]; omega))) (by omega) fun sk _ =>
      .get fun s => ?_
  have hw : Ok { r.2 with frecs := (s.name sk, rid, P.hd) :: r.2.frecs } :=
    ⟨hr.1, fun e he => (List.mem_cons.1 he).elim (fun q => q ▸ hP.1) (hr.2.1 e), hr.2.2⟩
  have a := hP.2.2.2.1
  have b := hP.2.2.2.2
  exact MB.bind (P := Ok) (.ite (fun _ => .ret hw) fun _ => mb_burn hw _ hP.1) fun u hu =>
    (mb_loc (c_getBytes (n := 322) (by simp only [BQ.isCall, List.length_append, List.length_map]; omega))).last fun _ _ =>
      .ret ⟨hu.1.set h hP, hu.2⟩
theorem g_no (j : Option Id) (n : Nat) : Gd (sNo σ h P j) n := .ret ⟨hs.1.set h hP, hs.2⟩
theorem g_ok {v} {k : (Id → Vec) → SP K} {n : Nat} (hk : ∀ e, Gd (k e) n) : Gd (sOk σ h P v k) n := by
  cases v
  · exact g_no hs hP none n
  · exact g_no hs hP (some _) n
  · exact hk _
theorem g_receive {x sum rc} {k : Common → Y → Vec → SP K} {n : Nat} (hk : ∀ c t v, Gd (k c t v) n) :
    Gd (sReceive cd U nk cm σ h P x sum rc k) (6 + n) := by
  unfold sReceive
  refine MB.seq (4 + n) (mb_loc (c_getBig (n := 1) (by exact le1))) (by omega) fun _ _ =>
    MB.seq (2 + n) (mb_loc (n := 1) (P := tt) (bi_ite (fun _ => trivial) fun _ => c_getBit (by exact le1))) (by omega) fun _ _ =>
    .ite (fun _ => g_no hs hP ..) fun _ => ?_
  exact (mb_loc (c_hashP _)).bind fun _ _ => .get fun _ => hk ..
theorem g_echo {th nm sent len x} {k : (Id → Vec) → Priv → SP K} {n : Nat} (hk : ∀ v p, Gd (k v p) n) :
    Gd (sEcho cd U nk cm σ h P th nm sent len x k) (512 + n) :=
  (mb_loc (c_checks _ _ _ _ _ _ (G_le U hP))).bind fun _ _ => .ite (fun _ => g_no hs hP ..) fun _ => g_ok hs hP fun _ => hk ..
theorem g_spread {th nm sent x} {k : (Id → Vec) → Priv → SP K} {n : Nat} (hk : ∀ v p, Gd (k v p) n) :
    Gd (sSpread cd U nk cm σ h P th nm sent x k) (512 + n) :=
  (mb_loc (c_checks _ _ _ _ _ _ (G_le U hP))).bind fun _ _ => .ite (fun _ => g_no hs hP ..) fun _ => g_ok hs hP fun _ => hk ..
theorem g_write {rid cs k x} : Gd (sWrite cd U cap nk cm σ h P rid cs k x) (2 ^ 33) :=
  MB.seq (2 ^ 33) (mb_once hs) (by omega) fun _ hr => g_emit (by exact hr) (by exact hP) (toG_le U hP _) (Nat.zero_le _)
theorem g_last {rid x sum rc} : Gd (sLast cd U nk cm σ h P rid x sum rc) (6 + (512 + 0)) :=
  g_receive hs hP fun _ _ _ => g_echo hs hP fun _ _ => by
    split
    · exact MB.last (P := Ok) (.ite (fun _ => .ret hs) fun _ => mb_idl.then fun _ => .ret hs) fun _ hr => .ret ⟨hr.1.set h hP, hr.2⟩
    · exact .fail

end E2E.S2.Sp.Sz
