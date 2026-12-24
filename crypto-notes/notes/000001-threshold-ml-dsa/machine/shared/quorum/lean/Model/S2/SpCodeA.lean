import Model.S2.SpBase
import Model.TR.BxE
namespace E2E.S2.Sp
set_option linter.unusedSectionVars false
open MM Fields Classical Skel E2E.RO
open E2E.TR (GK SB Sh hid isVal kst AllQ)
variable {K : Kem1} [Tb K] {cd : Codec} {nk cm : Nat} {α β : Type}

theorem Bis.bind {A B} {P P'} (h : Bis (α := α) cd nk cm A B P P') {f : α × SB K → Prog (TR.SQ K) (TR.SA K) (β × SB K)}
    {f' : α × SB K → Prog (TS.SQ K) (TS.SA K) (β × SB K)}
    (hf : ∀ a A B x y, Wr A B x y → Bis cd nk cm A B (f (a, x)) (f' (a, y))) : Bis cd nk cm A B (P.bind f) (P'.bind f') := by
  induction h with
  | ret a w => exact hf a _ _ _ _ w
  | ask q _ ih => exact .ask q ih
  | coin d _ ih => exact .coin d ih
  | box q w o _ ih => exact .box q w o ih
theorem Bis.fail {A B} : Bis (K := K) (α := α) cd nk cm A B Prog.fail Prog.fail := .coin Dist.zero fun b => b.elim
theorem Bis.ite {A B} {c c' : Prop} [Decidable c] [Decidable c'] (e : c ↔ c') {a b a' b'}
    (h : c → Bis (K := K) (α := α) cd nk cm A B a a') (h' : ¬ c → Bis cd nk cm A B b b') :
    Bis cd nk cm A B (if c then a else b) (if c' then a' else b') := by
  by_cases z : c
  · rw [if_pos z, if_pos (e.1 z)]; exact h z
  · rw [if_neg z, if_neg fun y => z (e.2 y)]; exact h' z

structure Rel (cd : Codec) (nk cm : Nat) (T : TR.M K α) (T' : TS.M K α) : Prop where
  out : ∀ A B x y, Wr A B x y → Bis cd nk cm A B (T x) (T' y)
def wp (b : ISt K) (p : Table (GK K) Big) : ISt K := { b with priv := p }
def Agr (b : ISt K) (p : Table (GK K) Big) : Prop := ∀ k : GK K, ¬ isW k.2 → look p k = look b.priv k
namespace Rel
theorem ret {a a' : α} (e : a = a') : Rel (K := K) cd nk cm (TR.M.ret a) (TS.M.ret a') := ⟨fun _ _ _ _ w => e ▸ .ret a w⟩
theorem fail : Rel (K := K) (α := α) cd nk cm TR.M.fail TS.M.fail := ⟨fun _ _ _ _ _ => .fail⟩
theorem bind {T : TR.M K α} {T' : TS.M K α} {f : α → TR.M K β} {f' : α → TS.M K β} (h : Rel cd nk cm T T')
    (hf : ∀ a, Rel cd nk cm (f a) (f' a)) : Rel cd nk cm (TR.M.bind T f) (TS.M.bind T' f') :=
  ⟨fun A B x y w => (h.out A B x y w).bind fun a A B x y w => (hf a).out A B x y w⟩
theorem get {k : ISt K → TR.M K α} {k' : ISt K → TS.M K α} (h : ∀ b p, Agr b p → Rel cd nk cm (k (wp b p)) (k' b)) :
    Rel cd nk cm (TR.M.get k) (TS.M.get k') := ⟨fun A B x y w => by
  have e : wp y.1 x.1.priv = x.1 := (congrArg Prod.fst w.1).symm
  have := (h y.1 x.1.priv w.2.1).out A B x y w
  rw [e] at this
  exact this⟩
theorem ite {c c' : Prop} [Decidable c] [Decidable c'] {a b : TR.M K α} {a' b' : TS.M K α} (e : c ↔ c')
    (h : c → Rel cd nk cm a a') (h' : ¬ c → Rel cd nk cm b b') : Rel cd nk cm (if c then a else b) (if c' then a' else b') := by
  by_cases z : c
  · rw [if_pos z, if_pos (e.1 z)]; exact h z
  · rw [if_neg z, if_neg fun y => z (e.2 y)]; exact h' z
theorem gam (k : GK K) : Rel cd nk cm (TR.gam k) (TS.gam k) := ⟨fun _ _ _ _ w =>
  .ask (.gam k) fun a => by cases a <;> first | exact .ret _ w | exact .fail⟩
theorem free (k : GK K) : Rel cd nk cm (TR.free k) (TS.free k) := ⟨fun _ _ _ _ w => .ask (.free k) fun _ => .ret _ w⟩
theorem learn (k : GK K) (v) : Rel cd nk cm (TR.learn k v) (TS.learn k v) := ⟨fun _ _ _ _ w => .ask (.learn k v) fun _ => .ret _ w⟩
theorem idlP (p c) : Rel (K := K) cd nk cm (TR.idlP p c) (TS.idlP p c) := ⟨fun _ _ _ _ w =>
  .ask (.idl p c) fun a => by cases a <;> first | exact .ret _ w | exact .fail⟩
theorem idl (c) : Rel (K := K) cd nk cm (TR.idl c) (TS.idl c) := (idlP [] c).bind fun _ => ret rfl
theorem idlMsg (p c) : Rel (K := K) cd nk cm (TR.idlMsg p c) (TS.idlMsg p c) := (idlP p c).bind fun a => by
  obtain ⟨a, r⟩ := a
  cases a with
  | out o => cases o <;> first | exact fail | exact ret (K := K) rfl
  | _ => exact fail
theorem eachM {f : α → TR.M K β} {f' : α → TS.M K β} (h : ∀ a, Rel cd nk cm (f a) (f' a)) :
    ∀ l, Rel cd nk cm (TR.eachM f l) (TS.eachM f' l)
  | [] => ret rfl
  | a :: l => (h a).bind fun _ => (eachM h l).bind fun _ => ret rfl
theorem look' (k : GK K) : Rel cd nk cm (TR.look' k) (TS.look' k) := ite Iff.rfl (fun _ => gam k) fun _ => (free k).bind fun _ => gam k
theorem patch (n m) : Rel (K := K) cd nk cm (TR.patch n m) (TS.patch n m) := ⟨fun _ _ x y w => by
  refine .ret () ⟨?_, w.2⟩
  obtain ⟨p, rfl⟩ : ∃ p, x = (wp y.1 p, y.2) := ⟨_, w.1⟩
  rfl⟩
end Rel

theorem locImpl_bis (sh) {A B} {x y : SB K} (w : Wr A B x y) {q : BQ K} (o : OkQ q) :
    Bis cd nk cm A B (TR.locImpl cd nk cm sh x q) (TS.locImpl cd nk cm sh y q) := by
  have sm0 : Bis cd nk cm A B (.coin (kst K cd nk cm x q) .ret)
      (.ask (.box y q) fun a => match a with | .res r => .ret r | _ => Prog.fail) := .box q w o fun a _ _ _ _ w' => .ret a w'
  have g : ∀ (k : GK K) (f : Big → BA K), Bis cd nk cm A B (((TR.gam k).bind fun z => .ret (f z)) x) (((TS.gam k).bind fun z => .ret (f z)) y) :=
    fun k _ => ((Rel.gam k).bind fun _ => .ret rfl).out A B x y w
  have g' : ∀ (k : GK K) (f : Big → BA K), Bis cd nk cm A B (((TR.look' k).bind fun z => .ret (f z)) x) (((TS.look' k).bind fun z => .ret (f z)) y) :=
    fun k _ => ((Rel.look' k).bind fun _ => .ret rfl).out A B x y w
  obtain ⟨p, rfl⟩ : ∃ p, x = (wp y.1 p, y.2) := ⟨_, w.1⟩
  cases q with
  | hash b =>
    simp only [TR.locImpl, TS.locImpl]
    refine Rel.out (Rel.bind (Rel.idl (.hash b)) fun a => ?_) A B _ y w
    cases a <;> first | exact .ret rfl | exact .fail
  | ro c =>
    cases c with
    | pub c => exact sm0
    | key v c => exact .ite Iff.rfl (fun _ => g' _ _) fun _ => sm0
  | eval h c => exact .ite Iff.rfl (fun _ => g' _ _) fun _ => sm0
  | check h c n tag => exact .ite Iff.rfl (fun _ => sm0) fun _ => g _ _
  | _ => exact sm0
theorem Rel.loc (σ : Sh K) {T : BP K α} (h : AllQ OkQ T) : Rel cd nk cm (TR.loc cd nk cm σ T) (TS.loc cd nk cm σ T) := by
  refine ⟨fun A B x y w => ?_⟩
  induction T generalizing A B x y with
  | ret a => exact .ret a w
  | coin d k ih => exact .coin d fun b => ih b (h b) A B x y w
  | ask q k ih => exact (locImpl_bis σ.shown w h.1).bind fun a A B x y w => ih a (h.2 a) A B x y w

section
variable (b : ISt K) (p : Table (GK K) Big)
theorem w_name : (wp b p).name = b.name := rfl
theorem w_bytes : (wp b p).bytes = b.bytes := funext fun n => by cases n <;> rfl
theorem w_pend : (wp b p).pend = b.pend := rfl
theorem w_readS : TR.readS (wp b p) = TR.readS b := rfl
theorem w_fetchK (U) : TR.fetchK U (wp b p) = TR.fetchK U b := rfl
theorem w_kix (a) : TR.kix a (wp b p) = TR.kix a b := rfl
theorem w_planS (U a) : TR.planS U a (wp b p) = TR.planS U a b := rfl
theorem w_planD : TR.planD (wp b p) = TR.planD b := rfl
theorem w_planB : TR.planB (wp b p) = TR.planB b := rfl
theorem w_withAlt (U a) : TR.withAlt U a (wp b p) = TR.withAlt U a b := rfl
theorem w_lastEnt (σ) : TR.lastEnt σ (wp b p) = TR.lastEnt σ b := rfl
theorem w_early : TR.early (wp b p) = TR.early b := rfl
variable {b p}
theorem due_congr {s t : ISt K} (e1 : s.names = t.names) (e2 : s.opened = t.opened)
    (e3 : ∀ n j i th w, look s.priv (n, .vtag j i th w) = look t.priv (n, .vtag j i th w)) : s.due = t.due := by
  have hb : s.bytes = t.bytes := funext fun n => by cases n <;> first | rfl | (show look s.opened _ = look t.opened _; rw [e2])
  unfold ISt.due ISt.Known
  simp only [e1, hb, e3]
  congr 2
  funext n
  cases n <;> first | rfl | exact decide_eq_decide.2 Iff.rfl
theorem w_dueAt (h : Agr b p) (n i j y w) : TR.dueAt (wp b p) (n, .vtag i j y w) = TR.dueAt b (n, .vtag i j y w) := by
  unfold TR.dueAt
  have e : look (wp b p).priv (n, .vtag i j y w) = look b.priv (n, .vtag i j y w) := h _ id
  rw [e]
  refine ite_congr rfl (fun _ => due_congr rfl rfl fun m a c t u => ?_) fun _ => rfl
  show look (_ :: p) _ = look (_ :: b.priv) _
  simp only [look]
  rw [h (m, .vtag a c t u) id]
theorem w_newAlts (h : Agr b p) (U a) : TR.newAlts U a (wp b p) = TR.newAlts U a b := by
  have e : ∀ dr e per, look (wp b p).priv (dr, .nonce e per) = look b.priv (dr, .nonce e per) := fun _ _ _ => h _ id
  have t : TR.TrueCt (wp b p) = TR.TrueCt b := by
    funext tk y j i q ct
    unfold TR.TrueCt
    simp only [e]; rfl
  funext P rid ns cts
  unfold TR.newAlts
  rw [t]; rfl
end

macro "okq" : tactic => `(tactic| repeat' (first
  | exact trivial | exact AllQ.fail | exact id
  | with_reducible refine AllQ.bind ?_ fun _ => ?_ | with_reducible refine AllQ.map ?_ _ | with_reducible refine AllQ.each fun _ _ => ?_
  | with_reducible refine AllQ.getY ?_ | with_reducible refine AllQ.getBig ?_ | with_reducible refine AllQ.getH ?_
  | with_reducible refine AllQ.getBit ?_ | with_reducible refine AllQ.getBytes ?_ | with_reducible refine AllQ.getCt ?_
  | with_reducible refine AllQ.getEk ?_ | with_reducible refine AllQ.note ?_ | with_reducible refine AllQ.hashP ?_
  | with_reducible refine AllQ.liftB (fun _ => ?_) _ | split | dsimp only))
theorem ok_keysUp (U cap) (s : RWorld K) (P ns cts rc) : AllQ OkQ (keysUp U cap s P ns cts rc) := by unfold keysUp; okq
theorem ok_binds (U) (P : RProc K) (rid th rk) : AllQ OkQ (binds U P rid th rk) := by unfold binds; okq
theorem ok_checks (pk i th nm snd e tags) : AllQ (OkQ (K := K)) (checks pk i th nm snd e tags) := by unfold checks; okq
theorem ok_hashes (P : RProc K) (y w G) : AllQ OkQ (tagHashes P y w G) := by unfold tagHashes; okq
theorem ok_newSeed (P : RProc K) (th r) : AllQ OkQ (TR.newSeed P th r) := by unfold TR.newSeed; okq
theorem ok_innerWord (R) (P : RProc K) (rid r w) : AllQ OkQ (innerWord R P rid r w) := by unfold innerWord; okq
theorem ok_runChecks (R) (P : RProc K) (r x) : AllQ OkQ (runChecks R P r x) := by
  unfold runChecks; split
  · split
    · exact ok_checks ..
    · trivial
  · trivial
theorem ok_rhello (U) (s : RWorld K) (p hd name per seed) : AllQ OkQ (rhello U s p hd name per seed) := by unfold rhello; okq
theorem ok_rhanded (U) (s : RWorld K) (h P tags) : AllQ OkQ (rhanded U s h P tags) := by unfold rhanded; okq
theorem ok_runHash (k rid a b) : AllQ (OkQ (K := K)) (runHash k rid a b) := by unfold runHash; okq
theorem ok_agrees (k st) : AllQ (OkQ (K := K)) (agrees k st) := by unfold agrees runHash; okq
theorem ok_notes (pk cx me who G) : AllQ (OkQ (K := K)) (notes pk cx me who G) := by unfold notes; okq
theorem ok_vouched (pk f cx me i G sl) : AllQ (OkQ (K := K)) (vouched pk f cx me i G sl) := by unfold vouched; okq
theorem ok_ite {p : Prop} [Decidable p] {T T' : BP K α} (h : AllQ OkQ T) (h' : AllQ OkQ T') : AllQ OkQ (if p then T else T') := by
  split <;> assumption
theorem ok_hear (b : ISt K) (U) (s : RWorld K) (p name x) : AllQ OkQ (rhearBy (TR.agreesS b) U s p name x) := by
  have ag : ∀ k st, AllQ OkQ (TR.agreesS b k st) := fun k st => by
    unfold TR.agreesS; split
    · exact ok_ite (ok_agrees ..) trivial
    · exact ok_agrees ..
  have pr : ∀ k st, AllQ (OkQ (K := K)) (printed k st) := fun k st => (ok_runHash ..).map _
  have hp : ∀ c, AllQ (OkQ (K := K)) (hashP c) := fun c => AllQ.hashP trivial
  unfold rhearBy; split
  case h_2 => trivial
  refine ok_ite ?_ trivial
  cases x with
  | row => exact (AllQ.each fun _ _ => (ok_runHash ..).map _).bind fun _ => (hp _).bind fun _ => (hp _).bind fun _ => (ok_notes ..).map _
  | accuse st tk =>
    refine ok_ite trivial (AllQ.bind ?_ fun _ => ok_ite trivial ((ag ..).bind fun _ => ok_ite trivial ((pr ..).bind fun _ => ok_ite trivial
      ((hp _).bind fun _ => (hp _).bind fun _ => (ok_notes ..).map _))))
    unfold ticketed; split
    · exact AllQ.getBit id
    · trivial
  | witness i j dg t => exact ok_ite trivial ((hp _).bind fun _ => (AllQ.getBit id).bind fun _ => ok_ite trivial ((ok_notes ..).map _))
  | «show» st sl =>
    exact ok_ite trivial ((hp _).bind fun _ => (hp _).bind fun _ => (ok_vouched ..).bind fun _ => ok_ite trivial ((pr ..).bind fun _ =>
      ok_ite trivial ((ag ..).bind fun _ => ok_ite trivial ⟨trivial, fun a => by cases a <;> trivial⟩)))
  | held i dg sl => exact ok_ite trivial ((hp _).bind fun _ => (ok_vouched ..).map _)

end E2E.S2.Sp
