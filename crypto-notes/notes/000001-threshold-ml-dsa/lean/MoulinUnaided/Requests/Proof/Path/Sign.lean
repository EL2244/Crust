import MoulinUnaided.Requests.Proof.Path.Keygen
import MoulinUnaided.Proof.Lists.RelayRun
/-! # A batch, an attempt and the coordinator's last step, and the later rounds as paths -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests.Played
open MoulinUnaided.Lists (τ' rounds' State wide)
open OneKey.Played
set_option linter.unusedSectionVars false
open Common Common.Threshold Common.Channels Moulin Finset Classical Function MoulinUnaided.Joined MoulinUnaided.Played Middle
open IdealSigner (Oracle)
open _root_.MoulinUnaided.Keyed (Fine sig)
open MoulinUnaided.Witness (set_set set_runs lift_zero)
open _root_.MoulinUnaided.Joined.Path (upto liftVec_neg phase_neg unpack_pack)
open MoulinUnaided.Lists (caught turns)
open MoulinUnaided.Lists.Relay (caught_eq catch_ora catch_act catch_send turns_pure sends_flat lookup_sent set_ne)
variable {T : Tools G₃} {σ : Streams T} {s g : ℕ → Fetched} {me : Fetched} {x : Draw} {ω : Table} {X : Batch} {i old sid : ℕ} {ok : Prop} {e : T.suite.Proof} {b : Prep}

variable (old sid s g x i) in
def bm (L : List In) : Machine := (m1 s g x i old sid).set 33 (Run.batch sid (bat x old) old (hold x) L)
variable (D : Auth) (dw : Slot → Fin 768 → Fp) (msg : Bytes)
variable (old sid s g x i) in
def lm : Machine := { (m1 s g x i old sid).set 33 none with loaded := update (m1 s g x i old sid).loaded sid (some ⟨bat x old, 33, old, hold x, D, dw⟩) }
theorem bm_step (L y) : (bm s g x i old sid L).step i 33 (.inr y) = (bm s g x i old sid L).batch i 33 sid (bat x old) old (hold x) (y :: L) := by
  simp only [Machine.step, bm, set_runs]
variable {p : Pick} (F : Fine ω x.A x.s msg p)
include F in
theorem b₀ {N} (ne : sid ≠ old) (may : b.may bad i sid (bat x old) false = some N) (was : b.drawn sid = some g) :
    Does ω i ok e ((OneKey.Played.held old s x i).step i 33 (.inl (.other (.batch sid old {0, 1} .small)))) b [] (((none, []), bm s g x i old sid []), b.give i sid false g,
      [.send (spot ⟨sid, bat x old, none, []⟩) ((g i).batch.first ((bat x old).weight Fp i • (s i).dealt.1)
        fun a => packed x.A ((g i).lifted ((bat x old).first i) .small a), 0)]) := by
  simp only [Machine.step, Machine.start, stored_0, Option.elim]
  refine On.bind (a := (some (g i), b.give i sid false g, [])) (On.map (a := (some (g i), b.give i sid false g, 0)) ?_ _) ?_
  · simp only [Prep.answer, may, was, Option.elim]; exact .pure _
  · refine Does.of_eq (p := (m1 s g x i old sid).batch i 33 sid (bat x old) old (hold x) []) rfl ?_
    rw [F.mat, got_1, show (m1 s g x i old sid).sh old = (s i).dealt.1 by simp [Machine.sh, stored_1, got_0 ne]]; rfl
theorem b₁ : Does ω i ok e ((bm s g x i old sid []).step i 33 (.inr (.loaded D dw))) b []
    (((none, []), bm s g x i old sid [.loaded D dw]), b, [.commit (spot ⟨sid, bat x old, none, [.loaded D dw]⟩) ((g i).batch.check D)]) := by
  rw [bm_step]; refine .of_eq rfl ?_
  rw [show (bm s g x i old sid []).got = (m1 s g x i old sid).got from rfl, got_1, bm, set_set]; rfl
theorem b₂ (y) : (bm s g x i old sid [y]).step i 33 (.inr .committed) =
    (bm s g x i old sid [y]).given (act (.release (Place.at ⟨sid, bat x old, none, [y]⟩))) (bm s g x i old sid [.committed, y]).quiet := by
  rw [bm_step, bm, bm, ← set_set (m1 s g x i old sid) 33 (Run.batch sid (bat x old) old (hold x) [y])
    (Run.batch sid (bat x old) old (hold x) [.committed, y])]; rfl
theorem b₃ (y : ok) (he : e.passes = some (spot ⟨sid, bat x old, none, [.loaded D dw]⟩)) :
    Does ω i ok e ((bm s g x i old sid [.committed, .loaded D dw]).step i 33 (.inr .go)) b []
      (((none, []), lm s g x i old sid D dw), b, [.passes (spot ⟨sid, bat x old, none, [.loaded D dw]⟩)]) := by
  rw [bm_step]; refine run_passes y he (.of_eq rfl ?_)
  rw [bm, set_set]; rfl
include F in
theorem g₁ (m : Machine) (pub W Z) (hW : unpack W + pubDigits .small x.A pub = 0)
    (hZ : Moulin.reduce Z + liftVec Size.small.lift₁ pub.1 0 = scale p.c (modq x.s.1)) :
    Does ω 0 ok e (m.gather 99 (keyOn x) msg .small pub W Z) b [] (((none, [.signature (sig x.A x.s p)]), m.set 99 none), b, []) := by
  refine does_law.2 (Witness.mem_of_eq ?_)
  refine (law_then (law_ora (g := ω) (fun _ _ => rfl) ..) _).trans ((law_then (law_digest (g := ω) (fun _ _ => rfl) ..) _).trans
    ((law_then (law_pick (g := ω) (fun _ _ => rfl) ..) _).trans ?_))
  rw [F.mat, hW, picked F]
  refine (law_then (law_plain (g := ω) (fun _ _ => rfl) (noDraw_assemble _ _ _ _ _ _ _) (plain_assemble _ _ _ _ _ _ _) _) _).trans ?_
  rw [key_snd F, eval_assemble (s := sig x.A x.s p) (by rw [hW, hZ, add_comm (scale p.c _), hints_rho, sig]) (F.valid x.sd.rho)]
  rfl
/-! ## The attempts of a request -/
variable (g x i old sid) in
/-- The batch is loaded in run 33, and the party holds its part of the batch and of the key. -/
structure Armed (M : Machine) : Prop where
  loaded : M.loaded sid = some ⟨bat x old, 33, old, hold x, D, dw⟩
  got : M.got sid false = g i
  sq : M.sq old = modq x.s.1
theorem Armed.set {M} (h : Armed g x i old sid D dw M) (r y) : Armed g x i old sid D dw (M.set r y) := ⟨h.loaded, h.got, h.sq⟩
abbrev tr (g : ℕ → Fetched) (x : Draw) (old i : ℕ) (a : Slot) : Attempt := (g i).attempt ((bat x old).first i) .small x.A a
abbrev single (x : Draw) (old sid : ℕ) (a : Slot) (L : List In) : Place := ⟨sid, bat x old, some (a, msg), L ++ [.loaded D dw]⟩
section
variable {D dw} {M : Machine} {r : ℕ} {a : Slot} (h : Armed g x i old sid D dw M)
include F h
theorem turn₀ (new : (sid, a) ∉ M.spent) : fixed ω (caught (M.step i r (.inl (.sign ⟨hold x, {0, 1}, msg, .attempt sid a⟩)))) =
    .pure ([.follow 33, .send (single D dw msg x old sid a []).at (Field.W.of ((tr g x old i a).openW ((bat x old).first i) (dw a)))],
      ({ M with spent := insert (sid, a) M.spent } : Machine).set r (Run.online sid a msg none [])) := by
  refine caught_eq (y := (none, [.release []])) ?_
  rw [show M.step i r (.inl (.sign ⟨hold x, {0, 1}, msg, .attempt sid a⟩)) = ({ M with spent := insert (sid, a) M.spent } : Machine).online i r sid a msg none [] from
    if_pos ⟨⟨_, h.loaded, rfl, rfl⟩, new⟩, Machine.online, show ({ M with spent := insert (sid, a) M.spent } : Machine).loaded sid = _ from h.loaded]
  refine (catch_ora ..).trans ((catch_act ..).trans (catch_send _ ?_ ..))
  rw [show ({ M with spent := insert (sid, a) M.spent } : Machine).got = M.got from rfl, h.got, F.mat]; rfl
theorem turn₁ {W} (hW : unpack W + (tr g x old i a).pub = 0) (run : M.runs r = some (.online sid a msg none [])) :
    fixed ω (caught (M.step i r (.inr (.W W)))) = .pure ([.send (single D dw msg x old sid a [.W W]).at (Field.v.of
      (∑ k, vCoef Size.small.row p.c D.1 k * (tr g x old i a).test k + if (bat x old).first i then vConst Size.small.row p.c D.1 else 0))],
      M.set r (Run.online sid a msg p [.W W])) := by
  refine caught_eq (y := (none, [])) ?_
  simp only [Machine.step, run]
  rw [Machine.online, h.loaded]
  refine (catch_ora ..).trans ((law_then (law_digest (fun _ _ => rfl) ..) _).trans ?_)
  simp only [Attempt.openV, LawfulMonad.bind_assoc, pure_bind]
  refine (law_then (law_pick (fun _ _ => rfl) ..) _).trans ?_
  rw [h.got, F.mat, show (bat x old).size = .small from rfl, hW, picked F]
  exact (catch_send _ rfl ..).trans rfl
theorem turn₂ {W v} (run : M.runs r = some (.online sid a msg (some p) [.W W])) : fixed ω (caught (M.step i r (.inr (.v v)))) =
    .pure ([.send (single D dw msg x old sid a [.v v, .W W]).at (Field.masked.of ((tr g x old i a).openCheck Size.small.row D.1 p.c (dw a) W v))],
      M.set r (Run.online sid a msg p [.v v, .W W])) := by
  refine caught_eq (y := (none, [])) ?_
  simp only [Machine.step, run]
  rw [Machine.online, h.loaded]
  refine (catch_ora ..).trans ((catch_send _ ?_ ..).trans rfl)
  rw [h.got, F.mat]; rfl
theorem turn₃ {W v y} (pad : (g i).pads.2 = 0) (run : M.runs r = some (.online sid a msg (some p) [.v v, .W W])) :
    fixed ω (caught (M.step i r (.inr (.sum y)))) = .pure ([.send (single D dw msg x old sid a [.sum y, .v v, .W W]).at
      (Field.z.of ((tr g x old i a).respond p.c ((bat x old).weight Fq i • modq x.s.1) y))], M.set r none) := by
  refine caught_eq (y := (none, [])) ?_
  simp only [Machine.step, run]
  rw [Machine.online, h.loaded]
  refine (catch_ora ..).trans ((catch_send _ ?_ ..).trans rfl)
  rw [h.got, F.mat, h.sq, pad, add_zero]; rfl
end
theorem runs_via {β γ : Type} {q : Prog Oracle Oracle.Answer β} {f : β → Lists.Party' γ} {y t r} (h : fixed ω q = .pure y)
    (h' : Runs ω i ok e (f y) b t r) : Runs ω i ok e (q.via (fun z => .ask (.inl (.inl z)) .ret) >>= f) b t r := by
  have e' {β : Type} (q : Prog Oracle Oracle.Answer β) (s) : (q.via fun z => (.ask (.inl (.inl z)) .ret : Lists.Party' _)).serve (own i ok e) s = (·, s) <$> q := by
    induction q with
    | ret => rfl
    | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
    | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
  rw [Runs, serve_seq, e', bind_map_left]
  exact OneKey.Played.On.bind (Witness.mem_of_eq h) h'
/-- The place of a round in which all listed attempts send. -/
abbrev joint (x : Draw) (old : ℕ) (o : Lists.Order) : rounds'.Pl := .inr ⟨o, o.list, bat x old, [.loaded D dw]⟩
/-- A round in which each listed attempt sends, after the acts pre. -/
theorem runs_round {M M' : Machine} {w o y nt a₁} {pre : List (Act rounds Val Moulin.F)} {k} {L : Slot → List In} {val : Slot → Val} (mem : a₁ ∈ o.list)
    (hp : pre = [] ∧ k = [] ∨ pre = [.follow 33] ∧ k = [.follow 1]) (len : ∀ a, (L a).length = o.view.length)
    (t : fixed ω (turns (fun a m => caught (m.step i (Lists.run 2 a) (y a))) o.list M) =
      .pure (o.list.flatMap fun a => (pre ++ [Act.send (single D dw msg x old sid a (L a)).at (val a)]).map (a, ·), M')) :
    Runs ω i ok e (Lists.round i 2 (M, w) o y nt) b [] (((none, nt), M', update w 2 o), b,
      k ++ [.send (site (joint D dw x old o)) (0, fun a => if a ∈ o.list then val a else 0)]) := by
  have s := sends_flat o.list (acts := fun a => pre ++ [Act.send (single D dw msg x old sid a (L a)).at (val a)])
    (snd := fun a => some (single D dw msg x old sid a (L a), val a)) fun a => by rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  have v := lookup_sent o.list fun a => some (single D dw msg x old sid a (L a), val a)
  have pl : Lists.placeOf o (o.list.filterMap fun a => (some (single D dw msg x old sid a (L a), val a)).map (a, ·)) = some (site (joint D dw x old o)) := by
    simp only [Option.map_some, List.filterMap_eq_map', Lists.placeOf, List.map_map, List.head?_map]
    cases e : o.list with
    | nil => rw [e] at mem; cases mem
    | cons a l => simp [site, joint, ← len a, comp_def, e]
  have fl : Lists.follows (o.list.flatMap fun a => (pre ++ [Act.send (single D dw msg x old sid a (L a)).at (val a)]).map (a, ·)) = if k = [] then none else some 1 := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Lists.follows, List.findSome?_eq_none_iff, List.mem_flatMap, if_true]
      rintro _ ⟨a, -, m⟩; cases List.mem_singleton.1 m; rfl
    · cases e : o.list with
      | nil => rw [e] at mem; cases mem
      | cons a l => rfl
  refine runs_via t ?_
  have w : (fun a => (((Lists.sends (o.list.flatMap fun a => (pre ++ [Act.send (D := Moulin.F) (single D dw msg x old sid a (L a)).at (val a)]).map (a, ·))).lookup a).map
      (·.2)).getD 0) = fun a => if a ∈ o.list then val a else 0 := funext fun a => by rw [s, v]; split_ifs <;> rfl
  rw [← s] at pl
  rw [← w]
  simp only [pl, fl]
  rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact OneKey.Played.On.pure _
/-- Each listed attempt waits in its run. -/
abbrev Waits (l : List Slot) (r : Slot → Option Run) (M : Machine) : Prop := ∀ a ∈ l, M.runs (Lists.run 2 a) = r a
theorem runs_reply {M : Machine} {w : ℕ → Option Lists.Order} {o : Lists.Order} {y : Lists.Reply} {a₁} {r r' : Slot → Option Run} {L : Slot → List In}
    {val : Slot → Val} (mem : a₁ ∈ o.list) (h : Armed g x i old sid D dw M) (hw : w 2 = some o) (q : Waits o.list r M)
    (len : ∀ a, (L a).length = o.view.length + 1) (one : ∀ a ∈ o.list, ∀ M k, Armed g x i old sid D dw M → M.runs k = r a →
      fixed ω (caught (M.step i k (.inr (y.at a)))) = .pure ([.send (single D dw msg x old sid a (L a)).at (val a)], M.set k (r' a))) :
    ∃ M', Armed g x i old sid D dw M' ∧ Waits o.list r' M' ∧ Runs ω i ok e (Lists.step i 2 (M, w) (.inr (.inr y))) b []
      (((none, []), M', update w 2 (some { o with view := y :: o.view })), b,
        [.send (site (joint D dw x old { o with view := y :: o.view })) (0, fun a => if a ∈ o.list then val a else 0)]) := by
  obtain ⟨M', t, arm, q', -⟩ := turns_pure (g := ω) (step := fun a m => caught (m.step i (Lists.run 2 a) (.inr (y.at a))))
    (I := Armed g x i old sid D dw) (pre := fun a m => m.runs (Lists.run 2 a) = r a) (post := fun a m => m.runs (Lists.run 2 a) = r' a)
    (acts := fun a => [] ++ [Act.send (single D dw msg x old sid a (L a)).at (val a)]) o.list o.once
    (fun a ha m j q => ⟨_, one a ha m _ j q, j.set .., set_runs .., fun _ e => ⟨(set_ne e _).trans, (set_ne e _).trans⟩⟩) M h q
  refine ⟨M', arm, q', ?_⟩
  simp only [Lists.step, hw, Option.elim_some]
  exact runs_round D dw msg (o := { o with view := y :: o.view }) mem (.inl ⟨rfl, rfl⟩) len t
include F in
theorem runs_request {M : Machine} {w l a₁} (nd : l.Nodup) (mem : a₁ ∈ l) (h : Armed g x i old sid D dw M) (new : M.spent = ∅) :
    ∃ M', Armed g x i old sid D dw M' ∧ Waits l (fun a => some (.online sid a msg none [])) M' ∧
      Runs ω i ok e (Lists.step i 2 (M, w) (.inl (.sign (request (keyOn x) sid msg l)))) b [] (((none, [.release []]), M', update w 2 (some ⟨sid, l, nd, msg, []⟩)), b,
        [.follow 1, .send (site (joint D dw x old ⟨sid, l, nd, msg, []⟩))
          (0, fun a => if a ∈ l then Field.W.of ((tr g x old i a).openW ((bat x old).first i) (dw a)) else 0)]) := by
  obtain ⟨M', t, arm, q', -⟩ := turns_pure (g := ω) (step := fun a m => caught (m.step i (Lists.run 2 a) (.inl (.sign ⟨hold x, {0, 1}, msg, .attempt sid a⟩))))
    (I := Armed g x i old sid D dw) (pre := fun a m => (sid, a) ∉ m.spent) (post := fun a m => m.runs (Lists.run 2 a) = some (.online sid a msg none []))
    (acts := fun a => [.follow 33] ++ [Act.send (single D dw msg x old sid a []).at (Field.W.of ((tr g x old i a).openW ((bat x old).first i) (dw a)))]) l nd
    (fun a _ m j q => ⟨({ m with spent := insert (sid, a) m.spent } : Machine).set (Lists.run 2 a) (Run.online sid a msg none []), turn₀ msg F j q, ⟨j.loaded, j.got, j.sq⟩, set_runs .., fun _ e =>
      ⟨fun h u => u.elim (fun u => e (Prod.mk.inj u).2) h, (set_ne e _).trans⟩⟩) M h fun a _ => by simp [new]
  refine ⟨M', arm, q', ?_⟩
  rw [show Lists.step i 2 (M, w) (.inl (.sign (request (keyOn x) sid msg l))) = _ from dif_pos ⟨nd, fun a _ => by simp [new]⟩]
  exact runs_round D dw msg (o := ⟨sid, l, nd, msg, []⟩) (L := fun _ => []) mem (.inr ⟨rfl, rfl⟩) (fun _ => rfl) t
theorem one {l} : One (cmd x old sid msg l) := ⟨sid, fun n _ _ _ _ _ e => by rcases n with _ | _ | _ | n <;> cases e; rfl⟩
theorem pair_sum {l : List Slot} (u v : Slot → Val) : ((0, fun a => if a ∈ l then u a else 0) + (0, fun a => if a ∈ l then v a else 0) : rounds'.V) =
    (0, fun a => if a ∈ l then u a + v a else 0) := Prod.ext (add_zero _) (funext fun a => by by_cases h : a ∈ l <;> simp [h])
theorem can_load (F : Fine σ.tab x.A x.s msg p) (ne : sid ≠ old) (K : OneKey.Played.Keyed s me x) (Y : Tried g X) {u : Rest T} {ls : List Slot} {c : Cfg T} {N l H notes}
    (hn : b.named sid = some (bat x old, N)) (hd : b.drawn sid = some g) (hf : ∀ i, (i, sid, false) ∉ b.fetched) (ok : σ.ok' ((sid, bat x old), 0, 1))
    (B : Both old l H 16) (h1 : H 1 = []) (A : At (cmd x old sid msg ls) u c (upto 1) notes
      (two (OneKey.Played.held old s x 0, fun _ => none) (OneKey.Played.held old s x 1, fun _ => none)) l b) :
    Gets σ (load (keyOn x) old sid) c fun _ c' => ∃ D dw l H, D = x.M - X.M ∧ (∀ a : Slot, a.1 = 0 → dw a = packed x.A ((g 0).lifted true .small a) - (X.tries a).mw) ∧
      Both old l H 25 ∧ At (cmd x old sid msg ls) u c' (upto 2) notes (two (lm s g x 0 old sid D dw, fun _ => none) (lm s g x 1 old sid D dw, fun _ => none)) l
        ((b.give 0 sid false g).give 1 sid false g) := by
  have one := one (x := x) (old := old) (sid := sid) (l := ls) msg
  have fits (L) : Fits σ (.inl ⟨sid, bat x old, none, L⟩) := ⟨.inl rfl, .inl rfl, ok⟩
  have out2 {M : Type} [AddCommGroup M] (y : M) : part2 {0, 1} y = 0 := congrArg List.sum (if_neg (show 2 ∉ ({0, 1} : Finset ℕ) by decide))
  have none2 {M : Type} [AddCommGroup M] (S) : part2 S (0 : M) = 0 := by unfold part2 third; split_ifs <;> simp
  let y := X.tries; let ρ := Size.small.row; let pub := (g 0).pub
  have l₀ (a : Slot) (h : Prod.fst a = (0 : Fin 8)) : (g 0).lifted true .small a = (-liftVec Size.small.lift₁ (pub a).1 0, -liftVec Size.small.lift₂ (pub a).2 0) := by
    rw [Fetched.lifted, (Y.nonce a h).1, (Y.rest 0 (by omega)).1 a h]; exact Prod.ext (liftVec_neg ..) (liftVec_neg ..)
  have l₁ (a : Slot) (h : Prod.fst a = (0 : Fin 8)) : (g 1).lifted false .small a = 0 := by
    rw [Fetched.lifted, (Y.nonce a h).2, (Y.rest 1 le_rfl).1 a h]
    exact Prod.ext (funext fun _ => lift_zero _) (funext fun _ => lift_zero _)
  let W (a : Slot) : Fin 768 → Fp := packed x.A ((g 0).lifted true .small a)
  have hW (a : Slot) (h : Prod.fst a = (0 : Fin 8)) : unpack (W a) + pubDigits .small x.A (pub a) = 0 := by
    simp only [W, packed, l₀ a h, unpack_pack, pubDigits]
    rw [← zero_sub (liftVec _ (pub a).1 0), app_sub, app_zero, zero_sub, ← neg_add]; exact phase_neg _
  have mw (a : Slot) (h : Prod.fst a = (0 : Fin 8)) : ((g 0).batch.2.2 a).2.2 + ((g 1).batch.2.2 a).2.2 = (y a).mw := congrArg (·.2.2) (Y.first a h)
  have ts (a : Slot) (h : Prod.fst a = (0 : Fin 8)) : ((g 0).batch.2.2 a).2.1 + ((g 1).batch.2.2 a).2.1 = (y a).test ρ X.M.1 := congrArg (·.2.1) (Y.first a h)
  have rs (a : Slot) (h : Prod.fst a = (0 : Fin 8)) : ((g 0).batch.2.2 a).1 + ((g 1).batch.2.2 a).1 = ((X.total ρ).2.2 a).1 := congrArg (·.1) (Y.first a h)
  refine (can_round (v₂ := 0) A one (.inl ⟨rfl, rfl⟩) (by exact trivial) (fits _) (by simp [level, ne]) B (out2 _).symm
    (command 1 33 rfl (b₀ msg F (N := N) ne (by simp [Prep.may, hn, hf, Task.S]) hd) rfl)
    (command 1 33 rfl (b₀ msg F (N := N) (g := g) ne (by simp [Prep.may, Prep.give, hn, hf, Task.S]) (by simp [Prep.give])) rfl)).then ?_
  rintro _ c ⟨rfl, l, B, A⟩
  rw [none2, add_zero, first_0, first_1, (K.wide 0 (by omega)).2, (K.wide 1 le_rfl).2, Prod.mk_add_mk]
  generalize e : (g 0).batch.first _ _ + (g 1).batch.first _ _ = d
  have hD : d .load = x.M - X.M := by
    simp only [← e, BatchShare.first, Pi.add_apply, Field.of_self, Field.of_ne (show Field.load ≠ .dw by decide), add_zero]
    rw [← add_sub_add_comm, ← add_smul, weights Fp, one_smul, Y.load]
  have hw (a : Slot) (h : a.1 = 0) : d .dw a = W a - (y a).mw := by
    simp only [← e, BatchShare.first, Pi.add_apply, Field.of_self, Field.of_ne (show Field.dw ≠ .load by decide), zero_add, l₁ a h,
      Witness.packed_zero]
    rw [← mw a h]; abel
  dsimp only
  generalize d .load = D at hD
  generalize d .dw = dw at hw
  have rel {i w b y} (ok : Prop) (e : T.suite.Proof) (q : ok) (he : e.releases = some (site (.inl ⟨sid, bat x old, none, [y]⟩))) : Runs σ.tab i ok e
      (Lists.step i 1 (bm s g x i old sid [y], w) (.inr (.inl .committed))) b []
      (((none, []), bm s g x i old sid [.committed, y], w), b, [.release (site (.inl ⟨sid, bat x old, none, [y]⟩))]) :=
    reply 1 33 rfl (nt := []) (by rw [b₂]; exact run_release q he)
  refine (can_vow A one rfl (fits _) (by simp [level, ne]) rfl B h1 (by
    rw [none2, add_zero, ← BatchShare.check_add, BatchShare.check, Prod.snd_add, Prod.fst_add, Y.rows]
    refine (Batch.check_total X ρ D).trans (sum_eq_zero fun j _ => ?_)
    have := keyError_true x.s x.M.2.1 D j
    rw [← K.key, hD, sub_sub_cancel] at this
    rw [hD, this, mul_zero]) (reply 1 33 rfl (b₁ D dw)) (reply 1 33 rfl (b₁ D dw)) rel rel).then ?_
  rintro ⟨e, _⟩ c ⟨l, H, R, -, -, A⟩
  refine (can_end A one rfl R (fun _ q he => reply 1 33 rfl (nt' := []) (b₃ D dw q he)) fun _ q he => reply 1 33 rfl (nt' := []) (b₃ D dw q he)).mono ?_
  rintro _ c ⟨l, B, A⟩
  exact ⟨D, dw, l, _, hD, hw, B.mono (show 16 + 1 + 1 ≤ 25 by decide), A⟩
theorem armed (ne : sid ≠ old) (K : OneKey.Played.Keyed s me x) (i) (hi : i ≤ 1) : Armed g x i old sid D dw (lm s g x i old sid D dw) := by
  refine ⟨by simp [lm], got_1, ?_⟩
  rw [Machine.sq, show (lm s g x i old sid D dw).stored old = some ⟨hold x, false, 0, x.s.1⟩ from stored_0 (s := s) (i := i),
    show (lm s g x i old sid D dw).got = (m1 s g x i old sid).got from rfl]
  simp [got_0 ne, (K.wide i hi).2]
theorem can_sign (F : Fine σ.tab x.A x.s msg p) (ne : sid ≠ old) (K : OneKey.Played.Keyed s me x) (Y : Tried g X) {u : Rest T} {ls : List Slot} {a₁} (nd : ls.Nodup)
    (blk : ∀ a ∈ ls, a.1 = 0) (mem : a₁ ∈ ls) (hl : ∀ a ∈ ls, u.2.1 sid a) {c : Cfg T} {l H notes} (ok : σ.ok' ((sid, bat x old), 0, 1)) (hD : D = x.M - X.M)
    (hw₀ : ∀ a : Slot, a.1 = 0 → dw a = packed x.A ((g 0).lifted true .small a) - (X.tries a).mw) (B : Both old l H 25)
    (A : At (cmd x old sid msg ls) u c (upto 2) notes (two (lm s g x 0 old sid D dw, fun _ => none) (lm s g x 1 old sid D dw, fun _ => none)) l b) :
    Gets σ (sign (keyOn x) sid ((g 0).pub a₁) msg ls a₁) c fun _ c' => Told (cmd x old sid msg ls) c'.log
      (update (upto 3) 0 4) ((0, 3, .signature (sig x.A x.s p)) :: (1, 2, .release []) :: (0, 2, .release []) :: notes) := by
  have one := one (x := x) (old := old) (sid := sid) (l := ls) msg
  have out2 {M : Type} [AddCommGroup M] (y : M) : part2 {0, 1} y = 0 := congrArg List.sum (if_neg (show 2 ∉ ({0, 1} : Finset ℕ) by decide))
  have none2 {M : Type} [AddCommGroup M] (S) : part2 S (0 : M) = 0 := by unfold part2 third; split_ifs <;> simp
  let y := X.tries; let ρ := Size.small.row; let pub := (g 0).pub
  have l₀ (a) (h : a ∈ ls) : (g 0).lifted true .small a = (-liftVec Size.small.lift₁ (pub a).1 0, -liftVec Size.small.lift₂ (pub a).2 0) := by
    rw [Fetched.lifted, (Y.nonce a (blk a h)).1, (Y.rest 0 (by omega)).1 a (blk a h)]; exact Prod.ext (liftVec_neg ..) (liftVec_neg ..)
  have l₁ (a) (h : a ∈ ls) : (g 1).lifted false .small a = 0 := by
    rw [Fetched.lifted, (Y.nonce a (blk a h)).2, (Y.rest 1 le_rfl).1 a (blk a h)]
    exact Prod.ext (funext fun _ => lift_zero _) (funext fun _ => lift_zero _)
  let W (a : Slot) : Fin 768 → Fp := packed x.A ((g 0).lifted true .small a)
  have hW (a) (h : a ∈ ls) : unpack (W a) + pubDigits .small x.A (pub a) = 0 := by
    simp only [W, packed, l₀ a h, unpack_pack, pubDigits]
    rw [← zero_sub (liftVec _ (pub a).1 0), app_sub, app_zero, zero_sub, ← neg_add]; exact phase_neg _
  have mw (a) (h : a ∈ ls) : ((g 0).batch.2.2 a).2.2 + ((g 1).batch.2.2 a).2.2 = (y a).mw := congrArg (·.2.2) (Y.first a (blk a h))
  have ts (a) (h : a ∈ ls) : ((g 0).batch.2.2 a).2.1 + ((g 1).batch.2.2 a).2.1 = (y a).test ρ X.M.1 := congrArg (·.2.1) (Y.first a (blk a h))
  have rs (a) (h : a ∈ ls) : ((g 0).batch.2.2 a).1 + ((g 1).batch.2.2 a).1 = ((X.total ρ).2.2 a).1 := congrArg (·.1) (Y.first a (blk a h))
  have hw (a) (h : a ∈ ls) : dw a = W a - (y a).mw := hw₀ a (blk a h)
  have hD₁ : X.M.1 + D.1 = keyVec x.s := by rw [hD, Prod.fst_sub, K.key, add_sub_cancel]; rfl
  have arm := armed (g := g) D dw ne K
  have fit' (o : Lists.Order) (h : o.sid = sid) : Fits σ (joint D dw x old o) := ⟨.inl rfl, .inl rfl, by subst h; exact ok⟩
  obtain ⟨M₀, a₀, q₀, r₀⟩ := runs_request (T := T) (ok := False) (e := .none) (w := fun _ => none) D dw msg F nd mem (arm 0 (by omega)) rfl
  obtain ⟨M₁, a₁', q₁, r₁⟩ := runs_request (T := T) (ok := False) (e := .none) (w := fun _ => none) D dw msg F nd mem (arm 1 le_rfl) rfl
  refine (can_follow (j := 25) A one (.inl ⟨rfl, rfl⟩) (by exact hl) (fit' _ rfl) rfl (by simp [level, ne]) B r₀ r₁).then ?_
  rintro _ c ⟨rfl, l, H, B, A⟩
  have eW (a) (h : a ∈ ls) : (tr g x old 0 a).openW ((bat x old).first 0) (dw a) + (tr g x old 1 a).openW ((bat x old).first 1) (dw a) = W a := by
    simp only [Attempt.openW, Fetched.attempt, first_0, first_1, hw a h, if_true, Bool.false_eq_true, if_false, ← mw a h]; abel
  rw [pair_sum]
  generalize eW' : (fun b => (if b ∈ ls then _ else 0 : Val)) = w₁
  dsimp only
  replace eW' (a) (h : a ∈ ls) : w₁ a .W = W a := by rw [← eW']; simp only [if_pos h, ← Field.of_add, Field.of_self, eW a h]
  let vi (i : ℕ) (a : Slot) := ∑ k, vCoef ρ p.c D.1 k * (tr g x old i a).test k + if (bat x old).first i then vConst ρ p.c D.1 else 0
  obtain ⟨M₀, a₀, q₀, r₀⟩ := runs_reply (T := T) (ok := False) (e := .none) (y := .W fun b => w₁ b .W) (L := fun a => [.W (W a)])
    (r' := fun a => some (.online sid a msg (some p) [.W (W a)])) (val := fun a => Field.v.of (vi 0 a)) D dw msg (o := ⟨sid, ls, nd, msg, []⟩) mem a₀ (update_self ..) q₀
    (fun _ => rfl) fun a h M k j q => by rw [Lists.Reply.at, eW' a h]; exact turn₁ msg F j (hW a h) q
  obtain ⟨M₁, a₁', q₁, r₁⟩ := runs_reply (T := T) (ok := False) (e := .none) (y := .W fun b => w₁ b .W) (L := fun a => [.W (W a)])
    (r' := fun a => some (.online sid a msg (some p) [.W (W a)])) (val := fun a => Field.v.of (vi 1 a)) D dw msg (o := ⟨sid, ls, nd, msg, []⟩) mem a₁' (update_self ..) q₁
    (fun _ => rfl) fun a h M k j q => by
      rw [Lists.Reply.at, eW' a h]; exact turn₁ msg F j (by rw [← hW a h]; exact congrArg (unpack (W a) + pubDigits _ _ ·) (congrFun Y.pub a)) q
  refine (can_round (v₂ := 0) A one (.inr ⟨rfl, rfl⟩) (by exact trivial) (fit' _ rfl) (by simp [level, ne]) B (out2 _).symm r₀ r₁).then ?_
  rintro _ c ⟨rfl, l, B, A⟩
  let V (a : Slot) := vConst ρ p.c D.1 + ∑ k, vCoef ρ p.c D.1 k * (y a).test ρ X.M.1 k
  have eV (a) (h : a ∈ ls) : vi 0 a + vi 1 a = V a := by
    simp only [vi, V, first_0, first_1, if_true, Bool.false_eq_true, if_false, add_zero, ← ts a h, Fetched.attempt, Pi.add_apply, mul_add, sum_add_distrib]
    ring
  have v41 (a) : V a = (linearForm p.c (cross .small 0 x.s) (gram .small x.s) : ℤ) + 2 ^ 41 := by
    rw [show V a = _ from Try.sum_test (y a) (Size.scales .small) p.c hD₁, (Y.vals a).1, (Y.vals a).2.1, (Y.vals a).2.2, add_zero]; norm_num; rfl
  rw [none2, add_zero, pair_sum]
  generalize eV' : (fun b => (if b ∈ ls then _ else 0 : Val)) = w₂
  dsimp only
  replace eV' (a) (h : a ∈ ls) : w₂ a .v = V a := by rw [← eV']; simp only [if_pos h, ← Field.of_add, Field.of_self, eV a h]
  have two₂ (i M w) (j : Armed g x i old sid D dw M) (hw) (q) := runs_reply (T := T) (ok := False) (e := .none) (y := .v fun b => w₂ b .v) (w := w)
    (b := b) (L := fun a => [.v (V a), .W (W a)]) (r := fun a => some (.online sid a msg (some p) [.W (W a)]))
    (r' := fun a => some (.online sid a msg (some p) [.v (V a), .W (W a)])) (val := fun a => Field.masked.of ((tr g x old i a).openCheck ρ D.1 p.c (dw a) (W a) (V a)))
    D dw msg (o := ⟨sid, ls, nd, msg, [.W fun b => w₁ b .W]⟩) mem j hw q (fun _ => rfl) fun a h M k j q => by rw [Lists.Reply.at, eV' a h]; exact turn₂ msg F j q
  obtain ⟨M₀, a₀, q₀, r₀⟩ := two₂ 0 _ _ a₀ (update_self ..) q₀
  obtain ⟨M₁, a₁', q₁, r₁⟩ := two₂ 1 _ _ a₁' (update_self ..) q₁
  refine (can_round (v₂ := 0) A one (.inr ⟨rfl, rfl⟩) (by exact trivial) (fit' _ rfl) (by simp [level, ne]) B (out2 _).symm r₀ r₁).then ?_
  rintro _ c ⟨rfl, l, B, A⟩
  have eM (a) (h : a ∈ ls) : (tr g x old 0 a).openCheck ρ D.1 p.c (dw a) (W a) (V a) + (tr g x old 1 a).openCheck ρ D.1 p.c (dw a) (W a) (V a) = -(y a).Δ.2.1 := by
    have z : (y a).errors ρ X.M.1 D.1 p.c (W a - dw a) (V a) = 0 := (Try.errors_eq_zero ..).2
      ⟨by rw [hw a h, sub_sub_cancel], rfl, by rw [v41, (Y.vals a).2.2]; exact F.gate⟩
    simp only [Attempt.openCheck, Fetched.attempt]
    rw [← Cover.masked_add, rs a h, Batch.masked_total, z]; simp [y]
  rw [none2, add_zero, pair_sum]
  generalize eM' : (fun b => (if b ∈ ls then _ else 0 : Val)) = w₃
  dsimp only
  replace eM' (a) (h : a ∈ ls) : w₃ a .masked = -(y a).Δ.2.1 := by rw [← eM']; simp only [if_pos h, ← Field.of_add, Field.of_self, eM a h]
  let Z (i : ℕ) (a : Slot) := (tr g x old i a).respond p.c ((bat x old).weight Fq i • modq x.s.1) (-(y a).Δ.2.1)
  have two₃ (i M w) (hi : i ≤ 1) (j : Armed g x i old sid D dw M) (hw) (q) := runs_reply (T := T) (ok := False) (e := .none) (y := .sum fun b => w₃ b .masked) (w := w)
    (b := b) (L := fun a => [.sum (-(y a).Δ.2.1), .v (V a), .W (W a)])
    (r := fun a => some (.online sid a msg (some p) [.v (V a), .W (W a)])) (r' := fun _ => none) (val := fun a => Field.z.of (Z i a))
    D dw msg (o := ⟨sid, ls, nd, msg, [.v fun b => w₂ b .v, .W fun b => w₁ b .W]⟩) mem j hw q (fun _ => rfl)
    fun a h M k j q => by rw [Lists.Reply.at, eM' a h]; exact turn₃ msg F j (Y.rest i hi).2 q
  obtain ⟨M₀, -, -, r₀⟩ := two₃ 0 _ _ (by omega) a₀ (update_self ..) q₀
  obtain ⟨M₁, -, -, r₁⟩ := two₃ 1 _ _ le_rfl a₁' (update_self ..) q₁
  refine (can_round (v₂ := 0) A one (.inr ⟨rfl, rfl⟩) (by exact trivial) (fit' _ rfl) (by simp [level, ne]) B (out2 _).symm r₀ r₁).then ?_
  rintro _ c ⟨rfl, l, B, A⟩
  have eZ : Moulin.reduce (Z 0 a₁ + Z 1 a₁) + liftVec Size.small.lift₁ (pub a₁).1 0 = scale p.c (modq x.s.1) := by
    have two (a b : Vec 5 Fq) : Moulin.reduce (embed a + embed b) = a + b := by
      simpa [add_comm] using response_adds Bool (fun x => if x then b else a) (by simp)
    simp only [Z, Attempt.respond, Fetched.attempt, first_0, first_1, l₀ a₁ mem, l₁ a₁ mem, Prod.fst_zero, zero_add]
    rw [add_add_add_comm, ← Cover.shares_cover_add, rs a₁ mem, Batch.cover_total, add_neg_cancel, Cover.cover_zero, add_zero, two, add_assoc (-_),
      ← scale_add, ← add_smul, weights Fq, one_smul, neg_add_cancel_comm]
  rw [none2, add_zero, pair_sum]
  simp only [if_pos mem, ← Field.of_add, Field.of_self, eW' a₁ mem]
  refine (can_go (x := .inl (.coordinate (request (keyOn x) sid msg ls))) (i := 0) (n := 3) (o := none) (nt := []) (acts := []) (by decide) A one
    (.inl ⟨rfl, rfl, rfl⟩) trivial (.ret _ _) (by rw [two_zero]; exact OneKey.Played.On.pure _) (.ret _ _)).then ?_
  rintro _ c₅ ⟨-, -, A⟩
  refine (can_go (o := none) (nt := [.signature (sig x.A x.s p)]) (acts := []) (by decide) A one (.inr ⟨rfl, show 3 < 4 by decide⟩)
    (by exact trivial) (.ret _ _) (by
      rw [update_self]
      exact reply 3 99 rfl (nt := [.signature (sig x.A x.s p)]) (M := M₀.set 99 (Run.gathering (keyOn x) msg))
        (by simp only [Machine.step, set_runs]; exact g₁ msg F _ _ _ _ (hW a₁ mem) eZ)) (.ret _ _)).then ?_
  rintro _ c₆ ⟨-, -, A'⟩
  exact .pure A'.told
/-- Party 0 alone takes the request. -/
theorem can_half (F : Fine σ.tab x.A x.s msg p) (ne : sid ≠ old) (K : OneKey.Played.Keyed s me x) {u : Rest T} {ls : List Slot} {a₁} (nd : ls.Nodup)
    (mem : a₁ ∈ ls) (hl : ∀ a ∈ ls, u.2.1 sid a) {c : Cfg T} {l H notes} (ok : σ.ok' ((sid, bat x old), 0, 1)) (B : Both old l H 25)
    (A : At (cmd x old sid msg ls) u c (upto 2) notes (two (lm s g x 0 old sid D dw, fun _ => none) (lm s g x 1 old sid D dw, fun _ => none)) l b) :
    Gets σ (go 0 2 (.inl (.sign (request (keyOn x) sid msg ls))) .none) c fun _ c' => Told (cmd x old sid msg ls) c'.log
      (update (upto 2) 0 3) ((0, 2, .release []) :: notes) := by
  obtain ⟨M₀, -, -, r₀⟩ := runs_request (T := T) (ok := False) (e := .none) (w := fun _ => none) (b := b) D dw msg F nd mem (armed (g := g) D dw ne K 0 (by omega)) rfl
  let up := (l 0).after 0 2 .none (.follow 1 : Act rounds' rounds'.V Moulin.F)
  obtain ⟨s₀, -⟩ := emit_send (σ := σ) (n := 2) (l := up) (e := .none) (p := joint D dw x old ⟨sid, ls, nd, msg, []⟩) (.inl rfl) ⟨.inl rfl, .inl rfl, ok⟩
    (B 0 (.inl rfl)).2 (by simp [level, ne]) (0, fun a => if a ∈ ls then Field.W.of ((tr g x old 0 a).openW ((bat x old).first 0) (dw a)) else 0)
  exact (can_go (n := 2) (x := .inl (.sign (request (keyOn x) sid msg ls))) (nt := [.release []]) (by decide) A (one msg) (.inl ⟨rfl, rfl, rfl⟩) (by exact hl) (.ret _ _) (by rw [two_zero]; exact r₀)
    (all_two (r := (.none, up)) (.ret _ _) s₀)).mono fun _ _ q => q.2.2.told
end MoulinUnaided.Requests.Played
