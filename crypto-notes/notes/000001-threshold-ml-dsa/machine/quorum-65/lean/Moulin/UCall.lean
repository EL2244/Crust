import Moulin.UStep
import Moulin.JBorne
import Moulin.JStepF
import Moulin.JCoinsA
/-! One command keeps the relation of the record. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical Ty
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big} {w w' : World Lang.Store} {s s' : Shadow} {t t' : RWorld K} {b b' : BK} {gs : List (Option SP)} {fs : List (Id × File)}
  {u L : Lim} {past : List (Past Lang.Store)}

theorem name_filePub {p : Party} (i : Id) (x : File) (z : Bytes) : nameIn (i, filePub W p x, z) = bytesOf x.name := by
  simp only [nameIn, filePub, List.append_assoc]; exact List.take_left' (length_bytesOf _)
theorem key_filePub {p : Party} (i : Id) {x : File} (h : FileOk W p x) (z : Bytes) : keyIn (i, filePub W p x, z) = x.key.pk ++ encQ x.key.t := by
  simp only [keyIn, filePub, List.append_assoc]
  rw [List.drop_left' (length_bytesOf _), ← List.append_assoc]
  exact List.take_left' (by rw [List.length_append, (Orc.pk_facts x.key).1, length_encQ, h.key])
theorem join_name {U : Setup} {Q : Proc Lang.Store} {P : SP} (hW : ∀ d, (W d).Fit) (a : Started U W Ω b Q P) (h : Q.task.e = .join) :
    ∃ y, P.name = some y ∧ bytesOf y = Q.task.inp.take 64 := by
  obtain ⟨file, _, ht, -⟩ := a.task
  rw [h] at ht
  simp only [taskOf, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at ht
  obtain ⟨k, -, c, e⟩ := ht
  exact ⟨_, (congrArg Prod.snd (Option.some.inj e)).symm, bytes_yAt a.bytes.1 (Nat.le_trans (by decide) (c.1.long (hW _)))⟩

theorem places_keygen {σ : Type} {Q : Proc σ} (h : Q.task.e = .keygen) : Q.run.2.1 = Q.who.1 ∧ (places W Q.run).length = (W Q.who.1).N := by
  simp [Proc.run, h, places, parties]
theorem keygen_rid {Q : Proc Lang.Store} {P : SP} (hon : Honest W Q.who) (a : Started (setup W hW) W Ω b Q P) (h : Q.task.e = .keygen)
    (g : Good Ω b) {rid : Y} {inp : Bytes} (r : RidAt (setup W hW) b P rid inp) : rid = ridOf Ω W Q.who.1 (Q.task.msg.drop 1185) inp := by
  obtain ⟨-, -, x, r1, rfl⟩ := r
  have n := congrArg List.length ((facts hW hon a).places_eq a.inv)
  rw [(places_keygen h).2, List.length_map] at n
  obtain ⟨file, _, ht, e, -⟩ := a.task
  rw [h, e h] at ht
  simp only [taskOf, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at ht
  rw [g.ro _ _ r1, noncesIn, ← n, ← ht.2.1, ← ht.2.2]; rfl

theorem rets_gives {Q A α : Type} {O : Q → A} {p : α → Prop} {T : Prog Q A α} (h : LazyTools.Rets p T) {a : α} (g : Gives O T a) : p a := by
  induction T with
  | ret x => exact g ▸ h
  | ask q k ih => exact ih _ (h _) g
  | coin d k ih => exact g.elim
theorem comDescr_upd {σ : Type} {w : World σ} {p : Id} (e : Bytes) (hp : w.ek p = none) {w' : World σ} (h : w'.ek = E2E.upd w.ek p (some e))
    {d r} (a : w.comDescr W d = some r) : w'.comDescr W d = some r := by
  obtain ⟨l, h1, rfl⟩ := Option.map_eq_some_iff.1 a
  have k := (st_mapM_some [] h1).2
  have : ∀ (z : List Nat), (∀ i ∈ z, (w.ek (d, i)).isSome) → z.mapM (fun i => w'.ek (d, i)) = z.mapM fun i => w.ek (d, i) := fun z hz => by
    induction z with
    | nil => rfl
    | cons i z ih =>
      have ne : (d, i) ≠ p := fun c => by have := hz i List.mem_cons_self; rw [c, hp] at this; cases this
      rw [List.mapM_cons, List.mapM_cons, ih fun j m => hz j (List.mem_cons_of_mem _ m), h, E2E.upd, if_neg ne]
  rw [World.comDescr, this _ k, h1]; rfl
theorem Fix.keep {σ : Type} {w w' : World σ} {past l : List (Past σ)} (x : Fix W w past) (h : ∀ d r, w.comDescr W d = some r → w'.comDescr W d = some r)
    (hp : ∀ P ∈ w'.procs, Fixed W w P) (hl : ∀ v ∈ l, v.P ∈ w.procs) : Fix W w' (l ++ past) :=
  have k : ∀ P, Fixed W w P → Fixed W w' P := fun _ a => ⟨a.1, fun g => h _ _ (a.2 g)⟩
  ⟨fun P m => k P (hp P m), fun v m => k _ ((List.mem_append.1 m).elim (fun m => x.1 _ (hl v m)) (x.2 v))⟩
theorem fix_step {R} (h : Rel (setup W hW) E W Ω R w s t b gs fs u) (x : Fix W w past) (c : Cmd XQ) {a : Threshold.Ans}
    (g : Gives Ω (stepP code W E pad w c) (a, w')) : Fix W w' (note w c (a, w') ++ past) := by
  have nt : ∀ v ∈ note w c (a, w'), v.P ∈ w.procs := fun v m => by
    unfold note at m
    split at m
    · obtain ⟨P, m', rfl⟩ := List.mem_map.1 m
      exact List.mem_of_getElem? (Option.mem_toList.1 m')
    · cases m
  suffices k : LazyTools.Rets (fun r => (∀ d z, w.comDescr W d = some z → r.2.comDescr W d = some z) ∧ ∀ P ∈ r.2.procs, Fixed W w P)
      (stepP code W E pad w c) from let z := rets_gives k g; x.keep z.1 z.2 nt
  have id' : (∀ d z, w.comDescr W d = some z → w.comDescr W d = some z) ∧ ∀ P ∈ w.procs, Fixed W w P := ⟨fun _ _ a => a, x.1⟩
  cases c with
  | make p =>
    simp only [stepP]
    split
    · next c => exact fun _ _ => LazyTools.rets_map _ fun _ => ⟨fun _ _ => comDescr_upd _ c.2 rfl, x.1⟩
    · exact id'
  | xof p => exact Blk.rets_onto _ (show LazyTools.Rets _ (step (codeMachine code) W w (.xof p)) from fun _ => id')
  | claim p ek =>
    refine Blk.rets_onto _ ?_
    simp only [step, LazyTools.Rets]
    split
    · next c => exact ⟨fun _ _ => comDescr_upd _ c.2.1 rfl, x.1⟩
    · exact id'
  | copy n kg =>
    exact Blk.rets_onto _ (show LazyTools.Rets _ (step (codeMachine code) W w (.copy n kg)) from ⟨id'.1, fun P m => (List.mem_append.1 m).elim (x.1 P)
      fun m => x.1 P (List.mem_of_getElem? (Option.mem_toList.1 (List.mem_filter.1 m).1))⟩)
  | start p e other y z inp coins =>
    refine Blk.rets_onto _ ?_
    simp only [step]
    split
    · next ek v h1 h2 =>
      split
      · next hon =>
        refine LazyTools.rets_map _ fun _ => ⟨id'.1, fun P m => (List.mem_append.1 m).elim (x.1 P) fun m => ?_⟩
        cases List.mem_singleton.1 m
        refine ⟨List.prefix_refl _, fun kg => ?_⟩
        have kg : e = .keygen := kg
        subst kg
        obtain ⟨r, r1, rfl⟩ := Option.map_eq_some_iff.1 h2
        have : ek.length = 1184 := by rw [(h.made p ek hon h1).2.1]; exact Kem.length_ek _
        show _ = some ((ek ++ p.2 :: r).drop 1185)
        rw [show 1185 = 1184 + 1 from rfl, ← List.drop_drop, List.drop_left' this]; exact r1
      · exact id'
    · exact id'
  | call n e inp msg =>
    refine Blk.rets_onto _ ?_
    simp only [step]
    split
    · next P hP =>
      split
      · refine LazyTools.rets_map _ fun _ => ⟨id'.1, fun P' m => (List.mem_or_eq_of_mem_set m).elim (x.1 P') fun z => ?_⟩
        subst z
        have k := x.1 P (List.mem_of_getElem? hP)
        split
        · refine ⟨?_, k.2⟩
          dsimp only
          split
          · exact List.prefix_refl _
          · exact k.1.trans (List.prefix_append ..)
        · exact k
      · exact id'
    · exact id'
  | hear p inp =>
    refine Blk.rets_onto _ ?_
    simp only [step]
    split
    · exact LazyTools.rets_map _ fun _ => id'
    · exact id'

theorem extra_step (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad)
    (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) (x : Extra code W Ω s.keys t past) (c : Cmd XQ)
    (hu : (u.add c).le L) {a : Threshold.Ans} (g1 : Gives Ω (stepP code W E pad w c) (a, w'))
    (g2 : Gives Ω (playR codec L (setup W hW) E (red code room W (setup W hW) E pad s c) t b) (((a, s'), t'), b')) :
    Extra code W Ω s'.keys t' (note w c (a, w') ++ past) := by
  by_cases hc : ∀ n e inp msg, c ≠ .call n e inp msg
  · rw [show s'.keys = s.keys from play_all (keys_red c hc) g2]
    refine x.calm (play_calm (asks_red c hc) x.filed g2) fun v m => ?_
    cases c with
    | call n e inp msg => exact absurd rfl (hc n e inp msg)
    | _ => cases m
  obtain ⟨n, e, inp, msg, rfl⟩ : ∃ n e inp msg, c = .call n e inp msg :=
    Classical.byContradiction fun z => hc fun n e inp msg y => z ⟨n, e, inp, msg, y⟩
  have sp : s.w.procs[n]? = w.procs[n]?.map blankP := by rw [h.shadow.2.2.2, List.getElem?_map]
  cases hQ : w.procs[n]? with
  | none =>
    simp only [red, sp, hQ, Option.map_none] at g2
    cases g2
    exact x.calm (same x.filed) fun v m => by simp [note, hQ] at m
  | some Q =>
  rw [hQ, Option.map_some] at sp
  by_cases he : e ∈ [Entry.first, .step, .begin, .phase, .close, .handed, .free, .assist]
  case neg =>
    simp only [red, sp, if_neg he] at g2
    simp only [stepP, step, hQ, if_neg he, onto] at g1
    cases g2; cases g1
    refine x.calm (same x.filed) fun v m => ?_
    simp only [note, hQ, Option.toList, List.map_cons, List.map_nil, List.mem_singleton] at m
    subst m
    exact ⟨by simp, fun y pk r => nomatch r.2.1⟩
  obtain ⟨hI, hA⟩ := hR.call W hW _ _ (tied Ω hE hp) e he inp.nat msg.nat Q.store (st_isBytes_nat _) (st_isBytes_nat _)
  obtain ⟨put, e1⟩ : ∃ put, stepP code W E pad w (.call n e inp msg) =
      onto (askE E pad) (w.run (codeMachine code) Q ⟨e, 0, inp.nat, msg.nat, []⟩ [] put) := ⟨_, by simp only [stepP, step, hQ, if_pos he]; rfl⟩
  rw [e1] at g1
  rw [red_call sp he] at g2
  unfold Lang.marks at hI hA
  have ev : Gives Ω (onto (askE E pad) ((code e).events [Q.store.1, Q.store.2, inp.nat, msg.nat, [], []])) _ :=
    gives_onto (gives_askE Ω E pad) (Lang.events_gives ..)
  generalize Lang.trace (oracleOf Ω E pad) (code e) [Q.store.1, Q.store.2, inp.nat, msg.nat, [], []] = l at hI hA ev
  have one : ∀ {v}, v ∈ note (Q := XQ) w (.call n e inp msg) (.seen (l.map (see (codeMachine code))), w') →
      v = ⟨Q, l.map (see (codeMachine code)), w'.files.take (w'.files.length - w.files.length)⟩ := fun m => by
    simpa only [note, hQ, Option.toList, List.map_cons, List.map_nil, List.mem_singleton] using m
  have five : ∀ pk, ((stored (l.map (see (codeMachine code)))).getD []).take 1953 = 5 :: pk →
      ((stored (Lang.noLeak l)).getD Q.store).1.take 1953 = 5 :: pk := fun pk z => by
    rw [stored_noLeak, ← stored_see (code := code)]
    cases y : stored (l.map (see (codeMachine code))) <;> rw [y] at z
    · cases z
    · exact z
  obtain ⟨ans, t₁, b₁, p1, p2⟩ := play_bind g2
  obtain ⟨vw, rfl⟩ : ∃ v, s' = called (setup W hW) s n (blankP Q) e inp.nat msg.nat ans v :=
    play_all (p := fun r : Threshold.Ans × Shadow => ∃ v, r.2 = called (setup W hW) s n (blankP Q) e inp.nat msg.nat ans v)
      (SK.All.bind' _ fun v => by exact Exists.intro v rfl) p2
  obtain ⟨hon, k⟩ := h.procs n Q hQ
  split at k
  · have I := hI k.2.1
    obtain ⟨w₁, r1, -, -, r4, -⟩ := st_run_gives (w := w) (P := Q) (c := ⟨e, 0, inp.nat, msg.nat, []⟩) _ ev (fault_noLeak I.fault)
      (orderly_noLeak I.order) h.flag
    cases g1.unique r1
    rw [← replies_noLeak, I.reply] at r4
    rw [k.1] at p1
    cases p1
    refine x.calm (play_calm (asks_seen ..) x.filed p2) fun v m => ?_
    rw [one m]
    refine ⟨by rw [r4]; simp, fun y pk r => I.born ?_⟩
    have := congrArg List.head? (five pk r.2.2)
    rwa [List.head?_take, if_neg (by decide)] at this
  · next P₀ hP =>
    obtain ⟨j, k1, k⟩ := k
    have A := hA _ k.rep
    obtain ⟨t₂, b₂, m1, m, -, m3⟩ := model_call (L := L) h hQ hP k hu.1 hu.2.2.2 e inp.nat msg.nat
    obtain ⟨a1, a2, a3, -⟩ := st_after_keeps (o := opsOf Ω E) Q.calls P₀ k.started.inv
    obtain ⟨b1, -⟩ := call_keeps (o := opsOf Ω E) k.inv e inp.nat msg.nat
    obtain ⟨rp, q1, bx⟩ := k.box
    have inv := k.inv
    have kr := k.rid
    generalize after (setup W hW) (opsOf Ω E) P₀ Q.calls = P at A m1 m m3 a1 a2 a3 b1 bx inv kr
    generalize call (opsOf Ω E) (setup W hW) P e inp.nat msg.nat = r at A m1 m m3 b1
    have pw : P.p = party Q.who := a1.trans k.started.who.1
    have rw' : rp.p = party Q.who := bx.same.1.trans pw
    rw [k1] at p1
    cases (show Gives Ω (playR codec L (setup W hW) E (give (cmds (setup W hW) j.2 (party Q.who) j.1 e inp.nat msg.nat)) t b) _ by
      simpa [blankP] using p1).unique m1
    have st := give_step x.filed q1 (fun z cs y => by
      have := (inv.post cs (bx.same.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ y)).2.1
      rwa [stop_keygen (show ((setup W hW).par P.hd).kind = .keygen from bx.same.2.1 ▸ z)] at this) m1
    have cm := play_calm (asks_seen ..) st.filed p2
    obtain ⟨w₁, r1, -, -, r4, -⟩ := st_run_gives (w := w) (P := Q) (c := ⟨e, 0, inp.nat, msg.nat, []⟩) _ ev (fault_noLeak A.fault)
      (orderly_noLeak A.order) h.flag
    cases g1.unique r1
    have rep := A.reply
    rw [replies_noLeak, b1, pw] at rep
    have fo := A.file
    rw [b1, pw] at fo
    have wr : w'.files.take (w'.files.length - w.files.length) =
        r.2.2.toList.map fun y => (Q.who, filePub W (party Q.who) y, fileSec W (party Q.who) y) := by
      rw [r4, rep]
      cases hf : r.2.2 with
      | none => simp
      | some y =>
        have ne : fileSec W (party Q.who) y ≠ [] := fun z => by have := st_length_fileSec (fo y hf); rw [z] at this; cases this
        simp [ne, List.take_left' (st_length_filePub (fo y hf))]
    have old : ∀ d : RDisk, d.old = rp.name → OldOf Q d := fun d o jn =>
      let ⟨y, y1, y2⟩ := join_name hW k.started jn; ⟨y, by rw [o, bx.same.2.2.1, a3, y1], y2⟩
    have rid : ∀ (d : RDisk) {z hd i j'}, rp.rid = some z → .tagged hd z i j' d.name ∈ t'.log → RidOf Ω W t' Q d := fun d z hd i j' o1 o2 kg =>
      let ⟨c, c1, _, c2⟩ := kr z (bx.same.2.2.2.2.2.2.1 ▸ o1); ⟨c, c1, hd, i, j', keygen_rid hon k.started kg h.good c2 ▸ o2⟩
    have rr : ∀ {d nm y o}, r.1 = .report d nm y o → replies (l.map (see (codeMachine code))) = [(bytesOf nm, [])] := fun q => by
      have nf : r.2.2 = none := by rw [q] at m3; simpa [writes] using m3
      rw [replies_see, rep, nf, q]; rfl
    refine x.step (st.then cm) (fun v mv y pk z => ?_) (fun hd p y z kg => ?_) (fun v mv z mz => ?_) (fun P e => ⟨_, hon, e ▸ rw'⟩)
      fun y my => ?_
    · rw [one mv] at z ⊢
      rcases A.born pk (five pk z.2.2) with q | ⟨d, nm, y', o, q, q'⟩
      · exact absurd q z.1
      · obtain ⟨_, rfl, c1, d, c2, c3, c4, c5, _, _, _, _, c6, c7⟩ := (st.then cm).report _ _ _ _ q
        exact ⟨hon, nm, y', congrArg Prod.fst (List.head_eq_of_cons_eq (z.2.1.symm.trans (rr q))), q'.symm, rw' ▸ c1, d, rw' ▸ c2, c3, c4,
          old d c5, rid d c6 c7⟩
    · have z := (cm.wrote _ _ _ z).resolve_right fun ⟨_, a⟩ => a
      refine ((m.log _ fun _ _ h => by cases h).1 z).symm.imp id fun z => ?_
      have : ∃ f, r.2.2 = some f ∧ hd = P.hd ∧ y = f.key := by
        unfold logOf at z
        split at z
        · split at z
          · cases List.mem_singleton.1 z
          split at z
          · simp at z
          · cases hf : r.2.2 with
            | none => rw [hf] at z; simp at z
            | some f => rw [hf] at z; simp at z; exact ⟨f, rfl, z.1, z.2.2⟩
        · cases z
      obtain ⟨f, hf, rfl, rfl⟩ := this
      refine ⟨⟨Q, l.map (see (codeMachine code)), w'.files.take (w'.files.length - w.files.length)⟩, by simp [note, hQ],
        k.started.kind.1.1 (a2 ▸ kg), _, by rw [wr, hf]; exact List.mem_singleton.2 rfl, key_filePub _ (fo f hf) _⟩
    · rw [one mv] at mz ⊢
      dsimp only at mz ⊢
      rw [wr] at mz
      cases hf : r.2.2 with
      | none => rw [hf] at mz; cases mz
      | some f =>
        rw [hf] at mz
        cases List.mem_singleton.1 mz
        have dk := m.disk
        rw [hf, pw] at dk
        obtain ⟨d, d1, d2⟩ := dk
        have at1 : t₁.disk (party Q.who) = d :: t.disk (party Q.who) := by rw [d1]; exact if_pos rfl
        rcases st.disk with z | ⟨_, d', rfl, ⟨o, _, _, _, _, o1, o2⟩, z⟩
        · have := congrArg List.length (at1.symm.trans (congrFun z _)); simp at this
        · cases List.head_eq_of_cons_eq (at1.symm.trans ((congrFun z _).trans (if_pos rw'.symm)))
          exact ⟨d, cm.keeps _ (at1 ▸ List.mem_cons_self), by rw [name_filePub, d2.same.1], by rw [key_filePub _ (fo f hf), d2.same.2.1],
            old d o, rid d o1 (cm.log o2)⟩
    · rcases List.mem_append.1 my with my | my
      · split at my
        · next q =>
          split at my
          · next kg =>
            cases List.mem_singleton.1 my
            by_cases was : Q.store.1.take 1953 = 5 :: y.pk
            · exact .inl (k.born _ kg was)
            · refine .inr ⟨⟨Q, l.map (see (codeMachine code)), w'.files.take (w'.files.length - w.files.length)⟩, by simp [note, hQ], _, kg,
                was, rr q, ?_⟩
              have := A.report _ _ _ _ q
              rw [stored_noLeak, ← stored_see (code := code)] at this
              cases z : stored (l.map (see (codeMachine code))) <;> rw [z] at this
              · exact absurd this was
              · exact this
          · cases my
        · cases my
      · exact .inl ⟨y, my, rfl⟩
end Threshold.Moulin
