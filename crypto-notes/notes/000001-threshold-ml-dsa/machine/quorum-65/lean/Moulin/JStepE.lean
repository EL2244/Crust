import Moulin.JStepD
import Moulin.JCall
/-! A call on a process. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big} {w : World Lang.Store} {s : Shadow} {t : RWorld K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {u L : Lim}

theorem st_run_gives {P : Proc Lang.Store} {c : Call} {priv : Bytes} (put : Lang.Store → Bool → List (Proc Lang.Store)) {l : Lang.Events}
    (h : Gives Ω (onto (askE E pad) ((code c.e).events [P.store.1, P.store.2, c.inp, c.msg, priv, c.coins])) l)
    (hf : Ev.fault ∉ l) (ho : orderly l) (fl : w.flag = false) :
    ∃ w', Gives Ω (onto (askE E pad) (w.run (codeMachine code) P c priv put)) (.seen (l.map (see (codeMachine code))), w') ∧
      w'.ek = w.ek ∧ w'.secret = w.secret ∧
      w'.files = ((replies l).filter (·.2 ≠ [])).map (fun o => (P.who, o.1.take 6637, o.2)) ++ w.files ∧
      w'.procs = put ((stored l).getD P.store) ((replies l).any (·.1 ≠ [])) ∧ w.begun ⊆ w'.begun ∧ w'.flag = false ∧
      (c.e = .begin ∨ c.e = .assist ∧ P.who.2 ∉ asked c.inp → P.task.e = .batch → (∃ o ∈ replies l, o.1 ≠ []) →
        (P.who, asked c.inp, (P.task.msg.drop 1248).take 1952, c.msg) ∈ w'.begun) := by
  unfold World.run
  rw [st_onto_map']
  refine ⟨_, h.map _, rfl, rfl, rfl, rfl, fun x hx => ?_, by simp [fl, any_fault hf, ho], fun a a' a'' => ?_⟩
  · dsimp only
    split
    · exact List.mem_cons_of_mem _ hx
    · exact hx
  · dsimp only
    rw [if_pos ⟨a, a', a''⟩]; exact List.mem_cons_self
theorem st_advance_quiet (U : Setup) (f : Face) (e : Entry) (inp : Bytes) (went : Bool) : (advance U f e inp went .quiet).up = f.up := by
  cases e <;> simp only [advance, Face.mark] <;> repeat' split
  all_goals rfl
/-- The call, if it counts. -/
noncomputable def kept (c : Call) (a : Bool) : List Call := if c.Counts a then [c] else []
theorem took_eq {σ : Type} (Q : Proc σ) (c : Call) (a : Bool) (z : σ) : (if c.Counts a then
    { Q with calls := Q.calls ++ [c], said := if a then Q.calls ++ [c] else Q.said, store := z } else { Q with store := z } : Proc σ) =
    { Q with calls := Q.calls ++ kept c a, said := if c.Counts a ∧ a then Q.calls ++ [c] else Q.said, store := z } := by
  unfold kept
  by_cases h : c.Counts a
  · simp only [h, if_true, true_and]
  · simp only [h, if_false, false_and, List.append_nil]
theorem counts_iff {U : Setup} {o : Ops} {R : Option SP → Lang.Store → Prop} {P : SP} (hI : SInv U P) {c : Call} {z l}
    (A : Acts W R c.e z (call o U P c.e c.inp c.msg) l) :
    c.Counts ((replies l).any (·.1 ≠ [])) ↔ c.Counts (outOf (call o U P c.e c.inp c.msg).1 ≠ []) := by
  refine imp_congr_right fun he => ?_
  have f := phase_file (o := o) hI c.inp c.msg
  rw [← he] at f
  rw [A.reply, f]
  simp
theorem after_kept {U : Setup} {o : Ops} {R : Option SP → Lang.Store → Prop} {P : SP} {cs : List Call} (hI : SInv U (after U o P cs)) {c : Call} {z l}
    (A : Acts W R c.e z (call o U (after U o P cs) c.e c.inp c.msg) l) :
    after U o P (cs ++ kept c ((replies l).any (·.1 ≠ []))) = (call o U (after U o P cs) c.e c.inp c.msg).2.1 ∧
      logOf o (after U o P cs) c.e c.inp c.msg (call o U (after U o P cs) c.e c.inp c.msg) ⊆
        logged U o P (cs ++ kept c ((replies l).any (·.1 ≠ []))) := by
  unfold kept
  split
  · exact ⟨st_after_snoc .., by rw [logged_append]; exact List.subset_append_right ..⟩
  · next n =>
    obtain ⟨a, e1, e2⟩ := idle_call (o := o) hI c fun y => n ((counts_iff hI A).2 y)
    rw [List.append_nil, e1, e2]
    exact ⟨rfl, List.nil_subset _⟩
theorem st_find_snoc {l : List Call} {c x : Call} (h : l.find? (·.e = .first) = some x) : (l ++ [c]).find? (·.e = .first) = some x := by
  rw [List.find?_append, h]; rfl
theorem st_isBytes_nat (x : Octets) : IsBytes x.nat := fun b hb => by obtain ⟨v, -, rfl⟩ := List.mem_map.1 hb; exact v.isLt

/-- The model follows the call on a linked process. -/
theorem model_call {U : Setup} {R : Option SP → Lang.Store → Prop} (h : Rel U E W Ω R w s t b gs fs u) {n : Nat} {Q : Proc Lang.Store}
    {P₀ : SP} {x : Nat × Face} (hQ : w.procs[n]? = some Q) (hP : gs.getD n none = some P₀) (k : Linked U E W Ω R w s.keys t b Q P₀ x)
    (c1 : u.n + 1 ≤ L.n) (c2 : u.g ≤ L.g) (e : Entry) (inp msg : Bytes) :
    let P := after U (opsOf Ω E) P₀ Q.calls; let r := call (opsOf Ω E) U P e inp msg
    let f := advance U x.2 e inp (cmds U x.2 (party Q.who) x.1 e inp msg ≠ []) r.1
    ∃ t' b', Gives Ω (playR codec L U E (give (cmds U x.2 (party Q.who) x.1 e inp msg)) t b) ((r.1, t'), b') ∧
      Moves U E Ω t b x.1 P e inp msg r t' b' ∧ (f = face r.2.1 ∨ Stuck r.2.1 ∧ (f.up = false → r.2.1.dead = true)) ∧
      writes x.2 e r.1 = r.2.2.isSome := by
  intro P r f
  obtain ⟨rp, p1, bx⟩ := k.box
  have pw : P.p = party Q.who := (st_after_keeps Q.calls P₀ k.started.inv).1.trans k.started.who.1
  by_cases st : Stuck P
  · have hf : x.2.up = false → P.dead = true := k.face.elim (fun z up => by
      have a := k.inv.fresh (by rw [z] at up; simpa [face] using up)
      exact st.resolve_right fun c => by rw [a.1] at c; exact nomatch c.2) (·.2)
    have e1 : r = still P := stuck_call k.inv st ..
    obtain ⟨t', b', g, m⟩ := stuck_box (L := L) (E := E) k.inv st p1 bx h.good k.appr x.2 hf e inp msg
    rw [pw] at g
    refine ⟨t', b', by rw [e1]; exact g, by rw [e1]; exact m, .inr ?_, by rw [e1]; rfl⟩
    simp only [f]; rw [e1]; exact ⟨st, fun up => hf ((st_advance_quiet ..).symm.trans up)⟩
  · have ef : x.2 = face P := k.face.resolve_right fun z => st z.1
    obtain ⟨a1, a2, a3, -⟩ := h.counts
    obtain ⟨t', b', g, m⟩ := call_box (L := L) (E := E) k.inv st p1 bx h.good k.appr (by omega) (by omega) (fun z c =>
      Nat.lt_of_lt_of_le (h.room hQ hP ((st_after_keeps Q.calls P₀ k.started.inv).2.1 ▸ z) c) c2) e inp msg
    have fc := face_call (o := opsOf Ω E) k.inv st (party Q.who) x.1 e inp msg
    rw [pw, ← ef] at g
    rw [← ef] at fc
    exact ⟨t', b', g, m, fc.1.imp Eq.symm id, fc.2⟩

/-- The process after the call is linked. -/
theorem st_linked {U : Setup} {R : Option SP → Lang.Store → Prop} {Q : Proc Lang.Store} {P₀ : SP} {x : Nat × Face}
    (k : Linked U E W Ω R w s.keys t b Q P₀ x) {c : Call} (hc : IsBytes c.inp) {t' : RWorld K} {b₁ b' : BK} {w' : World Lang.Store}
    {keys : List Key} {f : Face} {l : Lang.Events} {r : Res} (hr : r = call (opsOf Ω E) U (after U (opsOf Ω E) P₀ Q.calls) c.e c.inp c.msg)
    (m : Moves U E Ω t b x.1 (after U (opsOf Ω E) P₀ Q.calls) c.e c.inp c.msg r t' b₁) (g : Ext b₁ b') (A : Acts W R c.e Q.store r l)
    (hf : f = face r.2.1 ∨ Stuck r.2.1 ∧ (f.up = false → r.2.1.dead = true))
    (hk : s.keys ⊆ keys ∧ ∀ d n y z, r.1 = .report d n y z → Q.task.e = .keygen → y ∈ keys)
    (hb : w.begun ⊆ w'.begun ∧ (c.e = .begin ∨ c.e = .assist ∧ Q.who.2 ∉ asked c.inp → Q.task.e = .batch → (∃ o ∈ replies l, o.1 ≠ []) →
      (Q.who, asked c.inp, (Q.task.msg.drop 1248).take 1952, c.msg) ∈ w'.begun)) :
    Linked U E W Ω R w' keys t' b' { Q with
      calls := Q.calls ++ kept c ((replies l).any (·.1 ≠ []))
      said := if c.Counts ((replies l).any (·.1 ≠ [])) ∧ (replies l).any (·.1 ≠ []) then Q.calls ++ [c] else Q.said
      store := (stored l).getD Q.store } P₀ (x.1, f) := by
  have ci := counts_iff k.inv (hr ▸ A)
  rw [← took_eq]
  by_cases cn : c.Counts ((replies l).any (·.1 ≠ []))
  case neg =>
    rw [if_neg cn]
    obtain ⟨a, e1, -⟩ := idle_call (o := opsOf Ω E) k.inv c fun y => cn (ci.2 y)
    have e : r.2.1 = after U (opsOf Ω E) P₀ Q.calls := by rw [hr, e1]
    have ext := m.ext.1.trans g
    obtain ⟨rp, p1, p2⟩ := m.procs
    obtain ⟨rp₀, p3, -⟩ := k.box
    refine ⟨k.started.stay ext |> fun z => ⟨z.task, z.who, z.bytes, z.fresh, z.inv, z.nonce⟩, e ▸ A.next, k.inv,
      ⟨rp, by rw [p1]; exact List.getElem?_set_self (st_lt_of_get p3), e ▸ p2.stay g⟩, trivial, e ▸ hf,
      fun rid z => let ⟨y, y1, y2, y3⟩ := k.rid rid z; ⟨y, y1, y2, y3.stay ext⟩, k.first,
      fun y z => (m.log _ fun _ _ h => by cases h).2 (.inr (k.wrote y z)), fun pk z z' => ?_,
      fun hd rid i th I ms M y z => hb.1 (k.begun hd rid i th I ms M y z), k.said, k.loud⟩
    rcases A.born pk z' with q | ⟨d, n, y, v, q, q'⟩
    · obtain ⟨y, y1, y2⟩ := k.born pk z q; exact ⟨y, hk.1 y1, y2⟩
    · exact ⟨y, hk.2 d n y v q z, q'⟩
  rw [if_pos cn]
  have e : after U (opsOf Ω E) P₀ (Q.calls ++ [c]) = r.2.1 := by rw [st_after_snoc, hr]
  obtain ⟨a1, a2, a3, a4, a5⟩ := st_after_keeps (o := opsOf Ω E) Q.calls P₀ k.started.inv
  obtain ⟨-, -, -, -, -, b6, -, b8, b9⟩ := call_keeps (o := opsOf Ω E) k.inv c.e c.inp c.msg
  rw [← hr] at b6 b8 b9
  have ns : r.2.1.rid ≠ (after U (opsOf Ω E) P₀ Q.calls).rid ∨ ¬ Stuck r.2.1 → ¬ Stuck (after U (opsOf Ω E) P₀ Q.calls) := fun z st => by
    rw [hr, stuck_call k.inv st] at z
    exact z.elim (fun z => z rfl) fun z => z st
  have ext := m.ext.1.trans g
  refine ⟨k.started.stay ext |> fun z => ⟨z.task, z.who, z.bytes, z.fresh, z.inv, z.nonce⟩, e ▸ A.next, e ▸ hr ▸ sinv_call k.inv .., ?_,
    trivial, e ▸ hf, fun rid z => ?_, fun z st => ?_, fun y z => ?_, fun pk z z' => ?_, fun hd rid i th I ms M lm z => ?_, ?_,
    (loud_snoc _ _).2 ⟨k.loud, ci.1 cn⟩⟩
  · obtain ⟨rp, p1, p2⟩ := m.procs
    obtain ⟨rp₀, p3, -⟩ := k.box
    exact ⟨rp, by rw [p1]; exact List.getElem?_set_self (st_lt_of_get p3), e ▸ p2.stay g⟩
  · replace z : r.2.1.rid = some rid := e ▸ z
    cases old : (after U (opsOf Ω E) P₀ Q.calls).rid with
    | some rid₀ =>
      rw [b6 (by rw [old]; rfl), old] at z; cases z
      obtain ⟨y, y1, y2, y3⟩ := k.rid _ old
      exact ⟨y, st_find_snoc y1, y2, y3.stay ext⟩
    | none =>
      have ne : r.2.1.rid ≠ (after U (opsOf Ω E) P₀ Q.calls).rid := by rw [z, old]; nofun
      have fst : c.e = .first := Classical.not_not.1 fun q => ne (b8 q)
      have ra := (m.rid rid old z).stay g
      refine ⟨c, ?_, hc, by unfold RidAt at ra ⊢; rwa [a2, a3, a4, a5] at ra⟩
      show (Q.calls ++ [c]).find? _ = _
      rw [List.find?_append, k.first old (ns (.inl ne))]; simp [fst]
  · replace z : r.2.1.rid = none := e ▸ z
    replace st : ¬ Stuck r.2.1 := e ▸ st
    have old : (after U (opsOf Ω E) P₀ Q.calls).rid = none := by
      cases old : (after U (opsOf Ω E) P₀ Q.calls).rid with
      | none => rfl
      | some y => rw [b6 (by rw [old]; rfl), old] at z; cases z
    show (Q.calls ++ [c]).find? _ = _
    rw [List.find?_append, k.first old (ns (.inr st))]
    have : c.e ≠ .first := fun q => st (.inl (b9 q z))
    simp [this]
  · replace z : r.2.1.key = some y := e ▸ z
    refine (m.log _ fun _ _ h => by cases h).2 ?_
    rcases (key_call (o := opsOf Ω E) k.inv c.e c.inp c.msg).1 y (hr ▸ z) with q | q
    · exact .inr (k.wrote y q)
    · rw [← hr, a1, a2] at q; exact .inl q
  · rcases A.born pk z' with q | ⟨d, n, y, v, q, q'⟩
    · obtain ⟨y, y1, y2⟩ := k.born pk z q; exact ⟨y, hk.1 y1, y2⟩
    · exact ⟨y, hk.2 d n y v q z, q'⟩
  · replace z : _ ∈ logged U (opsOf Ω E) P₀ (Q.calls ++ [c]) := z
    rw [logged_append] at z
    rcases List.mem_append.1 z with q | q
    · exact hb.1 (k.begun hd rid i th I ms M lm q)
    · obtain ⟨q1, q2, -, -, q5, q6⟩ := begun_call c.e c.inp c.msg q k.inv
      obtain ⟨q3, q4⟩ := List.append_inj q2.1 (lm.trans q2.2.symm)
      have kb := k.started.kind.2.1 (a2 ▸ q5)
      have wi := k.started.who.2
      rw [if_neg (by rw [kb]; decide), k.started.who.1] at wi
      rw [q3, q4, asked_take]
      refine hb.2 (q1.imp_right fun v => ⟨v.1, fun y => v.2 (by rw [a4, wi]; exact asked_mask (by rw [asked_take]; exact y))⟩) kb ⟨_, A.reply ▸ List.mem_singleton.2 rfl, ?_⟩
      rw [← hr] at q6
      cases r.2.2 with
      | none => exact q6
      | some y => exact fun v => q6 (List.append_eq_nil_iff.1 v).2
  · dsimp only
    split
    · exact ⟨List.prefix_refl _, List.Subset.refl _⟩
    · next q =>
      refine ⟨k.said.1.trans (List.prefix_append ..), fun v z => ?_⟩
      rw [logged_append] at z
      refine k.said.2 ((List.mem_append.1 z).resolve_right fun z => q ?_)
      have := log_loud k.inv z
      rw [← hr] at this
      rw [A.reply]
      cases r.2.2 with
      | none => simpa using this
      | some y => simp [this]

/-- The shadow after a call with the answer a and the view v. -/
noncomputable def called (U : Setup) (s : Shadow) (h : Nat) (P : Proc (Bytes × Nat)) (e : Entry) (inp msg : Bytes) (a : RAns K)
    (v : List (Ev Bytes)) : Shadow :=
  let j := s.ix.getD h none
  { s with
    w := { s.w with
      procs := s.w.procs.set h { P with store := (lastPub v P.store.1, P.store.2) }
      files := (if j.any fun j => writes j.2 e a then [(P.who, ((replies v).headD ([], [])).1.take 6637, List.replicate 25280 0)] else []) ++
        s.w.files }
    ix := s.ix.set h (j.map fun x => (x.1, advance U x.2 e inp ((j.toList.flatMap fun j => cmds U j.2 (party P.who) j.1 e inp msg) ≠ []) a))
    keys := (match a with | .report _ _ k _ => if P.task.e = .keygen then [k] else [] | _ => []) ++ s.keys }
theorem red_call {U : Setup} {n : Nat} {P : Proc (Bytes × Nat)} (hs : s.w.procs[n]? = some P) {e : Entry}
    (he : e ∈ [Entry.first, .step, .begin, .phase, .close, .handed, .free, .assist]) (inp msg : Octets) :
    red code room W U E pad s (.call n e inp msg) =
      (give ((s.ix.getD n none).toList.flatMap fun j => cmds U j.2 (party P.who) j.1 e inp.nat msg.nat)).bind fun a =>
        (onto (askR E pad) (erased (code e) P.store.1 inp.nat msg.nat P.store.2 0 0 (shown e a))).map fun v =>
          (.seen v, called U s n P e inp.nat msg.nat a v) := by
  simp only [red, hs, if_pos he]; rfl

theorem follows_call (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad)
    (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) (n e inp msg) (hu : (u.add (.call n e inp msg)).le L) :
    Follows code room Rep W hW E pad Ω w s t b u L (.call n e inp msg) := by
  have sp : s.w.procs[n]? = w.procs[n]?.map blankP := by rw [h.shadow.2.2.2, List.getElem?_map]
  cases hQ : w.procs[n]? with
  | none => exact follows_idle h (by simp only [stepP, step, hQ, onto]) (by simp only [red, sp, hQ, Option.map_none])
  | some Q =>
  rw [hQ, Option.map_some] at sp
  by_cases he : e ∈ [Entry.first, .step, .begin, .phase, .close, .handed, .free, .assist]
  case neg => exact follows_idle h (by simp only [stepP, step, hQ, if_neg he, onto]) (by simp only [red, sp, if_neg he])
  obtain ⟨hI, hA⟩ := hR.call W hW _ _ (tied Ω hE hp) e he inp.nat msg.nat Q.store (st_isBytes_nat _) (st_isBytes_nat _)
  have e1 : stepP code W E pad w (.call n e inp msg) = onto (askE E pad) (w.run (codeMachine code) Q ⟨e, 0, inp.nat, msg.nat, []⟩ []
      fun z a => w.procs.set n { Q with
        calls := Q.calls ++ kept ⟨e, 0, inp.nat, msg.nat, []⟩ a
        said := if Call.Counts ⟨e, 0, inp.nat, msg.nat, []⟩ a ∧ a then Q.calls ++ [⟨e, 0, inp.nat, msg.nat, []⟩] else Q.said
        store := z }) := by
    simp only [stepP, step, hQ, if_pos he, took_eq]
  have sl := stored_len (O := oracleOf Ω E pad) (hR.checked e).2.1 Q.store [inp.nat, msg.nat, [], []]
  have cu : u.n + 1 ≤ L.n ∧ u.g ≤ L.g := ⟨hu.1, hu.2.2.2⟩
  unfold Follows
  rw [e1, red_call sp he]
  unfold Lang.marks at hI hA
  obtain ⟨hon, k⟩ := h.procs n Q hQ
  split at k
  · next hP =>
    have I := hI k.2.1
    obtain ⟨g1, b₂, g2, g3, g4⟩ := st_both (L := L) (U := setup W hW) (t := t) (ws := shown e .quiet) hR e Q.store.1 Q.store.2 inp.nat msg.nat [] []
      I.fault (by unfold Lang.marks; rw [I.shown]; exact List.nil_prefix) h.good
    obtain ⟨w', r1, r2, r3, r4, r5, r6, r7, -⟩ := st_run_gives (w := w) (P := Q) (c := ⟨e, 0, inp.nat, msg.nat, []⟩) _ g1 (fault_noLeak I.fault)
      (orderly_noLeak I.order) h.flag
    rw [← replies_noLeak, I.reply] at r4
    refine ⟨_, w', _, t, b₂, gs, fs, r1, by rw [k.1]; exact st_play_bind rfl (st_play_map g2 _), ?_⟩
    refine h.set (fo := none) (x := none) hW hQ
      ⟨r2, r3, r4, r5, r6, r7⟩ ⟨rfl, rfl, by simp only [called, k.1]; rfl, by simp only [called, blankP, lastPub, stored_see, sl],
        by simp only [called, k.1]; rfl, rfl, fun _ a => a⟩ (by rw [k.1]) ⟨rfl, fun _ _ => rfl, rfl, fun _ a => a, fun _ _ _ a => a⟩ rfl g3 g4
      (by rw [hP]; exact ⟨rfl, stored_noLeak _ ▸ I.next, stored_noLeak _ ▸ I.born⟩) h.keys (fun _ a _ => .inl a)
      ⟨Nat.le_succ _, Nat.le_add_right .., ?_, Nat.le_refl _, u.le_add _⟩
    have := st_countP_zip_set (fun x : Proc Lang.Store × Option SP => x.2.any fun P => decide (P.hd.kind = .keygen ∧
      (after (setup W hW) (opsOf Ω E) P x.1.calls).cs.isSome)) { Q with
        calls := Q.calls ++ kept ⟨e, 0, inp.nat, msg.nat, []⟩
          ((replies (Lang.trace (oracleOf Ω E pad) (code e) [Q.store.1, Q.store.2, inp.nat, msg.nat, [], []])).any (·.1 ≠ []))
        said := if Call.Counts ⟨e, 0, inp.nat, msg.nat, []⟩
          ((replies (Lang.trace (oracleOf Ω E pad) (code e) [Q.store.1, Q.store.2, inp.nat, msg.nat, [], []])).any (·.1 ≠ [])) ∧
          ((replies (Lang.trace (oracleOf Ω E pad) (code e) [Q.store.1, Q.store.2, inp.nat, msg.nat, [], []])).any (·.1 ≠ [])) then
          Q.calls ++ [⟨e, 0, inp.nat, msg.nat, []⟩] else Q.said
        store := (stored (Lang.trace (oracleOf Ω E pad) (code e) [Q.store.1, Q.store.2, inp.nat, msg.nat, [], []])).getD Q.store }
      _ _ n hQ (hP ▸ st_get_getD (h.size.1 ▸ st_lt_of_get hQ))
    have := h.counts.2.2.2.2.2.1
    unfold past at this ⊢
    rw [r5]; simp only [Option.any_none, Bool.false_eq_true, if_false] at *; omega
  · next P₀ hP =>
    obtain ⟨x, k1, k⟩ := k
    have A := hA _ k.rep
    obtain ⟨t', b₁, m1, m, m2, m3⟩ := model_call (L := L) h hQ hP k cu.1 cu.2 e inp.nat msg.nat
    obtain ⟨a1, a2, -⟩ := st_after_keeps (o := opsOf Ω E) Q.calls P₀ k.started.inv
    obtain ⟨b1, b2, -, -, -, -, b7, -⟩ := call_keeps (o := opsOf Ω E) k.inv e inp.nat msg.nat
    have ak := after_kept (c := ⟨e, 0, inp.nat, msg.nat, []⟩) k.inv A
    rw [replies_noLeak] at ak
    dsimp only at ak
    have rk := (key_call (o := opsOf Ω E) k.inv e inp.nat msg.nat).2
    generalize hr : call (opsOf Ω E) (setup W hW) (after (setup W hW) (opsOf Ω E) P₀ Q.calls) e inp.nat msg.nat = r at A m1 m m2 m3 b1 b2 b7 rk ak
    have pw : r.2.1.p = party Q.who := b1.trans (a1.trans k.started.who.1)
    obtain ⟨g1, b₂, g2, g3, g4⟩ := st_both (L := L) (U := setup W hW) (t := t') (ws := shown e r.1) hR e Q.store.1 Q.store.2 inp.nat msg.nat [] []
      A.fault A.shown m.good
    obtain ⟨w', r1, r2, r3, r4, r5, r6, r7, r8⟩ := st_run_gives (w := w) (P := Q) (c := ⟨e, 0, inp.nat, msg.nat, []⟩) _ g1 (fault_noLeak A.fault)
      (orderly_noLeak A.order) h.flag
    have rp := A.reply
    rw [replies_noLeak, pw] at rp
    rw [rp] at r4
    have fo := A.file
    rw [pw] at fo
    have wr : ∀ hd p y, .wrote hd p y ∈ t.log → REv.wrote hd p y ∈ t'.log := fun _ _ _ a => (m.log _ fun _ _ h => by cases h).2 (.inr a)
    have lk := st_linked k (c := ⟨e, 0, inp.nat, msg.nat, []⟩) (st_isBytes_nat _) hr.symm m g3.ext A m2
      (keys := (called (setup W hW) s n (blankP Q) e inp.nat msg.nat r.1 ((Lang.trace (oracleOf Ω E pad) (code e)
        [Q.store.1, Q.store.2, inp.nat, msg.nat, [], []]).map (see (codeMachine code)))).keys)
      ⟨fun _ a => List.mem_append_right _ a, fun d nm y z q q' => by
        simp only [called, q, blankP, q', if_true]; exact List.mem_append_left _ (List.mem_singleton.2 rfl)⟩ ⟨r6, by rw [replies_noLeak]; exact r8⟩
    rw [stored_noLeak, replies_noLeak] at lk
    refine ⟨_, w', _, t', b₂, gs, r.2.2.toList.map (Q.who, ·) ++ fs, r1,
      by rw [k1]; exact st_play_bind (by simpa [blankP] using m1) (st_play_map g2 _), ?_⟩
    refine h.set (fo := r.2.2) hW hQ ⟨r2, r3, ?_, r5, r6, r7⟩ ⟨rfl, rfl, ?_, by simp only [called, blankP, lastPub, stored_see, sl], rfl, rfl,
        fun _ a => List.mem_append_right _ a⟩ (by rw [Option.map_map]; rfl) ⟨?_, fun j a => ?_, m.rest.1, m.rest.2.1, wr⟩ ?_
        (Grows.trans ⟨m.ext.1, m.ext.2.1, m.ext.2.2⟩ g3) g4 (by
          rw [hP, k1]; simp only [Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact ⟨_, rfl, lk⟩) (fun y hy => ?_)
        (fun v a a' => ((m.log v a').1 a).symm.imp id fun z => ⟨P₀, hP, ak.2 z⟩)
        ⟨m.counts.1, m.counts.2.1, ?_, Nat.le_refl _, u.le_add _⟩
    · rw [r4]
      cases hf : r.2.2 with
      | none => rfl
      | some y =>
        have ne : fileSec W (party Q.who) y ≠ [] := fun z => by have := st_length_fileSec (fo y hf); rw [z] at this; cases this
        simp [ne, List.take_left' (st_length_filePub (fo y hf))]
    · simp only [called, k1, Option.any_some, m3, replies_see, rp, blankP]
      cases hf : r.2.2 with
      | none => rfl
      | some y => simp [-List.reduceReplicate, List.take_left' (st_length_filePub (fo y hf))]
    · obtain ⟨_, p1, -⟩ := m.procs; rw [p1, List.length_set]
    · obtain ⟨_, p1, -⟩ := m.procs; rw [p1, List.getElem?_set_ne (a x k1).symm]
    · have d := m.disk
      cases hf : r.2.2 with
      | none => rw [hf] at d; exact d
      | some y =>
        rw [hf, a1, k.started.who.1] at d
        obtain ⟨d, d1, d2⟩ := d
        exact ⟨fo y hf, d, d1, d2.stay g3.ext⟩
    · rcases List.mem_append.1 hy with z | z
      · split at z
        · next q =>
          split at z
          · next q' => cases List.mem_singleton.1 z; exact ⟨_, _, wr _ _ _ (k.wrote _ (rk _ _ _ _ q)), k.started.kind.1.2 q'⟩
          · cases z
        · cases z
      · obtain ⟨hd, p, z1, z2⟩ := h.keys y z; exact ⟨hd, p, wr _ _ _ z1, z2⟩
    · have := st_countP_zip_set (fun x : Proc Lang.Store × Option SP => x.2.any fun P => decide (P.hd.kind = .keygen ∧
        (after (setup W hW) (opsOf Ω E) P x.1.calls).cs.isSome)) { Q with
          calls := Q.calls ++ kept ⟨e, 0, inp.nat, msg.nat, []⟩
            ((replies (Lang.trace (oracleOf Ω E pad) (code e) [Q.store.1, Q.store.2, inp.nat, msg.nat, [], []])).any (·.1 ≠ []))
          said := if Call.Counts ⟨e, 0, inp.nat, msg.nat, []⟩
            ((replies (Lang.trace (oracleOf Ω E pad) (code e) [Q.store.1, Q.store.2, inp.nat, msg.nat, [], []])).any (·.1 ≠ [])) ∧
            ((replies (Lang.trace (oracleOf Ω E pad) (code e) [Q.store.1, Q.store.2, inp.nat, msg.nat, [], []])).any (·.1 ≠ [])) then
            Q.calls ++ [⟨e, 0, inp.nat, msg.nat, []⟩] else Q.said
          store := (stored (Lang.trace (oracleOf Ω E pad) (code e) [Q.store.1, Q.store.2, inp.nat, msg.nat, [], []])).getD Q.store }
        _ _ n hQ (hP ▸ st_get_getD (h.size.1 ▸ st_lt_of_get hQ))
      have c1 := h.counts.2.2.2.2.2.1
      have c2 := m.counts.2.2
      unfold past at c1 ⊢
      rw [r5]
      simp only [Option.any_some, ak.1, decide_eq_true_eq] at this
      rw [a2] at c2
      cases hc : (after (setup W hW) (opsOf Ω E) P₀ Q.calls).cs with
      | none => rw [hc] at this c2; simp only [Option.isSome_none, Bool.false_eq_true, and_false, if_false, true_and] at this c2; omega
      | some z =>
        rw [hc] at this c2 b7
        simp only [b7 rfl, Option.isSome_some, and_true, reduceCtorEq, false_and, and_false, if_false] at this c2; omega
end Threshold.Moulin
