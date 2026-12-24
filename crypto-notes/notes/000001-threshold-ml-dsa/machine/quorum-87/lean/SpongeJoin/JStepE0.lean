import Moulin.JStepE
import SpongeJoin.JStepD
import SpongeJoin.JCall
/-! What depends on ML-KEM or on the pad in Moulin/JStepE, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO Fields MM Spec Classical
variable [Kit]
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {W : Num → Com} {E : Env} {pad : Tbl} {Ω : Pt → Big}
  {w : World Lang.Store} {s : Shadow} {t : RWorld K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {u L : Lim}

theorem st_run_gives {P : Proc Lang.Store} {c : Call} {priv : Bytes} (put : Lang.Store → Bool → List (Proc Lang.Store)) {l : Lang.Events}
    (h : Gives Ω (onto (askE E pad) ((code c.e).events [P.store.1, P.store.2, c.inp, c.msg, priv, c.coins])) l)
    (hf : Ev.fault ∉ l) (ho : orderly l) (fl : w.flag = false) :
    ∃ w', Gives Ω (onto (askE E pad) (w.run (codeMachine code) P c priv put)) (.seen (l.map (see (codeMachine code))), w') ∧
      w'.ek = w.ek ∧ w'.secret = w.secret ∧
      w'.files = ((replies l).filter (·.2 ≠ [])).map (fun o => (P.who, o.1.take 8813, o.2)) ++ w.files ∧
      w'.procs = put ((stored l).getD P.store) ((replies l).any (·.1 ≠ [])) ∧ w.begun ⊆ w'.begun ∧ w'.flag = false ∧
      (c.e = .begin ∨ c.e = .assist ∧ P.who.2 ∉ asked c.inp → P.task.e = .batch → (∃ o ∈ replies l, o.1 ≠ []) →
        (P.who, asked c.inp, (P.task.msg.drop 1632).take 2592, c.msg) ∈ w'.begun) := by
  unfold World.run
  rw [st_onto_map']
  refine ⟨_, h.map _, rfl, rfl, rfl, rfl, fun x hx => ?_, by simp [fl, any_fault hf, ho], fun a a' a'' => ?_⟩
  · dsimp only
    split
    · exact List.mem_cons_of_mem _ hx
    · exact hx
  · dsimp only
    rw [if_pos ⟨a, a', a''⟩]; exact List.mem_cons_self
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
      (Q.who, asked c.inp, (Q.task.msg.drop 1632).take 2592, c.msg) ∈ w'.begun)) :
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

end Threshold.Moulin.Ora
