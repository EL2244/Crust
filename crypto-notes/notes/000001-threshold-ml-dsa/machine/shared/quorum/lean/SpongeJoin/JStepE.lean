import SpongeJoin.JStepE0
/-! What depends on ML-KEM or on the pad in Moulin/JStepE, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO Fields MM Spec Classical
variable [Kit]
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Tbl}
  {Ω : Pt → Big} {w : World Lang.Store} {s : Shadow} {t : RWorld K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {u L : Lim}

theorem red_call {U : Setup} {n : Nat} {P : Proc (Bytes × Nat)} (hs : s.w.procs[n]? = some P) {e : Entry}
    (he : e ∈ [Entry.first, .step, .begin, .phase, .close, .handed, .free, .assist]) (inp msg : Octets) :
    red code room W U E pad s (.call n e inp msg) =
      (give ((s.ix.getD n none).toList.flatMap fun j => cmds U j.2 (party P.who) j.1 e inp.nat msg.nat)).bind fun a =>
        (onto (askR E pad) (erased (code e) P.store.1 inp.nat msg.nat P.store.2 0 0 (shown e a))).map fun v =>
          (.seen v, called U s n P e inp.nat msg.nat a v) := by
  simp only [red, hs, if_pos he]; rfl

theorem follows_call (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Tuned Ω E pad)
    (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) (n e inp msg) (hu : (u.add (.call n e inp msg)).le L) :
    Follows code room Rep W hW E pad Ω w s t b u L (.call n e inp msg) := by
  have sp : s.w.procs[n]? = w.procs[n]?.map blankP := by rw [h.shadow.2.2.2, List.getElem?_map]
  cases hQ : w.procs[n]? with
  | none => exact follows_idle h (by simp only [stepP, step, hQ, onto]) (by simp only [red, sp, hQ, Option.map_none])
  | some Q =>
  rw [hQ, Option.map_some] at sp
  by_cases he : e ∈ [Entry.first, .step, .begin, .phase, .close, .handed, .free, .assist]
  case neg => exact follows_idle h (by simp only [stepP, step, hQ, if_neg he, onto]) (by simp only [red, sp, if_neg he])
  obtain ⟨hI, hA⟩ := hR.call W hW _ _ (tied Ω hE hp) (near Ω hp) e he inp.nat msg.nat Q.store (st_isBytes_nat _) (st_isBytes_nat _)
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
end Threshold.Moulin.Ora
