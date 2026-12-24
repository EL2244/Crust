import Potluck.Single.ForgeDefs
/-! The invariant of the simulated game: every programmed admissible answer belongs to an issued signature. -/
namespace Faest.Single.Forge
open Prog hiding pure bind
open Ctx
variable {C : Ctx} {α β : Type}

/-! ## Possible outputs of a program whose queries are answered from a table -/

def Runs {m : Nat} (c : Cache m) : Prog (RO m) α → α → Prop
  | .pure a, x => a = x
  | .unif _ k, x => ∃ i, Runs c (k i) x
  | .query q k, x => ∃ a, c.lookup q = some a ∧ Runs c (k a) x

theorem runs_bind {m : Nat} {c : Cache m} {p : Prog (RO m) α} {g : α → Prog (RO m) β} {x : β}
    (h : Runs c (p.bind g) x) : ∃ a, Runs c p a ∧ Runs c (g a) x := by
  induction p with
  | pure a => exact ⟨a, rfl, h⟩
  | unif n k ih =>
    obtain ⟨i, h⟩ := h
    obtain ⟨a, h1, h2⟩ := ih i h
    exact ⟨a, ⟨i, h1⟩, h2⟩
  | query q k ih =>
    obtain ⟨b, hb, h⟩ := h
    obtain ⟨a, h1, h2⟩ := ih b h
    exact ⟨a, ⟨b, hb, h1⟩, h2⟩

theorem runs_evalIn {m : Nat} {c : Cache m} {p : Prog (RO m) α} {x : α} (h : Runs c p x) (hn : NoCoin p) :
    evalIn c p = some x := by
  induction p with
  | pure a => exact congrArg some h
  | unif n k ih => exact hn.elim
  | query q k ih =>
    obtain ⟨b, hb, h⟩ := h
    simp only [evalIn, hb, Option.bind_some]
    exact ih b h (hn b)

theorem runs_genuine {P c : Cache C.P.M} (hP : ∀ e ∈ P, hasTag .H23 e.1 = true) {p : Prog C.O α} {x : α}
    (h : Runs (P ++ c) p x) (hn : NoCoin p) (h23 : AtMost (S := C.O) (hasTag .H23) p 0) : evalIn c p = some x := by
  rw [← evalIn_append_avoid hP h23]; exact runs_evalIn h hn

theorem run_runs (p : Prog C.O α) (st : C.St) (c : Cache C.P.M) :
    All (fun r : (α × C.St) × Cache C.P.M => Ext c r.2 ∧ Runs (st.prog ++ r.2) p r.1.1)
      (Faest.run (C.run (ask (S := C.O)) p st) c) := by
  induction p generalizing st c with
  | pure a => exact ⟨Ext.refl _, rfl⟩
  | unif n k ih => exact fun i => (ih i st c).mono fun r h => ⟨h.1, i, h.2⟩
  | query q k ih =>
    show All _ (Faest.run ((C.logged (ask (S := C.O)) q st).bind _) c)
    unfold logged
    split
    · rename_i a ha
      refine (ih a st c).mono fun r h => ⟨h.1, a, ?_, h.2⟩
      simp only [List.lookup_append, ha, Option.some_or]
    · rename_i ha
      rw [bind_assoc', all_run_bind]
      apply all_run_ask
      · intro a hc
        refine (ih a { st with log := q :: st.log } c).mono fun r h => ⟨h.1, a, ?_, h.2⟩
        simp only [List.lookup_append, ha, Option.none_or, h.1 q a hc]
      · intro hc a
        refine (ih a { st with log := q :: st.log } ((q, a) :: c)).mono fun r h =>
          ⟨(Ext.cons hc a).trans h.1, a, ?_, h.2⟩
        simp only [List.lookup_append, ha, Option.none_or, h.1 q a (lookup_cons_self q a c)]

/-! ## The invariant -/

def SigOK (pk : PK C.P) (calls : List C.SprCall) (c : Cache C.P.M) (σ : Signature C.P) : Prop :=
  C.openingOk (σ.ch3.setWidth _) σ.nodes.toList = true ∧ ∃ lbl, evalIn c (C.label pk) = some lbl ∧
    (⟨lbl, σ.ch3.setWidth _, σ.ivpre, σ.nodes.toList.take (C.revealed (σ.ch3.setWidth _)).length⟩ : C.SprCall) ∈ calls

def OnlyLast (C : Ctx) (l : List C.Ans) : Prop :=
  ∀ a i, (a, i) ∈ l.zipIdx → C.admissible (a.setWidth _) = true → i = l.length - 1 ∧ a = l.getLastD 0

def TokOK (pk : PK C.P) (calls : List C.SprCall) (c : Cache C.P.M) (t : Token C) : Prop :=
  OnlyLast C t.2 ∧ ∀ mu σ, Single.sigOf C t mu = some σ → SigOK pk calls c σ ∧ ∃ v : View C, Reads c pk σ v ∧
    lastInput pk σ v mu = C.z3' t.1.pub.ch2 t.1.a.toList mu (BitVec.ofNat 32 (t.2.length - 1))

variable {pk : PK C.P} {calls calls' : List C.SprCall} {c c' : Cache C.P.M} {b : Book C (Token C)} {st st' : C.St}

theorem SigOK.grow {σ} (h : SigOK pk calls c σ) (hs : calls ⊆ calls') (hx : Ext c c') : SigOK pk calls' c' σ :=
  let ⟨h1, l, h2, h3⟩ := h
  ⟨h1, l, (evalIn_ext hx h2).1, hs h3⟩

theorem TokOK.grow {t} (h : TokOK pk calls c t) (hs : calls ⊆ calls') (hx : Ext c c') : TokOK pk calls' c' t :=
  ⟨h.1, fun mu σ e => let ⟨h1, v, h2, h3⟩ := h.2 mu σ e; ⟨h1.grow hs hx, v, h2.grow hx, h3⟩⟩

structure Holds (pk : PK C.P) (b : Book C (Token C)) (st : C.St) (calls : List C.SprCall) (c : Cache C.P.M) :
    Prop where
  nodup : KeysNodup c
  log : ∀ e ∈ c, e.1 ∈ st.log
  tag : ∀ e ∈ st.prog, hasTag .H23 e.1 = true
  toks : ∀ t, some t ∈ b.presigs → TokOK pk calls c t
  memo : ∀ x σ, (x, some σ) ∈ b.memo → SigOK pk calls c σ
  sigs : ∀ m σ, (m, some σ) ∈ b.signed → SigOK pk calls c σ
  prog : ∀ e ∈ st.prog, C.admissible (e.2.setWidth _) = true → ∃ msg σ mu, ∃ v : View C, (msg, some σ) ∈ b.signed ∧
    σ.ch3 = e.2.setWidth _ ∧ evalIn c (C.digest pk msg) = some mu ∧ Reads c pk σ v ∧ lastInput pk σ v mu = e.1.inp

theorem Holds.grow (h : Holds pk b st calls c) (hp : st'.prog = st.prog) (hs : calls ⊆ calls') (hx : Ext c c')
    (hn : KeysNodup c') (hl : ∀ e ∈ c', e.1 ∈ st'.log) : Holds pk b st' calls' c' :=
  ⟨hn, hl, by rw [hp]; exact h.tag, fun t e => (h.toks t e).grow hs hx, fun x σ e => (h.memo x σ e).grow hs hx,
    fun x σ e => (h.sigs x σ e).grow hs hx, by
      rw [hp]; intro e he ha
      obtain ⟨msg, σ, mu, v, h1, h2, h3, h4, h5⟩ := h.prog e he ha
      exact ⟨msg, σ, mu, v, h1, h2, (evalIn_ext hx h3).1, h4.grow hx, h5⟩⟩

theorem Holds.logged (h : Holds pk b st calls c) (p : Prog C.O α) :
    All (fun r : (α × C.St) × Cache C.P.M => Holds pk b r.1.2 calls r.2 ∧ Ext c r.2 ∧ Runs (r.1.2.prog ++ r.2) p r.1.1)
      (Faest.run (C.run (ask (S := C.O)) p st) c) :=
  ((run_spec p st c h.nodup h.log).and (run_runs p st c)).mono fun _ ⟨⟨h1, _, _, h4, h5, h6, _⟩, _, h7⟩ =>
    ⟨h.grow h1 (List.Subset.refl _) h4 h5 h6, h4, by rw [h1]; exact h7⟩

theorem Holds.issue (h : Holds pk b st calls c) (msg : Bits) {o : Option (Signature C.P)}
    (ho : ∀ σ, o = some σ → SigOK pk calls c σ) : Holds pk { b with signed := (msg, o) :: b.signed } st calls c := by
  refine ⟨h.nodup, h.log, h.tag, h.toks, h.memo, fun m σ e => ?_, fun e he ha => ?_⟩
  · rcases List.mem_cons.1 e with e | e
    · exact ho σ (congrArg Prod.snd e).symm
    · exact h.sigs m σ e
  · obtain ⟨m, σ, mu, v, h1, h2⟩ := h.prog e he ha
    exact ⟨m, σ, mu, v, List.mem_cons_of_mem _ h1, h2⟩

theorem Holds.fin (h : Holds pk b st calls c) {t msg mu} (ht : TokOK pk calls c t)
    (hm : evalIn c (C.digest pk msg) = some mu) :
    Holds pk { b with signed := (msg, Single.sigOf C t mu) :: b.signed } (program C t mu st) calls c := by
  have g := h.issue msg fun σ e => (ht.2 mu σ e).1
  refine ⟨g.nodup, g.log, fun e he => ?_, g.toks, g.memo, g.sigs, fun e he ha => ?_⟩
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨x, _, rfl⟩ := List.mem_map.1 he; rfl
    · exact g.tag e he
  · rcases List.mem_append.1 he with he' | he'
    · obtain ⟨⟨a, i⟩, hx, rfl⟩ := List.mem_map.1 he'
      obtain ⟨rfl, rfl⟩ := ht.1 a i hx ha
      have e : Single.sigOf C t mu =
          some (C.assemble t.1.pub t.1.a mu (lastOf C t.2) (BitVec.ofNat 32 (t.2.length - 1)) t.1.nodes) := ite_eq_left ha
      obtain ⟨-, v, h1, h2⟩ := ht.2 mu _ e
      exact ⟨msg, _, mu, v, List.mem_cons.2 (.inl (by rw [e])), rfl, hm, h1, h2⟩
    · exact g.prog e he' ha

theorem assemble_eq (ivpre uh iv keys coms cc cm d ut vt ch2) (a0 : C.K) (a : Vector C.K 6) (mu) (ch3 : C.Key)
    (ctr) (nodes : List C.Key) :
    C.assemble ⟨ivpre, C.openedComs (ch3.setWidth _) coms (C.leaves uh iv keys), cc, cm, d, ut, vt, ch2⟩
        (#v[a0] ++ a) mu ch3 ctr nodes =
      ⟨cc, cm, ut, d, C.addMu mu a, coms, Vector.ofFn fun t => nodes.getD t 0, ch3, ivpre, ctr⟩ := by
  unfold assemble
  simp only [Signature.mk.injEq, true_and, and_true]
  refine ⟨congrArg _ ?_, ?_⟩
  · apply Vector.ext; intro i hi
    rw [Vector.getElem_ofFn]
    show (#v[a0] ++ a).toArray.getD (i + 1) 0 = _
    rw [Vector.toArray_append, Array.getD_eq_getD_getElem?, Array.getElem?_append_right (by simp)]
    simp [hi]
  · apply Vector.ext; intro i hi
    rw [Vector.getElem_ofFn, openedComs_leaves, range_map_getD _ _ hi, range_map_getD _ _ (idx_lt _ i), ite_eq_left rfl]
    simp [Vector.getD, hi]

theorem tokOK_of_runs (hP : ParamsOK C.P) {P : Cache C.P.M} (hT : ∀ e ∈ P, hasTag .H23 e.1 = true)
    {ans lbl ivpre x} {nodes : List C.Key} (hlast : OnlyLast C ans)
    (hl : nodes.length = (C.revealed (openingOf C ans)).length) (e0 : evalIn c (C.label pk) = some lbl)
    (h : Runs (P ++ c) (simDraft C pk lbl (openingOf C ans) (ivpre, nodes)) x) :
    TokOK pk (⟨lbl, openingOf C ans, ivpre, nodes⟩ :: calls) c (x.1, ans) := by
  refine ⟨hlast, fun mu σ hσ => ?_⟩
  unfold Single.sigOf at hσ
  dsimp only at hσ ⊢
  split at hσ
  case isFalse => cases hσ
  rename_i ha
  have hn := ((admissible_iff hP _).1 ha).2
  have hδ : openingOf C ans = (lastOf C ans).setWidth _ := ite_eq_left ha
  rw [hδ] at hl h ⊢
  unfold simDraft at h
  simp only [bind_eq, pure_eq] at h
  obtain ⟨coms, -, h⟩ := runs_bind h
  obtain ⟨cc, -, h⟩ := runs_bind h
  obtain ⟨cm, -, h⟩ := runs_bind h
  obtain ⟨iv, e1, h⟩ := runs_bind h
  obtain ⟨uh, e2, h⟩ := runs_bind h
  obtain ⟨rc, e3, h⟩ := runs_bind h
  obtain ⟨ch1, e4, h⟩ := runs_bind h
  obtain ⟨d, -, h⟩ := runs_bind h
  obtain ⟨ut, -, h⟩ := runs_bind h
  obtain ⟨ch2, e5, h⟩ := runs_bind h
  obtain ⟨a, -, h⟩ := runs_bind h
  obtain rfl : _ = x := h
  obtain rfl := (assemble_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans (Option.some.inj hσ)
  refine ⟨⟨openingOk_pad _ hl hn, lbl, e0, ?_⟩, ⟨lbl, iv, uh, rc, ch1, ch2⟩, ⟨e0,
    runs_genuine hT e1 (Ctx.noCoin_hash _ _ _) (hash_no23 (by decide) _ _),
    runs_genuine hT e2 (Ctx.noCoin_uhash _) (uhash_no23 _), ?_,
    runs_genuine hT e4 (Ctx.noCoin_hash _ _ _) (hash_no23 (by decide) _ _),
    runs_genuine hT e5 (Ctx.noCoin_hash _ _ _) (hash_no23 (by decide) _ _)⟩, ?_⟩
  · dsimp only
    rw [← hl, pad_take (T := C.P.Topen) nodes (hl ▸ hn)]; exact List.mem_cons_self
  · dsimp only
    rw [reconstruct_congr (openedKeys_pad _ _ hl hn)]
    exact runs_genuine hT e3 (noCoin_reconstruct' _ _ _ _ _ _ _) (reconstruct_no23 _ _ _ _ _ _ _)
  · dsimp only [lastInput]
    rw [addMu_addMu]
    exact congrArg (C.z3' ch2 · mu _) (Vector.toList_append (xs := #v[_]) (ys := a)).symm

/-! ## Running the game -/

abbrev signer (pk : PK C.P) : Handler (SignerSig C (Token C)) C.SprSig (SimSt C) :=
  simSigner C C.sprRO (fun lbl δ => ask (S := C.SprSig) (.new lbl δ)) (simDraft C pk) pk

/-- Every run of `p` against the simulated signer ends in `P`. -/
def Post (pk : PK C.P) (p : Prog (SignerSig C (Token C)) α) (s : SimSt C) (calls : List C.SprCall)
    (c : Cache C.P.M) (P : α → SimSt C → List C.SprCall → Cache C.P.M → Prop) : Prop :=
  All (fun r : ((α × SimSt C) × List C.SprCall) × Cache C.P.M => P r.1.1.1 r.1.1.2 r.1.2 r.2)
    (Faest.run ((p.simulate (signer pk) s).simulate C.sprOracles calls) c)

variable {s : SimSt C}

theorem post_bind {p : Prog (SignerSig C (Token C)) α} {g : α → Prog (SignerSig C (Token C)) β} {P P'}
    (h : Post pk p s calls c P) (hg : ∀ a s calls c, P a s calls c → Post pk (g a) s calls c P') :
    Post pk (p.bind g) s calls c P' := by
  unfold Post
  rw [simulate_bind, simulate_bind, all_run_bind]
  exact All.mono h fun r hr => hg _ _ _ _ hr

theorem post_pure {a : α} {P : α → SimSt C → List C.SprCall → Cache C.P.M → Prop} (h : P a s calls c) :
    Post pk (.pure a) s calls c P := h

theorem post_fin {t mu} {g : Vector C.K 7 × Option (Signature C.P) → Prog (SignerSig C (Token C)) β} {P}
    (h : Post pk (g (t.1.a, Single.sigOf C t mu)) (program C t mu s.1, s.2) calls c P) :
    Post pk ((ask (S := SignerSig C (Token C)) (.fin t mu)).bind g) s calls c P := h

theorem viaRO_signer (p : Prog C.O α) (s : SimSt C) :
    (viaRO C p).simulate (signer pk) s = (C.run C.sprRO p s.1).bind fun r => .pure (r.1, r.2, s.2) := by
  induction p generalizing s with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext fun i => ih i s)
  | query q k ih =>
    show ((C.logged C.sprRO q s.1).bind fun r => .pure (r.1, r.2, s.2)).bind
      (fun r : C.Ans × SimSt C => (viaRO C (k r.1)).simulate (signer pk) r.2) =
      ((C.logged C.sprRO q s.1).bind fun r => C.run C.sprRO (k r.1) r.2).bind _
    rw [bind_assoc', bind_assoc']
    exact congrArg _ (funext fun r => ih r.1 _)

theorem Holds.ro (h : Holds pk b s.1 calls c) (p : Prog C.O α) :
    Post pk (viaRO C p) s calls c fun x s' calls' c' => Holds pk b s'.1 calls' c' ∧ Runs (s'.1.prog ++ c') p x := by
  unfold Post
  rw [viaRO_signer, simulate_bind, run_spr, bind_assoc', all_run_bind]
  exact (h.logged p).mono fun r hr => ⟨hr.1, hr.2.2⟩

/-- The oracle `pre`, with `n` counters. -/
theorem Holds.preWith (hP : ParamsOK C.P) (h : Holds pk b s.1 calls c) (n : Nat) :
    All (fun r : (((C.Pub × Token C) × SimSt C) × List C.SprCall) × Cache C.P.M =>
        Holds pk b r.1.1.2.1 r.1.2 r.2 ∧ Ext c r.2 ∧ TokOK pk r.1.2 r.2 r.1.1.1.2)
      (Faest.run (((C.sampleUntil (S := C.SprSig) n).bind fun ans => (C.run C.sprRO (C.label pk) s.1).bind fun lbl =>
        (ask (S := C.SprSig) (.new lbl.1 (openingOf C ans))).bind fun o =>
        (C.run C.sprRO (simDraft C pk lbl.1 (openingOf C ans) o) lbl.2).bind fun r =>
          .pure ((r.1.1.pub, r.1.1, ans), r.2, r.1.2 :: s.2)).simulate C.sprOracles calls) c) := by
  rw [simulate_bind, sampleUntil_spr, bind_assoc', all_run_bind]
  have hs0 : All (fun r => r.2 = c) (Faest.run (C.sampleUntil (S := C.O) n) c) := by
    have := all_run_noQuery (P := fun r : List C.Ans × Cache C.P.M => r.2 = c) (g := .pure) (c := c)
      (sampleUntil_noQuery (C := C) n) fun _ => rfl
    rwa [bind_pure'] at this
  refine (((sampleUntil_last (C := C) n).simulate lazyRO c).and hs0).mono fun ⟨ans, c0⟩ ⟨hlast, e⟩ => ?_
  dsimp only at e hlast
  subst e
  rw [pure_bind', simulate_bind, run_spr, bind_assoc', all_run_bind]
  refine (h.logged _).mono fun ⟨⟨lbl, st1⟩, c1⟩ ⟨h1, x1, r1⟩ => ?_
  have e0 := runs_genuine h1.tag r1 (noCoin_label _) (label_no23 _)
  rw [pure_bind', simulate_bind, sim_new]
  simp only [bind_assoc', pure_bind', simulate_bind (S := C.SprSig) C.sprOracles, run_spr, simulate_pure]
  refine all_run_noQuery (atMost_bits _ _) fun ivpre =>
    all_run_noQuery (atMost_vec0 (atMost_bits _ _) _) fun nodes => ?_
  rw [all_run_bind]
  exact (h1.logged _).mono fun r ⟨h2, x2, r2⟩ =>
    ⟨h2.grow rfl (List.subset_cons_self _ _) (Ext.refl _) h2.nodup h2.log, x1.trans x2,
      tokOK_of_runs hP h2.tag hlast (by simp) (evalIn_ext x2 e0).1 r2⟩

theorem Holds.pre (hP : ParamsOK C.P) (h : Holds pk b s.1 calls c) :
    Post pk (ask (S := SignerSig C (Token C)) .pre) s calls c fun x s' calls' c' =>
      Holds pk b s'.1 calls' c' ∧ Ext c c' ∧ TokOK pk calls' c' x.2 := by
  unfold Post
  rw [simulate_ask (signer pk) .pre s]
  simp only [signer, simSigner, bind_eq, pure_eq]
  exact h.preWith hP (2 ^ 32)

theorem Holds.step (hP : ParamsOK C.P) (h : Holds pk b s.1 calls c) (q : C.PreQ) :
    Post pk (serve C pk q b) s calls c fun x s' calls' c' => Holds pk x.2 s'.1 calls' c' := by
  cases q with
  | ro q =>
    have e : serve C pk (.ro q) b = (viaRO C (ask (S := C.O) q)).bind fun a =>
      .pure (a, { b with guesses := guessOf C q ++ b.guesses }) := rfl
    rw [e]
    exact post_bind (h.ro _) fun _ _ _ _ ⟨g, _⟩ =>
      post_pure (Holds.mk g.nodup g.log g.tag g.toks g.memo g.sigs g.prog)
  | sign msg rho =>
    simp only [serve, bind_eq, pure_eq]
    refine post_bind (h.ro _) fun mu s1 l1 c1 ⟨h1, r1⟩ => ?_
    have hm := runs_genuine h1.tag r1 (noCoin_digest _ _) (digest_no23 _ _)
    split
    · rename_i o ho
      refine post_pure (h1.issue msg fun σ e => h1.memo (mu, rho) σ ?_)
      obtain ⟨l₁, l₂, hl, -⟩ := List.lookup_eq_some_iff.1 ho
      rw [hl, e]; simp
    · refine post_bind (h1.pre hP) fun p s2 l2 c2 ⟨h2, x2, ht⟩ => post_fin (post_pure ?_)
      have g := h2.fin ht (evalIn_ext x2 hm).1
      refine ⟨g.nodup, g.log, g.tag, g.toks, fun x σ e => ?_, g.sigs, g.prog⟩
      rcases List.mem_cons.1 e with e | e
      · exact (ht.2 mu σ (congrArg Prod.snd e).symm).1
      · exact g.memo x σ e
  | pre =>
    simp only [serve, bind_eq, pure_eq]
    refine post_bind (h.pre hP) fun p s2 l2 c2 ⟨g, _, ht⟩ =>
      post_pure ⟨g.nodup, g.log, g.tag, fun t e => ?_, g.memo, g.sigs, g.prog⟩
    rcases List.mem_append.1 e with e | e
    · exact g.toks t e
    · rw [Option.some.inj (List.mem_singleton.1 e)]; exact ht
  | fin j msg =>
    simp only [serve, bind_eq, pure_eq]
    split
    · exact post_pure h
    rename_i t ht
    have hmem : some t ∈ b.presigs := by
      rw [List.getD_eq_getElem?_getD] at ht
      cases e : b.presigs[j]? with
      | none => rw [e] at ht; cases ht
      | some o => rw [e] at ht; exact ht ▸ List.mem_of_getElem? e
    refine post_bind (h.ro _) fun mu s1 l1 c1 ⟨h1, r1⟩ => post_fin (post_pure ?_)
    have g := h1.fin (h1.toks t hmem) (runs_genuine h1.tag r1 (noCoin_digest _ _) (digest_no23 _ _))
    exact ⟨g.nodup, g.log, g.tag, fun t e => g.toks t ((List.mem_or_eq_of_mem_set e).resolve_right (by simp)),
      g.memo, g.sigs, g.prog⟩

theorem Holds.forger (hP : ParamsOK C.P) (A : Prog C.PreSig α) (h : Holds pk b s.1 calls c) :
    Post pk (A.simulate (serve C pk) b) s calls c fun x s' calls' c' => Holds pk x.2 s'.1 calls' c' := by
  induction A generalizing b s calls c with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i h
  | query q k ih =>
    rw [simulate_query]
    exact post_bind (h.step hP q) fun r _ _ _ g => ih r.1 g

theorem play_post (hP : ParamsOK C.P) (strong : Bool) (A : C.PreForger) (pk : PK C.P) :
    Post pk (play C (Token C) strong A pk) ({}, []) [] [] fun o s calls c => o.won = true →
      ∃ b, Holds pk b s.1 calls c ∧ o.signed = b.signed ∧ C.isFresh strong b.signed o.msg o.σ.toBits = true ∧
        evalIn (s.1.prog ++ c) (C.verify' pk o.msg o.σ) = some true := by
  have h0 : Holds pk ({} : Book C (Token C)) (({}, []) : SimSt C).1 [] [] :=
    ⟨List.nodup_nil, by simp, by simp, by simp, by simp, by simp, by simp⟩
  simp only [play, bind_eq, pure_eq]
  refine post_bind (h0.forger hP (A pk)) fun r s l c h => post_bind (h.ro _) fun ok s l c ⟨g, hr⟩ =>
    post_pure fun hw => ?_
  obtain ⟨rfl, hf⟩ := Bool.and_eq_true_iff.1 hw
  exact ⟨r.2, g, rfl, hf, runs_evalIn hr (noCoin_verifyPrime _ _ _)⟩

end Faest.Single.Forge
