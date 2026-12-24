import Faest.Proof.SufDefs
import Faest.Proof.TreeLeaves
import Faest.Proof.SimCount
/-! The invariant of the SUF simulation. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable {C : Ctx}

theorem sim_ro (q : Query) (s : List (SprCall C)) :
    (C.sprRO q).simulate C.sprOracles s = (ask (S := C.O) q).bind fun a => .pure (a, s) := rfl

theorem sim_new (mu δ) (s : List (SprCall C)) :
    (ask (S := C.SprSig) (.new mu δ)).simulate C.sprOracles s =
      (bits 128).bind fun ivpre => (vec (bits C.P.lam) (C.revealed δ).length).bind fun nodes =>
        .pure ((ivpre, nodes.toList), ⟨mu, δ, ivpre, nodes.toList⟩ :: s) := by
  rw [simulate_ask]
  simp only [sprOracles, sprAnswer, bind_eq, pure_eq, bind_assoc', pure_bind']

theorem logged_spr (q : Query) (st : St C) (s : List (SprCall C)) :
    (C.logged C.sprRO q st).simulate C.sprOracles s =
      (C.logged (ask (S := C.O)) q st).bind fun r => .pure (r, s) := by
  unfold logged; split
  · rfl
  · simp only [simulate_bind, sim_ro, bind_assoc', pure_bind', simulate_pure]

theorem run_spr {α : Type} (p : Prog C.O α) (st : St C) (s : List (SprCall C)) :
    (C.run C.sprRO p st).simulate C.sprOracles s =
      (C.run (ask (S := C.O)) p st).bind fun r => .pure (r, s) := by
  unfold Ctx.run
  induction p generalizing st with
  | pure a => rfl
  | unif n k ih => simp only [simulate_unif, unif_bind, ih]
  | query q k ih => simp only [simulate_query, simulate_bind, logged_spr, bind_assoc', pure_bind', ih]

theorem lift_spr {α : Type} (p : Prog C.O α) (s : List (SprCall C)) :
    (p.lift C.sprRO).simulate C.sprOracles s = p.bind fun r => .pure (r, s) := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [lift_unif, simulate_unif, unif_bind, ih]
  | query q k ih =>
    simp only [lift_query, simulate_bind, query_bind]
    rw [sim_ro]
    simp only [pure_bind', ih, ask, query_bind]

theorem sampleUntil_spr (n : Nat) (s : List (SprCall C)) :
    (C.sampleUntil (S := C.SprSig) n).simulate C.sprOracles s =
      (C.sampleUntil (S := C.O) n).bind fun r => .pure (r, s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sampleUntil, simulate_bind, simulate_bits, bind_assoc', pure_bind']
    congr 1; funext a; split
    · rfl
    · simp only [simulate_bind, ih, bind_assoc', pure_bind', simulate_pure]

theorem forget_calls {α : Type} (p : Prog C.SprSig α) (s : List (SprCall C)) :
    p.lift C.sprAnswer = (p.simulate C.sprOracles s).bind fun r => .pure r.1 := by
  induction p generalizing s with
  | pure a => rfl
  | unif n k ih => simp only [lift_unif, simulate_unif, unif_bind]; congr 1; funext i; exact ih i s
  | query q k ih =>
    cases q with
    | ro q =>
      simp only [lift_query, simulate_query, sprOracles, bind_assoc', pure_bind']
      congr 1; funext a; exact ih a s
    | new mu δ =>
      simp only [lift_query, simulate_query, sprOracles, bind_assoc', pure_bind']
      congr 1; funext a; exact ih a _

/-- Only the last sampled answer can be admissible. -/
theorem sampleUntil_last (n : Nat) :
    All (fun l : List C.Ans => ∀ a i, (a, i) ∈ l.zipIdx → C.admissible (a.setWidth _) = true →
      i = l.length - 1 ∧ a = l.getLastD 0) (C.sampleUntil (S := C.O) n) := by
  induction n with
  | zero => intro a i h; simp at h
  | succ n ih =>
    refine all_bind.2 (all_of_forall (fun b => ?_) _)
    split
    · intro a i h _
      simp at h; simp [h.1, h.2]
    · rename_i hb
      refine all_bind.2 (ih.mono fun l hl a i h ha => ?_)
      rw [List.mem_zipIdx_iff_getElem?] at h
      cases i with
      | zero => simp at h; subst h; exact absurd ha hb
      | succ i =>
        simp only [List.getElem?_cons_succ] at h
        have := hl a i (List.mem_zipIdx_iff_getElem?.2 h) ha
        have hi : i < l.length := (List.getElem?_eq_some_iff.1 h).1
        refine ⟨by simp only [List.length_cons]; omega, ?_⟩
        rw [this.2]
        cases l with
        | nil => simp at hi
        | cons x l => simp [List.getLastD_eq_getLast?, List.getLast?_cons_cons]

theorem evalIn_append_avoid {m α} {Q : Query → Bool} {P c : Cache m} (hP : ∀ e ∈ P, Q e.1 = true)
    {p : Prog (RO m) α} (h : AtMost Q p 0) : evalIn (P ++ c) p = evalIn c p := by
  induction p with
  | pure a => rfl
  | unif n k ih => rfl
  | query q k ih =>
    unfold AtMost at h
    split at h
    · omega
    · rename_i hq
      have : P.lookup q = none := lookup_eq_none_iff'.2 fun a ha => hq (hP _ ha)
      simp only [evalIn, List.lookup_append, this, Option.none_or]
      congr 1; funext a; exact ih a (h a)

theorem all_crun_noQuery {α β} {P : (β × St C) × Cache C.P.M → Prop} {p : Prog C.O α}
    {g : α → Prog C.O β} {st c} (hp : AtMost (fun _ => true) p 0)
    (h : ∀ a, All P (Faest.run (C.run (ask (S := C.O)) (g a) st) c)) :
    All P (Faest.run (C.run (ask (S := C.O)) (p.bind g) st) c) := by
  induction p with
  | pure a => exact h a
  | unif n k ih => exact fun i => ih i (hp i)
  | query q k ih => simp [AtMost] at hp

abbrev SufSigned (C : Ctx) := List (Bits × Option (Signature C.P))

structure SufInv (pk : PK C.P) (sl : SufSigned C) (st : St C) (calls : List (SprCall C))
    (c : Cache C.P.M) : Prop where
  nodup : KeysNodup c
  log : ∀ e ∈ c, e.1 ∈ st.log
  tag : ∀ e ∈ st.prog, hasTag .H23 e.1 = true
  prog : ∀ e ∈ st.prog, C.admissible (e.2.setWidth _) = true → ∃ r ∈ st.recs, ∃ σ msg,
    r.sig = some σ ∧ σ.ch3 = e.2.setWidth _ ∧ (msg, some σ) ∈ sl ∧
    evalIn c (C.z3Of pk msg σ) = some e.1.inp ∧
    evalIn c (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)) = some r.mu
  recs : ∀ r ∈ st.recs, ∀ σ, r.sig = some σ →
    C.openingOk (σ.ch3.setWidth _) σ.nodes.toList = true ∧
    (⟨r.mu, σ.ch3.setWidth _, σ.ivpre,
      σ.nodes.toList.take (C.revealed (σ.ch3.setWidth _)).length⟩ : SprCall C) ∈ calls

theorem SufInv.mono {pk sl sl' st calls calls' c} (h : SufInv (C := C) pk sl st calls c)
    (h1 : sl ⊆ sl') (h2 : calls ⊆ calls') : SufInv pk sl' st calls' c :=
  ⟨h.nodup, h.log, h.tag, fun e he ha => by
    obtain ⟨r, hr, σ, msg, a, b, c, d⟩ := h.prog e he ha
    exact ⟨r, hr, σ, msg, a, b, h1 c, d⟩, fun r hr σ hσ => ⟨(h.recs r hr σ hσ).1, h2 (h.recs r hr σ hσ).2⟩⟩

theorem SufInv.ext {pk sl st st' calls c c'} (h : SufInv (C := C) pk sl st calls c)
    (hp : st'.prog = st.prog) (hr : st'.recs = st.recs) (hx : Ext c c') (hn : KeysNodup c')
    (hl : ∀ e ∈ c', e.1 ∈ st'.log) : SufInv pk sl st' calls c' :=
  ⟨hn, hl, by rw [hp]; exact h.tag, by
    rw [hp, hr]; intro e he ha
    obtain ⟨r, hr, σ, msg, a, b, c, d, e⟩ := h.prog e he ha
    exact ⟨r, hr, σ, msg, a, b, c, (evalIn_ext hx d).1, (evalIn_ext hx e).1⟩, by rw [hr]; exact h.recs⟩

theorem SufInv.run {pk sl st calls c} (h : SufInv (C := C) pk sl st calls c) {α : Type}
    (p : Prog C.O α) :
    All (fun r : (α × St C) × Cache C.P.M => SufInv pk sl r.1.2 calls r.2 ∧ r.1.2.prog = st.prog ∧
        r.1.2.recs = st.recs ∧ Ext c r.2 ∧ (NoCoin p → evalIn (st.prog ++ r.2) p = some r.1.1))
      (Faest.run (C.run (ask (S := C.O)) p st) c) :=
  (run_spec p st c h.nodup h.log).mono fun _ ⟨h1, h2, _, h4, h5, h6, h7⟩ =>
    ⟨h.ext h1 h2 h4 h5 h6, h1, h2, h4, h7⟩

/-- The oracle calls of `sufBody`. -/
def sufRest (pk : PK C.P) (mu : C.Mu) (δ : C.Chal) (ivpre : BitVec 128) (nodes : List C.Key)
    (coms : Vector C.Com C.P.tau) (c : Vector (BitVec C.P.ell) (C.P.tau - 1))
    (cmult : Vector (BitVec C.P.nmult) 10) (d : BitVec C.P.ell) (a : Vector C.K 6) (ut : Vector C.K 4) :
    Prog C.O (Transcript C × C.Ch1 × C.Ch2) := do
  let iv ← C.hash .H4 (C.zH4 ivpre mu) 128
  let uh ← C.uhash iv
  let rc ← C.reconstruct iv uh δ coms nodes c cmult
  let ch1 ← C.hash .H21 (C.z1 mu rc.com c cmult ivpre) _
  let vt := C.dTilde ch1 rc (C.delta δ) ut
  let ch2 ← C.hash .H22 (C.z2 ch1 ut vt d) _
  pure ({ ivpre := ivpre, iv := iv, com := rc.com, c := c, cmult := cmult, ut := ut, vt := vt, d := d
          a0 := C.owfVerify pk d rc.Q rc.qbar ch2 (C.delta δ) a, a := a
          coms := coms, nodes := nodes, labels := rc.labels }, ch1, ch2)

theorem noCoin_reconstruct' (iv uh δ coms nodes c cmult) :
    NoCoin (C.reconstruct iv uh δ coms nodes c cmult) := by
  unfold reconstruct hashComs
  exact ((noCoin_mapList (fun _ => noCoin_hash _ _ _) _).bind fun _ => noCoin_hash _ _ _).bind fun _ =>
    (noCoin_mapList (fun _ => noCoin_hash _ _ _) _).bind fun _ => trivial

theorem noCoin_sufRest (pk mu δ ivpre nodes coms c cmult d a ut) :
    NoCoin (sufRest (C := C) pk mu δ ivpre nodes coms c cmult d a ut) :=
  (noCoin_hash _ _ _).bind fun _ => (noCoin_uhash _).bind fun _ =>
    (noCoin_reconstruct' ..).bind fun _ => (noCoin_hash _ _ _).bind fun _ =>
      (noCoin_hash _ _ _).bind fun _ => trivial

theorem hash_no23 {t : Tag} (ht : t ≠ .H23) (inp n) :
    AtMost (S := C.O) (hasTag .H23) (C.hash t inp n) 0 := by
  have := atMost_hash (C := C) (t := .H23) t inp n
  rwa [tg, ite_eq_right ht] at this

theorem uhash_no23 (iv) : AtMost (S := C.O) (hasTag .H23) (C.uhash iv) 0 := atMost_uhash iv

theorem reconstruct_no23 (iv uh δ coms nodes c cmult) :
    AtMost (S := C.O) (hasTag .H23) (C.reconstruct iv uh δ coms nodes c cmult) 0 := by
  simpa [costRec, tg] using atMost_reconstruct (C := C) (t := .H23) iv uh δ coms nodes c cmult

theorem sufRest_no23 (pk mu δ ivpre nodes coms c cmult d a ut) :
    AtMost (S := C.O) (hasTag .H23) (sufRest (C := C) pk mu δ ivpre nodes coms c cmult d a ut) 0 :=
  AtMost.bind0 (hash_no23 (by decide) _ _) fun _ => AtMost.bind0 (uhash_no23 _) fun _ =>
    AtMost.bind0 (reconstruct_no23 ..) fun _ => AtMost.bind0 (hash_no23 (by decide) _ _) fun _ =>
      AtMost.bind0 (hash_no23 (by decide) _ _) fun _ => trivial

theorem reconstruct_congr {iv uh δ coms n n' c cmult}
    (h : C.openedKeys iv δ n = C.openedKeys iv δ n') :
    C.reconstruct iv uh δ coms n c cmult = C.reconstruct iv uh δ coms n' c cmult := by
  unfold reconstruct; rw [h]

theorem SufInv.body {pk sl st calls c} (h : SufInv (C := C) pk sl st calls c) (mu δ ivpre nodes) :
    All (fun r : ((Transcript C × C.Ch1 × C.Ch2) × St C) × Cache C.P.M =>
        SufInv pk sl r.1.2 calls r.2 ∧ r.1.2.prog = st.prog ∧ r.1.2.recs = st.recs ∧ Ext c r.2 ∧
        ∃ coms cc cmult d a ut,
          evalIn r.2 (sufRest pk mu δ ivpre nodes coms cc cmult d a ut) = some r.1.1)
      (Faest.run (C.run (ask (S := C.O)) (C.sufBody pk mu δ ivpre nodes) st) c) := by
  unfold sufBody
  simp only [bind_eq]
  refine all_crun_noQuery (atMost_vec0 (atMost_bits _ _) _) fun coms =>
    all_crun_noQuery (atMost_vec0 (atMost_bits _ _) _) fun cc =>
    all_crun_noQuery (atMost_vec0 (atMost_bits _ _) _) fun cmult =>
    all_crun_noQuery (atMost_bits _ _) fun d =>
    all_crun_noQuery (atMost_vec0 ((atMost_bits _ _).map _) _) fun a =>
    all_crun_noQuery (atMost_vec0 ((atMost_bits _ _).map _) _) fun ut => ?_
  refine (h.run (sufRest pk mu δ ivpre nodes coms cc cmult d a ut)).mono
    fun r ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, coms, cc, cmult, d, a, ut, ?_⟩
  rw [← evalIn_append_avoid h.tag (sufRest_no23 pk mu δ ivpre nodes coms cc cmult d a ut)]
  exact h5 (noCoin_sufRest pk mu δ ivpre nodes coms cc cmult d a ut)

def sufδ (a3 : List C.Ans) : C.Chal :=
  if C.admissible ((a3.getLastD 0).setWidth _) then ((a3.getLastD 0).setWidth C.P.lam).setWidth _ else 0

def sufSig0 (a3 : List C.Ans) (t : Transcript C) : Signature C.P :=
  { c := t.c, cmult := t.cmult, ut := t.ut, d := t.d, a := t.a, coms := t.coms
    nodes := Vector.ofFn fun i => t.nodes.getD i 0, ch3 := (a3.getLastD 0).setWidth _
    ivpre := t.ivpre, ctr := BitVec.ofNat 32 (a3.length - 1) }

def sufSig (a3 : List C.Ans) (t : Transcript C) : Option (Signature C.P) :=
  if C.admissible ((a3.getLastD 0).setWidth _) then some (sufSig0 a3 t) else none

def sufPost (mu : C.Mu) (rho : C.Key) (a3 : List C.Ans) (x : Transcript C × C.Ch1 × C.Ch2) (st : St C) :
    St C :=
  { st with
    prog := (a3.zipIdx.map fun (a, ctr) =>
      ((⟨.H23, C.z3 x.2.2 (x.1.a0 :: x.1.a.toList) (BitVec.ofNat 32 ctr)⟩ : Query), a)) ++ st.prog
    recs := ⟨mu, rho, sufSig a3 x.1, ⟨x.1.iv, x.1.labels.map (· ^^^ x.1.d.setWidth _)⟩, x.2.1, x.2.2⟩ ::
      st.recs }

theorem sufSign_spr (pk msg rho) (st : St C) (calls : List (SprCall C)) :
    (C.sufSign pk msg rho st).simulate C.sprOracles calls =
      (C.run (ask (S := C.O)) (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)) st).bind fun r =>
        match r.2.recs.find? fun x => x.mu == r.1 && x.rho == rho with
        | some x => .pure ((x.sig, r.2), calls)
        | none => (C.sampleUntil (2 ^ 32)).bind fun a3 => (bits 128).bind fun ivpre =>
          (vec (bits C.P.lam) (C.revealed (sufδ a3)).length).bind fun nodes =>
            (C.run (ask (S := C.O)) (C.sufBody pk r.1 (sufδ a3) ivpre nodes.toList) r.2).bind fun x =>
              .pure ((sufSig a3 x.1.1, sufPost r.1 rho a3 x.1 x.2),
                ⟨r.1, sufδ a3, ivpre, nodes.toList⟩ :: calls) := by
  unfold sufSign
  simp only [bind_eq, pure_eq, simulate_bind, run_spr, bind_assoc', pure_bind']
  congr 1; funext r
  split
  · rename_i h; simp only [h]; rfl
  · rename_i h
    simp only [h, simulate_bind, sampleUntil_spr, bind_assoc', pure_bind']
    congr 1; funext a3
    rw [sim_new]
    simp only [bind_assoc', pure_bind', run_spr, simulate_pure]
    rfl

theorem SufInv.post (hP : ParamsOK C.P) {pk sl st calls c} (h : SufInv (C := C) pk sl st calls c)
    {msg mu rho a3 ivpre coms cc cmult d a ut x} {nodes : List C.Key}
    (hl : nodes.length = (C.revealed (sufδ a3)).length)
    (hlast : ∀ a i, (a, i) ∈ a3.zipIdx → C.admissible (a.setWidth _) = true →
      i = a3.length - 1 ∧ a = a3.getLastD 0)
    (he : evalIn c (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)) = some mu)
    (hb : evalIn c (sufRest pk mu (sufδ a3) ivpre nodes coms cc cmult d a ut) = some x) :
    SufInv pk ((msg, sufSig a3 x.1) :: sl) (sufPost mu rho a3 x st)
      (⟨mu, sufδ a3, ivpre, nodes⟩ :: calls) c := by
  have h4 := h.mono (List.subset_cons_self (msg, sufSig a3 x.1) _)
    (List.subset_cons_self ⟨mu, sufδ a3, ivpre, nodes⟩ _)
  unfold sufRest at hb
  simp only [bind_eq, pure_eq, evalIn_bind_eq_some, evalIn_pure, Option.some.injEq] at hb
  obtain ⟨iv, e1, uh, e2, rc, e3, x1, e4, x2, e5, rfl⟩ := hb
  refine ⟨h4.nodup, h4.log, fun e he => ?_, fun e he' ha => ?_, fun r hr σ hσ => ?_⟩
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨⟨b, i⟩, _, rfl⟩ := List.mem_map.1 he; rfl
    · exact h4.tag e he
  · rcases List.mem_append.1 he' with he' | he'
    · obtain ⟨⟨b, i⟩, hm, rfl⟩ := List.mem_map.1 he'
      obtain ⟨rfl, rfl⟩ := hlast b i hm ha
      dsimp only at ha
      have hT := ((admissible_iff hP _).1 ha).2
      have hδ : sufδ a3 = ((a3.getLastD 0).setWidth C.P.lam).setWidth _ := ite_eq_left ha
      rw [hδ] at hl e3 e5
      refine ⟨_, List.mem_cons_self, sufSig0 a3 _, msg, ite_eq_left ha, rfl, ?_, ?_, he⟩
      · rw [sufSig, ite_eq_left ha]; exact List.mem_cons_self
      unfold z3Of
      simp only [bind_eq, pure_eq, evalIn_bind_eq_some, evalIn_pure, Option.some.injEq]
      refine ⟨mu, he, iv, e1, uh, e2, rc, ?_, x1, e4, x2, e5, ?_⟩
      · rw [← e3]; congr 1
        exact reconstruct_congr (openedKeys_pad _ _ hl hT)
      · rw [hδ]; rfl
    · obtain ⟨r, hr, x⟩ := h4.prog e he' ha
      exact ⟨r, List.mem_cons_of_mem _ hr, x⟩
  · rcases List.mem_cons.1 hr with rfl | hr
    · simp only [sufSig] at hσ
      split at hσ
      · rename_i ha
        obtain rfl := Option.some.inj hσ
        have hT := ((admissible_iff hP _).1 ha).2
        have hδ : sufδ a3 = ((a3.getLastD 0).setWidth C.P.lam).setWidth _ := ite_eq_left ha
        rw [hδ] at hl ⊢
        refine ⟨openingOk_pad _ hl hT, ?_⟩
        have := pad_take (T := C.P.Topen) nodes (hl ▸ hT)
        simp only [sufSig0]
        rw [← hl, this]; exact List.mem_cons_self
      · cases hσ
    · exact h4.recs r hr σ hσ

theorem SufInv.sign (hP : ParamsOK C.P) {pk sl st calls c} (h : SufInv (C := C) pk sl st calls c)
    (msg rho) :
    All (fun r : ((_ × St C) × List (SprCall C)) × Cache C.P.M =>
        SufInv pk ((msg, r.1.1.1) :: sl) r.1.1.2 r.1.2 r.2)
      (Faest.run ((C.sufSign pk msg rho st).simulate C.sprOracles calls) c) := by
  rw [sufSign_spr, all_run_bind]
  refine (h.run _).mono fun ⟨⟨mu, st1⟩, c1⟩ ⟨h1, hp, _, _, he⟩ => ?_
  have he := he (noCoin_hash _ _ _)
  rw [evalIn_append_avoid h.tag (hash_no23 (by decide) _ _)] at he
  dsimp only at h1 he ⊢
  split
  · exact h1.mono (List.subset_cons_self _ _) (List.Subset.refl _)
  rw [all_run_bind]
  have hs := (sampleUntil_last (C := C) (2 ^ 32)).simulate lazyRO c1
  have hs0 : All (fun r => r.2 = c1) (Faest.run (C.sampleUntil (S := C.O) (2 ^ 32)) c1) := by
    have := all_run_noQuery (P := fun r : List C.Ans × Cache C.P.M => r.2 = c1) (g := .pure) (c := c1)
      (sampleUntil_noQuery (C := C) (2 ^ 32)) fun _ => rfl
    rwa [bind_pure'] at this
  refine (hs.and hs0).mono fun ⟨a3, c1'⟩ ⟨hlast, e⟩ => ?_
  dsimp only at e hlast ⊢
  subst e
  refine all_run_noQuery (atMost_bits _ _) fun ivpre =>
    all_run_noQuery (atMost_vec0 (atMost_bits _ _) _) fun nodes => ?_
  rw [all_run_bind]
  exact (h1.body _ _ _ _).mono fun r ⟨h3, _, _, hx, coms, cc, cmult, d, a, ut, hb⟩ =>
    h3.post hP (by simp) hlast (evalIn_ext hx he).1 hb

theorem SufInv.simulate (hP : ParamsOK C.P) {pk} {α : Type} (A : Prog C.AdvSig α) {sl st calls c}
    (h : SufInv (C := C) pk sl st calls c) :
    All (fun r : (((α × SufSigned C) × St C) × List (SprCall C)) × Cache C.P.M =>
        SufInv pk r.1.1.1.2 r.1.1.2 r.1.2 r.2)
      (Faest.run (((A.simulate C.recordSigs sl).simulate (C.sufOracles pk) st).simulate
        C.sprOracles calls) c) := by
  induction A generalizing sl st calls c with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i h
  | query q k ih =>
    cases q with
    | ro q =>
      have e : ((Prog.query (S := C.AdvSig) (.ro q) k).simulate C.recordSigs sl).simulate
          (C.sufOracles pk) st = (C.logged C.sprRO q st).bind fun r =>
            ((k r.1).simulate C.recordSigs sl).simulate (C.sufOracles pk) r.2 := rfl
      rw [e, simulate_bind, logged_spr, bind_assoc', all_run_bind]
      have := h.run (ask (S := C.O) q)
      unfold Ctx.run at this
      rw [simulate_ask] at this
      exact this.mono fun r hr => ih r.1.1 hr.1
    | sign msg rho =>
      have e : ((Prog.query (S := C.AdvSig) (.sign msg rho) k).simulate C.recordSigs sl).simulate
          (C.sufOracles pk) st = (C.sufSign pk msg rho st).bind fun r =>
            ((k r.1).simulate C.recordSigs ((msg, r.1) :: sl)).simulate (C.sufOracles pk) r.2 := rfl
      rw [e, simulate_bind, all_run_bind]
      exact (h.sign hP msg rho).mono fun r hr => ih r.1.1.1 hr

end Ctx
end Faest
