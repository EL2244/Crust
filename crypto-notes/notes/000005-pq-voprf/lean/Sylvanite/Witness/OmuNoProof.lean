import Sylvanite.Spec.Suite
import Sylvanite.Witness.Par
import Meta.Num
import Sylvanite.Spec.Final.Sylvanite
import Sylvanite.Witness.OmuProber
import Sylvanite.Witness.OmuProbes
import Sylvanite.Proof.Math.Protocol.WireTheorems
import Sylvanite.Proof.Math.Protocol.Bytes.WirePrf
/-!
The one-more game of Spec/Final/Server.lean against a server that skips the client's proof. A forger
made of explicit formulas wins whenever the key is usable.
-/
open ENNReal Function
set_option linter.unusedSimpArgs false
namespace Sylvanite.Witness
open Final Final.Model Suite Seeding Bridge Params Prober
open Sylvanite.Comp hiding pure

/-- `Suite.evaluate` without the call of the verifier. -/
noncomputable def evaluateNoProof {S : Suite} (sk : S.ServerKey) (tag : S.H.Tag) (ct : S.P.Ct) :
    S.M (Option S.Response) := do
  let some _ := S.H.toH (← hash (.ht sk.kid tag)) | pure none
  some <$> S.respond sk.kid tag ct (decrypt sk.coins.S ct)

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)

/-- The parties of the specification, with a server that reads the ciphertext and ignores the rest
of the request. -/
noncomputable def noProof : Parties C N ℕ :=
  { attempts W with
    blindEval := fun sk info req =>
      match partialInv W.tag info, partialInv Ct.enc (req.take (8 * P.ctWords)) with
      | some t, some ct => (fun r => (0, r.map W.resp)) <$>
          (C.seeding N).lift (evaluateNoProof (S := C.suite N) sk t ct)
      | _, _ => pure (0, none) }

variable (A : Probe P) (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R)

/-- The request for row `a`, rotation `r` and threshold `i`. -/
def probeReq (a : Fin P.n) (r : Fin P.N) (i : Fin (2 * A.M)) : Bytes :=
  (probeCt a r A.yc (A.yv i)).enc

def probeReqs : List Bytes := flat3 (probeReq A)

/-- The slot that the first symbol of a reply comes from. -/
abbrev slot₀ (C : Consts P) : P.Slot := P.main ⟨0, C.hmain⟩

/-- The key, from the public matrices and from which replies start with a zero symbol. -/
noncomputable def keyFrom (K : P.PubMat) (as : List (Option Bytes)) : P.Blk → P.F :=
  openKey K (P.slotPos (slot₀ C)).1.2 (P.slotPos (slot₀ C)).2 (readTS A.M fun a r i =>
    decide ((((probeReqs A).zip as).lookup (probeReq A a r i)).join.map (·.take num(fpBytes))
      ≠ some (encF (0 : P.F))))

/-- Parses the key and its reference, and evaluates with the recovered key. -/
noncomputable def forge (t pk ref : Bytes) (as : List (Option Bytes)) (x : Bytes) :
    Comp Bytes (RB Bytes Block) Bytes :=
  match partialInv W.pk pk, partialInv (kref C) ref with
  | some k, some kid => (fun o => (o.map encD).getD []) <$>
      ((C.seeding N).wPrf W kid (keyFrom (C := C) A k.1.mat as) t x).subst β.read
  | _, _ => pure []

theorem val_lower (O : Bytes → Block) {α} (c : (C.seeding N).M α) :
    ((liftR c).subst β.lower).val (R := RB Bytes Block) O = c.val (β.typedFn O) := by
  rw [liftR_lower, val_subst_read]

theorem always_firstSome {Q R T α} {p : α → Prop} {c : T → Comp Q R (Option α)}
    (h : ∀ t, Always (fun o => ∀ a ∈ o, p a) (c t)) (l : List T) :
    Always (fun o => ∀ a ∈ o, p a) (firstSome c l) := by
  induction l with
  | nil => exact nofun
  | cons t l ih => exact (h t).bind fun o ho => by cases o; exacts [ih, ho]

theorem Always.eval {Q R α} {p : α → Prop} {c : Comp Q R α} (hc : Always p c) (H) :
    ∀ a ∈ (c.eval H).support, p a := fun a ha =>
  hc.run (fun q s => PMF.pure (H q, s)) () (a, ()) (by
    rw [eval_eq_run]; exact (PMF.mem_support_map_iff ..).2 ⟨a, ha, rfl⟩)

theorem always_keyGen {S : Suite} (Z : Seeding S) (seed) : Always (fun o => ∀ a ∈ o,
    a.2.coins.K2 ∧ a.2.pk.mat = a.2.coins.pub a.2.A) (Z.keyGen seed) := by
  have any := fun {Q R α} (c : Comp Q R α) => Always.of_forall (P := fun _ => True) (fun _ => trivial) c
  refine (any _).bind fun ts _ => Always.subst (always_firstSome (fun a => ?_) _) _
  refine Always.map (P := fun o => ∀ k ∈ o, k.coins.K2 ∧ k.pk.mat = k.coins.pub k.A) ?_
    fun o h k hk => by obtain ⟨k, hk', rfl⟩ := Option.map_eq_some_iff.1 hk; exact h k hk'
  refine (any _).bind fun r _ => ?_
  split; swap; · exact nofun
  dsimp only
  split_ifs with h; swap; · exact nofun
  split; swap; · exact nofun
  refine (any _).bind fun o _ => ?_
  split; swap; · exact nofun
  exact (any _).bind fun kid _ k hk => by cases hk; exact ⟨h.2, rfl⟩

theorem lookup_zip {α β} [BEq α] [LawfulBEq α] {f : α → β} {l : List α} {as : List β}
    (h : List.Forall₂ (fun r a => a = f r) l as) {x} (hx : x ∈ l) :
    (l.zip as).lookup x = some (f x) := by
  induction h with
  | nil => cases hx
  | @cons r a l as e _ ih =>
    by_cases hr : x = r
    · simp [hr, e]
    · have : (x == r) = false := by simpa using hr
      simp [List.lookup_cons, this, ih (by simpa [hr] using hx)]

theorem take_encFs {n} (y : Fin n → P.F) (h : 0 < n) (z) :
    (encFs y ++ z).take num(fpBytes) = encF (y ⟨0, h⟩) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [encFs, List.ofFn_succ, List.flatMap_cons, List.append_assoc, List.take_left' (length_encF _)]
  rfl

theorem prf_val {S : Suite} {Z : Seeding S} (W : S.Codec) (H kid k t x) :
    ∃ o, (Z.wPrf W kid k t x).val H = some o ∧ (o.isSome → ∃ t', partialInv W.tag t = some t' ∧
      (S.H.toH (induced H (.inl (.ht kid t')))).isSome) := by
  unfold wPrf
  split
  · rename_i t' x' ht _
    suffices h : ∃ o, (S.prf kid k t' x').val (induced H) = some o ∧ (o.isSome →
        (S.H.toH (induced H (.inl (.ht kid t')))).isSome) by
      obtain ⟨o, h1, h2⟩ := h
      exact ⟨o, by rw [val_lift, h1], fun h => ⟨t', ht, h2 h⟩⟩
    simp only [prf, val_bind, val_hash, Option.bind_some]
    split
    · rename_i e
      simp only [val_bind, val_hash, Option.bind_some]
      split_ifs
      · exact ⟨none, rfl, nofun⟩
      · exact ⟨_, by rw [val_map, val_hash]; rfl, fun _ => by rw [e]; rfl⟩
    · exact ⟨none, rfl, nofun⟩
  · exact ⟨none, rfl, nofun⟩

variable {wcl : N.cl.Proof → List Word} {wpk : N.pk.Proof → List Word} (Good : P.PkWit → Prop)

/-- **Without the proof check the probing forger wins the one-more game whenever the key is usable**, if the first symbol
of a reply comes from the first slot of a column. -/
theorem noProof_broken (hpk : Injective (C.codec N wcl wpk).pk) (hp : P.p ≤ 256 ^ num(fpBytes))
    (hs : ((P.slotPos (slot₀ C)).2 : ℕ) = 0) (t : Bytes) {xs : List Bytes} (hn : xs.Nodup)
    (hl : P.n * P.N * (2 * A.M) * P.nMain + 1 ≤ xs.length) :
    let W := C.codec N wcl wpk
    let S := scheme W (noProof W) Good β
    (Final.rom _ _).run (hon (usable S t xs)) true ≤
      S.omuAdv (prober S (Final.rom _ _) t (probeReqs A) (forge W A β t) xs) := by
  intro W S
  refine prober_wins hn (by
    have : (probeReqs A).length = P.n * P.N * (2 * A.M) := by simp [probeReqs, flat3, mul_assoc]
    rw [this]; exact hl) ?_
  rintro O ⟨sk, enc⟩ pk hk hx as has
  obtain ⟨hK, hm, rfl⟩ : sk.coins.K2 ∧ sk.pk.mat = sk.coins.pub sk.A ∧ pk = W.pk (sk.pk, sk.π) := by
    refine Always.eval (p := fun o => ∀ k ∈ o, k.1.1.coins.K2 ∧
      k.1.1.pk.mat = k.1.1.coins.pub k.1.1.A ∧ k.2 = W.pk (k.1.1.pk, k.1.1.π)) ?_ O _ hk _ rfl
    refine (Always.of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun s _ =>
      Always.map (Always.subst ?_ _) fun _ h => h
    dsimp only [Final.typed]
    split; · exact nofun
    refine Always.subst (((always_keyGen _ _).map (P₂ := fun o : ℕ × _ => ∀ a ∈ o.2,
      a.2.coins.K2 ∧ a.2.pk.mat = a.2.coins.pub a.2.A) fun _ h => h).bind
      fun ⟨l, o⟩ ho => ?_) _
    rcases o with _ | ⟨a, k⟩; · exact nofun
    refine (Always.of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun d _ k' hk' => ?_
    cases hk'; exact ⟨(ho _ rfl).1, (ho _ rfl).2, rfl⟩
  set H := β.typedFn O
  choose z hz hz' using prf_val (Z := C.seeding N) W H sk.kid sk.coins.k t
  have ev : ∀ x ∈ xs, (z x).isSome := fun x hx' => by
    obtain ⟨o, ho, hs⟩ := hx x hx'
    have : (S.evaluate (sk, enc) t x).val O = some (0, (z x).map encD) := by
      dsimp only [S, scheme, Scheme.lower, Final.typed, noProof, attempts]
      erw [subst_map, val_map, val_lower, val_map, hz]; rfl
    rw [eval_of_val this, PMF.mem_support_pure_iff] at ho
    cases ho; exact Option.isSome_map.symm.trans hs
  obtain ⟨t', ht, hh⟩ := (List.exists_mem_of_length_pos (l := xs) (by omega)).elim
    fun x hx => hz' x (ev x hx)
  obtain ⟨h, hh⟩ := Option.isSome_iff_exists.1 hh
  -- the reply to a ciphertext
  have reply : ∀ ct : P.Ct, ∃ b, b.take num(fpBytes) = encF (P.chi (decrypt sk.coins.S ct (slot₀ C))) ∧
      (S.blindEval (sk, enc) t ct.enc).eval O = PMF.pure (0, some b) := fun ct => by
    obtain ⟨r, e, hr⟩ : ∃ r, ((C.suite N).respond sk.kid t' ct (decrypt sk.coins.S ct)).val
        (induced H) = some r ∧ r.y = fun i => P.chi (decrypt sk.coins.S ct (P.main i)) := by
      unfold respond; split_ifs
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, by simp only [val_bind, val_hash, Option.bind_some]; rfl, rfl⟩
    refine ⟨W.resp r, ?_, ?_⟩
    · have h0 := C.hmain
      change (encFs r.y ++ _).take num(fpBytes) = _
      exact (take_encFs (P := P) r.y h0 _).trans (by rw [hr]; rfl)
    · refine eval_of_val ?_
      dsimp only [S, scheme, Scheme.lower, Final.typed, noProof]
      erw [val_lower, ht, List.take_of_length_le ct.length_enc.le,
        partialInv_left Ct.enc_injective ct, val_map, val_lift]
      simp only [evaluateNoProof, val_bind, val_hash, Option.bind_some]
      erw [hh, val_map, e]; rfl
  choose f hf1 hf2 using reply
  have mem : ∀ r ∈ probeReqs A, ∃ ct : P.Ct, r = ct.enc := by
    simp only [probeReqs, flat3, List.mem_flatMap, List.mem_ofFn]
    rintro _ ⟨a, -, r, -, i, rfl⟩; exact ⟨_, rfl⟩
  replace has : List.Forall₂ (fun r a => a = (partialInv Ct.enc r).map f) (probeReqs A) as := by
    generalize probeReqs A = l at has mem
    induction has with
    | nil => exact .nil
    | cons h _ ih =>
      obtain ⟨ct, rfl⟩ := mem _ List.mem_cons_self
      obtain ⟨_, h⟩ := h
      rw [hf2, PMF.mem_support_pure_iff] at h; cases h
      exact .cons (by rw [partialInv_left Ct.enc_injective]; rfl)
        (ih fun r hr => mem r (List.mem_cons_of_mem _ hr))
  have key : keyFrom (C := C) A sk.pk.mat as = sk.coins.k := by
    rw [hm]
    refine Eq.trans ?_ (recover_key (P := P) A hK sk.A _ hs)
    unfold keyFrom
    congr 2; funext a r i
    rw [lookup_zip has (by simp [probeReqs, flat3]), probeReq, partialInv_left Ct.enc_injective]
    simp [hf1, (encF_injective hp).eq_iff]
  refine ⟨fun a ha => ?_, fun x hx' y hy v hv => ?_⟩
  · generalize probeReqs A = l at has mem
    clear key
    induction has with
    | nil => cases ha
    | cons h _ ih =>
      obtain ⟨ct, rfl⟩ := mem _ List.mem_cons_self
      rcases List.mem_cons.1 ha with rfl | ha
      · rw [h, partialInv_left Ct.enc_injective]; rfl
      · exact ih ha fun r hr => mem r (List.mem_cons_of_mem _ hr)
  · have hr : Injective (kref C) := fun _ _ h => encD_injective (List.cons.inj h).2
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (ev x hx')
    have e1 : (forge W A β t (W.pk (sk.pk, sk.π)) (S.ref (sk, enc)) as x).val O = some (encD d) := by
      dsimp only [S, scheme, Scheme.lower, Final.typed, forge]
      erw [partialInv_left hpk, partialInv_left hr]
      dsimp only
      erw [key, val_map, val_subst_read, hz, hd]; rfl
    rw [eval_of_val e1, PMF.mem_support_pure_iff] at hy
    have e2 : (S.verify (sk, enc) t x y).val O = some (0, true) := by
      dsimp only [S, scheme, Scheme.lower, Final.typed, noProof, attempts]
      erw [val_lower, val_map, hz, hd, hy]; simp; rfl
    rw [eval_of_val e2, PMF.mem_support_pure_iff] at hv
    rw [hv]

/-- The forger makes one `eval` call per fixed request. -/
theorem prober_calls {Q R Leak} (S : Scheme Q R Leak) (M t rs F xs) :
    Calls (prober S M t rs F xs) Srv.wEval rs.length := by
  refine Cost.bind' (n := 0) (m := rs.length) (Cost.ask _) (fun ⟨_, o⟩ => ?_) (by simp)
  rcases o with _ | ⟨pk, ref⟩; · exact .pure _ _
  refine Cost.bind' (n := rs.length * 1) (m := 0)
    (each_cost (fun r => (Cost.ask (Sum.inr (Srv.eval 0 t r))).map _ |>.mono le_rfl) rs)
    (fun _ => ?_) (by simp)
  exact (calls_alone ..).bind' (m := 0) (fun _ => .pure _ _) le_rfl

theorem prober_hashes {Q R Leak} (S : Scheme Q R Leak) (M t rs F xs) {n}
    (h : ∀ pk ref as x, (F pk ref as x).QBound n) :
    Model.Hashes (prober S M t rs F xs) (xs.length * n) := by
  refine Cost.bind' (n := 0) (m := xs.length * n) (Cost.ask _) (fun ⟨_, o⟩ => ?_) (by simp)
  rcases o with _ | ⟨pk, ref⟩; · exact .pure _ _
  refine Cost.bind' (n := rs.length * 0) (m := xs.length * n)
    (each_cost (fun r => (Cost.ask (Sum.inr (Srv.eval 0 t r))).map _ |>.mono le_rfl) rs) (fun as => ?_) (by simp)
  refine Cost.bind' (m := 0) (Cost.subst (w := Sum.elim M.cost fun _ => 1)
    (fun q => Cost.ask (Sum.inl q)) (Cost.subst (w := fun _ => 1) (fun q => Cost.ask (Sum.inr q))
      (each_cost (fun x => (h pk ref as x).map _) _))) (fun _ => .pure _ _) ?_
  simpa using Nat.mul_le_mul_right n (List.length_take_le' ..)

theorem read_cost {Bq A Q R} [Nonempty A] (β : Bridge Bq A Q R) (q) :
    (β.read q).QBound (Fintype.card (β.I q)) := by
  have : ∀ l, (β.readList q l).QBound l.length := fun l => by
    induction l with
    | nil => exact .pure _ _
    | cons i l ih => exact Cost.query' (fun _ => ih.map _) (by simp; omega)
  exact ((this Finset.univ.toList).map _).mono (by simp)

/-- Each output costs the forger at most 67 hash calls. -/
theorem forge_cost (h : C.Fits) (E : Consts.ProofBytes N) (t pk ref as x) :
    (forge W A (Consts.bridge h E) t pk ref as x).QBound 67 := by
  unfold forge; split; swap; · exact .pure _ _
  refine Cost.map (Cost.subst (read_cost _) ?_) _
  unfold wPrf; split; swap; · exact .pure _ _
  rename_i kid _ _ _ _ t' x' _ _
  have one : Fintype.card Unit ≤ 1 := le_rfl
  have he := h.e
  simp only [Seeding.lift, prf, subst_bind]
  refine Cost.bind' (n := 65) (m := 2) ((Cost.ask (Q := (C.seeding N).Q) (R := (C.seeding N).R)
    (.inl (.inl (.ht kid t')))).mono ((Fintype.card_congr
      (Equiv.refl (Option (Fin P.e × Fin 64)))).trans_le (by simp; omega))) (fun r => ?_) le_rfl
  split; swap; · exact .pure _ _
  simp only [subst_bind]
  refine Cost.bind' (n := 1) (m := 1) ((Cost.ask (Q := (C.seeding N).Q) (R := (C.seeding N).R)
    (.inl (.inl (.h1 kid t' x')))).mono
      ((Fintype.card_congr (Equiv.refl Unit)).trans_le one)) (fun r => ?_) le_rfl
  split_ifs; · exact .pure _ _
  exact Cost.query' (n := 0) (fun _ => .pure _ _)
    ((Fintype.card_congr (Equiv.refl Unit)).trans_le one)

open Suites

/-- P192T with a server that skips the proof check: under any tag, the probing forger wins whenever the key is usable. -/
theorem P192T_noProof (Good t) {xs : List Bytes} (hn : xs.Nodup) (hl : num(probes_P192T + 1) ≤ xs.length) :
    let S := scheme SuiteId.P192T.codec (noProof SuiteId.P192T.codec) Good SuiteId.P192T.bridge
    (Final.rom _ _).run (hon (usable S t xs)) true ≤ S.omuAdv
      (prober S (Final.rom _ _) t (probeReqs probe_P192T) (forge SuiteId.P192T.codec probe_P192T SuiteId.P192T.bridge t) xs) :=
  noProof_broken probe_P192T SuiteId.P192T.bridge Good
    (Consts.codec_pk_inj P192T_fits.q (Consts.proofBytes P192T_fits P192T_proofFits).hw) P192T_fits.p
    (by decide +kernel) t hn hl

end Sylvanite.Witness
