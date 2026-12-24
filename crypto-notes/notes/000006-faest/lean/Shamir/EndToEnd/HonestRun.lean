import Shamir.EndToEnd.HonestAlg
import Shamir.EndToEnd.Sanity
import Shamir.EndToEnd.KeysLaw
import Potluck.Static.Sketch
/-! An honest run of the real game signs. -/
namespace Faest.Shamir.E2E.Honest
open Rep3 (Output withHash element)
open Rep3.E2E (readPub)
open Prog hiding pure bind
open List (range finRange)
open Parse (Holds)
open Sanity (W Nets W.pure W.bind W.ask W.all lift_expand corrupted simulate_owner)
variable {α β : Type} {D : Scenario} {κ : KeyFn D.G} {owner : Option (Owner D.G)} {s : Memory D.G} {n : Nets D} {o : Owner D.G} {p : Plan D.G}

theorem fine (h : D.Standard) (hT : D.C.TablesOK) : Fine D.G :=
  have ⟨ok, lam⟩ := Sanity.fine h hT
  ⟨ok, lam, (Parse.standard h).2, Checks.interp ok (Sanity.sizes h).1 (lam ▸ h.2.2.1), (Sanity.sizes h).1, lam ▸ h.2.2.1⟩

theorem verify (h : Fine D.G) {H k pk r iv msg σ} (hk : D.C.validKey pk k = true)
    (e : withHash H (D.C.finish (withHash H (D.C.preSign k pk r iv)) (withHash H (D.C.digest pk msg))) = some σ) :
    withHash H (D.C.verifyBits' pk msg σ.toBits) = true :=
  Rep3.E2E.Sanity.Fine.verify ⟨h.ok, by rw [h.lam]; decide, h.fits⟩ hk e

/-- While `I` holds, every party is willing to join with this `pk` and input. -/
structure Willing (D : Scenario) (κ : KeyFn D.G) (owner : Option (Owner D.G)) (job : Job D.G) (pk : PK D.C.P) (input : D.G.Party → Input)
    (I : Memory D.G → Prop) : Prop where
  keeps : ∀ s x, I s → I { s with output := update s.output job x }
  join : ∀ s i ident, I s → ∃ s', I s' ∧ (D.parties owner (.join job i ident) s).lift (S := Needs D.G) (D.fixKeys κ) =
    .query (S := Boxes D.G) ⟨job, .join i ident (input i), pk⟩ fun v =>
      .pure (some (shown v), { s' with output := update s'.output job (outputs v) })

theorem update_update (f : Job D.G → α) (j a b) : update (update f j a) j b = update f j b := by
  funext x; unfold update; split <;> rfl

def joins {m : Nat} (code : Fin m → Bits → Input → Proc m Output) (ident : Bits) (input : Fin m → Input) (l : List (Fin m)) (N : Net m Output) :
    Net m Output := l.foldl (fun N i => N.act (fun _ => false) code (.join i ident (input i))) N

theorem joins_congr {m : Nat} {code code' : Fin m → Bits → Input → Proc m Output} {ident input} {l : List (Fin m)}
    (h : ∀ i ∈ l, code i = code' i) (N) : joins code ident input l N = joins code' ident input l N := by
  induction l generalizing N with
  | nil => rfl
  | cons i l ih =>
    simp only [joins, List.foldl_cons] at ih ⊢
    rw [ih fun j e => h j (.tail _ e)]; simp only [Net.act, h i (.head _)]

theorem w_runJob (hc : D.corrupt = []) {job pk input I} (w : Willing D κ owner job pk input I) (ident schedule) (hs : I s) (hn : n job = {}) :
    W D κ owner (runJob D job ident schedule) s n fun v s' n' => I s' ∧ (∀ j, j ≠ job → n' j = n j) ∧ ∃ fresh u,
      u.status = honestStatus (D.protocol job pk) D.ids ident schedule (fun _ => ctrStream D.counter) fresh input ∧
      v = shown u ∧ s'.output job = outputs u := by
  let code (fresh : D.G.Party → StreamId D.G.n → Seed) (i : D.G.Party) :=
    (D.protocol job pk).start D.ids (fun _ => ctrStream D.counter) (fresh i) i
  have join (l : List D.G.Party) : ∀ (done : List D.G.Party) s fresh, (done ++ l).Nodup → I s →
      W D κ owner (mapList (β := Option (View D.G.n Bits)) (fun i => ask (S := Api D.G) (.join job i ident)) l) s
        (update n job (joins (code fresh) ident input done {}))
        fun _ s n' => I s ∧ ∃ fresh, n' = update n job (joins (code fresh) ident input (done ++ l) {}) := by
    induction l with
    | nil => exact fun done s fresh _ h => W.pure ⟨h, fresh, by rw [List.append_nil]⟩
    | cons i l ih =>
      intro done s fresh nd hs
      have new : i ∉ done := fun h => (List.nodup_append.1 nd).2.2 _ h _ (.head _) rfl
      obtain ⟨s', hs', e⟩ := w.join s i ident hs
      refine W.bind (W.ask e ?_)
      simp only [simulate_query, realBoxes, bind_eq, pure_eq, all_bind, all_pure, simulate_pure, update_same, update_update, corrupted hc]
      refine all_of_forall (fun f => ?_) _
      have := ih (done ++ [i]) _ (fun j => if j = i then f else fresh j) (by simpa using nd) (w.keeps _ (outputs (Net.view (joins
        (code fun j => if j = i then f else fresh j) ident input (done ++ [i]) {}) fun _ => false)) hs')
      have q : joins (code fun j => if j = i then f else fresh j) ident input (done ++ [i]) {} =
          (joins (code fresh) ident input done {}).act (fun _ => false)
            (fun i => (D.protocol job pk).start D.ids (fun _ => ctrStream D.counter) f i) (.join i ident (input i)) := by
        rw [joins_congr (code := code fresh) (code' := code fun j => if j = i then f else fresh j)
          fun j hj => by simp only [code, ite_eq_right fun e : j = i => new (e ▸ hj)]]
        simp only [joins, List.foldl_append, List.foldl_cons, List.foldl_nil, Net.act, code, ite_true]
      rw [q] at this
      exact W.bind (this.mono fun _ _ _ h => W.pure (by simpa using h))
  have deliver (l : Schedule D.G.n) : ∀ s N, I s →
      W D κ owner (mapList (β := View D.G.n Bits) (fun c : Fin _ × Fin _ => ask (S := Api D.G) (.deliver job c.1 c.2)) l) s (update n job N)
        fun _ s n' => I s ∧ n' = update n job (l.foldl Sanity.deliver N) := by
    induction l with
    | nil => exact fun s N h => ⟨h, rfl⟩
    | cons c l ih =>
      refine fun s N h => W.bind (W.ask rfl ?_)
      refine all_pure.2 ?_
      simp only [update_same, update_update]
      exact W.bind (ih _ _ (w.keeps _ _ h))
  have e : n = update n job {} := by funext j; unfold update; split <;> simp [*]
  conv in (occs := 1) n => rw [e]
  refine W.bind ((join _ [] s (fun _ _ => (0, 0)) (List.nodup_finRange _) hs).mono ?_)
  rintro _ s _ ⟨hs, fresh, rfl⟩
  refine W.bind ((deliver _ _ _ hs).mono ?_)
  rintro _ s _ ⟨hs, rfl⟩
  refine W.ask rfl ⟨w.keeps _ _ hs, fun j h => (update_other _ _ h).trans (update_other _ _ h), fresh, _, ?_, rfl, update_same ..⟩
  simp only [honestStatus, viewAfter, update_same, corrupted hc, List.foldl_append, List.foldl_map, List.nil_append]
  rfl

def quiet (s : Memory D.G) : Prop := s.votes = [] ∧ s.signed = []

theorem willing_keyGen (hc : D.corrupt = []) :
    Willing D κ none .keyGen ⟨0, 0⟩ (fun _ _ => []) fun s => quiet s ∧ s.started = [] :=
  ⟨fun _ _ h => h, fun s i ident h => ⟨s, h, by simp only [Scenario.parties, hc, List.not_mem_nil, Option.isSome_none, Bool.false_eq_true, or_self, ite_false]; rfl⟩⟩

def HasKey (owner : Option (Owner D.G)) (o : Owner D.G) (s : Memory D.G) : Prop := ∀ i, D.holding owner s i = some (o.pk, o.share i)

theorem willing_presign (o : Owner D.G) {b : Batch D.G} (nonce) (h1 : b.proper = true) (hq : b.size ≤ D.qp) :
    Willing D κ owner (.presign b nonce) o.pk (D.honestInput κ o b nonce) fun s =>
      quiet s ∧ HasKey owner o s ∧ (s.started = [] ∨ s.started = [(b, nonce)]) := by
  refine ⟨fun _ _ h => h, fun s i ident h => ?_⟩
  obtain ⟨l, hl, e⟩ : ∃ l, (l = [] ∨ l = [(b, nonce)]) ∧ D.starting s.started b nonce i = some l := by
    rcases h.2.2 with e | e <;> by_cases hi : i ∈ b.signers <;> simp [Scenario.starting, e, hi, h1, hq]
  refine ⟨{ s with started := l }, ⟨h.1, h.2.1, hl⟩, ?_⟩
  simp only [Scenario.parties, h.2.1 i, e, bind_eq, lift_bind, lift_mapList, lift_expand, Rep3.E2E.Sanity.mapList_pure]
  rfl

theorem playIsTheGame : PlayIsTheGame := fun D strong A => by
  simp only [Scenario.advantage, Scenario.experiment, play, bind_eq, pure_eq, simulate_bind, simulate_owner, simulate_pure, bind_assoc', pure_bind']

/-- Calls that only add votes. -/
theorem w_map {f : α → Prog (Api D.G) β} (g : α → β) (u : α → List D.G.Vote) {l : List α} {Q : List β → Memory D.G → Nets D → Prop}
    (hf : ∀ a ∈ l, ∀ v, ((f a).simulate (D.parties owner) { s with votes := v }).lift (S := Needs D.G) (D.fixKeys κ) =
      .pure (g a, { s with votes := u a ++ v })) (v)
    (h : Q (l.map g) { s with votes := l.reverse.flatMap u ++ v } n) : W D κ owner (mapList f l) { s with votes := v } n Q := by
  induction l generalizing v Q with
  | nil => exact h
  | cons a l ih =>
    refine W.bind ?_
    rw [W, hf a (.head _)]
    rw [simulate_pure, all_pure]
    exact W.bind (ih (fun a e => hf a (.tail _ e)) _ (W.pure (by simpa using h)))

def Voted (p : Plan D.G) (s : Memory D.G) : Prop :=
  ∃ mu, ∀ v, v ∈ s.votes ↔ ∃ i ∈ D.G.members p.Q, v = ⟨⟨p.session.sid, p.Q, mu⟩, i, p.msg⟩

theorem quorum_facts (hp : p.Valid) : D.G.t ≤ (D.G.members p.Q).length ∧ ∀ i ∈ D.G.members p.Q, i ∈ p.session.batch.signers := by
  have := hp.quorum
  simp only [Group.isQuorum, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
  exact this

theorem signers {R : Presigning D.G} (hR : R.batch = p.session.batch) (hp : p.Valid) : Signers R := by
  have := hp.proper
  simp only [Batch.proper, decide_eq_true_eq] at this
  unfold Signers; exact hR ▸ ⟨this.2.2.1, this.2.2.2.1⟩

theorem w_online (hF : Fine D.G) (hc : D.corrupt = []) (hp : p.Valid) {input coin} {out : Bits → Output} (hout : ∀ x, (out x).opened = x) {R : Presigning D.G}
    (hR : R = ⟨D.H, o.pk, p.session.batch, input, coin⟩) (h0 : R.keyCheck = 0)
    (H : ∀ i ∈ p.session.batch.signers, Holds R p.session.index i (D.coinsOf κ o p.session i))
    (hk : HasKey owner o s) (hq : quiet s) (ho : ∀ i, s.output p.session.job i = some (out R.opened)) :
    W D κ owner (online D p o.pk R.opened) s n fun σ s' _ => HasKey owner o s' ∧ s'.signed = [] ∧ Voted p s' ∧
      σ = withHash D.H (D.C.finish (R.presig p.session.index) (withHash D.H (D.C.digest o.pk p.msg))) := by
  have hQ := quorum_facts hp
  have pub : readPub D.C D.H o.pk p.session.batch.size R.opened p.session.index = some (R.presig p.session.index).pub := by
    subst hR; exact (Parse.readPub_opened ⟨D.H, o.pk, p.session.batch, input, coin⟩ hp.index).trans (ite_eq_left h0)
  have ready (v i) (hi : i ∈ p.session.batch.signers) :
      D.ready owner { s with votes := v } p.session i = some (o.pk, (R.presig p.session.index).pub.ch2) := by
    show D.ready owner s p.session i = _
    rw [Scenario.ready, ite_eq_left ⟨hi, hp.index⟩, hk i, ho i]
    simp only [Option.bind_some, hout, pub, Option.map_some]
  have hb : p.session.batch = R.batch := by rw [hR]
  have hs : (⟨R.batch, p.session.nonce, p.session.index⟩ : Session D.G) = p.session := by rw [← hb]
  clear hR
  obtain ⟨mu, hmu⟩ : ∃ mu, withHash D.H (D.C.digest o.pk p.msg) = mu := ⟨_, rfl⟩
  obtain ⟨M, hM, eM⟩ : ∃ M : D.G.Party → D.G.Party → D.G.Word, (∀ i j, M i j = M j i) ∧
      ∀ i j, (D.mask o.pk ⟨p.session.sid, p.Q, mu⟩ (fun _ => 0) i j).lift (S := Needs D.G) (D.fixKeys κ) = .pure (M i j) := by
    refine ⟨fun i j => (fun ij : D.G.Party × D.G.Party => D.prf.mask (κ (D.pairLabel (p.session.sid), [ij.1, ij.2]))
      (withHash D.H (D.C.label o.pk), ⟨p.session.sid, p.Q, mu⟩, ij)) (D.G.pair i j), fun i j => ?_, fun i j => ?_⟩
    · have : D.G.pair i j = D.G.pair j i :=
        by unfold Group.pair; split <;> split <;> rename_i a b <;> simp only [Fin.le_def] at a b <;>
          first | rfl | (have : i = j := Fin.ext (by omega); rw [this])
      simp only [this]
    · simp only [Scenario.mask, hc, List.not_mem_nil, ite_false]; rfl
  have sum {c} (e : Entry R p.session.index c) :=
    round1_sum R hF (signers hb.symm hp) h0 p.session.nonce (hb ▸ hp.index) (Q := p.Q) (hb ▸ hQ) mu (c := D.coinsOf κ o p.session) (hb ▸ H) hM e
  have sum2 := round2_sum R hF (signers hb.symm hp) h0 (hb ▸ hp.table) p.session.nonce (hb ▸ hp.index) (l := p.R) (hb ▸ hp.round2)
    (c := D.coinsOf κ o p.session) (hb ▸ H)
  rw [hs, ← hb] at sum sum2
  simp only [online, pub, Option.elim_some, bind_eq, pure_eq, hmu]
  refine W.bind (w_map (s := s) (fun i => some (wordPart p.session.batch (D.G.round1 (D.coinsOf κ o p.session i) i p.Q mu
    (((D.G.members p.Q).filter (· ≠ i)).map (M i))))) (fun i => [⟨⟨p.session.sid, p.Q, mu⟩, i, p.msg⟩]) (fun i hi v => ?_) s.votes ?_)
  · refine (congrArg _ (simulate_ask (S := Api D.G) _ _ _)).trans ?_
    have q : p.Q[i] = true := (List.mem_filter.1 hi).2
    simp only [Scenario.parties, ready v i (hQ.2 i hi), q, hp.quorum, not_true_eq_false, or_self, ite_false, bind_eq, lift_bind, lift_expand,
      hmu, lift_mapList, eM, Rep3.E2E.Sanity.mapList_pure]
    rfl
  have ea : (Vector.ofFn fun c : Fin 7 => (R.presig p.session.index).a[c.val]) = (R.presig p.session.index).a := Vector.ofFn_getElem
  simp only [Checks.total_zip, Option.getD_some, fun c : Fin 7 => (sum (entry_a R _ c.isLt)).trans (value_a R _ _ c.isLt), ea]
  obtain ⟨found, hf⟩ : ∃ x, withHash D.H (D.C.challenge (R.presig p.session.index).pub.ch2 (R.presig p.session.index).a mu) = x := ⟨_, rfl⟩
  refine W.bind (w_map (s := s) (fun i => found.elim .noCounter fun c => .pads c (D.G.select (D.coinsOf κ o p.session i).pad c.1))
    (fun _ => []) (fun i hi v => ?_) _ (W.pure ⟨hk, hq.2, ⟨mu, fun v => by simp [hq.1]⟩, ?_⟩))
  · have m := hp.round2.2.2 i hi
    have e := (sum (entry_mac R _ (hb ▸ m))).trans (value_mac R mu (hb ▸ m) (H i m))
    rw [← hb] at e
    generalize h1 : Vector.ofFn (n := 7) (α := D.C.K) _ = a'
    generalize h2 : Checks.total ((D.G.members p.Q).zip _) _ = m'
    simp only [hmu, Checks.total_zip, Option.getD_some, fun c : Fin 7 => (sum (entry_a R _ c.isLt)).trans (value_a R _ _ c.isLt), ea, e] at h1 h2
    subst h1 h2
    refine (congrArg _ (simulate_ask (S := Api D.G) _ _ _)).trans ?_
    simp only [Scenario.parties, ready v i m, bind_eq, lift_bind, lift_expand, hmu, pure_bind', ne_eq, not_true_eq_false, ite_false, hf,
      Batch.code, hp.table, Bool.false_eq_true, Static.Sketch.table_release]
    rfl
  · rw [Ctx.finish, bind_eq, Rep3.E2E.Sanity.withHash_bind, hf]
    clear hf
    rcases found with _ | ⟨ch3, ctr⟩
    · rfl
    · simp only [Checks.total_zip]
      exact congrArg (fun x => some (D.C.assemble _ _ _ _ _ x)) (sum2 ch3)

def Good (o : Owner D.G) : Prop :=
  D.C.validKey o.pk o.k = true ∧ ∃ ξ r, o.share = D.G.shareOf #v[⟨o.k⟩, ξ, ξ ^ 3 + ξ * ⟨o.k⟩] r

def Signed (owner : Option (Owner D.G)) (p : Plan D.G) (out : Outcome D.C) (s : Memory D.G) : Prop := ∀ pk σ, out = some (pk, σ) →
  ∃ (o : Owner D.G) (r : D.C.Key) (iv : BitVec 128), pk = o.pk ∧ Good o ∧ HasKey owner o s ∧ s.signed = [] ∧ Voted p s ∧
    σ = withHash D.H (D.C.finish (withHash D.H (D.C.preSign o.k o.pk r iv)) (withHash D.H (D.C.digest o.pk p.msg)))

theorem of_stopped {u : View D.G.n Output} (h : ∀ i, u.status i = .stopped) : hasStopped D (shown u) = true := by simp only [hasStopped, shown, h]
theorem of_output {u : View D.G.n Output} {r : D.G.Party → Output} (h : ∀ i, u.status i = .output (r i)) :
    openedIn D (shown u) = (r D.someone).opened ∧ ∀ i, outputs u i = some (r i) := by
  simp only [openedIn, outputs, shown, h, Option.getD_some, implies_true, and_self]

theorem triple_eq (hF : Fine D.G) (R : Presigning D.G) (hp : R.batch.proper = true) (x : Vector D.C.K 3) (r)
    (h : ∀ i ∈ R.batch.signers, i ∈ R.batch.first.toList → ∀ n (h : n < 3), R.input i n = (D.G.shareOf x r i)[n]) : R.triple = x := by
  simp only [Batch.proper, decide_eq_true_eq, List.all_eq_true] at hp
  refine Eq.trans (congrArg (D.G.interpolate R.batch.first) (funext fun q => Vector.ext fun c hc => ?_))
    (Checks.interpolate_eq hF.interp x r (v := R.batch.first) hp.2.1)
  rw [Vector.getElem_ofFn]
  have m : R.batch.first[q] ∈ R.batch.first.toList := Vector.mem_toList_iff.2 (Vector.getElem_mem q.isLt)
  exact h _ (hp.2.2.2.2 _ m) m c hc

theorem w_presign (hF : Fine D.G) (hc : D.corrupt = []) (hp : p.Valid) (good : Good o)
    (C : ∀ job pk, job = .keyGen ∨ job = p.session.job →
      Completes (D.frame job) (D.protocol job pk) (D.program job pk) p.ident (p.schedule job pk))
    (hk : HasKey owner o s) (hq : quiet s) (hs : s.started = []) (hn : n p.session.job = {}) :
    W D κ owner (presignAndSign D p o.pk) s n fun out s _ => Signed owner p out s := by
  refine W.bind ((w_runJob hc (willing_presign o p.session.nonce hp.proper hp.budget) _ _ ⟨hq, hk, .inl hs⟩ hn).mono ?_)
  rintro _ s n ⟨⟨hq, hk, -⟩, -, fresh, u, hu, rfl, ho⟩
  have c := C p.session.job o.pk (.inr rfl) (fun _ => ctrStream D.counter) fresh
    (D.honestInput κ o p.session.batch p.session.nonce)
  dsimp only at c
  rw [← show u.status = honestStatus (D.protocol p.session.job o.pk) (D.frame p.session.job).ids _ _
    (fun _ => ctrStream D.counter) _ _ from hu] at c
  split
  next => exact W.pure nofun
  next stop =>
  obtain ⟨coins, c⟩ := c.resolve_left (stop ∘ of_stopped)
  let R : Presigning D.G := ⟨D.H, o.pk, p.session.batch, fun i c => element D.C ((p.session.batch.roles D.someone).inputs
    (presignProgram D.H o.pk p.session.batch) (D.honestInput κ o p.session.batch p.session.nonce) 0) (p.session.batch.blockAt i + c),
    element D.C coins⟩
  replace c : ∀ i, u.status i = .output ⟨R.opened, fun _ => []⟩ := c
  have read (i) (hi : i ∈ p.session.batch.signers) := Parse.signerInput_read R hF.fits (i := i) (share := o.share i)
    (c := fun j => D.coinsOf κ o ⟨p.session.batch, p.session.nonce, j⟩ i) hi fun n hn =>
      (Parse.block_read D.H o.pk D.someone _ _ hi hn).trans (by simp only [R, Scenario.honestInput, ite_eq_left hi])
  obtain ⟨ξ, r, e⟩ := good.2
  have tr : R.triple = #v[⟨o.k⟩, ξ, ξ ^ 3 + ξ * ⟨o.k⟩] := by
    exact triple_eq hF R hp.proper _ r fun i hi => e ▸ (read i hi).1
  have h0 : R.keyCheck = 0 := by
    have z (ω x : D.C.K) : ω * (x + x) = 0 := by rw [GF.add_self, GF.mul_zero]
    rw [Presigning.keyCheck, tr, GF.add_assoc]
    simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, z]
  rw [(of_output c).1]
  refine W.bind ((w_online hF hc hp (out := fun x => ⟨x, fun _ => []⟩) (fun _ => rfl) (R := R) rfl h0 (fun i hi => (read i hi).2 _ hp.index) hk hq
    fun i => (congrFun ho i).trans ((of_output c).2 i)).mono fun σ s n h => W.pure fun pk σ' e => ?_)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  refine ⟨o, R.root p.session.index, R.ivpre p.session.index, rfl, good, h.1, h.2.1, h.2.2.1, ?_⟩
  rw [h.2.2.2, Presigning.presig, show R.triple[0].val = o.k by rw [tr]; rfl]

theorem generate_cases (coin) (l : List D.C.K) : (generate D.G coin l).opened = List.replicate l.length true ∨ ∃ o : Owner D.G, Good o ∧
    (generate D.G coin l).opened.dropWhile id = false :: (toBits o.pk.x ++ toBits o.pk.y) ∧ (generate D.G coin l).given = allShares o.share := by
  induction l with
  | nil => exact .inl rfl
  | cons k l ih =>
    rw [generate]; split
    next => exact ih.imp (congrArg (true :: ·)) id
    next h => exact .inr ⟨⟨k.val, ⟨(coin 1).val.setWidth _, D.C.owf ((coin 1).val.setWidth _) k.val⟩, _⟩,
        ⟨by simp only [Ctx.validKey, h]; simp, coin 0, _, rfl⟩, rfl, rfl⟩

theorem readKey_congr {i : D.G.Party} {x y : Output} (a : x.opened.dropWhile id = y.opened.dropWhile id) (b : x.given = y.given) :
    readKey i x = readKey i y := by simp only [readKey, a, b]

theorem readKey_pk {i : D.G.Party} {x : Output} {pk sh} (h : readKey i x = some (pk, sh)) :
    (readKey i ⟨x.opened, fun _ => []⟩).elim ⟨0, 0⟩ (·.1) = pk := by
  simp only [readKey] at h ⊢
  generalize List.dropWhile _ _ = l at h ⊢
  cases l with
  | nil => cases h
  | cons _ l => exact (Prod.mk.inj (Option.some.inj h)).1

theorem all_owner : All (fun owner => ∀ o, owner = some o → Good o) (D.drawOwner (S := Sig.empty)) := by
  unfold Scenario.drawOwner; split
  · refine Ctx.keyGen_valid.bind fun key h => ?_
    simp only [Group.deal, bind_eq, pure_eq, all_bind, all_pure]
    exact all_of_forall (fun ξ => all_of_forall (fun r o e => Option.some.inj e ▸ ⟨h, ξ, r, rfl⟩) _) _
  · exact fun _ e => nomatch e

theorem hasKey_dealt (hc : D.corrupt = []) : HasKey (some o) o s := fun i => by simp [Scenario.holding, hc]

theorem w_honest (hF : Fine D.G) (hc : D.corrupt = []) (hp : p.Valid) (good : ∀ o, owner = some o → Good o)
    (C : ∀ job pk, job = .keyGen ∨ job = p.session.job →
      Completes (D.frame job) (D.protocol job pk) (D.program job pk) p.ident (p.schedule job pk)) :
    W D κ owner (honestRun D p (D.told owner)) {} (fun _ => {}) fun out s _ => Signed owner p out s := by
  cases owner with
  | some o => exact w_presign hF hc hp (good o rfl) C (hasKey_dealt hc) ⟨rfl, rfl⟩ rfl rfl
  | none =>
    refine W.bind ((w_runJob hc (willing_keyGen hc) _ _ ⟨⟨rfl, rfl⟩, rfl⟩ rfl).mono ?_)
    rintro _ s n ⟨⟨hq, hs⟩, hn, fresh, u, hu, rfl, ho⟩
    have c := C .keyGen ⟨0, 0⟩ (.inl rfl) (fun _ => ctrStream D.counter) fresh fun _ _ => []
    dsimp only at c
    rw [← show u.status = honestStatus (D.protocol .keyGen ⟨0, 0⟩) (D.frame .keyGen).ids _ _ _ _ _ from hu] at c
    split
    next => exact W.pure nofun
    next stop =>
    obtain ⟨coins, c⟩ := c.resolve_left fun h => stop (.inl (of_stopped h))
    simp only [Scenario.program, keyGenProgram, Scenario.frame] at c
    rw [(of_output c).1] at stop ⊢
    obtain ⟨o, good, e, g⟩ := (generate_cases _ _).resolve_left fun h => stop (.inr (h.trans (by simp)))
    have key (i) := (readKey_congr (i := i) (x := (D.roles .keyGen).only (· = i) _)
      (y := (D.roles .keyGen).only (· = i) ⟨false :: (toBits o.pk.x ++ toBits o.pk.y), allShares o.share⟩) e
      (by simp only [Roles.only, g])).trans (Keys.readKey_accept D hF.lam o.pk o.share i)
    refine (readKey_pk (key D.someone)).symm ▸ w_presign hF hc hp good C (fun i => ?_) hq hs (hn _ nofun)
    simp only [Scenario.holding, hc, List.not_mem_nil, ite_false, ho, (of_output c).2 i, Option.bind_some]
    exact key i

theorem wins_fresh {strong msg x} (hk : HasKey owner o s) (h1 : s.signed = []) (h2 : ∀ v ∈ s.votes, v.msg ≠ msg)
    (h3 : ∀ v ∈ s.votes, ∀ w ∈ s.votes, v.req = w.req) (h : withHash D.H (D.C.verifyBits' o.pk msg x) = true) :
    D.wins owner strong (msg, [x]) s = true := by
  have t : D.timesSigned s msg = 0 := by
    rw [Scenario.timesSigned, h1, List.filter_eq_nil_iff.2 fun v e => by simpa using h2 v e]; rfl
  have u : D.G.singleUse { corrupt := D.corrupt, votes := s.votes } = true := decide_eq_true fun r a r' b _ => by
    obtain ⟨v, a', rfl⟩ := List.mem_map.1 (List.mem_filter.1 a).1
    obtain ⟨w, b', rfl⟩ := List.mem_map.1 (List.mem_filter.1 b).1
    rw [h3 v a' w b']
  have v : ((finRange D.G.n).any fun i => (D.holding owner s i).any fun h =>
      [x].all fun σ => withHash D.H (D.C.verifyBits' h.1 msg σ)) = true :=
    List.any_eq_true.2 ⟨D.someone, List.mem_finRange _, by simp [hk _, h]⟩
  simp only [Scenario.wins, t, u, v]; simp

theorem honestRunSigns : HonestRunSigns := fun D p hD hT hc hp C => by
  have hF := fine hD hT
  have always {α} {P : α → Prop} (x : Prog Sig.empty α) : All P x → x.Always P := by induction x <;> simp_all [All, Prog.Always]
  refine always _ (all_owner.bind fun owner good => (W.all fun κ => w_honest hF hc hp good C).bind ?_)
  rintro ⟨⟨⟨out, s⟩, _⟩, _⟩ h pk σ e
  obtain ⟨o, r, iv, rfl, good, hk, hs, ⟨mu, hv⟩, e⟩ := h pk σ e
  dsimp only at hk hs hv
  have all (v) (h : v ∈ s.votes) : v.req = ⟨p.session.sid, p.Q, mu⟩ ∧ v.msg = p.msg := by obtain ⟨i, -, rfl⟩ := (hv v).1 h; exact ⟨rfl, rfl⟩
  refine ⟨⟨o.k, r, iv, good.1, by simp only [bind_eq, Rep3.E2E.Sanity.withHash_bind]; exact e⟩, fun x h => verify hF good.1 (e.symm.trans h), ?_,
    fun strong msg x ne h => wins_fresh hk hs (fun v m e => ne (e ▸ (all v m).2)) (fun v a w b => (all v a).1.trans (all w b).1.symm) h⟩
  have one (l : List D.G.Sid) (a) (h : a ∈ l) (e : ∀ b ∈ l, b = a) : l.eraseDups.length = 1 := by
    cases l with
    | nil => cases h
    | cons b l => rw [List.eraseDups_cons, List.filter_eq_nil_iff.2 fun c m => by simp [e b (.head _), e c (.tail _ m)]]; rfl
  rw [Scenario.timesSigned, hs, List.filter_eq_self.2 fun v m => decide_eq_true (all v m).2]
  obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le hF.pos (quorum_facts hp).1)
  refine one _ (p.session.sid) (List.mem_map.2 ⟨⟨_, p.Q, mu⟩, List.mem_filter.2 ⟨List.mem_map.2 ⟨_, (hv _).2 ⟨i, hi, rfl⟩, rfl⟩,
    List.all_eq_true.2 fun j hj => Bool.or_eq_true_iff.2 (.inr (List.any_eq_true.2 ⟨_, (hv _).2 ⟨j, hj, rfl⟩, by simp⟩))⟩, rfl⟩) fun b m => ?_
  obtain ⟨r, mr, rfl⟩ := List.mem_map.1 m
  obtain ⟨v, m', rfl⟩ := List.mem_map.1 (List.mem_filter.1 mr).1
  rw [(all v m').1]

end Faest.Shamir.E2E.Honest
