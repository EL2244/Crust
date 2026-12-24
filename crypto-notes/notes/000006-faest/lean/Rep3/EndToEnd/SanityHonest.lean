import Rep3.EndToEnd.SanityRun
import Rep3.EndToEnd.SanityAlg
import Potluck.Static.Sketch
/-! An honest run of the real game signs. -/
namespace Faest.Rep3.E2E.Sanity
open Prog hiding pure bind
open List (range finRange)
open Parse (At Holds)
variable {α β : Type} {D : Scenario} {κ : KeyFn D.C} {owner : Option (Owner D.C)} {s : Memory D.C} {n : Nets} {o : Owner D.C} {p : Plan D.C}

/-- Calls that only add votes. -/
theorem w_map {f : α → Prog (Api D.C) β} (g : α → β) (u : α → List (trio D.C).Vote) {l : List α} {Q : List β → Memory D.C → Nets → Prop}
    (hf : ∀ a ∈ l, ∀ v, ((f a).simulate (D.parties owner) { s with votes := v }).lift (S := Needs D.C) (D.fixKeys κ) =
      .pure (g a, { s with votes := u a ++ v })) (v)
    (h : Q (l.map g) { s with votes := l.reverse.flatMap u ++ v } n) : W D κ owner (mapList f l) { s with votes := v } n Q := by
  induction l generalizing v Q with
  | nil => exact h
  | cons a l ih =>
    refine W.bind ?_
    rw [W, hf a (.head _)]
    rw [simulate_pure, all_pure]
    exact W.bind (ih (fun a e => hf a (.tail _ e)) _ (W.pure (by simpa using h)))

def Voted (p : Plan D.C) (s : Memory D.C) : Prop :=
  ∃ mu, ∀ v, v ∈ s.votes ↔ ∃ i ∈ (trio D.C).members p.Q, v = ⟨⟨p.session.sid D.C, p.Q, mu⟩, i, p.msg⟩

theorem quorum_facts (hp : p.Valid) : 2 ≤ ((trio D.C).members p.Q).length ∧ ∀ i ∈ (trio D.C).members p.Q, i ∈ p.session.batch.signers := by
  have := hp.quorum
  simp only [Group.isQuorum, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
  exact this

theorem w_online (hF : Fine D.C) (hc : D.corrupt = none) (hp : p.Valid) {input coin} {R : Presigning D.C}
    (hR : R = ⟨D.H, o.pk, p.session.batch, input, coin⟩) (h0 : R.keyCheck = 0)
    (H : ∀ i ∈ p.session.batch.signers, Holds R p.session.index i (D.coinsOf κ o p.session i))
    (hk : HasKey owner o s) (hq : quiet s) (ho : ∀ i, s.output p.session.job i = some (R.opened, [])) :
    W D κ owner (online D p o.pk R.opened) s n fun σ s' _ => HasKey owner o s' ∧ s'.signed = [] ∧ Voted p s' ∧
      σ = withHash D.H (D.C.finish (R.presig p.session.index) (withHash D.H (D.C.digest o.pk p.msg))) := by
  have hQ := quorum_facts hp
  have pub : readPub D.C D.H o.pk p.session.batch.size R.opened p.session.index = some (R.presig p.session.index).pub := by
    subst hR; exact (Parse.readPub_opened ⟨D.H, o.pk, p.session.batch, input, coin⟩ hp.index).trans (ite_eq_left h0)
  have ready (v i) (hi : i ∈ p.session.batch.signers) :
      D.ready owner { s with votes := v } p.session i = some (o.pk, (R.presig p.session.index).pub.ch2) := by
    show D.ready owner s p.session i = _
    rw [Scenario.ready, ite_eq_left ⟨hi, hp.index⟩, hk i, ho i]
    simp only [Option.bind_some, pub, Option.map_some]
  have hb : p.session.batch = R.batch := by rw [hR]
  have hs : (⟨R.batch, p.session.nonce, p.session.index⟩ : Session) = p.session := by rw [← hb]
  clear hR
  obtain ⟨mu, hmu⟩ : ∃ mu, withHash D.H (D.C.digest o.pk p.msg) = mu := ⟨_, rfl⟩
  obtain ⟨M, hM, eM⟩ : ∃ M : Party → Party → (trio D.C).Word, (∀ i j, M i j = M j i) ∧
      ∀ i j, (D.mask o.pk ⟨p.session.sid D.C, p.Q, mu⟩ 0 i j).lift (S := Needs D.C) (D.fixKeys κ) = .pure (M i j) := by
    refine ⟨fun i j => (fun ij : Party × Party => D.prf.mask (κ (D.pairLabel (p.session.sid D.C), [ij.1, ij.2]))
      (withHash D.H (D.C.label o.pk), ⟨p.session.sid D.C, p.Q, mu⟩, ij)) ((trio D.C).pair i j), fun i j => ?_, fun i j => ?_⟩
    · have : (trio D.C).pair i j = (trio D.C).pair j i :=
        (by decide : ∀ i j : Party, (if i ≤ j then (i, j) else (j, i)) = if j ≤ i then (j, i) else (i, j)) i j
      simp only [this]
    · simp only [Scenario.mask, hc]; rfl
  have sum {c} (e : Entry R p.session.index c) :=
    round1_sum R hF h0 p.session.nonce (hb ▸ hp.index) (Q := p.Q) (hb ▸ hQ) mu (c := D.coinsOf κ o p.session) (hb ▸ H) hM e
  have sum2 := round2_sum R hF h0 (hb ▸ hp.table) p.session.nonce (hb ▸ hp.index) (l := p.R) (hb ▸ hp.round2)
    (c := D.coinsOf κ o p.session) (hb ▸ H)
  rw [hs, ← hb] at sum sum2
  simp only [online, pub, Option.elim_some, bind_eq, pure_eq, hmu]
  refine W.bind (w_map (s := s) (fun i => some (wordPart p.session.batch ((trio D.C).round1 (D.coinsOf κ o p.session i) i p.Q mu
    ((((trio D.C).members p.Q).filter (· ≠ i)).map (M i))))) (fun i => [⟨⟨p.session.sid D.C, p.Q, mu⟩, i, p.msg⟩]) (fun i hi v => ?_) s.votes ?_)
  · refine (congrArg _ (simulate_ask (S := Api D.C) _ _ _)).trans ?_
    have q : p.Q[i] = true := (List.mem_filter.1 hi).2
    simp only [Scenario.parties, ready v i (hQ.2 i hi), q, hp.quorum, not_true_eq_false, or_self, ite_false, bind_eq, lift_bind, lift_expand,
      hmu, lift_mapList, eM, mapList_pure]
    rfl
  have ea : (Vector.ofFn fun c : Fin 7 => (R.presig p.session.index).a[c.val]) = (R.presig p.session.index).a := Vector.ofFn_getElem
  simp only [Checks.total_zip, Option.getD_some, fun c : Fin 7 => (sum (entry_a R _ c.isLt)).trans (value_a R _ _ c.isLt), ea]
  obtain ⟨found, hf⟩ : ∃ x, withHash D.H (D.C.challenge (R.presig p.session.index).pub.ch2 (R.presig p.session.index).a mu) = x := ⟨_, rfl⟩
  refine W.bind (w_map (s := s) (fun i => found.elim .noCounter fun c => .pads c ((trio D.C).select (D.coinsOf κ o p.session i).pad c.1))
    (fun _ => []) (fun i hi v => ?_) _ (W.pure ⟨hk, hq.2, ⟨mu, fun v => by simp [hq.1]⟩, ?_⟩))
  · have m := hp.round2.2.2 i hi
    have e := (sum (entry_mac R _ (hb ▸ m))).trans (value_mac R mu (hb ▸ m) (H i m))
    rw [← hb] at e
    generalize h1 : Vector.ofFn (n := 7) (α := D.C.K) _ = a'
    generalize h2 : Checks.total (((trio D.C).members p.Q).zip _) _ = m'
    simp only [hmu, Checks.total_zip, Option.getD_some, fun c : Fin 7 => (sum (entry_a R _ c.isLt)).trans (value_a R _ _ c.isLt), ea, e] at h1 h2
    subst h1 h2
    refine (congrArg _ (simulate_ask (S := Api D.C) _ _ _)).trans ?_
    simp only [Scenario.parties, ready v i m, bind_eq, lift_bind, lift_expand, hmu, pure_bind', ne_eq, not_true_eq_false, ite_false, hf,
      Batch.code, hp.table, Bool.false_eq_true, Static.Sketch.table_release]
    rfl
  · rw [Ctx.finish, bind_eq, withHash_bind, hf]
    clear hf
    rcases found with _ | ⟨ch3, ctr⟩
    · rfl
    · simp only [Checks.total_zip]
      exact congrArg (fun x => some (D.C.assemble _ _ _ _ _ x)) (sum2 ch3)

def Good (o : Owner D.C) : Prop :=
  D.C.validKey o.pk o.k = true ∧ ∃ ξ r, o.share = (trio D.C).shareOf #v[⟨o.k⟩, ξ, ξ ^ 3 + ξ * ⟨o.k⟩] r

def Signed (owner : Option (Owner D.C)) (p : Plan D.C) (out : Outcome D.C) (s : Memory D.C) : Prop := ∀ pk σ, out = some (pk, σ) →
  ∃ (o : Owner D.C) (r : D.C.Key) (iv : BitVec 128), pk = o.pk ∧ Good o ∧ HasKey owner o s ∧ s.signed = [] ∧ Voted p s ∧
    σ = withHash D.H (D.C.finish (withHash D.H (D.C.preSign o.k o.pk r iv)) (withHash D.H (D.C.digest o.pk p.msg)))

theorem of_stopped {u : View Result} (h : u.status 0 = .stopped) : hasStopped (shown u) = true := by simp only [hasStopped, shown, h]
theorem of_output {u : View Result} {i r} (h : u.status i = .output r) : openedTo (shown u) i = r.1 ∧ outputs u i = some r := by
  simp only [openedTo, outputs, shown, h, Option.getD_some, and_self]

theorem triple_eq (hF : Fine D.C) (R : Presigning D.C) (x : Vector D.C.K 3) (r)
    (h : ∀ i ∈ R.batch.signers, i ∈ R.batch.first.toList → ∀ n (h : n < 3), R.input i n = ((trio D.C).shareOf x r i)[n]) : R.triple = x := by
  refine Eq.trans (congrArg ((trio D.C).interpolate R.batch.first) (funext fun q => Vector.ext fun c hc => ?_))
    (Checks.interpolate_eq hF.interp x r (v := R.batch.first) (batch_facts R.batch).1)
  rw [Vector.getElem_ofFn]
  exact h _ ((batch_facts R.batch).2.1 q) (Vector.mem_toList_iff.2 (Vector.getElem_mem q.isLt)) c hc

theorem w_presign (hF : Fine D.C) (hc : D.corrupt = none) (hp : p.Valid) (good : Good o)
    (C : ∀ job pk, job.Proper → Completes (D.protocol job pk) (D.program job pk) p.ident (p.schedule job pk))
    (hk : HasKey owner o s) (hq : quiet s) (hs : s.started = []) (hn : n p.session.job = {}) :
    W D κ owner (presignAndSign D p o.pk) s n fun out s _ => Signed owner p out s := by
  have h1 : 1 ≤ p.session.batch.size := Nat.zero_lt_of_lt hp.index
  refine W.bind ((w_runJob hc (willing_presign o p.session.nonce h1 hp.budget hp.helper) _ _ ⟨hq, hk, .inl hs⟩ hn).mono ?_)
  rintro _ s n ⟨⟨hq, hk, -⟩, -, fresh, u, hu, rfl, ho⟩
  have c := C p.session.job o.pk h1 (fun _ => ctrStream D.counter) fresh (D.honestInput κ o p.session.batch p.session.nonce)
  rw [← show u.status = honestStatus (D.protocol p.session.job o.pk) _ _ _ _ _ from hu] at c
  split
  next => exact W.pure nofun
  next stop =>
  obtain ⟨coins, c⟩ := c.resolve_left (stop ∘ of_stopped)
  let R : Presigning D.C := ⟨D.H, o.pk, p.session.batch, fun i => element D.C (ofBits ((presignProgram D.C D.H o.pk p.session.batch).inputs i)
    (D.honestInput κ o p.session.batch p.session.nonce i)), element D.C coins⟩
  replace c : ∀ i, u.status i = .output (R.opened, []) := c
  have read (i) (hi : i ∈ p.session.batch.signers) := Parse.signerInput_read R hF.fits (i := i) (share := o.share i)
    (c := fun j => D.coinsOf κ o ⟨p.session.batch, p.session.nonce, j⟩ i) hi (by simp only [R, Scenario.honestInput, ite_eq_left hi])
  obtain ⟨ξ, r, e⟩ := good.2
  have tr : R.triple = #v[⟨o.k⟩, ξ, ξ ^ 3 + ξ * ⟨o.k⟩] := by
    exact triple_eq hF R _ r fun i hi => e ▸ (read i hi).1
  have h0 : R.keyCheck = 0 := by
    have z (ω x : D.C.K) : ω * (x + x) = 0 := by rw [GF.add_self, GF.mul_zero]
    rw [Presigning.keyCheck, tr, GF.add_assoc]
    simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, z]
  rw [(of_output (c 0)).1]
  refine W.bind ((w_online hF hc hp (R := R) rfl h0 (fun i hi => (read i hi).2 _ hp.index) hk hq
    fun i => (congrFun ho i).trans (of_output (c i)).2).mono fun σ s n h => W.pure fun pk σ' e => ?_)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  refine ⟨o, R.root p.session.index, R.ivpre p.session.index, rfl, good, h.1, h.2.1, h.2.2.1, ?_⟩
  rw [h.2.2.2, Presigning.presig, show R.triple[0].val = o.k by rw [tr]; rfl]

theorem generate_cases (coin) (l : List D.C.K) : (generate D.C coin l).opened = List.replicate l.length true ∨ ∃ o : Owner D.C, Good o ∧
    (generate D.C coin l).opened.dropWhile id = false :: (toBits o.pk.x ++ toBits o.pk.y) ∧
    (generate D.C coin l).given = fun i => bitsK (o.share i).toList := by
  induction l with
  | nil => exact .inl rfl
  | cons k l ih =>
    rw [generate]; split
    next => exact ih.imp (congrArg (true :: ·)) id
    next h => exact .inr ⟨⟨k.val, ⟨(coin 4).val.setWidth _, D.C.owf ((coin 4).val.setWidth _) k.val⟩,
        (trio D.C).shareOf #v[k, coin 0, coin 0 ^ 3 + coin 0 * k] #v[#v[coin 1, coin 2, coin 3]]⟩,
        ⟨by simp only [Ctx.validKey, h]; simp, coin 0, _, rfl⟩, rfl, rfl⟩

theorem readKey_eq {x y : Bits} {pk : PK D.C.P} (h : x.dropWhile id = false :: (toBits pk.x ++ toBits pk.y)) :
    readKey D.C (x, y) = some (pk, Vector.ofFn fun c => ⟨slice y (D.C.P.lam * c) _⟩) := by
  simp only [readKey, h]
  rw [(At.refl _).left.slice, (((At.refl (toBits pk.x ++ toBits pk.y)).right (toBits_length _)).cast (Nat.zero_add _)).slice]

theorem all_owner : All (fun owner => ∀ o, owner = some o → Good o) (D.drawOwner (S := Sig.empty)) := by
  unfold Scenario.drawOwner; split
  · refine Ctx.keyGen_valid.bind fun key h => ?_
    simp only [Group.deal, bind_eq, pure_eq, all_bind, all_pure]
    exact all_of_forall (fun ξ => all_of_forall (fun r o e => Option.some.inj e ▸ ⟨h, ξ, r, rfl⟩) _) _
  · exact fun _ e => nomatch e

theorem hasKey_dealt (hc : D.corrupt = none) : HasKey (some o) o s := fun i => by simp [Scenario.holding, hc]

theorem w_honest (hF : Fine D.C) (hc : D.corrupt = none) (hp : p.Valid) (good : ∀ o, owner = some o → Good o)
    (C : ∀ job pk, job.Proper → Completes (D.protocol job pk) (D.program job pk) p.ident (p.schedule job pk)) :
    W D κ owner (honestRun D p (D.told owner)) {} (fun _ => {}) fun out s _ => Signed owner p out s := by
  cases owner with
  | some o => exact w_presign hF hc hp (good o rfl) C (hasKey_dealt hc) ⟨rfl, rfl⟩ rfl rfl
  | none =>
    refine W.bind ((w_runJob hc (willing_keyGen hc) _ _ ⟨⟨rfl, rfl⟩, rfl⟩ rfl).mono ?_)
    rintro _ s n ⟨⟨hq, hs⟩, hn, fresh, u, hu, rfl, ho⟩
    have c := C .keyGen ⟨0, 0⟩ trivial (fun _ => ctrStream D.counter) fresh fun _ => []
    rw [← hu] at c
    split
    next => exact W.pure nofun
    next stop =>
    obtain ⟨coins, c⟩ := c.resolve_left fun h => stop (.inl (of_stopped h))
    simp only [Scenario.program, withholding, withhold, hp.helper, reduceCtorEq, ite_false, keyGenProgram, Output.to] at c
    rw [(of_output (c 0)).1] at stop ⊢
    obtain ⟨o, good, e, g⟩ := (generate_cases _ _).resolve_left fun h => stop (.inr (h.trans (by simp)))
    rw [readKey_eq e]
    refine w_presign hF hc hp good C (fun i => ?_) hq hs (hn _ nofun)
    simp only [Scenario.holding, hc, reduceCtorEq, ite_false, ho, (of_output (c i)).2, Option.bind_some]
    rw [readKey_eq e, g]
    refine congrArg (fun v => some (o.pk, v)) (Vector.ext fun c h => ?_)
    rw [Vector.getElem_ofFn, ← Nat.zero_add (_ * _)]
    exact ((At.refl (bitsK (o.share i).toList)).sliceK c (by simpa using h)).trans (Vector.getElem_toList _)

theorem wins_fresh {strong msg x} (hk : HasKey owner o s) (h1 : s.signed = []) (h2 : ∀ v ∈ s.votes, v.msg ≠ msg)
    (h3 : ∀ v ∈ s.votes, ∀ w ∈ s.votes, v.req = w.req) (h : withHash D.H (D.C.verifyBits' o.pk msg x) = true) :
    D.wins owner strong (msg, [x]) s = true := by
  have t : D.timesSigned s msg = 0 := by
    rw [Scenario.timesSigned, h1, List.filter_eq_nil_iff.2 fun v e => by simpa using h2 v e]; rfl
  have u : (trio D.C).singleUse { corrupt := D.corrupt.toList, votes := s.votes } = true := decide_eq_true fun r a r' b _ => by
    obtain ⟨v, a', rfl⟩ := List.mem_map.1 (List.mem_filter.1 a).1
    obtain ⟨w, b', rfl⟩ := List.mem_map.1 (List.mem_filter.1 b).1
    rw [h3 v a' w b']
  simp [Scenario.wins, t, u, hk _, h]

theorem honestRunSigns : HonestRunSigns := fun D p hD hT hc hp C => by
  have hF := fine hD hT
  have always {α} {P : α → Prop} (x : Prog Sig.empty α) : All P x → x.Always P := by induction x <;> simp_all [All, Prog.Always]
  refine always _ (all_owner.bind fun owner good => (W.all fun κ => w_honest hF hc hp good C).bind ?_)
  rintro ⟨⟨⟨out, s⟩, _⟩, _⟩ h pk σ e
  obtain ⟨o, r, iv, rfl, good, hk, hs, ⟨mu, hv⟩, e⟩ := h pk σ e
  dsimp only at hk hs hv
  have all (v) (h : v ∈ s.votes) : v.req = ⟨p.session.sid D.C, p.Q, mu⟩ ∧ v.msg = p.msg := by obtain ⟨i, -, rfl⟩ := (hv v).1 h; exact ⟨rfl, rfl⟩
  refine ⟨⟨o.k, r, iv, good.1, by simp only [bind_eq, withHash_bind]; exact e⟩, fun x h => hF.verify good.1 (e.symm.trans h), ?_,
    fun strong msg x ne h => wins_fresh hk hs (fun v m e => ne (e ▸ (all v m).2)) (fun v a w b => (all v a).1.trans (all w b).1.symm) h⟩
  have one (l : List (trio D.C).Sid) (a) (h : a ∈ l) (e : ∀ b ∈ l, b = a) : l.eraseDups.length = 1 := by
    cases l with
    | nil => cases h
    | cons b l => rw [List.eraseDups_cons, List.filter_eq_nil_iff.2 fun c m => by simp [e b (.head _), e c (.tail _ m)]]; rfl
  rw [Scenario.timesSigned, hs, List.filter_eq_self.2 fun v m => decide_eq_true (all v m).2]
  obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt (quorum_facts hp).1)
  refine one _ (p.session.sid D.C) (List.mem_map.2 ⟨⟨_, p.Q, mu⟩, List.mem_filter.2 ⟨List.mem_map.2 ⟨_, (hv _).2 ⟨i, hi, rfl⟩, rfl⟩,
    List.all_eq_true.2 fun j hj => Bool.or_eq_true_iff.2 (.inr (List.any_eq_true.2 ⟨_, (hv _).2 ⟨j, hj, rfl⟩, by simp⟩))⟩, rfl⟩) fun b m => ?_
  obtain ⟨r, mr, rfl⟩ := List.mem_map.1 m
  obtain ⟨v, m', rfl⟩ := List.mem_map.1 (List.mem_filter.1 mr).1
  rw [(all v m').1]

end Faest.Rep3.E2E.Sanity
