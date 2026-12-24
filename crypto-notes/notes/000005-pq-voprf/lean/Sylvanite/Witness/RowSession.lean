import Sylvanite.Proof.Math.Numbers.Session
import Sylvanite.Proof.Math.Final.SimKid
import Sylvanite.Proof.Math.Final.AverageRom
import Sylvanite.Proof.Math.Live.EndTheorems
import Sylvanite.Proof.Math.Quantum.OmuAt
/-! The entry for sessions in the table of bounds makes one session private: what a server sees does not depend on the
inputs. The server calls the typed random oracles, without which no key validates; it sees neither outputs nor traces. The
honest server is one such server. -/
open ENNReal
namespace Sylvanite.Witness.Rows
open Privacy Numbers Suite
open _root_.Sylvanite.Comp hiding pure bind

/-- A server for one session. It offers a key with its proof and a tag, answers the request, and judges what it saw: the
number of attempts, the request, its own answer and the client's verdict. -/
structure Server (S : Suite) (σ τ α : Type) where
  offer : S.M (Option σ)
  key : σ → PubKey S.H × S.pk.Proof
  tag : σ → S.H.Tag
  answer : σ → S.Request → S.M τ
  reply : τ → S.Response
  judge : σ → ℕ × Option (S.Request × τ × Bool) → S.M α

variable {S : Suite} {σ τ α β : Type} (A : Server S σ τ α) (G : S.H.Seed → Option S.P.MatA)

/-- Each of the three steps makes at most `q` hash calls. -/
def Server.Hashes (q : ℕ) : Prop :=
  A.offer.QBound q ∧ (∀ k r, (A.answer k r).QBound q) ∧ ∀ k v, (A.judge k v).QBound q

/-- One session on the inputs `xs`, which may depend on the offer, with key validation `check`. -/
noncomputable def session (check : PubKey S.H → S.pk.Proof → S.M (Option S.ClientKey)) (xs : σ → S.Inputs) :
    S.M (Option α) :=
  A.offer >>= fun o => o.elim (pure none) fun k =>
    check (A.key k).1 (A.key k).2 >>= fun o => o.elim (some <$> A.judge k (0, none)) fun ck =>
      S.blindN ck (A.tag k) (xs k) >>= fun r => r.2.elim (some <$> A.judge k (r.1, none)) fun c =>
        A.answer k c.1 >>= fun a => S.finalize c.2 (A.reply a) >>= fun o =>
          some <$> A.judge k (r.1, some (c.1, a, o.isSome))

/-- The server's judgement after a session over the random oracle. -/
noncomputable def seen (xs : σ → S.Inputs) : PMF (Option α) :=
  ((session A S.checkKey xs).run S.rom S.noLogs).map Prod.fst

/-- A program of the server, with its hash calls made by the environment. -/
def hashes (c : S.M β) : Comp S.CQ S.CR β := c.subst fun q => ask (Q := S.CQ) (R := S.CR) (.hash q)

/-- The environment that runs this session. -/
def watch (xs : σ → S.Inputs) : Comp S.CQ S.CR (Option α) :=
  hashes A.offer >>= fun o => o.elim (pure none) fun k =>
    .query (.start (A.key k).1 (A.key k).2 (A.tag k) (xs k)) fun r =>
      r.2.elim (hashes (some <$> A.judge k (r.1, none))) fun q =>
        hashes (A.answer k q) >>= fun a => .query (.finish 0 (A.reply a)) fun o =>
          hashes (some <$> A.judge k (r.1, some (q, a, o.isSome)))

theorem sim_hashes (c : S.M β) (s) : (hashes c).sim (S.clientOracle G) s = (·, s) <$> c := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query q) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

theorem run_hashes (X Good) (c : S.M β) (s L) : (hashes c).run (S.idealOracle X Good G false) (s, L) =
    (c.run S.rom L).map fun o => (o.1, (s, o.2)) := by
  induction c generalizing L with
  | pure a => simp [hashes, PMF.pure_map]
  | query q k ih =>
    change ((S.rom q L).map _).bind _ = _
    rw [PMF.bind_map, run_query, PMF.map_bind]
    exact congrArg _ (funext fun o => ih o.1 o.2)
  | sample p k ih =>
    rw [run_sample, PMF.map_bind]
    exact congrArg _ (funext fun b => ih b L)

theorem watch_real (xs) : S.realClients G (watch A xs) =
    ((session A (S.checkKeyG G) xs).run S.rom S.noLogs).map Prod.fst := by
  have : Prod.fst <$> (watch A xs).sim (S.clientOracle G) [] = session A (S.checkKeyG G) xs := by
    simp only [watch, session, sim_bind, sim_hashes, map_bind, bind_map_left]
    refine congrArg _ (funext ?_)
    rintro (_ | k)
    · rfl
    change _ <$> (S.clientOracle G (.start ..) [] >>= _) = _
    simp only [clientOracle, Option.elim_some, map_bind, bind_assoc]
    refine congrArg _ (funext ?_)
    rintro (_ | ck)
    · simp [sim_hashes]
    simp only [bind_assoc, pure_bind, Option.elim_some]
    refine congrArg _ (funext ?_)
    rintro ⟨n, _ | ⟨q, st⟩⟩
    · simp [sim_hashes]
    simp only [Option.map_some, Option.elim_some, sim_bind, sim_hashes, map_bind, bind_map_left, List.nil_append]
    refine congrArg _ (funext fun a => ?_)
    change _ <$> (S.clientOracle G (.finish 0 (A.reply a)) [some st] >>= _) = _
    simp [clientOracle, sim_hashes]
  rw [← this, Comp.run_map, PMF.map_comp, realClients]; rfl

/-- The outputs of an accepted session, which nobody sees, change nothing for later hash calls. -/
theorem outputs_unseen {γ} (c : S.M Bool) (d : S.M γ) (J : Bool → S.M β) (L) :
    (((c >>= fun b => if b then some <$> d else pure none).run S.rom L).bind fun o =>
      ((J o.1.isSome).run S.rom o.2).map Prod.fst) = ((c >>= J).run S.rom L).map Prod.fst := by
  rw [← PMF.map_bind, ← run_bind _ _ fun o : Option γ => J o.isSome, rom_out, rom_out, bind_assoc]
  refine out_congr _ _ (fun b L => ?_) _
  cases b
  · rfl
  · simp only [↓reduceIte, bind_map_left, Option.isSome_some]; exact out_drop _ d (J true) L

theorem watch_ideal (X Good xs xs') : S.idealClients X Good G false (watch A xs) =
    S.idealClients X Good G false (watch A xs') := by
  simp only [idealClients, watch, run_bind, run_hashes, PMF.map_bind, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext ?_)
  rintro ⟨_ | k, L⟩
  · rfl
  simp only [Option.elim_some, run_query, idealOracle, simStart, PMF.map_bind, PMF.bind_map, PMF.bind_bind, Function.comp_def]
  refine congrArg _ (funext ?_)
  rintro ⟨_ | ck, L⟩
  · simp
  simp only [PMF.bind_bind]
  refine congrArg _ (funext ?_)
  rintro ⟨_ | h, L⟩
  · simp
  simp only [PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext ?_)
  rintro ⟨⟨n, _ | ⟨q, z⟩⟩, L'⟩
  · rfl
  simp only [Option.map_some, Option.elim_some, List.nil_append, run_bind _ (hashes _), run_hashes, PMF.map_bind, PMF.bind_map,
    Function.comp_def]
  refine congrArg _ (funext fun a => ?_)
  simp only [run_query, idealOracle, List.getElem?_cons_zero, PMF.map_bind, PMF.bind_map, Function.comp_def, run_hashes,
    PMF.map_comp]
  exact (outputs_unseen _ _ (fun b => some <$> A.judge k (n, some (q, a.1, b))) _).trans
    (outputs_unseen _ _ (fun b => some <$> A.judge k (n, some (q, a.1, b))) _).symm

theorem watch_cost {q} (h : A.Hashes q) (xs) {w : S.CQ → ℕ} {a b c : ℕ} (ha : ∀ x, w (.hash x) = a)
    (hb : ∀ pk π t x, w (.start pk π t x) = b) (hc : ∀ i r, w (.finish i r) = c) :
    (watch A xs).Cost w (3 * (a * q) + b + c) := by
  have lift {β} {d : S.M β} (hd : d.QBound q) : (hashes d).Cost w (a * q) :=
    Cost.subst (fun x => (Cost.ask (w := w) (.hash x)).mono (by simp [ha])) (hd.smul a)
  refine (lift h.1).bind' (m := b + (a * q + (c + a * q))) ?_ (by omega)
  rintro (_ | k)
  · exact .pure ..
  refine Cost.query' (n := a * q + (c + a * q)) ?_ (by rw [hb])
  rintro ⟨n, _ | r⟩
  · exact (lift ((h.2.2 ..).map _)).mono (by omega)
  · exact (lift (h.2.1 ..)).bind fun _ => Cost.query' (fun _ => lift ((h.2.2 ..).map _)) (by rw [hc])

/-- The server when seeds expand from the table `g`. -/
def Server.fix (g : S.H.Seed → S.H.RA) : Server S σ τ α :=
  { A with
    offer := A.offer.subst (fixA g)
    answer := fun k r => (A.answer k r).subst (fixA g)
    judge := fun k v => (A.judge k v).subst (fixA g) }

theorem session_fix (g xs) :
    (session A S.checkKey xs).subst (fixA g) = session (A.fix g) (S.checkKeyG (S.H.toA ∘ g)) xs := by
  simp only [session, subst_bind, Server.fix]
  refine congrArg _ (funext ?_)
  rintro (_ | k)
  · rfl
  simp only [Option.elim_some, subst_bind, checkKey_fixA']
  refine congrArg _ (funext ?_)
  rintro (_ | ck)
  · exact subst_map ..
  simp only [Option.elim_some, subst_bind, fixA_quiet g (quiet_blindN ..)]
  refine congrArg _ (funext ?_)
  rintro ⟨n, _ | c⟩
  · exact subst_map ..
  simp only [Option.elim_some, subst_bind, subst_map, fixA_quiet g (quiet_finalize ..)]

theorem Server.Hashes.fix {q} (h : A.Hashes q) (g) : (A.fix g).Hashes q := by
  have one (x : S.Q) : (fixA g x).QBound 1 := by
    by_cases e : ∀ s, x ≠ .inl (.expA s)
    · rw [(fixA_of e).1]; exact Cost.ask _
    · push Not at e; obtain ⟨s, rfl⟩ := e; exact .pure ..
  exact ⟨Cost.subst one h.1, fun _ _ => Cost.subst one (h.2.1 ..), fun _ _ => Cost.subst one (h.2.2 ..)⟩

/-- Under `Simulated`, a server that makes at most `q` hash calls in each step judges two choices of inputs alike. -/
theorem session_private {X Good b q T} (h : Simulated S X Good b) (hq : A.Hashes q) (hT : 3 * q + 2 ^ 39 ≤ T) (xs xs') :
    Close (2 * (1 / 2 ^ b + T / 2 ^ num(level) + 12 * T ^ 2 / 2 ^ num(digestBits))) (seen A xs) (seen A xs') := by
  have fixed (g : S.H.Seed → S.H.RA) := fun x => h (S.H.toA ∘ g) _ (watch (A.fix g) x) (3 * q) 1 1 T
    (by simpa using watch_cost _ (hq.fix A g) x (w := CQ.wH) (a := 1) (b := 0) (c := 0) (fun _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl)
    (by simpa using watch_cost _ (hq.fix A g) x (w := CQ.wS) (a := 0) (b := 1) (c := 0) (fun _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl)
    (by simpa using watch_cost _ (hq.fix A g) x (w := CQ.wF) (a := 0) (b := 0) (c := 1) (fun _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl)
    (by omega)
  have both (g : S.H.Seed → S.H.RA) := (fixed g xs).trans (watch_ideal (A.fix g) _ X Good xs xs' ▸ (fixed g xs').symm)
  simp only [watch_real, ← session_fix, Nat.cast_one, ← two_mul] at both
  intro E
  simp only [seen]
  rw [eager_expA (session A _ xs), eager_expA (session A _ xs')]
  simp only [pr_bind_ex]
  exact ⟨ex_le_add _ fun g _ => (both g E).1, ex_le_add _ fun g _ => (both g E).2⟩

theorem share {a e b : ℕ} (h : a * 2 ^ b ≤ 2 ^ e) : (a : ℝ≥0∞) / 2 ^ e ≤ 1 / 2 ^ b := by
  rw [ENNReal.div_le_iff (by simp) (by simp), one_div, mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast h

theorem split (b e a : ℕ) (h : 2 ^ e ≤ a * 2 ^ b) : (1 : ℝ≥0∞) / 2 ^ b ≤ a / 2 ^ e := by
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), one_div, mul_comm, ← div_eq_mul_inv,
    ENNReal.div_le_iff (by simp) (by simp)]
  exact_mod_cast h

/-- In every suite the two judgements are within `2 ^ -92` at up to `2 ^ 80` hash calls in each step. -/
theorem session_small (s : SuiteId) (A : Server s.suite σ τ α) (hq : A.Hashes (2 ^ 80)) (xs xs') :
    Close (1 / 2 ^ 92) (seen A xs) (seen A xs') := by
  refine (session_private A s.simulated hq (T := 2 ^ 82) (by norm_num) xs xs').mono ?_
  have a : (1 : ℝ≥0∞) / 2 ^ s.viewBits ≤ 1 / 2 ^ 94 := by
    exact_mod_cast share (a := 1) (e := s.viewBits) (b := 94) (by cases s <;> decide +kernel)
  have b := share (a := 2 ^ 82) (e := num(level)) (b := 95) (by decide +kernel)
  have c : (12 * ((2 ^ 82 : ℕ) : ℝ≥0∞) ^ 2) / 2 ^ num(digestBits) ≤ 1 / 2 ^ 95 := by
    exact_mod_cast share (a := 12 * (2 ^ 82) ^ 2) (e := num(digestBits)) (b := 95) (by decide +kernel)
  refine (mul_le_mul_right (add_le_add (add_le_add (a.trans (split 94 95 2 (by decide))) b) c) _).trans ?_
  rw [← ENNReal.add_div, ← ENNReal.add_div, ← mul_div_assoc]
  exact_mod_cast share (a := 8) (e := 95) (b := 92) (by decide +kernel)

/-! ### The honest server -/

/-- KeyGen and BlindEvaluate under the tag `t`. The judgement is whether a request came, was answered and the reply accepted. -/
noncomputable def honest (t : S.H.Tag) : Server S S.ServerKey (Option S.Response) Bool where
  offer := S.keyGen
  key sk := (sk.pk, sk.π)
  tag _ := t
  answer sk := S.evaluate sk t
  reply a := a.getD ⟨0, none⟩
  judge _ v := pure (v.2.any fun x => x.2.1.isSome && x.2.2)

theorem facts_keyGen {H : ∀ q, S.R q} {sk} (h : some sk ∈ (S.keyGen.eval H).support) : KeyFacts H sk := by
  replace h := mem_eval_retry h
  simp only [keyAttempt, eval_bind, eval_coin, eval_hash, PMF.pure_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨seed, -, h⟩ := h
  split at h
  · rename_i M hM
    simp only [eval_bind, eval_coin, PMF.mem_support_bind_iff] at h
    obtain ⟨c, -, h⟩ := h
    split_ifs at h with hc
    · simp only [eval_bind, eval_coin, eval_liftPk, PMF.mem_support_bind_iff] at h
      obtain ⟨m, -, _ | π, hπ, h⟩ := h
      · simp at h
      · simp at h
        subst h
        exact ⟨hM, hc.1, hc.2, rfl, ⟨_, hπ⟩, rfl⟩
    · simp at h
  · simp at h

theorem facts_blindN {H : ∀ q, S.R q} {ck tag inputs n req st}
    (hb : (n, some (req, st)) ∈ ((S.blindN ck tag inputs).eval H).support) : BlindFacts H ck tag inputs req st := by
  simp only [blindN, eval_bind, eval_hash, PMF.pure_bind] at hb
  split at hb
  · rename_i h hh
    have hx : (forFin fun i => S.H.toX <$> hash (.h1 ck.kid tag (inputs i))).eval H
        = PMF.pure fun i => S.H.toX (H (.inl (.h1 ck.kid tag (inputs i)))) :=
      eval_forFin fun i => by simp [PMF.pure_map]
    simp only [eval_bind, hx, PMF.pure_bind] at hb
    split_ifs at hb with h0
    · simp at hb
    rw [eval_liftCl] at hb
    have hb' := (PMF.mem_support_map_iff Prod.snd _ _).2 ⟨_, hb, rfl⟩
    rw [← eval_map, ← retry_eq_retryN] at hb'
    replace hb := mem_eval_retry hb'
    simp only [blindAttempt, eval_bind, eval_coin, PMF.mem_support_bind_iff] at hb
    obtain ⟨sel, -, _ | c, hc, hb⟩ := hb
    · simp at hb
    simp only [eval_bind, PMF.mem_support_bind_iff] at hb
    obtain ⟨_ | π, hπ, hb⟩ := hb
    · simp at hb
    split_ifs at hb with hs
    · simp at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨h, _, _, c, hh, fun i => ⟨rfl, not_exists.1 h0 i⟩, hc, rfl, hs, hπ, rfl⟩
    · simp at hb
  · simp at hb

/-- The honest session succeeds when KeyGen and Blind return and direct evaluation is defined. -/
theorem seen_honest (hN : S.P.NoWrap) {wMax βMax : ℕ} (hB : S.Bounded wMax βMax) (hcl : S.cl.Complete fun _ _ _ => True)
    (hpk : S.pk.Complete S.HonPk) (t xs) : seen (honest t) xs =
    ((S.keyGen >>= fun o => o.elim (pure none) fun sk => some <$>
      (S.blindN ⟨sk.kid, sk.full⟩ t (xs sk) >>= Seeding.verdict sk t (xs sk))).run S.rom S.noLogs).map Prod.fst := by
  rw [seen, rom_out, rom_out]
  refine Final.ro_eq_of_eval _ fun H _ => ?_
  simp only [session, honest, eval_bind]
  refine bind_congr_support _ ?_
  rintro (_ | sk) hk
  · rfl
  have kf := facts_keyGen hk
  simp only [Option.elim_some, eval_bind, eval_map, Seeding.eval_checkKey hpk kf, PMF.pure_bind, PMF.map_bind]
  refine bind_congr_support _ ?_
  rintro ⟨n, _ | ⟨req, st⟩⟩ hr
  · simp only [Seeding.verdict, eval_map, PMF.map_comp]
    exact (PMF.map_const _ (some false)).symm
  obtain ⟨v, h1, h2⟩ := finalize_evaluate hN hB hcl kf.K2 kf.mat (facts_blindN hr)
  have := congrArg (PMF.map fun o => some o.isSome) h1
  simp only [Seeding.verdict, eval_map, h2, PMF.pure_map, Option.isSome_some, Bool.true_and] at this ⊢
  rw [← this, Option.elim_some, eval_bind, eval_bind, PMF.map_bind]
  refine congrArg _ (funext ?_)
  rintro (_ | a)
  · simp [PMF.pure_map]
  · simp [Function.comp_def, ← PMF.bind_pure_comp]

theorem cost_keyGen {w : S.Q → ℕ} {a n : ℕ} (hA : ∀ s, w (.inl (.expA s)) ≤ a) (hK : ∀ pk π, w (.inl (.kid pk π)) ≤ a)
    (hp : ∀ pk M x m, (liftPk (S.pk.prove pk M x m)).Cost w n) : S.keyGen.Cost w (S.P.keyTries * (n + 2 * a)) := by
  refine cost_retry (.bind0 (.coin _ 0) fun s => .bind' (m := n + a) ((Cost.ask _).mono (hA s)) (fun r => ?_) (by omega)) _
  dsimp only
  split
  · refine .bind0 (.coin _ 0) fun c => ?_
    split_ifs
    · refine .bind0 (.coin _ 0) fun m => .bind (hp ..) fun π => ?_
      split
      exacts [.bind' ((Cost.ask _).mono (hK ..)) (fun _ => .pure _ 0) le_rfl, .pure _ _]
    · exact .pure _ _
  · exact .pure _ _

theorem qb_evaluate {cp cv} (hc : S.cl.Costs cp cv) (sk t req) : (S.evaluate sk t req).QBound (cv + 2) := by
  refine .bind' (m := cv + 1) (Cost.ask _) (fun r => ?_) (by omega)
  split
  · refine .bind (Watch.qb_cl (hc.verify ..)) fun b => ?_
    split
    · refine .map ?_ _
      unfold respond
      dsimp only
      split
      exacts [.pure _ _, .bind' (Cost.ask _) (fun _ => .pure _ 0) le_rfl]
    · exact .pure _ _
  · exact .pure _ _

theorem honest_fails {cp cv cpk cvk T₀ T : ℕ} {a f εt ε₁ εT} (hN : S.P.NoWrap) {wMax βMax : ℕ} (hB : S.Bounded wMax βMax)
    (hcl : S.cl.Complete fun _ _ _ => True) (hpk : S.pk.Complete S.HonPk) (hc : S.cl.Costs cp cv) (hk : S.pk.Costs cpk cvk)
    (ha : S.KeyRate T₀ a) (h₀ : S.P.keyTries * (cpk + 1) ≤ T₀) (hf : S.BlindFails T f) (ht : S.TagFails εt)
    (hs : S.H.Spread ε₁ εT)
    (hT : S.P.keyTries * (cpk + 2) + (1 + S.P.nMain + S.P.blindTries * cp + S.P.nMain * 3) ≤ T) (t : S.H.Tag) (xs) :
    Pr (seen (honest t) xs) (· ≠ some true) ≤ (1 - a) ^ S.P.keyTries +
      (f ^ S.P.blindTries + (1 + S.P.nMain + S.P.nMain * 2 : ℕ) * Seeding.stuckRate εt ε₁ εT T) := by
  classical
  have grow (q : S.Q) (L : S.Logs) : ∀ o ∈ (S.rom q L).support, o.2.1.length ≤ L.1.length + 1 := by
    rcases q with q | q <;> simp only [Suite.rom, sumH, PMF.mem_support_map_iff] <;> rintro _ ⟨o, ho, rfl⟩
    · rcases mem_support_ro _ ho with ⟨-, e⟩ | ⟨-, -, e⟩ <;> simp [e]
    · simp
  rw [seen_honest hN hB hcl hpk, Pr_map, run_bind, pr_bind_ex]
  refine le_trans ?_ (add_le_add (pr_keyGen_none hk ha h₀) le_rfl)
  rw [pr_eq_ex]
  refine ex_le_add _ ?_
  rintro ⟨_ | sk, L⟩ ho
  · exact le_add_right (by simp)
  have l1 := (cost_keyGen (w := fun _ => 1) (a := 1) (fun _ => le_rfl) (fun _ _ => le_rfl)
    fun _ _ _ _ => Watch.qb_pk (hk.prove ..)).run_measure (fun L : S.Logs => L.1.length) grow _ _ ho
  have l2 := (cost_keyGen_cl (S := S)).run_measure (h := S.rom) (fun L : S.Logs => L.2.1.length) (fun q L => by
    rcases q with q | q | q <;> simp only [Suite.rom, sumH, PMF.mem_support_map_iff]
    · rintro _ ⟨o, ho, rfl⟩; simp
    · rintro _ ⟨_, ⟨o, ho, rfl⟩, rfl⟩
      rcases mem_support_ro _ ho with ⟨-, e⟩ | ⟨-, -, e⟩ <;> simp [e, wCl]
    · rintro _ ⟨_, ⟨o, ho, rfl⟩, rfl⟩; simp) _ _ ho
  have l3 := (cost_keyGen (w := wPt) (a := 0) (n := 0) (fun _ => le_rfl) (fun _ _ => le_rfl) fun _ _ _ _ =>
    Cost.subst (fun q => Cost.ask (w := wPt) (.inr (.inr q))) (Cost.zero _)).run_measure (h := S.rom)
    (fun L : S.Logs => (L.1.map fun e => wPt (.inl e.1)).sum) (fun q L => by
      rcases q with q | q <;> simp only [Suite.rom, sumH, PMF.mem_support_map_iff] <;> rintro _ ⟨o, ho, rfl⟩
      · rcases mem_support_ro _ ho with ⟨-, e⟩ | ⟨-, -, e⟩ <;> simp [e, add_comm]
      · simp) _ _ ho
  have nb : ¬ Stuck sk.coins.k L.1 := by
    have z : ∀ e ∈ L.1, wPt (.inl e.1) = 0 := fun e he => by
      have := List.single_le_sum (l := L.1.map fun e => wPt (.inl e.1)) (by simp) _ (List.mem_map_of_mem he)
      simp only [List.map_nil, List.sum_nil] at l3; omega
    rintro (⟨_, _, _, a, -⟩ | ⟨_, _, _, _, a, -⟩) <;> cases z _ (Log.mem_of_get a)
  simp only [List.length_nil, mul_one] at l1 l2
  refine le_add_left ?_
  rw [Option.elim_some, run_map, Pr_map]
  refine (Pr_mono _ (F := fun o : Bool × S.Logs => (o.1 = false ∧ ¬ Stuck sk.coins.k o.2.1) ∨ Stuck sk.coins.k o.2.1)
    fun o _ h => (em _).elim .inr fun n => .inl ⟨by simpa using h, n⟩).trans ((Pr_or ..).trans (add_le_add ?_ ?_))
  · refine pr_blindN hc hf _ _ _ (fun r L hr o ho e => ?_) _ (by dsimp only; omega)
    rw [Seeding.verdict, run_map, PMF.mem_support_map_iff] at ho
    obtain ⟨v, hv, rfl⟩ := ho
    exact stuck_of_directAll hv (by simpa [hr] using e)
  · refine run_hazard (fun m (L : S.Logs) => L.1.length + m ≤ T) (fun L => Stuck sk.coins.k L.1)
      (fun q m L h _ o ho => .inr (by have := grow q L o ho; omega)) ?_
      ((Seeding.pt_blindN ..).bind fun _ => (Seeding.pt_directAll ..).map _)
      ((Seeding.qb_blindN hc ..).bind fun _ => (Seeding.qb_directAll ..).map _) L (by omega) nb
    intro q m L h hb
    rcases q with q | q <;> simp only [Suite.rom, sumH, Pr_map]
    · exact stuck_step ht hs (by omega) hb q
    · exact (pr_eq_zero fun _ _ => hb).le.trans zero_le

set_option maxRecDepth 8000 in
/-- In every suite the honest server keeps to the count of `session_small`, and for every tag and all inputs, except
with probability `2 ^ -78`, its key validates, Blind returns a request and the client accepts the reply. -/
theorem session_met (s : SuiteId) (t : s.suite.H.Tag) :
    (honest t).Hashes (2 ^ 80) ∧ ∀ xs, Pr (seen (honest t) xs) (· ≠ some true) ≤ 1 / 2 ^ 78 := by
  have hk := Nizk.KeyCfg.sys_costs s.keyOk s.C.hashes
  refine ⟨⟨(cost_keyGen (w := fun _ => 1) (a := 1) (fun _ => le_rfl) (fun _ _ => le_rfl)
    fun _ _ _ _ => Watch.qb_pk (hk.prove ..)).mono (by cases s <;> decide +kernel),
    fun _ _ => (qb_evaluate s.clOk.costs ..).mono (by cases s <;> decide +kernel), fun _ _ => .pure ..⟩, fun xs => ?_⟩
  refine (honest_fails (T := 2 ^ 43) s.noWrap s.bounded s.clOk.complete (Nizk.KeyCfg.sys_complete s.keyOk _) s.clOk.costs hk
    s.keyRate_le (by cases s <;> decide +kernel) (s.blind (by decide +kernel)).1 s.tagFails s.C.spread
    (by cases s <;> decide +kernel) t xs).trans ?_
  have a : (1 - ((s.keyRate : ℕ) : ℝ≥0∞) / 1000) ^ s.suite.P.keyTries ≤ 1 / 2 ^ 81 := by
    rw [one_sub_div (b := (1000 - s.keyRate)) (by cases s <;> rfl)]
    exact pow_le_inv_two_pow (by cases s <;> decide +kernel)
  have b : (((s.blindRate : ℕ) : ℝ≥0∞) / 1000) ^ s.suite.P.blindTries ≤ 1 / 2 ^ 79 :=
    pow_le_inv_two_pow (by cases s <;> decide +kernel)
  have c := le_self_add.trans (blind_closed s.seeded Nizk.KeyCfg.card_digest s.blindTries32 (εt := (2 ^ s.tagBits)⁻¹)
    (n := 1 + s.P.nMain + s.P.nMain * 2) (q := 0) (T := 2 ^ 43) (by cases s <;> decide +kernel) (by cases s <;> decide +kernel)
    (by cases s <;> decide +kernel))
  have d : ((0 + 128 : ℕ) : ℝ≥0∞) * (2 ^ s.tagBits)⁻¹ ≤ 1 / 2 ^ 81 :=
    (div_eq_mul_inv ..).ge.trans (share (by cases s <;> decide +kernel))
  have e : ((2 ^ 43 : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ num(digestBits - 6) ≤ 1 / 2 ^ 81 := by
    exact_mod_cast share (a := (2 ^ 43) ^ 2) (e := num(digestBits - 6)) (b := 81) (by decide +kernel)
  have f : (1 : ℝ≥0∞) / 2 ^ 234 ≤ 1 / 2 ^ 81 := by exact_mod_cast share (a := 1) (e := 234) (b := 81) (by decide +kernel)
  refine (add_le_add a (add_le_add (b.trans (split 79 81 4 (by decide))) (c.trans (add_le_add (add_le_add d e) f)))).trans ?_
  simp only [← ENNReal.add_div]
  exact_mod_cast share (a := 8) (e := 81) (b := 78) (by decide +kernel)

end Sylvanite.Witness.Rows
