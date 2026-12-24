import MoulinMajority.Sealed.OnBytes.Witness.RunSteps
import MoulinMajority.Sealed.Witness.Rounds
/-! # The batch and its load at one process -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types holding Need Mac Memory Out In Batch Phase hear send asked proceed share Shares)
open MoulinMajority.ByteMove.Run (Tri Sit commonOf privateOf zeros handOf listOf Has ownOf outOf Early' Late')
open MoulinMajority.ByteMove.Run.Sign (wf Wv)
open MoulinMajority.Witness (tb servedW servedLog EveryL)
open MoulinMajority.Sealed.Seen (eval_mem eval_mapM eval_send eval_asked served_same)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Linking (Follows Shaped passAt)
variable {N : Setting Tri Unit} {key : KeyInfo} {g : (z : Oracle Tri) → Oracle.Ans Tri z} {h : Oracles} {T : Table Tri} {j : Sit} {l : Shares Tri}
  {a : Proc Tri} {n : ℕ} {β : Type} {B : ℕ → Sit → Message Tri} {ar : List (Request (types Tri Unit))}

variable (N g j l) in
/-- The process reads the bytes and takes the input. -/
def fed (ar : List (Request (types Tri Unit))) (a : Proc Tri) (y : Feed) : Option (Word Tri × Proc Tri) :=
  eval (asks g j) (a.take j N.form l ar (eval (asks g j) (a.reads j N.form l y)))
structure Stand (key : KeyInfo) (n : ℕ) (a : Proc Tri) : Prop where (task : a.t = tb key) (live : a.live = true) (rid : a.rid = 0) (len : a.past.length + 1 = n)
def Bare (past : List (Broadcast Tri)) : Prop := ∀ r ∈ past, r.request.1 = [] ∧ r.word = 0
/-- The steps before the commit point fit the fields of their rounds. -/
def Fitting (key : KeyInfo) (j : Sit) (p : PreCommit Tri (PrepResult Tri)) (past : List (Broadcast Tri)) : Prop := ∃ live,
  Follows (fun past _ m => Linking.Shaped (tb key) j (fun _ => True) ((tb key).rounds.getD past.length []) m) (fun _ => True) (fun _ _ => True) (fun _ _ => True) p past live
theorem follows_mono {O Q : Type} {R : Q → Type} {ok ok' call ans} {fin : List (Broadcast Tri) → β → Prop} (u : ∀ a b c, ok a b c → ok' a b c) :
    ∀ {p : PartySteps Tri O Q R β} {past live}, Follows ok call ans fin p past live → Follows ok' call ans (fun _ _ => True) p past live
  | .done _, _, _, _ | .fail, _, _, _ => trivial
  | .send .., _, _, v => ⟨u _ _ _ v.1, fun r l => follows_mono u (v.2 r l)⟩
  | .ask .., _, _, v => ⟨v.1, fun y c => follows_mono u (v.2 y c)⟩
variable (key T B j) in
def Early (p : ℕ → Sit → PreCommit Tri (PrepResult Tri)) (n : ℕ) (m : Memory Tri) : Prop := ∃ x s k, m = { batch := some x } ∧ x.party = j ∧
  x.transcript.task = tb key ∧ x.transcript.past.length = n ∧ Bare x.transcript.past ∧ ByteMove.Run.Has (tb key) T 0 B n j x.own ∧ (n = 1 → x.own.dither = 0) ∧ p n j = .send s k ∧
  x.wait = some k ∧ x.log.head? = some (s, B n j) ∧ Fitting key j (.send s k) x.transcript.past
variable (key B j) in
def Late (own : Sit → OutputShares) (q : ℕ → Sit → PostCommit Tri (Option ReadyBatch)) (n : ℕ) (m : Memory Tri) : Prop := ∃ x₀ x s k, m.batch = some x₀ ∧
  m.phases 0 = some x ∧ m.phases 1 = none ∧ x.party = j ∧ x.own = own j ∧ x.transcript.task = tb key ∧ x.transcript.past.length = 17 + n ∧
  (∀ r ∈ x.transcript.past, r.request.1 = []) ∧ x.result = none ∧ q n j = .send s k ∧ x.wait = some k ∧ x.log.head? = some (s, B (17 + n) j) ∧
  s.spread = decide (n = 0) ∧ (∃ P, EveryL P MoulinMajority.Witness.Served (.send s k)) ∧ (n = 0 → ∀ r v s' k', (servedLog h (k r v)).2 = .send s' k' → s'.spread = false)
variable (key j) in
def Ready (own : Sit → OutputShares) (p : ReadyBatch) (m : Memory Tri) : Prop := ∃ x₀ x, m.batch = some x₀ ∧ m.phases 0 = some x ∧ m.phases 1 = none ∧
  x.own = own j ∧ x.transcript.task = tb key ∧ x.result = some (some p)
theorem take_reply {w} {r handed tags sum list own} (lv : a.live = true) (wt : a.waits = true) :
    eval w (a.take j N.form l ar (.reply r handed tags sum list own)) = eval w (a.reply j N.form l r handed tags sum list own) := by
  unfold Proc.take; rw [if_neg (by simp [lv])]; exact congrArg _ (if_pos wt)
theorem fed_reply {y r handed tags sum list own} (e : eval (asks g j) (a.reads j N.form l y) = .reply r handed tags sum list own) (lv : a.live = true)
    (wt : a.waits = true) : fed N g j l ar a y = eval (asks g j) (a.reply j N.form l r handed tags sum list own) := by rw [fed, e, take_reply lv wt]
theorem depth_of (s : Stand key n a) {x} (e : a.memory.batch = some x) : a.depth = n := by simp [Proc.depth, e, s.len]
attribute [local irreducible] Task.plan
/-- The first reply. -/
theorem first_step (Q : Quiet g h T) (R : Reads N key) (home : key.committee = 0) (adm : Admits j l (tb key)) {p : ℕ → Sit → PreCommit Tri (PrepResult Tri)}
    (p0 : p 0 j = (tb key).plan.party (tb key) j)
    (step : ∀ n < 17, ∃ m k, p n j = .send m k ∧ (∀ o, ByteMove.Run.Has (tb key) T 0 B n j o → m.body o = B n j) ∧
      ∀ r, ByteMove.Run.Fits (tb key) (rd key n) (B n) r → k r r.list = p (n + 1) j) (s parts) :
    ∃ u v z a', fed N g j l ar { t := tb key, source := s, nonce := 0, parts := parts } (.reply (replyBytes key (B 0) 0 j)) = some (.deal z u v, a') ∧ z = B 1 j ∧
      Stand key 1 a' ∧ Early key T j B p 1 a'.memory := by
  set a₀ : Proc Tri := { t := tb key, source := s, nonce := 0, parts := parts }
  obtain ⟨row, e, -⟩ := reads_cut (N := N) (j := j) (l := l) (a := a₀) (n := 0) Q rfl rfl (by simp [ready, a₀]) _ (R.frame 0 (B 0) j (by decide))
  obtain ⟨m₀, k₀, e₀, -, nx⟩ := step 0 (by decide)
  obtain ⟨m₁, k₁, e₁, b₁, -⟩ := step 1 (by decide)
  have sh := follows_mono (fun _ _ _ u => u.2.1) (Linking.shapes Tri (tb key) j (Witness.trio_ok 1) (Witness.tb_ok key home) (mem_union_left _ (mem_univ j))).1
  obtain ⟨K₀, eK, bl⟩ : ∃ K₀, (tb key).plan.party (tb key) j = .send {} K₀ ∧ ∀ r v, K₀ r v = K₀ {} 0 := ⟨_, rfl, fun _ _ => rfl⟩
  rw [eK] at p0 sh
  cases p0.symm.trans e₀
  have one : k₀ {} 0 = .send m₁ k₁ := by
    rw [← bl, nx (ByteMove.Run.heard (tb key) (rd key 0) (B 0) ν [] none) ⟨rfl, rfl, rfl, rfl, rfl⟩, e₁]
  obtain ⟨c₁, c₂⟩ := Seen.eval_start (needed N g j 0 0 (faceOf {} 0)) (l := l) adm (T := T) (fun i => ⟨Q.streams .., Q.streams ..⟩) eK one
  obtain ⟨tags, ei, -⟩ := inner_eq (N := N) (j := j) (l := l) (a := { a₀ with rid := 0, first := 0, th := 0 }) Q 0 0 0 0 (.inl (.other (.task (tb key))))
  have has : ByteMove.Run.Has (tb key) T 0 B 1 j (Seen.dealt (tb key) T j m₁ k₁).own := ⟨fun _ => rfl, fun u => absurd u (by decide)⟩
  unfold fed
  rw [replyBytes, e 0 rfl (R.first (B 0) j).1 (R.first (B 0) j).2]
  unfold Proc.take
  rw [if_neg (by simp [a₀])]
  dsimp only
  rw [if_pos (show a₀.depth = 0 from rfl), Proc.begin, eval_bind, ev_want, asks_hash Q, if_neg (fun u => u.elim (· rfl) (· rfl)), eval_bind, ev_want, asks_hash Q,
    eval_bind, ev_want, asks_hash Q]
  dsimp only
  rw [eval_bind]
  erw [ei]
  simp only [eval_bind, eval_pure]
  erw [c₁, c₂]
  refine ⟨_, _, _, _, rfl, b₁ _ has, ⟨rfl, rfl, rfl, rfl⟩, _, m₁, k₁, rfl, rfl, rfl, rfl, fun r u => by cases List.mem_singleton.1 u; exact ⟨rfl, rfl⟩, has, fun _ => rfl, e₁, rfl,
    congrArg (fun y => some (m₁, y)) (b₁ _ has), _, one ▸ sh.2 {} 0⟩
/-- The inner step on a reply before the commit point. -/
theorem early_inner (Q : Quiet g h T) (R : Reads N key) {p} {m : Memory Tri} (E : Early key T j B p n m) (h1 : 1 ≤ n) (h17 : n < 17) {rid old} {r : Broadcast Tri}
    (fits : ByteMove.Run.Fits (tb key) (rd key n) (B n) r) (rq : r.request.1 = [])
    (step : ∀ s k, p n j = .send s k → s.spread = false ∧ (s.lists → listOf (tb key) (rd key n) (B n) j = (B n j).entry j) ∧ k r r.list = p (n + 1) j) :
    ∃ x : Batch Tri, x.party = j ∧ x.transcript.task = tb key ∧ x.transcript.past.length = n + 1 ∧ Bare x.transcript.past ∧ x.own = ownOf (tb key) T 0 B j ∧
      Fitting key j (p (n + 1) j) x.transcript.past ∧ m.phases = (fun _ => none) ∧
      eval (needed N g j rid old (faceOf m 0)) (Sessions.step (V := Unit) N.form.level j l 0 m 0 (.inr (.reply r (handOf (tb key) (rd key n) (B n) j) 0))) =
        eval (needed N g j rid old (faceOf m 0)) (match p (n + 1) j with
          | .done κ => Sessions.commit j l m x κ
          | y => (fun z => (z.1, { m with batch := some z.2 })) <$> send (tb key) false x y) := by
  obtain ⟨x, s, k, rfl, hi, ht, len, bare, has, d1, e, hw, hl, lv, fol⟩ := E
  obtain ⟨sp, ls, nx⟩ := step s k e
  have fc : faceOf { batch := some x } 0 = ⟨tb key, x.transcript.past, s.step, s.echo, s.lists, s.spread⟩ := by simp only [faceOf, faceAt, hl, ht, if_true]
  have hd := heard (N := N) (j := j) Q (t := x.transcript.task) (late := false) (r := r) (handed := handOf (tb key) (rd key n) (B n) j) (rid := rid) (old := old)
    (f := faceOf { batch := some x } 0) hw hl r.list (by rw [sp]; rfl) (fun u => by rw [hi, fits.2.1]; exact ls u) fun i u => by
      have sh := fol.1
      dsimp only at sh
      rw [len] at sh
      have := R.said (faceOf { batch := some x } 0) n (B n) i j (by rw [fc]) (by rw [fc]; exact len) (by rw [fc]; exact fun r u => (bare r u).1) h1 (by omega)
        (by by_contra c; unfold Linking.Shaped at sh; rw [show ((tb key).rounds.getD n []).find? Linking.Field.Tags = none from Option.not_isSome_iff_eq_none.1 c] at sh
            rw [show s.echo = ∅ from sh] at u; simp at u) (hi ▸ ne_of_mem_erase u)
      rwa [if_neg (by omega), ← fits.2.1] at this
  refine ⟨⟨x.party, ⟨tb key, r :: x.transcript.past⟩, ownOf (tb key) T 0 B j, x.log, none, x.result⟩, hi, rfl, congrArg (· + 1) len,
    fun y u => (List.mem_cons.1 u).elim (fun v => v ▸ ⟨rq, fits.2.2.2.2⟩) (bare y), rfl, ⟨_, nx ▸ fol.2 r r.list⟩, rfl, ?_⟩
  have ow : (⟨x.own.streams, (tb key).receives n x.own.received (handOf (tb key) (rd key n) (B n) j),
      if n = 1 ∧ j ∈ (tb key).rounders ∧ (tb key).attempts ≠ 0 then nth ((0 : Sessions.Coins Tri) j) else x.own.dither⟩ : PartyState Tri) = ownOf (tb key) T 0 B j := by
    rw [Task.hands_plain rfl]
    by_cases u : n = 1
    · subst u
      rw [if_pos rfl, has.1 le_rfl, d1 rfl]
      refine congrArg (PartyState.mk _ _) ?_
      split_ifs
      · funext k; simp [nth]
      · rfl
    · rw [if_neg u, if_neg fun v => u v.1, ← has.2 (by omega)]
  simp only [Sessions.step, rq, ne_eq, not_true, if_false, if_true]
  rw [Sessions.replyBefore, eval_bind, hd, nx, ht, len, ow]
  cases p (n + 1) j <;> rfl
theorem covers (R : Reads N key) {f : Face Tri} {b : Sit → Message Tri} (ht : f.task = tb key) (len : f.past.length = n) (bare : ∀ r ∈ f.past, r.request.1 = []) (h1 : 1 ≤ n)
    (h19 : n < 19) (tg : j ∈ f.echo → ((rd key n).find? Linking.Field.Tags).isSome ∧ ∀ i ≠ j,
      (b j).entry i = if n = 17 then handOf (tb key) (rd key n) b i false j else listOf (tb key) (rd key n) b j) : Covers N j f (b j) := fun u i ne => by
  rw [(tg u).2 i ne]; exact R.said f n b j i ht len bare h1 h19 (tg u).1 ne.symm
theorem Early.facts {p} (E : Early key T j B p n a.memory) : a.waits = true ∧ ¬ ready a.memory ∧ lastEntry j a.memory = (B n j).entry j ∧ ∃ x, a.memory.batch = some x := by
  obtain ⟨x, s, k, e, -, -, -, -, -, -, -, hw, hl, -⟩ := E
  exact ⟨by simp [Proc.waits, e, hw], by simp [ready, e], by simp [lastEntry, e, hl], x, by rw [e]⟩
theorem load_shape (h : Oracles) (key : KeyInfo) (j : Sit) (told) : ∃ s k, (some <$> openMaskedKey (tb key) j key 0 told : PostCommit Tri _) = .send s k ∧ s.spread = true ∧
    ∀ r v s' k', (servedLog h (k r v)).2 = .send s' k' → s'.spread = false := by
  refine ⟨_, _, rfl, rfl, fun r v s' k' u => ?_⟩
  change (servedLog h (PartySteps.bind (PartySteps.bind (PartySteps.bind (fitted (tb key).parties (tb key).f v) _) _) _)).2 = _ at u
  rcases c : fit Tri.point (tb key).parties (tb key).f v with _ | y <;> rw [fitted, c] at u
  · cases u
  · cases u; rfl
section
variable (Q : Quiet g h T) (R : Reads N key) (home : key.committee = 0) {p : ℕ → Sit → PreCommit Tri (PrepResult Tri)}
  (step : ∀ n < 17, ∃ m k, p n j = .send m k ∧ m.spread = false ∧ (∀ o, ByteMove.Run.Has (tb key) T 0 B n j o → m.body o = B n j) ∧
    (m.lists → listOf (tb key) (rd key n) (B n) j = (B n j).entry j) ∧ ∀ r, ByteMove.Run.Fits (tb key) (rd key n) (B n) r → k r r.list = p (n + 1) j)
include Q R home step
theorem early_step (S : Stand key n a) (E : Early key T j B p n a.memory) (h1 : 1 ≤ n) (h16 : n < 16)
    (tell : ∀ s k, p (n + 1) j = .send s k → j ∈ s.echo → ∀ i, (B (n + 1) j).entry i = listOf (tb key) (rd key (n + 1)) (B (n + 1)) j)
    (sd : n = 2 → ∀ c : Fin 64, ((B 3 j).seeds c).isSome ↔ c.val < 4) :
    ∃ z a', fed N g j l ar a (.reply (replyBytes key (B n) n j)) = some (.sealed z, a') ∧ Holds key j n (B (n + 1) j) z ∧ Stand key (n + 1) a' ∧ Early key T j B p (n + 1) a'.memory := by
  obtain ⟨wt, nr, le, x₀, hb⟩ := E.facts
  obtain ⟨r, c, row, own, fits, rq, e⟩ := reads_reply (l := l) Q R S.task (depth_of S hb) nr h1 (by omega) le
  obtain ⟨x, hi, ht, len, bare, ow, fol, ph, ev⟩ := early_inner (l := l) Q R E h1 (by omega) (rid := a.rid) (old := a.th) fits rq fun s k u => by
    obtain ⟨_, _, u', sp, -, ls, nx⟩ := step n (by omega); cases u.symm.trans u'; exact ⟨sp, ls, nx r fits⟩
  obtain ⟨s, k, e', -, bd, -⟩ := step (n + 1) (by omega)
  rw [e'] at ev fol
  dsimp only at ev
  rw [eval_map, eval_send] at ev
  have has : ByteMove.Run.Has (tb key) T 0 B (n + 1) j x.own := ⟨fun _ => by rw [ow], fun _ => ow⟩
  have fc : ∀ lg, faceOf ⟨some { x with wait := some k, log := (s, lg) :: x.log }, a.memory.phases⟩ 0 = ⟨tb key, x.transcript.past, s.step, s.echo, s.lists, s.spread⟩ := fun _ => by
    simp only [faceOf, faceAt, ph, ht, if_true, List.head?_cons]
  obtain ⟨w, ew, hw⟩ := (reply_eq Q home S.task (depth_of S hb) S.len S.live (c := c) (row := row) (own := own) rq ev).1 (B (n + 1) j) (congrArg _ (bd _ has)) (by omega)
    (fc _ ▸ covers R rfl len (fun r u => (bare r u).1) (by omega) (by omega) fun u => ⟨by
      obtain ⟨_, sh, -⟩ := fol
      rw [len] at sh
      by_contra c
      unfold Linking.Shaped at sh
      rw [show ((tb key).rounds.getD (n + 1) []).find? Linking.Field.Tags = none from Option.not_isSome_iff_eq_none.1 c] at sh
      rw [show s.echo = ∅ from sh] at u; simp at u, fun i _ => by rw [if_neg (by omega)]; exact tell s k e' u i⟩) fun u => by subst u; exact sd rfl
  refine ⟨w, _, (fed_reply e S.live wt).trans ew, hw, ⟨S.task, S.live, S.rid, congrArg (· + 1) S.len⟩,
    { x with wait := some k, log := (s, s.body x.own) :: x.log }, s, k, ?_, hi, ht, len, bare, has, fun u => by omega, e', rfl,
    congrArg (fun y => some (s, y)) (bd _ has), fol⟩
  show Memory.mk _ _ = _; rw [ph]
theorem commit_step (S : Stand key 16 a) (E : Early key T j B p 16 a.memory) {κ : Sit → PrepResult Tri} (done : p 17 j = .done (κ j)) {own q v}
    (sh : share l (tb key) j = some v) (ow' : own j = update (outOf (tb key) T 0 B κ j) .key v)
    (q0 : (servedLog h (some <$> openMaskedKey (tb key) j key 0 (κ j).revealed)).2 = q 0 j) (bd : ∀ s k, q 0 j = .send s k → s.body (own j) = B 17 j)
    (tell : ∀ i ≠ j, (B 17 j).entry i = handOf (tb key) (rd key 17) (B 17) i false j) :
    ∃ z a', fed N g j l ar a (.reply (replyBytes key (B 16) 16 j)) = some (.sealed z, a') ∧ Holds key j 16 (B 17 j) z ∧ Stand key 17 a' ∧ Late (h := h) key j B own q 0 a'.memory := by
  obtain ⟨wt, nr, le, x₀, hb⟩ := E.facts
  obtain ⟨r, c, row, own', fits, rq, e⟩ := reads_reply (l := l) Q R S.task (depth_of S hb) nr (by decide) (by decide) le
  obtain ⟨x, hi, ht, len, bare, ow, -, ph, ev⟩ := early_inner (l := l) Q R E (by decide) (by decide) (rid := a.rid) (old := a.th) fits rq fun s k u => by
    obtain ⟨_, _, u', sp, -, ls, nx⟩ := step 16 (by omega); cases u.symm.trans u'; exact ⟨sp, ls, nx r fits⟩
  rw [done] at ev
  obtain ⟨s, k, es, sp, nx⟩ := load_shape h key j (κ j).revealed
  have ev0 : EveryL _ MoulinMajority.Witness.Served (PartySteps.send s k) := es ▸ Witness.EveryL.map _ (Witness.everyL_loading (tb key) j key 0 (κ j).revealed)
  rw [es] at q0
  have wd : (x.transcript.reply 4).word = 0 := by
    unfold Transcript.reply
    rw [List.getD_eq_getElem?_getD]
    rcases u : x.transcript.past.reverse[4 - 1]? with _ | y
    · rfl
    · exact (bare y (List.mem_reverse.1 (List.mem_of_getElem? u))).2
  obtain ⟨_, ⟨_, past⟩, _, lg, wt', res⟩ := x
  dsimp only at hi ht ow len bare wd
  subst ht ow
  obtain rfl := hi.symm
  simp only [Sessions.commit, Transcript.after_plain (d := ⟨tb key, past⟩) rfl, eval_bind, proceed_eq Q, eval_pure, wd, sh, Option.getD_some] at ev
  erw [es] at ev
  rw [show (servedW h (PartySteps.send s k)).2 = .send s k from rfl, eval_send] at ev
  obtain ⟨w, ew, hw⟩ := (reply_eq Q home S.task (depth_of S hb) S.len S.live (c := c) (row := row) (own := own') rq ev).1 (B 17 j)
    (congrArg _ (Eq.trans (congrArg s.body ow'.symm) (bd s k q0.symm))) (by decide)
    (covers (n := 17) R (by simp [faceOf, faceAt]) (by simpa [faceOf, faceAt] using len) (by simpa [faceOf, faceAt] using fun r u => (bare r u).1) (by decide) (by decide)
      fun _ => ⟨rfl, tell⟩) nofun
  refine ⟨w, _, (fed_reply e S.live wt).trans ew, hw, ⟨S.task, S.live, S.rid, congrArg (· + 1) S.len⟩, _,
    ⟨j, ⟨tb key, past⟩, update (outOf (tb key) T 0 B κ j) .key v, [(s, s.body (update (outOf (tb key) T 0 B κ j) .key v))], some k, none⟩, s, k, rfl, update_self (β := fun _ => Option (Phase Tri)) 0 _ a.memory.phases, by simp [ph], rfl, ow'.symm, rfl, len,
    fun r u => (bare r u).1, rfl, q0.symm, rfl, congrArg (fun y => some (s, y)) (Eq.trans (congrArg s.body ow'.symm) (bd s k q0.symm)), sp, ⟨_, ev0⟩, fun _ => nx⟩
end
/-- A reply in the load. -/
theorem late_step (Q : Quiet g h T) (R : Reads N key) (home : key.committee = 0) {own q} (h2 : n < 2) (S : Stand key (17 + n) a) (E : Late (h := h) key j B own q n a.memory)
    (step : ∀ s k, q n j = .send s k → let got := if s.spread then handOf (tb key) (rd key (17 + n)) (B (17 + n)) j false else listOf (tb key) (rd key (17 + n)) (B (17 + n))
      (s.lists → got j = (B (17 + n) j).entry j) ∧ ∀ r, ByteMove.Run.Fits (tb key) (rd key (17 + n)) (B (17 + n)) r → (servedLog h (k r got)).2 = q (n + 1) j) :
    (∀ s k, n = 0 → q 1 j = .send s k → s.body (own j) = B 18 j → (∀ i, (B 18 j).entry i = listOf (tb key) (rd key 18) (B 18) j) →
      ∃ z a', fed N g j l ar a (.reply (replyBytes key (B 17) 17 j)) = some (.sealed z, a') ∧ Holds key j 17 (B 18 j) z ∧
      Stand key 18 a' ∧ Late (h := h) key j B own q 1 a'.memory) ∧
    ∀ p, q (n + 1) j = .done (some p) → ∃ a', fed N g j l ar a (.reply (replyBytes key (B (17 + n)) (17 + n) j)) = some (.nothing, a') ∧
      Stand key (17 + n + 1) a' ∧ Ready key j own p a'.memory := by
  obtain ⟨x₀, x, s, k, hb, hp, h1, hi, ow, ht, len, bare, res, e, hw, hl, sp, ⟨P, ev0⟩, nx0⟩ := E
  obtain ⟨ls, nx⟩ := step s k e
  have wt : a.waits = true := by simp [Proc.waits, hp, hw]
  obtain ⟨r, c, row, own', fits, rq, er⟩ := reads_reply (l := l) (j := j) (b := B (17 + n)) Q R S.task (depth_of S hb) (by simp [ready, hp, res]) (by omega) (by omega)
    (by simp [lastEntry, hp, hl])
  set got := if s.spread then handOf (tb key) (rd key (17 + n)) (B (17 + n)) j false else listOf (tb key) (rd key (17 + n)) (B (17 + n)) with hg
  have fc : faceOf a.memory 0 = ⟨tb key, x.transcript.past, s.step, s.echo, s.lists, s.spread⟩ := by simp only [faceOf, faceAt, hp, hl, ht]
  have hd := heard (N := N) (j := j) Q (t := x₀.transcript.task) (late := true) (r := r) (handed := handOf (tb key) (rd key (17 + n)) (B (17 + n)) j) (rid := a.rid)
    (old := a.th) (f := faceOf a.memory 0) hw hl got (by rw [hg, fits.2.1]) (fun u => by rw [hi]; exact ls u) fun i u => by
      have := R.said (faceOf a.memory 0) (17 + n) (B (17 + n)) i j (by rw [fc]) (by rw [fc]; exact len) (by rw [fc]; exact bare) (by omega) (by omega)
        (by interval_cases n <;> rfl) (hi ▸ ne_of_mem_erase u)
      rw [hg, sp]
      interval_cases n <;> exact this
  have ev : eval (needed N g j a.rid a.th (faceOf a.memory 0)) (Sessions.step (V := Unit) N.form.level j l 0 a.memory 0
      (.inr (.reply r (handOf (tb key) (rd key (17 + n)) (B (17 + n)) j) 0))) = (fun y => (y.1, { a.memory with phases := update a.memory.phases 0 (some y.2) }))
      (Hop.eval (needed N g j a.rid a.th (faceOf a.memory 0))
        (send x₀.transcript.task true { x with transcript := ⟨x.transcript.task, r :: x.transcript.past⟩, wait := none } (q (n + 1) j))) := by
    simp only [Sessions.step, hb, hp, rq, ne_eq, not_true, if_false]
    rw [Sessions.replyAfter, eval_bind, hd]
    simp only [Sum.elim_inr, eval_bind, proceed_eq Q, eval_pure]
    rw [← served_same _ (ev0.2 r got), nx r fits, hb]
  refine ⟨fun s' k' z e' bd tell => ?_, fun p e' => ?_⟩
  · subst z
    rw [e', eval_send] at ev
    obtain ⟨w, ew, hw'⟩ := (reply_eq Q home S.task (depth_of S hb) S.len S.live (c := c) (row := row) (own := own') rq ev).1 (B 18 j)
      (congrArg _ ((congrArg s'.body ow).trans bd)) (by decide)
      (covers (n := 18) R (by simpa [faceOf, faceAt] using ht) (by simpa [faceOf, faceAt] using len) (by simpa [faceOf, faceAt, rq] using bare) (by decide) (by decide)
        fun _ => ⟨rfl, fun i _ => tell i⟩) nofun
    have e₁ := (nx r fits).trans e'
    have ev1 : EveryL P MoulinMajority.Witness.Served (PartySteps.send s' k') := by
      have : ∀ y : PostCommit Tri (Option ReadyBatch), EveryL P MoulinMajority.Witness.Served y → EveryL P MoulinMajority.Witness.Served (servedLog h y).2 := fun y u => by
        induction y with
        | ask x k ih => cases x <;> first | exact ih _ (u.2 _) | exact u.1.elim
        | _ => exact u
      exact e₁ ▸ this _ (ev0.2 r got)
    exact ⟨w, _, (fed_reply er S.live wt).trans ew, hw', ⟨S.task, S.live, S.rid, congrArg (· + 1) S.len⟩, x₀,
      { x with transcript := ⟨x.transcript.task, r :: x.transcript.past⟩, wait := some k', log := (s', s'.body x.own) :: x.log }, s', k', hb, update_self (β := fun _ => Option (Phase Tri)) 0 _ a.memory.phases, by simp [h1], hi, ow, ht,
      congrArg (· + 1) len, fun y u => (List.mem_cons.1 u).elim (fun v => by rw [v]; exact rq) (bare y), res, e', rfl, congrArg (fun y => some (s', y)) ((congrArg s'.body ow).trans bd),
      nx0 rfl r got s' k' e₁, ⟨P, ev1⟩, nofun⟩
  · rw [e'] at ev
    have ew := (reply_eq Q home S.task (depth_of S hb) S.len S.live (c := c) (row := row) (own := own') rq ev).2 rfl (by simp [ready, send])
    exact ⟨_, (fed_reply er S.live wt).trans ew, ⟨S.task, S.live, S.rid, congrArg (· + 1) S.len⟩, x₀,
      { x with transcript := ⟨x.transcript.task, r :: x.transcript.past⟩, wait := none, result := some (some p) }, hb, update_self (β := fun _ => Option (Phase Tri)) 0 _ a.memory.phases, by simp [h1], ow, ht, rfl⟩
end MoulinMajority.Sealed.OnBytes.Run
