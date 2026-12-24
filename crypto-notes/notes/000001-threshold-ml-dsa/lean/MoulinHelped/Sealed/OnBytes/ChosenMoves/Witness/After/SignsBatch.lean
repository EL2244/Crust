import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.RunAsks
/-! # The batch and its load at one process of the new committee -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.RunSix.Later
open MoulinHelped.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold MoulinMajority
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types holding Need Mac Memory Out In Batch Phase hear send asked proceed share Shares)
open MoulinHelped.ByteMove.Six (Tri Sit S1 tb commonOf privateOf zeros handOf listOf Has ownOf outOf Early' Late')
open MoulinHelped.Witness (servedW servedLog EveryL)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Linking (Follows Shaped passAt)
variable {N : Setting Tri Unit} {key : KeyInfo} {g : (z : Oracle Tri) → Oracle.Ans Tri z} {h : Oracles} {T : Table Tri} {j : Sit} {l : Shares Tri}
  {a : Proc Tri} {n : ℕ} {β : Type} {B : ℕ → Sit → Message Tri} {ar : List (Request (types Tri Unit))}

theorem asks_part (Q : Valued g h j T) (x y z) : asks g j (.hash (.part x y z)) = (0 : Dig) := Q.part _
theorem asks_view (Q : Valued g h j T) (x y z) : asks g j (.hash (.view x y z)) = (0 : Dig) := Q.view ..
theorem asks_rid (Q : Valued g h j T) (t x y) (u : y.length = 3) : asks g j (.hash (.rid t ⟨x, partsB, y⟩)) = two := Q.rid y u
theorem streams_at (Q : Valued g h j T) (f t old i) : needed N g j two old f (.stream t i true) = T j i ∧ needed N g j two old f (.stream t i false) = T i j := by
  obtain ⟨rk, e, a, b⟩ := Q.run 0 i
  exact ⟨(congrArg (fun k : Dig => g (.inr (.streams k j i))) e).trans a, (congrArg (fun k : Dig => g (.inr (.streams k i j))) e).trans b⟩
theorem asks_due (Q : Valued g h j T) (v s) : asks g j (.due v s 0) = true := by
  unfold asks Want.real
  rw [eval_map, eval_mapM]
  exact decide_eq_true ((total_zero _).symm.trans (congrArg total (List.map_congr_left fun i _ => (Q.mark 0 .view i j v).symm)))
theorem inner_eq (c old new k x) : let y := Hop.eval (needed N g j a.rid old (faceOf a.memory k)) (Sessions.step N.form.level j l c a.memory k x)
    ∃ tags, eval (asks g j) (a.inner j N.form l c old new k x) = ((y.1.1, tags), y.2) := by
  intro y
  unfold Proc.inner
  rw [eval_bind, eval_via]
  rw [show Hop.eval (fun z => Hop.eval (asks g j) (needs j N.form a.rid old (faceOf a.memory k) z)) (Sessions.step N.form.level j l c a.memory k x) = y from rfl]
  clear_value y
  dsimp only
  split
  · split_ifs with u
    · exact ⟨_, (eval_bind ..).trans rfl⟩
    · exact ⟨_, (eval_bind ..).trans rfl⟩
  · exact ⟨_, (eval_bind ..).trans rfl⟩
theorem asks_pad (Q : Valued g h j T) (hj : j ∈ S1) :
    eval g (padOf j S1 fun i => at' (.keyed ((fun _ => 0) i) (.pad two (Sessions.pairOf j i)))) = sgn j := by
  unfold padOf; rw [eval_map, eval_mapM]
  have o (s : Finset Sit) (f : Sit → Vals) : ((others s j).map f).sum = ∑ i ∈ s.erase j, f i := by rw [others, ← List.sum_toFinset _ (sort_nodup ..), sort_toFinset]
  have t (P R : Prop) [Decidable P] [Decidable R] : (if P then (if R then unit else 0) else -(if R then unit else 0)) =
      ((if P then 1 else -1) * (if R then 1 else 0) : ℤ) • unit := by split_ifs <;> simp
  have c : ∀ j ∈ S1, ∑ i ∈ S1.erase j, ((if j < i then 1 else -1) * (if (Sessions.pairOf j i).1.val = 3 ∧ 3 < (Sessions.pairOf j i).2.val then 1 else 0) : ℤ) =
      if j.val = 3 then 2 else -1 := by decide
  rw [o, sum_congr rfl fun i m => show _ = ((if j < i then 1 else -1) * (if (Sessions.pairOf j i).1.val = 3 ∧ 3 < (Sessions.pairOf j i).2.val then 1 else 0) : ℤ) • unit by
    rw [eval_map, ← t, ← nth_lane]
    exact congrArg (fun y : Lane => if j < i then nth y else -nth y) (Q.pad _ i (mem_of_mem_erase m) (ne_of_mem_erase m)), ← sum_smul, sgn]
  exact congrArg (· • unit) (Eq.trans (by congr!) (c j hj))
/-- The tests on an inner reply pass. -/
theorem heard (Q : Valued g h j T) (hj : j ∈ S1) {O P : Type} {R : P → Type} {t late} {x : MoulinHelped.Run Tri O O P R β} {r handed k s b rid old f} (hw : x.wait = some k)
    (hl : x.log.head? = some (s, b)) (e) (he : e = if s.spread then handed false else r.list) (own : s.lists → e x.party = b.entry x.party)
    (ok : ∀ i ∈ s.echo.erase x.party, i ∈ S1 ∧ Spelt (N.wire.said f i (e i))) :
    eval (needed N g j rid old f) (hear t late x r handed 0) = some (.inr (k r e)) := by
  unfold hear; rw [hw, hl]; dsimp only
  rw [eval_bind, eval_each, eval_pure, ← he, if_neg (fun u => u.2 (own u.1)), filter_eq_empty_iff.2 fun i m u => ?_]
  · rfl
  obtain ⟨hi, y, z, e', c, d⟩ := ok i m
  have : needed N g j rid old f (.check t i late x.transcript.past (e i) 0) = true := by
    show decide ((0 : Mac) = g (.inr (.keyed 0 (.echo i j old (N.wire.said f i (e i)))))) = true
    rw [e', Q.echo _ _ hi _ hj _ _ _ c d]; exact decide_eq_true rfl
  simp only [eval_call, Pi.zero_apply] at u
  rw [this] at u; cases u
theorem proceed_eq (Q : Valued g h j T) {rid old f t} (x : Phase Tri) (p) : eval (needed N g j rid old f) (proceed t x p) =
    eval (needed N g j rid old f) (send t true x (servedW h p).2) := by
  rw [proceed, eval_bind, eval_asked, show (fun z => needed N g j rid old f (.ora z)) = h from funext Q.ora]
theorem coins_zero (Q : Valued g h j T) (salt) : eval (asks g j) (a.coins j salt) = 0 := by
  unfold Proc.coins; split_ifs
  · rw [eval_bind, eval_map, eval_each]; funext i c; rw [eval_map]; exact Q.dither ..
  · rfl
structure Stand (key : KeyInfo) (n : ℕ) (a : Proc Tri) : Prop where (task : a.t = tb key) (live : a.live = true) (rid : a.rid = two) (len : a.past.length + 1 = n)
theorem reads_cut (Q : Valued g h j T) (ht : a.t = tb key) (hd : a.depth = n) (hr : ¬ ready a.memory) (c : Bytes) {x y} (hc : unframe c = (x, y)) : ∃ row,
    let z := eval (asks g j) (a.reads j N.form l (.reply (c ++ zeros (if n ≤ 1 then 0 else 48) ++ zeros 192)))
    (∀ u, n = 0 → N.wire.nonces (tb key) x = some u → y = [] → z = .first u ⟨0, x, row⟩) ∧
    ∀ r v, n ≠ 0 → N.wire.common (tb key) n a.rid 0 x = some r → N.wire.own (tb key) n j (lastEntry j a.memory) y = some v →
      z = .reply r v.1 v.2 (if n ≤ 1 then none else some 0) ⟨0, x, row⟩ (y ++ zeros (if n ≤ 1 then 0 else 48)) := by
  have s3 : (S1.sort (· ≤ ·)).length = 3 := by rw [length_sort]; rfl
  generalize hm : (if n ≤ 1 then 0 else 48) = m
  have ln : (c ++ zeros m ++ zeros 192).length = c.length + m + 192 := by simp only [zeros, List.length_append, List.length_replicate]
  have e1 : (c ++ zeros m ++ zeros 192).take c.length = c := by rw [List.append_assoc, List.take_left]
  have e2 : ((c ++ zeros m ++ zeros 192).drop c.length).take m = zeros m := by
    rw [List.append_assoc, List.drop_left, List.take_left' (show (zeros m).length = m from List.length_replicate ..)]
  have e3 : (c ++ zeros m ++ zeros 192).drop (c.length + m) = zeros 192 := List.drop_left' (by simp only [zeros, List.length_append, List.length_replicate])
  have e4 (i : ℕ) : ((List.range 3).map (block 64 (zeros 192))).getD i 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]; cases (List.range 3)[i]? <;> simp [block_zero]
  have e5 : (if m = 0 then none else some (0 : Mark)) = if n ≤ 1 then none else some 0 := by subst hm; split_ifs <;> simp_all
  refine ⟨(List.range 3).map (block 64 (zeros 192)), ?_⟩
  simp only [Proc.reads, if_neg hr, ht, hd, taggers_all, hm, s3, ln]
  rw [if_neg (by omega), show c.length + m + 192 - 64 * 3 - m = c.length by omega, e1, e2, e3, hc]
  simp only [e4, block_zero, e5, show N.form.wire = N.wire from rfl]
  refine ⟨fun u z a b => ?_, fun r v z a b => ?_⟩
  · rw [if_pos z, eval_pure, a, b]; rfl
  · rw [if_neg z]
    by_cases u : n = 2
    · rw [if_pos u, eval_bind, ev_want, show asks g j (.pub (.audit _ _)) = (0 : Stream) from Q.audit .., eval_pure, a, b]; rfl
    · rw [if_neg u, eval_bind, eval_pure, eval_pure, a, b]; rfl
/-- A later reply is read as the values of the messages b. -/
theorem reads_reply (Q : Valued g h j T) (hj : j ∈ S1) (R : Reads N key) (ht : a.t = tb key) (hd : a.depth = n) (hr : ¬ ready a.memory) (h1 : 1 ≤ n) (h19 : n < 19)
    {b : Sit → Message Tri} (he : lastEntry j a.memory = (b j).entry j) : ∃ r c row own, ByteMove.Six.Fits (tb key) (rd key n) b r ∧ r.request.1 = [] ∧
    eval (asks g j) (a.reads j N.form l (.reply (replyBytes key b n j))) =
      .reply r (handOf (tb key) (rd key n) b j) 0 (if n ≤ 1 then none else some 0) ⟨0, c, row⟩ own := by
  obtain ⟨row, -, e⟩ := reads_cut (N := N) (j := j) (l := l) Q ht hd hr _ (R.frame n b j hj h19)
  obtain ⟨r, er, fits, rq⟩ := R.common n b a.rid h1 h19
  exact ⟨r, _, row, _, fits, rq, e r (handOf (tb key) (rd key n) b j, 0) (by omega) er (by rw [he]; exact R.own n b j hj h1 h19)⟩
/-- A reply whose hash and sum pass reaches the inner step. -/
theorem reply_eq (Q : Valued g h j T) (hj : j ∈ S1) (ht : a.t = tb key) (hd : a.depth = n) (hp : a.past.length + 1 = n) (lv : a.live = true) {r : Broadcast Tri} {handed c row own}
    (rq : r.request.1 = []) {y : Out Tri × Memory Tri}
    (e : eval (needed N g j a.rid a.th (faceOf a.memory 0)) (Sessions.step (V := Unit) N.form.level j l 0 a.memory 0 (.inr (.reply r handed 0))) = y) :
    let a' := { a with th := 0, past := r :: a.past, memory := y.2 }
    let z := eval (asks g j) (a.reply j N.form l r handed 0 (if n ≤ 1 then none else some 0) ⟨0, c, row⟩ own)
    (∀ b, y.1.1 = .sent b → ∃ w, z = some (.sealed w, a')) ∧ (y.1.1 = .quiet → z = eval (asks g j) (a'.deposit j N.form)) := by
  intro a' z
  have h1 : 1 ≤ n := by omega
  obtain ⟨tags, ei⟩ := inner_eq (N := N) (g := g) (j := j) (l := l) (a := a) 0 a.th 0 0 (.inr (.reply r handed 0))
  rw [e] at ei
  have go : z = eval (asks g j) (match y.1.1 with
      | .sent b => do
        let last := j ∉ a'.t.holders ∧ commits a'.memory
        let z ← want (.close .view 0 (taggers a'.t a'.depth) last (a'.bytes j N.form b (← want (.seeds a'.source a'.first)) tags))
        pure (some (.sealed z, { a' with live := ¬ last }))
      | .complaint i => a'.drop (.complaint i)
      | _ => a'.deposit j N.form) := by
    simp only [z]
    unfold Proc.reply
    rw [eval_bind, ev_want, asks_part Q, if_neg (fun u => u rfl)]
    dsimp only
    by_cases u : n = 1
    · rw [if_pos (hd.trans u), if_pos u.le, eval_bind, eval_pure, if_neg (by simp [rq]), eval_bind, ev_want, asks_view Q, eval_bind, coins_zero Q, eval_bind, ei]
      obtain ⟨⟨w, _⟩, _⟩ := y; cases w <;> rfl
    · rw [if_neg (hd ▸ u), if_neg (by omega), eval_bind, Option.elim_some, ev_want, asks_due Q, if_neg (by simp [rq]), eval_bind, ev_want, asks_view Q, eval_bind,
        coins_zero Q, eval_bind, ei]
      obtain ⟨⟨w, _⟩, _⟩ := y; cases w <;> rfl
  refine ⟨fun b u => ?_, fun u => ?_⟩
  · have nl : ¬ (j ∉ a'.t.holders ∧ commits a'.memory = true) := fun u => u.1 (by rw [show a'.t = tb key from ht]; exact hj)
    rw [go, u]
    simp only [eval_bind, eval_pure, nl, not_false_eq_true, decide_true]
    exact ⟨_, congrArg (fun x => some (_, { a' with live := x })) lv.symm⟩
  · rw [go, u]
theorem depth_of (s : Stand key n a) {x} (e : a.memory.batch = some x) : a.depth = n := by simp [Proc.depth, e, s.len]
attribute [local irreducible] Task.plan
/-- The first reply. -/
theorem first_step (Q : Valued g h j T) (hj : j ∈ S1) (R : Reads N key) (adm : Admits j l (tb key)) {p : ℕ → Sit → PreCommit Tri (PrepResult Tri)}
    (p0 : p 0 j = (tb key).plan.party (tb key) j)
    (step : ∀ n < 17, ∃ m k, p n j = .send m k ∧ (∀ o, ByteMove.Six.Has (tb key) T 0 B n j o → m.body o = B n j) ∧
      ∀ r, ByteMove.Six.Fits (tb key) (rd key n) (B n) r → k r r.list = p (n + 1) j) (s) :
    ∃ u v z a', fed N g j l ar { t := tb key, source := s, nonce := 0, parts := partsB } (.reply (replyBytes key (B 0) 0 j)) = some (.deal z u v, a') ∧ z = B 1 j ∧
      Stand key 1 a' ∧ Early key T j B p 1 a'.memory := by
  set a₀ : Proc Tri := { t := tb key, source := s, nonce := 0, parts := partsB }
  obtain ⟨row, e, -⟩ := reads_cut (N := N) (j := j) (l := l) (a := a₀) (n := 0) Q rfl rfl (by simp [ready, a₀]) _ (R.frame 0 (B 0) j hj (by decide))
  obtain ⟨m₀, k₀, e₀, -, nx⟩ := step 0 (by decide)
  obtain ⟨m₁, k₁, e₁, b₁, -⟩ := step 1 (by decide)
  have sh := follows_mono (fun _ _ _ u => u.2.1) (Linking.shapes Tri (tb key) j ByteMove.Six.six_ok adm.1 (mem_union_left _ hj)).1
  obtain ⟨K₀, eK, bl⟩ : ∃ K₀, (tb key).plan.party (tb key) j = .send {} K₀ ∧ ∀ r v, K₀ r v = K₀ {} 0 := ⟨_, rfl, fun _ _ => rfl⟩
  rw [eK] at p0 sh
  cases p0.symm.trans e₀
  have fst : k₀ {} 0 = .send m₁ k₁ := by
    rw [← bl, nx (ByteMove.Six.heard (tb key) (rd key 0) (B 0) ν [] none) ⟨rfl, rfl, rfl, rfl, rfl⟩, e₁]
  obtain ⟨c₁, c₂⟩ := eval_start (needed N g j two 0 (faceOf {} 0)) (l := l) adm (T := T) (fun i => streams_at Q ..) eK fst
  obtain ⟨tags, ei⟩ := inner_eq (N := N) (g := g) (j := j) (l := l) (a := { a₀ with rid := two, first := 0, th := 0 }) 0 0 0 0 (.inl (.other (.task (tb key))))
  have has : ByteMove.Six.Has (tb key) T 0 B 1 j (dealt (tb key) T j m₁ k₁).own := ⟨fun _ => rfl, fun u => absurd u (by decide)⟩
  unfold fed
  rw [replyBytes, e 0 rfl (R.first (B 0) j hj).1 (R.first (B 0) j hj).2]
  unfold Proc.take
  rw [if_neg (by simp [a₀])]
  dsimp only
  rw [if_pos (show a₀.depth = 0 from rfl), Proc.begin, eval_bind, ev_want, asks_part Q, if_neg (fun u => u.elim (· rfl) (· rfl)), eval_bind, ev_want, asks_rid Q _ _ _ (by rw [List.length_map, length_sort]; rfl),
    eval_bind, ev_want, asks_view Q]
  dsimp only
  rw [eval_bind]
  erw [ei]
  simp only [eval_bind, eval_pure]
  erw [c₁, c₂]
  refine ⟨_, _, _, _, rfl, b₁ _ has, ⟨rfl, rfl, rfl, rfl⟩, _, m₁, k₁, rfl, rfl, rfl, rfl, fun r u => by cases List.mem_singleton.1 u; exact ⟨rfl, rfl⟩, has, fun _ => rfl, e₁, rfl,
    congrArg (fun y => some (m₁, y)) (b₁ _ has), _, fst ▸ sh.2 {} 0⟩
/-- The inner step on a reply before the commit point. -/
theorem early_inner (Q : Valued g h j T) (hj : j ∈ S1) (R : Reads N key) {p} {m : Memory Tri} (E : Early key T j B p n m) (h1 : 1 ≤ n) (h17 : n < 17) {rid old} {r : Broadcast Tri}
    (fits : ByteMove.Six.Fits (tb key) (rd key n) (B n) r) (rq : r.request.1 = [])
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
  have hd := heard (N := N) (j := j) Q hj (t := x.transcript.task) (late := false) (r := r) (handed := handOf (tb key) (rd key n) (B n) j) (rid := rid) (old := old)
    (f := faceOf { batch := some x } 0) hw hl r.list (by rw [sp]; rfl) (fun u => by rw [hi, fits.2.1]; exact ls u) fun i u => by
      have sh := fol.1
      dsimp only at sh
      rw [len] at sh
      obtain ⟨hi', tg⟩ := echo_new h17 hj sh (mem_of_mem_erase u)
      have := R.said (faceOf { batch := some x } 0) n (B n) i hi' j hj (by rw [fc]) (by rw [fc]; exact len) (by rw [fc]; exact fun r u => (bare r u).1) h1 (by omega)
        tg (hi ▸ ne_of_mem_erase u)
      rw [if_neg (by omega), ← fits.2.1] at this
      exact ⟨hi', this⟩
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
section
variable (Q : Valued g h j T) (hj : j ∈ S1) (R : Reads N key) {p : ℕ → Sit → PreCommit Tri (PrepResult Tri)}
  (step : ∀ n < 17, ∃ m k, p n j = .send m k ∧ m.spread = false ∧ (∀ o, ByteMove.Six.Has (tb key) T 0 B n j o → m.body o = B n j) ∧
    (m.lists → listOf (tb key) (rd key n) (B n) j = (B n j).entry j) ∧ ∀ r, ByteMove.Six.Fits (tb key) (rd key n) (B n) r → k r r.list = p (n + 1) j)
include Q hj R step
theorem early_step (S : Stand key n a) (E : Early key T j B p n a.memory) (h1 : 1 ≤ n) (h16 : n < 16) :
    ∃ z a', fed N g j l ar a (.reply (replyBytes key (B n) n j)) = some (.sealed z, a') ∧ Stand key (n + 1) a' ∧ Early key T j B p (n + 1) a'.memory := by
  obtain ⟨wt, nr, le, x₀, hb⟩ := E.facts
  obtain ⟨r, c, row, own, fits, rq, e⟩ := reads_reply (l := l) Q hj R S.task (depth_of S hb) nr h1 (by omega) le
  obtain ⟨x, hi, ht, len, bare, ow, fol, ph, ev⟩ := early_inner (l := l) Q hj R E h1 (by omega) (rid := a.rid) (old := a.th) fits rq fun s k u => by
    obtain ⟨_, _, u', sp, -, ls, nx⟩ := step n (by omega); cases u.symm.trans u'; exact ⟨sp, ls, nx r fits⟩
  obtain ⟨s, k, e', -, bd, -⟩ := step (n + 1) (by omega)
  rw [e'] at ev fol
  dsimp only at ev
  rw [eval_map, eval_send] at ev
  have has : ByteMove.Six.Has (tb key) T 0 B (n + 1) j x.own := ⟨fun _ => by rw [ow], fun _ => ow⟩
  obtain ⟨w, ew⟩ := (reply_eq Q hj S.task (depth_of S hb) S.len S.live (c := c) (row := row) (own := own) rq ev).1 (B (n + 1) j) (congrArg _ (bd _ has))
  refine ⟨w, _, (fed_reply e S.live wt).trans ew, ⟨S.task, S.live, S.rid, congrArg (· + 1) S.len⟩,
    { x with wait := some k, log := (s, s.body x.own) :: x.log }, s, k, ?_, hi, ht, len, bare, has, fun u => by omega, e', rfl,
    congrArg (fun y => some (s, y)) (bd _ has), fol⟩
  show Memory.mk _ _ = _; rw [ph]
theorem commit_step (S : Stand key 16 a) (E : Early key T j B p 16 a.memory) {κ : Sit → PrepResult Tri} (done : p 17 j = .done (κ j)) {own q v}
    (sh : share l (tb key) j = some v) (ow' : own j = update ((κ j).out j (ownOf (tb key) T 0 B j)) .key (cut (2944, 1280) v))
    (q0 : (servedLog h (some <$> openMaskedKey (tb key) j key 0 (κ j).revealed)).2 = q 0 j) (bd : ∀ s k, q 0 j = .send s k → s.body (own j) = B 17 j) :
    ∃ z a', fed N g j l ar a (.reply (replyBytes key (B 16) 16 j)) = some (.sealed z, a') ∧ Stand key 17 a' ∧ Late (h := h) key j B own q 0 a'.memory := by
  obtain ⟨wt, nr, le, x₀, hb⟩ := E.facts
  obtain ⟨r, c, row, own', fits, rq, e⟩ := reads_reply (l := l) Q hj R S.task (depth_of S hb) nr (by decide) (by decide) le
  obtain ⟨x, hi, ht, len, bare, ow, -, ph, ev⟩ := early_inner (l := l) Q hj R E (by decide) (by decide) (rid := a.rid) (old := a.th) fits rq fun s k u => by
    obtain ⟨_, _, u', sp, -, ls, nx⟩ := step 16 (by omega); cases u.symm.trans u'; exact ⟨sp, ls, nx r fits⟩
  rw [done] at ev
  obtain ⟨s, k, es, sp, nx⟩ := load_shape h key j (κ j).revealed
  have ev0 : EveryL _ MoulinHelped.Witness.Served (PartySteps.send s k) := es ▸ Witness.EveryL.map _ (Witness.everyL_loading (tb key) j key 0 (κ j).revealed)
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
  obtain ⟨w, ew⟩ := (reply_eq Q hj S.task (depth_of S hb) S.len S.live (c := c) (row := row) (own := own') rq ev).1 (B 17 j)
    (congrArg _ (Eq.trans (congrArg s.body ow'.symm) (bd s k q0.symm)))
  refine ⟨w, _, (fed_reply e S.live wt).trans ew, ⟨S.task, S.live, S.rid, congrArg (· + 1) S.len⟩, _,
    ⟨j, ⟨tb key, past⟩, update ((κ j).out j (ownOf (tb key) T 0 B j)) .key (cut (2944, 1280) v), [(s, s.body (update ((κ j).out j (ownOf (tb key) T 0 B j)) .key (cut (2944, 1280) v)))], some k, none⟩, s, k, rfl, update_self (β := fun _ => Option (Phase Tri)) 0 _ a.memory.phases, by simp [ph], rfl, ow'.symm, rfl, len,
    fun r u => (bare r u).1, rfl, q0.symm, rfl, congrArg (fun y => some (s, y)) (Eq.trans (congrArg s.body ow'.symm) (bd s k q0.symm)), sp, ⟨_, ev0⟩, fun _ => nx⟩
end
/-- A reply in the load. -/
theorem late_step (Q : Valued g h j T) (hj : j ∈ S1) (R : Reads N key) {own q} (h2 : n < 2) (S : Stand key (17 + n) a) (E : Late (h := h) key j B own q n a.memory)
    (step : ∀ s k, q n j = .send s k → let got := if s.spread then handOf (tb key) (rd key (17 + n)) (B (17 + n)) j false else listOf (tb key) (rd key (17 + n)) (B (17 + n))
      (s.lists → got j = (B (17 + n) j).entry j) ∧ ∀ r, ByteMove.Six.Fits (tb key) (rd key (17 + n)) (B (17 + n)) r → (servedLog h (k r got)).2 = q (n + 1) j) :
    (∀ s k, n = 0 → q 1 j = .send s k → s.body (own j) = B 18 j →
      ∃ z a', fed N g j l ar a (.reply (replyBytes key (B 17) 17 j)) = some (.sealed z, a') ∧
      Stand key 18 a' ∧ Late (h := h) key j B own q 1 a'.memory) ∧
    ∀ p, q (n + 1) j = .done (some p) → ∃ a' : Proc Tri, fed N g j l ar a (.reply (replyBytes key (B (17 + n)) (17 + n) j)) = Hop.eval (asks g j) (a'.deposit j N.form) ∧
      Stand key (17 + n + 1) a' ∧ Ready key j own p a'.memory := by
  obtain ⟨x₀, x, s, k, hb, hp, h1, hi, ow, ht, len, bare, res, e, hw, hl, sp, ⟨P, ev0⟩, nx0⟩ := E
  obtain ⟨ls, nx⟩ := step s k e
  have wt : a.waits = true := by simp [Proc.waits, hp, hw]
  obtain ⟨r, c, row, own', fits, rq, er⟩ := reads_reply (l := l) (j := j) (b := B (17 + n)) Q hj R S.task (depth_of S hb) (by simp [ready, hp, res]) (by omega) (by omega)
    (by simp [lastEntry, hp, hl])
  set got := if s.spread then handOf (tb key) (rd key (17 + n)) (B (17 + n)) j false else listOf (tb key) (rd key (17 + n)) (B (17 + n)) with hg
  have fc : faceOf a.memory 0 = ⟨tb key, x.transcript.past, s.step, s.echo, s.lists, s.spread⟩ := by simp only [faceOf, faceAt, hp, hl, ht]
  have hd := heard (N := N) (j := j) Q hj (t := x₀.transcript.task) (late := true) (r := r) (handed := handOf (tb key) (rd key (17 + n)) (B (17 + n)) j) (rid := a.rid)
    (old := a.th) (f := faceOf a.memory 0) hw hl got (by rw [hg, fits.2.1]) (fun u => by rw [hi]; exact ls u) fun i u => by
      have hi' : i ∈ S1 := sp.2 ▸ mem_of_mem_erase u
      have := R.said (faceOf a.memory 0) (17 + n) (B (17 + n)) i hi' j hj (by rw [fc]) (by rw [fc]; exact len) (by rw [fc]; exact bare) (by omega) (by omega)
        (by interval_cases n <;> rfl) (hi ▸ ne_of_mem_erase u)
      rw [hg, sp.1]
      interval_cases n <;> exact ⟨hi', this⟩
  have ev : eval (needed N g j a.rid a.th (faceOf a.memory 0)) (Sessions.step (V := Unit) N.form.level j l 0 a.memory 0
      (.inr (.reply r (handOf (tb key) (rd key (17 + n)) (B (17 + n)) j) 0))) = (fun y => (y.1, { a.memory with phases := update a.memory.phases 0 (some y.2) }))
      (Hop.eval (needed N g j a.rid a.th (faceOf a.memory 0))
        (send x₀.transcript.task true { x with transcript := ⟨x.transcript.task, r :: x.transcript.past⟩, wait := none } (q (n + 1) j))) := by
    simp only [Sessions.step, hb, hp, rq, ne_eq, not_true, if_false]
    rw [Sessions.replyAfter, eval_bind, hd]
    simp only [Sum.elim_inr, eval_bind, proceed_eq Q, eval_pure]
    rw [← served_same _ (ev0.2 r got), nx r fits, hb]
  refine ⟨fun s' k' z e' bd => ?_, fun p e' => ?_⟩
  · subst z
    rw [e', eval_send] at ev
    obtain ⟨w, ew⟩ := (reply_eq Q hj S.task (depth_of S hb) S.len S.live (c := c) (row := row) (own := own') rq ev).1 (B 18 j)
      (congrArg _ ((congrArg s'.body ow).trans bd))
    have e₁ := (nx r fits).trans e'
    have ev1 : EveryL P MoulinHelped.Witness.Served (PartySteps.send s' k') := by
      have : ∀ y : PostCommit Tri (Option ReadyBatch), EveryL P MoulinHelped.Witness.Served y → EveryL P MoulinHelped.Witness.Served (servedLog h y).2 := fun y u => by
        induction y with
        | ask x k ih => cases x <;> first | exact ih _ (u.2 _) | exact u.1.elim
        | _ => exact u
      exact e₁ ▸ this _ (ev0.2 r got)
    exact ⟨w, _, (fed_reply er S.live wt).trans ew, ⟨S.task, S.live, S.rid, congrArg (· + 1) S.len⟩, x₀,
      { x with transcript := ⟨x.transcript.task, r :: x.transcript.past⟩, wait := some k', log := (s', s'.body x.own) :: x.log }, s', k', hb, update_self (β := fun _ => Option (Phase Tri)) 0 _ a.memory.phases, by simp [h1], hi, ow, ht,
      congrArg (· + 1) len, fun y u => (List.mem_cons.1 u).elim (fun v => by rw [v]; exact rq) (bare y), res, e', rfl, congrArg (fun y => some (s', y)) ((congrArg s'.body ow).trans bd),
      nx0 rfl r got s' k' e₁, ⟨P, ev1⟩, nofun⟩
  · rw [e'] at ev
    have ew := (reply_eq Q hj S.task (depth_of S hb) S.len S.live (c := c) (row := row) (own := own') rq ev).2 rfl
    exact ⟨_, (fed_reply er S.live wt).trans ew, ⟨S.task, S.live, S.rid, congrArg (· + 1) S.len⟩, x₀,
      { x with transcript := ⟨x.transcript.task, r :: x.transcript.past⟩, wait := none, result := some (some p) }, hb, update_self (β := fun _ => Option (Phase Tri)) 0 _ a.memory.phases, by simp [h1], ow, ht, rfl⟩
end MoulinHelped.Sealed.OnBytes.RunSix.Later
