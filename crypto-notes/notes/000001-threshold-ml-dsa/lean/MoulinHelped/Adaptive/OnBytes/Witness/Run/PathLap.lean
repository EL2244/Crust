import MoulinHelped.Witness.OnBytes.RunBytesLap
/-! # A key generation on the static wire, over any machine below it

A copy of the static walk in which the states below the wire have any type, and Got is any property that the moves keep. -/
open MoulinHelped.Witness
open MoulinMajority
noncomputable section
namespace MoulinHelped.ByteMove.Run.OnBytes
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (servedLog logged)
open MoulinHelped.Approvals (pubs hashOf Does)

section
variable {S : Script}
theorem early_step' (ok : S.Ok) {z j n c} (b : Base S z) (u : RunAt S z j n (.inl c)) : ∃ z', Sup S.g ((StepCall.reply c (S.got n)
      { S.mine n j with named := if n = 0 then namedOf S.T j else fun _ => none } 0 (if n = 22 then S.wd j else 0)).answer z) (.sent (S.B (n + 1) j), z') ∧
    Base S z' ∧ Frame (.inl c) z z' ∧ z'.2.stored = z.2.stored ∧ (∃ a ∈ z'.1.runs[c]?, a.party = j) ∧
      RunAt S z' j (n + 1) (if z.2.runs.length < z'.2.runs.length then .inr z.2.runs.length else .inl c) := by
  obtain ⟨w, s⟩ := z
  obtain ⟨hn, x, hx, x1, x2, x3, x4, x5, m, k, pm, xw, xl⟩ := u
  obtain ⟨m', k', pm', sp, -, t2, nx⟩ := ok.early n hn j
  rw [pm] at pm'; cases pm'
  set p : Private Tri := { S.mine n j with named := if n = 0 then namedOf S.T j else fun _ => none }
  have hk : x.heard (S.got n) p = some (.inr (S.p (n + 1) j)) := by
    rw [heard_ok x _ p xw xl (by rw [sp, x1]; exact t2) rfl, sp, ← nx]; rfl
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have len : x.transcript.past.length = n := by rw [x2]; exact past_length S n
  set a := took' x (S.got n) p 0 with ha
  have a1 : a.party = j := x1
  have a2 : a.transcript = ⟨tK, S.past (n + 1)⟩ := by simp only [ha, took', x2]; rfl
  have a3 : a.own.1.named = namedOf S.T j := by
    simp only [ha, took', len, p]; split_ifs with e; exacts [rfl, x3 (by omega)]
  have a4 : 2 ≤ n + 1 → a.own.1.received = (S.mine 1 j).received := fun _ => by
    simp only [ha, took', p, x2, past_length, Task.receives, show tK.slots = 0 from rfl, if_true]; split_ifs with e; exacts [e ▸ rfl, x4 (by omega)]
  have a5 : a.own.2 = 0 := by simp only [ha, took', x5, ite_self]
  have base (y : PrepRun Tri) (e : y.transcript.task = tK) : ∀ a ∈ w.runs.set c y, a.transcript.task = tK := fun a m =>
    (List.mem_or_eq_of_mem_set m).elim (b.2.2.2.1 a) (· ▸ e)
  by_cases last : n = 22
  · subst last
    have has := (own_has ok (w := w) b.1 a1 a3 a4 a5).2 (by omega)
    obtain ⟨f, k₂, e₂, bd⟩ := ok.flies 0 (by omega) j
    set w₁ : World Tri := { w with runs := w.runs.set c { a with result := some (S.κ j) } }
    have pa : (passedAt w₁ S.I).committed = [(S.I, 0)] := by
      unfold passedAt; rcases b.2.1 with e | e <;> simp [w₁, show w.committed = _ from e]
    have pw : passedAt w₁ S.I = { w₁ with committed := [(S.I, 0)] } := by rw [← pa]; unfold passedAt; split_ifs <;> rfl
    set en := (passedAt w₁ S.I).entryAt S.I { a with result := some (S.κ j) } (S.κ j)
    have en' : en = ⟨j, ⟨tK, S.past 23⟩, 0, 0, (S.κ j).revealed, outOf tK S.T 0 S.B S.κ j⟩ := by
      have : World.own { w₁ with committed := [(S.I, 0)] } { a with result := some (S.κ j) } = ownOf tK S.T 0 S.B j := has
      simp only [en, pw, World.entryAt, this]
      simp only [a1, a2, outOf]
      simp [Transcript.afterCommit, show tK.slots = 0 from rfl, Task.padSet, Task.holders, Task.receivers]
    have se := sup_enter (o := S.g) (s := s) (e := en) (ρ := 0) (v := S.wd j) (A := S.A 0 j) (f := f) (k := k₂) (by rw [en'])
      (by rw [en']; simp only [past_reply S 22]; rw [ok.enter j, e₂])
    have sp := sup_pass (w := w₁) (a := { a with result := some (S.κ j) }) (κ := S.κ j) (by rw [← past_rid S 22, ← a2]) se
    simp only [en'] at sp
    refine ⟨(passedAt w₁ S.I, _), bare_reply hx hk (by rw [ok.done j, settle_done, if_pos rfl, ← bd]; exact sp), ?_, ?_, ?_, ?_, ?_⟩
    · rw [pw]; exact ⟨b.1, .inr rfl, by simpa [w₁] using b.2.2.1, base _ (by rw [← show a.transcript.task = tK by rw [a2]]),
        by simpa [flown, logged_recs, (ok.stores j).1 0] using b.2.2.2.2⟩
    · rw [pw]
      refine ⟨fun c' ne => List.getElem?_set_ne (by simpa using ne), fun e l _ => ?_, by simp [flown, logged_recs, (ok.stores j).1 0]⟩
      simp [flown, (logged_runs ..).1, List.getElem?_append_left l]
    · simp [flown, logged_recs, (ok.stores j).1 0]
    · rw [pw]; exact ⟨_, List.getElem?_set_self lt, a1⟩
    · rw [if_pos (by simp [flown, (logged_runs ..).1])]
      refine ⟨le_rfl, _, List.getElem?_set_self (by simp [(logged_runs ..).1]), rfl, rfl, rfl, f, k₂, e₂, rfl, ?_⟩
      exact congrArg (fun y => some (f, y)) bd
  · obtain ⟨m₂, k₂, e₂, -, bd, -⟩ := ok.early (n + 1) (by omega) j
    have bd := bd _ (own_has ok (w := w) b.1 a1 a3 a4 a5)
    refine ⟨(w.flown c a m₂ k₂, s), bare_reply hx hk (by rw [e₂, settle_fly, bd]; exact sup_pure _),
      ⟨b.1, b.2.1, by simpa [World.flown] using b.2.2.1, base _ (by rw [← show a.transcript.task = tK by rw [a2]]), b.2.2.2.2⟩,
      ⟨fun c' ne => List.getElem?_set_ne (by simpa using ne), fun _ _ _ => rfl, fun _ => id⟩, rfl, ⟨_, List.getElem?_set_self lt, a1⟩, ?_⟩
    rw [if_neg (lt_irrefl _)]
    exact ⟨by omega, _, List.getElem?_set_self lt, a1, a2, fun _ => a3, a4, a5, m₂, k₂, e₂, rfl, congrArg (fun y => some (m₂, y)) bd⟩
end
variable {σ : Type} {Got : ℕ → Wires Tri → σ → Prop} {g : Oracles} {h : Bytes → Dig} {L : Low σ g h} {pk : Sit → Bytes}
/-- Run number c is that of party c. -/
def Seats (z : GameState Tri) : Prop := ∀ (c : ℕ) a, z.1.runs[c]? = some a → a.party.val = c
/-- The moves of a key generation keep Got. -/
structure Closed (Got : ℕ → Wires Tri → σ → Prop) (L : Low σ g h) : Prop where
  committee : ∀ {n d y w m w' m'}, Got n w m → L.Makes (.committee 0 d) (w, m) (some y) (w', m') → Got (n + 1) w' m'
  start : ∀ j c, c.length = 64 → ∀ {n y w m w' m'}, Got n w m → L.Makes (.start j (encode (keyTask c))) (w, m) (some y) (w', m') → Got (n + 1) w' m'
  reply : ∀ {n c a b y w m w' m'}, Got n w m → L.Makes (.reply c a b) (w, m) (some y) (w', m') → Got (n + 1) w' m'
def Begun' (Got : ℕ → Wires Tri → σ → Prop) (L : Low σ g h) (pk : Sit → Bytes) (n : ℕ) (w : Wires Tri) (m : σ) : Prop := let z := L.core m
  Got (1 + n) w m ∧ Set' h pk w ∧ w.stored = [] ∧ w.links.length = n ∧ 6 ≤ L.room m + 2 * n ∧ z.2 = GameState.init.2 ∧ z.1.tables = [] ∧ z.1.committed = [] ∧
  z.1.runs.length = n ∧ (∀ (c : ℕ) a, z.1.runs[c]? = some a → ∃ j : Sit, j.val = c ∧
    a = ⟨j, ⟨tK, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [({}, {})], (tK.plan.party tK j).cont, none⟩) ∧
  ∀ (c : ℕ) l, w.links[c]? = some l → l.party.val = c ∧ l.task = tK ∧ l.parts = keyTask (yOf h pk) ∧ l.runBelow = .inl c ∧ l.first = c ∧ l.n = 0 ∧
    l.attempts = 0 ∧ l.start = 0 ∧ l.last = {} ∧ l.isOpen ∧ l.nonce.length = 64 ∧ (∀ i ≠ l.party, (l.sent i).1.length = 1568) ∧ l.seeds = [] ∧
    l.fast = false
theorem Begun'.step (W : Walks) (u : Closed Got L) (ky : Keys pk) (j : Sit) {w m} (b : Begun' Got L pk j.val w m) :
    ∃ w' m', Begun' Got L pk (j.val + 1) w' m' := by
  obtain ⟨b1, ⟨rfl, b2⟩, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := b
  have lt : j.val < 3 := j.2
  have d : Does g (.start j tK) (L.core m) (.sent {}) ((L.core m).1.begun Task.plan j tK, (L.core m).2) :=
    does_start ⟨tK_ok, by simp [Task.parties, Task.receivers, on_zero, show Tri.corrupt = ∅ from rfl], by rw [b9]; show _ < 64; omega, rfl, fun l => by
      have := leads_zero (t := tK) on_zero l
      rw [List.length_eq_zero_iff.1 (b9.trans this)]; decide⟩
  obtain ⟨y, l, m', t, c, kp, r⟩ := W.2.1 _ g h L w m j _ tK _ _ ⟨ky, b2, .inl ⟨rfl, rfl⟩⟩ (fun _ => by omega) d
  refine ⟨_, m', u.start j _ List.length_ofFn b1 t, ⟨rfl, b2⟩, b3, by simp [b4], by have := kp.1; simp [Task.attempts] at this; omega, ?_⟩
  rw [c]
  refine ⟨b6, b7, b8, by simp [World.begun, b9], fun c a e => (get_snoc e).elim (b10 c a) fun e => ⟨j, (e.1.trans b9).symm, e.2⟩,
    fun c l' e => (get_snoc e).elim (b11 c l') fun ⟨e₁, e₂⟩ => ?_⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, -, r13, r14, -, r15⟩ := r
  subst e₂ e₁
  exact ⟨r1 ▸ b4.symm, r2, r3, by rw [r4, b9, b4], by rw [r5, b9, b4], r6, r7, r8, r9, r10, r11, r1 ▸ r13 rfl,
    List.length_eq_zero_iff.1 (by simpa [show tK.candidates = 0 from rfl] using r14), r15⟩
theorem begun' (W : Walks) (u : Closed Got L) (ky : Keys pk) {m} (a : Got 0 { pk := pk } m) (c : L.core m = .init) (r : 6 ≤ L.room m) :
    ∃ w m, Begun' Got L pk 3 w m := by
  obtain ⟨m', t, c', kp⟩ := W.1 _ g h L { pk := pk } m ky rfl rfl
  have b : Begun' Got L pk 0 _ m' := ⟨u.committee a t, ⟨rfl, rfl⟩, rfl, rfl, by have := kp.1; omega, by rw [c', c]; exact
    ⟨rfl, rfl, rfl, rfl, by simp [GameState.init], by simp⟩⟩
  obtain ⟨_, _, b⟩ := Begun'.step W u ky ⟨0, by decide⟩ b
  obtain ⟨_, _, b⟩ := Begun'.step W u ky ⟨1, by decide⟩ b
  exact Begun'.step W u ky ⟨2, by decide⟩ b

variable (S : Script) (ct : Sit → Sit → Bytes) (y : Bytes)
def lap' : Lap where
  t := tK
  B := S.B
  ν := S.ν
  ct := ct
  parts := keyTask y
  f := Fin.val
  c := Fin.val
  N := 31
  quiet := False
  key := S.key
  st n := n = 30
  P n D A z := (Base S z ∧ Seats z) ∧ Injective A ∧ ∀ j, RunAt S z j (lvl n D j) (A j) ∧ (lvl n D j = 31 → (j, S.key, S.v j) ∈ z.2.stored)
def Steps' (L : Low σ g h) : Prop :=
  (∀ (l : Link Tri) r p m e y z, l.runBelow = .inl e → l.task = .keygen 0 → l.n ≤ 23 → (l.n = 2 → l.seeds = []) →
    l.sid.length = 64 → (y, z) ∈ (fixed g ((StepCall.reply e r { p with named := if l.n = 1 then namedOf S.T l.party else fun _ => none } 0
      (if l.n = 23 ∧ l.task matches .keygen _ then S.wd l.party else 0)).answer (L.core m))).support →
    ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m') ∧
  ∀ (l : Link Tri) r p m e y z, l.runBelow = .inr e → l.fast = false → (y, z) ∈ (fixed g ((StepCall.next e r p).answer (L.core m))).support →
    ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m'
variable {S}
theorem lap_fit' (ok : S.Ok) {L : Low σ S.g h} (st : Steps' S L) (rid : ∀ parts, hashOf h "rid" parts = List.ofFn S.rid)
    (nu : ∀ i, (S.ν i).length = 64) : (lap' S ct y).Fit L := by
  refine ⟨.inl rfl, show 31 < 32 + 0 by decide, nu, Fin.val_injective, fun n hn D j hj A l m ⟨b, inj, p⟩ wt la sd => ?_,
    fun n _ A z ⟨b, inj, p⟩ => ⟨b, inj, fun j => lvl_next n j ▸ p j⟩, fun h => (h rfl).elim⟩
  have got : (lap' S ct y).got h n = S.got n := by simp only [Lap.got, lap, ridOf, rid]; rfl
  obtain ⟨w1, w2, -, w4, -, -, -, w8, w9⟩ := wt
  have w2 : l.task = tK := w2
  have u := (p j).1; rw [lvl_out hj] at u
  have fin (z' : GameState Tri) (a : ℕ ⊕ ℕ) (b' : Base S z' ∧ Seats z') (f : Frame (A j) (L.core m) z') (r : RunAt S z' j (n + 1) a)
      (new : a = A j ∨ a = .inr (L.core m).2.runs.length) (s : n = 30 → (j, S.key, S.v j) ∈ z'.2.stored) :
      (lap' S ct y).P n (insert j D) (update A j a) z' := by
    refine ⟨b', ?_, fun i => ?_⟩
    · rcases new with rfl | rfl
      · rwa [update_eq_self]
      · have new (i) (e : A i = .inr (L.core m).2.runs.length) : False := by
          have := (p i).1; rw [e] at this
          obtain ⟨-, x, hx, -⟩ := this
          exact lt_irrefl _ (List.getElem?_eq_some_iff.1 hx).1
        intro a b e
        by_cases ea : a = j <;> by_cases eb : b = j <;> simp only [ea, eb, update_self, update_of_ne, ne_eq, not_false_eq_true] at e ⊢
        exacts [(new _ e.symm).elim, (new _ e).elim, inj e]
    · by_cases e : i = j
      · subst e; rw [lvl_self, update_self]; exact ⟨r, fun e => s (by omega)⟩
      · rw [lvl_other e, update_of_ne e]; exact ⟨(p i).1.frame f (inj.ne (Ne.symm e)), fun e => f.2.2 ((p i).2 e)⟩
  rw [got]
  rcases e : A j with c | c <;> rw [e] at u la
  · obtain ⟨z', s, b', f, rc, st', r⟩ := early_step' ok b.1 u
    replace b' : Base S z' ∧ Seats z' := ⟨b', fun c' a ha => by
      by_cases q : c' = c
      · subst q
        obtain ⟨x, hx, e₁⟩ := st'; obtain ⟨-, y, hy, e₂, -⟩ := u
        cases hx.symm.trans ha; rw [e₁, ← e₂]; exact b.2 _ _ hy
      · exact b.2 _ _ ((f.1 c' fun v => q (Sum.inl.inj v).symm).symm.trans ha)⟩
    have n22 : n < 23 := u.1
    have e1 (a b : Sit → Option (PairStreams × PairStreams)) : (if l.n = 1 then a else b) = if n = 0 then a else b :=
      if_congr (by rw [show l.n = n + 1 from w4]; simp) rfl rfl
    have st1 := st.1 l (S.got n) (S.mine n j) m c (.sent (S.B (n + 1) j)) z' la w2 (by rw [show l.n = n + 1 from w4]; omega) (fun _ => sd rfl)
      (by rw [(w8 (by omega)).1, ridOf, rid]; simp)
    rw [e1, show l.party = j from w1] at st1
    obtain ⟨m', a, cm, kp⟩ := st1 (by
      rw [if_congr (P := l.n = 23 ∧ _) (Q := n = 22) (by rw [show l.n = n + 1 from w4, w2]; simp) rfl rfl]; exact s)
    refine ⟨_, m', a, kp, (if_neg fun c => c.2).symm, cm ▸ ?_, cm ▸ ?_⟩
    · rw [e]; exact fin z' _ b' (e ▸ f) r (by split_ifs <;> simp [e]) (by omega)
    · rw [if_neg (show ¬ (lap' S ct y).st n from show ¬ n = 30 by omega), rc]
  · obtain ⟨z', s, b', f, ln, rc, r⟩ := late_step ok hn b.1 u
    replace b' : Base S z' ∧ Seats z' := ⟨b', fun c' a ha => b.2 _ _ ((f.1 c' nofun).symm.trans ha)⟩
    obtain ⟨m', a, cm, kp⟩ := st.2 l (S.got n) (S.mine n j) m c _ z' la w9 s
    refine ⟨_, m', a, kp, (if_neg fun c => c.2).symm, cm ▸ ?_, cm ▸ ?_⟩
    · rw [if_neg (by omega), e]; exact fin z' _ b' (e ▸ f) r (.inl e.symm) fun e => by simp [rc, e]
    · split_ifs with e' <;> simp [pubs, rc, show (n = 30) = (lap' S ct y).st n from rfl, e'] <;> rfl
variable (S) in
def Round' (Got : ℕ → Wires Tri → σ → Prop) (L : Low σ S.g h) (pk : Sit → Bytes) (n : ℕ) (D : Finset Sit) (w : Wires Tri) (m : σ) : Prop := let y := yOf h pk
  let name := dgOf tK S.ν S.B h (keyTask y) 31
  Got (4 + 3 * n + #D) w m ∧ Set' h pk w ∧ w.links.length = 3 ∧ (lap' S ct y).Mid L n D w m ∧ (∀ x ∈ w.stored, x.2.1 = name ∧ x.2.2.1 = S.key) ∧
    ∀ j, lvl n D j = 31 → ∃ keys, (j, name, S.key, keys) ∈ w.stored
theorem rounds' (W : Walks) {L : Low σ S.g h} (u : Closed Got L) (F : (lap' S ct (yOf h pk)).Fit L)
    (first : ∃ w m, Round' S ct Got L pk 0 ∅ w m) : ∀ n ≤ 31, ∃ w m, Round' S ct Got L pk n ∅ w m :=
  all_rounds (X := fun n D => ∃ w m, Round' S ct Got L pk n D w m) (fun n hn D j hj ⟨w, m, a, b, c, d, e, f⟩ => by
    obtain ⟨y, w', m', l, l', t, d', -, p1, p2, -, p3, -, -, p4⟩ := d.step W.2.2.1 F hn hj
    refine ⟨w', m', by rw [card_insert_of_notMem hj]; exact u.reply a t, ⟨p1.trans b.1, p2.trans b.2⟩, by simp [p3, c], d', fun x mx => ?_, fun i hi => ?_⟩
    · rw [p4] at mx
      rcases List.mem_append.1 mx with mx | mx
      · by_cases s : n = 30
        · subst s; rw [if_pos (show (lap' S ct _).st 30 from rfl), List.mem_singleton] at mx; subst mx; exact ⟨rfl, rfl⟩
        · rw [if_neg (show ¬ (lap' S ct _).st n from s)] at mx; cases mx
      · exact e x mx
    · rw [p4]
      by_cases s : i = j
      · subst s; rw [lvl_self] at hi; obtain rfl : n = 30 := by omega
        exact ⟨l'.keys, List.mem_append_left _ (by rw [if_pos (show (lap' S ct _).st 30 from rfl)]; exact List.mem_singleton.2 rfl)⟩
      · rw [lvl_other s] at hi; exact (f i hi).imp fun _ => List.mem_append_right _)
    (fun n hn ⟨w, m, a, b, c, d, e, f⟩ => ⟨w, m, (show 4 + 3 * n + #(univ : Finset Sit) = 4 + 3 * (n + 1) + #(∅ : Finset Sit) by
      rw [show #(univ : Finset Sit) = 3 from card_fin 3, card_empty]; omega) ▸ a, b, c, d.next F hn, e, fun j => lvl_next n j ▸ f j⟩) first
theorem first_round' {g T B rid wd key v} (u : KeyRun g T B rid wd key v) {L : Low σ g h} {w m} (b : Begun' Got L pk 3 w m) :
    ∃ κ A q p ν ct, let S : Script := ⟨g, T, B, rid, wd, key, v, κ, A, q, p, ν⟩
      S.Ok ∧ (∀ i, (ν i).length = 64) ∧ Round' S ct Got L pk 0 ∅ w m := by
  obtain ⟨b1, b2, b3, b4, -, b6, b7, b8, b9, b10, b11⟩ := b
  have lk (j : Sit) : ∃ l, w.links[j.val]? = some l := ⟨_, List.getElem?_eq_getElem (b4 ▸ j.2)⟩
  choose lk hl using lk
  have seat (j) : (lk j).party = j := Fin.ext (b11 _ _ (hl j)).1
  obtain ⟨κ, A, q, p, ok⟩ := script_of u fun j => (lk j).nonce
  have zero (j) : B 0 j = {} ∧ p 0 j = .send {} ((tK.plan.party tK j).cont.getD fun _ _ => .fail) := by
    obtain ⟨m, k, a, -, c, -⟩ := ok.early 0 (by omega) j
    have e : p 0 j = .send {} _ := ok.first j
    cases a.symm.trans e
    exact ⟨(c ⟨0, 0, 0⟩ ⟨fun h => by omega, fun h => by omega⟩).symm, e⟩
  refine ⟨κ, A, q, p, _, fun j i => ((lk j).sent i).1, ok, fun i => (b11 _ _ (hl i)).2.2.2.2.2.2.2.2.2.2.1, b1, b2, b4,
    ⟨⟨fun j => .inl j.val, ⟨⟨⟨b7, .inl b8, b9, fun a m => ?_, by rw [b6]; simp [GameState.init]⟩, fun c a e => by obtain ⟨j, q, rfl⟩ := b10 c a e; exact q⟩, fun _ _ e => Fin.ext (Sum.inl.inj e), fun j => ?_⟩,
      fun j => ⟨_, hl j, ?_⟩⟩, fun c l e _ => (b11 c l e).1.symm⟩, by simp [b3], fun j e => by simp [lvl] at e⟩
  · obtain ⟨c, e⟩ := List.mem_iff_getElem?.1 m
    obtain ⟨j, -, rfl⟩ := b10 c a e; rfl
  · refine ⟨⟨by simp [lvl], _, List.getElem?_eq_getElem (b9 ▸ j.2), ?_⟩, fun e => by simp [lvl] at e⟩
    obtain ⟨i, e, a⟩ := b10 _ _ (List.getElem?_eq_getElem (b9 ▸ j.2 : j.val < _))
    obtain rfl : i = j := Fin.ext e
    rw [a]
    exact ⟨rfl, rfl, fun e => by simp [lvl] at e, fun e => by simp [lvl] at e, rfl, _, _, (zero i).2, rfl,
      congrArg (fun y : Message Tri => some (({} : Outgoing Tri (PartyState Tri)), y)) (zero i).1.symm⟩
  · obtain ⟨-, r2, r3, r4, r5, r6, r7, r8, r9, r10, -, r12, r13, r14⟩ := b11 _ _ (hl j)
    exact ⟨⟨seat j, r2, r3, r6, r7, r8, rfl, fun e => by simp [lvl] at e, r14⟩, r4, r5, fun _ => ⟨r10, r9.trans (zero j).1.symm⟩,
      fun _ => ⟨r13, fun i ne => ⟨rfl, r12 i (by rwa [seat j])⟩⟩⟩
end MoulinHelped.ByteMove.Run.OnBytes
