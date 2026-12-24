import MoulinUnaided.Proof.Adaptive.Run
import MoulinUnaided.Witness.Main
/-! # Single moves of a relay in the game under adaptive corruption -/
noncomputable section
namespace MoulinUnaided.Adaptive.Witness
open Common Common.Threshold Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinUnaided.Witness (table mem_unif)

def caps : Caps := { resharings := 1, batches := 1, attempts := 1, names := 2 }
abbrev Relay := Prog (Move (scheme caps)) Move.Reply
def go (i run : ℕ) (x : Command τ' ⊕ In) : Relay Unit := (fun _ => ()) <$> call (Move.step (S := scheme caps) i run x)
def look (x : Ask) : Relay (Option x.Ans) := call (Move.ideal (S := scheme caps) none x)
def fall (i : ℕ) : Relay Unit := (fun _ => ()) <$> call (Move.corrupt (S := scheme caps) i)
def oracle (z : Oracle) : Relay z.Answer := call (Move.oracle (S := scheme caps) z)
/-- The relay guesses the part `σ` that lets party `i` pass the check `p`. -/
def guess (i : ℕ) (p : Place) : Relay Unit := do go i 0 (.inr (.sigma p (← sample (unif F))))

variable {α β : Type} {c c' c'' : RS caps}
/-- The program can end so that `P` holds, at the oracles of `table`. -/
def Can (p : Relay α) (c : RS caps) (P : α → RS caps → Prop) : Prop := ∃ r ∈ (lawWith (realHost caps table) p c).support, P r.1 r.2
theorem Can.pure {a : α} {P : α → RS caps → Prop} (h : P a c) : Can (pure a) c P := ⟨(a, c), mem_lawWith_pure.2 rfl, h⟩
theorem Can.bind {p : Relay α} {k : α → Relay β} {P : β → RS caps → Prop} (h : Can p c fun a c' => Can (k a) c' P) : Can (p >>= k) c P :=
  let ⟨r, hr, r', hr', e⟩ := h; ⟨r', mem_lawWith_seq.2 ⟨r, hr, hr'⟩, e⟩
theorem Can.mono {p : Relay α} {P P' : α → RS caps → Prop} (h : Can p c P) (i : ∀ a c', P a c' → P' a c') : Can p c P' :=
  let ⟨r, hr, e⟩ := h; ⟨r, hr, i _ _ e⟩
theorem Can.then {p : Relay α} {k : α → Relay β} {P : α → RS caps → Prop} {P' : β → RS caps → Prop} (h : Can p c P)
    (i : ∀ a c', P a c' → Can (k a) c' P') : Can (p >>= k) c P' := .bind (h.mono i)
theorem can_oracle (z : Oracle) : Can (oracle z) c fun a c' => a = table z ∧ c' = c :=
  ⟨(table z, c), by rw [oracle, lawWith_call]; exact (PMF.mem_support_pure_iff ..).2 rfl, rfl, rfl⟩

/-- The order of the rounds in the run. -/
def base : Ctx → ℕ | ((true, s), _, r) => 10 * s + 2 * r | ((false, _), none, r) => 20 + 2 * r | ((false, _), some _, r) => 22 + 2 * r
/-- The sessions, their counts and kept keys, and the attempts begun. -/
structure Pub where
  (keyed : ℕ → Option Keyed) (batch : ℕ → Option Session) (count : ℕ × ℕ × ℕ) (kept : ℕ → Option (Key × Auth × Vec 5 ℤ))
  (begun : Finset (ℕ × Slot))
def pub (b : Board) : Pub := ⟨b.keyed, b.batch, b.count, b.kept, b.begun⟩
/-- The corrupt parties, the commands so far, a clock for each party, and the sessions. -/
structure St (ok : Command τ' → Prop) (c : RS caps) (bad : Finset ℕ) (R : ℕ) (k : ℕ → ℕ) (P : Pub) : Prop where
  cor : ∀ j, c.log.Corrupt j ↔ j ∈ bad
  runs : ∀ i run t, c.log.Started i run t → run < R ∧ ok t
  sent : ∀ j p, (j, p) ∈ c.shared.1.sent → base p.ctx < k j
  counted : ∀ j x, (c.shared.1.counted j x).isSome → base x + 1 < k j
  pub : pub c.shared.1 = P
  waits : ∀ i n t, c.shared.1.waits i n = some t → n < R
/-- What stood still stands. -/
structure Up (c c' : RS caps) : Prop where
  log : Later c.log c'.log
  sent : c.shared.1.sent ⊆ c'.shared.1.sent
  passed : c.shared.1.passed ⊆ c'.shared.1.passed
  stored : c.shared.1.stored ⊆ c'.shared.1.stored
  agreed : c.shared.1.agreed ⊆ c'.shared.1.agreed
  counted : ∀ i x y, c.shared.1.counted i x = some y → c'.shared.1.counted i x = some y
  waits : ∀ i n t, c.shared.1.waits i n = some t → c'.shared.1.waits i n = some t
  listed : ∀ t, (c.shared.1.listed t).isSome → (c'.shared.1.listed t).isSome
theorem Up.refl (c : RS caps) : Up c c :=
  ⟨fun _ => id, subset_rfl, subset_rfl, subset_rfl, subset_rfl, fun _ _ _ => id, fun _ _ _ => id, fun _ => id⟩
theorem Up.trans (U : Up c c') (V : Up c' c'') : Up c c'' :=
  ⟨fun e h => V.log e (U.log e h), U.sent.trans V.sent, U.passed.trans V.passed, U.stored.trans V.stored, U.agreed.trans V.agreed,
    fun i x y h => V.counted i x y (U.counted i x y h), fun i n t h => V.waits i n t (U.waits i n t h), fun t h => V.listed t (U.listed t h)⟩

variable {ok : Command τ' → Prop} {bad : Finset ℕ} {R : ℕ} {k : ℕ → ℕ} {P : Pub}
/-- The set of a session, read from the public part. -/
def Pub.set (P : Pub) : Name → Option (Finset ℕ) | (true, s) => (P.keyed s).map (·.S) | (false, s) => (P.batch s).map (·.S)
theorem St.set (S : St ok c bad R k P) (m : Name) : c.shared.1.set m = P.set m := by
  rw [← S.pub]; obtain ⟨_ | _, s⟩ := m <;> rfl
theorem St.honest (S : St ok c bad R k P) {m : Name} {T : Finset ℕ} (e : P.set m = some T) {j : ℕ} :
    j ∈ c.shared.1.honest c.log.Corrupt m ↔ j ∈ T ∧ j ∉ bad := by
  simp only [Board.honest, S.set, e, Option.getD, mem_filter, S.cor]
/-- A step of an honest party: a message, or a command in the next free run. -/
theorem can_go (S : St ok c bad R k P) {i run : ℕ} (hi : i ∉ bad) (x : Command τ' ⊕ In) (new : ∀ t, x = .inl t → run = R ∧ ok t) :
    Can (go i run x) c fun _ c' => c'.shared.1 = (act caps table c.log.Corrupt i run c.shared.1 x).2 ∧
      c'.log = c.log.add (.step i run x () (act caps table c.log.Corrupt i run c.shared.1 x).1) ∧
      (∀ j, c'.log.Corrupt j ↔ j ∈ bad) ∧ ∀ j n t, c'.log.Started j n t → n < R + x.isLeft.toNat ∧ ok t := by
  obtain ⟨w, st, b, s⟩ := c
  have guard : ¬ w.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.Started i run t) := ⟨fun z => hi ((S.cor i).1 z), fun l t z => by
    obtain ⟨t', rfl⟩ := Sum.isLeft_iff.1 l
    exact absurd (S.runs i run t z).1 (by rw [(new t' rfl).1]; exact lt_irrefl _)⟩
  refine ⟨((), _), mem_lawWith_map.2 ⟨_, by rw [lawWith_call, real_step guard]; exact (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩,
    rfl, rfl, fun j => (congrFun (corrupt_step w i run x () _) j).to_iff.trans (S.cor j), ?_⟩
  rintro j n t ⟨o, ns, h⟩
  rcases List.mem_cons.1 h with a | a
  · cases a; exact ⟨by rw [(new t rfl).1]; exact Nat.lt_succ_self _, (new t rfl).2⟩
  · exact ⟨(S.runs j n t ⟨o, ns, a⟩).1.trans_le (Nat.le_add_right ..), (S.runs j n t ⟨o, ns, a⟩).2⟩
theorem can_send (S : St ok c bad R k P) {i run : ℕ} (hi : i ∉ bad) {x : Command τ' ⊕ In} (new : ∀ t, x = .inl t → run = R ∧ ok t)
    {p : Place} {f : Prop → List (Note τ')} (hx : act caps table c.log.Corrupt i run c.shared.1 x =
      (f (c.shared.1.send c.log.Corrupt caps i p).1, (c.shared.1.send c.log.Corrupt caps i p).2))
    {T : Finset ℕ} (e : P.set p.name = some T) (m : i ∈ T) (bf : c.shared.1.Before i p) (hk : k i ≤ base p.ctx)
    {G : Finset (ℕ × Slot)} (hG : c.shared.1.begins p = G) (room : #G ≤ 1) :
    Can (go i run x) c fun _ c' => St ok c' bad (R + x.isLeft.toNat) (update k i (base p.ctx + 1)) { P with begun := G } ∧ Up c c' ∧
      (i, p) ∈ c'.shared.1.sent ∧ c'.log = c.log.add (.step i run x () (f True)) := by
  have may : c.shared.1.May c.log.Corrupt i p ∧ #(c.shared.1.begins p) ≤ caps.attempts :=
    ⟨⟨(S.honest e).2 ⟨m, hi⟩, fun p' ec z => absurd (S.sent i p' z) (by rw [ec]; omega), bf⟩, hG ▸ room⟩
  refine (can_go S hi x new).mono fun _ c' ⟨h1, h2, h3, h4⟩ => ?_
  rw [hx] at h1 h2
  simp only [Board.send, may, and_self, if_true] at h1 h2
  refine ⟨⟨h3, h4, ?_, ?_, by rw [h1, ← S.pub, ← hG]; rfl, by rw [h1]; exact fun i n t h => (S.waits i n t h).trans_le (Nat.le_add_right ..)⟩, ⟨h2 ▸ later_add _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [h1]; exact .inl rfl, h2⟩
  · rw [h1]; rintro j q (z | z)
    · cases z; simp
    · by_cases ej : j = i
      · subst ej; have := S.sent _ q z; simp only [update_self]; omega
      · rw [update_of_ne ej]; exact S.sent j q z
  · rw [h1]; intro j y z
    by_cases ej : j = i
    · subst ej; have := S.counted _ y z; simp only [update_self]; omega
    · rw [update_of_ne ej]; exact S.counted j y z
  all_goals rw [h1]
  exacts [Set.subset_insert .., fun _ _ _ => id, fun _ _ _ => id, fun _ => id]
/-- A message that makes the party send at `p`. -/
theorem can_msg (S : St ok c bad R k P) {i : ℕ} (hi : i ∉ bad) {x : In} {p : Place} (hx : act caps table c.log.Corrupt i 0 c.shared.1 (.inr x) =
      ([], (c.shared.1.send c.log.Corrupt caps i p).2)) {T : Finset ℕ} (e : P.set p.name = some T) (m : i ∈ T)
    (bf : c.shared.1.Before i p) (hk : k i ≤ base p.ctx) (hG : c.shared.1.begins p = c.shared.1.begun) (room : #P.begun ≤ 1) :
    Can (go i 0 (.inr x)) c fun _ c' => St ok c' bad R (update k i (base p.ctx + 1)) P ∧ Up c c' ∧ (i, p) ∈ c'.shared.1.sent :=
  (can_send S hi (f := fun _ => []) (fun _ h => by cases h) hx e m bf hk (hG.trans (congrArg Pub.begun S.pub)) room).mono fun _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩
theorem can_guess (S : St ok c bad R k P) {i : ℕ} (hi : i ∉ bad) {p : Place} (hp : p.isCheck) {T : Finset ℕ} (e : P.set p.name = some T)
    (m : i ∈ T) (full : ∀ j ∈ T, j ∉ bad → (j, p) ∈ c.shared.1.sent) (hk : k i ≤ base p.ctx + 1) :
    Can (guess i p) c fun _ c' => St ok c' bad R (update k i (base p.ctx + 2)) P ∧ Up c c' ∧
      (c'.shared.1.counted i p.ctx).isSome ∧ c'.shared.1.tally i p = 0 ∧ c'.shared.1.message = c.shared.1.message ∧
      c'.shared.1.virtual = c.shared.1.virtual := by
  set b := c.shared.1
  let σ : F := -(∑ j ∈ b.honest c.log.Corrupt p.name, b.message j p .masked + b.virtual p .masked)
  have new : b.counted i p.ctx = none := by
    by_contra z; exact absurd (S.counted i _ (Option.isSome_iff_ne_none.2 z)) (by omega)
  have okc : i ∈ b.honest c.log.Corrupt p.name ∧ p.isCheck ∧ b.Full c.log.Corrupt p ∧ b.counted i p.ctx = none :=
    ⟨(S.honest e).2 ⟨m, hi⟩, hp, ⟨by rw [S.set, e]; rfl, fun j hj => full j ((S.honest e).1 hj).1 ((S.honest e).1 hj).2⟩, new⟩
  refine .bind ⟨(σ, c), mem_lawWith_sample.2 ⟨mem_unif _, rfl⟩, (can_go S hi (.inr (.sigma p σ)) (fun _ h => by cases h)).mono fun _ c' ⟨h1, h2, h3, h4⟩ => ?_⟩
  simp only [act, Board.countAt] at h1
  rw [if_pos okc] at h1
  refine ⟨⟨h3, h4, ?_, ?_, by rw [h1, ← S.pub]; rfl, by rw [h1]; exact S.waits⟩, ⟨h2 ▸ later_add _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [h1]; simp, ?_, by rw [h1]; rfl, by rw [h1]; rfl⟩
  · rw [h1]; intro j q z
    by_cases ej : j = i
    · subst ej; have := S.sent _ q z; simp only [update_self]; omega
    · rw [update_of_ne ej]; exact S.sent j q z
  · rw [h1]; intro j y z
    by_cases ej : j = i
    · subst ej
      simp only [update_self] at z ⊢
      by_cases ey : y = p.ctx
      · subst ey; omega
      · rw [update_of_ne ey] at z; have := S.counted _ y z; omega
    · simp only [update_of_ne ej] at z ⊢; exact S.counted j y z
  · rw [h1]
  · rw [h1]
  · rw [h1]
  · rw [h1]
  · rw [h1]; intro j y z hz
    by_cases ej : j = i
    · subst ej
      have : y ≠ p.ctx := by rintro rfl; simp [b, hz] at new
      simpa only [update_self, update_of_ne this] using hz
    · simpa only [update_of_ne ej] using hz
  · rw [h1]; exact fun _ _ _ => id
  · rewrite [h1]; exact fun _ => id
  · rw [h1]; simp only [Board.tally, update_self, Option.elim]; exact neg_add_cancel _
/-- The test of a check that each honest party has counted. -/
theorem can_test (S : St ok c bad R k P) {i : ℕ} (hi : i ∉ bad) {p : Place} (hp : p.isCheck) {T : Finset ℕ} (e : P.set p.name = some T)
    (m : i ∈ T) (full : ∀ j ∈ T, j ∉ bad → (j, p) ∈ c.shared.1.sent ∧ (c.shared.1.counted j p.ctx).isSome) (z : c.shared.1.tally i p = 0) :
    Can (go i 0 (.inr (.go p))) c fun _ c' => c'.shared.1 = Board.opens { c.shared.1 with passed := insert (i, p) c.shared.1.passed }
      c.log.Corrupt (weightsOf table p) 0 p ∧ Later c.log c'.log ∧ (∀ j, c'.log.Corrupt j ↔ j ∈ bad) ∧
      ∀ j n t, c'.log.Started j n t → n < R ∧ ok t := by
  refine (can_go S hi (.inr (.go p)) (fun _ h => by cases h)).mono fun _ c' ⟨h1, h2, h3, h4⟩ => ⟨?_, h2 ▸ later_add _ _, h3, h4⟩
  have cl : c.shared.1.Closed c.log.Corrupt p := ⟨⟨by rw [S.set, e]; rfl, fun j hj => (full j ((S.honest e).1 hj).1 ((S.honest e).1 hj).2).1⟩,
    fun _ j hj => (full j ((S.honest e).1 hj).1 ((S.honest e).1 hj).2).2⟩
  rw [h1]; simp only [act, tested, Option.elim, Board.pass]
  rw [if_pos ⟨hp, cl⟩, if_pos ⟨(S.honest e).2 ⟨m, hi⟩, by rw [z, add_zero]⟩]
theorem can_fall (S : St ok c bad R k P) {i : ℕ} (hi : i ∉ bad) :
    Can (fall i) c fun _ c' => St ok c' (insert i bad) R k P ∧ Up c c' := by
  have n : ¬ c.log.Corrupt i := fun z => hi ((S.cor i).1 z)
  refine ⟨((), { c with log := c.log.add (.corrupt i) }), mem_lawWith_map.2 ⟨(some (), _), ?_, rfl⟩,
    { S with cor := fun j => ?_, runs := fun j r t h => S.runs j r t (by simpa [Log.Started, Log.add] using h) },
    { Up.refl c with log := later_add _ _ }⟩
  · rw [lawWith_call]; simp only [realHost, Model.answer]; rw [if_pos ⟨trivial, n⟩]; exact (PMF.mem_support_pure_iff ..).2 rfl
  · rw [mem_insert, ← S.cor]; simp [Log.Corrupt, Log.add]
theorem can_look (x : Ask) {r : x.Ans × Board × Pair} (h : r ∈ (fixed table (answer caps truth c.log.Corrupt none x c.shared)).support) :
    Can (look x) c fun a c' => a = some r.1 ∧ c' = { c with shared := r.2 } := by
  refine ⟨(some r.1, _), ?_, rfl, rfl⟩
  rw [look]; erw [lawWith_call]; simp only [realHost, Model.answer]
  rw [if_pos (by simp), Hop.fixed_map]; exact (PMF.mem_support_map_iff ..).2 ⟨r, h, rfl⟩
/-- A read shows a sum exactly when all honest parties have sent. -/
theorem can_read (S : St ok c bad R k P) {p : Place} (hp : p.isCheck = false) {T : Finset ℕ} (e : P.set p.name = some T) :
    Can (look (.read p)) c fun a c' => c' = c ∧ (a.join.isSome ↔ ∀ j ∈ T, j ∉ bad → (j, p) ∈ c.shared.1.sent) := by
  have iff : c.shared.1.Closed c.log.Corrupt p ↔ ∀ j ∈ T, j ∉ bad → (j, p) ∈ c.shared.1.sent :=
    ⟨fun z j a b => z.1.2 j ((S.honest e).2 ⟨a, b⟩), fun z => ⟨⟨by rw [S.set, e]; rfl, fun j hj =>
      z j ((S.honest e).1 hj).1 ((S.honest e).1 hj).2⟩, by simp [hp]⟩⟩
  by_cases cl : c.shared.1.Closed c.log.Corrupt p
  · exact (can_look (.read p) (r := (some (∑ j ∈ c.shared.1.honest c.log.Corrupt p.name, c.shared.1.message j p + c.shared.1.virtual p + 0), c.shared)) (by
      rw [show c.shared = (c.shared.1, c.shared.2) from rfl]; simp only [answer, if_pos cl]; exact (PMF.mem_support_pure_iff ..).2 rfl)).mono
      fun a c' ⟨h1, h2⟩ => ⟨h2, by rw [h1, ← iff]; simp [cl]⟩
  · exact (can_look (.read p) (r := (none, c.shared)) (by
      rw [show c.shared = (c.shared.1, c.shared.2) from rfl]; simp only [answer, if_neg cl]; exact (PMF.mem_support_pure_iff ..).2 rfl)).mono
      fun a c' ⟨h1, h2⟩ => ⟨h2, by rw [h1, ← iff]; simp [cl]⟩
end MoulinUnaided.Adaptive.Witness
