import MoulinHelped.Sealed.OnBytes.Keys.Witness.SignsProc
/-! # Four rounds on a message of the network's choice, at one process -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Run.Filing
open Classical Finset Function Common Common.Threshold MoulinMajority
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types holding Need Mac Memory Out In Batch Phase hear send asked proceed share Shares)
open MoulinHelped.ByteMove.Two (Tri Sit tb commonOf privateOf zeros handOf listOf Has ownOf outOf Early' Late')
open MoulinHelped.Witness (servedW servedLog EveryL)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Linking (Follows Shaped passAt)
open MoulinHelped.Sealed.OnBytes.Keys.Making.Seen (Valued hashed one partsB)
variable {N : Setting Tri Unit} {key : KeyInfo} {g : (z : Oracle Tri) → Oracle.Ans Tri z} {h : Oracles} {T₀ T : Table Tri} {j : Sit} {l : Shares Tri}
  {a : Proc Tri} {n : ℕ} {β : Type} {B : ℕ → Sit → Message Tri} {ar : List (Request (types Tri Unit))}
open MoulinHelped.Sealed.OnBytes.Run.Later
set_option exponentiation.threshold 2100
variable {x : OutputShares} {msg : Bytes}

variable (key j x) in
/-- The signer has sent the step f as its message number n + 1 on msg, and waits with k. -/
def Sent (msg : Bytes) (f : Outgoing Tri OutputShares) (k : Next Tri) (n : ℕ) (a : Proc Tri) : Prop := a.t = tb key ∧ a.live = true ∧ a.depth ≠ 0 ∧
  (pool a.memory).isSome ∧ a.quick 0 = some (f.body (additiveShares (tb key) j x)).sum ∧
  ∃ b pre rest, a.memory.phases 1 = some b ∧ b.wait = some (fun r l => blank (k r l)) ∧ b.log.head? = some (f, {}) ∧ b.own = x ∧ b.transcript.task = tb key ∧
    b.transcript.past = pre ++ { request := ([0], msg), fast := true } :: rest ∧ pre.length = n ∧ ∀ r ∈ pre, r.request.1 = []
theorem attempts_at {b : Phase Tri} {pre rest} (e : b.transcript.past = pre ++ { request := ([0], msg), fast := true } :: rest) (u : ∀ r ∈ pre, r.request.1 = []) :
    attemptsOf b = [0] := by
  rw [attemptsOf, e, List.find?_append, List.find?_eq_none.2 fun r m => by simp [u r m]]; rfl
theorem Sent.phased {f k n} (h : Sent key j x msg f k n a) (u : n = 0 ∨ liveIn f.step = 1) : Phased key (faceOf a.memory 1) n := by
  obtain ⟨-, -, -, -, -, b, pre, rest, hb, -, hl, -, ht, hp, rfl, bare⟩ := h
  have fc : faceOf a.memory 1 = ⟨tb key, pre ++ { request := ([0], msg), fast := true } :: rest, f.step, f.echo, f.lists, f.spread⟩ := by simp only [faceOf, faceAt, hb, hl, ht, hp]
  have d : (faceOf a.memory 1).depth = pre.length := by
    rw [fc, Face.depth, List.findIdx_append, List.findIdx_eq_length.2 fun r m => by simp [bare r m]]; simp [List.findIdx_cons]
  intro i
  unfold linkOf; dsimp only
  rw [d, if_pos (by rw [fc]; simp)]
  refine ⟨by rw [fc], ?_⟩
  rw [fc]
  simp only [Link.fields, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero, List.length_singleton, one_ne_zero, if_false, if_true]
  show (fastRounds (tb key) 1 (liveIn f.step)).getD (pre.length - 0) [] = _
  rcases u with u | u <;> rw [u] <;> rfl
variable (key j x) in
def Flies (msg : Bytes) (f : Outgoing Tri OutputShares) (k : Next Tri) (n : ℕ) (a : Proc Tri) : Prop := Sent key j x msg f k n a ∧ (a.phase 0).2 = one ∧ a.rid = one
theorem eval_padded (Q : Valued g h T₀ T) (m : j ∈ (tb key).signers) {b : Phase Tri} {f k pre rest} (hr : a.rid = one) (ht : a.t = tb key) (hl : a.live = true) (hd : a.depth ≠ 0) (hp : (pool a.memory).isSome)
    (hx : b.own = x) (hb : b.transcript.task = tb key) (e : b.transcript.past = pre ++ { request := ([0], msg), fast := true } :: rest) (u : ∀ r ∈ pre, r.request.1 = []) :
    ∃ a', eval (asks g j) (a.padded j 0 b one f fun r l => blank (k r l)) = some (.summed (told key j x f), a') ∧ Filing.Flies key j x msg f k pre.length a' := by
  unfold Proc.padded
  simp only [eval_bind, eval_pure]
  subst hx
  rw [ht, ev_want, Later.asks_padded Q m, hb, Filing.attempts_at e u]
  exact ⟨_, rfl, ⟨rfl, hl, hd, by simpa [pool] using hp, by dsimp only; exact update_self .., ⟨b.party, b.transcript, b.own, (f, {}) :: b.log, some fun r l => blank (k r l), b.result⟩, pre, rest,
    by dsimp only; exact update_self .., rfl, rfl, rfl, hb, e, rfl, u⟩, by dsimp only; rw [update_self], hr⟩
/-- A reply in four rounds. -/
theorem sum_step (Q : Valued g h T₀ T) (R : Reads N key) (m : j ∈ (tb key).signers) {f k f' k'} {W : Sit → Message Tri} (F : Filing.Flies key j x msg f k n a) (u : n < 3)
    (lv : n = 0 ∨ liveIn f.step = 1) (sz : sizeOf (tb key) [0] f.step = wide n) (nr : ∀ v, f.step ≠ .release v) {y} (hy : y = cut (wide n) (∑ i ∈ (tb key).signers, (W i).sum))
    (e : eval h (asked (k { sum := y } 0)) = .send f' k')
    (hv : (∃ v, f'.step = .release v) → ∀ k, Owns (tb key).signers (wide n) j k → (y k).2 + (((f.body (additiveShares (tb key) j x)).sum + sgn j) k).2 = 0) :
    ∃ a', fed N g j l ar a (.online 0 (framed (tb key) (bf key n) W j)) = some (.summed (told key j x f'), a') ∧ Filing.Flies key j x msg f' k' (n + 1) a' := by
  have ph := F.1.phased lv
  obtain ⟨⟨ht, hl, hd, hp, hq, b, pre, rest, hb, hw, hh, hx, hk, past, rfl, bare⟩, cx, hr⟩ := F
  obtain ⟨⟨b₀, p⟩, hp'⟩ := Option.isSome_iff_exists.1 hp
  have fc : faceOf a.memory 1 = faceAt b := by simp only [faceOf, hb]
  have st : (faceAt b).step = f.step := by simp only [faceAt, hh]
  have rd' : eval (asks g j) (a.reads j N.form l (.online 0 (framed (tb key) (bf key pre.length) W j))) = .sum 0 y := by
    simp only [Proc.reads, zero_add, hb, hw, hh, hq, Option.isSome_some, if_true, st, eval_pure, R.frame' _ _ _ u]
    rw [if_neg (by revert nr; cases f.step <;> simp), show N.form.wire = N.wire from rfl, R.sum _ _ W j (fc ▸ ph) u, ← hy]; rfl
  have cy : cut (wide pre.length) y = y := by rw [hy]; funext c; simp only [cut]; split_ifs <;> rfl
  rw [fed, rd']
  unfold Proc.take; rw [if_neg (by simp [hl])]; dsimp only
  unfold Proc.sum
  simp only [zero_add, hb, hq, hp', hw, hh, eval_bind, ht, Filing.attempts_at past bare, sz, cy]
  rw [Later.eval_aloud Q, asked_blank, e]
  have := Filing.eval_padded (a := a) (f := f') (k := k') (j := j) (pre := { sum := y } :: pre) (rest := rest)
    (b := { b with transcript := ⟨b.transcript.task, { sum := y } :: b.transcript.past⟩, wait := none }) Q m hr ht hl hd hp hx hk (by rw [past]; rfl)
    fun r c => (List.mem_cons.1 c).elim (fun w => w ▸ rfl) (bare r)
  obtain ⟨a', e', fl⟩ := this
  refine ⟨a', Eq.trans ?_ e', fl⟩
  rw [show blank (.send f' k') = .send f' fun r l => blank (k' r l) from rfl]
  dsimp only
  split_ifs with c
  · have u' := hv (by revert c; cases f'.step <;> simp)
    rw [eval_bind, ev_want, show asks g j (.verdict _ a.t.signers _ _ _) = true by
      rw [ht, Filing.attempts_at past bare, sz, cy, cx, Later.asks_verdict Q m]; exact decide_eq_true u', if_neg (by simp), eval_bind, ev_want, Later.asks_context Q]
  · rw [eval_bind, eval_pure, if_neg (by simp), eval_bind, ev_want, Later.asks_context Q]
theorem opens_alike (p : ReadyBatch) : eval Chain.table (asked (fastSigning (tb key) j p [0] msg)) = eval Chain.table (asked (fastSigning (tb key) j p [0] [])) := by
  unfold fastSigning; rfl
theorem fast_step (Q : Valued g h T₀ T) (m : j ∈ (tb key).signers) {own p f k} (S : Later.Stand key n a) (E : Ready key j own p a.memory) (hk : p.key = key) (him : p.image 0 ≠ none)
    (hr : ⟨holding Tri Unit N.level (l.map (·.2.1)) key, (tb key).signers, msg, .attempts [0]⟩ ∈ ar) (e : eval h (asked (fastSigning (tb key) j p [0] msg)) = .send f k) :
    ∃ a', eval (asks g j) (a.take j N.form l ar (.fast 0 ⟨holding Tri Unit N.level (l.map (·.2.1)) key, (tb key).signers, msg, .attempts [0]⟩)) = some (.summed (told key j (own j) f), a') ∧
      Filing.Flies key j (own j) msg f k 0 a' := by
  obtain ⟨x₀, b, hb, h0, h1, ow, ht, res⟩ := E
  have hp : pool a.memory = some (b, p) := by simp [pool, h0, res]
  have fr : Sessions.Fresh N.form.level l a.memory 1 (tb key) p.key p ⟨holding Tri Unit N.level (l.map (·.2.1)) key, (tb key).signers, msg, .attempts [0]⟩ [0] :=
    ⟨h1, by rw [hk]; rfl, rfl, nofun, by decide, by simp, fun τ u => by obtain rfl := List.mem_singleton.1 u; exact him⟩
  unfold Proc.take; rw [if_neg (by simp [S.live])]; dsimp only
  rw [if_pos ⟨S.task ▸ m, hr⟩]
  unfold Proc.fast
  simp only [hp, zero_add, ht, fr, not_true, if_false, eval_bind]
  rw [Later.eval_aloud Q, ev_want, Later.asks_opening Q]
  erw [asked_blank, e]
  exact Filing.eval_padded (b := ⟨j, ⟨tb key, { request := ([0], msg), fast := true } :: b.transcript.past⟩, b.own, [], none, none⟩) (pre := []) Q m S.rid S.task S.live
    (by simp [Proc.depth, hb]) (by simp [pool]) ow rfl rfl nofun
variable {v : Sit → Vals} {U : Sequel}
variable (key v U) in
/-- The process before step n. The helper takes no step of the phase. -/
def Ahead (msg : Bytes) (n : ℕ) (j : Sit) (a : Proc Tri) : Prop := if n ≤ 19 then a.age = n ∧ Later.St key v U n j a else
  if j ∈ (tb key).signers then a.age = n ∧ Filing.Flies key j (U.x key v j) msg (U.f (n - 20) j) (U.k (n - 20) j) (n - 20) a else Later.Stand key 19 a ∧ a.memory.phases 1 = none
/-- One step: the process takes the input, or the helper refuses it. No step fails. -/
theorem Ahead.step (ok : U.Ok key v) (home : key.committee = 0) (Q : Valued g Chain.table T₀ U.T) (hn : n < 23) (adm : Admits j l (tb key)) (sh : share l (tb key) j = some (v j))
    (hr : n = 19 → ⟨holding Tri Unit N.level (l.map (·.2.1)) key, (tb key).signers, msg, .attempts [0]⟩ ∈ ar) (u : Ahead key v U msg n j a) :
    let z : Input Tri Unit := if n = 19 then .fast 0 ⟨holding Tri Unit N.level (l.map (·.2.1)) key, (tb key).signers, msg, .attempts [0]⟩ else eval (asks g j) (a.reads j N.form l (U.feed key n j))
    a.t = tb key ∧ (∀ w, a.falls j N.form z w = false) ∧
    if 19 ≤ n ∧ j ∉ (tb key).signers then eval (asks g j) (a.take j N.form l ar z) = none ∧ Ahead key v U msg (n + 1) j a else
      ∃ y b, eval (asks g j) (a.take j N.form l ar z) = some (y, b) ∧ b.t = tb key ∧ b.rid = one ∧ b.depth ≠ 0 ∧ a.age = n ∧ Ahead key v U msg (n + 1) j { b with age := a.age + 1 } ∧
        let w := printed j N.form (faceOf b.memory (U.feed key n j).slot) y
        (n = 18 → w = .octets (zeros 272 ++ if j ∈ (tb key).signers then [] else pack termForm help)) ∧ (n = 19 → w = .octets (pack [(true, 1536)] (U.W 0 j).sum)) ∧
        (n = 22 → w = .octets (pack [(false, 1280)] (U.W 3 j).sum)) := by
  intro z
  by_cases c₁ : n < 19
  · have b : Before key v U n j a := (if_pos c₁.le).mpr ((if_pos c₁.le).mp u)
    obtain ⟨a₁, a₂, a₃⟩ := b.step (N := N) (l := l) (ar := ar) ok home Q hn adm sh fun e => by omega
    rw [show z = _ from if_neg c₁.ne]
    rw [if_neg (by omega)] at a₃ ⊢
    obtain ⟨y, b, e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := a₃
    exact ⟨a₁, a₂, y, b, e₁, e₂, e₃, e₄, e₅, (if_pos (by omega)).mpr ((if_pos (by omega)).mp e₆), e₇⟩
  have R := formats N key home
  have V := ok.four
  have out {n} {b : Proc Tri} (u : n < 4) (F : Filing.Flies key j (U.x key v j) msg (U.f n j) (U.k n j) n b) :
      printed j N.form (faceOf b.memory 1) (.summed (told key j (U.x key v j) (U.f n j))) = .octets (body (phaseAt (tb key) n j) (U.W n j) [] 0) :=
    congrArg Word.octets ((R.clear _ n _ j (F.1.phased (V.live n u j)) u).trans (by rw [V.word n j]))
  by_cases c₂ : n = 19
  · subst c₂
    obtain ⟨ag, st⟩ := (if_pos le_rfl).mp u
    have s₁ : Later.Stand key 19 a := st.1
    have s₂ : Ready key j (U.x key v) U.p a.memory := st.2
    have no : a.memory.phases 1 = none := let ⟨_, _, _, _, u, _⟩ := s₂; u
    rw [show z = _ from if_pos rfl]
    refine ⟨s₁.task, fun _ => rfl, ?_⟩
    by_cases m : j ∈ (tb key).signers
    · obtain ⟨b, e, F⟩ := Filing.fast_step (N := N) (l := l) (ar := ar) Q m s₁ s₂ ok.named ok.image (hr rfl) ((opens_alike _).trans (V.first j))
      rw [if_neg fun z => z.2 m]
      exact ⟨_, b, e, F.1.1, F.2.2, F.1.2.2.1, ag, (if_neg (by decide)).mpr ((if_pos m).mpr ⟨congrArg (· + 1) ag, F⟩), nofun,
        fun _ => (out (by decide) F).trans (by rw [R.first' _ _ m]), nofun⟩
    · rw [if_pos ⟨le_rfl, m⟩]
      refine ⟨?_, (if_neg (by decide)).mpr ((if_neg m).mpr ⟨s₁, no⟩)⟩
      unfold Proc.take; rw [if_neg (by simp [s₁.live])]; dsimp only
      rw [if_neg fun u => m (s₁.task ▸ u.1)]; rfl
  rw [show z = _ from if_neg c₂]
  unfold Sequel.feed
  rw [if_neg c₁]
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 20 := ⟨n - 20, by omega⟩
  rw [if_neg c₂, Nat.add_sub_cancel]
  have u := (if_neg (by omega)).mp u
  by_cases m : j ∈ (tb key).signers
  · obtain ⟨ag, F⟩ := (if_pos m).mp u
    rw [Nat.add_sub_cancel] at F
    have lt : n < 3 := by omega
    obtain ⟨b, e, F'⟩ := Filing.sum_step (N := N) (l := l) (ar := ar) (W := U.W n) Q R m F lt (V.live n (by omega) j) (V.size n lt j) (V.more n lt j) rfl (V.next n lt j) (V.verdict n lt j m)
    rw [if_neg fun z => z.2 m]
    refine ⟨F.1.1, not_falls _ fun _ _ z => by cases z; exact .inl (by rw [F.1.2.2.2.2.1]; rfl), _, b, e, F'.1.1, F'.2.2, F'.1.2.2.1, ag,
      (if_neg (by omega)).mpr ((if_pos m).mpr ⟨congrArg (· + 1) ag, by rw [show n + 20 + 1 - 20 = n + 1 by omega]; exact F'⟩), by omega, by omega, fun z => ?_⟩
    obtain rfl : n = 2 := by omega
    exact (out (by decide) F').trans (by rw [R.fourth _ _ m])
  · obtain ⟨s₁, no⟩ := (if_neg m).mp u
    rw [if_pos ⟨by omega, m⟩]
    exact ⟨s₁.task, not_falls _ fun _ _ z => by cases z; exact .inr no, (Later.helper_refuses m s₁ no).2 _, (if_neg (by omega)).mpr ((if_neg m).mpr ⟨s₁, no⟩)⟩
attribute [local irreducible] pickOffset least in
theorem signed (ok : U.Ok key v) : eval Chain.table (Keys.Making.finish (tb key) key msg (fun j => zeros 272 ++ if j ∈ (tb key).signers then [] else pack termForm help) (fun i => pack [(true, 1536)] (U.W 0 i).sum) fun i => pack [(false, 1280)] (U.W 3 i).sum) =
    some (signature key) := by
  rw [← Later.signed ok]; unfold Keys.Making.finish
  simp only [eval_bind, eval_pure, Fast.Witness.steer_const Chain.table fun _ => rfl]
end MoulinHelped.Sealed.OnBytes.Run.Filing
