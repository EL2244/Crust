import MoulinHelped.Sealed.OnBytes.Keys.Witness.SignsBatch
import MoulinHelped.Sealed.OnBytes.Witness.RunFour
/-! # The deposit and four rounds at one process, on contexts that differ from the identifier of the key run -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Run.Later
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
set_option exponentiation.threshold 2100
variable {x : OutputShares}

theorem asks_opening (Q : Valued g h T₀ T) (x y z w) : asks g j (.hash (.opening x y z w)) = one := Q.hash _
theorem asks_context (Q : Valued g h T₀ T) (x y z w u) : asks g j (.hash (.context x y z w u)) = one := Q.hash _
theorem asks_deposit (Q : Valued g h T₀ T) (x y) : asks g j (.hash (.deposit x y)) = one := Q.hash _
/-- The request for four rounds on attempt 0 and the empty message. -/
def request : Bytes := encode [List.ofFn one, counted [0], [], [1]]
variable (key j x) in
/-- The signer has sent the step f as its message number n + 1 on the context one. -/
def Flies (f : Outgoing Tri OutputShares) (k : Next Tri) (n : ℕ) (a : Proc Tri) : Prop := Run.Flies key j x f k n a ∧ (a.phase 0).2 = one ∧ a.rid = one
theorem eval_aloud (Q : Valued g h T₀ T) {α} (p : Moulin.Proof.Box.X α) : eval (asks g j) (p.via fun z => want (.ora z)) = eval h p :=
  (eval_via ..).trans (congrArg (eval · p) (funext Q.ora))
theorem asks_padded (Q : Valued g h T₀ T) (m : j ∈ (tb key).signers) (n w y) :
    asks g j (.padded one (tb key).signers n w y) = leaves (tb key).signers n w j (y + sgn j) := by
  unfold asks Want.real; rw [eval_map, asks_pad (key := key) Q m]
theorem asks_verdict (Q : Valued g h T₀ T) (m : j ∈ (tb key).signers) (n y z) : asks g j (.verdict one (tb key).signers n y z) =
    decide (∀ k, Owns (tb key).signers n j k → (z k).2 + ((y + sgn j) k).2 = 0) := by
  unfold asks Want.real; rw [eval_map, asks_pad (key := key) Q m]
theorem eval_padded (Q : Valued g h T₀ T) (m : j ∈ (tb key).signers) {b : Phase Tri} {f k pre rest} (hr : a.rid = one) (ht : a.t = tb key) (hl : a.live = true) (hd : a.depth ≠ 0) (hp : (pool a.memory).isSome)
    (hx : b.own = x) (hb : b.transcript.task = tb key) (e : b.transcript.past = pre ++ { request := ([0], []), fast := true } :: rest) (u : ∀ r ∈ pre, r.request.1 = []) :
    ∃ a', eval (asks g j) (a.padded j 0 b one f fun r l => blank (k r l)) = some (.summed (told key j x f), a') ∧ Flies key j x f k pre.length a' := by
  unfold Proc.padded
  simp only [eval_bind, eval_pure]
  subst hx
  rw [ht, ev_want, asks_padded Q m, hb, attempts_at e u]
  exact ⟨_, rfl, ⟨rfl, hl, hd, by simpa [pool] using hp, by dsimp only; exact update_self .., ⟨b.party, b.transcript, b.own, (f, {}) :: b.log, some fun r l => blank (k r l), b.result⟩, pre, rest,
    by dsimp only; exact update_self .., rfl, rfl, rfl, hb, e, rfl, u⟩, by dsimp only; rw [update_self], hr⟩
/-- A reply in four rounds. -/
theorem sum_step (Q : Valued g h T₀ T) (R : Reads N key) (m : j ∈ (tb key).signers) {f k f' k'} {W : Sit → Message Tri} (F : Flies key j x f k n a) (u : n < 3)
    (lv : n = 0 ∨ liveIn f.step = 1) (sz : sizeOf (tb key) [0] f.step = wide n) (nr : ∀ v, f.step ≠ .release v) {y} (hy : y = cut (wide n) (∑ i ∈ (tb key).signers, (W i).sum))
    (e : eval h (asked (k { sum := y } 0)) = .send f' k')
    (hv : (∃ v, f'.step = .release v) → ∀ k, Owns (tb key).signers (wide n) j k → (y k).2 + (((f.body (additiveShares (tb key) j x)).sum + sgn j) k).2 = 0) :
    ∃ a', fed N g j l ar a (.online 0 (framed (tb key) (bf key n) W j)) = some (.summed (told key j x f'), a') ∧ Flies key j x f' k' (n + 1) a' := by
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
  simp only [zero_add, hb, hq, hp', hw, hh, eval_bind, ht, attempts_at past bare, sz, cy]
  rw [eval_aloud Q, asked_blank, e]
  have := eval_padded (a := a) (f := f') (k := k') (j := j) (pre := { sum := y } :: pre) (rest := rest)
    (b := { b with transcript := ⟨b.transcript.task, { sum := y } :: b.transcript.past⟩, wait := none }) Q m hr ht hl hd hp hx hk (by rw [past]; rfl)
    fun r c => (List.mem_cons.1 c).elim (fun w => w ▸ rfl) (bare r)
  obtain ⟨a', e', fl⟩ := this
  refine ⟨a', Eq.trans ?_ e', fl⟩
  rw [show blank (.send f' k') = .send f' fun r l => blank (k' r l) from rfl]
  dsimp only
  split_ifs with c
  · have u' := hv (by revert c; cases f'.step <;> simp)
    rw [eval_bind, ev_want, show asks g j (.verdict _ a.t.signers _ _ _) = true by
      rw [ht, attempts_at past bare, sz, cy, cx, asks_verdict Q m]; exact decide_eq_true u', if_neg (by simp), eval_bind, ev_want, asks_context Q]
  · rw [eval_bind, eval_pure, if_neg (by simp), eval_bind, ev_want, asks_context Q]
theorem reads_request (w) (ht : a.t = tb key) (hr : a.rid = one) : eval w (a.reads j N.form l (.sign 0 request)) =
    .fast 0 ⟨holding Tri Unit N.level (l.map (·.2.1)) key, (tb key).signers, [], .attempts [0]⟩ := by
  have dec : decodeParts request = some [List.ofFn one, counted [0], [], [1]] :=
    Byte.decode_encode _ (lt_of_lt_of_le (b := 2 ^ 10) (by decide +kernel) (Nat.pow_le_pow_right (by decide) (by decide)))
  simp only [Proc.reads, dec, ht, hr, eval_pure, show (tb key).afterCommit = tb key from rfl]
  rw [if_pos ⟨trivial, by decide +kernel, by decide⟩, if_pos trivial]; rfl
/-- The request for four rounds at a signer. -/
theorem fast_step (Q : Valued g h T₀ T) (m : j ∈ (tb key).signers) {own p f k} (S : Stand key n a) (E : Ready key j own p a.memory) (hk : p.key = key) (him : p.image 0 ≠ none)
    (hr : ⟨holding Tri Unit N.level (l.map (·.2.1)) key, (tb key).signers, [], .attempts [0]⟩ ∈ ar) (e : eval h (asked (fastSigning (tb key) j p [0] [])) = .send f k) :
    ∃ a', fed N g j l ar a (.sign 0 request) = some (.summed (told key j (own j) f), a') ∧ Flies key j (own j) f k 0 a' := by
  obtain ⟨x₀, b, hb, h0, h1, ow, ht, res⟩ := E
  have hp : pool a.memory = some (b, p) := by simp [pool, h0, res]
  have fr : Sessions.Fresh N.form.level l a.memory 1 (tb key) p.key p ⟨holding Tri Unit N.level (l.map (·.2.1)) key, (tb key).signers, [], .attempts [0]⟩ [0] :=
    ⟨h1, by rw [hk]; rfl, rfl, nofun, by decide, by simp, fun τ u => by obtain rfl := List.mem_singleton.1 u; exact him⟩
  rw [fed, reads_request _ S.task S.rid]
  unfold Proc.take; rw [if_neg (by simp [S.live])]; dsimp only
  rw [if_pos ⟨S.task ▸ m, hr⟩]
  unfold Proc.fast
  simp only [hp, zero_add, ht, fr, not_true, if_false, eval_bind]
  rw [eval_aloud Q, ev_want, asks_opening Q]
  erw [asked_blank, e]
  exact eval_padded (b := ⟨j, ⟨tb key, { request := ([0], []), fast := true } :: b.transcript.past⟩, b.own, [], none, none⟩) (pre := []) Q m S.rid S.task S.live
    (by simp [Proc.depth, hb]) (by simp [pool]) ow rfl rfl nofun
/-- The helper refuses the request and the replies. -/
theorem helper_refuses (m : j ∉ (tb key).signers) (S : Stand key n a) (h1 : a.memory.phases 1 = none) :
    fed N g j l ar a (.sign 0 request) = none ∧ ∀ y, fed N g j l ar a (.online 0 y) = none := by
  refine ⟨?_, fun y => ?_⟩
  · rw [fed, reads_request _ S.task S.rid]
    unfold Proc.take; rw [if_neg (by simp [S.live])]; dsimp only
    rw [if_neg fun u => m (S.task ▸ u.1)]; rfl
  · rw [fed]; simp only [Proc.reads, zero_add, h1, eval_pure]
    unfold Proc.take; split <;> rfl
theorem bytes_term (R : Reads N key) (S : Stand key 19 a) : a.bytes j N.form (if j ∈ a.t.signers then {} else { sum := cut (11664, 96) (dep j) }) 0 0 =
    if j ∈ (tb key).signers then [] else pack termForm help := by
  have len : a.past.length = 18 := by have := S.len; omega
  unfold Proc.bytes; rw [S.task]
  split_ifs with m
  · exact (R.deposit a.past j {} len).trans (if_pos m)
  · obtain rfl : j = ⟨2, by decide⟩ := by rw [signers_eq] at m; revert j; decide
    exact (R.deposit a.past _ { sum := help } len).trans (if_neg m)
/-- The deposit. -/
theorem deposit_eq (Q : Valued g h T₀ T) (R : Reads N key) {own p} (S : Stand key 19 a) (E : Ready key j own p a.memory) (hm : own j .macKeys = 0) :
    ∃ z a', eval (asks g j) (a.deposit j N.form) = some (.sealed z, a') ∧
      z.1.flatMap List.ofFn ++ z.2.1.flatMap List.ofFn ++ z.2.2 = zeros 272 ++ (if j ∈ (tb key).signers then [] else pack termForm help) ∧ Stand key 19 a' ∧
      Ready key j (fun i => update (own i) .part (cut (11664, 96) (dep i))) p a'.memory := by
  obtain ⟨x₀, b, hb, h0, h1, ow, ht, res⟩ := E
  have hp : pool a.memory = some (b, p) := by simp [pool, h0, res]
  have pd : Hop.eval (α := Vals) (asks g j) (want (.deposit a.rid one a.t.holders)) = dep j := by rw [S.task]; exact asks_dep Q
  have bn := bytes_term (j := j) R S
  generalize (if j ∈ (tb key).signers then [] else pack termForm help) = w at bn ⊢
  unfold Proc.deposit
  simp only [hp, eval_bind, eval_pure]
  rw [ev_want _ (.hash _), asks_deposit Q, pd, ht, ow, term_eq p hm, show taggers a.t a.depth = univ by rw [S.task, taggers_all], bn]
  exact ⟨_, _, rfl, asks_last Q .., ⟨S.task, S.live, S.rid, S.len⟩, x₀, { b with own := update (own j) .part (cut (11664, 96) (dep j)) }, hb,
    update_self (β := fun _ => Option (Phase Tri)) 0 _ a.memory.phases, by simp [h1], rfl, ht, res⟩
end MoulinHelped.Sealed.OnBytes.Run.Later
