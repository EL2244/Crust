import MoulinHelped.Sealed.OnBytes.Witness.RunAsks
import MoulinHelped.Proof.ByteEncode
/-! # Four rounds at one process -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold MoulinMajority
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types holding Need Mac Memory Out In Batch Phase hear send asked proceed share Shares)
open MoulinHelped.ByteMove.Two (Tri Sit tb commonOf privateOf zeros handOf listOf Has ownOf outOf Early' Late')
open MoulinHelped.Witness (servedW servedLog EveryL)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {N : Setting Tri Unit} {key : KeyInfo} {g : (z : Oracle Tri) → Oracle.Ans Tri z} {h : Oracles} {T : Table Tri} {j : Sit} {l : Shares Tri}
  {a : Proc Tri} {n : ℕ} {β : Type}

set_option exponentiation.threshold 2100
variable {ar : List (Request (types Tri Unit))} {x : OutputShares}
/-- The count of challenges that a link reads from its step. -/
def liveIn : Step → ℕ | .testValue y => (List.range 32).countP (y · ≠ none) | .accept y | .release y => (List.range 32).countP (y · ≠ none) | _ => 0
variable (key j x) in
/-- The signer has sent the step f as its message number n + 1, and waits with k. -/
def Flies (f : Outgoing Tri OutputShares) (k : Next Tri) (n : ℕ) (a : Proc Tri) : Prop := a.t = tb key ∧ a.live = true ∧ a.depth ≠ 0 ∧
  (pool a.memory).isSome ∧ a.quick 0 = some (f.body (additiveShares (tb key) j x)).sum ∧
  ∃ b pre rest, a.memory.phases 1 = some b ∧ b.wait = some (fun r l => blank (k r l)) ∧ b.log.head? = some (f, {}) ∧ b.own = x ∧ b.transcript.task = tb key ∧
    b.transcript.past = pre ++ { request := ([0], []), fast := true } :: rest ∧ pre.length = n ∧ ∀ r ∈ pre, r.request.1 = []
theorem Flies.aged {f k n} (h : Flies key j x f k n a) (m : ℕ) : Flies key j x f k n { a with age := m } := h
theorem attempts_at {b : Phase Tri} {pre rest} (e : b.transcript.past = pre ++ { request := ([0], []), fast := true } :: rest) (u : ∀ r ∈ pre, r.request.1 = []) :
    attemptsOf b = [0] := by
  rw [attemptsOf, e, List.find?_append, List.find?_eq_none.2 fun r m => by simp [u r m]]; rfl
theorem Flies.phased {f k n} (h : Flies key j x f k n a) (u : n = 0 ∨ liveIn f.step = 1) : Phased key (faceOf a.memory 1) n := by
  obtain ⟨-, -, -, -, -, b, pre, rest, hb, -, hl, -, ht, hp, rfl, bare⟩ := h
  have fc : faceOf a.memory 1 = ⟨tb key, pre ++ { request := ([0], []), fast := true } :: rest, f.step, f.echo, f.lists, f.spread⟩ := by simp only [faceOf, faceAt, hb, hl, ht, hp]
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
theorem eval_aloud (Q : Quiet g h T) {α} (p : Moulin.Proof.Box.X α) : eval (asks g j) (p.via fun z => want (.ora z)) = eval h p :=
  (eval_via ..).trans (congrArg (eval · p) (funext Q.ora))
theorem asks_padded (Q : Quiet g h T) (m : j ∈ (tb key).signers) (v n w y) :
    asks g j (.padded v (tb key).signers n w y) = leaves (tb key).signers n w j (y + sgn j) := by
  unfold asks Want.real; rw [eval_map, asks_pad (key := key) Q v m]
theorem asks_verdict (Q : Quiet g h T) (m : j ∈ (tb key).signers) (v n y z) : asks g j (.verdict v (tb key).signers n y z) =
    decide (∀ k, Owns (tb key).signers n j k → (z k).2 + ((y + sgn j) k).2 = 0) := by
  unfold asks Want.real; rw [eval_map, asks_pad (key := key) Q v m]
variable (key j x) in
/-- What the signer sends for the step f. -/
def told (f : Outgoing Tri OutputShares) : Vals :=
  leaves (tb key).signers (sizeOf (tb key) [0] f.step) (f.step matches .accept _) j ((f.body (additiveShares (tb key) j x)).sum + sgn j)
theorem eval_padded (Q : Quiet g h T) (m : j ∈ (tb key).signers) {b : Phase Tri} {v f k pre rest} (ht : a.t = tb key) (hl : a.live = true) (hd : a.depth ≠ 0) (hp : (pool a.memory).isSome)
    (hx : b.own = x) (hb : b.transcript.task = tb key) (e : b.transcript.past = pre ++ { request := ([0], []), fast := true } :: rest) (u : ∀ r ∈ pre, r.request.1 = []) :
    ∃ a', eval (asks g j) (a.padded j 0 b v f fun r l => blank (k r l)) = some (.summed (told key j x f), a') ∧ Flies key j x f k pre.length a' := by
  unfold Proc.padded
  simp only [eval_bind, eval_pure]
  subst hx
  rw [ht, ev_want, asks_padded Q m, hb, attempts_at e u]
  exact ⟨_, rfl, rfl, hl, hd, by simpa [pool] using hp, by dsimp only; exact update_self .., ⟨b.party, b.transcript, b.own, (f, {}) :: b.log, some fun r l => blank (k r l), b.result⟩, pre, rest,
    by dsimp only; exact update_self .., rfl, rfl, rfl, hb, e, rfl, u⟩
/-- A reply in four rounds. -/
theorem sum_step (Q : Quiet g h T) (R : Reads N key) (m : j ∈ (tb key).signers) {f k f' k'} {W : Sit → Message Tri} (F : Flies key j x f k n a) (u : n < 3)
    (lv : n = 0 ∨ liveIn f.step = 1) (sz : sizeOf (tb key) [0] f.step = wide n) (nr : ∀ v, f.step ≠ .release v) {y} (hy : y = cut (wide n) (∑ i ∈ (tb key).signers, (W i).sum))
    (e : eval h (asked (k { sum := y } 0)) = .send f' k')
    (hv : (∃ v, f'.step = .release v) → ∀ k, Owns (tb key).signers (wide n) j k → (y k).2 + (((f.body (additiveShares (tb key) j x)).sum + sgn j) k).2 = 0) :
    ∃ a', fed N g j l ar a (.online 0 (framed (tb key) (bf key n) W j)) = some (.summed (told key j x f'), a') ∧ Flies key j x f' k' (n + 1) a' := by
  have ph := F.phased lv
  obtain ⟨ht, hl, hd, hp, hq, b, pre, rest, hb, hw, hh, hx, hk, past, rfl, bare⟩ := F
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
  have := fun v => eval_padded (a := a) (f := f') (k := k') (j := j) (pre := { sum := y } :: pre) (rest := rest)
    (b := { b with transcript := ⟨b.transcript.task, { sum := y } :: b.transcript.past⟩, wait := none }) (v := v) Q m ht hl hd hp hx hk (by rw [past]; rfl)
    fun r c => (List.mem_cons.1 c).elim (fun w => w ▸ rfl) (bare r)
  obtain ⟨a', e', fl⟩ := this 0
  refine ⟨a', Eq.trans ?_ e', fl⟩
  rw [show blank (.send f' k') = .send f' fun r l => blank (k' r l) from rfl]
  dsimp only
  split_ifs with c
  · have u' := hv (by revert c; cases f'.step <;> simp)
    rw [eval_bind, ev_want, show asks g j (.verdict _ a.t.signers _ _ _) = true by
      rw [ht, attempts_at past bare, sz, cy, asks_verdict Q m]; exact decide_eq_true u', if_neg (by simp), eval_bind, ev_want, asks_hash Q]
  · rw [eval_bind, eval_pure, if_neg (by simp), eval_bind, ev_want, asks_hash Q]
theorem reads_request (w) (ht : a.t = tb key) (hr : a.rid = 0) : eval w (a.reads j N.form l (.sign 0 (encode [zeros 64, counted [0], [], [1]]))) =
    .fast 0 ⟨holding Tri Unit N.level (l.map (·.2.1)) key, (tb key).signers, [], .attempts [0]⟩ := by
  have dec : decodeParts (encode [zeros 64, counted [0], [], [1]]) = some [zeros 64, counted [0], [], [1]] :=
    Byte.decode_encode _ (lt_of_lt_of_le (b := 2 ^ 10) (by decide +kernel) (Nat.pow_le_pow_right (by decide) (by decide)))
  simp only [Proc.reads, dec, ht, hr, eval_pure, show (tb key).afterCommit = tb key from rfl]
  rw [if_pos ⟨by decide +kernel, by decide +kernel, by decide⟩, if_pos trivial]; rfl
/-- The request for four rounds at a signer. -/
theorem fast_step (Q : Quiet g h T) (m : j ∈ (tb key).signers) {own p f k} (S : Stand key n a) (E : Ready key j own p a.memory) (hk : p.key = key) (him : p.image 0 ≠ none)
    (hr : ⟨holding Tri Unit N.level (l.map (·.2.1)) key, (tb key).signers, [], .attempts [0]⟩ ∈ ar) (e : eval h (asked (fastSigning (tb key) j p [0] [])) = .send f k) :
    ∃ a', fed N g j l ar a (.sign 0 (encode [zeros 64, counted [0], [], [1]])) = some (.summed (told key j (own j) f), a') ∧ Flies key j (own j) f k 0 a' := by
  obtain ⟨x₀, b, hb, h0, h1, ow, ht, res⟩ := E
  have hp : pool a.memory = some (b, p) := by simp [pool, h0, res]
  have fr : Sessions.Fresh N.form.level l a.memory 1 (tb key) p.key p ⟨holding Tri Unit N.level (l.map (·.2.1)) key, (tb key).signers, [], .attempts [0]⟩ [0] :=
    ⟨h1, by rw [hk]; rfl, rfl, nofun, by decide, by simp, fun τ u => by obtain rfl := List.mem_singleton.1 u; exact him⟩
  rw [fed, reads_request _ S.task S.rid]
  unfold Proc.take; rw [if_neg (by simp [S.live])]; dsimp only
  rw [if_pos ⟨S.task ▸ m, hr⟩]
  unfold Proc.fast
  simp only [hp, zero_add, ht, fr, not_true, if_false, eval_bind]
  rw [eval_aloud Q]
  erw [asked_blank, e]
  exact eval_padded (b := ⟨j, ⟨tb key, { request := ([0], []), fast := true } :: b.transcript.past⟩, b.own, [], none, none⟩) (pre := []) Q m S.task S.live
    (by simp [Proc.depth, hb]) (by simp [pool]) ow rfl rfl nofun
/-- The helper refuses the request and the replies. -/
theorem helper_refuses (m : j ∉ (tb key).signers) (S : Stand key n a) (h1 : a.memory.phases 1 = none) :
    fed N g j l ar a (.sign 0 (encode [zeros 64, counted [0], [], [1]])) = none ∧ ∀ y, fed N g j l ar a (.online 0 y) = none := by
  refine ⟨?_, fun y => ?_⟩
  · rw [fed, reads_request _ S.task S.rid]
    unfold Proc.take; rw [if_neg (by simp [S.live])]; dsimp only
    rw [if_neg fun u => m (S.task ▸ u.1)]; rfl
  · rw [fed]; simp only [Proc.reads, zero_add, h1, eval_pure]
    unfold Proc.take; split <;> rfl
/-- No step of the run fails. -/
theorem not_falls (w) {y : Feed} (u : ∀ k z, y = .online k z → (a.quick k).isSome ∨ a.memory.phases (k + 1) = none) (v) :
    a.falls j N.form (eval w (a.reads j N.form l y)) v = false := by
  have : ∀ k x t, eval w (a.reads j N.form l y) ≠ .online k x t := fun k x t => by
    cases y with
    | reply y => simp only [Proc.reads]; split_ifs <;> simp only [eval_bind, eval_pure] <;> (try split) <;> nofun
    | handed y => simp only [Proc.reads, eval_pure]; split_ifs <;> nofun
    | stop => simp only [Proc.reads, eval_pure]; split_ifs <;> nofun
    | sign k y => simp only [Proc.reads, eval_pure]; split <;> (try split_ifs) <;> nofun
    | online k' y =>
      simp only [Proc.reads, eval_pure]
      rcases u k' y rfl with c | c
      · split
        · nofun
        · split
          · rw [if_pos c]; split_ifs
            · nofun
            · cases N.form.wire.sum _ _ _ _ <;> nofun
          · nofun
      · rw [c]; nofun
  generalize eval w (a.reads j N.form l y) = z at this
  cases z <;> first | rfl | exact (this _ _ _ rfl).elim
theorem term_eq {o : OutputShares} (p) (hm : o .macKeys = 0) : depositShare (tb key) j p (update o .pad (dep j)) = cut (11664, 96) (dep j) := by
  rw [depositShare, deposited_zero p (by rw [update_of_ne (show Output.macKeys ≠ .pad from nofun)]; exact hm), smul_zero, zero_add, update_self,
    show #(tb key).signers = 2 by rw [signers_eq]; decide, show (tb key).attempts = 4 from rfl]
/-- The term of the helper. -/
def help : Vals := cut (11664, 96) (dep ⟨2, by decide⟩)
theorem help_shown : shutterOf help ≠ 0 := fun u => by simpa [shutterOf, help, cut, skip, dep, sgn, far] using congrArg (fun y : Vals => (y 1).1) u
theorem bytes_term (R : Reads N key) (S : Stand key 19 a) : a.bytes j N.form (if j ∈ a.t.signers then {} else { sum := cut (11664, 96) (dep j) }) 0 0 =
    if j ∈ (tb key).signers then [] else pack termForm help := by
  have len : a.past.length = 18 := by have := S.len; omega
  unfold Proc.bytes; rw [S.task]
  split_ifs with m
  · exact (R.deposit a.past j {} len).trans (if_pos m)
  · obtain rfl : j = ⟨2, by decide⟩ := by rw [signers_eq] at m; revert j; decide
    exact (R.deposit a.past _ { sum := help } len).trans (if_neg m)
/-- The deposit. -/
theorem deposit_eq (Q : Quiet g h T) (R : Reads N key) {own p} (S : Stand key 19 a) (E : Ready key j own p a.memory) (hm : own j .macKeys = 0) :
    ∃ z a', eval (asks g j) (a.deposit j N.form) = some (.sealed z, a') ∧
      z.1.flatMap List.ofFn ++ z.2.1.flatMap List.ofFn ++ z.2.2 = zeros 272 ++ (if j ∈ (tb key).signers then [] else pack termForm help) ∧ Stand key 19 a' ∧
      Ready key j (fun i => update (own i) .part (cut (11664, 96) (dep i))) p a'.memory := by
  obtain ⟨x₀, b, hb, h0, h1, ow, ht, res⟩ := E
  have hp : pool a.memory = some (b, p) := by simp [pool, h0, res]
  have pd (v) : Hop.eval (α := Vals) (asks g j) (want (.deposit a.rid v a.t.holders)) = dep j := by rw [S.task]; exact asks_dep Q _
  have bn := bytes_term (j := j) R S
  generalize (if j ∈ (tb key).signers then [] else pack termForm help) = w at bn ⊢
  unfold Proc.deposit
  simp only [hp, eval_bind, eval_pure]
  rw [pd, ht, ow, term_eq p hm, show taggers a.t a.depth = univ by rw [S.task, taggers_all], bn]
  exact ⟨_, _, rfl, asks_last Q .., ⟨S.task, S.live, S.rid, S.len⟩, x₀, { b with own := update (own j) .part (cut (11664, 96) (dep j)) }, hb,
    update_self (β := fun _ => Option (Phase Tri)) 0 _ a.memory.phases, by simp [h1], rfl, ht, res⟩
end MoulinHelped.Sealed.OnBytes.Run
