import MoulinHelped.Sealed.Witness.Late
import MoulinHelped.Witness.Fast.VerKeeper
/-! # Four rounds under the network -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Sealed.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types pairOf Memory Phase asked answered holding)
open MoulinHelped.Fast.Witness (zeroPick chOf_zero chOf pickAt)
open Shared.Games Moulin.Proof
variable {G : Setup} {V' α β : Type} {F : Form G V'} {o : Tables G} {st : Party G → Store G} {t : Task G} {i : Party G} {a : Proc G} {x : OutputShares}
  {K : Party G × Party G → Dig}

abbrev Next (G : Setup) := Broadcast G → (Party G → Vals) → PostCommit G Unit
def blank (p : PostCommit G Unit) : PostCommit G (Option ReadyBatch) := (fun _ => none) <$> p
theorem asked_blank (g : Oracles) (p : PostCommit G Unit) : eval g (asked (blank p)) = blank (eval g (asked p)) := by
  induction p with
  | ask z k ih =>
    rw [asked, eval_bind, ← ih]
    exact eval_bind g (answered z) fun y => asked (blank (k y))
  | _ => rfl
theorem eval_aloud (s) (p : Moulin.Proof.Box.X α) : eval (wants o i s) (p.via fun z => want (.ora z)) = eval (ora o) p := eval_via ..
theorem leaves_zero (s : Finset (Party G)) (n w i) : leaves s n w i 0 = 0 := funext fun k => by simp [leaves, cut]
theorem cut_zero (n) : cut n (0 : Vals) = 0 := funext fun k => by simp [cut]
theorem cut_leaves (s : Finset (Party G)) (n w i y) : cut n (leaves s n w i y) = leaves s n w i y := by rw [leaves, cut_cut, min_self, min_self]
theorem cut_gathered {s : Finset (Party G)} {n w} (z : Party G → Vals) {y : Vals} (hy : cut n y = y) :
    cut n (∑ j ∈ s, leaves s n w j (z j) + y) = ∑ j ∈ s, leaves s n w j (z j) + y := by
  rw [← cutL_apply, map_add, map_sum]; simp only [cutL_apply, cut_leaves, hy]
theorem sum_true {s : Finset (Party G)} {n} {z : Party G → Vals} {y : Vals} (h : ∑ j ∈ s, z j + y = 0) (hy : cut n y = y) :
    ∑ j ∈ s, leaves s n false j (z j) + y = 0 := by
  have e (j) : leaves s n false j (z j) = cutL n (z j) := by simp [leaves, cutL_apply]
  simp only [e]
  rw [← hy, ← cutL_apply, ← map_sum, ← map_add, h, map_zero]
theorem verdict_true {s : Finset (Party G)} {n} {z : Party G → Vals} {y : Vals} (h : ∑ j ∈ s, z j + y = 0) (hi : i ∈ s) (k) (own : Owns s n i k) :
    (cut n (∑ j ∈ s, leaves s n true j (z j) + y) k).2 + (z i k).2 = 0 := by
  have e (j) (m : j ∈ s.erase i) : (leaves s n true j (z j) k).2 = (z j k).2 := by
    have : ¬ Owns s n j k := fun u => ne_of_mem_erase m
      ((List.idxOf_inj ((mem_sort _).2 (mem_of_mem_erase m))).1 (u.2.symm.trans own.2))
    simp [leaves, cut, own.1, this]
  have := congrArg (fun v : Vals => (v k).2) h
  simp only [Pi.add_apply, Finset.sum_apply, Prod.snd_add, Prod.snd_sum, Pi.zero_apply, Prod.snd_zero] at this
  simp only [cut, if_pos own.1, Pi.add_apply, Finset.sum_apply, Prod.snd_add, Prod.snd_sum]
  rw [← add_sum_erase _ _ hi] at this ⊢
  rw [sum_congr rfl e, show (leaves s n true i (z i) k).2 = 0 by simp [leaves, cut, own]]
  linear_combination this
variable (t i x) in
/-- The signer has sent the step f as its message number n on the context v, and waits with k. -/
def Flies (f : Outgoing G OutputShares) (k : Next G) (n : ℕ) (v : Dig) (d : ℕ → Moulin.Fp) (a : Proc G) : Prop := a.t = t ∧ a.live = true ∧ a.depth ≠ 0 ∧ ready a.memory ∧
  ((∃ y ∈ pool a.memory, y.2.maskedKey = d) ∧ (a.phase 0).2 = v) ∧ a.quick 0 = some (f.body (additiveShares t i x)).sum ∧
  ∃ b, a.memory.phases 1 = some b ∧ b.wait = some (fun r l => blank (k r l)) ∧
    b.log.head? = some (f, {}) ∧ b.log.length = n ∧ b.own = x ∧ b.transcript.task = t ∧ attemptsOf b = [0]
theorem Flies.aged {f k n v d} (h : Flies t i x f k n v d a) (m : ℕ) : Flies t i x f k n v d { a with age := m } := h
theorem eval_padded (hK : Keyed K st) {b v f k d} (ht : a.t = t) (hl : a.live = true) (hd : a.depth ≠ 0) (hr : ready a.memory) (hp : ∃ y ∈ pool a.memory, y.2.maskedKey = d)
    (hx : b.own = x) (hb : b.transcript.task = t) (ha : attemptsOf b = [0]) :
    ∃ a', eval (wants o i (st i)) (a.padded i 0 b v f fun r l => blank (k r l)) =
      some (.summed (leaves t.signers (sizeOf t [0] f.step) (f.step matches .accept _) i ((f.body (additiveShares t i x)).sum + padAt o K v t.signers i)), a') ∧
      Flies t i x f k (b.log.length + 1) v d a' ∧ a'.rid = a.rid := by
  unfold Proc.padded
  simp only [eval_bind, ev_padded, eval_pure]
  subst ht hx
  rw [wants_padded hK, hb, ha]
  refine ⟨_, rfl, ⟨rfl, hl, hd, ?_, ⟨?_, by simp⟩, by dsimp only; exact update_self .., ⟨b.party, b.transcript, b.own, (f, {}) :: b.log, some fun r l => blank (k r l), b.result⟩,
    by dsimp only; exact update_self .., rfl, rfl, rfl, rfl, hb, ha⟩, rfl⟩
  · simpa [ready] using hr
  · obtain ⟨y, hy, e⟩ := hp
    exact ⟨y, by simpa [pool] using hy, e⟩
theorem take_sum (hK : Keyed K st) {l ar f k n v d y f' k' s s'} (h : Flies t i x f k n v d a) (hs : f.step = s)
    (e : eval (ora o) (asked (k { sum := cut (sizeOf t [0] s) y } 0)) = .send f' k') (hs' : f'.step = s')
    (hv : f'.step matches .release _ → ∀ k, Owns t.signers (sizeOf t [0] s) i k →
      (cut (sizeOf t [0] s) y k).2 + (((f.body (additiveShares t i x)).sum + padAt o K v t.signers i) k).2 = 0) :
    let v' : Dig := o (.inr (.hash (.context v s' d (cut (sizeOf t [0] s) y))))
    ∃ a', eval (wants o i (st i)) (a.take i F l ar (.sum 0 y)) =
      some (.summed (leaves t.signers (sizeOf t [0] f'.step) (f'.step matches .accept _) i ((f'.body (additiveShares t i x)).sum + padAt o K v' t.signers i)), a') ∧
      Flies t i x f' k' (n + 1) v' d a' ∧ a'.rid = a.rid := by
  subst hs hs'
  obtain ⟨ht, hl, hd, hr, ⟨⟨⟨b₀, p⟩, hp', rfl⟩, rfl⟩, hq, b, hb, hw, hh, rfl, hx, hk, ha⟩ := h
  replace hp' : pool a.memory = some (b₀, p) := hp'
  intro v'
  unfold Proc.take; rw [if_neg (by simp [hl])]; dsimp only
  unfold Proc.sum
  simp only [zero_add, hb, hq, hp', hw, hh, eval_bind, ht, ha]
  rw [eval_aloud, asked_blank, e]
  obtain ⟨a', e', fl⟩ := eval_padded (o := o) (a := a) (f := f') (k := k') (i := i)
    (b := { b with transcript := ⟨b.transcript.task, { sum := cut (sizeOf t [0] f.step) y } :: b.transcript.past⟩, wait := none })
    (v := v') hK ht hl hd hr ⟨_, hp', rfl⟩ hx hk (by rw [← ha]; simp [attemptsOf])
  refine ⟨a', Eq.trans ?_ e', fl⟩
  rw [show blank (.send f' k') = .send f' fun r l => blank (k' r l) from rfl]
  subst ht
  dsimp only
  split_ifs with u
  · have u' := hv (by revert u; cases f'.step <;> simp)
    rw [eval_bind, ev_verdict, wants_verdict hK, ha, if_neg (by simpa using u'), eval_bind, ev_hash, wants_hash]
  · rw [eval_bind, eval_pure, if_neg (by simp), eval_bind, ev_hash, wants_hash, ha]
theorem take_fast (hK : Keyed K st) {l ar b p r f k th} (hth : a.th = th) (ht : a.t = t) (hl : a.live = true) (hd : a.depth ≠ 0) (hp : pool a.memory = some (b, p))
    (hx : b.own = x) (hb : b.transcript.task = t) (hi : i ∈ t.signers) (hr : r ∈ ar) (aux : r.aux = .attempts [0]) (fr : Sessions.Fresh F.level l a.memory 1 t p.key p r [0])
    (e : eval (ora o) (asked (fastSigning t i p [0] r.msg)) = .send f k) : let v : Dig := o (.inr (.hash (.opening th true [0] r.msg)))
    ∃ a', eval (wants o i (st i)) (a.take i F l ar (.fast 0 r)) =
      some (.summed (leaves t.signers (sizeOf t [0] f.step) (f.step matches .accept _) i ((f.body (additiveShares t i x)).sum + padAt o K v t.signers i)), a') ∧
      Flies t i x f k 1 v p.maskedKey a' ∧ a'.rid = a.rid := by
  subst hth
  intro v
  unfold Proc.take; rw [if_neg (by simp [hl])]; dsimp only
  rw [if_pos ⟨ht ▸ hi, hr⟩]
  unfold Proc.fast
  simp only [aux, hp, zero_add, hb, fr, not_true, if_false, eval_bind, ev_hash, wants_hash]
  rw [eval_aloud]
  erw [asked_blank, e]
  exact eval_padded (b := ⟨i, ⟨t, { request := ([0], r.msg), fast := true } :: b.transcript.past⟩, b.own, [], none, none⟩) hK ht hl hd (by simp [ready])
    (by simp [pool]) hx rfl (by simp [attemptsOf])
theorem refuses_fast {g l ar r} (hi : i ∉ a.t.signers) : eval g (a.take i F l ar (.fast 0 r)) = none := by
  unfold Proc.take; by_cases u : a.live = true
  · rw [if_neg (by simp [u])]; dsimp only; rw [if_neg fun u => hi u.1]; rfl
  · rw [if_pos u]; rfl
theorem refuses_sum {g l ar y} (h : a.memory.phases 1 = none) : eval g (a.take i F l ar (.sum 0 y)) = none := by
  unfold Proc.take; by_cases u : a.live = true
  · rw [if_neg (by simp [u])]; dsimp only; unfold Proc.sum; simp only [zero_add, h]; rfl
  · rw [if_pos u]; rfl
theorem asked_first (g : Oracles) (p : ReadyBatch) (m) : ∃ mu, eval g (asked (fastSigning t i p [0] m)) =
    .send (sentW p.A [0] (p.on [0])) fun r _ => shortGv t i p [0] mu r.sum := by
  rw [short_eq]; exact ⟨_, (eval_bind ..).trans rfl⟩
attribute [local irreducible] pickOffset least in
theorem asked_second {g : Oracles} (hH : ∀ y, g (Box.Ora.h y) = Chain.full) (p : ReadyBatch) (mu w) : eval g (asked (shortGv t i p [0] mu w)) =
    .send (sentGv t p.maskedKey zeroPick [0] [0] w) fun r _ => shortAcc t i zeroPick [0] r.sum := by
  have c := chOf_zero g hH t.row p.A mu p w
  have l : [0].filter (zeroPick · ≠ none) = [0] := List.filter_cons_of_pos (by simp [zeroPick])
  rw [shortGv, asked, eval_bind, show eval g (answered (.offsets t.row p.A mu (tildes p [0] w))) = pickAt g t.row p.A mu (tildes p [0] w) from eval_map ..]
  generalize pickAt g t.row p.A mu (tildes p [0] w) = pick at c
  change eval g (asked (let live := [0].filter (chOf pick · ≠ none)
    if live ≠ [] then .send (sentGv t p.maskedKey (chOf pick) [0] live w) fun r _ => shortAcc t i (chOf pick) live r.sum else .fail)) = _
  rw [c]; dsimp only; rw [l, if_pos (List.cons_ne_nil _ _)]; rfl
theorem parts_cancel {L : OutputShares → Vals} (hL : IsLinearMap Twin L) {s : Finset (Party G)} {τ : Party G → Vals} {y : Vals} (h : ∑ j ∈ s, τ j + y = 0) :
    ∑ j ∈ s, L (Pi.single .part (τ j)) + L (Pi.single .part y) = 0 := by
  let φ : Vals →+ Vals := (hL.mk' L).toAddMonoidHom.comp (AddMonoidHom.single (fun _ : Output => Vals) .part)
  show ∑ j ∈ s, φ (τ j) + φ y = 0
  rw [← map_sum, ← map_add, h, map_zero]
theorem acc_part (j c live y) (hg : x .macKeys = 0) : ((sentAcc t i c live y).body x).sum = ((sentAcc t j c live y).body (Pi.single .part (x .part))).sum := by
  simp only [sentAcc, briefSent_sum]
  exact rows_congr fun τ _ => by rw [fieldAcc_congr t c live y τ (o' := Pi.single .part (x .part)) ⟨hg.trans (by simp), by simp⟩]
theorem shut_part (v y) (hg : x .macKeys = 0) (hn : x (.nonce 0) = 0) :
    ((sentShut t i zeroPick [0] v y).body x).sum = Brief.rows [0] (1280, 0) (shutter t [0] y (Pi.single .part (x .part))) := by
  simp only [sentShut, briefSent_sum]
  refine rows_congr fun τ hτ => ?_
  obtain rfl := List.mem_singleton.1 hτ
  have : lifted ((zeroPick 0).getD 0) 0 x = 0 := by
    rw [show (zeroPick 0).getD 0 = 0 from rfl, lifted_congr 0 0 (o' := 0) fun k => by rw [hn, Fast.Witness.scale_chal_zero, Fast.Witness.scale_chal_zero]; rfl]
    exact lifted_zero _ _ ⟨rfl, rfl⟩
  rw [fieldShut_eq, this, zero_add, shutter_congr t [0] y 0 (o' := Pi.single .part (x .part)) ⟨hg.trans (by simp), by simp⟩]
/-- One round: the signers take the sum and send their next message, and the others refuse. -/
theorem onward_ran (hK : Keyed K st) {c : Config (layered F)} {ar a tw} {x : Party G → OutputShares} (h : At c st ar t a tw) {f f' : Party G → _} {k k' : Party G → Next G}
    {n v d term f₀ k₀ w q s s'} (fl : ∀ i ∈ t.signers, Flies t i (x i) (f i) (k i) n v d (a i)) (off : ∀ i ∉ t.signers, (a i).memory.phases 1 = none ∧ ready (a i).memory)
    (hs : ∀ i, (f i).step = s) (hs' : ∀ i, (f' i).step = s')
    (e : ∀ i, eval (ora o) (asked (k i { sum := cut (sizeOf t [0] s) (gathered t term f₀ w) } 0)) = .send (f' i) (k' i))
    (hv : ∀ i ∈ t.signers, (f' i).step matches .release _ → ∀ k, Owns t.signers (sizeOf t [0] s) i k →
      (cut (sizeOf t [0] s) (gathered t term f₀ w) k).2 + ((((f i).body (additiveShares t i (x i))).sum + padAt o K v t.signers i) k).2 = 0)
    (e₀ : eval (ora o) (asked (k₀ { sum := gathered t term f₀ w } 0)) = q) :
    ∃ w' c' a' v', ran o (onward F t term (.send f₀ k₀, w)) c = ((gathered t term f₀ w, q, w'), c') ∧ c'.log.pub = c.log.pub ∧ At c' st ar t a' tw ∧
      (∀ i ∈ t.signers, Flies t i (x i) (f' i) (k' i) (n + 1) v' d (a' i) ∧
        (w' i).sum = leaves t.signers (sizeOf t [0] (f' i).step) ((f' i).step matches .accept _) i (((f' i).body (additiveShares t i (x i))).sum + padAt o K v' t.signers i)) ∧
      (∀ i ∉ t.signers, (a' i).memory.phases 1 = none ∧ ready (a' i).memory) ∧
      ∀ i ∈ t.signers, ages c'.log i (a i).rid = (a i).age :: ages c.log i (a i).rid := by
  have : Nonempty (Proc G) := ⟨{ t := t, source := (0, 0), nonce := 0 }⟩
  choose! b eb fb using fun i (u : i ∈ t.signers) => take_sum (F := F) (l := (st i).1) (ar := ar) hK (fl i u) (hs i) (e i) (hs' i) (hv i u)
  obtain ⟨c', r, p, at', ag⟩ := h.toSome o t.signers (fun _ => .sum 0 (gathered t term f₀ w)) _ b eb (fun i u => ⟨(fb i u).1.1, (fb i u).1.2.2.1⟩)
    fun i u => refuses_sum (off i u).1
  exact ⟨_, c', _, _, (ran_then o ((ran_lift o ..).trans (by rw [← e₀]))).trans ((ran_then o r).trans rfl), p, at',
    fun i u => ⟨by simp only [if_pos u]; exact (fb i u).1.aged _, by simp only [if_pos u]; rfl⟩, fun i u => by simp only [if_neg u]; exact off i u,
    fun i u => (fb i u).2 ▸ ag i u⟩
theorem take_false (hK : Keyed K st) {l ar f k n v d y f' k' place} (h : Flies t i x f k n v d a)
    (e : eval (ora o) (asked (k { sum := cut (sizeOf t [0] f.step) y } 0)) = .send f' k') (hv : f'.step matches .release _) (own : Owns t.signers (sizeOf t [0] f.step) i place)
    (ne : (cut (sizeOf t [0] f.step) y place).2 + (((f.body (additiveShares t i x)).sum + padAt o K v t.signers i) place).2 ≠ 0) :
    ∃ a', eval (wants o i (st i)) (a.take i F l ar (.sum 0 y)) = some (.summed 0, a') ∧ a'.t = t ∧ a'.depth ≠ 0 ∧ a'.rid = a.rid ∧
      ∃ b ∈ a'.memory.phases 1, b.log.length = n ∧ b.wait = none := by
  obtain ⟨ht, hl, hd, hr, ⟨⟨⟨b₀, p⟩, hp', rfl⟩, rfl⟩, hq, b, hb, hw, hh, rfl, hx, hk, ha⟩ := h
  replace hp' : pool a.memory = some (b₀, p) := hp'
  unfold Proc.take; rw [if_neg (by simp [hl])]; dsimp only
  unfold Proc.sum
  simp only [zero_add, hb, hq, hp', hw, hh, eval_bind, ht, ha]
  rw [eval_aloud, asked_blank, e, show blank (.send f' k') = .send f' fun r l => blank (k' r l) from rfl]
  subst ht
  dsimp only
  rw [if_pos (by revert hv; cases f'.step <;> simp), eval_bind, ev_verdict, wants_verdict hK, ha, if_pos (by simpa using ⟨place, own, by simpa using ne⟩)]
  exact ⟨_, rfl, rfl, hd, rfl, { b with transcript := _, wait := none }, by dsimp only; exact update_self .., rfl, rfl⟩
/-- The copy of a signer takes a false sum. -/
theorem probe_ran {c : Config (layered F)} {ar a tw q} (h : At c st ar t a tw) (hi : i.val ≠ 1) (hq : 2 ≤ q) (free : tw i q = none) {term f₀ k₀ w y b}
    (eb : eval (wants o i (st i)) ((a i).take i F (st i).1 ar (.sum 0 (gathered t term f₀ w + ofQ 1))) = some (y, b)) (bt : b.t = t) (bd : b.depth ≠ 0) (br : b.rid = (a i).rid) :
    ∃ c', ran o (probe F t term q (some i) (.send f₀ k₀, w)) c = ((), c') ∧ c'.log.pub = c.log.pub ∧
      At c' st ar t a (update tw i (update (tw i) q (some { b with age := (a i).age + 1 }))) ∧ (a i).age ∈ ages c'.log i (a i).rid ∧
      ∃ x, .step i 0 (.inr (.give q x)) (y, some (t, (a i).rid, (a i).age)) [] ∈ c'.log.events := by
  have off (d : Desk G V') (x) : ({ d with procs := update d.procs q x } : Desk G V').procs 0 = d.procs 0 := update_of_ne (by omega) ..
  have put {d : Desk G V'} {u : ℕ → Option (Proc G)} (e : ∀ p, 2 ≤ p → d.procs p = u p) (x p) (hp : 2 ≤ p) : update d.procs q x p = update u q x p := by
    by_cases v : p = q
    · subst v; simp
    · simp [v, e p hp]
  obtain ⟨c₁, e₁, l₁, s₁, a₁⟩ := h.aside (o := o) hi (.copy 0 q) (y := (.nothing, none))
    (d := { (c.state i).2 with procs := update (c.state i).2.procs q (some (a i)) })
    (by simp only [stepAt, Desk.step, eval_pure, h.spare i q hq, free, if_true, (h.state i).2.2]) ⟨(h.state i).2.1, (off (c.state i).2 _).trans (h.state i).2.2⟩ nofun
    (tw' := update tw i (update (tw i) q (some (a i)))) ⟨fun p hp => by rw [update_self]; exact put (h.spare i) _ p hp, fun _ u => by simp [u]⟩
  obtain ⟨c₂, e₂, l₂, -, a₂⟩ := a₁.aside (o := o) hi _ (give_one (a := a i) ((a₁.spare i q hq).trans (by simp)) (by rw [(a₁.state i).1, (a₁.state i).2.1]; exact eb) bd)
    ⟨(a₁.state i).2.1, (off (c₁.state i).2 _).trans (a₁.state i).2.2⟩ (by rintro _ ⟨⟩; exact bt)
    (tw' := update tw i (update (tw i) q (some { b with age := (a i).age + 1 })))
    ⟨fun p hp => by rw [update_self]; exact (put (a₁.spare i) _ p hp).trans (by simp), fun _ u => by simp [u]⟩
  refine ⟨c₂, (ran_then o e₁).trans ((ran_then o e₂).trans rfl), by rw [l₂, l₁]; rfl, a₂, ?_, _, by rw [l₂, ← bt, ← br]; exact .head _⟩
  rw [l₂]; exact List.mem_filterMap.2 ⟨_, .head _, by simp [br]⟩
end MoulinHelped.Sealed.Seen
