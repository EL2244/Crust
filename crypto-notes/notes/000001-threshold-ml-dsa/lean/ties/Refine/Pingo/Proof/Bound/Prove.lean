import Refine.Pingo.Proof.Bound.Frame
import Refine.Pingo.Proof.Bound.Prove.Loops
/-! # Prove -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes entryWidths leafOf)
namespace Bound
open Pingo.Pv Bound.Pv
variable {Γ : Family}
namespace Pv

theorem bind' {α β γ δ : Type} {R : α → β → Prop} {x r p s} (h : Reading R x r p s) {f : core.result.Result α Abort × wire.Reader → Result γ}
    {g : Except Abort (β × Bytes) → Option δ} {Q : γ → δ → Prop}
    (ok : ∀ u r' v s', r'.b = r.b → R u v → Left r' s' → (p s).run = some (.ok (v, s')) → Runs (f (.Ok u, r')) (g (.ok (v, s'))) Q)
    (err : ∀ e r', (p s).run = some (.error e) → Runs (f (.Err e, r')) (g (.error e)) Q) : Runs (x >>= f) ((p s).run >>= g) Q := by
  refine Runs.bind h ?_
  rintro ⟨a, r'⟩ y hy ha
  obtain ⟨hb, ⟨u, v, s', h1, rfl, h3, h4⟩ | ⟨e, h1, rfl⟩⟩ := Reading.out ha <;> cases h1
  · exact ok u r' v s' hb h3 h4 hy
  · exact err e r' hy
theorem attempt_ok (K : Signer Γ) (s k s') (h : (K.attempt s).run = some (.ok (k, s'))) : number (s.take 2) = k := by
  simp only [Signer.attempt, run_bind, run_num, Option.bind_eq_bind, Option.bind_some, run_need] at h
  split_ifs at h <;> simp only [Option.bind_some, run_pure] at h <;> (try split_ifs at h) <;> cases h
  rfl
theorem attempt_err (K : Signer Γ) (s e) (h : (K.attempt s).run = some (.error e)) : e ≠ .Own := by
  simp only [Signer.attempt, run_bind, run_num, Option.bind_eq_bind, Option.bind_some, run_need] at h
  split_ifs at h <;> simp only [Option.bind_some, run_pure] at h <;> (try split_ifs at h) <;> cases h <;> nofun
theorem scores_err (n s e) (h : (many n score' s).run = some (.error e)) : e ≠ .Own := by
  have one (s e) (h : (score' s).run = some (.error e)) : e ≠ .Own := by
    simp only [score', run_bind, run_num, Option.bind_eq_bind, Option.bind_some, run_need] at h
    split_ifs at h <;> simp only [Option.bind_some, run_pure] at h <;> (try split_ifs at h) <;> cases h <;> nofun
  unfold many at h
  generalize List.range n = l at h
  induction l generalizing s with
  | nil => cases h
  | cons a l ih =>
    rw [List.mapM_cons, run_bind] at h
    rcases e1 : (score' s).run with _ | e' | v <;> rw [e1] at h
    · cases h
    · cases h; exact one _ _ e1
    simp only [Option.bind_eq_bind, Option.bind_some, run_bind] at h
    rcases e2 : (l.mapM (fun _ => score') v.2).run with _ | e' | w <;> rw [e2] at h <;> cases h
    exact ih _ e2

section
variable (K : Signer Γ) (O : Outside) (x : Pool) (tr : Bytes) (b : ℕ) (leaves : List Dig) (a : List Attempt) (ct : Bytes)
  (picks : List (Option (Pick × ℤ))) (sent : List ℕ) (s : Bytes)
/-- The step after the plain proof or the zeros. -/
def tail (y : Bytes × Bool) : P (Bytes × Held) := do
  let k := number (s.take 2)
  let w ← ends (O.twist tr b k (K.party K.j))
  let z ← orElse .Refused a[k]?
  let c ← orElse .Refused picks[k]!
  let lid := stream cshake "pingo/seal" [ct, two k, two (K.party K.j), two sent[k]!, [if y.2 then 255 else 0],
    (others K).flatMap fun p => pass K p ct k p K.j]
  let masked := (order (Sum.elim (fun e => leafOf z.fixed e - e.centre + value (without K.j (K.leafPieces x.pid b K.j e))) 0)).take 258
  pure (((actives K b).flatMap fun p => pass K p ct k K.j p) ++ xor y.1 (read lid 0 y.1.length),
    .sealed ⟨ct, k, (bytes c.1.c_tilde.val).take 48, sent[k]!, y.1.drop 32, w, z.nonce⟩ (if y.2 then some masked else none) leaves[k]!)
def fin : Except Abort ((Bytes × Block) × Bytes) → Option (Except Abort ((Bytes × Held) × Bytes))
  | .ok v => (tail K O x tr b leaves a ct picks sent s (v.1.1, true) v.2).run
  | .error e => if e = .Own then (tail K O x tr b leaves a ct picks sent s (.replicate K.proofLength 0, false) s).run else some (.error e)
theorem fin_own : fin K O x tr b leaves a ct picks sent s (.error .Own) =
    (tail K O x tr b leaves a ct picks sent s (.replicate K.proofLength 0, false) s).run := if_pos rfl
theorem fin_ok (u v s') : fin K O x tr b leaves a ct picks sent s (.ok ((u, v), s')) = (tail K O x tr b leaves a ct picks sent s (u, true) s').run := rfl
theorem run_scored : (prove K O x tr b (.scored leaves a ct picks sent) s).run =
    (K.prove O x tr b (.scored leaves a ct picks sent) s).run >>= fin K O x tr b leaves a ct picks sent s := by
  have catch' {β : Type} (p : P β) (f : Abort → P β) (s) : (tryCatch p f s).run = (p s).run >>= fun
      | .ok v => some (.ok v) | .error e => (f e s).run := by
    show ((p s).run >>= _) = _
    congr 1; funext y; cases y <;> rfl
  rw [prove, run_bind, run_get]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, catch', run_map]
  rcases (K.prove O x tr b (.scored leaves a ct picks sent) s).run with _ | e | v
  · rfl
  · simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, fin]
    split_ifs <;> rfl
  · rfl
end
theorem after {α β γ : Type} {x : Result α} {s : Option β} {g : β → Option γ} {R : α → γ → Prop}
    (h : Runs x s fun r y => ∃ z, g y = some z ∧ R r z) : Runs x (s >>= g) R := by
  cases s with
  | none => exact h
  | some y =>
    obtain ⟨r, rfl, z, e, hz⟩ := spec_imp_exists h
    show Runs _ (g y) R
    rw [e]; exact Runs.ok hz
theorem reduce {α β : Type} {x : Result α} {s : Option β} {Q : α → β → Prop} (A : Bytes → α → Prop)
    (h1 : ∀ x', (∀ s', x' ⦃ A s' ⦄) → Runs x' s Q) (h2 : ∀ s', x ⦃ A s' ⦄) : Runs x s Q := h1 x h2
end Pv

variable [Keys] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live) {p s} (h : Stands K O live key p s)
include c h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem prove_step (x : Slice U8) : Runs (session.bound.Pool.prove p x) (blocking (fun y tr _ b => prove K O y tr b) (bytes x.val) s) (Gave (Stands K O live key)) := by
  obtain ⟨p, rfl⟩ : ∃ p' : session.bound.Pool, p = { p' with late := false } := ⟨p, by cases p; cases h.2.1; rfl⟩
  unfold session.bound.Pool.prove
  dsimp only
  obtain ⟨pool, ready, e⟩ | e : (∃ a b, p.plain.stage = .Ready a b) ∨ ∀ a b, p.plain.stage ≠ .Ready a b := by
    cases p.plain.stage <;> simp
  swap
  · have := unready h e (fun y tr _ b => prove K O y tr b) (bytes x.val)
    rw [arc, bind_tc_ok]
    cases e' : p.plain.stage <;> first | exact this | exact (e _ _ e').elim
  obtain ⟨y, tr, m, hh, rfl⟩ := ready_of h e
  obtain ⟨a1, a2, a3, rfl, -⟩ := parts h e
  dsimp only at a1 a2
  rw [arc, bind_tc_ok, a1, e]
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine block_frame c h e x _ _ rfl _ (fun a q s1 r => ⟨_, ?_, by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; rfl⟩)
    (fun _ _ _ g => nomatch g) ?_
  · rfl
  intro b u q s1 r s l tk
  have hb := tk.lt; have hu := tk.held; have hq := tk.pid
  have hc : nats q.coins.masked.val = y.coins := tk.rooted.2.2.1
  have lc : y.coins.length = K.blocks * K.size := tk.rooted.2.2.2.1
  have hw := c.words
  have mx := hw.max
  have act := c.row.1.active
  have fc := c.facts
  have hbl := c.blocks
  have hsz := c.size
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, arc]
  refine Runs.step (spec_mono (c.set_spec K.j key.place c.isKey.set.2) fun party hp => ?_)
  refine Runs.step ?_
  step as ⟨n1, hn1⟩
  refine Runs.step (spec_mono (Bound.Pv.proof_len_spec c a2) fun n2 hn2 => ?_)
  refine Runs.step ?_
  step as ⟨n3, _⟩
  generalize hh[b.val]! = v at hu ⊢
  cases u <;> cases v <;> first | exact hu.elim | exact Runs.ok ⟨_, rfl, rfl⟩ | skip
  · rename_i ct ct'
    obtain ⟨idle, rfl⟩ := hu
    simp only [prove, run_bind]
    refine (attempt_reads c l a2).bind (fun k r5 k' s5' _ ⟨ek, hk'⟩ l5 _ => ?_) fun er r' _ => by
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨_, rfl, rfl⟩
    subst ek
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_done]
    refine Runs.step (spec_mono (done_spec l5) ?_)
    rintro _ rfl
    split_ifs with hs0
    swap
    · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨_, rfl, rfl⟩
    simp only [branch_ok, bind_tc_ok, Option.bind_eq_bind, Option.bind_some, run_pure]
    refine Runs.some ?_
    step with Bound.Pv.passes_spec c b k ct (alloc.vec.Vec.with_capacity U8 n3) rfl as ⟨o, ho, _⟩
    step with put_spec (s1 := s1) tk as ⟨q', s2, w, e1, e2, e3⟩
    subst e1
    exact ⟨o, _, w, _, rfl, ho, e2, e3, ⟨idle, rfl, rfl⟩, nofun⟩
  rename_i early drawn ct scored leaves a ct' picks sent
  obtain ⟨he, ⟨d1, d2, d3, -, d5, d6, d7, d8⟩, rfl, ⟨s1', s2, s3, s4, s5, s6⟩, hvoid⟩ := hu
  rw [run_scored]
  refine after ?_
  generalize hQ : (fun r z => ∃ z', fin K O y (bytes ready.tr.val) b.val leaves a (bytes ct.val) picks sent s z = some z' ∧
    Leaves K O { p with late := false } q ready s1 y (bytes ready.tr.val) b.val r z') = Q
  have no (er : Abort) (ne : er ≠ .Own) : Runs (ok (.Err er, moved { p with late := false } q ready ⟨s1⟩)) (some (.error er)) Q := by
    rw [← hQ]; exact Runs.ok ⟨_, if_neg ne, _, rfl, rfl⟩
  simp only [Signer.prove, run_bind, run_orElse, Option.bind_eq_bind, Option.bind_some]
  refine Runs.step (spec_mono (turn_of_spec c b) fun r4 h4 => ?_)
  rcases hp4 : K.part (b.val % Γ.turns) with _ | part <;> rw [hp4] at h4 <;> rcases r4 with t | er <;> first | exact h4.elim | skip
  · cases h4
    simp only [branch_err, bind_tc_ok, residual_err]; exact no _ nofun
  have ht := c.isKey.turns.2 _ (Nat.mod_lt b.val c.turns.1)
  rw [getElem!_def, show key.turns.val[b.val % Γ.turns]? = some (some t) from h4, hp4] at ht
  obtain ⟨-, -, -, hk, hks⟩ := ht
  simp only [branch_ok, bind_tc_ok, Option.elim_some]
  refine bind' (attempt_reads c l a2) (fun k r5 k' s5' _ ⟨ek, hk'⟩ l5 ak => ?_) fun er r' ae => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact no _ (attempt_err _ _ _ ae)
  subst ek
  have ak := attempt_ok _ _ _ _ ak
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rw [show many Γ.row.active score' = many key.group.val.d.row.active.val score' by rw [act]]
  refine bind' (scores_reads l5 _) (fun o r7 o' s7 _ ⟨eo, lo, _⟩ l7 _ => ?_) fun er r' ae => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact no _ (scores_err _ _ _ ae)
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_done]
  refine Runs.step (spec_mono (done_spec l7) ?_)
  rintro _ rfl
  split_ifs with hs0
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact no _ nofun
  subst hs0
  obtain ⟨sl, hsl⟩ := Option.isSome_iff_exists.1 ((c.slot_some b.val).2 he.1)
  have seat := (c.slot_iff b.val sl).1 hsl
  simp only [branch_ok, bind_tc_ok, Option.bind_some, hsl, Option.elim_some]
  refine Runs.step (spec_mono c.turns_spec fun i hi => ?_)
  have pos := c.turns.1
  refine Runs.step ?_
  step as ⟨i1, hi1⟩
  refine Runs.step (spec_mono (c.own_slot b.val i1 (by rw [hi1, hi])) fun o1 ho => ?_)
  rw [hsl] at ho
  obtain ⟨so, rfl, hso⟩ := Option.map_eq_some_iff.1 ho
  replace hso : so.val = sl.val := hso
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok]
  have lp : scored.picks.val.length = K.size := by rw [s2]; simpa using s1'
  refine Runs.step (spec_mono (swap_spec Global scored.picks k (by omega)) ?_)
  rintro ⟨o2, _⟩ (e2 : o2 = _)
  have pk : picks[k.val]? = some picks[k.val]! := by rw [getElem!_pos picks _ (by omega), List.getElem?_eq_getElem]
  rw [at_map s2 pk] at e2
  subst e2
  rcases hpick : picks[k.val]! with _ | ⟨pc, n⟩
  · simp only [uncurry_apply_pair, Option.map_none, branch_err, bind_tc_ok, residual_err]; exact no _ nofun
  rw [hpick] at pk
  obtain ⟨c1, n1, room, shown⟩ := s6 _ _ _ pk
  have room := room part hp4
  have shown := shown sl hsl
  simp only [uncurry_apply_pair, Option.map_some, branch_ok, bind_tc_ok, Option.elim_some, Option.bind_some, run_bind, run_need]
  have ls : scored.sent.val.length = K.size := by rw [← s5, ← s4, nats_length]
  have lo' : o.val.length = Γ.row.active := by rw [← act, ← lo, ← eo, nats_length]
  have := sl.2
  refine Runs.step ?_
  step as ⟨sn, hsn⟩
  have esn : sn.val = sent[k.val]! := by rw [← s4, nats_get _ _ (by omega), hsn]
  refine Runs.step ?_
  step as ⟨i2, hi2⟩
  have ei2 : i2.val = o'[sl.val]! := by rw [← eo, ← hso, nats_get _ _ (by omega), hi2]
  by_cases ne : i2 = sn
  swap
  · rw [if_pos (by simpa using ne), if_neg fun hh => ne (UScalar.eq_of_val_eq (by rw [ei2, esn, hh.1]))]; exact no _ nofun
  rw [if_neg (by simp [ne])]
  have la : p.plain.layout.attempts.val = K.size := a2.2
  have idx : b.val * K.size + k.val < K.blocks * K.size := by nlinarith
  have := c.most
  have lm : q.coins.masked.val.length = K.blocks * K.size := by rw [← lc, ← hc, nats_length]
  refine Runs.step ?_
  step as ⟨i3, hi3⟩
  refine Runs.step ?_
  step as ⟨i4, hi4⟩
  rw [hi3, la] at hi4
  refine Runs.step ?_
  step as ⟨i5, hi5⟩
  refine Runs.step (spec_mono (passes_spec c.row.1 i5 _ (by simp; omega)) fun b1 hb1 => ?_)
  rw [window _ _ o' (by simpa using eo) _ Γ.row.active rfl (by simpa using lo'),
    show i5.val = y.coins[b.val * K.size + k.val]! by rw [← hc, ← hi4, nats_get _ _ (by omega), hi5]] at hb1
  cases b1
  · rw [if_neg (by simp), if_neg fun hh => by simpa using hb1.2 hh.2]; exact no _ nofun
  rw [if_pos rfl, if_pos ⟨by rw [← ei2, ← esn, ne], hb1.1 rfl⟩]
  obtain ⟨z, hz⟩ : ∃ z, a[k.val]? = some z := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨fx, w, -, -, -, hw1, -, sh, ra, rb, vd, -⟩ := d8 _ z hz
  have tw := c.meets.twist ready.tr b k party
  rw [hp, hw1] at tw
  simp only [Option.bind_some, run_bind, run_ends, hw1, hz, Option.map_some, run_orElse, Option.elim_some, Option.bind_eq_bind]
  refine Runs.step (spec_mono tw ?_)
  rintro w ⟨rfl, w1, -, w2⟩
  refine Runs.step (spec_mono (w2 (vd ▸ hvoid _ _ z pk hz)) fun mt hmt => ?_)
  refine Runs.step (spec_mono (input_spec hw q.pid _ (by simp)) fun v hv => ?_)
  have hv : bytes (alloc.vec.Vec.deref v).val = input y.pid [b.val, K.party K.j] := by simpa [nats, hq, hp] using hv
  have lpid : y.pid.length = 64 := by rw [← hq]; simp
  have lv : (alloc.vec.Vec.deref v).length = 68 := by simpa [input_length, lpid] using congrArg List.length hv
  have h48 : names.HASH.val = 48 := by simp [names.HASH]
  refine Runs.step ?_
  step as ⟨s3', hs3, ls3⟩
  have hs3 : bytes s3'.val = (bytes pc.c_tilde.val).take 48 := by rw [hs3, h48]; simp [List.slice, bytes, List.map_take]
  refine Runs.step (spec_mono (statement_spec hw _ ct k s3' (by unfold Short; omega) (by unfold Short; scalar_tac)) fun nm hnm => ?_)
  rw [hv, hs3] at hnm
  refine Runs.step (spec_mono (Pv.half_spec t _ hk) fun kap hkap => ?_)
  have lf : drawn.fixed.val.length = K.size := by rw [d2]; simpa using d1
  have ll : drawn.latents.val.length = K.size := by rw [d5]; simpa using d1
  have d7 := d7 sl hsl
  have lsum : drawn.sums.val.val.length = K.size := by simpa using congrArg List.length d7
  have lsc : scored.scores.val.val.length = K.size := by simpa [s1'] using congrArg List.length s3
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, _root_.ct.open, _root_.ct.open_slice]
  refine Runs.step ?_
  step as ⟨fixed, hfixed⟩
  obtain rfl : fixed = z.fixed := hfixed.trans (at_map d2 hz _)
  refine Runs.step ?_
  step as ⟨lat, hlat⟩
  obtain rfl : lat = z.latent := hlat.trans (at_map d5 hz _)
  have e17 : (Scores.ends z.latent.shell.val : ℤ) ≤ 2 ^ 17 := by exact_mod_cast ends_le _
  refine Runs.step (spec_mono (radius_spec z.latent ((Int.natCast_nonneg _).trans ra) (rb.trans e17)) fun rad hrad => ?_)
  refine Runs.step ?_
  step as ⟨sc, hsc⟩
  have esc : sc.val = n := by
    have := at_map s3 pk (by simp; omega)
    simpa [ints, ← hsc] using this
  refine Runs.step ?_
  step as ⟨sums, hsums⟩
  have esum : nats sums.val = List.ofFn fun l => Coin.bitSum K.j (K.bit y.pid b.val k.val sl l) := by
    have := List.getElem_of_eq d7 (i := k.val) (by simp; omega)
    simpa [← hsums] using this
  generalize hP : Signer.publicOf O (fun i => (pc.c.val[i.val]!).val) w sent[k.val]! = P
  generalize hR : Relation.masks K.j (K.masks y.pid b.val (bytes ct.val) k.val sl) = R
  have rs : ∀ l, R.sums l = (Coin.bitSum K.j (K.bit y.pid b.val k.val sl l) : ℕ) := fun l => by
    rw [← hR]; exact bitSum_cast K.j (K.bit y.pid b.val k.val sl l)
  generalize hX : (⟨part.2, fun t => Signer.leafOf z.fixed (.dir t), Signer.leafOf z.fixed .u, z.latent.rho.val, n, R.sums⟩ : Squares.Secrets) = X
  have lt13 : sent[k.val]! < 2 ^ 13 := shown ▸ ZMod.val_lt _
  have pub : IsPublic ⟨alloc.vec.Vec.deref nm, pc.c, alloc.vec.Vec.deref mt, w.shift, sn⟩
      (statement (input y.pid [b.val, K.party K.j]) (bytes ct.val) k.val ((bytes pc.c_tilde.val).take 48)) P := by
    subst hP
    refine ⟨by simpa using hnm, ?_, ints_self _ rfl, fun i => c1 _ ?_, (deref_val mt).symm ▸ hmt.1, hmt.2, rfl, ?_⟩
    · have := congrArg List.length hnm
      simp [statement, input_length, lpid, two_length] at this
      show (alloc.vec.Vec.deref nm).length < _
      simp; omega
    · rw [getElem!_pos pc.c.val _ (by simp)]; exact List.getElem_mem _
    · exact esn.trans (ZMod.val_cast_of_lt lt13).symm
  have sm : (nats sums.val).map Nat.cast = List.ofFn X.sums := by
    subst hX; rw [esum, List.map_ofFn]; exact congrArg List.ofFn (funext fun l => (rs l).symm)
  have xa : ∀ t, |X.a t| ≤ 2 ^ 14 := fun t => by
    subst hX; refine fx.1 _ ?_
    rw [getElem!_pos z.fixed.a.val _ (by simp)]; exact List.getElem_mem _
  have sec : IsSecret ⟨z.fixed.a, z.fixed.u, z.latent.shell, rad, kap, sc, sums⟩ X P := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, sm, xa, ?_, ?_⟩ <;> subst hX hP
    exacts [ints_self _ rfl, rfl, sh, hrad, hkap, esc, hks, n1]
  have hon : X.Honest Γ.row P := by
    have e1 : X.u = z.fixed.u.val := hX ▸ rfl
    have e2 : P.shift = w.shift.val := hP ▸ rfl
    have e3 : X.radius = (z.latent.rho.val + 2 ^ 99) / 2 ^ 100 := hX ▸ rfl
    have e4 : P.sent = (sent[k.val]! : ℕ) := hP ▸ rfl
    have e5 : X.n = n := hX ▸ rfl
    have := fx.2
    refine ⟨by subst hX hP; exact room, by omega, by omega, ?_, ?_⟩
    · rw [← show (z.latent.shell.val : ℕ) = X.shell P from sec.2.2.1, e3]; exact ⟨ra, rb⟩
    · rw [e4, e5, shown, ZMod.natCast_zmod_val, mask_cast K.j _ X (fun l => by rw [← rs, ← hX]), Int.cast_natCast]
  refine Runs.step (spec_mono Bound.Pv.sizes_spec ?_)
  rintro ⟨sz, leaf⟩ ⟨hsz', hleaf⟩
  simp only [uncurry_apply_pair] at hsz' hleaf ⊢
  refine Runs.step (spec_mono (input_spec hw ct _ (by simp)) fun v3 hv3 => ?_)
  have hv3 : bytes (alloc.vec.Vec.deref v3).val = input (bytes ct.val) [k.val, K.party K.j] := by simpa [nats, hp] using hv3
  have lv3 : (alloc.vec.Vec.deref v3).length = 68 := by simpa [input_length] using congrArg List.length hv3
  refine Runs.step (spec_mono (Bound.Pv.late_spec c _ (by omega)) fun late hl => ?_)
  rw [hv3] at hl
  obtain ⟨S, hS⟩ : ∃ S : Relation.Shared ℤ, S = ⟨X.kappa, fun e => En.coded X Γ.row P (.inl e), fun e => En.coded X Γ.row P (.inr e), X.sums⟩ := ⟨_, rfl⟩
  have eS : S.entry = En.coded X Γ.row P := by rw [hS]; funext e; cases e <;> rfl
  have pS (g : X.Passes Γ.row P) : S = X.filled Γ.row P := by rw [hS, En.coded_pass c.row g]; rfl
  have small : ∀ e, |En.coded X Γ.row P (.inr e)| ≤ 2 ^ 120 := coded_small c.row hon xa pub.2.2.2.2.2.1 sec.2.2.2.2.2.2.2.2.2 fun l => by
    have := List.getElem_of_eq sm (i := l.val) (by simp)
    simp only [nats, List.getElem_map, List.getElem_ofFn] at this
    rw [← this]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast UScalar.hBounds _⟩
  obtain ⟨V, hV⟩ : ∃ V, V = S.masked R := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (List.range 19).map fun i => value (without K.j (K.foldPieces (bytes ct.val) k.val K.j i)) := ⟨_, rfl⟩
  obtain ⟨nm', hnm'⟩ : ∃ z, z = statement (input y.pid [b.val, K.party K.j]) (bytes ct.val) k.val ((bytes pc.c_tilde.val).take 48) := ⟨_, rfl⟩
  have formed : session.bound.formed key.group.val.d ⟨alloc.vec.Vec.deref nm, pc.c, alloc.vec.Vec.deref mt, w.shift, sn⟩
      ⟨z.fixed.a, z.fixed.u, z.latent.shell, rad, kap, sc, sums⟩ z.fixed early late k false ⦃ mk fo holds =>
        (holds = true ↔ X.Passes Γ.row P) ∧ ints mk.val.val = order (Sum.elim V.leaf V.later) ∧
        Holds fo.val.val (folding Γ.row P nm' (S.map Int.cast) (order (Sum.elim V.leaf V.later)) μ) ⦄ := by
    unfold session.bound.formed
    simp only [Bool.false_eq_true, if_false, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, _root_.ct.secret]
    step with entries_coded hw c.row pub sec hon as ⟨en, holds, h1, h2⟩
    step with masked_all_spec c z.fixed fx y.pid b.val early.mask late _ (alloc.vec.Vec.deref en) _ he.2.1 hl (by simpa using h2) small as ⟨mk, hmk⟩
    have emk : ints mk.val.val = order (Sum.elim V.leaf V.later) := by
      rw [hmk, hV, hS]
      congr 2
      · funext e; subst hX hR; simp only [Relation.Shared.masked, Relation.masks, Relation.Shared.map, Signer.masks, seat]; cases e <;> rfl
      · funext e; subst hR; simp only [Relation.Shared.masked, Relation.masks, Relation.Shared.map, Signer.masks, seat]; try rfl
    step with Bound.Pv.prove_spec c.laws hw c.row pub (alloc.vec.Vec.deref mk.val) (alloc.vec.Vec.deref late.fields)
      (by simpa [order_length] using congrArg List.length emk) (by simpa using hl.2.1) (by simp) S (alloc.vec.Vec.deref en) ⟨z.fixed.a, z.fixed.u, z.latent.shell, rad, kap, sc, sums⟩
      (by rw [eS]; simpa using h2) (by rw [hS]; exact sec.2.2.2.2.1) (by rw [hS]; exact sm) as ⟨fo, hfo⟩
    exact ⟨h1, emk, by rw [deref_val, emk] at hfo; rw [hnm', hμ]; exact hfo⟩
  refine Runs.step (spec_mono formed ?_)
  rintro ⟨mk, fo, holds⟩ ⟨hh1, emk, hfo⟩
  simp only [uncurry_apply_pair] at hh1 emk hfo ⊢
  have lmk : (alloc.vec.Vec.deref mk.val).length = 311 := by simpa [order_length] using congrArg List.length emk
  obtain ⟨w1', w2', w3'⟩ := widths_eq' c (alloc.vec.Vec.deref sz) (by rw [deref_val]; exact hsz')
  refine Runs.step (spec_mono (masked_fit_spec _ _ _ w2' (by omega)) fun b2 hb2 => ?_)
  have fits : (∀ i < 311, Relation.Fits (entryWidths Γ)[i]! (ints mk.val.val)[i]!) ↔
      (∀ e, Relation.Fits (e.size + Γ.row.extra) (V.leaf e)) ∧ ∀ e, Relation.Fits (e.size + Γ.row.extra) (V.later e) := by
    have one (e : Relation.Entry) : (entryWidths Γ)[e.index]! = e.size + Γ.row.extra := by
      rw [← order_get Relation.Entry.size e, entryWidths, getElem!_pos _ _ (by simpa [sizes_length] using index_lt e), List.getElem_map,
        getElem!_pos _ _ (by simpa [order_length] using index_lt e)]; rfl
    refine ⟨fun g => ⟨fun e => ?_, fun e => ?_⟩, fun g i hi => ?_⟩
    · have := g _ (index_lt (.inl e)); rwa [one, emk, order_get] at this
    · have := g _ (index_lt (.inr e)); rwa [one, emk, order_get] at this
    · obtain ⟨e, rfl⟩ := index_onto i hi
      rw [one, emk, order_get]
      cases e; exacts [g.1 _, g.2 _]
  rw [w1', w3', deref_val, fits] at hb2
  obtain ⟨good, hg⟩ : ∃ g, g = (holds && b2) := ⟨_, rfl⟩
  obtain ⟨full, hfull⟩ : ∃ f, f = z.salt ++ (K.pathOf (input y.pid [b.val, K.party K.j]) leaves k.val).flatMap List.ofFn ++
    putSigned (entryWidths Γ) (order (Sum.elim V.leaf V.later)) ++ (folding Γ.row P nm' (S.map Int.cast) (order (Sum.elim V.leaf V.later)) μ).flatMap putF := ⟨_, rfl⟩
  obtain ⟨pf, hpf⟩ : ∃ f : Bytes, f = if good then full else .replicate K.proofLength 0 := ⟨_, rfl⟩
  refine reduce (fun s' r => ∃ z', (tail K O y (bytes ready.tr.val) b.val leaves a (bytes ct.val) picks sent s (pf, good) s').run = some z' ∧
      Leaves K O { p with late := false } q ready s1 y (bytes ready.tr.val) b.val r z') (fun x' H => ?_) fun s' => ?_
  · have own (g : good = false) : Runs x' (some (.error .Own)) Q := by
      rw [g, if_neg Bool.false_ne_true] at hpf
      rw [← hQ]; exact Runs.some (spec_mono (H s) fun r h => by rw [fin_own, ← hpf]; rw [g] at h; exact h)
    by_cases pass : X.Passes Γ.row P
    · rw [show X.entries Γ.row P = some S by rw [pS pass]; exact if_pos pass]
      simp only [Option.elim_some, Option.bind_some, run_bind, run_need, run_pure, ← hV]
      cases b2
      · rw [if_neg fun g => Bool.false_ne_true (hb2.2 g)]
        exact own (by rw [hg, Bool.and_false])
      · rw [if_pos (hb2.1 rfl)]
        have g : good = true := by rw [hg, hh1.2 pass]; rfl
        rw [g, if_pos rfl] at hpf
        dsimp only
        rw [← hQ, ← hnm', ← hμ, ← hfull]
        exact Runs.some (spec_mono (H []) fun r h => by rw [fin_ok, ← hpf]; rw [g] at h; exact h)
    · rw [show X.entries Γ.row P = none from if_neg pass]
      exact own (by rw [hg, Bool.eq_false_iff.2 fun g => pass (hh1.1 g), Bool.false_and])
  simp only [tail, ak, run_bind, run_ends, hw1, hz, hpick, Option.map_some, run_orElse, Option.elim_some, Option.bind_eq_bind, Option.bind_some, run_pure,
    ← hg, core.num.U8.wrapping_neg, pingo.core.hint.black_box, Boxed.box, id, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
  obtain ⟨gb, hgb⟩ : ∃ g : U8, g = ⟨-(UScalar.cast_fromBool .U8 good).bv⟩ := ⟨_, rfl⟩
  have vgb : gb.val = if good then 255 else 0 := by rw [hgb]; cases good <;> rfl
  erw [← hgb]
  step with Bound.Pv.proof_len_spec c a2 as ⟨n4, _⟩
  have lsa : drawn.salts.val.val.length = K.size := by simpa [d1] using congrArg List.length d3
  step as ⟨sa, hsa⟩
  have esa : bytes sa.val = z.salt := by
    have := at_map d3 hz (by simp; omega)
    simpa [← hsa] using this
  step with extend_spec (alloc.vec.Vec.with_capacity U8 n4) sa.to_slice (by simp [alloc.vec.Vec.with_capacity]; omega) as ⟨v8, h8⟩
  have l8 : v8.length = 32 := by simp [h8, alloc.vec.Vec.with_capacity]
  have dk : k.val < 2 ^ Nat.clog 2 leaves.length := lt_of_lt_of_le (he.2.2.1 ▸ hk') (Nat.le_pow_clog (by norm_num) _)
  step with path_spec hw _ leaves (alloc.vec.Vec.deref early.nodes) k (by simpa using he.2.2.2.1) dk as ⟨pt, hpt⟩
  have ept : K.pathOf (input y.pid [b.val, K.party K.j]) leaves k.val = pt.val.map dig := by
    rw [he.2.2.1] at hpt; exact sure_fixed hpt
  have dep : Nat.clog 2 leaves.length ≤ 16 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by rw [he.2.2.1]; omega)
  have lpt : pt.val.length = Nat.clog 2 leaves.length := by simpa using path_length _ _ _ _ _ _ hpt
  step with Bound.Pv.concat_spec hw (alloc.vec.Vec.deref pt) (by simp; omega) as ⟨v11, h11, l11⟩
  have l11 : v11.val.length = 64 * pt.val.length := by simpa using l11
  have l8' : v8.val.length = 32 := l8
  step with extend_spec v8 (alloc.vec.Vec.deref v11) (by simp; omega) as ⟨v12, h12⟩
  have l12 : v12.length = 32 + 64 * pt.val.length := by simp [h12, ← l11, ← l8]
  have ws := widths_sum c
  have pack : wire.pack_masked (alloc.vec.Vec.deref mk.val) (alloc.vec.Vec.deref sz) key.group.val.d.extra v12 ⦃ r =>
      r.length = v12.length + ((entryWidths Γ).sum + 7) / 8 ∧
      (good = true → bytes r.val = bytes v12.val ++ putSigned (entryWidths Γ) (order (Sum.elim V.leaf V.later))) ⦄ := by
    obtain ⟨r, e1, h1⟩ := spec_imp_exists (pack_length hw (alloc.vec.Vec.deref mk.val) (alloc.vec.Vec.deref sz) _ v12 (by omega) w2' (by omega) (by omega))
    rw [e1, spec_ok]
    refine ⟨w1' ▸ h1, fun g => ?_⟩
    have := pack_masked_spec hw (alloc.vec.Vec.deref mk.val) (alloc.vec.Vec.deref sz) _ v12 (by omega) w2' (by omega)
      (by rw [w1', w3', deref_val]; exact fits.2 (hb2.1 (Bool.and_eq_true_iff.1 (hg ▸ g)).2)) (by omega)
    rwa [e1, spec_ok, w1', deref_val, emk] at this
  step with pack as ⟨v15, l15, h15⟩
  step with fold_bytes hw fo.val _ hfo v15 (by omega) as ⟨pr, hpr⟩
  have lpr : pr.val.length = K.proofLength := by
    have := congrArg List.length hpr
    rw [bytes_length, List.length_append, bytes_length, ← hfo.2, List.flatMap_map, List.length_flatMap,
      List.map_congr_left (g := fun _ => 32) (by simp [putF])] at this
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, show fo.val.val.length = 19 from fo.val.property] at this
    simp only [Signer.proofLength, Signer.depth, ← he.2.2.1, alloc.vec.Vec.length] at *
    omega
  have pl32 : 32 ≤ K.proofLength ∧ K.proofLength < 2 ^ 20 := by simp only [Signer.proofLength, Signer.depth, ← he.2.2.1]; omega
  have T17 := c.row.1.T
  step as ⟨n5, _⟩
  step with Bound.Pv.toward_spec c party k hp ct (alloc.vec.Vec.with_capacity U8 n5) rfl as ⟨tw', htw, ltw⟩
  step with Bound.Pv.passes_spec c b k ct (alloc.vec.Vec.with_capacity U8 n3) rfl as ⟨o1', ho1, lo1⟩
  step with Bound.Pv.seal_spec c.laws ct k party (core.num.U16.to_le_bytes sn).to_slice gb (alloc.vec.Vec.deref tw'.val) (by simp) (by simpa using ltw) as ⟨st, hst⟩
  rw [Sr.two_bytes, deref_val, htw, hp, esn, show byte gb = if good then 255 else 0 by rw [hgb]; cases good <;> rfl] at hst
  step with Bound.Pv.cover_spec hw o1' gb pr.val st _ hst good vgb lo1 (by omega) as ⟨o2', pr5, h5, h6⟩
  have epf : (if good then bytes pr.val.val else .replicate pr.val.length 0) = pf := by
    rw [hpf, lpr]
    cases good
    · rfl
    · simp only [if_true, hfull, hpr, h15 rfl, h12, h8, bytes_append, deref_val, h11, ept, to_slice_val, esa]
      simp [alloc.vec.Vec.with_capacity]
  rw [epf] at h5 h6
  have lpf : pf.length = K.proofLength := by rw [← epf]; split <;> simp [← lpr]
  have l5' : pr5.val.val.length = K.proofLength := by rw [← lpf, ← h5, bytes_length]
  step as ⟨s20, h20, _⟩
  step as ⟨rest, hrest⟩
  have erest : bytes rest.val = pf.drop 32 := by rw [← h5, hrest, h20]; simp [bytes, List.map_drop]
  have lmk' : mk.val.val.length = 311 := by simpa using lmk
  step as ⟨s21, back21, h21, l21, hb21⟩
  obtain ⟨s22, e22⟩ := Mldsa.each_returns (zeroize.Zeroize.Blanket.zeroize I128.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) s21.val
  simp only [Slice.Insts.ZeroizeZeroize.zeroize, e22, bind_tc_ok]
  step as ⟨v25, h25⟩
  have e25 : v25.val = mk.val.val.take 258 := by
    rw [h25, hb21, hleaf, List.setSlice!]
    simp [lmk']
  have tr2 := he.2.2.2.1
  have ln2 : early.nodes.val.length = 2 * 2 ^ Nat.clog 2 leaves.length := tr2.1
  have p16 : 2 ^ Nat.clog 2 leaves.length ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) dep
  step as ⟨i19, h19⟩
  step as ⟨i20, h20'⟩
  have v20 : i20.val = 2 ^ Nat.clog 2 leaves.length + k.val := by simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at h19; omega
  step as ⟨lf1, hlf1⟩
  have elf : dig lf1 = leaves[k.val]! := by
    have := tr2.2 0 (Nat.zero_le _) i20.val (by simp; omega) (by simp; omega)
    rw [getElem!_pos _ _ (by omega), ← hlf1, tree] at this
    rw [← Common.Prog.ret.inj (show Common.Prog.ret _ = Common.Prog.ret _ from this), leavesAt, v20, Nat.add_sub_cancel_left,
      List.getD_eq_getElem _ _ (by rw [he.2.2.1]; exact hk'), getElem!_pos leaves _ (by rw [he.2.2.1]; exact hk')]
  have ln : drawn.nonces.val.length = K.size := d6.length_eq.trans d1
  step with swap_spec Global drawn.nonces k (by omega) as ⟨nn, _, hnn⟩
  step with put_spec (s1 := s1) tk as ⟨q', s2', w', e1, e2, e3⟩
  subst e1
  refine ⟨_, rfl, o2', _, w', _, rfl, by rw [h6, ho1], e2, e3, ⟨fun v salt ls hv => ?_, erest, ?_, by show _ = (sizes.take 258).length; simp [e25, lmk', sizes_length], elf, ?_⟩, nofun⟩
  · refine ⟨he.1, rfl, rfl, hk', rfl, esn, hv, by simp [ls]; omega, rfl, hmt, he.2.1, hl, ?_⟩
    obtain ⟨hk2, rfl⟩ := List.getElem?_eq_some_iff.1 hz
    exact hnn ▸ d6.get (by omega) hk2
  · simp; omega
  · cases good
    · exact vgb
    · refine ⟨?_, vgb⟩
      show ints v25.val = _
      rw [e25, ints, List.map_take, ← ints, emk]
      refine List.ext_getElem (by simp [order_length]) fun i h1 h2 => ?_
      have hi : i < 258 := by simpa [order_length] using h2
      obtain ⟨e, rfl⟩ := index_onto i (by omega)
      rw [List.getElem_take, List.getElem_take, ← getElem!_pos, ← getElem!_pos, order_get, order_get]
      rcases e with e | e
      · subst hV hS hX hR; simp only [Relation.Shared.masked, Relation.masks, Relation.Shared.map, Signer.masks, seat]; cases e <;> rfl
      · exact absurd hi ((by decide +kernel : ∀ e : Relation.Later, ¬ Relation.Entry.index (.inr e) < 258) e)

end Bound
end Refine.Pingo
