import Refine.Pingo.Proof.Steps.Base
/-! # Answer: the loops that may stop, and the proofs of a request -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes entryWidths)
variable {Γ : Family} {α β γ δ σ : Type}
namespace An

theorem runs_map {x : Result α} {s : Option β} {g : β → δ} {Q : α → β → Prop} {R : α → δ → Prop} (h : Runs x s Q)
    (h' : ∀ a y, s = some y → Q a y → R a (g y)) : Runs x (s.map g) R := by
  cases s with
  | none => exact h
  | some y => exact spec_mono h fun a ha => h' a y rfl ha
theorem bind_some (x : Option β) : (x >>= some) = x := by cases x <;> rfl
theorem run_within (b : Bytes) (p : P β) (s : Bytes) :
    (within b p s).run = ((do let x ← p; done; pure x : P β) b).run.map (Except.map fun r => (r.1, s)) := by
  unfold within
  generalize (do let x ← p; done; pure x : P β) b = z
  rcases z with _ | _ | _ <;> rfl
/-- A call that reads nothing, and then the rest. -/
theorem doing_bind {R : α → β → Prop} {x p} (h : Doing R x p) (s) {f : core.result.Result α Abort → Result γ}
    {g : Except Abort (β × Bytes) → Option δ} {Q : γ → δ → Prop}
    (ok : ∀ u v, R u v → Runs (f (.Ok u)) (g (.ok (v, s))) Q) (err : ∀ e, Runs (f (.Err e)) (g (.error e)) Q) :
    Runs (x >>= f) ((p s).run >>= g) Q := by
  refine Glaze.Runs.bind (h s) ?_
  rintro (u | e) (e' | ⟨v, s'⟩) - hr
  · exact hr.elim
  · obtain ⟨h1, rfl⟩ := hr; exact ok u v h1
  · cases (show e = e' from hr); exact err e
  · exact hr.elim
/-- A loop on 0..n that computes g at each number in turn, and stops at the first refusal. -/
theorem map_loop (body : Span × σ → Result (ControlFlow (Span × σ) γ)) (n : ℕ) (g : Fin n → P β) (I : List β → Bytes → σ → Prop)
    (post : γ → Except Abort (List β × Bytes) → Prop) (b : Usize) (hb : b.val = n) (x : σ) (s : Bytes) (h0 : I [] s x)
    (hs : ∀ (i : Usize) (hi : i.val < n) it it' x l s, nextOf it = ok (some i, it') → l.length = i.val → I l s x →
      Runs (body (it, x)) (g ⟨i.val, hi⟩ s).run fun r y => match y with
        | .ok v => ∃ x', r = .cont (it', x') ∧ I (l ++ [v.1]) v.2 x'
        | .error e => ∃ z, r = .done z ∧ post z (.error e))
    (hd : ∀ it it' x l s, nextOf it = ok (none, it') → l.length = n → I l s x → body (it, x) ⦃ r => ∃ z, r = .done z ∧ post z (.ok (l, s)) ⦄) :
    Runs (loop body (⟨0#usize, b⟩, x)) ((List.finRange n).mapM g s).run post := by
  have key : ∀ m (it : Span) x l s, it.end = b → it.start.val + m = n → l.length = it.start.val → I l s x →
      Runs (loop body (it, x)) ((((List.finRange n).drop it.start.val).mapM g s).run.map (Except.map fun v => (l ++ v.1, v.2))) post := by
    intro m
    induction m with
    | zero =>
      intro it x l s h1 h3 hl h4
      obtain ⟨⟨o, it'⟩, e, e1, -⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_neg (by omega)] at e1
      obtain ⟨rfl, -⟩ := e1
      rw [Glaze.loop_turn, List.drop_eq_nil_of_le (by simp; omega), List.mapM_nil, run_pure]
      refine Glaze.Runs.step (spec_mono (hd it it' x l s e (by omega) h4) ?_)
      rintro _ ⟨y, rfl, h⟩
      exact Glaze.Runs.ok (by simpa [Except.map] using h)
    | succ m ih =>
      intro it x l s h1 h3 hl h4
      obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_pos (by omega)] at e1
      obtain ⟨rfl, e1⟩ := e1
      have hi : it.start.val < n := by omega
      rw [Glaze.loop_turn, List.drop_eq_getElem_cons (by simpa using hi), List.mapM_cons, List.getElem_finRange, run_bind, Option.bind_eq_bind,
        Option.map_bind]
      refine Glaze.Runs.bind (hs _ hi it it' x l s e hl h4) ?_
      rintro r (err | ⟨v, s'⟩) - hr
      · obtain ⟨z, rfl, hz⟩ := hr; exact Glaze.Runs.ok hz
      · obtain ⟨x', rfl, hx⟩ := hr
        have := ih it' x' (l ++ [v]) s' (e2.trans h1) (by omega) (by simp; omega) hx
        rw [e1] at this
        simp only [Function.comp, run_bind]
        generalize (((List.finRange n).drop (it.start.val + 1)).mapM g s').run = z at this ⊢
        rcases z with _ | _ | _
        · exact this
        · exact this
        · simpa [Except.map, run_pure] using this
  have := key n ⟨0#usize, b⟩ x [] s rfl (by simp) rfl h0
  generalize hz : ((List.finRange n).mapM g s).run = z
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero, hz] at this
  rcases z with _ | _ | _ <;> simpa [Except.map] using this

theorem row_sizes {d r} (h : OnRow d r) : r.f + 1 ≤ r.active ∧ r.active ≤ r.T ∧ r.T ≤ 17 ∧ r.N ≤ 64 :=
  (by decide : ∀ r ∈ Coin.rows.take 10, r.f + 1 ≤ r.active ∧ r.active ≤ r.T ∧ r.T ≤ 17 ∧ r.N ≤ 64) r h.2
theorem sizes_length : sizes.length = 311 := by simp [sizes, order]
theorem sizes_le : ∀ k ∈ sizes, k ≤ 63 := by
  intro k hk
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hk
  exact Nm.entry_size _

/-- The values of a called attempt. -/
structure CallIs (Γ : Family) (call : session.Call) (b k : ℕ) (ct hash : Bytes) (o : List ℕ) : Prop where
  (hb : call.b.val = b) (hk : call.k.val = k) (hct : bytes call.ct.val = ct) (hh : bytes call.hash.val = hash)
  hc : IntsAre call.c.val (Common.sampleInBall fun i => Fips204.real.H hash i.val)
  (scores : nats call.scores.val = o) (len : o.length = Γ.row.active) (small : ∀ x ∈ o, x < 2 ^ 13)
def OwnIs [Loose] (K : Signer Γ) (O : Outside) (pid : Bytes) (b : ℕ) : Option session.Proved → Option Proved → Prop
  | some p, some y => ProvedIs K O pid b p y
  | none, none => ¬ Γ.Active b K.j
  | _, _ => False
def parse (K : Signer Γ) : P (Bytes × List Bytes × List ℤ × List F) := do
  pure (← take 32, ← many K.depth (take 64), ← signed (entryWidths Γ), ← many 19 element')
def ProofIs (K : Signer Γ) (a : session.Proof) (y : Bytes × List Bytes × List ℤ × List F) : Prop :=
  bytes a.salt.val = y.1 ∧ a.path.val.map (bytes ·.val) = y.2.1 ∧ a.path.length = K.depth ∧ ints a.masked.val = y.2.2.1 ∧
  a.masked.length = 311 ∧ (∀ v ∈ a.masked.val, |v.val| < 2 ^ 126) ∧ Holds a.folding.val y.2.2.2
def listed (K : Signer Γ) (own : Option Proved) (b k : ℕ) (hash : Bytes) (o : List ℕ) (a : Slot Γ) : P Bytes :=
  match if Γ.seat K.j b a = K.j then own else none with
  | some p => do need (k = p.k ∧ hash = p.hash ∧ o[a.val]! = p.sent) .Refused; pure p.proof
  | none => take K.proofLength

variable [Ext] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live) {ℓ} (hl : IsLayout K ℓ)
include c

theorem depth_le : K.depth ≤ 16 := (Nat.clog_le_iff_le_pow (by norm_num)).2 c.size.le
theorem widths_eq {a : Std.Array U8 311#usize} (ha : nats a.val = sizes) :
    widths a.to_slice.val key.group.val.d.extra = entryWidths Γ ∧ Narrow a.to_slice.val key.group.val.d.extra := by
  have e : widths a.to_slice.val key.group.val.d.extra = entryWidths Γ := by
    rw [to_slice_val, widths, ha, c.isKey.row.1.1.extra]; rfl
  refine ⟨e, ?_⟩
  unfold Narrow
  rw [e]
  intro n hn
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hn
  have := sizes_le k hk
  have := Nm.row_small c.isKey.row.1
  omega
theorem widths_le : ∀ n ∈ entryWidths Γ, 1 ≤ n ∧ n ≤ 120 := by
  obtain ⟨a, -, ha⟩ := spec_imp_exists sizes_eq
  have := widths_eq c ha
  rw [← this.1]; exact this.2

include hl
theorem read_proof_does (x : Slice U8) : Doing (ProofIs K) (session.read_proof key ℓ x) (within (bytes x.val) (parse K)) := by
  intro s
  rw [run_within]
  refine runs_map (Q := Res fun u v => ProofIs K u v.1) ?_ ?_
  swap
  · rintro (u | e) (e' | v) - h <;> first | exact h | exact ⟨h, rfl⟩
  unfold session.read_proof parse
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, bind_assoc, pure_bind, lift]
  refine Glaze.Runs.step (spec_mono (reader_new_spec x) ?_)
  rintro r ⟨-, h0⟩
  rw [run_bind]
  refine (array_reads h0 32#usize).bind (fun u r1 v s1 _ q1 h1 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono (depth_spec c.words ℓ.attempts (by have := c.size; rw [hl.2]; omega)) fun d hd => ?_)
  rw [hl.2] at hd
  rw [run_bind, show K.depth = d.val from hd.symm]
  refine (arrays_reads h1 64#usize d).bind (fun u2 r2 v2 s2 _ q2 h2 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  obtain ⟨a, ea, ha⟩ := spec_imp_exists sizes_eq
  obtain ⟨w1, w2⟩ := widths_eq c ha
  simp only [ea, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono (masked_len_spec c.words _ _ (by simp) w2) fun n hn => ?_)
  rw [w1] at hn
  unfold signed
  simp only [bind_assoc]
  rw [run_bind, ← hn]
  refine (take_reads h2 n).bind (fun u3 r3 v3 s3 _ q3 h3 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono (unpack_masked_spec c.words u3 _ _ (by simp) w2) fun m hm => ?_)
  rw [w1, q3.1] at hm
  rw [run_bind, run_orElse]
  rcases eg : getSigned (entryWidths Γ) v3 with _ | y <;> rw [eg] at hm <;> rcases m with m | e <;> simp only [Res, formed, Option.elim] at hm
  · subst hm; simp only [branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  obtain ⟨-, g1, g2⟩ := getSigned_some (fun n hn => (widths_le c n hn).1) eg
  have wl : (entryWidths Γ).length = 311 := by simp [entryWidths, sizes_length]
  simp only [branch_ok, bind_tc_ok, Option.elim, Option.bind_eq_bind, Option.bind_some]
  rw [run_bind]
  refine (folding_reads h3).bind (fun u4 r4 v4 s4 _ q4 h4 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono (done_spec h4) ?_)
  rintro _ rfl
  rw [run_bind, run_done]
  split
  · simp only [branch_ok, bind_tc_ok]
    have ml : m.val.length = 311 := by rw [← wl, ← g1, ← hm, ints_length]
    refine Glaze.Runs.ok ⟨q1, q2.1, ?_, hm, ml, fun v hv => ?_, q4⟩
    · show u2.val.length = Nat.clog 2 K.size
      rw [← hd, ← q2.2, ← q2.1]; simp
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (show v ∈ m.val from hv)
      have f := g2 i (by omega)
      have w := (widths_le c _ (List.getElem_mem (show i < (entryWidths Γ).length by omega))).2
      rw [← hm, getElem!_pos (ints m.val) i (by rw [ints_length]; omega), getElem!_pos _ i (by omega)] at f
      have p : (2 : ℤ) ^ ((entryWidths Γ)[i]'(by omega) - 1) ≤ 2 ^ 119 := pow_le_pow_right₀ (by norm_num) (by omega)
      simp only [ints, List.getElem_map, Relation.Fits] at f
      rw [abs_lt]; constructor <;> omega
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl

theorem proof_len_eq : names.proof_len key.group.val.d ℓ ⦃ r => r.val = K.proofLength ∧ r.val < 2 ^ 32 ⦄ := by
  obtain ⟨a, ea, ha⟩ := spec_imp_exists sizes_eq
  have ha' := tabled.1
  rw [ea, spec_ok] at ha'
  have e := (Nm.entry_widths c.isKey.row.1 a ha').2
  have w := (widths_eq c ha).1
  refine spec_mono (proof_len_spec c.words c.isKey.row.1 ℓ (by rw [hl.2]; exact c.size)) fun r hr => ?_
  have d := depth_le c
  have s : (entryWidths Γ).sum ≤ 311 * 120 := by
    have := List.sum_le_card_nsmul _ 120 fun n hn => (widths_le c n hn).2
    rwa [entryWidths, List.length_map, sizes_length, smul_eq_mul] at this
  rw [to_slice_val] at w
  rw [← e, w, hl.2] at hr
  unfold Signer.depth at d
  exact ⟨hr, by omega⟩

variable {call : session.Call} {b k : ℕ} {ct hash : Bytes} {o : List ℕ} (hc : CallIs Γ call b k ct hash o)
  {pid} {own own'} {L : Loose} (ho : @OwnIs Γ L K O pid b own own')
include hc ho
theorem listed_reads {r s} (h : Left r s) (a : Slot Γ) (i x : Usize) (hi : i.val = a) (hx : x.val = Γ.seat K.j b a) :
    Reading (fun u y => bytes u.val = y ∧ y.length < 2 ^ 32 ∧ (Γ.seat K.j b a = K.j → ∀ p ∈ own', k = p.k))
      (session.listed_proof key ℓ call i x own r) r (listed K own' b k hash o a) s := by
  have other (hz : Γ.seat K.j b a = K.j → own' = none) : Reading (fun u y => bytes u.val = y ∧ y.length < 2 ^ 32 ∧ (Γ.seat K.j b a = K.j → ∀ p ∈ own', k = p.k))
      (session.listed_proof key ℓ call i x none r) r (take K.proofLength) s := by
    unfold session.listed_proof Reading
    simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    refine Glaze.Runs.step (spec_mono (proof_len_eq c hl) fun n hn => ?_)
    rw [← hn.1, ← bind_some (take n.val s).run]
    refine (take_reads h n).bind (g := some) (fun u r1 v s1 q0 q1 h1 _ => ?_) fun e _ q0 => by
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok ⟨q0, rfl⟩
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, to_vec_eq]
    exact Glaze.Runs.ok ⟨q0, ⟨q1.1, by dsimp only; omega, fun e p hp => by rw [hz e] at hp; cases hp⟩, h1⟩
  have pl := c.isKey.set.2
  rcases own with _ | p <;> rcases own' with _ | y <;> simp only [OwnIs] at ho
  · unfold listed; rw [ite_self]; exact other fun _ => rfl
  by_cases e : Γ.seat K.j b a = K.j
  swap
  · have : session.listed_proof key ℓ call i x (some p) r = session.listed_proof key ℓ call i x none r := by
      unfold session.listed_proof
      dsimp only
      rw [if_neg fun q => e (Fin.ext (by rw [← hx, q, pl]))]
    unfold listed; rw [this, if_neg e]; exact other fun q => (e q).elim
  obtain ⟨-, p1, p2, p3, p4, p5, p6, p7, -⟩ := ho
  unfold listed session.listed_proof Reading
  rw [if_pos e]
  dsimp only
  rw [if_pos (UScalar.eq_of_val_eq (by rw [hx, e, pl])), run_bind, run_need]
  have ia : i.val < call.scores.val.length := by have := congrArg List.length hc.scores; have := hc.len; have := a.2; simp at *; omega
  have sc : o[a.val]! = (call.scores.val[i.val]).val := by rw [← hc.scores, ← hi, getElem!_pos _ _ (by simpa using ia)]; simp [nats]
  by_cases k1 : k = y.k
  swap
  · rw [if_pos (by simp only [bne_iff_ne, ne_eq]; intro q; exact k1 (by rw [← hc.hk, q, p2])), if_neg fun q => k1 q.1]
    exact Glaze.Runs.ok ⟨rfl, rfl⟩
  rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; exact UScalar.eq_of_val_eq (by rw [hc.hk, p2, k1]))]
  have hs : names.HASH.val = 48 := by simp [names.HASH]
  have full : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) call.hash () =
    ok call.hash.to_slice := rfl
  rw [full, bind_tc_ok]
  generalize ht : call.hash.to_slice = t
  replace ht : t.val = call.hash.val := by rw [← ht, to_slice_val]
  refine Glaze.Runs.step ?_
  step as ⟨t1, ht1, _⟩
  rw [ne_of_eq _ (slice_eq t t1), bind_tc_ok]
  have eqv : t.val = t1.val ↔ hash = y.hash := by
    rw [← hc.hh, ← p4, ht, ht1, hs, ← bytes_take, bytes_inj]
    simp
  by_cases k2 : hash = y.hash
  swap
  · rw [if_pos (by simpa [eqv] using k2), if_neg fun q => k2 q.2.1]
    exact Glaze.Runs.ok ⟨rfl, rfl⟩
  rw [if_neg (by simpa [eqv] using k2)]
  refine Glaze.Runs.step ?_
  step as ⟨z, hz⟩
  by_cases k3 : o[a.val]! = y.sent
  swap
  · rw [if_pos (by simp only [bne_iff_ne, ne_eq]; intro q; exact k3 (by rw [sc, ← hz, q, p5])), if_neg fun q => k3 q.2.2]
    exact Glaze.Runs.ok ⟨rfl, rfl⟩
  rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; exact UScalar.eq_of_val_eq (by rw [hz, ← sc, k3, p5])), if_pos ⟨k1, k2, k3⟩,
    vec_clone, bind_tc_ok]
  show Runs _ (some (Except.ok (y.proof, s))) _
  refine Glaze.Runs.ok ⟨rfl, ?_⟩
  first | exact ⟨p6, p7, (fun _ q hq => by cases hq; exact k1), h⟩ | exact ⟨⟨p6, p7, (fun _ q hq => by cases hq; exact k1)⟩, h⟩

theorem proofs_read {r s} (h : Left r s) (x : Slice Usize) (hx : nats x.val = List.ofFn fun a => (Γ.seat K.j b a).val) :
    Reading (fun u y => owned u.val = y ∧ y.length = Γ.row.active ∧ (∀ v ∈ y, v.length < 2 ^ 32) ∧ ∀ p ∈ own', k = p.k)
      (session.read_proofs key ℓ call x own r) r ((List.finRange _).mapM (listed K own' b k hash o)) s := by
  have xl : x.val.length = Γ.row.active := by simpa using congrArg List.length hx
  have := row_sizes c.isKey.row.1
  have := @usize_big
  unfold session.read_proofs session.read_proofs_loop Reading
  refine map_loop _ _ _ (fun l s z => z.1.b = r.b ∧ Left z.1 s ∧ owned z.2.val = l ∧ (∀ v ∈ l, v.length < 2 ^ 32) ∧
    ∀ a : Slot Γ, a.val < l.length → Γ.seat K.j b a = K.j → ∀ p ∈ own', k = p.k) _ _ (by simp [xl]) _ _ ⟨rfl, h, rfl, by simp, by simp⟩ ?_ ?_
  · rintro i hi it it' ⟨r1, v⟩ l s1 e hl' ⟨q0, q1, q2, q3, q4⟩
    simp only [session.read_proofs_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine Glaze.Runs.step ?_
    step as ⟨y, hy⟩
    have vy : y.val = Γ.seat K.j b ⟨i.val, hi⟩ := by
      have := congrArg (·[i.val]!) hx
      simp only [getElem!_pos (nats x.val) i.val (by simpa [xl] using hi), getElem!_pos (List.ofFn _) i.val (by simpa using hi)] at this
      simpa [nats, hy] using this
    rw [← bind_some (listed K own' b k hash o ⟨i.val, hi⟩ s1).run]
    refine (listed_reads c hl hc ho q1 ⟨i.val, hi⟩ i y rfl vy).bind (g := some) (fun u r2 w s2 p0 p1 p2 _ => ?_) fun e _ p0 => by
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok ⟨_, rfl, p0.trans q0, rfl⟩
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    have vl : v.val.length = i.val := by rw [← hl', ← q2]; simp [owned]
    refine Glaze.Runs.step ?_
    step as ⟨v1, hv⟩
    refine Glaze.Runs.ok ⟨_, rfl, p0.trans q0, p2, by simp [hv, ← q2, ← p1.1, owned], fun z hz => ?_, fun a ha => ?_⟩
    · rcases List.mem_append.1 hz with hz | hz
      · exact q3 z hz
      · rw [List.mem_singleton.1 hz]; exact p1.2.1
    · rcases Nat.lt_or_ge a.val l.length with lt | ge
      · exact q4 a lt
      · obtain rfl : a = ⟨i.val, hi⟩ := Fin.ext (by simp at ha; dsimp only; omega)
        exact p1.2.2
  · rintro it it' ⟨r1, v⟩ l s1 e hl' ⟨q0, q1, q2, q3, q4⟩
    simp only [session.read_proofs_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, q0, ⟨q2, hl', q3, fun p hp => ?_⟩, q1⟩
    rcases own with _ | p' <;> cases hp
    · exact ho.elim
    · obtain ⟨a, ha⟩ := ho.1
      exact q4 a (by rw [hl']; exact a.2) ha p rfl

end An

end Refine.Pingo
