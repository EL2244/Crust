import Refine.Pingo.Proof.Steps.Frame
import Refine.Mldsa.Proof.Hash
/-! # Reveal -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
variable {Γ : Family} [Ext] {key : key.Key} {K : Signer Γ} {O : Outside} {live}

/-- The frame of a step whose refusal on a used block may be of any kind. -/
theorem block_frame' (c : Ctx key K O live) {p : session.Pool} {pool ready x tr m} (hk : p.key.val = key) (hl : IsLayout K p.layout)
    (hs : StageIs K O live (.Ready pool ready) (.ready x tr m)) (req : Slice U8) (f : Pool → Bytes → List Roots → ℕ → Block → P (Bytes × Block))
    (k : core.result.Result (Usize × session.Block) Abort × session.Rooted × wire.Reader → Result (core.result.Result (alloc.vec.Vec U8) Abort × session.Pool))
    (err : ∀ e q r, k (.Err e, q, r) = ok (.Err e, { p with stage := .Ready q ready }))
    (used : ∀ b s v, (f x tr m b .used s).run ≠ some (.ok v))
    (go : ∀ (b : Usize) u q r s, b.val < K.blocks → Left r s → BlockIs K O x.pid tr b.val u x.blocks[b.val]! → bytes q.pid.val = x.pid →
      q.blocks.length = K.blocks → Runs (k (.Ok (b, u), q, r)) (f x tr m b.val x.blocks[b.val]! s).run (Left' K O p q ready x tr b.val)) :
    Runs (wire.Reader.new req >>= fun r => session.take pool r >>= k) (blocking f (bytes req.val) (.ready x tr m))
      (Gave (Stands K O live key)) := by
  obtain ⟨hr, ht, hm⟩ := hs
  have nb : x.blocks.length = K.blocks := hr.2.2.2.2.2.1
  refine Runs.step (spec_mono (reader_new_spec req) fun r ⟨_, h0⟩ => Runs.step (spec_mono (take_block c hr h0) ?_))
  rintro ⟨y, q, r'⟩ ⟨-, h⟩
  simp only [blocking, nb]
  split_ifs at h ⊢ with h1 h2
  · obtain ⟨rfl, rfl⟩ := h
    rw [err]; exact Runs.ok ⟨rfl, hk, hl, hr, ht, hm⟩
  · obtain ⟨rfl, rfl⟩ := h
    rw [err]; exact Runs.ok ⟨rfl, hk, hl, hr, ht, hm⟩
  obtain ⟨b, u, rfl, hb, l, hu, hq, e1, -, e3, ha⟩ := h
  rw [← hb] at h2 ⊢
  have lst : ∀ w y, Listing K { q with blocks := w } { x with blocks := y } ready.roots m := fun w y =>
    ⟨hm.1, hm.2.1, fun a => ⟨by have := (hm.2.2 a).1; unfold KappaIs at this ⊢; dsimp only; rw [e3]; exact this, (hm.2.2 a).2⟩⟩
  have run := go b u q r' _ (by omega) l hu (e1 ▸ hr.1) hq.2.2.2.2.1
  rcases hy : (f x tr m b.val x.blocks[b.val]! ((bytes req.val).drop 2)).run with _ | (e | v) <;> rw [hy] at run
  · exact run
  · exact spec_mono run fun a e => by cases e; exact ⟨rfl, hk, hl, hq, ht, lst q.blocks _⟩
  · refine spec_mono run ?_
    rintro _ ⟨out, u', w, rfl, e, hw, hu'⟩
    exact ⟨e, hk, hl, hq.put (by omega) u' _ hu' (.inr (ha fun hx => used _ _ _ (hx ▸ hy))) w hw, ht, lst w _⟩

theorem wipe_bytes {N : Usize} (a : Std.Array U8 N) :
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) a ⦃ _ => True ⦄ := by
  have : ∀ l, ∃ m, zeroize.each (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes).zeroize l = ok m := fun l => by
    induction l with
    | nil => exact ⟨_, rfl⟩
    | cons x l ih =>
      obtain ⟨m, e'⟩ := ih
      obtain ⟨y, e⟩ : ∃ y, (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes).zeroize x = ok y := ⟨_, rfl⟩
      exact ⟨_, by rw [zeroize.each, e, bind_tc_ok, e', bind_tc_ok]⟩
  obtain ⟨m, e⟩ := this a.val
  simp [Array.Insts.ZeroizeZeroize.zeroize, e]
theorem fin_prefix {n : ℕ} {β : Type} (k : ℕ) (hk : k ≤ n) (g : Fin n → List β) (g' : ℕ → List β) (h : ∀ i : Fin n, g i = g' i.val) :
    ((List.finRange n).filter fun a => decide (a.val < k)).flatMap g = (List.range k).flatMap g' := by
  have e : (List.range n).filter (fun a => decide (a < k)) = List.range k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [List.range_add, List.filter_append, List.filter_eq_self.2 (by simp), List.filter_eq_nil_iff.2 (by simp), List.append_nil]
  rw [← e, ← List.map_coe_finRange_eq_range, List.filter_map, List.flatMap_map]
  exact List.flatMap_congr fun i _ => h i

theorem gates_spec (c : Ctx key K O live) (b : ℕ) (n party : Usize) (ct : Digest) (actives : alloc.vec.Vec Usize) (out) (hn : n.val = Γ.row.f + 1)
    (hp : party.val = K.party K.j) (ha : nats actives.val = List.ofFn fun a => (Γ.seat K.j b a).val) (ho : out.val = []) :
    session.Pool.reveal_loop0 ⟨0#usize, n⟩ key.group key.set key.place key.seeds key.pairs key.turns party ct actives out ⦃ r => bytes r.val =
      ((List.finRange _).filter fun a => Keeps a).flatMap fun a => K.gate (Γ.seat K.j b a) (bytes ct.val) K.j (Γ.seat K.j b a) ⦄ := by
  have f := c.facts
  have big := @usize_big
  let g (i : ℕ) : Bytes := if h : i < Γ.row.active then K.gate (Γ.seat K.j b ⟨i, h⟩) (bytes ct.val) K.j (Γ.seat K.j b ⟨i, h⟩) else []
  rw [show (fun a : Slot Γ => decide (Keeps a)) = fun a => decide (a.val < Γ.row.f + 1) from funext fun a => decide_eq_decide.2 Nat.lt_succ_iff.symm,
    fin_prefix _ f.1 _ g fun i => by simp [g]]
  obtain ⟨la, ga⟩ := get_of_map ha
  unfold session.Pool.reveal_loop0
  refine index_loop _ (fun k (v : alloc.vec.Vec U8) => bytes v.val = (List.range k).flatMap g ∧ v.val.length = 32 * k) _ _ _ _ (by simp)
    ⟨by simp [ho], by simp [ho]⟩ ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    simp only [session.Pool.reveal_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    have hi' : i.val < Γ.row.active := by omega
    step as ⟨u, hu⟩
    step as ⟨u', hu'⟩
    have eu : u.val = (Γ.seat K.j b ⟨i.val, hi'⟩).val := hu ▸ ga ⟨i.val, hi'⟩ (by omega)
    step with c.set_spec _ u' (hu' ▸ hu ▸ eu) as ⟨w, hw⟩
    step with gate_spec c _ K.j _ u party w ct eu hp hw as ⟨y, hy⟩
    step as ⟨t, ht⟩
    step as ⟨v1, hv⟩
    exact ⟨_, rfl, by simp [hv, h1, ht, hy, List.range_succ, g, hi'], by simp [hv, h2, ht]; omega⟩
  · rintro it it' v e ⟨h1, -⟩
    simp only [session.Pool.reveal_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hn ▸ h1⟩

theorem covers_spec (c : Ctx key K O live) (b : ℕ) (party turn slot : Usize) (ct : Digest) (sd) (a : Slot Γ) (hp : party.val = K.party K.j)
    (ht : turn.val = b % Γ.turns) (ha : K.slot b = some a) (hs : slot.val = a) : let ρ := key.group.val.d.row
    session.Pool.reveal_loop1 ⟨0#usize, ρ.t⟩ key.group key.set key.place key.seeds key.pairs key.turns ρ.t ρ.n ρ.f ρ.active ρ.dev1 ρ.dev2 ρ.b
      ρ.level ρ.chain party turn slot ct sd ⦃ r => bytes r.val = ((List.finRange _).filter fun p => K.j ∈ Γ.keepers b ∧ ¬ Γ.Active b p).foldl
        (fun sd p => covered (bytes ct.val) (K.party p) (K.party K.j) (K.gate p (bytes ct.val) p K.j) sd) (bytes sd.val) ⦄ := by
  intro ρ
  have keep : K.j ∈ Γ.keepers b ↔ slot.val ≤ ρ.f.val := by
    rw [hs, c.row.1.f]
    simp only [Family.keepers, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a', k, e⟩ => by rw [← c.slot_iff, ha] at e; cases e; exact k, fun k => ⟨a, k, (c.slot_iff b a).1 ha⟩⟩
  let g (y : Bytes) (p : Place Γ) := if K.j ∈ Γ.keepers b ∧ ¬ Γ.Active b p then
    covered (bytes ct.val) (K.party p) (K.party K.j) (K.gate p (bytes ct.val) p K.j) y else y
  have T := c.row.1.T
  rw [List.foldl_filter]
  unfold session.Pool.reveal_loop1
  refine index_loop _ (fun k (v : Std.Array U8 48#usize) => bytes v.val = ((List.finRange _).take k).foldl g (bytes sd.val)) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' v hi e h1
    have hi : i.val < Γ.row.T := T ▸ hi
    have nx : ((List.finRange _).take (i.val + 1)).foldl g (bytes sd.val) = g (bytes v.val) ⟨i.val, hi⟩ := by
      rw [List.take_succ_eq_append_getElem (by simpa using hi), List.foldl_append, ← h1]; simp
    simp only [session.Pool.reveal_loop1.body, e, bind_tc_ok, uncurry_apply_pair, nx]
    split
    · step with ((seats Γ K.j _ c.row).2.1 turn (ht ▸ Nat.mod_lt _ c.turns.1)).2 ⟨i.val, hi⟩ i rfl as ⟨o, ho, _⟩
      rw [ht, Nm.active_mod] at ho
      split
      · have idle : ¬ Γ.Active b ⟨i.val, hi⟩ := by rw [← ho]; cases o <;> simp_all
        step with c.set_spec ⟨i.val, hi⟩ i rfl as ⟨w, hw⟩
        step with gate_spec c ⟨i.val, hi⟩ ⟨i.val, hi⟩ K.j i w party ct rfl hw hp as ⟨y, hy⟩
        step with c.set_spec ⟨i.val, hi⟩ i rfl as ⟨w', hw'⟩
        step as ⟨t, ht'⟩
        step with cover_spec c.laws ct w' party t v (by simp [ht']) as ⟨v1, hv⟩
        step with wipe_bytes as ⟨z⟩
        exact ⟨_, rfl, by simp only [g]; rw [if_pos ⟨keep.2 (by scalar_tac), idle⟩, hv, hw', hp, ht', to_slice_val, hy]⟩
      · have act : Γ.Active b ⟨i.val, hi⟩ := by rw [← ho]; cases o <;> simp_all
        exact (spec_ok _).2 ⟨_, rfl, by simp only [g]; rw [if_neg fun h => h.2 act]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp only [g]; rw [if_neg fun h => by have := keep.1 h.1; scalar_tac]⟩
  · rintro it it' v e h1
    simp only [session.Pool.reveal_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [h1, List.take_of_length_le (by simp; exact T.ge)]
    congr 1; funext y p; simp only [g, decide_eq_true_eq]

variable (c : Ctx key K O live) {p s} (h : Stands K O live key p s)
include c h

theorem reveal_step (x ctx msg : Slice U8) :
    Runs (session.Pool.reveal p x ctx msg) (blocking (fun y tr _ b => K.reveal y tr b (bytes ctx.val) (bytes msg.val)) (bytes x.val) s) (Gave (Stands K O live key)) := by
  unfold session.Pool.reveal
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  split <;> try exact unready h (by simp [*]) _ _
  rename_i pool ready hp
  obtain ⟨hk, hl, hs⟩ := h
  rw [hp] at hs
  cases s <;> try exact hs.elim
  rename_i y tr m
  have htr : bytes ready.tr.val = tr := hs.2.1
  refine block_frame' c hk hl hs x _ _ (fun e q r => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]) ?_ ?_
  · intro b s v
    simp only [Signer.reveal, run_bind, run_need, run_take]
    split_ifs <;> simp [run_throw]
    split <;> simp
  intro b u q r s hb l hu hq nq
  have f := c.facts
  have m64 := c.words.max
  have nq' : q.blocks.val.length = K.blocks := nq
  have := c.size
  have act := c.row.1.active
  subst hk
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Signer.reveal, run_bind, run_need]
  refine Runs.step ?_
  step with c.set_spec K.j _ c.isKey.set.2 as ⟨party, hparty⟩
  refine Runs.step ?_
  step with Mldsa.mu_spec as ⟨o, ho1, ho2⟩
  rcases o with _ | mu
  · rw [if_neg (by simpa using ho1)]
    simp only [core.option.Option.ok_or, bind_tc_ok, branch_err, residual_err]
    exact Runs.ok rfl
  have emu : bytes mu.val = Fips204.real.h (K.tr ++ format (bytes ctx.val, bytes msg.val)) 64 := by
    rw [ho2 mu rfl, c.isKey.names.2]; simp [format, Fips204.integerToBytes]
  rw [if_pos (by simpa using ho1), ← emu]
  simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok, Option.bind_eq_bind, Option.bind_some]
  have := c.turns
  refine Runs.step ?_; step with (Ctx.turns_spec c) as ⟨n, hn⟩
  refine Runs.step ?_; step as ⟨turn, ht⟩
  rw [hn] at ht
  refine Runs.step ?_; step as ⟨i1, h1⟩
  rw [show 64 * Γ.row.active = i1.val by omega]
  refine (take_reads l i1).bind (fun cms r5 v s5 _ ⟨ec, lc⟩ l5 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  subst ec
  have sc : Short cms := by simp at lc; simp [lc]; omega
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  generalize y.blocks[b.val]! = z at hu
  cases u <;> cases z <;> (try exact hu.elim) <;> (try exact Runs.ok rfl)
  · simp only [run_bind]
    refine (array_reads l5 64#usize).bind (fun sum r7 v s7 _ es l7 _ => ?_) fun e r' _ => ?_
    swap
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
    subst es
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_done]
    refine Runs.step ?_; step with done_spec l7 as ⟨d, hd⟩
    subst hd
    split
    swap
    · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
    simp only [branch_ok, bind_tc_ok]
    refine Runs.some ?_
    step with content_spec c.laws ready.tr b mu cms sum sc as ⟨ct, hct⟩
    step with ((seats Γ K.j _ c.row).2.1 turn (ht ▸ Nat.mod_lt _ this.1)).1 as ⟨actives, ha⟩
    have := c.row.1.f
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step with gates_spec c b.val i4 party ct actives (alloc.vec.Vec.with_capacity U8 i3) (by omega) hparty (by simpa [ht, seat_mod] using ha) rfl as ⟨out, hout⟩
    step as ⟨old, back, _, hback⟩
    exact ⟨_, .Approved ct, _, rfl, by rw [hout, hct, htr], by simp [hback], Or.resolve_right hu id, by rw [hct, htr]⟩
  · rename_i early drawn leaves a sd cm
    obtain ⟨u1, u2, u3, u4⟩ := hu
    simp only [run_bind]
    refine Runs.step ?_; step with Nm.cell_bytes_val as ⟨i2, h2⟩
    have := hl.2
    refine Runs.step ?_; step as ⟨i3, h3⟩
    rw [show K.size * 1920 = i3.val by rw [h3, h2, this]]
    refine (take_reads l5 i3).bind (fun padded r7 v s7 _ ⟨es, lp⟩ l7 _ => ?_) fun e r' _ => ?_
    swap
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
    subst es
    have sp : Short padded := by
      have : padded.val.length = i3.val := by simpa using lp
      rw [h2] at h3
      show padded.val.length < _
      omega
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_done]
    refine Runs.step ?_; step with done_spec l7 as ⟨d, hd⟩
    subst hd
    split
    swap
    · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
    simp only [branch_ok, bind_tc_ok, Option.bind_eq_bind, Option.bind_some, run_orElse]
    refine Runs.step ?_; step with c.own_slot b.val turn ht as ⟨o1, ho⟩
    obtain ⟨a0, e0⟩ := Option.isSome_iff_exists.1 ((c.slot_some b.val).2 u1.1)
    rw [e0] at ho ⊢
    obtain ⟨slot, rfl, hslot⟩ := Option.map_eq_some_iff.1 ho
    have := a0.2
    have lc' : cms.val.length = 64 * Γ.row.active := by simp at lc; omega
    simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok, Option.elim, Option.bind_some, run_need]
    refine Runs.step ?_; step as ⟨i4, h4⟩
    refine Runs.step ?_; step as ⟨i5, h5⟩
    refine Runs.step ?_; step as ⟨i6, h6⟩
    refine Runs.step ?_; step as ⟨t, ht1, ht2⟩
    have et : bytes t.val = ((bytes cms.val).drop (64 * a0.val)).take 64 := by
      rw [ht1, ← bytes_drop, ← bytes_take, List.slice, h6, h5, h4, hslot]; simp
    rw [Nm.full_index, bind_tc_ok, ne_of_eq _ (slice_eq _ _), bind_tc_ok, ← et, ← u4]
    by_cases ne : t.val = drawn.cm.val
    swap
    · rw [if_pos (by simp [ne]), if_neg (by simpa using ne)]; exact Runs.ok rfl
    rw [if_neg (by simp [ne]), if_pos (by simpa using ne)]
    refine Runs.some ?_
    step with sum_spec c.laws q.pid b padded sp as ⟨g, hg⟩
    step with content_spec c.laws ready.tr b mu cms g sc as ⟨ct, hct⟩
    step as ⟨sd0, hsd⟩
    step with covers_spec c b.val party turn slot ct sd0 a0 hparty ht e0 hslot as ⟨out, hout⟩
    simp only [to_vec_eq, bind_tc_ok]
    step as ⟨old, back, _, hback⟩
    step as ⟨s2, hs2⟩
    have ect := hct
    rw [htr, hg, hq] at ect
    exact ⟨_, .Bound early drawn ⟨ct, mu, ⟨cms⟩, ⟨padded⟩⟩, _, rfl, by simp only [vec_mk_val, hs2, to_slice_val]; rw [hout, ect, hsd, u3],
      by simp [hback], u1, u2, ect, rfl, rfl, rfl, by simpa using lc', by rw [lp, h3, h2, hl.2]⟩

end Refine.Pingo
