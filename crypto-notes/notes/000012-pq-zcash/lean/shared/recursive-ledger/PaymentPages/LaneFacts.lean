import PaymentPages.PageGround
/-! The lane's facts, read on txsOf. -/
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe
variable {S : Setup}
theorem order_perm_L : ∀ f l, order S f l ~ l
  | 0, _ => .refl _
  | f + 1, l => by
    unfold order; split
    · next y h => exact ((order_perm_L f y.2).cons _).trans (Lane.pick_perm h)
    · exact .refl _
abbrev Sx := (Nat × Bool × Sec Bytes) × W4 × Int
def Tx.sx (x : Tx) : Option Sx := x.sec.map (·, x.id, x.pub)
variable (S) in
def lvOf (c : List Blk) : List (LBlk W4) := lblks S.o S.b0.par (lzOf c) (chOf S c)
variable (S) in
def lbOf (b : Blk) (r : List Blk) : LBlk W4 := let x := ((next S (state S r) b).map (·.2)).getD ([], []); ((cutG b.2.2).1, ChainCircuits.Blk.heads S.o S.b0.par x.1, x.2)
theorem lv_cons {b r} : lvOf S (b :: r) = lbOf S b r :: lvOf S r := rfl
theorem lv_len : ∀ {c}, (lvOf S c).length = c.length | [] => rfl | _ :: _ => congrArg (· + 1) lv_len
theorem lvOf_suf {r} : ∀ {c}, r <:+ c → lvOf S r <:+ lvOf S c
  | [], h => by cases eq_nil_of_suffix_nil h; exact suffix_refl _
  | _ :: _, h => (suffix_cons_iff.1 h).elim (· ▸ suffix_refl _) fun h => (lvOf_suf h).trans (suffix_cons ..)
theorem run_suf {o} {c : Cf W4 Bytes} {B lv s y r} (h : (laneBuilt o c).Run lv s) (k : laneC o c lv ⊆ B) (e : y :: r <:+ lv) :
    ∃ u u', block o c u r.length y.1 y.2.1 y.2.2 = .ok u' ∧ cBlock c u y ⊆ B := by
  induction h with
  | nil => simp at e
  | cons a b ih =>
    have k := append_subset.1 k
    rcases suffix_cons_iff.1 e with e | e
    · cases e; exact ⟨_, _, b, (run_lim a k.2).2 ▸ k.1⟩
    · exact ih k.2 e
theorem blk_lim {o} {c : Cf W4 Bytes} {B u u' n} {y : LBlk W4} (a : block o c u n y.1 y.2.1 y.2.2 = .ok u') (h : cBlock c u y ⊆ B) :
    (reads (c.lim B)).secs y = (reads c).secs y ∧ ∀ x ∈ (reads c).secs y, cSec c x ⊆ B := by
  obtain ⟨b, d, a⟩ := bind_ok a; obtain ⟨k, g, _⟩ := bind_ok a
  simp only [cBlock, d, g, Lane.th, Option.toList, flatMap_singleton, append_subset] at h
  have h1 := h.1
  have sx := fun x m => sec_lim (c := c) (x := x) fun _ z => h1 (mem_flatMap.mpr ⟨x, m, z⟩)
  have fr : ∀ x ∈ b.free, _ := fun x m => sx ((b.y, false, x), _, 0) (mem_append_right _ (mem_append_left _ (mem_map_of_mem m)))
  have e1 : secsOf (c.lim B) b y.2.1 = secsOf c b y.2.1 := by
    unfold secsOf; rw [(sx _ (mem_append_right _ (mem_append_right _ (.head _)))).1, map_congr_left fun x m => by rw [(fr x m).1]]; rfl
  exact ⟨(secs_eq (c := c.lim B) d).trans (e1.trans (secs_eq d).symm), fun x m _ z => h1 (mem_flatMap.2 ⟨x, secs_eq d ▸ m, z⟩)⟩
theorem run_exp {P : Lane.Par Nat Bytes} {o c t} : ∀ {l s}, Lane.run P s (Lane.blockItems l o c) = some t → ∀ x ∈ l, x.exp = 0 ∨ s.ht ≤ x.exp
  | [], _, _ => nofun
  | x :: r, s, h => by
    obtain ⟨s1, a, b⟩ := Option.bind_eq_some_iff.1 h
    refine forall_mem_cons.2 ⟨?_, (Lane.apply_total P a).2 ▸ run_exp b⟩
    have a : Lane.apply P s x = some s1 := a
    simp only [Lane.apply, Option.bind_eq_some_iff] at a
    obtain ⟨_, _, _, _, _, _, f⟩ := a
    exact (Option.ite_none_right_eq_some.1 f).1.2.1
theorem mints_ids {P : Lane.Par Nat Bytes} {mu} : ∀ {l j}, Lane.mintsOf P mu j l = (Lane.idsOf P mu j l).filter (·.2.kind != 0)
  | [], _ => rfl
  | o :: r, j => by
    rw [Lane.mintsOf, Lane.idsOf, filter_append, mints_ids]; congr 1
    cases P.h Lane.tId [mu, P.num j] <;> by_cases k : o.kind = 0 <;> simp [k]
variable {Sg D D2 BL Sh} {c0 : List Blk} (G : Ground S Sg D D2 BL Sh c0) {b r} (e : b :: r <:+ c0)
include G e
theorem raw_perm : txsOf S b ~ (((lbOf S b r).2.1.zip (bodies S b)).zip (readB S.c (cutG b.2.2).1).1).map (fun z => ⟨z.1.1.txid, z.1.2, z.2⟩) ++
      (readB S.c (cutG b.2.2).1).2.map (fun z => ⟨(reads S.c).dig z, none, z⟩) ∧
    (lbOf S b r).2.1 = (bodies S b).map fun t => ⟨t.m S.o S.b0.par, t.lane, t.coin, toInt t.vbal, t.fee.toNat⟩ := by
  have h : (lbOf S b r).2.1 = (bodies S b).map fun t => ⟨t.m S.o S.b0.par, t.lane, t.coin, toInt t.vbal, t.fee.toNat⟩ := by
    rw [← (G.blk b r e).2.2 _ rfl, map_map]; rfl
  refine ⟨(order_perm_L ..).trans (.of_eq ?_), h⟩
  rw [h]; congr 1
  generalize bodies S b = l; generalize (readB S.c (cutG b.2.2).1).1 = m
  induction l generalizing m <;> cases m <;> simp_all
theorem secs_perm : (txsOf S b).filterMap Tx.sx ~ (reads S.c).secs (lbOf S b r) := by
  refine (((order_perm_L ..).filterMap _)).trans (.of_eq ?_)
  rw [Reads.secs, (raw_perm G e).2, filterMap_append, filterMap_map, filterMap_map, zip_map_left, filterMap_map, ← filterMap_eq_map]; rfl
variable (off : S.c.off = 0) (lc : laneC S.o S.c (lvOf S c0) ⊆ BL)
include off lc
theorem blk_facts : ((reads (S.c.lim BL)).secs (lbOf S b r) = (reads S.c).secs (lbOf S b r) ∧ ∀ x ∈ (reads S.c).secs (lbOf S b r), cSec S.c x ⊆ BL) ∧
    ∃ u u' w, TransparentLane.Acc S.o S.c u r.length (lbOf S b r) u' w :=
  let ⟨_, _, a, h⟩ := run_suf G.run.run.1 lc (lvOf_suf e); let ⟨w, A⟩ := block_ok off a; ⟨blk_lim a h, _, _, w, lv_len (S := S) ▸ A⟩
/-- the block's mints are the rows of its txs -/
theorem mints_perm : (txsOf S b).flatMap (fun x => x.sec.toList.flatMap fun _ => conv S.c (x.rows S)) ~ (lbOf S b r).2.2 := by
  obtain ⟨_, _, _, _, A⟩ := blk_facts G e off lc
  rw [A.owed]; refine .trans (.of_eq ?_) ((secs_perm G e).flatMap_right _)
  rw [filterMap_eq_flatMap_toList]; refine .trans ?_ flatMap_assoc.symm; refine flatMap_congr fun ⟨i, t, z⟩ _ => ?_
  cases z; rfl
  simp only [Tx.sx, Tx.rows, Option.toList, Option.map_some, flatMap_singleton, TransparentLane.reads, conv, idsX, Lane.itemIds, Lane.itemMints, mints_ids, ← filter_flatMap, filter_filter]
  congr 1; exact filter_congr fun m _ => by simp only [isMint]; cases m.2.kind != 0 <;> simp
/-- a section's rows are its outputs; it is in time -/
theorem sec_facts {x z} (m : x ∈ txsOf S b) (s : x.sec = some z) : (z, x.id, x.pub) ∈ (reads S.c).secs (lbOf S b r) ∧ (x.rows S).map (·.2) = z.2.2.outs ∧
    (z.2.2.exp = 0 ∨ 1 + r.length ≤ z.2.2.exp) ∧ (z.2.2.dig S.c).isSome := by
  have h : (z, x.id, x.pub) ∈ _ := (secs_perm G e).subset (mem_filterMap.2 ⟨x, m, by rw [Tx.sx, s]; rfl⟩)
  obtain ⟨_, _, _, w, A⟩ := blk_facts G e off lc
  have d := A.ctx _ h
  simp only [whole, Bool.and_eq_true, beq_iff_eq] at d
  refine ⟨h, ?_, ?_, d.1.1⟩
  · have o : (TransparentLane.item S.c z x.id x.pub).outs = z.2.2.outs := by unfold TransparentLane.item; split <;> simp [Lane.Item.outs, Sec.tx]
    have d := d.2
    simp only [Tx.rows, s, Option.toList, flatMap_singleton, idsX, Lane.itemIds, o] at d ⊢
    split at d
    · rw [eq_nil_of_length_eq_zero d.symm]; rfl
    · rw [flatMap_singleton] at d ⊢; exact Lane.ids_all d
  · rw [secs_eq A.dec] at h
    obtain ⟨_, ⟨t, _⟩ | ⟨_, g, t⟩⟩ := sec_tx h
    · simp only [secsOf, mem_append, mem_filterMap, mem_map, mem_singleton] at h
      rcases h with ⟨⟨_, _ | _⟩, _, h⟩ | ⟨_, _, h⟩ | h
      · cases h
      · cases (Prod.mk.inj (Option.some.inj h)).1; cases t
      · cases (Prod.mk.inj h).1; cases t
      · cases (Prod.mk.inj h).1; exact .inr (Nat.le_of_eq A.ht.2.symm)
    · obtain ⟨_, p, q⟩ := A.run
      exact (A.ht.1.symm.trans A.ht.2) ▸ run_exp q _ (p.symm.subset t)
end LedgerRules.HushGames.OnceLinks
