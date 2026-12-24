import CoordinatorProg.LineNoteA
/-! The entry l_note. -/
namespace Threshold.JPf.Ln
open E2E hiding Vec Head PartySlot
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Moulin.Out.L Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {o : Ops} {c : Lot} {B : Ledger}
variable {pub sec inp msg priv coins : Vec}

def Noting (o : Ops) (x : Option (Lot × Ledger)) (sec : Vec) (l : Events) : Prop := ∃ a : Vec, l = [.commit (a.toList, sec.toList), .reply [] []] ∧ Rep o x a.toList
theorem nt_yes {a : Vec} (h : BRep c B a) : Noting o (some (c, B)) sec [.commit (a.toList, sec.toList), .reply [] []] := ⟨a, rfl, h⟩
def wOf (v : Word) (w : Nat → Fq) : Nat → Fq := match v with | .wrnd w => (w.getD · 0) | _ => w
theorem nt_keep {v : Word} {w : Nat → Fq} (h : ∀ u, v ≠ .wrnd u) : wOf v w = w := by cases v <;> first | rfl | exact absurd rfl (h _)
theorem nt_eq {x : Bytes} (h1 : 2 ≤ B.round) (h2 : B.round ≤ 20) : note o c B x = ((c.bare B.round).read x).map fun y =>
    let e := fun j => (y.1.x.com.ents j).q; let fit := B.round = 20 ∧ FitAll ptQ c.R.f c.R.S e 0 c.lens.2
    { B with round := B.round + 1, ths := E2E.upd B.ths (B.round + 1) (pubH o (.view (B.ths B.round) { y.1.x.com with aux := [y.2.2] })), ok := decide fit
             w := if fit then fun t => B.w t + (readLong ptQ c.R.f c.R.S e 65536).getD t 0 else wOf y.1.x.com.word B.w } := by
  rw [L.note, if_neg (by omega), if_neg (by omega)]; rfl
theorem note_off (sp : pub.size = 2 ^ 19) (bp : Bnd pub 256) (h : rd pub 0 = 0 ∨ 20 < rd pub 0) :
    l_note.Gives O [pub, sec, inp, msg, priv, coins] (Noting o none sec) := by
  vc_start
  vc
  vc_split
  · omega
  vc_split
  · omega
  vc
  vc_split
  · omega
  vc
  exact ⟨_, rfl, nt_none sp bp⟩
theorem note_first (T : Tied O o) (h : BRep c B pub) (bi : Bnd inp 256) (e : B.round = 1) :
    l_note.Gives O [pub, sec, inp, msg, priv, coins] (Noting o ((note o c B inp.toList).map (c, ·)) sec) := by
  obtain ⟨sp, bp⟩ := h.size
  obtain ⟨n1, n2, -⟩ := h.fine.nums
  have r0 := h.round.1
  have pr := h.hd.1
  have q7 := pr.par.2.2.2.2.2.2.1
  have q8 := pr.par.2.2.2.2.2.2.2.1
  rw [rd_slice_lt (by omega)] at q7 q8
  replace q7 : rd pub 71 = _ := q7
  replace q8 : rd pub 72 = _ := q8
  obtain ⟨t1, t2, t3⟩ := h.task
  obtain ⟨y, hy⟩ := hear_some (s := slice pub 64 608) (x := 416) (by rw [pr.size]; omega) pr.bnd
  rw [L.note, if_pos e, length_toList']
  vc_start
  vc
  obtain rfl : m = c.R.places.length := by omega
  vc_split
  rotate_left
  · omega
  vc_split
  rotate_left
  · rw [if_pos hc]
    vc
    vc_split
    · omega
    vc
    exact ⟨_, rfl, nt_none sp bp⟩
  vc_step 1
  obtain rfl : load64_r = (encTask c.hd (some c.x.name)).length := h_load64.1.trans ((le_slice_zero (Nat.le_refl _)).trans t2)
  vc_call j_ids.spec O T c.U c.hd (some c.x.name) _ y _ _ _ inp 0 pr h.fine.sorted hy rfl t1.slice h.fine.task bi (by omega) hc
  obtain ⟨-, a1, a2, -, a3, a4, -⟩ := h_j_ids
  vc
  vc_split
  rotate_left
  · omega
  vc
  rw [if_neg (by omega)]
  have s1 : (slice hd 480 64).size = 64 := size_slice (by omega)
  have s2 : (slice inp 0 (64 * c.R.places.length)).size = 64 * c.R.places.length := size_slice (by omega)
  have kp : ∀ u, u < 544 ∨ (608 ≤ u ∧ u < 16384) ∨ 24576 ≤ u →
      rd (splice (splice pub 544 (slice hd 480 64)) 16384 (slice inp 0 (64 * c.R.places.length))) u = rd pub u := fun u hu => by
    rw [rd_splice_out (by omega), rd_splice_out (by omega)]
  obtain rfl : n = B.round := by omega
  refine nt_yes (nt_fin h (by omega) (by simp only [size_splice, sp]) ((bp.splice a2.slice).splice bi.slice) (fun u hu => kp u (by omega))
    (by rw [e]) (by rw [e]; rfl) (slice_y a4) ⟨(kp 1 (by omega)).trans h.round.2.2.2, fun z => by have := h.last z; omega⟩ ?_ (fun k hk => ?_)
    (Wd.keep (s := 4) h.w (by simp only [size_splice]) fun u x y => kp u (by omega)))
  · exact (slice_y a3 ▸ Has.splice (a := pub) (by omega)).keep size_splice fun u x y => rd_splice_out (by rw [bk_y] at y; omega)
  · dsimp only
    rw [post_tab _ _ hk, ← First.slice_y bi (by omega)]
    refine Has.of_slice (n := 64) ?_ (by simp only [size_splice]; omega)
    rw [slice_splice_in (by omega) (by omega) (by rw [size_splice]; omega), slice_slice (by omega), Nat.add_sub_cancel_left, Nat.zero_add]
theorem note_later (T : Tied O o) (h : BRep c B pub) (bi : Bnd inp 256) (e : 2 ≤ B.round ∧ B.round ≤ 20) :
    l_note.Gives O [pub, sec, inp, msg, priv, coins] (Noting o ((note o c B inp.toList).map (c, ·)) sec) := by
  obtain ⟨sp, bp⟩ := h.size
  obtain ⟨e1, e2⟩ := e
  have n1 := h.fine.nums.1
  have r0 := h.round.1
  have pr := h.hd.1
  have p9 : Params c.R (c.R.S.headD 0) (wr (slice pub 64 608) 9 B.round) :=
    pr.keep (by omega) ⟨size_wr.trans pr.size, pr.bnd.wr (by omega)⟩ fun k _ _ z _ _ => rd_wr_ne z
  have ok : B.ok = false := Bool.eq_false_iff.2 fun z => by have := h.last z; omega
  have r1 : rd pub 1 = 0 := by rw [h.round.2.2.2, ok]; rfl
  have sx : (slice pub 32768 491520).size = 491520 := size_slice (by omega)
  have wx : W4 (slice pub 32768 491520) 30752 65536 B.w := Wd.slice (s := 4) h.w (u := 32768) (by omega) (by omega) (by omega)
  have fin : ∀ {a t : Vec} {th : Y} {w : Nat → Fq} {b : Bool}, a.size = 2 ^ 19 → Bnd a 256 → (∀ u, 2 ≤ u → u < 32768 → rd a u = rd pub u) →
      t.toList = bytesOf th → rd a 1 = b.toNat ∧ (b = true → B.round = 20) → W4 a 63520 65536 w →
      BRep c { B with round := B.round + 1, ths := E2E.upd B.ths (B.round + 1) th, ok := b, w := w } (wr (splice a (24640 + 64 * B.round) t) 0 (B.round + 1)) :=
    fun sa ba kp ht hb hw => nt_fin h e2 sa ba (fun u hu => kp u (by omega) (by omega)) rfl rfl ht hb
      (h.hd.2.2.keep (by omega) fun u x y => kp u (by omega) (by rw [bk_y] at y; omega))
      (fun k hk => (h.ns k hk).keep (by omega) fun u x y => kp u (by omega) (by rw [bk_y] at y; omega)) hw
  rw [nt_eq e1 e2]
  vc_start
  vc
  obtain rfl : n = B.round := by omega
  vc_split
  · omega
  vc_split
  rotate_left
  · omega
  vc_step 1
  vc_call bare_spec O h.fine p9 ⟨rd_wr_same (by rw [pr.size]; omega), e1, e2⟩ rfl
  vc_call j_read.spec O _ _ _ inp size_zeros h_l_bare bi
  obtain ⟨si, rd1, loc⟩ := h_j_read
  cases ey : (c.bare B.round).read inp.toList with
  | none =>
    rw [ey] at rd1
    obtain rfl : ok = 0 := rd1
    vc_split
    · omega
    vc
    vc_split
    · omega
    vc
    exact ⟨_, rfl, nt_none sp bp⟩
  | some y =>
  rw [ey] at rd1
  obtain rfl : ok = 1 := rd1
  have L := loc y ey
  obtain ⟨w0, w1, w2⟩ := nt_word h.fine L.fits e1
  vc_split
  rotate_left
  · omega
  vc
  vc_call j_nextth.spec O T (B.ths B.round) _ _ _ inp ix pl ⟨p9.size, p9.bnd⟩ (slice_y (h.ths _ (by omega))) h_l_bare L
    ⟨Bnd.toArray (l := []) (by decide) nofun, fun z => by rw [w0] at z; cases z⟩
  obtain ⟨a1, a2, a3, a4, -⟩ := h_j_nextth
  have ph : Params c.R (c.R.S.headD 0) hd := p9.keep (by omega) ⟨a1, a2⟩ fun k _ _ _ _ _ => a4 k (by omega)
  dsimp only [Option.map_some]
  vc_split
  · obtain ⟨w, ew, lw⟩ := w1 hc
    have hw := L.word
    rw [ew] at hw
    rw [show wOf y.1.x.com.word B.w = (w.getD · 0) by rw [ew]; rfl]
    vc_step 1
    vc_call Pk.pwpub_spec O bp.slice (by omega) (by omega) bi L.small hw lw (by omega)
    vc_split
    · omega
    vc
    vc_split
    rotate_left
    · omega
    vc
    rw [if_neg (by omega), decide_eq_false (by omega)]
    exact nt_yes (fin (by rw [size_splice, sp]) (bp.splice h_j_pwpub.1.bnd) (fun u _ _ => rd_splice_out (by omega)) (slice_y a3)
      ⟨(rd_splice_out (by omega)).trans r1, nofun⟩ (Wd.splice (s := 4) h_j_pwpub.2 (u := 32768) (by omega)))
  rw [nt_keep (w2 hc)]
  vc
  vc_split
  · vc_call sum_spec O h.fine ph (hc ▸ L) sx bp.slice wx
    obtain ⟨b1, b2, b3⟩ := h_l_sum
    have := b1 ▸ bit_le
    have h20 := hc
    vc
    vc_split
    rotate_left
    · omega
    vc
    simp only [eq_true h20, true_and]
    refine nt_yes (fin (by rw [size_wr, size_splice, sp]) ((bp.splice b2).wr (by omega)) (fun u _ _ => by rw [rd_wr_ne (by omega), rd_splice_out (by omega)])
      (slice_y a3) ⟨(rd_wr_same (by rw [size_splice]; omega)).trans ?_, fun _ => h20⟩
      (Wd.keep (s := 4) (Wd.splice (s := 4) b3 (a := pub) (u := 32768) (by omega)) size_wr fun u _ _ => rd_wr_ne (by omega)))
    rw [b1]; unfold bit; split <;> simp [*]
  · rw [if_neg (by omega), decide_eq_false (by omega)]
    vc
    vc_split
    rotate_left
    · omega
    vc
    exact nt_yes (fin sp bp (fun _ _ _ => rfl) (slice_y a3) ⟨r1, nofun⟩ h.w)
omit O in
theorem line_note : ∀ O o, Tied O o → ∀ x (z : Store) a, Rep o x z.1 → IsBytes a → Out.Did z (marks O l_note [z.1, z.2, a, [], [], []]) []
    fun z' => Rep o (x.bind fun x => (note o x.1 x.2 a).map (x.1, ·)) z'.1 := by
  intro O o T x z a h ba
  have bi := Bnd.toArray (by decide) ba
  suffices k : l_note.Gives O [z.1.toArray, z.2.toArray, a.toArray, #[], #[], #[]] (Noting o (x.bind fun x => (note o x.1 x.2 a).map (x.1, ·)) z.2.toArray) by
    obtain ⟨b, e, r⟩ := Proc.Gives.marks (ins := [z.1, z.2, a, [], [], []]) rfl k
    rw [e]; exact bk_did r
  cases x with
  | none => exact note_off O (rep_none h).1 (rep_none h).2.1 (.inl (rep_none h).2.2)
  | some x =>
    replace h : BRep x.1 x.2 z.1.toArray := h
    have r := h.round
    by_cases e : x.2.round = 1
    · exact note_first O T h bi e
    by_cases e' : x.2.round ≤ 20
    · exact note_later O T h bi ⟨by omega, e'⟩
    · rw [Option.bind_some, L.note, if_neg e, if_pos (by omega)]
      exact note_off O h.size.1 h.size.2 (.inr (by omega))
end Threshold.JPf.Ln
