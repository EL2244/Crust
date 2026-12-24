import Refine.Seed.Proof.BatchTop.Machine.Good

/-! # One round of the code in the code's game -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Machine

open Aeneas Aeneas.Std varve Classical Finset Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Plan Env Member Body Ctx Step Inbox Got Post Part Point Dealing Slot Host Scene Act active nameOf
  runOf frameOf countedOf seedOf context view under catchUp recorded seedsIn joinsIn trueDeal trueShare trueSlices trueRead
  keyPair capsule streamTo sharing parts dealing checked nodes valuesOf maskedOf extract slices note late)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (Wide rising parties present following packF unpackF setOfPoints words octets numbers sourceOf)
open _root_.Refine.Seed.SessionTop (Block ofBlock toBlock Posts fit vec ringOf ran Ct Vk Msg ctBytes tabled decoded)
open _root_.Refine.Seed.SessionTop.Proof.Machine (Bytes)
open _root_.Refine.Seed.Batch.Proof (Inv Core Many Joined Noted Under)
attribute [local irreducible] rising ofBlock toBlock List.ofFn vec keysWidth ranks squaresList
open Aeneas.Std.WP
open _root_.Refine.Seed.SessionTop.Proof.Machine (ran_of elim_map vec_val)

variable {st : setup.Setup} {G : Given st}

theorem Good.many {T Nm y j} {m : Member F (τ G)} {t} (g : Good T Nm y j m t) (ok : Ok G) (hl : m.last ≠ none) :
    Many st (committee st \ m.out) := by
  have h1 := le_card_sdiff m.out (committee st)
  have h3 : #(committee st) = st.n.val := by
    rw [Batch.Proof.committee_eq ok.2.1.2.1, Session.Proof.card_committee ok.2.1.2.1]
  have := (g.joined hl).2.1
  exact ⟨sdiff_subset, by omega⟩

/-- The digest of the held dealings, under any calls of the batch. -/
theorem counted_any {T Nm K μ y J ρ jk sk j} {H : Calls} (e : H = callsOf (G := G) T Nm K μ y J ρ jk sk j) (ok : Ok G)
    {m : Member F (τ G)} {t} (g : Good T Nm y j m t) (hl : m.last ≠ none) (h1 : μ.batch = m.batch) (h2 : μ.out = m.out)
    (hj : ∀ l, ∀ d ∈ m.held l, jk l ≠ some ((host y).plan.id (runOf (host y).plan m) l d)) (known) :
    countedOf (planOf H st (ground G) (down y.2.2.1 T Nm known m t j)) (down y.2.2.1 T Nm known m t j) =
      countedOf (host y).plan m := by
  obtain ⟨c, c1, c2, -⟩ := carry_exists (vk := fun _ => .inr []) ok j m.batch g.out.2
  have I := g.inv c c1 c2
  have hA := g.many ok hl
  have jn : ∀ L ∈ m.joins, Joined (rest T Nm y m 0 j) (committee st \ m.out) (joinsDown L) := fun L hL =>
    I.joins _ (by show m.joins.map joinsDown = _; rw [show m.joins = some L from hL]; rfl)
  have act : ∀ l, (m.held l).isSome → l ∈ committee st \ m.out := fun l => (I.held l).1
  generalize hq : planOf H st (ground G) (down y.2.2.1 T Nm known m t j) = q
  generalize hr : runOf q (down y.2.2.1 T Nm known m t j) = r
  have e0 : r = q.run (nameOf q (down y.2.2.1 T Nm known m t j)) (joinsDown (m.joins.getD fun _ => none)) := by
    rw [← hr]
    show q.run _ ((m.joins.map joinsDown).getD _) = _
    rcases m.joins with _ | L <;> rfl
  have e1 : r.1 = runOf (host y).plan m := by
    rw [e0, ← hq, planOf, run_is e ok, h1, h2]
    · rfl
    · intro l hl'
      rcases hm : m.joins with _ | L
      · rfl
      · have := ((jn L hm).1 l).not.2 fun a => hl' (List.mem_toFinset.1 (mem_sdiff.1 a).1)
        simpa [joinsDown] using this
  have e2 : m.joins.isSome → r.2 = committee st \ m.out := fun a => by
    obtain ⟨L, hL⟩ := Option.isSome_iff_exists.1 a
    have k := jn L hL
    rw [e0, ← hq, planOf, hL]
    exact Batch.Proof.run_members hA ⟨k.1, fun l u hu => ⟨(k.2 l u hu).1, by rw [valid_is e]; exact (k.2 l u hu).2⟩⟩ ..
  have ids : ∀ l, ∀ d ∈ m.held l, q.id r l d = (host y).plan.id (runOf (host y).plan m) l d := fun l d hd => by
    have := id_is e (a := #(activeOf st (down y.2.2.1 T Nm known m t j))) (w := if (down y.2.2.1 T Nm known m t j).went then
      keysWidth ((down y.2.2.1 T Nm known m t j).squares.getD 0) else width st) ok (h2 ▸ hA) (i := l)
      (h2 ▸ act l (by rw [show m.held l = some d from hd]; rfl)) r.1 (d := d) (h2 ▸ (g.held l d hd).2)
    rw [h2, ← e2 (g.held l d hd).1, ← planOf, hq] at this
    exact this.trans (by rw [e1]; rfl)
  unfold countedOf
  rw [hr, ← hq, planOf, counted_is e ok, ← planOf, hq, e1, q_counted]
  · refine congrArg (fun x => y.2.2.1 (.counted (_, x))) (funext fun l => ?_)
    show ((m.held l).map _).map _ = (m.held l).map _
    rcases hd : m.held l with _ | d
    · rfl
    · simp only [Option.map_some, ids l d hd, if_neg (hj l d hd)]
  · intro l hl'
    show (m.held l).map _ = none
    rcases hd : m.held l with _ | d
    · rfl
    · exact absurd (List.mem_toFinset.1 (mem_sdiff.1 (act l (by simp [hd]))).1) hl'

/-- The carry of party j names the batch of m. -/
structure Carried (vk : Holder → Vk) (j : F) (m : Member F (τ G)) (c : session.Carry) : Prop where
  batch : c.batch.val = m.batch.val + 1
  left : pts c.faulty.val = m.out
  nodup : c.faulty.val.Nodup
  range : ∀ x ∈ c.faulty.val, 1 ≤ x.val ∧ x.val ≤ st.n.val
  run : c.run = G.table.head.run
  keys : c.keys = (carryOf G vk j).keys
  fits : Fits st (proc G j) c

section Carry
variable {vk : Holder → Vk} {j : F} {m : Member F (τ G)} {c : session.Carry} (k : Carried vk j m c)
include k
theorem Carried.start_batch : (start st c).batch = m.batch := Fin.ext (by
  show (c.batch.val - 1) % (st.f.val + 2) = _
  rw [k.batch, Nat.add_sub_cancel, Nat.mod_eq_of_lt m.batch.isLt])
theorem Carried.card (ok : Ok G) : c.faulty.val.length = #m.out := by
  rw [← k.left, pts, List.toFinset_card_of_nodup, List.length_map]
  refine k.nodup.map_on fun x hx x' hx' e => Batch.Proof.pt_inj ?_ ?_ e
  · have := k.range x hx; have := ok.2.1.2.1; omega
  · have := k.range x' hx'; have := ok.2.1.2.1; omega
/-- The carry is admitted exactly when the machine joins. -/
theorem Carried.admits (ok : Ok G) (hk : Keyed G vk) (hf : G.first ⊆ m.out) (hj : j ∈ committee st) :
    Admits st (ground G) (proc G j) c ↔ m.batch.val ≤ st.f.val ∧ #m.out ≤ st.f.val ∧ j ∈ committee st \ m.out := by
  have hn := ok.2.1.2.1
  have jr := (Batch.Proof.mem_committee' hn).1 hj
  have e : j.val ∉ words c.faulty ↔ j ∉ m.out := by
    have := Batch.Proof.pts_iff (fun x hx => (k.range x hx).2.trans hn) j.val_lt
    rw [ZMod.natCast_zmod_val, k.left] at this
    exact this.symm.not
  constructor
  · rintro ⟨-, a2, -, a4, -, -, -, a8, -⟩
    exact ⟨by have := k.batch; omega, k.card ok ▸ a4, mem_sdiff.2 ⟨hj, e.1 a8⟩⟩
  · rintro ⟨a1, a2, a3⟩
    refine ⟨by have := k.batch; omega, by have := k.batch; omega, k.nodup, (k.card ok).trans_le a2, k.range, jr.1, jr.2,
      e.2 (mem_sdiff.1 a3).2, by rw [k.run]; rfl, fun l hl => ?_, ok.2.2.1⟩
    rw [k.keys]
    refine (carry_keys ok j).2 hk l ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
    rw [Session.Proof.mem_rising] at hx
    refine List.mem_map.2 ⟨x, Session.Proof.mem_rising.2 (sdiff_subset_sdiff Subset.rfl hf ?_), rfl⟩
    rwa [activeOf, show (start st c).out = m.out from k.left] at hx
end Carry

theorem carried_start (ok : Ok G) (vk : Holder → Vk) (j : F) : Carried (G := G) vk j { out := G.first } (carryOf G vk j) := by
  have hn := ok.2.1.2.1
  have big := ok.1
  have sub := ok.2.2.2.2.2.2.2.2.1
  have hk : keys st ≤ 2 ^ 14 := ok.2.1.2.2.2.2.2.2.2.1
  have e : (carryOf G vk j).faulty.val = (rising G.first).map word := vec_val (by
    rw [List.length_map, Session.Proof.rising_length]; have := Batch.Proof.card_small G.first; omega)
  have tl : (proc G j).tails = [] ∨ (proc G j).tails.length = keys st * 205 := by
    unfold proc; dsimp only; split
    · exact .inr List.length_ofFn
    · exact .inl rfl
  have pw : ∀ x : F, pt (word x) = x := fun x => by rw [pt, fv, Proof.Games.word_val, ZMod.natCast_zmod_val]
  refine ⟨rfl, ?_, ?_, fun x hx => ?_, rfl, rfl, ?_, ?_, tl, (carry_keys ok j).1, rfl⟩
  · ext x; simp [e, pts, pw, Session.Proof.mem_rising]
  · rw [e]
    refine List.Nodup.map (fun a b h => by rw [← pw a, h, pw]) ?_
    exact (Session.Proof.rising_rises G.first).imp fun {a b} u (v : a = b) => by rw [v] at u; exact lt_irrefl _ u
  · rw [e] at hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    rw [Proof.Games.word_val]
    exact (Batch.Proof.mem_committee' hn).1 (sub (Session.Proof.mem_rising.1 hu))
  · show (key (keyArr 0), (word j).val, dig st.sid) = _
    rw [Proof.Games.key_keyArr, Proof.Games.word_val]; rfl
  · show Rust.nats (vec ((proc G j).tails.map word)).val = _
    rw [vec_val (by rw [List.length_map]; rcases tl with a | a <;> rw [a]; exacts [Nat.zero_le _, by omega]), Rust.nats, residues,
      List.map_map]
    exact List.map_congr_left fun x _ => Proof.Games.word_val x

theorem nodup_addNew {l p : List ℕ} (h : l.Nodup) : (addNew l p).Nodup := by
  induction p using List.reverseRecOn with
  | nil => exact h
  | append_singleton p x ih =>
    rw [Batch.Proof.addNew_concat]
    split
    · exact ih
    · exact List.nodup_append.2 ⟨ih, List.nodup_singleton _, fun a ha b hb e => ‹¬ _› (by
        rw [List.mem_singleton.1 hb] at e; exact e ▸ ha)⟩

variable (z : CDraws G) (W : World G) (j : F)
/-- What the game keeps of party j's member in the code. -/
def KeepsAt (m : Member F (τ G)) (t : Trail) (code : Option varve_keys.batch.Member) (c : session.Carry) : Prop :=
  Carried (keysOf G z.2.1) j m c ∧ (code = none → m.last = none) ∧ ∀ r ∈ code, m.last ≠ none ∧
    Holds (rest z.2.2.1 z.2.2.2 z.1 m (z.2.1 (j, false)) j) st (ground G) (proc G j)
      (down z.1.2.2.1 z.2.2.1 z.2.2.2 [] m t j) c t r
def Keeps : Prop := KeepsAt z j (W.ghost.σ.mem j) (W.ghost.trail j) (W.code j) (W.carry j)
/-- The round's setting. -/
abbrev setting (b : Slice U8) : Setting G :=
  ⟨z.2.2.1, z.2.2.2, keysOf G z.2.1, z.1, W.ghost, j, Rust.nats b.val, z.2.1 (j, false), W.carry j⟩

variable {z W j} {b : Slice U8}
/-- An open party has a key for the phase. -/
theorem signer_some (live : ¬ Closed (keysOf G z.2.1) j W.ghost.σ) : ∃ k v, G.base.S.phasePair (z.2.1 (j, false)) = some (k, v) := by
  have hj : j ∈ committee st \ G.first := by_contra fun a => live (.inl a)
  have hk : Keyed G (keysOf G z.2.1) := by_contra fun a => live (.inr (.inr (.inr (.inl a))))
  obtain ⟨u, hu, ne, -⟩ := hk j hj
  rcases e : G.base.S.phasePair (z.2.1 (j, false)) with _ | ⟨k, v⟩
  · refine absurd ?_ ne
    have : keysOf G z.2.1 (j, false) = .inr (((G.base.S.phasePair (z.2.1 (j, false))).map (·.2)).getD []) := rfl
    rw [this, e] at hu
    exact (Option.some.inj hu).symm
  · exact ⟨k, v, rfl⟩

/-- The member's state, read under the round's calls and under those of the state. -/
theorem holds_in {S : Setting G} (f : S.Fine) (calm : S.Calm) (hl : S.m.last ≠ none) {r}
    (h : Holds (rest S.T S.Nm S.y S.m S.sk S.j) st (ground G) S.π (down S.h S.T S.Nm [] S.m S.t S.j) S.c S.t r) :
    Holds S.H st (ground G) S.π S.d S.c S.t r := by
  obtain ⟨ρ, e⟩ := S.H_eq
  have I := Setting.inv_round f
  rw [show S.d = _ from down_known]
  refine holds_calls rfl e rfl rfl rfl (fun p => ?_) ((counted_any e f.ok f.good hl rfl rfl (fun l d hd => ?_) []).trans
    (counted_any rfl f.ok f.good hl rfl rfl (fun _ _ _ => by simp) []).symm) h
  · unfold Host.listed
    by_cases r : S.m.last = some .reveal
    · have := I.framed (.inl p)
      obtain ⟨L, hL⟩ : ∃ L, S.m.joins = some L := Option.isSome_iff_exists.1 (by simpa [down, bare] using this)
      obtain ⟨a, d, k, -⟩ := Batch.Proof.catchUp_shape S.q S.m S.i
      rw [if_neg (by simp [r]), if_pos r, k]
      show (Batch.Proof.joinsAfter S.q S.m S.i).getD _ = S.m.joins.getD _
      unfold Batch.Proof.joinsAfter
      rw [hL]; split <;> rfl
    · have : S.m.last = some .deal := (I.posted r).symm.trans p
      rw [if_neg (by simp [this]), if_neg r]
  · by_cases r : S.m.last = some .reveal
    · exact calm.junk r l d hd
    · rw [Setting.junk_none r]; simp
theorem holds_out {S : Setting G} (f : S.Fine) (calm : S.Calm) (hb : ¬ (S.m.last ≠ none ∧ Log.entriesFrom S.b 0 = none))
    {m' o} (e : S.out = some (m', o)) (hn : m'.last ≠ none) {r}
    (h : Holds S.H st (ground G) S.π (S.dn m') S.c (Batch.trailTo S.H st (ground G) S.π S.d S.c S.t S.b (S.dn m')) r) :
    Holds (rest S.T S.Nm S.y m' S.sk S.j) st (ground G) S.π (down S.h S.T S.Nm [] m' (S.trailTo m') S.j) S.c
      (S.trailTo m') r := by
  obtain ⟨ρ, eH⟩ := S.H_eq
  have I := Setting.inv_round f
  have N := Setting.notes_out f e hn
  have g := Setting.good_round f calm hb e
  have R := Setting.follows f calm hb
  unfold Setting.Follows Setting.Rel at R
  rw [e] at R
  obtain ⟨a, oA, -, -, r2, -⟩ := R
  obtain ⟨-, b1, b2⟩ := r2 hn
  replace h := holds_alike (Setting.trail_alike f N hn) h
  rw [Setting.dn_trail f N hn] at h
  refine holds_calls eH rfl b1 b2 rfl (fun p => ?_) ((counted_any rfl f.ok g hn rfl rfl (fun _ _ _ => by simp) []).trans
    (counted_any eH f.ok g hn b1.symm b2.symm (fun l d hd => ?_) []).symm) h
  · replace p : (if m'.last = some .reveal then S.t.posted else m'.last) = some .deal := by
      simpa only [Setting.trailTo, BatchTop.trailTo, if_neg hn] using p
    unfold Host.listed
    rcases hl : S.m.last with _ | s
    · rw [(round_none hl e).1] at p; simp at p
    by_cases r : s = .reveal
    · subst r
      rw [if_neg nofun, if_pos rfl, (blame_stays ((round_reveal hl).symm.trans e) hn).1]
    have pt : S.t.posted = some s := (I.posted (by rw [show S.d.last = _ from hl]; simpa using r)).trans hl
    have en := notedAt_eq (q := S.q) (m := S.m) (x := S.i) s
    have sh := round_shape hl r e
    dsimp only at sh
    generalize notedAt S.q S.m S.i s = n at en sh
    rcases sh with k | ⟨rfl, k⟩ | ⟨rfl, k⟩
    · have j1 : m'.joins = S.m.joins := by rw [k.joins, en]
      by_cases u : s = .join
      · subst u
        have l1 : n.last = some .join := by rw [en]; exact hl
        split at p
        · rw [pt] at p; cases p
        · rcases k.last with v | v
          · rw [v, l1] at p; cases p
          · exact absurd p v
      · rw [if_neg (by simpa using u), if_neg (by simpa using r)]
        show m'.joins.getD _ = S.m.joins.getD _
        rw [j1]
    · rw [if_pos rfl, k, en]; rfl
    · rw [if_neg nofun, if_neg nofun, k, en]; rfl
  · by_cases r : S.m.last = some .reveal
    · have k := (blame_stays ((round_reveal r).symm.trans e) hn).1
      obtain ⟨a, d', k', -⟩ := Batch.Proof.catchUp_shape S.q S.m S.i
      have hd' : d ∈ S.m.held l := by rw [k, k'] at hd; exact hd
      obtain ⟨L, hL⟩ := Option.isSome_iff_exists.1 (f.good.held l d hd').1
      have j1 := (Setting.forms_out f e hn).2.2 (by simp [r]) L hL
      have : runOf S.q m' = runOf S.q S.m := by
        simp only [runOf, frameOf, _root_.Seed.Phase.Frame.run, q_nameOf, b1, b2, j1, hL]
      rw [show runOf (host S.y).plan m' = _ from this]
      exact calm.junk r l d hd'
    · rw [Setting.junk_none r]; simp
/-- The code's reply is the sealed post. -/
theorem sealed_is (f : (setting z W j b).Fine) (hb : ¬ ((W.ghost.σ.mem j).last ≠ none ∧ Log.entriesFrom (Rust.nats b.val) 0 = none))
    {m' o} (e : (setting z W j b).out = some (m', some o)) (hn : m'.last ≠ none) {oA k v}
    (hk : G.base.S.phasePair (z.2.1 (j, false)) = some (k, v))
    (h1 : contextOf st oA.1 = contextOf st (ctxDown z.2.2.2 (W.ghost.σ.mem j) o.1)) (h2 : o.1 matches .sid ↔ m'.last = some .show)
    (h3 : bodyBytes st (proc G j) ((setting z W j b).dn m') oA.2.1 = bodyBytes st (proc G j) (bare m') (postDown o).2.1)
    (h4 : partsBytes st ((setting z W j b).dn m') oA = partsOf m' o) :
    ((Batch.reply (setting z W j b).H st (ground G) (proc G j) ((setting z W j b).dn m') (identity j z).signing k oA).elim
      (.inr .Signing) .inl : List ℕ ⊕ Abort).map id .inl =
    sealed z.1.2.2.1 z.2.2.1 W.ghost.known (W.ghost.σ.mem j) j m' o
      (signWith G z.2.1 (toSign z.1.2.2.1 z.2.2.1 z.2.2.2 W.ghost.known (W.ghost.σ.mem j) j m' o)) := by
  obtain ⟨ρ, eH⟩ := (setting z W j b).H_eq
  have hj : j ∈ committee st \ G.first := by_contra fun a => f.live (.inl a)
  have jr := (Batch.Proof.mem_committee' f.ok.2.1.2.1).1 (mem_sdiff.1 hj).1
  have nr : (W.ghost.σ.mem j).last ≠ some .reveal := fun r => by
    cases (blame_stays ((round_reveal r).symm.trans e) hn).2
  have fr : fresh z.2.2.1 z.2.2.2 (keysOf G z.2.1) j (Rust.nats b.val) z.1 W.ghost = made o := by
    have oe := Setting.outcome_eq (S := setting z W j b) f.live
    rw [if_neg hb, e] at oe
    unfold fresh
    dsimp only
    rw [if_neg nr, show outcome _ _ _ _ _ _ _ = _ from oe]
  have e0 := toCalls_is eH
  rw [show fresh _ _ _ _ _ _ _ = _ from fr] at e0
  have l : last st (bare m') = 27 ↔ m'.last = some .show := by
    show (m'.last.map number).getD 0 = 27 ↔ _
    rcases m'.last with _ | s
    · simp
    · cases s <;> simp [number]
  have e5 : (toSign z.1.2.2.1 z.2.2.1 z.2.2.2 W.ghost.known (W.ghost.σ.mem j) j m' o).1 =
      (j, decide (m'.last = some .show)) := by
    unfold toSign
    rcases o with ⟨x, o⟩
    cases x <;> simp_all
  have e4 : ((sig G (decide (m'.last = some .show))).keygen (z.2.1 (j, decide (m'.last = some .show)))).2 =
      some (if last st (bare m') = 27 then (identity j z).signing else k) := by
    by_cases u : m'.last = some .show
    · rw [if_pos (l.2 u), decide_eq_true u]; rfl
    · rw [if_neg (mt l.1 u), decide_eq_false u]
      show (G.base.S.phasePair (z.2.1 (j, false))).map _ = _
      rw [hk]; rfl
  unfold Batch.reply Log.written Log.idOf sealed signWith
  rw [e5, e4, h1, h3, h4, hedge_is eH, show (proc G j).me % 256 = j.val from Nat.mod_eq_of_lt (by
    show j.val < 256; have := f.ok.2.1.2.1; omega)]
  have e6 : ∀ u : Option (List ℕ), ∀ g : List ℕ → List ℕ, ((u.map g).elim (.inr .Signing) .inl : List ℕ ⊕ Abort).map id .inl =
      (u.elim (.inr (.inl .Signing)) fun s => .inl (g s) : Answer) := fun u g => by cases u <;> rfl
  rw [e0]
  exact e6 _ _

variable (z W j b) in
/-- The member and the trail after the round. -/
def after : Member F (τ G) × Trail :=
  match outcome z.2.2.1 z.2.2.2 (keysOf G z.2.1) j (Rust.nats b.val) z.1 W.ghost with
  | .moves m' _ => (m', (setting z W j b).trailTo m')
  | _ => (W.ghost.σ.mem j, W.ghost.trail j)

theorem run_spec (f : (setting z W j b).Fine) (calm : (setting z W j b).Calm) (k : Keeps z W j) :
    ∃ res, run j z W b = res ∧ res.map (·.1) = mReply z W.ghost (.round j b) ∧
      KeepsAt z j (after z W j b).1 (after z W j b).2 ((res.map (·.2.1)).getD (W.code j))
        ((res.map (·.2.2)).getD (W.carry j)) := by
  set S := setting z W j b with hS
  obtain ⟨ρ, eH⟩ := S.H_eq
  have ok := f.ok
  obtain ⟨hH, hroot, hsid⟩ := ok.2.2.2.2.2.2.1 S.H (like_calls eH)
  have hj : j ∈ committee st \ G.first := by_contra fun a => f.live (.inl a)
  have hk : Keyed G (keysOf G z.2.1) := by_contra fun a => f.live (.inr (.inr (.inr (.inl a))))
  have jr := (Batch.Proof.mem_committee' ok.2.1.2.1).1 (mem_sdiff.1 hj).1
  obtain ⟨sg, v, hs⟩ := signer_some f.live
  have hsg : signer S.H st S.π = some sg := by rw [signer_is eH]; show Option.map _ (G.base.S.phasePair (z.2.1 (j, false))) = _; rw [hs]; rfl
  obtain ⟨kc, k1, k2⟩ := k
  have adm := kc.admits ok hk f.good.out.1 (mem_sdiff.1 hj).1
  have rdy : Ready S.H (setupOf z) := ready_of eH ok calm.marks (fun a => f.good.many ok a) (keys_ok ok z)
  have I := Setting.inv_round f
  have oe := Setting.outcome_eq (S := S) f.live
  have rep : mReply z W.ghost (.round j b) = match outcome z.2.2.1 z.2.2.2 (keysOf G z.2.1) j (Rust.nats b.val) z.1 W.ghost with
      | .closed => none | .broken => some (.inr (.inl .Malformed)) | .stays => stays S.m
      | .moves m' none => some (silent S.m S.q S.i m')
      | .moves m' (some o) => some (sealed S.h S.T W.ghost.known S.m j m' o
        (signWith G z.2.1 (toSign S.h S.T S.Nm W.ghost.known S.m j m' o))) := by
    unfold mReply answer asked
    dsimp only
    split <;> simp only [*] <;> rfl
  rw [rep]
  unfold after
  rw [show outcome z.2.2.1 z.2.2.2 (keysOf G z.2.1) j (Rust.nats b.val) z.1 W.ghost = _ from oe]
  -- the member at the start of the round
  by_cases ad : ¬ Admits st (ground G) (proc G j) (W.carry j)
  · have hl : S.m.last = none := by_contra fun a => ad (adm.2 (f.good.joined a))
    have hc : W.code j = none := by
      rcases e : W.code j with _ | r
      · rfl
      · exact absurd hl (k2 r e).1
    obtain ⟨o, e, ho⟩ := ran_of (@new_re st (G.ext S.H) (setupOf z).keys S.H (ground G) S.π (W.carry j) (word j) G.table hH
      ok.2.1 hroot ⟨hsid, rfl⟩ (Proof.Games.word_val j) kc.fits (by
        have := kc.card ok; have := Batch.Proof.card_small (W.ghost.σ.mem j).out; show (W.carry j).faulty.val.length < _; omega))
    rw [if_neg fun a => ad a.1] at ho
    have eo : S.out = none := by
      rcases e : S.out with _ | ⟨m', o⟩
      · rfl
      · obtain ⟨-, a1, a2, a3⟩ := round_none hl e
        exact absurd (adm.2 ⟨a1, a2, q_active S.m ▸ a3⟩) ad
    refine ⟨none, ?_, ?_, ?_⟩
    · unfold run
      dsimp only
      rw [hc]; erw [e]; rw [ho]; rfl
    · rw [if_neg (by simp [hl]), eo]; exact (if_pos hl).symm
    · rw [if_neg (by simp [hl]), eo]; exact ⟨kc, k1, k2⟩
  rw [not_not] at ad
  obtain ⟨r, er, hr, keep⟩ : ∃ r, (W.code j <|> (ran (@varve_keys.batch.Member.new (G.ext S.H) (setupOf z) (word j) G.table
      (W.carry j))).bind begun) = some r ∧ Holds S.H st (ground G) S.π S.d S.c S.t r ∧ (S.m.last ≠ none → W.code j = some r) := by
    rcases e : W.code j with _ | r
    · have hl := k1 e
      obtain ⟨o, e', ho⟩ := ran_of (@new_re st (G.ext S.H) (setupOf z).keys S.H (ground G) S.π (W.carry j) (word j) G.table hH
        ok.2.1 hroot ⟨hsid, rfl⟩ (Proof.Games.word_val j) kc.fits (by
          have := kc.card ok; have := Batch.Proof.card_small (W.ghost.σ.mem j).out; show (W.carry j).faulty.val.length < _; omega))
      rw [if_pos ⟨ad, by rw [hsg]; rfl⟩] at ho
      obtain ⟨r, rfl, ho⟩ := ho
      obtain ⟨a1, a2⟩ := f.good.fresh hl
      refine ⟨r, by erw [e']; rfl, ?_, fun a => absurd hl a⟩
      have : S.d = { start st (W.carry j) with found := S.m.found } := by
        have b1 := f.batch; have b2 := f.left
        rw [show start st (W.carry j) = { batch := (start st S.c).batch, out := (start st S.c).out } from rfl, b1, b2,
          Setting.d, a1]
        rfl
      rw [this, show S.t = {} from a2]
      exact ho
    · exact ⟨r, rfl, holds_in f calm (k2 r e).1 (k2 r e).2, fun _ => rfl⟩
  have rl : r.last.map Batch.Proof.toStep = S.m.last := Batch.Proof.last_of hr.2.1
  have same : S.m.last ≠ none → KeepsAt z j S.m S.t (some r) (W.carry j) := fun a => by
    rw [← keep a]; exact ⟨kc, k1, k2⟩
  unfold run
  dsimp only
  rw [show (W.code j <|> _) = some r from er, Option.bind_some]
  by_cases c1 : S.m.last = some .reveal
  · have : r.last = some .Reveal := by
      rw [c1] at rl
      rcases e : r.last with _ | s <;> rw [e] at rl
      · cases rl
      · cases s <;> first | rfl | cases rl
    rw [if_pos this]
    obtain ⟨o, e, ho⟩ := ran_of (@void_re st (G.ext S.H) (setupOf z).keys S.H (ground G) S.π S.c S.d S.t r hH rdy kc.fits ad I
      hr b c1 calm.repeats (calm.mimics c1))
    erw [e]
    rw [Option.bind_some]
    dsimp only at ho
    by_cases hb : Log.entriesFrom (Rust.nats b.val) 0 = none
    · rw [if_pos hb] at ho
      rw [if_pos ⟨by simp [c1], hb⟩, ho]
      exact ⟨_, rfl, rfl, same (by simp [c1])⟩
    rw [if_neg hb] at ho
    have hb' : ¬ (S.m.last ≠ none ∧ Log.entriesFrom S.b 0 = none) := fun a => hb a.2
    rw [if_neg hb']
    obtain ⟨a, ea, ho⟩ := ho
    have R := Setting.follows f calm hb'
    unfold Setting.Follows Setting.Rel at R
    rcases eo : S.out with _ | ⟨m', p⟩ <;> rw [eo] at R
    · cases R.symm.trans ea
    obtain ⟨a', oA, eA, r1, r2, -⟩ := R
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ea.symm.trans eA))
    by_cases hn : m'.last = none
    · obtain ⟨rfl, -, -, e1, e2, e3, e4, e5⟩ := r1 hn
      rw [if_neg (by rw [e2]; nofun)] at ho
      obtain ⟨named, sil, c', h0, ⟨u, hu, h1, h2⟩, h3, h4, h5, h6, h7, h8⟩ := ho
      have fo : m'.found = some u := by rw [e2] at hu; exact hu
      have pp : ∀ {l : alloc.vec.Vec U16} {X : Finset F}, (words l).Perm (numbers X) → pts l.val = X := fun {l X} h => by
        ext x
        rw [Batch.Proof.pts_nats]
        exact ⟨fun ⟨k, hk, e⟩ => e ▸ (Session.Proof.mem_numbers (Batch.Proof.numbers_lt (h.subset hk))).1 (h.subset hk),
          fun hx => ⟨x.val, h.symm.subset (List.mem_map.2 ⟨x, Session.Proof.mem_rising.2 hx, rfl⟩), ZMod.natCast_zmod_val x⟩⟩
      have lo : pts c'.faulty.val = m'.out := by
        have := congrArg Member.out h3; rw [e2] at this; exact this
      rw [h0]
      refine ⟨_, rfl, ?_, ⟨h6.trans (by rw [show m'.batch.val = _ from e3]; exact congrArg (· + 1) kc.batch), lo, ?_, fun x hx => ?_, h4.trans kc.run, h5.trans kc.keys, h8⟩,
        fun _ => hn, nofun⟩
      · simp only [Option.map_some, silent, if_pos hn, fo, Option.getD_some, pp h1, pp h2]
      · have : (words c'.faulty).Nodup := h7 ▸ nodup_addNew (nodup_addNew
          (kc.nodup.map fun a b h => UScalar.eq_of_val_eq h))
        exact this.of_map _
      · have small : ∀ {l : alloc.vec.Vec U16} {X : Finset F}, (words l).Perm (numbers X) → ∀ k ∈ words l, k < 3329 :=
          fun h k hk => Batch.Proof.numbers_lt (h.subset hk)
        have lt : x.val < 3329 := by
          have : x.val ∈ words c'.faulty := List.mem_map_of_mem hx
          rw [h7, Batch.Proof.mem_addNew, Batch.Proof.mem_addNew] at this
          rcases this with (a | a) | a
          · obtain ⟨w, hw, e⟩ := List.mem_map.1 a
            have := kc.range w hw; have := ok.2.1.2.1; omega
          · exact small h1 _ a
          · split at a
            · exact small h2 _ a
            · cases a
        have := (Batch.Proof.mem_committee' ok.2.1.2.1).1 (e5 (lo ▸ Batch.Proof.mem_pts_of hx))
        rwa [pt, fv, Session.Proof.val_cast lt] at this
    · obtain ⟨rfl, b1, b2⟩ := r2 hn
      obtain ⟨e1, rfl⟩ := blame_stays ((round_reveal c1).symm.trans eo) hn
      have l : m'.last = some .reveal := by
        obtain ⟨_, _, k', -⟩ := Batch.Proof.catchUp_shape S.q S.m S.i
        rw [e1, k']; exact c1
      rw [if_pos (show (S.dn m').last = _ from l)] at ho
      rw [ho.1]
      refine ⟨_, rfl, ?_, ⟨by rw [b1]; exact kc.batch, b2 ▸ kc.left, kc.nodup, kc.range, kc.run, kc.keys, kc.fits⟩, nofun,
        fun r' hr' => ?_⟩
      · simp only [Option.map_some, silent, if_neg hn, c1, reduceCtorEq, Option.some.injEq, false_and, if_false]
      · obtain rfl := Option.some.inj hr'
        exact ⟨hn, holds_out f calm hb' eo hn ho.2⟩
  rw [if_neg fun a => c1 (by rw [← rl, a]; rfl)]
  by_cases c2 : S.m.last = some .show
  · have : r.last = some .Show := by
      rw [c2] at rl
      rcases e : r.last with _ | s <;> rw [e] at rl
      · cases rl
      · cases s <;> first | rfl | cases rl
    obtain ⟨o, e, rfl⟩ := ran_of (@stops_re st (G.ext S.H) (setupOf z).keys S.H r hH ok.2.1 (identity j z) b
      (by rw [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact kc.fits.2.2.2.1) (by rw [hr.1]; exact jr.1)
      (by rw [hr.1]; exact jr.2) (hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.trans kc.fits.2.2.2.2) this)
    erw [e]
    have eo : S.out = none := by rw [Setting.out, round_at c2, stepAt, if_neg (by simp [Step.early])]
    by_cases hb : Log.entriesFrom (Rust.nats b.val) 0 = none
    · rw [if_pos (show S.m.last ≠ none ∧ _ from ⟨by simp [c2], hb⟩), hb]
      exact ⟨_, rfl, rfl, same (by simp [c2])⟩
    · rw [if_pos (Option.isSome_iff_ne_none.2 hb), if_neg (show ¬ (S.m.last ≠ none ∧ Log.entriesFrom S.b 0 = none) from
        fun a => hb a.2), eo]
      exact ⟨_, rfl, by simp [stays, c2, Log.outcome], same (by simp [c2])⟩
  obtain ⟨o, e, ho⟩ := ran_of (@round_re st (G.ext S.H) (setupOf z).keys S.H (ground G) S.π S.c S.d S.t r hH rdy kc.fits ad I hr
    (identity j z) b sg hsg (ok.2.2.2.2.2.2.2.1 _).1 f.good.digits c1 c2 calm.clashes calm.repeats)
  erw [e]
  dsimp only at ho
  by_cases hb : S.m.last ≠ none ∧ Log.entriesFrom S.b 0 = none
  · rw [if_pos (show S.d.last ≠ none ∧ Log.entriesFrom (Rust.nats b.val) 0 = none from hb)] at ho
    rw [if_pos hb, ho]
    exact ⟨_, rfl, rfl, same hb.1⟩
  rw [if_neg (show ¬ (S.d.last ≠ none ∧ Log.entriesFrom (Rust.nats b.val) 0 = none) from hb)] at ho
  rw [if_neg hb]
  have R := Setting.follows f calm hb
  unfold Setting.Follows Setting.Rel at R
  rcases eo : S.out with _ | ⟨m', p⟩ <;> rw [eo] at R
  · rw [show next _ _ _ _ _ _ _ _ = none from R] at ho
    have hl : S.m.last ≠ none := fun a => by
      obtain ⟨a1, a2, a3⟩ := adm.1 ad
      have : S.out = _root_.Seed.Phase.join S.q S.tb S.e S.m := by simp only [Setting.out, _root_.Seed.Phase.round, a]
      rw [eo, _root_.Seed.Phase.join, if_pos ⟨a1, a2, (q_active S.m).symm ▸ a3⟩] at this
      cases this
    rw [ho]
    exact ⟨_, rfl, by simp [stays, hl, c2, Log.outcome], same hl⟩
  obtain ⟨a, oA, eA, r1, r2, r3⟩ := R
  have hn : m'.last ≠ none := fun a => c1 (r1 a).2.2.1
  obtain ⟨rfl, b1, b2⟩ := r2 hn
  rw [show next _ _ _ _ _ _ _ _ = _ from eA] at ho
  have kp : KeepsAt z j m' (S.trailTo m') (some o.2) (W.carry j) :=
    ⟨⟨by rw [b1]; exact kc.batch, b2 ▸ kc.left, kc.nodup, kc.range, kc.run, kc.keys, kc.fits⟩, nofun, fun r' hr' => by
      obtain rfl := Option.some.inj hr'
      exact ⟨hn, holds_out f calm hb eo hn ho.1⟩⟩
  rcases p with _ | p <;> rcases oA with _ | oA <;> first | exact r3.elim | skip
  · refine ⟨_, rfl, ?_, kp⟩
    simp only [Option.map_some]
    rw [show o.1 = _ from ho.2, Setting.refusal_is f hn]; rfl
  · refine ⟨_, rfl, ?_, kp⟩
    simp only [Option.map_some]
    rw [show Log.outcome octets o.1 = _ from ho.2]
    exact congrArg some (sealed_is f hb eo hn hs r3.1 r3.2.1 r3.2.2.1 r3.2.2.2)

/-- One round of an open party on which nothing meets or is forged. -/
theorem code_round (f : (setting z W j b).Fine) (calm : (setting z W j b).Calm) (k : Keeps z W j) :
    (run j z W b).map (·.1) = mReply z W.ghost (.round j b) ∧ Keeps z (step z W (.round j b)) j := by
  obtain ⟨res, e1, e2, e3⟩ := run_spec f calm k
  refine ⟨by rw [e1, e2], ?_⟩
  have mv := moved_round (T := z.2.2.1) (Nm := z.2.2.2) (vk := keysOf G z.2.1) (y := z.1) (g := W.ghost) (j := j) (b := b)
    (cert := fun k b => ran (@varve_keys.batch.certified (G.ext (testing G z.2.2.1)) (setupOf z) (digArr G.root)
      (digArr k) b) = some true)
  have e4 : ((step z W (.round j b)).ghost.σ.mem j, (step z W (.round j b)).ghost.trail j) = after z W j b := by
    have : (step z W (.round j b)).ghost = moved z.2.2.1 z.2.2.2 (keysOf G z.2.1) z.1 W.ghost (fun k b => ran
        (@varve_keys.batch.certified (G.ext (testing G z.2.2.1)) (setupOf z) (digArr G.root) (digArr k) b) = some true)
        (.round j b) := by
      unfold step; dsimp only; split <;> rfl
    rw [this]
    unfold after
    dsimp only at mv
    split at mv
    · rename_i h; rw [h]; exact Prod.ext mv.1 mv.2
    · rename_i h
      split
      · exact absurd ‹_› (h _ _)
      · exact Prod.ext mv.1 mv.2
  unfold Keeps
  rw [show (step z W (.round j b)).ghost.σ.mem j = _ from congrArg Prod.fst e4,
    show (step z W (.round j b)).ghost.trail j = _ from congrArg Prod.snd e4]
  unfold step
  dsimp only
  rw [if_neg f.live, e1]
  rcases res with _ | o
  · exact e3
  · simp only [Function.update_self]
    exact e3

end Refine.Seed.BatchTop.Proof.Machine
