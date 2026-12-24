import Refine.Seed.Witness.PlayBatchRead

/-! # The run of the adversary that delivers, draw by draw -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.Witness.PlayBatch

open Aeneas Aeneas.Std varve Classical Common Finset Refine.Seed.Batch Refine.Seed.BatchTop Refine.Seed.BatchTop.Proof
open Refine.Seed.BatchTop.Proof.Cells hiding stepAt
open _root_.Seed.Phase (Low Member Step Post Part Slot Ctx Got parts view context colAt slices)
open Session (parties present rising following packF unpackF)
open SessionTop (Block Posts Vk Msg ofBlock ctBytes ringOf tabled)
open Session.Proof (setup_sizes parties_length cast_val val_cast)
open Batch.Proof (mem_committee' committee_eq)
open Goes (stepAt)
attribute [local irreducible] rising

variable {st : setup.Setup} {G : BatchTop.Given st}
open SessionTop.Proof.Wrap (ev ev_bind ev_call ev_pure)
variable {z : CDraws G} {k : ℕ} {j : F} {bs : List (List ℕ)} {g : Ghost G} {ℓ : F → ℕ}

theorem nats_sliceOf {l : List ℕ} (h1 : ∀ x ∈ l, x < 256) (h2 : l.length ≤ Usize.max) : Rust.nats (sliceOf l).val = l := by
  rw [sliceOf, dif_pos h2, Slice.from_val, Rust.nats, Rust.unbytes, List.map_map, List.map_map]
  exact (List.map_congr_left fun x hx => Nat.mod_eq_of_lt (h1 x hx)).trans (List.map_id l)
theorem reply_bytes {W : World G} {b x} (h : BatchTop.reply z W (.round j b) = some (.inl x)) : ∀ v ∈ x, v < 256 := by
  obtain ⟨-, h⟩ := (Option.ite_none_left_eq_some (p := Closed (keysOf G z.2.1) j W.ghost.σ)).1 h
  obtain ⟨o, h, e⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · obtain ⟨u, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h <;> cases h <;> cases e
  · obtain ⟨⟨u, v⟩, -, rfl⟩ := Option.map_eq_some_iff.1 h
    cases u <;> cases e
    exact Log.Proof.nats_lt _

variable (z) in
/-- The state of the game when each party i has taken ℓ i rounds. -/
structure Mid (ℓ : F → ℕ) (g : Ghost G) : Prop where
  has : ∀ i ∈ committee st, (goes z.1).Has (ℓ i) i (g.σ.mem i)
  out : ∀ i, (g.σ.mem i).out = G.first
  clean : g.σ.corrupt = ∅ ∧ g.σ.wiped = ∅ ∧ g.σ.exposed = ∅
  unforged : ¬ g.forged
  given : Dealt z.1 g.known
  known : ∀ i ∈ committee st, 1 < ℓ i → ∀ l, ∀ p ∈ dealt z.1 i l, p ∈ g.known
  signed : ∀ i ∈ committee st, ∀ n < ℓ i,
    ((signAt z.1 z.2.2.1 z.2.2.2 n i).1, (signAt z.1 z.2.2.1 z.2.2.2 n i).2.1) ∈ g.signed
  secret : g.σ.secret = if ∃ i ∈ committee st, 7 ≤ ℓ i then some (some ((goes z.1).values 0)) else none
variable (z) in
/-- The replies before round k + 1. -/
def Before : ℕ → List (List ℕ) → Prop
  | 0, bs => bs = []
  | k + 1, bs => Wrote z.1 z.2.2.1 z.2.2.2 z.2.1 k bs

variable (ok : Ok G) (h0 : G.first = ∅) (h1 : committee st ⊆ G.holds) (hp : Passes G) (luck : Lucky z)
include ok h0 h1 hp luck

omit h0 h1 hp luck in
theorem Before.nats (hb : Before z k bs) (hk : k < 10) (hj : j ∈ committee st) :
    Rust.nats (sliceOf (Log.delivered bs j.val)).val = Log.delivered bs j.val ∧ (∀ v ∈ Log.delivered bs j.val, v < 256) ∧
      (Log.entriesFrom (Log.delivered bs j.val) 0).isSome := by
  have hn := ok.2.1.2.1
  have : bs.length ≤ st.n.val ∧ (∀ b ∈ bs, ∀ x ∈ b, x < 256) ∧ (Log.delivered bs j.val).length ≤ Usize.max := by
    obtain _ | k := k
    · obtain rfl : bs = [] := hb
      exact ⟨Nat.zero_le _, nofun, Nat.zero_le _⟩
    · exact ⟨hb.length.le, hb.bytes, Wrote.fits ok hb (by omega) hj⟩
  obtain ⟨a, es, e, -⟩ := Log.Proof.delivered_framed (r := j.val) (by omega : st.n.val < 256) this.1 this.2.1 rfl
  exact ⟨nats_sliceOf a this.2.2, a, Option.isSome_iff_exists.2 ⟨es, e⟩⟩

/-- The machine takes its next state and post. -/
theorem Mid.moves (h : Mid z ℓ g) (hj : j ∈ committee st) (e : ℓ j = k) (hk : k < 10) (lo : ∀ i ∈ committee st, k ≤ ℓ i)
    (hb : Before z k bs) : ∃ m', (goes z.1).Has (k + 1) j m' ∧ outcome z.2.2.1 z.2.2.2 (keysOf G z.2.1) j
      (Log.delivered bs j.val) z.1 g = .moves m' (some ((goes z.1).postAt k j)) := by
  have has := e ▸ h.has j hj
  have jA : j ∈ (goes z.1).A := by rw [A_eq h0]; exact hj
  generalize hi : BatchTop.inboxOf z.2.2.1 z.2.2.2 (keysOf G z.2.1) j (Log.delivered bs j.val) z.1 g = x
  have gets : k ≠ 0 → (goes z.1).Gets (k - 1) j (view (host z.1).plan (g.σ.mem j) x).1 := fun c => by
    obtain _ | k := k
    · exact absurd rfl c
    rw [← hi]
    exact Wrote.gets ok luck.distinct luck.some h0 hp luck.keyed hb (by omega) hj has h.given
      (fun c i a => h.known i a (by have := lo i a; omega)) _
  obtain ⟨m', r, has'⟩ := Goes.rounds (x := x) (fits ok h0 h1) jA luck.exact k hk has (by rw [planAt_eq]; exact gets)
  rw [planAt_eq] at r
  have r' : _root_.Seed.Phase.round (host z.1).plan ((host z.1).tablesOf (g.σ.mem j) x) ((host z.1).env j) (g.σ.mem j) x =
      some (m', some ((goes z.1).postAt k j)) := by
    rw [← r]
    obtain rfl | k0 := Nat.eq_zero_or_pos k
    · unfold _root_.Seed.Phase.round; rw [has.last]; rfl
    have l : (host z.1).listed (g.σ.mem j) x = (goes z.1).on (goes z.1).ek := by
      unfold _root_.Seed.Phase.Host.listed
      obtain rfl | k1 := Nat.eq_or_lt_of_le (show 1 ≤ k from k0)
      · rw [if_pos (show _ = some Step.join from has.last)]
        exact Goes.in_eq has.act fun i a => by
          obtain ⟨u, eu, -⟩ := gets nofun i a
          rw [show (view (host z.1).plan (g.σ.mem j) x).1 .join i = _ from eu]; rfl
      · have hl : (g.σ.mem j).last = some (stepAt (k - 1)) := has.last.trans (if_neg (by omega))
        rw [if_neg (by rw [hl]; interval_cases k <;> nofun), if_neg (by rw [hl]; interval_cases k <;> nofun)]
        exact congrArg (·.joins) (has.frame k1)
    rw [_root_.Seed.Phase.Host.tablesOf, l, show _root_.Seed.Phase.nameOf (host z.1).plan _ = _ from has.name]
    rfl
  refine ⟨m', has', ?_⟩
  have jc : j ∈ committee st \ G.first := by rwa [h0, sdiff_empty]
  unfold outcome
  rw [if_neg, if_neg, hi]
  · have o : (host z.1).out (unfiltered g.σ) j x = some (m', some ((goes z.1).postAt k j)) := by
      unfold _root_.Seed.Phase.Host.out
      dsimp only
      rw [show (host z.1).filtered (unfiltered g.σ) x = x from hi ▸ Twins.filtered_inbox _, if_pos]
      · exact r'
      · refine ⟨by simp only [mem_sdiff] at jc ⊢; exact jc, ?_, .inl ?_⟩
        · show j ∉ g.σ.corrupt
          rw [h.clean.1]; exact notMem_empty j
        · show j ∉ g.σ.wiped
          rw [h.clean.2.1]; exact notMem_empty j
    rw [o]
  · rintro ⟨-, c⟩
    have := (hb.nats ok hk hj).2.2
    rw [c] at this; cases this
  · rintro (c | c | c | c | ⟨c, d⟩)
    · exact c jc
    · rw [h.clean.1] at c; exact notMem_empty j c
    · rw [h.clean.2.1] at c; exact notMem_empty j c.1
    · exact c luck.keyed
    · rw [has.squares (by have := has.went.1 c; omega)] at d; exact luck.some d

/-- One round of the game: no signature is forged, and unless inputs meet the machine answers with its post. -/
theorem Mid.one (h : Mid z ℓ g) (hg : Inv g) (hj : j ∈ committee st) (e : ℓ j = k) (hk : k < 10)
    (lo : ∀ i ∈ committee st, k ≤ ℓ i) (hb : Before z k bs) :
    let c : CCall G := .round j (sliceOf (Log.delivered bs j.val))
    let g' := mNext z.2.2.1 z.2.2.2 (keysOf G z.2.1) z.1 g c
    ¬ g'.met → Mid z (Function.update ℓ j (k + 1)) g' ∧
      Back z.1.2.2.1 z.2.2.1 [] (σ z.1 k) j (σ z.1 (k + 1)) ((goes z.1).postAt k j) (stepAt k) ∧
      ∃ s ∈ signWith G z.2.1 (signAt z.1 z.2.2.1 z.2.2.2 k j),
        mReply z g c = some (.inl (Log.replyOf (head z.1 z.2.2.1 k j) s (pieces z.1 k j))) := by
  intro c g' hm
  obtain ⟨m', has', o⟩ := h.moves ok h0 h1 hp luck hj e hk lo hb
  obtain ⟨nb, lt, -⟩ := hb.nats ok hk hj
  have has := e ▸ h.has j hj
  obtain ⟨w1, w2, w3⟩ := writes (T := z.2.2.1) (Nm := z.2.2.2) ok luck.distinct luck.some hk hj h.given (like_has has) (like_has has')
  have out := (outcome_out o).2.1
  obtain ⟨r1, -, r3⟩ := round_state _ _ out
  have r4 : ((host z.1).step (unfiltered g.σ) (.round j (BatchTop.inboxOf z.2.2.1 z.2.2.2 (keysOf G z.2.1) j
      (Log.delivered bs j.val) z.1 g))).wiped = g.σ.wiped := by simp only [_root_.Seed.Phase.Host.step, out]; rfl
  simp only [g', c, mNext, moved, asked, nb, o, w3] at hm ⊢
  have nm := fun x => hm (.inr ⟨h.unforged, x⟩)
  have up : ∀ {i}, i ≠ j → Function.update ℓ j (k + 1) i = ℓ i := fun a => Function.update_of_ne a ..
  replace r1 : ∀ i, ((host z.1).step (unfiltered g.σ) (.round j (BatchTop.inboxOf z.2.2.1 z.2.2.2 (keysOf G z.2.1) j
      (Log.delivered bs j.val) z.1 g))).mem i = if i = j then m' else g.σ.mem i := fun i => by
    rw [r1]; simp only [Function.update_apply]; split_ifs <;> rfl
  refine ⟨⟨fun i hi => ?_, fun i => ?_, ⟨r3.trans h.clean.1, r4.trans h.clean.2.1, h.clean.2.2⟩, ?_, h.given.made hk hj,
    fun i hi a l p hl => ?_, fun i hi n a => ?_, ?_⟩, ?_, ?_⟩
  · dsimp only
    rw [r1]
    by_cases a : i = j
    · subst a; rw [Function.update_self, if_pos rfl]; exact has'
    · rw [up a, if_neg a]; exact h.has i hi
  · dsimp only
    rw [r1]
    by_cases a : i = j
    · rw [if_pos a]; exact has'.out
    · rw [if_neg a]; exact h.out i
  · rintro (a | ⟨u, a, -, b⟩)
    · exact h.unforged a
    obtain _ | k := k
    · obtain rfl : bs = [] := hb
      obtain ⟨s, a, -⟩ := List.mem_flatMap.1 a
      obtain ⟨l, a, -⟩ := of_decide_eq_true (List.mem_filter.1 a).2
      rw [has.last] at a; cases a
    · obtain ⟨i, hi, d⟩ := Wrote.passed ok luck.distinct luck.some hb (by omega) hj has _ u a
      have := h.signed i hi k (lo i hi)
      rw [signAt_eq (by omega), decide_eq_false (by omega)] at this
      exact b (d ▸ this)
  · by_cases b : i = j
    · subst b
      rw [Function.update_self] at a
      obtain rfl | k1 := Nat.eq_or_lt_of_le (show 1 ≤ k by omega)
      · exact mem_made ok _ l p hl
      · exact List.mem_append_right _ (h.known i hi (e ▸ k1) l p hl)
    · exact List.mem_append_right _ (h.known i hi (up b ▸ a) l p hl)
  · by_cases b : i = j
    · subst b
      rw [Function.update_self] at a
      obtain rfl | n1 := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a)
      · exact List.mem_append_left _ (List.mem_singleton_self _)
      · exact List.mem_append_right _ (h.signed i hi n (e ▸ n1))
    · exact List.mem_append_right _ (h.signed i hi n (up b ▸ a))
  · dsimp only
    rw [h.secret]
    by_cases a : ∃ i ∈ committee st, 7 ≤ ℓ i
    · rw [if_pos a, if_neg (fun c => nomatch c.2), if_pos]
      obtain ⟨i, hi, a⟩ := a
      refine ⟨i, hi, ?_⟩
      by_cases b : i = j
      · subst b; rw [Function.update_self]; omega
      · rwa [up b]
    rw [if_neg a]
    by_cases b : 7 ≤ k + 1
    · rw [if_pos ⟨has'.went.2 b, rfl⟩,
        if_neg (by rw [has'.out, h.clean.2.2, show (goes z.1).X = G.first from rfl, h0]; simp),
        if_pos ⟨j, hj, by rwa [Function.update_self]⟩]
      have all : ∀ i ∈ committee st, (g.σ.mem i).values = some ((goes z.1).values i) ∧
          _root_.Seed.Phase.countedOf (host z.1).plan (g.σ.mem i) = _root_.Seed.Phase.countedOf (host z.1).plan m' := fun i hi =>
        ⟨(h.has i hi).values (by have := lo i hi; omega),
          ((h.has i hi).counted (by have := lo i hi; omega)).trans (has'.counted (by omega)).symm⟩
      refine congrArg (fun v => some (some v)) ?_
      unfold _root_.Seed.Phase.Host.family
      rw [_root_.Seed.Uq.through_congr (y' := (goes z.1).values) fun i hi => by
        simp only [mem_filter] at hi; rw [(all i hi.1).1]; rfl]
      refine _root_.Seed.Uq.through_poly (Goes.low_values (fits ok h0 h1)).poly
        (le_trans ?_ (card_le_card (s := committee st) fun i hi => ?_)) 0
      · have := setup_sizes ok.2.1
        show st.f.val + 1 ≤ #(committee st)
        rw [card_all ok.2.1]; omega
      · simp only [mem_filter]
        exact ⟨hi, by rw [(all i hi).1]; rfl, (all i hi).2⟩
    · rw [if_neg fun c => b (has'.went.1 c.1), if_neg]
      rintro ⟨i, hi, c⟩
      by_cases d : i = j
      · subst d; rw [Function.update_self] at c; exact b c
      · exact a ⟨i, hi, up d ▸ c⟩
  · obtain ⟨s, hs, bk⟩ := back ok lt (hg.1 j) o nm
    obtain rfl : stepAt k = s := Option.some.inj (has'.last.symm.trans hs)
    unfold Back at bk ⊢
    rw [w1, (like_has has').out, (like_has has').squares] at bk
    exact bk
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (luck.signs k hk j hj)
    refine ⟨s, hs, ?_⟩
    simp only [mReply, answer, asked, nb, o, w3, Option.map_some, Option.join_some, hs, sealed, w1, w2, Option.elim_some]

omit ok h0 h1 hp luck in
variable (z) in
/-- The code's game on the draw z, as a host. -/
abbrev code (c : CCall G) (cs : List (CCall G)) : c.Reply × List (CCall G) := (BatchTop.reply z (worldOf z cs) c, c :: cs)
omit ok h0 h1 hp luck in
theorem ev_suffix {α : Type} (p : Adversary G α) (cs) : cs <:+ (ev (code z) p cs).2 := by
  induction p generalizing cs with
  | ret a => exact List.suffix_refl _
  | draw p k ih => exact ih _ cs
  | ask x k ih => exact (List.suffix_cons ..).trans (ih _ _)

omit ok h0 h1 hp luck in
theorem Mid.congr {ℓ' : F → ℕ} (h : Mid z ℓ g) (e : ∀ i ∈ committee st, ℓ' i = ℓ i) : Mid z ℓ' g :=
  ⟨fun i hi => e i hi ▸ h.has i hi, h.out, h.clean, h.unforged, h.given, fun i hi a => h.known i hi (e i hi ▸ a),
    fun i hi n a => h.signed i hi n (e i hi ▸ a), h.secret.trans (if_congr (exists_congr fun i => and_congr_right fun hi => by
      rw [e i hi]) rfl rfl)⟩

/-- The parties of l take their round in turn, and the code's replies are their posts. -/
theorem turn_spec (hk : k < 10) (hb : Before z k bs) : ∀ (l : List F) (ℓ : F → ℕ) cs, l.Nodup →
    (∀ j ∈ l, j ∈ committee st ∧ ℓ j = k) → (∀ i ∈ committee st, k ≤ ℓ i) → Mid z ℓ (gOn z cs) →
    ¬ (gOn z (ev (code z) (turn G bs l) cs).2).met →
    Mid z (fun i => if i ∈ l then k + 1 else ℓ i) (gOn z (ev (code z) (turn G bs l) cs).2) ∧
    List.Forall₂ (fun j b => (∀ x ∈ b, x < 256) ∧
      Back z.1.2.2.1 z.2.2.1 [] (σ z.1 k) j (σ z.1 (k + 1)) ((goes z.1).postAt k j) (stepAt k) ∧
      ∃ s ∈ signWith G z.2.1 (signAt z.1 z.2.2.1 z.2.2.2 k j),
        b = Log.replyOf (head z.1 z.2.2.1 k j) s (pieces z.1 k j)) l (ev (code z) (turn G bs l) cs).1
  | [], _, _, _, _, _, h, _ => ⟨h.congr fun _ _ => if_neg List.not_mem_nil, .nil⟩
  | j :: l, ℓ, cs, nd, hl, lo, h, hm => by
    obtain ⟨hj, e⟩ := hl j List.mem_cons_self
    obtain ⟨nj, nd⟩ := List.nodup_cons.1 nd
    generalize hc : (CCall.round j (sliceOf (Log.delivered bs j.val)) : CCall G) = c
    have ee : ev (code z) (turn G bs (j :: l)) cs = (bytesIn (BatchTop.reply z (worldOf z cs)
        (.round j (sliceOf (Log.delivered bs j.val)))) :: (ev (code z) (turn G bs l) (c :: cs)).1,
        (ev (code z) (turn G bs l) (c :: cs)).2) := by
      rw [turn, ev_bind, ev_call, ev_bind, ← hc]; rfl
    rw [ee] at hm ⊢
    have m1 : ¬ (gOn z (c :: cs)).met := fun a => hm (met_later (ev_suffix ..) a)
    subst hc
    obtain ⟨a1, a2, s, a3, a4⟩ := h.one ok h0 h1 hp luck (inv_after ok.2.1 z cs) hj e hk lo hb m1
    have rep := ((code_is_machine st G ok z cs).1 _ (by rwa [ghost_eq ok]) (by rw [ghost_eq ok]; exact a1.unforged)).trans
      (((machine_eq ..).trans (by rw [ghost_eq ok])).trans a4)
    have lt := reply_bytes rep
    obtain ⟨b1, b2⟩ := turn_spec hk hb l _ _ nd (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [Function.update_of_ne (by rintro rfl; exact nj hi)]; exact (hl i (List.mem_cons_of_mem _ hi)).2⟩)
      (fun i hi => by
        by_cases a : i = j
        · subst a; rw [Function.update_self]; omega
        · rw [Function.update_of_ne a]; exact lo i hi) a1 hm
    refine ⟨?_, .cons ?_ b2⟩
    · convert b1 using 2 with i
      by_cases a : i = j
      · subst a; simp
      · simp [a]
    · rw [rep, show bytesIn (some (.inl _)) = _ from if_pos lt]
      exact ⟨lt, a2, s, a3, rfl⟩

/-- After k rounds, each party has taken k rounds. -/
theorem turns_spec : ∀ k ≤ 10, ¬ (gOn z (ev (code z) (turns G k) []).2).met →
    Mid z (fun _ => k) (gOn z (ev (code z) (turns G k) []).2) ∧ Before z k (ev (code z) (turns G k) []).1
  | 0, _, _ => ⟨⟨fun _ _ => ⟨rfl, rfl, rfl, nofun, nofun, nofun, nofun, nofun, nofun, nofun, ⟨nofun, nofun⟩, fun _ _ _ => rfl,
      fun _ => rfl⟩, fun _ => rfl, ⟨rfl, rfl, rfl⟩, id, nofun, fun _ _ => nofun, fun _ _ => nofun, (if_neg (by simp)).symm⟩, rfl⟩
  | k + 1, hk, hm => by
    rw [turns, ev_bind] at hm ⊢
    obtain ⟨a1, a2⟩ := turns_spec k (by omega) fun a => hm (met_later (ev_suffix ..) a)
    obtain ⟨b1, b2⟩ := turn_spec ok h0 h1 hp luck (by omega) a2 (parties st) _ _ (Session.Proof.Params.parties_nodup ok.2.1)
      (fun j hj => ⟨party_iff.2 hj, rfl⟩) (fun _ _ => le_rfl) a1 hm
    refine ⟨b1.congr fun i hi => (if_pos (party_iff.1 hi)).symm, ?_⟩
    generalize (ev (code z) (turn G _ (parties st)) _).1 = bs at b2
    have at' : ∀ i ∈ committee st, ∃ b ∈ bs[i.val - 1]?, (∀ x ∈ b, x < 256) ∧
        Back z.1.2.2.1 z.2.2.1 [] (σ z.1 k) i (σ z.1 (k + 1)) ((goes z.1).postAt k i) (stepAt k) ∧
        ∃ s ∈ signWith G z.2.1 (signAt z.1 z.2.2.1 z.2.2.2 k i),
          b = Log.replyOf (head z.1 z.2.2.1 k i) s (pieces z.1 k i) := fun i hi => by
      have e := Session.Proof.Params.parties_getElem? ok.2.1 (party_iff.1 hi)
      obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
      have := b2.get lt (b2.length_eq ▸ lt)
      rw [show (parties st).get ⟨_, lt⟩ = i from e] at this
      exact ⟨_, List.getElem?_eq_getElem (b2.length_eq ▸ lt), this⟩
    refine ⟨b2.length_eq.symm.trans parties_length, fun b hb => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨a, lt, rfl⟩ := List.getElem_of_mem hb
      exact (b2.get (b2.length_eq ▸ lt) lt).1
    · obtain ⟨b, e, -, -, s, hs, rfl⟩ := at' i hi
      exact ⟨s, hs, e⟩
    · obtain ⟨b, -, -, e, -⟩ := at' i hi
      exact e

end Refine.Seed.Witness.PlayBatch
