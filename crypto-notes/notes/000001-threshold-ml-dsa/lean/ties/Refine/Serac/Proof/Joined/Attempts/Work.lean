import Refine.Serac.Proof.Joined.AttemptsPlan
import Refine.Serac.Proof.Joined.Sole
import Refine.NunatakCores.Proof.Batch.Safe.Joined.Work
import Refine.NunatakCores.Proof.Batch.Safe.Pass
/-! # A turn of attempts finds what it reads -/
noncomputable section
namespace Refine.Serac.Proof.Joined.Att
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.NunatakCores (Ident lists keeps placesIn groupsIn block deg)
open Refine.Serac.Attempts Refine.Serac.Proof.Att
open Refine.SeedEngine.Batch (Party node step IsWire IsShown IsVec Vec listed Knows Plain rounds)
open Refine.SeedEngine.Batch.Proof.Safe Refine.NunatakCores.Prep.Sound
open Refine.NunatakCores (Deals Source signer family knowers dealers dealer lines)
open Refine.NunatakCores.Prep (rankOf toSlot fromSlot)
open nunatak_cores.layout (Slot)
open serac.attempts (Layout)
variable {aes : Cipher} {r : run.Run} {x z : Party} {sh : key.Share} {l : List Bool} {n τ last : ℕ} {S A : U32} {L : Layout} {y : State}

/-- What holds at all times. -/
structure Base (sh : key.Share) (l : List Bool) (n : ℕ) (S A : U32) (τ : ℕ) (L : Layout) (last : ℕ) (x : Party) : Prop where
  share : FitShare sh
  lays : Lays sh.group.profile l n S A τ L x.plan last
  me : x.me = sh.me.val
theorem Base.move (B : Base sh l n S A τ L last x) (e : z.plan = x.plan) (m : z.me = x.me) : Base sh l n S A τ L last z :=
  ⟨B.share, e ▸ B.lays, m.trans B.me⟩
theorem Base.later (B : Base sh l n S A τ L last x) (h : Later x z) : Base sh l n S A τ L last z := B.move h.plan h.me
theorem Base.row (B : Base sh l n S A τ L last x) : Row sh.group.profile := B.lays.row.1
theorem Base.deg (B : Base sh l n S A τ L last x) : Batch.deg x.plan = deg sh.group.profile.cores := by
  obtain ⟨a, -, c⟩ := B.lays.row.2.1
  rw [Batch.deg, degreeOf, a, c]; rfl
theorem Base.count (B : Base sh l n S A τ L last x) : l.length / stages sh.group.profile = n := by
  rw [B.lays.shaped.2.2.1, Nat.mul_div_cancel _ B.row.stages.1]
theorem Base.at (B : Base sh l n S A τ L last x) {a : Slot × ℕ} (m : a ∈ L.slots.val.zipIdx) : a.2 < slots sh.group.profile ∧ a.1 ∈ L.slots.val ∧
    SlotLays x.plan sh.group.profile (rolesFor sh.group.profile S A τ) l last a.2 a.1 ∧ a.1 = L.slots.val[a.2]! := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 m)
  exact ⟨B.lays.shaped.1.slots.1 ▸ lt, e ▸ List.getElem_mem lt, e ▸ B.lays.slots _ lt, by rw [getElem!_pos L.slots.val _ lt, e]⟩
theorem Base.rank (B : Base sh l n S A τ L last x) {j} (e : rankOf L.signers.val sh.me.val = some j) :
    j < T sh.group.profile ∧ (listed S.val)[j]! = x.me := by
  have := B.share.me
  have := B.row.sizes
  rw [B.lays.shaped.2.1] at e
  exact B.me ▸ rank_lt B.lays.row.2.2.1 (by omega) e

theorem first_lanes (B : Base sh l n S A τ L last x) (k : sh.group.profile.kind = .First) : lanes sh.group.profile.cores l 0 = n * 1536 := by
  have one : sh.group.profile.cores.slots.val = 1 := (B.row.first k).2.2.1
  have all : placesIn sh.group.profile.cores 1 0 = block sh.group.profile.cores := by
    rw [placesIn_eq, seats, NunatakCores.inSlot, List.filter_eq_self.2 fun a _ => by
      have := B.row.cores.slotOf_lt (sized_block _) a; simp; omega, List.length_range]
  rw [lanes, all, B.lays.shaped.2.2.1, Nat.mul_assoc, (block_facts B.row).1]
theorem each_goes {α : Type} {v : List α} {f : α → Turn Unit} (h : Sim aes r x)
    (k : ∀ a ∈ v, ∀ r y, Sim aes r y → Later x y → Goes aes (f a) r y fun _ _ => True) : Goes aes (v.forM f) r x fun _ _ => True :=
  (Goes.forM (fun _ _ => True) h (fun _ _ _ _ _ => trivial) k).mono fun _ _ _ _ => trivial
theorem deal_goes {c : nunatak_cores.profile.Profile} {R s k} {F : nunatak_cores.layout.Fresh} (h : Sim aes r x) (d : x.done = 0) (hc : NunatakCores.Cores c)
    (hr : Deals c R) (M : NunatakCores.Makes x.plan c R 1 s k F) : Goes aes (deal F) r x fun _ _ => True := by
  refine each_goes h fun ⟨w, i⟩ m r y h la => ?_
  rw [← la.plan] at M
  have d' : y.done = 0 := la.done.trans d
  obtain ⟨hi, rfl⟩ : ∃ hi : i < F.xi.val.length, F.xi.val[i] = w := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 m)
  have S := M.xi.2 i hi
  obtain ⟨pos, big⟩ := wire_small h.ok.plain S.1.1
  refine .after (value_finds h.runs S.1.1) (fun ⟨a, _⟩ ⟨e, iv⟩ => ?_) h
  dsimp only at e iv ⊢
  subst e
  split
  swap; · exact .pure h trivial
  rename_i g
  have t : (y.mem.values F.xi.val[i].val).There := iv.there.1 (by obtain ⟨v, rfl⟩ := g; simp)
  have kn := h.ok.at.2.2.1 _ S.1.1.1 t
  rw [Knows, S.1.2.2, NunatakCores.family] at kn
  refine .after (residues_finds iv t big) (fun v ⟨len, _⟩ => .need (List.ne_nil_of_length_pos (by simpa [len] using pos)) ?_) h
  split <;> rename_i lt
  · obtain ⟨-, l2⟩ := M.inputs.2 i lt
    have dl := NunatakCores.Proof.Deals.dealer_lt hr hc s i
    have := hc.n_le
    rw [if_pos (M.inputs.1 ▸ lt), knowers, word_small (by omega), Nat.testBit_two_pow, decide_eq_true_eq] at kn
    rw [show (lists F.inputs.val)[i]! = F.inputs.val[i].val by simp [lists, lt]]
    refine each_goes h fun u mu r' y' h' la' => ?_
    have iw := l2 u.1 (List.fst_mem_of_mem_zipIdx mu)
    refine enter_goes h' (enter_moved la'.1 ?_) (by rw [la'.plan, iw.2]; simp)
    simpa only [List.length_map, len] using may_input h.ok d' (kn ▸ iw)
  · refine each_goes h fun u mu r' y' h' la' => ?_
    have mw := List.fst_mem_of_mem_zipIdx mu
    obtain ⟨w1, w2⟩ := M.set.2 u.1 mw
    have one : lines c = 1 := by_contra fun g => by
      have := M.set.1; rw [if_neg g, List.length_eq_zero_iff] at this; simp [this] at mw
    have ei : i = NunatakCores.dealers c := by
      have := (NunatakCores.Proof.wide_chain hc).2.2.2
      have := M.xi.1; have := M.inputs.1
      rw [if_pos one] at *; omega
    rw [if_neg (by omega), ei] at kn
    refine enter_goes h' (enter_moved la'.1 ?_) (by rw [la'.plan, w2]; simp)
    simp only [List.length_map, len]
    exact ⟨w1.1, by rw [Knows, w1.2.2]; exact kn, by rw [w2, w1.2.1]; exact h.ok.until (by omega)⟩
theorem source_finds (h : Sim aes r x) {w : Wire} {c f} (s : Source x.plan w .Residue c f) :
    Finds (do Turn.residues (← Turn.point w)) r (·.length = c) := by
  obtain ⟨fr, dr⟩ := source_free h.ok.good.1.2.1 s
  have := rounds_lt h.ok.W h.ok.plain
  have := h.ok.good.1.2.2.2
  have := read_other fr.1 (by rw [s.1.1.2.1]; simp)
  exact read_finds (point_finds h.runs s.1.1) fun _ i => (residues_finds i (h.ok.at.1.points h.ok.prepares _ fr (.inr (.inr dr)) (by omega))
    (wire_small h.ok.plain s.1.1).2).mono fun _ a => a.1
theorem all_of {α β : Type} {P : β → Prop} {u : List α} {v : List β} (h : List.Forall₂ (fun _ b => P b) u v) : ∀ b ∈ v, P b :=
  fun b m => (forall₂_mem h.flip b m).elim fun _ a => a.2
/-- The carried bits and the noise at Join. -/
def First (sh : key.Share) (n : ℕ) (L : Layout) (y : State) : Prop :=
  (∀ s < slots sh.group.profile, ∀ v ∈ y.bits[s]!, v.length = y.carried.count true * placesIn sh.group.profile.cores 1 s) ∧
    (L.signers.val.testBit sh.me.val → y.low.length = n * 1536)
section
variable (h : Sim aes r x) (B : Base sh y.carried n S A τ L last x)
include h B
theorem newBlocks_goes (d : x.done = 0) (f : First sh n L y) : Goes aes (newBlocks sh L y) r x fun v _ => v.length = y.core.length := by
  refine (Goes.foldlM (fun _ _ _ => True) h trivial fun pre a post all r z e h la _ => ?_).bind fun _ _ _ h _ _ => .pure h (by simp [NunatakCores.Prep.placed])
  have B := B.later la
  have d : z.done = 0 := la.done.trans d
  obtain ⟨hs, -, lay, -⟩ := B.at (a := a) (by simp [e])
  refine Goes.bind (Q := fun _ _ => True) ?_ fun all r' z' h' la' _ => (each_goes h' fun u mu r2 z2 h2 l2 => ?_).bind fun _ _ _ h _ _ => .pure h trivial
  · split
    · exact .pure h trivial
    rename_i F eF
    have M := lay.blocks F eF
    refine (deal_goes h d B.row.cores B.lays.deals.1 M).bind fun _ r1 z1 h1 l1 _ => .after (Finds.mapM (S := fun _ v => v.length = _) fun w mw => ?_)
      (fun ξ hξ => .need (all_of hξ) (.pure h1 trivial)) h1
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mw
    exact source_finds h1 (l1.plan ▸ M.xi.2 i hi)
  · have g := lay.carried u.1 (List.of_mem_zip mu).1
    rw [← (B.later (la'.trans l2)).deg]
    refine (giveBits_goes h2 (give_moved (la'.trans l2).1 ?_)).mono fun _ _ _ _ => trivial
    rw [f.1 _ hs _ (List.of_mem_zip mu).2]
    exact ⟨g.1.1, g.2, by rw [g.1.2.1]; exact h.ok.until (by omega)⟩
theorem terms_finds {j} (e : rankOf L.signers.val sh.me.val = some j) (a : y.y.length = n * 1280) (b : y.low.length = n * 1536)
    (c : y.core.length = n * 1536) : Finds (terms sh L y j) r (·.length = n * 1536) := by
  obtain ⟨jt, me⟩ := B.rank e
  refine .need ⟨by rw [State.count, B.count, a], b.trans c.symm⟩ (Finds.bind (Finds.foldlM (·.length = n * 1536) (by simp [c]) fun all s ms ha => ?_)
    fun u hu => .pure (by simp [NunatakCores.Prep.times_length, a, b, c, hu]))
  split at ms <;> rename_i jf
  swap; · simp at ms
  obtain ⟨hs, -, lay, es⟩ := B.at ms
  have dl : s.1.dithers.val.length = 4 * (f sh.group.profile + 1) := es ▸ (Shaped.slot B.lays.shaped.1 hs).2.2.2.2.2.1
  refine (Finds.mapM (S := fun _ v => v.length = lanes sh.group.profile.cores y.carried s.2) fun e he => ?_).bind fun digits hd =>
    .need (all_of hd) ?_
  · have he := List.mem_range.1 he
    have lt : 4 * j + e < s.1.dithers.val.length := by omega
    have src := lay.dithers _ lt
    rw [show (4 * j + e) / 4 = j by omega, show signer (rolesFor _ S A τ) j = x.me from me] at src
    rw [getElem!_pos s.1.dithers.val _ lt]
    exact read_finds (value_finds h.runs src.1.1) fun _ i => .map ((clear_finds i (own_source h.ok src).1 (wire_small h.ok.plain src.1.1).2).mono
      fun _ a => by simpa using a)
  · rw [getElem!_pos s.1.dithers.val 0 (by omega)]
    exact (value_finds h.runs (lay.dithers 0 (by omega)).1.1).bind fun _ i => .need i.1 (.pure (by rw [NunatakCores.Prep.fromSlot_length, ha]))
omit B in
theorem tagged_goes {ring} {place : nunatak_cores.layout.Tags → Place} {form : ℕ → store.Data} (d : x.done < last)
    (hp : ∀ t ∈ L.tags.val, ∃ v U, NunatakCores.Placed x.plan (place t) (.Loose v) ring n U last)
    (hf : ∀ m v, ∃ u, IsVec m 1 ring n (form v) u ∧ u.There) : Goes aes (Attempts.tagged L ring n place form) r x fun _ _ => True := by
  refine each_goes h fun t mt r z h la => ?_
  obtain ⟨v, U, a1, a2, a3, a4, -, a5⟩ := hp t.1 (List.of_mem_zip mt).1
  obtain ⟨u, i, th⟩ := hf (Batch.deg z.plan) t.2
  rw [← la.plan] at a1 a2 a3 a4 a5
  exact hand_goes h ⟨a1, a3, a4, h.ok.until (by rw [la.done]; omega), by rw [a2]; trivial⟩ i th (.inr ⟨_, a2⟩)
omit h in
theorem tag_at {t} (m : t ∈ L.tags.val) : ∃ v, NunatakCores.Loose x.plan t.residues .F n v A.val last ∧ NunatakCores.Loose x.plan t.bits .K n v A.val last := by
  obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem m
  exact ⟨_, B.lays.tags v hv⟩
theorem joined_goes (d : x.done = 0) (f : First sh n L y) (a : L.signers.val.testBit sh.me.val → y.y.length = n * 1280)
    (c : y.core.length = n * 1536) : Goes aes (joined sh L y) r x fun y' _ => y'.carried = y.carried ∧ y'.y = y.y := by
  have small := B.lays.shaped.2.2.2.2
  have late := B.lays.late
  refine (newBlocks_goes h B d f).bind fun core r z h la hc => ?_
  have B := B.later la
  have d : z.done = 0 := la.done.trans d
  refine Goes.bind (Q := fun y' _ => y'.carried = y.carried ∧ y'.y = y.y) ?_ fun y' r' z' h' la' e => ?_
  · split
    · exact .pure h ⟨rfl, rfl⟩
    rename_i j ej
    have sg : L.signers.val.testBit sh.me.val := by_contra fun g => by simp [rankOf, g] at ej
    refine .after (terms_finds (y := { y with core := core, bits := _ }) h B ej (a sg) (f.2 sg) (hc.trans c)) (fun v hv => ?_) h
    obtain ⟨a1, a2, a3, a4, -, a5⟩ := B.lays.difference.1
    obtain ⟨u, i⟩ := isVec_q (Batch.deg z.plan) 1 v (by omega)
    refine (hand_goes h ⟨a1, a3, a4.trans hv.symm, h.ok.until (by omega), by rw [a2]; trivial⟩ i (q_there _) (.inl ⟨_, a2⟩)).bind
      fun _ _ _ h _ _ => .pure h ⟨rfl, rfl⟩
  · rw [State.count, B.count]
    refine (tagged_goes (last := last) h' (by rw [la'.done]; omega) (fun t m => ?_) fun m v => ?_).bind fun _ _ _ h _ _ => .pure h e
    · obtain ⟨v, g, -⟩ := tag_at (B.later la') m; exact ⟨_, _, g.1⟩
    · obtain ⟨u, i⟩ := isVec_f m 1 (List.map _ (List.range n)) (by simp; omega)
      exact ⟨_, by simpa only [List.length_map, List.length_range] using i, f_there _⟩
omit h in
theorem reply_finds (R : Batch.Runs r x) (hp : Plain x.plan) (s : Short x.plan x.mem.publics) (t : (x.mem.publics L.difference.2.1.val).There) :
    Finds (reply sh L n) r (·.length = n * 1536) := by
  obtain ⟨p, q, u⟩ := B.lays.difference
  have := B.row.fields
  refine (told_finds R q.1).bind fun ⟨_, _⟩ ⟨e, i⟩ => ?_
  cases e
  refine (residues_finds i t (shown_small hp q.1)).bind fun J ⟨a, b⟩ => .need ⟨a, fun v m => ?_⟩ (.pure (by simpa using a))
  have := s _ p.1 _ _ p.2.1 u (fun i hi e => by_contra fun ne => (B.lays.alone i hi ne).1 (by simp [repliesOf, e])) v (by rw [b]; exact m)
  rwa [show (cutFor sh.group.profile).kept.val = kept sh.group.profile from word_small (by unfold kept; omega)] at this
/-- The bits of J' are there. -/
def Told (L : Layout) (x : Party) : Prop := ∀ s ∈ L.slots.val, ∀ u ∈ s.j.val, (x.mem.publics u.val).There
theorem digits_goes [seed_engine.Ext] (d : x.done = cutAt y.carried) : Goes aes (Attempts.digits sh L y) r x fun _ => Told L := by
  obtain ⟨p, q, u⟩ := B.lays.difference
  unfold Attempts.digits
  rw [State.count, B.count]
  refine .after (reply_finds B h.runs h.ok.plain (reached_short h.ok.W h.reached)
    (reply_there h.ok p.1 u (by rw [p.2.2.2.2.2, d]) (.inr p.2.2.1))) (fun J hJ => ?_) h
  refine (Goes.forM (fun (s : Slot × ℕ) z => ∀ u ∈ s.1.j.val, (z.mem.publics u.val).There) h (fun _ _ _ la g u m => la.2.publics _ (g u m))
    fun s ms r z h la => ?_).mono fun _ z _ g s m => ?_
  · obtain ⟨hs, -, lay, -⟩ := (B.later la).at ms
    refine (Goes.forM (fun (u : Public × ℕ) z => (z.mem.publics u.1.val).There) h (fun _ _ _ la g => la.2.publics _ g)
      fun u mu r' z' h' la' => reveal_goes h' ?_).mono fun _ z _ g u m => ?_
    · obtain ⟨a, b, c⟩ := lay.j u.1 (List.fst_mem_of_mem_zipIdx mu)
      have bl := block_facts B.row
      have : J.length / block sh.group.profile.cores = y.carried.length := by
        rw [hJ, B.lays.shaped.2.2.1, ← bl.1, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by omega)]
      rw [List.length_map, NunatakCores.Prep.toSlot_length, this]
      rw [← la'.plan] at a b c
      exact ⟨a, b, h'.ok.until (by rw [c, la'.done, la.done, d])⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
      exact g (_, i) (List.mem_zipIdx_iff_getElem?.2 (by simp [hi]))
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    exact g (_, i) (List.mem_zipIdx_iff_getElem?.2 (by simp [hi]))
theorem bitTags_goes [seed_engine.Ext] (d : x.done + 1 = last) (t : Told L x) (ne : L.tags.val ≠ []) :
    Goes aes (do Turn.settle; bitTags sh L y; pure y) r x fun y' _ => y' = y := by
  have late := B.lays.late
  have small := B.lays.shaped.2.2.2.2
  have one : 1 ≤ cutAt y.carried := by unfold cutAt; split <;> omega
  have first : sh.group.profile.kind = .First := by_contra fun g => ne (List.length_eq_zero_iff.1 (by rw [B.lays.shaped.1.tags, if_neg g]))
  have s0 : 0 < L.slots.val.length := by rw [B.lays.shaped.1.slots.1]; have := B.row.sizes; omega
  have lay := B.lays.slots 0 s0
  refine (settle_goes h).bind fun _ r z h' la e => Goes.bind (Q := fun _ _ => True) ?_ fun _ _ _ h _ _ => .pure h rfl
  subst e
  unfold bitTags
  dsimp only
  rw [State.count, B.count, getElem!_pos L.slots.val 0 s0]
  refine .after (Finds.mapM (S := fun _ v => v.length = n * 1536) fun w mw => ?_) (fun W hW => .need (all_of hW)
    (tagged_goes (last := last) h' (by rw [la.done]; omega) (fun t m => ?_) fun m v => ?_)) h'
  · obtain ⟨o, rd⟩ := lay.w w mw
    have lm : w ∈ lasting L.slots.val[0] := List.mem_append_left _ mw
    have th := form_all h.ok (by omega) (fun w hw => ⟨(B.lays.flow w hw).1, (B.lays.flow w hw).2.1⟩) (fun w hw u hu => by
        obtain ⟨s, ms, mu⟩ := (B.lays.flow w hw).2.2.1 u hu
        obtain ⟨a, ma, rfl⟩ := List.mem_map.1 mu
        exact t s ms a ma) (fun w hw a ha => free_of ((B.lays.flow w hw).2.2.2 a ha))
      (B.lays.own.1 _ (List.getElem_mem s0) w lm) (free_of (B.lays.stands _ (List.getElem_mem s0) w lm)) o.1.2.1 o.2.1 (by omega)
    rw [← B.deg, ← first_lanes B first]
    exact read_finds (point_finds h'.runs o.1) fun _ i => planes_finds i th (wire_small h.ok.plain o.1).2
  · obtain ⟨v, -, g⟩ := tag_at (B.later la) m; exact ⟨_, _, g.1⟩
  · obtain ⟨u, i⟩ := isVec_k m 1 (List.map _ (List.range n)) (by simp; omega)
    exact ⟨_, by simpa only [List.length_map, List.length_range] using i, k_there _⟩
theorem work_goes [seed_engine.Ext] (f : x.done = 0 → First sh n L y) (a : L.signers.val.testBit sh.me.val → y.y.length = n * 1280)
    (c : y.core.length = n * 1536) (t : cutAt y.carried < x.done → Told L x) :
    Goes aes (work sh L y) r x fun y' z => y'.carried = y.carried ∧ y'.y = y.y ∧ (cutAt y.carried ≤ x.done → Told L z) := by
  obtain ⟨p, -⟩ := B.lays.difference
  have late := B.lays.late
  have big : x.done < 2 ^ 32 := h.ok.good.1.2.2.2.trans_lt h.ok.plain.lengths.2.2.2.2.2.1
  refine .after .done (fun _ e => .after .plan (fun _ e' => ?_) h) h
  rw [e, e', done_eq h.runs, plan_eq h.runs]
  refine .need ⟨big, List.forall_mem_cons.2 ⟨p.1, fun u m => ?_⟩⟩ (Goes.bind (Q := fun y' _ => y'.carried = y.carried ∧ y'.y = y.y) ?_
    fun y1 r1 z1 h1 l1 ⟨e1, e2⟩ => ?_)
  · obtain ⟨t, mt, rfl⟩ := List.mem_map.1 m
    exact (tag_at B mt).choose_spec.2.1.1
  · split
    · exact joined_goes h B ‹_› (f ‹_›) a c
    · exact .pure h ⟨rfl, rfl⟩
  have B1 : Base sh y1.carried n S A τ L last z1 := e1 ▸ B.later l1
  have tail (r2 z2) (h2 : Sim aes r2 z2) (l2 : Later z1 z2) (t2 : cutAt y.carried ≤ x.done → Told L z2) : Goes aes
      (if L.tags.val ≠ [] ∧ x.done + 1 = (step x.plan L.tags.val[0]!.bits.1.val).round.val then (do Turn.settle; bitTags sh L y1; pure y1) else pure y1)
      r2 z2 fun y' z => y'.carried = y.carried ∧ y'.y = y.y ∧ (cutAt y.carried ≤ x.done → Told L z) := by
    split <;> rename_i g
    · have l0 := List.length_pos_iff.2 g.1
      have := (B.lays.tags 0 l0).2.1.2.2.2.2.2
      rw [getElem!_pos L.tags.val 0 l0, this] at g
      exact (bitTags_goes h2 (B1.later l2) (by rw [l2.done, l1.done]; exact g.2) (t2 (by omega)) g.1).mono
        fun _ z la e => ⟨e ▸ e1, e ▸ e2, fun c s m u mu => la.2.publics _ (t2 c s m u mu)⟩
    · exact .pure h2 ⟨e1, e2, t2⟩
  dsimp only
  split <;> rename_i g <;> rw [p.2.2.2.2.2] at g
  · exact (digits_goes h1 B1 (by rw [l1.done, e1]; exact g)).bind fun _ r2 z2 h2 l2 t2 => tail r2 z2 h2 l2 fun _ => t2
  · exact tail r1 z1 h1 (.refl _) fun c s m u mu => l1.2.publics _ (t (by omega) s m u mu)
end

end Refine.Serac.Proof.Joined.Att
