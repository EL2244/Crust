import Refine.MoulinMajorityFull.Proof.CheckProgram
import Refine.MoulinMajorityFull.Proof.CheckRun
import Refine.MoulinMajorityFull.Proof.CheckTrade
import Refine.MoulinMajorityFull.Proof.LinkPadded
import Refine.MoulinMajorityFull.Proof.LinkSendSpec
open _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
open Classical
open Common (Bytes)
open MoulinMajority.Byte
variable [X : MoulinMajority.Rust.Ext] {G : Setup} (K : Kem) (t : MoulinMajority.Task G) (i : Party G) (n : ℕ) (o : PartyState G) (s : Stage) (J : Here G → Prop)

def PadReady (H : Here G) (f : ℕ) : Prop := ∀ a ∈ sidePlaces H.l.task .Dealers, partyOfPlace H.l.task a = some H.l.party → ShowArcs H f ∧
  ∀ p ∈ sidePlaces H.l.task .Dealers, p ≠ a → (H.runs (placeParty H.l.task p H.l.party)).length = 64 ∧ ∀ count ≤ 51200,
    (runStream H.l.task H.runs H.l.party "show pad" (placeParty H.l.task (min a p) H.l.party) (placeParty H.l.task (max a p) H.l.party)
      [MoulinMajority.le 2 f]).Unspent' Moulin.P 0 count
structure OnLink (c : ℕ) (x : link.Link) (H : Here G) : Prop where
  (link : LinkIs x H s) (task : H.l.task = t) (party : H.l.party = i) (count : H.l.n + 1 = n + c) (attempts : H.l.attempts = 0) (own : H.own = o)
  (keys : H.bare = false → ∀ j ∈ t.partyList.erase i, (H.keys j).length = 64) (shows : t.attempts ≠ 0 → H.bare = false → s = .shows)
  (start : H.l.start = 0) (open' : s ≠ .committed) (pads : ∀ f < 32, PadReady H f) (le : c ≤ 6) (short : ShortLine x.line) (rest : J H)
  (showLen : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
  (runs64 : s = .shows → ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
def Lasts : Prop := ∀ H H' y, J H → HeadFrame H H' false y → J (lateMid y.r H')
variable {K t i n o s J}
theorem OnLink.fields (hC : Checks t n) {c x H} (h : OnLink t i n o s J c x H) (hc : c < 6) : H.l.fields = (checkRounds t).getD c [] := by
  have := hC.low; have := h.count
  rw [Link.fields, if_pos h.attempts, h.task, ← hC.fields c hc, show H.l.n = n - 1 + c by omega]
theorem lands_one (hC : Checks t n) (hJ : Lasts J) (hi : i ∈ t.parties) {c x H} (h : OnLink t i n o s J c x H) (hc : c < 6) {f : MoulinMajority.Field G}
    (hf : (checkRounds t).getD c [] = [f]) {m : Outgoing G (PartyState G)} (h1 : m.spread = false) (h2 : m.step = .other) {φ : Form} {v : Vals}
    (kind : Ours t f ∧ φ = f.entry t i ∧ v = (m.body o).entry i ∧ (i ∈ f.senders t → cut φ.span v = v) ∧ (m.lists = true → i ∈ f.senders t) ∨
      f = .sum t.dealers φ ∧ v = (m.body o).sum ∧ m.lists = false)
    (echo : Tagged f → ∀ j ∈ t.partyList, j ∈ m.echo) {fs data d} (hfs : List.Forall₂ (FieldIs t H.l.n false) fs.val [f])
    (hd : data.val = [d]) (e : bytes d.val = if i ∈ f.senders t then MoulinMajority.pack φ v else []) :
    Lands (partyRole K) (·.line) X.toTables (link.Link.exchange x fs data) m H x.line fun d x' r l H' =>
      OnLink t i n o s J (c + 1) x' H' ∧ Came t f d r l := by
  have hfl := (h.fields hC hc).trans hf
  have := hC.low; have := hC.high; have := h.count
  obtain ⟨c0, hc0, hF⟩ : ∃ c0, fs.val = [c0] ∧ FieldIs t H.l.n false c0 f := by
    generalize fs.val = u at hfs; cases hfs with | cons a b => cases b; exact ⟨_, rfl, a⟩
  have entry (H' : Here G) (e1 : H'.l.task = t) (e2 : H'.l.party = i) : H'.entry (m.body o) f = pure (MoulinMajority.pack φ v) := by
    rcases kind with ⟨⟨x, rfl⟩ | ⟨w, x, m, rfl⟩, rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp only [Here.entry, e1, e2] <;> rfl
  have one {k : ℕ} {g : MoulinMajority.Field G} (hk : H.l.fields[k]? = some g) : k = 0 ∧ g = f := by
    rw [hfl] at hk; cases k <;> simp_all
  have gv (A B x y) (u : f = .echo "gv" A B x y) : False := by
    subst u; interval_cases c <;> simp [checkRounds] at hf
  have hold : i ∈ t.partyList := (mem_sort _).2 hi
  have size (hs : i ∈ f.senders t) : entrySize (H.staged .other).l H.l.party f = φ.size := by
    rcases kind with ⟨⟨x, rfl⟩ | ⟨w, x, m, rfl⟩, rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp [entrySize, ByteBlame.sentForm, sizeOf', tagCount, Here.staged, hs, h.task, h.party, Field.targets, Nat.mul_comm,
        Field.entry, show Form.size [] = 0 from rfl]
  have fit : FormFits fs H .other := by
    obtain ⟨t1, t2, t3, t4⟩ := hC.thin hc hf hF
    have all := allParties_length_le hC.ok hC.task
    have big := Code.usize_big
    have short : φ.size ≤ 281600 := by
      rcases kind with ⟨-, rfl, -⟩ | ⟨e, -⟩
      exacts [(t3 i).trans (by decide), t4 _ _ e]
    have tags : tagCount t i f ≤ 256 := by
      have : (t.partyList.erase i).length ≤ 256 := List.length_erase_le.trans (le_trans (by simp [allParties]) all)
      rcases kind with ⟨⟨x, rfl⟩ | ⟨w, x, m, rfl⟩, -⟩ | ⟨rfl, -⟩
      exacts [Nat.zero_le _, this, Nat.zero_le _]
    refine ⟨by rw [h.task]; omega, fun y hy => ?_, fun _ _ => .inr (h.task ▸ hC.new), ?_⟩
    · obtain rfl : y = c0 := by simpa [hc0] using hy
      rw [h.task]; exact (Nat.mul_le_mul all (show _ ≤ 41 by omega)).trans (by omega)
    · rw [show (H.staged .other).l.fields = [f] from hfl, List.map_singleton, List.sum_singleton]
      split
      · next hs => rw [size (h.task ▸ h.party ▸ hs), h.task, h.party]; omega
      · omega
  refine lands_of_head (Q' := fun d x' y H' => LinkIs x' H' s ∧ SendOut fs d H' y ∧ HeadFrame H H' false y ∧ ShortLine x'.line) ?_ ?_
  · simp only [partyRole, h.own, h1, h2]
    refine meets_weaken (Link.send_kept_spec hC.ok h.link (by omega) (h.task ▸ hC.task) (fun k hk => by simp [h.task, Task.receiverList, hC.new] at hk)
      (h.task ▸ hC.small) ⟨⟨false, by rw [h.task]; exact hfl ▸ hfs⟩, by rw [hd, hc0]; rfl, ?_, ?_, ?_, ?_,
        named_plain (t := t) (by rw [show (H.staged .other).l.fields = [f] from hfl]; exact hfs) rfl fun _ _ _ _ u => gv _ _ _ _ (List.mem_singleton.1 (hfl ▸ u)).symm⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      fit (trade_fits hC hc hf hi h.task h.party hfl hc0 hF h.showLen h.runs64 h.keys (by omega)) h.short) (fun _ _ a => a)
      fun _ _ _ ⟨a, g, d, y, b, c, e, f, _, _⟩ => ⟨d, y, b, c, a, e, f, g⟩
    · intro k hk g hg hs
      obtain ⟨rfl, rfl⟩ := one hg
      rw [h.task, h.party] at hs
      simp only [hd, List.getElem_cons_zero, e, if_pos hs]
      rw [entry (H.staged .other) h.task h.party]; exact endsP_pure _
    · intro k hk g hg hs
      obtain ⟨rfl, rfl⟩ := one hg
      rw [h.task, h.party] at hs
      simp only [hd, List.getElem_cons_zero]
      rw [← bytes_length, e, if_pos hs, pack_length, size hs]
    · intro k g hg _ ht hb
      obtain ⟨rfl, rfl⟩ := one hg
      refine ⟨by omega, ?_⟩
      rcases kind with ⟨⟨x, rfl⟩ | ⟨w, x, m, rfl⟩, -⟩ | ⟨rfl, -⟩
      · simp [tagCount] at ht
      · rw [h.party]; exact h.keys hb
      · simp [tagCount] at ht
    · intro cr k hk w xf hg
      obtain ⟨rfl, e⟩ := one hg
      rcases kind with ⟨⟨x, rfl⟩ | ⟨w, x, m, rfl⟩, -⟩ | ⟨rfl, -⟩ <;> cases e
    · show (H.l.fields.any _) = false
      rw [hfl]
      rcases kind with ⟨⟨x, rfl⟩ | ⟨w, x, m, rfl⟩, -⟩ | ⟨rfl, -⟩ <;> simp [Here.staged, h.party, hold]
    · show (H.l.fields.filter _).length ≤ 1
      rw [hfl]; exact List.length_filter_le _ _
    · show (H.l.fields.filter _).length ≤ 1
      rw [hfl]; exact List.length_filter_le _ _
    · intro g hg ht j hj _
      obtain rfl : g = f := by rw [show (H.staged .other).l.fields = [f] from hfl] at hg; simpa using hg
      rcases kind with ⟨⟨x, rfl⟩ | ⟨w, x, m, rfl⟩, -⟩ | ⟨rfl, -⟩
      · cases ht
      · exact echo rfl j hj
      · cases ht
    · intro common private' x hx hy rid dg a _ _ _ ⟨hl, hne⟩
      rcases kind with ⟨ho, rfl, rfl, hv, hm⟩ | ⟨-, -, hm⟩
      swap
      · exact absurd (hm.symm.trans (show m.lists = true from hl)) (by simp)
      have hs : i ∈ f.senders t := hm hl
      obtain ⟨k, hk, ek⟩ := List.getElem_of_mem hs
      have e1 := listed_one (l := (sentRun H (m.body o) m.echo m.lists false .other).l) hfl hx
        (by rcases ho with ⟨x, rfl⟩ | ⟨w, x, m, rfl⟩; exacts [dealers_nodup _, olds_nodup _])
        (by rcases ho with ⟨x, rfl⟩ | ⟨w, x, m, rfl⟩ <;> rfl) (by rcases ho with ⟨x, rfl⟩ | ⟨w, x, m, rfl⟩ <;> simp) k (h.task ▸ hk)
      have et : (sentRun H (m.body o) m.echo m.lists false .other).l.task = t := h.task
      have es : (sentRun H (m.body o) m.echo m.lists false .other).l.party = i := h.party
      simp only [et, ek] at e1
      have e2 := (hy _ (es ▸ e1) ⟨[], none, [], none, none, false⟩).1
      rw [show (sentRun H (m.body o) m.echo m.lists false .other).l.last = m.body o from rfl, entry _ et es] at e2
      refine hne ?_
      show (x.listed H.l.party).elim 0 (fun y => MoulinMajority.unpack (y.1.entry H.l.task H.l.party) y.2) = (m.body o).entry H.l.party
      simp only [h.party, h.task, e1, Option.elim]
      rw [← show MoulinMajority.pack _ _ = pieceAt (f.common t) k common from Except.ok.inj (Exit.ok.inj (Prod.mk.inj e2).1), unpack_pack, hv hs]
    · exact ⟨fun a => let b := h.link.showing a.1; ⟨b.1, b.2.1, b.2.2, by simp, a.2⟩,
        fun a => ⟨h.shows (h.task ▸ a.1) a.2.2.2.2, a.2.2.2.2⟩⟩
  · rintro d x' y H' ⟨hx, ⟨kept, common, private', hL, -, -, hcut⟩, hH, hs⟩
    have en := hH.n; have := hH.next
    have ef : ({ H'.l with n := y.n } : Link G).fields = [f] := by
      rw [← hfl]; simp only [Link.fields, hH.attempts, h.attempts, if_true, hH.t, en]
    obtain ⟨w, a, e, er⟩ := hH.common
    refine ⟨lateMid y.r H', lateMid y.r H', ?_, rfl, ⟨⟨hx.1, hx.2, hx.3, hx.4, hx.5, hx.6, hx.7, hx.8, hx.9, hx.10, hx.11, hx.12⟩,
      hH.t.trans h.task, hH.party.trans h.party, by show H'.l.n + 1 = _; omega, hH.attempts.trans h.attempts, ?_, ?_, ?_, hH.start.trans h.start, h.open', ?_, hc, hs, hJ _ _ _ h.rest hH, ?_, ?_⟩,
      y.n, kept, common, private', private', H'.bare, { H'.l with n := y.n }, y.x, H'.l, w, a, e, ef ▸ (hH.t.trans h.task) ▸ hL, hH.t.trans h.task, ef, hcut, hH.t.trans h.task, er,
      hH.list rfl⟩
    · refine (party_quiet K y H' (by omega) fun a => by omega).trans ?_
      rw [show H'.l.task.receives y.n H'.received (H'.l.received y.x) = H'.received by
        simp [Task.receives, hH.t.trans h.task, hC.zero, show y.n ≠ 1 by omega]]; rfl
    · rw [← h.own]; show Here.own H' = _; simp only [Here.own, hH.named, hH.received, hH.dither]
    · intro hb; show ∀ j ∈ _, (H'.keys j).length = 64; rw [hH.keys]; exact h.keys (hH.bare ▸ hb)
    · exact fun a b => h.shows a (hH.bare ▸ b)
    · intro g hg
      have := h.pads g hg
      simp only [PadReady, ShowArcs, Here.own, lateMid, hH.t, hH.party, hH.runs, hH.named] at this ⊢
      exact this
    · have := h.showLen
      simp only [lateMid, hH.seeds, hH.runs, hH.t, hH.party] at this ⊢
      exact this
    · intro hs'
      have := h.runs64 hs'
      simp only [lateMid, hH.runs, hH.t, hH.party] at this ⊢
      exact this
theorem OnLink.padded (hC : Checks t n) {c x H} (h : OnLink t i n o s J c x H) : Pads t i o x (n + c) := by
  intro hi w count y hc hw
  have := hC.low; have := hC.high; have := h.count; have := h.le
  have e : x.round.val = n + c := by have := h.link.round_eq h.open'; have := h.start; omega
  obtain ⟨hp, ep⟩ := List.getElem?_eq_some_iff.1 h.link.place
  have hin : x.place.val ∈ sidePlaces H.l.task .Dealers :=
    mem_Ico.2 ((inSide_iff (h.task ▸ hC.task) .Dealers hp).2 (show (H.l.task.partyList ++ H.l.task.receiverList)[x.place.val] ∈ H.l.task.dealers by rw [ep, h.party, h.task]; exact hi))
  obtain ⟨a, b⟩ := h.pads (n + c) (by omega) _ hin h.link.place
  have := engine.padded_game hC.ok h.link h.open' (by omega) (h.task ▸ hC.task) (fun k hk => by simp [h.task, Task.receiverList, hC.new] at hk)
    (h.task ▸ hC.small) w hin (fun p hp q => (b p hp q).1) (by rw [hw.1]; omega) (tab_map hw).1
    (fun p hp q => by rw [e, Nat.mod_eq_of_lt (by omega), hw.1]; exact (b p hp q).2 _ hc) (by omega) (e ▸ a) y
    (fun k hk => by rw [(tab_map hw).2]; simp [List.getD_eq_getElem?_getD, hw.1 ▸ hk])
  rwa [hw.1, h.task, h.party, h.own, e] at this
theorem sends (hC : Checks t n) (hJ : Lasts J) (hi : i ∈ t.parties) : Sends t.plan t i n o (partyRole K) (·.line) (OnLink t i n o s J) where
  pads _ _ _ h := h.padded hC
  first _ H _ _ _ h hd e hv := spec_mono (coins_spec t H.l.n false true) fun _ hfs => meets_weaken
    (lands_one hC hJ hi h (by decide) rfl rfl rfl (.inl ⟨.inl ⟨_, rfl⟩, rfl, rfl, fun a => by
      simp only [lists, List.mem_toFinset, show i ∈ t.dealers from a, if_true]; exact hv, fun a => by simpa [lists, Field.senders] using a⟩) (by simp [Tagged]) hfs hd
      (e.trans (by by_cases a : i ∈ t.dealers <;> simp [lists, Field.senders, Field.entry, a]))) (fun _ _ a => a)
    fun _ _ _ ⟨d, x, a, b, c, e⟩ => ⟨d, x, a, b, c, listed1_of hC.ok hC.task hC.new (e.lists (.inl ⟨_, rfl⟩))⟩
  coin c _ H _ _ _ hc h hd e hv := spec_mono (coins_spec t H.l.n false false) fun _ hfs => meets_weaken
    (lands_one hC hJ hi h (by omega) (by rcases hc with rfl | rfl <;> rfl) rfl rfl (.inl ⟨.inl ⟨_, rfl⟩, rfl, rfl, fun a => by
      simp only [lists, List.mem_toFinset, show i ∈ t.dealers from a, if_true]; exact hv, fun a => by simpa [lists, Field.senders] using a⟩) (by simp [Tagged]) hfs hd
      (e.trans (by by_cases a : i ∈ t.dealers <;> simp [lists, Field.senders, Field.entry, a]))) (fun _ _ a => a)
    fun _ _ _ ⟨d, x, a, b, c, e⟩ => ⟨d, x, a, b, c, listed_of hC.ok hC.task hC.new (e.lists (.inl ⟨_, rfl⟩))⟩
  sum c m k _ H _ _ _ hc hk h hd e := by
    have := (fits_plan hC.task hC.new).sized.bounds
    refine spec_mono (summed_spec t H.l.n false k (by omega)) fun _ hfs => meets_weaken
      (lands_one hC hJ hi h (by omega) (f := .sum t.dealers [(false, m)]) (by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl) rfl rfl
        (.inr ⟨rfl, rfl, rfl⟩) (by simp [Tagged]) (hk ▸ hfs) hd e) (fun _ _ a => a)
      fun _ _ _ ⟨d, x, a, b, c, e⟩ => ⟨d, x, a, b, c, e.summed⟩
  gate _ H _ _ _ h hd e hv := spec_mono (gate_spec t H.l.n false hC.zero) fun _ hfs => meets_weaken
    (lands_one hC hJ hi h (by decide) rfl rfl rfl (.inl ⟨.inr ⟨_, _, _, rfl⟩, rfl, rfl, fun _ => by
      by_cases a : i ∈ t.dealers <;> simp only [lists, hi, Field.entry, hC.zero, a, if_true, if_false] at hv ⊢ <;> exact hv,
      fun _ => (mem_sort _).2 hi⟩)
      (fun _ j hj => show j ∈ t.parties from (mem_sort _).1 hj) hfs hd (e.trans (by simp [lists, Field.senders, Field.entry, Task.partyList, hi, hC.zero]))) (fun _ _ a => a)
    fun _ _ _ ⟨d, x, a, b, c, e⟩ => ⟨d, x, a, b, c, gated_of hC.ok hC.task hC.new hC.zero (e.lists (.inr ⟨_, _, _, rfl⟩))⟩
theorem run_spec (laws : ring.HeldLaws X) (hC : Checks t n) (hJ : Lasts J) (hi : i ∈ t.parties) {x : link.Link} {H : Here G}
    (h : OnLink t i n o s J 0 x H) {seen : List OpenedRelation} {prog : program.Program} (hp : Ready t.plan t i seen o prog)
    {pts : dealt.Points} (hx : Left t.plan t i o pts) :
    Meets X.toTables (·.line) endKind (check.run x prog pts) ((early K (t.plan.check t i seen n)).run H) x.line
      fun r x' v => r = .Ok () ∧ v.1 = .done () ∧ OnLink t i n o s J 6 x' v.2 :=
  run_meets laws (fits_plan hC.task hC.new) (apart_dealers hC.ok hC.task) (sends hC hJ hi) h hp.closed hp.weighs hx
end Refine.MoulinMajorityFull.Check
