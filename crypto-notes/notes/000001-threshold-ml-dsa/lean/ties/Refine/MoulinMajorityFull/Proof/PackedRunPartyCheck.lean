import Refine.MoulinMajorityFull.Proof.CoordinatorPackedFields
import Refine.MoulinMajorityFull.Proof.OpenFit
import Refine.MoulinMajorityFull.Proof.PackedCheckCame
import Refine.MoulinMajorityFull.Proof.PackedRunPartyArcs
import Refine.MoulinMajorityFull.Proof.PackedRunPartyCarry
open Refine.MoulinMajorityFull.Packed _root_.Rust Moulin MoulinMajority MoulinMajority.Packed
open moulin_majority_full.link.Link.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun.Party
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Common
open Classical
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}
open Finset Refine.MoulinMajorityFull.LinkMath
variable {x₀ x : link.Link} {H₀ H H' : Here G} {n : ℕ}

theorem pads_law (hS : Start x₀ H₀) (h : At x₀ H₀ n x H) (h31 : n < 32) (w : alloc.vec.Vec field.Fp) {len : ℕ} {f : ℕ → Fp}
    (hw : Audit.Tab IsP w.val len f) (hl : len < 2 ^ 21) : packed.check.padded_over_s x w ⦃ d => bytes d.val = MoulinMajority.pack [(false, len)]
      (cut (len, 0) (ofP f + padOver H₀.l.party H₀.l.task.parties H.own.streams (.opening (.ofNat 32 n)))) ⦄ := by
  have ht : Ok H.l.task := h.frame.t ▸ hS.packed
  have fit : LinkFits H.l.task := h.frame.t ▸ hS.fits
  have new := (Packed.sizes G _ ht).sizes.2.2.2.2.2.2.2.2.2
  have pl' := h.place hS
  have old := hS.party
  rw [← h.frame.t, ← h.frame.party] at pl' old ⊢
  obtain ⟨here, me'⟩ := List.getElem?_eq_some_iff.1 pl'
  have fl : x.round.val = n := by have := h.link.round_eq nofun; rw [h.frame.start, hS.start] at this; have := h.count.1; omega
  have f32 : x.round.val % 65536 = n := by rw [fl]; omega
  have pl : sidePlaces H.l.task .Old = Ico 0 H.l.task.partyList.length := by rw [sidePlaces, placesOf]
  set seat := fun p => placeParty H.l.task p H.l.party
  have at' (p) (hp : p < H.l.task.partyList.length) : seat p = H.l.task.partyList[p] := by
    simp [seat, placeParty, allParties, List.getElem?_append_left hp, List.getElem?_eq_getElem hp]
  have me : seat x.place.val = H.l.party := (at' _ here).trans me'
  have mono : ∀ p ∈ Ico 0 H.l.task.partyList.length, ∀ q ∈ Ico 0 H.l.task.partyList.length, p < q ↔ seat p < seat q := fun p hp q hq => by
    rw [at' p (mem_Ico.1 hp).2, at' q (mem_Ico.1 hq).2]
    exact ((Finset.sortedLT_sort _).getElem_lt_getElem_iff).symm
  have img : (Ico 0 H.l.task.partyList.length).image seat = H.l.task.parties := by
    ext j
    simp only [mem_image, mem_Ico]
    refine ⟨fun ⟨p, ⟨_, hp⟩, e⟩ => by rw [← e, at' p hp]; exact (mem_sort _).1 (List.getElem_mem hp), fun m => ?_⟩
    obtain ⟨p, hp, e⟩ := List.getElem_of_mem ((mem_sort (· ≤ ·)).2 m)
    exact ⟨p, ⟨Nat.zero_le _, hp⟩, (at' p hp).trans e⟩
  have hh : x.place.val ∈ Ico 0 H.l.task.partyList.length := by simpa using here
  have er := LinkPad.image_erase seat _ mono _ hh
  rw [img, me] at er
  have part (p) (hp : p ∈ Ico 0 H.l.task.partyList.length) (ne : p ≠ x.place.val) : seat p ∈ H.l.task.partners H.l.party ∧ seat p ≠ H.l.party := by
    have : seat p ∈ H.l.task.parties.erase H.l.party := er ▸ mem_image_of_mem _ (mem_erase.2 ⟨ne, hp⟩)
    exact ⟨h.partner hS (mem_of_mem_erase this) (ne_of_mem_erase this), ne_of_mem_erase this⟩
  have ends (p) : seat (min x.place.val p) = H.l.party ∧ seat (max x.place.val p) = seat p ∨
      seat (min x.place.val p) = seat p ∧ seat (max x.place.val p) = H.l.party := by
    rcases le_total x.place.val p with c | c
    · rw [min_eq_left c, max_eq_right c]; exact .inl ⟨me, rfl⟩
    · rw [min_eq_right c, max_eq_left c]; exact .inr ⟨rfl, me⟩
  unfold packed.check.padded_over_s
  simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, secret.Secret.Insts.CoreOpsDerefDeref.deref, Std.lift,
    bind_tc_ok, alloc.vec.Vec.deref_mut, Std.uncurry]
  have lw : (alloc.vec.Vec.slice w).val.length = len := hw.1
  refine spec_bind (Link.pad_run_spec fpLaws (by decide) ht.setup h.link nofun (by have := h.count; omega) ht.task fit.points fit.small _
    "show pad" (spells_toStr "show pad" (by decide +kernel)) x.round .Old _ (pl ▸ hh) (fun p hp ne => (part p (pl ▸ hp) ne).1)
    (fun p hp ne => h.runs hS _ (part p (pl ▸ hp) ne).1) (by rw [lw]; omega)
    (fun v m => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m; exact (hw.2 i hi).1)
    fun p hp ne => by
      rw [f32, lw]; exact (h.arcs hS).show (part p (pl ▸ hp) ne).1 (part p (pl ▸ hp) ne).2 (ends p) h31 hl) fun s1 ⟨r1, r2, r3⟩ => ?_
  have hd : (alloc.vec.Vec.deref ({ slice := s1 } : alloc.vec.Vec field.Fp)).val = s1.val := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]; rfl
  rw [lw] at r1 r3
  have num (i : Party G) : H.l.task.number i % 65536 = H.l.task.number i := by
    refine Nat.mod_eq_of_lt ?_
    have := (point_le ht.setup i).2
    unfold Task.number; split_ifs <;> omega
  refine spec_mono (write_p hS.wide _ (n := len) (f := fun k => f k + (padOver H.l.party H.l.task.parties H.own.streams (.opening (.ofNat 32 n)) k).1)
    (by omega) ⟨hd ▸ r1, fun k hk => ?_⟩) fun d e => e.trans (Byte.pack_congr _ _ _ (fun k hk => ?_) fun k hk => by simp [Form.span, span] at hk)
  · have hk' : k < len := by rwa [hd, r1] at hk
    have k21 : k < 2 ^ 21 := by omega
    have a := r3 k hk'
    rw [List.getD_eq_getElem _ _ (by simpa [r1] using hk'), List.getD_eq_getElem _ _ (by simpa [lw] using hk'), List.getElem_map,
      List.getElem_map] at a
    simp only [hd]
    refine ⟨r2 _ (List.getElem_mem _), a.trans ?_⟩
    congr 1
    · exact (hw.2 k (hw.1 ▸ hk')).2
    rw [padOver, if_pos old, Finset.sum_apply, Prod.fst_sum, pl, padOn, if_pos hh, er, Finset.sum_image fun a ha b hb e =>
      LinkPad.injOn_of_order seat _ mono (mem_of_mem_erase ha) (mem_of_mem_erase hb) e]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨ne, hp'⟩ := mem_erase.1 hp
    obtain ⟨pa, ne'⟩ := part p hp' ne
    have o := mono _ hh p hp'
    rw [me] at o
    have mm : placeParty H.l.task x.place.val H.l.party = H.l.party := me
    have inp (a b : Party G) : (H.l.streamId a b (.opening (Fin.ofNat 32 n)) false).input =
        some ("show pad", [MoulinMajority.le 2 (H.l.task.number a), MoulinMajority.le 2 (H.l.task.number b)] ++ [MoulinMajority.le 2 n]) := by
      simp [Link.streamId, StreamId.input, num, Nat.mod_eq_of_lt h31]
    rw [h.keysOf hS pa, f32]
    by_cases c : x.place.val < p
    · rw [if_pos c, if_pos (o.1 c), min_eq_left c.le, max_eq_right c.le, mm, nth, dif_pos k21]
      show _ = ((arcOne H (seat p) H.l.party (seat p) _ false ⟨k, k21⟩ : ℕ) : Fp)
      rw [arcOne_run H _ _ _ (.opening (Fin.ofNat 32 n)) false nofun pa (.inr rfl) ne'.symm _ _ (inp _ _), if_neg ne']; rfl
    · have c' : p < x.place.val := lt_of_le_of_ne (not_lt.1 c) ne
      rw [if_neg c, if_neg (o.not.1 c), min_eq_right c'.le, max_eq_left c'.le, mm, Pi.neg_apply, Prod.fst_neg, nth, dif_pos k21]
      show _ = -((arcOne H (seat p) (seat p) H.l.party _ false ⟨k, k21⟩ : ℕ) : Fp)
      rw [arcOne_run H _ _ _ (.opening (Fin.ofNat 32 n)) false nofun pa (.inl rfl) ne' _ _ (inp _ _), if_pos rfl]; rfl
  · have : k < len := by simpa [Form.span, span] using hk
    simp [cut, this, ofP]

omit X in
theorem first_slot {α β : Type} {p : α → Bool} {a : α} {b : β} : ∀ {A : List α} {c : β},
    (A.zip (List.replicate A.length c)).find? (fun y => p y.1) = some (a, b) → A.find? p = some a
  | [], _, h => by simp at h
  | x :: A, c, h => by
    simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.find?_cons] at h ⊢
    cases e : p x <;> simp only [e] at h ⊢
    · exact first_slot h
    · cases h; rfl
theorem lands_one (hS : Start x₀ H₀) (h : At x₀ H₀ n x H) (h12 : 12 ≤ n) (h17 : n ≤ 17) {f : MoulinMajority.Field G}
    (hf : H₀.l.task.rounds.getD (n - 1) [] = [f]) (hc : codeFields [f] = [f]) (hp : f ≠ .packed 11) {m : Outgoing G (PartyState G)} (h1 : m.spread = false)
    (h2 : m.step = .other) (he : Tagged f = true → m.echo = echo H₀.l.task H₀.l.party)
    (hl : m.lists = true → H₀.l.party ∈ f.senders H₀.l.task ∧ Listed f = true ∧ PackedField f ∧
      cut (Form.span (f.entry H₀.l.task H₀.l.party)) ((m.body H.own).entry H₀.l.party) = (m.body H.own).entry H₀.l.party)
    {fs : alloc.vec.Vec wire.Field} {data : alloc.vec.Vec (alloc.vec.Vec U8)} {d} (hfs : List.Forall₂ (FieldIs H₀.l.task (n - 1) false) fs.val [f])
    (thin : FieldsThin fs) (hd : data.val = [d])
    (e : H₀.l.party ∈ f.senders H₀.l.task → (H.staged .other).entry (m.body H.own) f = pure (bytes d.val)) :
    Check.Lands (partyRole X.K) (·.line) X.toTables (x.exchange fs data) m H x.line fun ld x' r l H' =>
      At x₀ H₀ (n + 1) x' H' ∧ (partyViews G).Keeps 12 H H' ∧ H'.own = H.own ∧ Check.Came H₀.l.task f ld r l := by
  have c := h.count.1
  unfold Check.Lands
  rw [show Check.stepP (partyRole X.K) m = sendOn (partyRole X.K) true m from rfl, sendOn_party, h1, h2]
  refine meets_weaken (send_party hS h h17 (kept := false) (by rw [hf, hc]; exact hfs) (fun c m => ⟨(thin c m).1, (thin c m).2.1.trans (by omega)⟩)
    (by rw [hd, hfs.length_eq]; rfl) (fun i hi g eg mg => ?_) (fun ⟨g, mg, tg⟩ => he (by rw [hf] at mg; exact List.mem_singleton.1 mg ▸ tg))
    fun l => ?_) (fun _ _ a => a) ?_
  · rw [hf, hc] at eg
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ g = f := by cases i <;> simp_all
    simp only [hd, List.getElem_cons_zero, e mg]; exact gives_pure _ _
  · obtain ⟨a, b, c, d⟩ := hl l
    exact ⟨f, by
      have := find_slots_some H₀.l.task H₀.l.party [f] (List.replicate _ []) 0 (by simp) (List.length_replicate ..) (by simp [ListsAt, a, b]) nofun
      rw [hf, firstListed]; erw [first_slot this]; rfl, c, d⟩
  · rintro r x' ⟨_, _⟩ ⟨ld, y, H', rfl, rfl, rfl, a, hF⟩
    obtain ⟨kept, common, private', l, b1, -, b3, -, hL, hcf, -, hcut, w, a₀, c₀, er⟩ := hF.reads hS h
    rw [hf] at b3
    have k := hF.keeps h
    refine ⟨ld, _, rfl, rfl, a, ⟨k.sid, fun _ => k.nu (by omega), fun _ => k.r3 (by omega), fun _ => k.word (by omega), fun _ => rfl,
      fun _ => rfl, fun _ => rfl⟩, ?_, _, kept, common, private', private', _, l, y.x, H'.l, w, a₀, c₀,
      ⟨by rw [b3, hc] at hL; exact hL, by simpa using hp.symm⟩, b1, b3, hcut, hF.frame.t.trans h.frame.t, er, hF.frame.list rfl⟩
    have yn : y.n + 1 = n := by rw [hF.frame.n]; exact c
    simp only [Here.own, tailed, hF.frame.named, hF.frame.dither, hF.frame.received, if_neg (show y.n ≠ 1 by omega)]
    congr 1
    funext b j z
    have : gives H'.l.task b (y.n + 1) = 0 := by
      unfold gives; rw [if_neg (by omega), if_neg (show y.n + 1 ≠ 6 by omega), if_neg (show y.n + 1 ≠ 3 by omega),
        if_neg (show y.n + 1 ∉ Icc 4 10 by simp; omega), ite_self]
    rw [Task.receives, if_neg (by rw [hF.frame.t, h.frame.t]; exact hS.packed.packed)]
    simp only [place, Finset.sum_range_succ _ (y.n + 1), this]
    rw [if_neg (by omega)]

def Checking (x₀ : link.Link) (H₀ H₁ : Here G) (n : ℕ) (x : link.Link) (H : Here G) : Prop :=
  At x₀ H₀ n x H ∧ n ≤ 18 ∧ (partyViews G).Keeps 12 H₁ H ∧ H.own = H₁.own
theorem Checking.next {H₁ : Here G} {x'} (h : Checking x₀ H₀ H₁ n x H) (h17 : n ≤ 17) (a : At x₀ H₀ (n + 1) x' H')
    (k : (partyViews G).Keeps 12 H H') (o : H'.own = H.own) : Checking x₀ H₀ H₁ (n + 1) x' H' :=
  have j := h.2.2.1
  ⟨a, by omega, ⟨k.sid.trans j.sid, fun e => (k.nu e).trans (j.nu e), fun e => (k.r3 e).trans (j.r3 e), fun e => (k.word e).trans (j.word e),
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, o.trans h.2.2.2⟩

theorem check_laws (hS : Start x₀ H₀) (H₁ : Here G) : CheckLaws Moulin_majority_fullPrepRunning (·.line) (partyRole X.K)
    (Checking x₀ H₀ H₁) H₀.l.task H₀.l.party true := by
  have ht := hS.packed
  have fl := rounds_pk ht.packed
  have big := wide_max hS.wide
  have hn0 : H₀.l.task.receivers = ∅ := (Packed.sizes G _ ht).sizes.2.2.2.2.2.2.2.2.2
  have list {n x H fs data} {xf : PartyState G → Vals} {φ} (h : Checking x₀ H₀ H₁ n x H) (h12 : 12 ≤ n) (h17 : n ≤ 17)
      (hf : H₀.l.task.rounds.getD (n - 1) [] = [.list φ]) (hfs : List.Forall₂ (FieldIs H₀.l.task (n - 1) false) fs.val [.list φ])
      (thin : FieldsThin fs) (hc : H₀.l.party ∈ H₀.l.task.dealers → cut φ.span (xf H.own) = xf H.own)
      (hd : ListData true (decide (H₀.l.party ∈ H₀.l.task.dealers)) data φ (xf H.own)) :
      Check.Lands (partyRole X.K) (·.line) X.toTables (x.exchange fs data) (listSent H₀.l.party H₀.l.task.dealers.toFinset ∅ xf) H x.line
        fun ld x' r l H' => Checking x₀ H₀ H₁ (n + 1) x' H' ∧ H'.own = H.own ∧ Check.Came H₀.l.task (.list φ) ld r l := by
    obtain ⟨d, e1, e2⟩ := hd
    refine meets_weaken (lands_one hS h.1 h12 h17 hf rfl nofun rfl rfl nofun (fun l => ?_) hfs thin e1 fun s => ?_) (fun _ _ a => a)
      fun _ _ _ ⟨ld, y, a, b, c, k, o, z⟩ => ⟨ld, y, a, b, h.next h17 c k o, o, z⟩
    · have s : H₀.l.party ∈ H₀.l.task.dealers := by simpa [listSent] using l
      exact ⟨s, rfl, trivial, by simpa [listSent, s, Field.entry] using hc s⟩
    · have s : H₀.l.party ∈ H₀.l.task.dealers := s
      simp only [Here.entry, e2, s, decide_true, if_true, Field.entry, listSent, List.mem_toFinset]
  refine ⟨fun _ x _ _ => ⟨some x, rfl, rfl⟩, fun _ x _ h => ⟨x.quorum, rfl, h.1.frame.t ▸ h.1.link.group⟩, fun _ x _ L h e => ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · have eL : x = L := by
      have e' : (ok (some x) : Aeneas.Std.Result (Option link.Link)) = ok (some L) := e
      simpa using e'
    subst eL
    have hp := h.1.link.place
    rw [h.1.frame.t, h.1.frame.party] at hp
    simp only [partyOfPlace, List.getElem?_eq_some_iff] at hp
    obtain ⟨hlt, he⟩ := hp
    exact ⟨x.quorum.val, rfl, h.1.frame.t ▸ h.1.link.group, by simpa [allParties] using hlt, by simpa [allParties] using he⟩
  · intro x H fs data xf h e thin hc hd
    have hfs := first_coins_is H₀.l.task (12 - 1) false
    rw [e, spec_ok] at hfs
    exact meets_weaken (list h le_rfl (by omega) (by rw [fl]; rfl) hfs thin hc hd) (fun _ _ a => a)
      fun _ _ _ ⟨ld, y, a, b, c, o, z⟩ => ⟨ld, y, a, b, c, o, came_coins1 ht hn0 z⟩
  · intro n x H fs data xf h hn e thin hc hd
    have hfs := coin_is H₀.l.task (n - 1) false
    rw [e, spec_ok] at hfs
    exact meets_weaken (list h (by omega) (by omega) (by rw [fl]; rcases hn with rfl | rfl <;> rfl) hfs thin hc hd)
      (fun _ _ a => a) fun _ _ _ ⟨ld, y, a, b, c, o, z⟩ => ⟨ld, y, a, b, c, o, came_listed ht hn0 z⟩
  · intro n x H count len fs data xf h hn hc hl e thin ⟨d, e1, e2⟩
    have k := (Packed.sizes G _ ht).check.2.2.2
    have hf : H₀.l.task.rounds.getD (n - 1) [] = [.sum H₀.l.task.partyList [(false, len)]] := by
      rw [fl]; rcases hn with rfl | rfl <;> simp at hl <;> rw [hl] <;> rfl
    have hfs := summed_is H₀.l.task (n - 1) false count (by split at hl <;> omega)
    rw [e, spec_ok, hc] at hfs
    refine meets_weaken (lands_one hS h.1 (by omega) (by omega) hf rfl nofun (m := sumSent H₀.l.task H₀.l.party n len xf) rfl rfl nofun nofun
      hfs thin e1 fun _ => by rw [e2]; rfl) (fun _ _ a => a)
      fun _ _ _ ⟨ld, y, a, b, c, k, o, z⟩ => ⟨ld, y, a, b, h.next (by omega) c k o, o, came_summed z⟩
  · intro x H fs data xf h e thin hc ⟨d, e1, e2⟩
    have mem : H₀.l.party ∈ holders H₀.l.task true ↔ H₀.l.party ∈ H₀.l.task.signers := mem_sort _
    have en : (Field.echo "gate" H₀.l.task.partyList (holders H₀.l.task true) [(false, 16), (false, 8)] [(false, 24), (false, 8), (true, 16)]).entry
        H₀.l.task H₀.l.party = [(false, 16), (false, 8)] ++ if H₀.l.party ∈ H₀.l.task.signers then [(false, 24), (false, 8), (true, 16)] else [] := by
      simp only [Field.entry, if_neg ht.packed, mem]
    have hfs := gate_is H₀.l.task (17 - 1) false ht.packed
    rw [e, spec_ok] at hfs
    refine meets_weaken (lands_one hS h.1 (by omega) le_rfl (f := .echo "gate" H₀.l.task.partyList (holders H₀.l.task true) [(false, 16), (false, 8)]
      [(false, 24), (false, 8), (true, 16)]) (by rw [fl]; rfl) rfl nofun
      (m := listSent H₀.l.party H₀.l.task.parties (echo H₀.l.task H₀.l.party) xf) rfl rfl (fun _ => rfl)
      (fun _ => ⟨(mem_sort _).2 hS.party, rfl, trivial, ?_⟩) hfs thin e1 fun _ => ?_) (fun _ _ a => a)
      fun _ _ _ ⟨ld, y, a, b, c, k, o, z⟩ => ⟨ld, y, a, b, h.next le_rfl c k o, came_gated ht hn0 z⟩
    · rw [en]; simp only [listSent, if_pos hS.party]
      split at hc <;> rename_i c <;> simp only [c, if_true, if_false] <;> exact hc
    · simp only [Here.entry, show (H.staged .other).l.task = H₀.l.task from h.1.frame.t, show (H.staged .other).l.party = H₀.l.party from h.1.frame.party,
        en, e2, if_true, listSent, if_pos hS.party]
      rfl
  · intro n x H L w len f h e hw hl
    obtain rfl : x = L := by simpa [Moulin_majority_fullPrepRunning, Moulin_majority_fullPrepRunning.link] using e
    exact pads_law hS h.1 (by have := h.2.1; omega) w hw (by omega)
end Refine.MoulinMajorityFull.PackedRun.Party
