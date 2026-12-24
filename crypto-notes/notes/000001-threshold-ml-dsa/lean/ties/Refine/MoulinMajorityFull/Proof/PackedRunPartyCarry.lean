import Refine.MoulinMajorityFull.Proof.CheckCalls
import Refine.MoulinMajorityFull.Proof.PackedRunPartyReads
import Refine.MoulinMajorityFull.Proof.PackedRunPartySend
open _root_.Rust MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun.Party
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Common
open Classical
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}
variable {x₀ x : link.Link} {H₀ H H' : Here G} {n : ℕ} {y : Landing G} {fs : alloc.vec.Vec wire.Field} {ld : link.received.Received}

omit X in
theorem sent_flags (t : MoulinMajority.Task G) (γ : ℕ → Broadcast G) (i : Party G) (h2 : 2 ≤ n) (h11 : n ≤ 11) : let m := sentAt t γ i n
    m.lists = false ∧ m.spread = false ∧ m.step = .other ∧ (n = 3 ∨ n = 11 → m.echo = echo t i) := by
  interval_cases n <;> first | exact ⟨rfl, rfl, rfl, fun _ => rfl⟩ | exact ⟨rfl, rfl, rfl, by omega⟩
theorem Staged.keeps (h : At x₀ H₀ n x H) (hF : Staged fs H ld y H') : (partyViews G).Keeps n H (tailed H' y) := by
  have c := h.count
  have rep (j) (hj : 1 ≤ j) (ne : n ≠ j) : (tailed H' y).reply j = H.reply j := by
    rw [reply_cons H y.r (tailed H' y) (by show y.r :: H'.past = _; rw [hF.frame.past]) j hj, if_neg (by rw [h.past]; omega)]
  exact ⟨hF.frame.sid (by omega), fun e => hF.sets.nu.trans (if_neg (by omega)), rep 3 (by omega),
    fun e => congrArg (·.word) (rep 7 (by omega) e), fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem Staged.reply (h : At x₀ H₀ n x H) (hF : Staged fs H ld y H') : (tailed H' y).reply n = y.r := by
  have c := h.count
  rw [reply_cons H y.r (tailed H' y) (by show y.r :: H'.past = _; rw [hF.frame.past]) n (by omega), if_pos (by rw [h.past]; omega)]
theorem Staged.reads (hS : Start x₀ H₀) (h : At x₀ H₀ n x H) (hF : Staged fs H ld y H') : ∃ kept common private', ∃ l : Link G,
    l.task = H₀.l.task ∧ l.party = H₀.l.party ∧ l.fields = H₀.l.task.rounds.getD (n - 1) [] ∧ l.received y.x = H'.l.received y.x ∧
    LandedAt ld H₀.l.task (n - 1) kept (codeFields l.fields) common private' ∧ CommonFitsAt H₀.l.task (codeFields l.fields) common ∧
    (allParties H₀.l.task)[ld.place.val]? = some H₀.l.party ∧ cutAt H'.bare l common private' = some y.x ∧
    ∃ w a c, y.r = H'.l.common y.x w a c := by
  obtain ⟨kept, common, private', a, b, -, c, d⟩ := hF.out
  have et := hF.frame.t.trans h.frame.t; have es := hF.frame.party.trans h.frame.party
  have en : y.n = n - 1 := by have := h.count.1; rw [hF.frame.n]; omega
  rw [et] at a b c; rw [es] at c
  exact ⟨kept, common, private', { H'.l with n := y.n }, et, es, hF.fields.trans (h.fields hS), rfl, by rw [← en]; exact a, b, c, d, hF.frame.common⟩
theorem Staged.given (hS : Start x₀ H₀) (h : At x₀ H₀ n x H) (hF : Staged fs H ld y H') (h11 : n ≤ 11) (a : Usize) (ha : a.val = giveAt n) :
    ∃ u, ld.private a = ok u ∧ (cutBy [Field.pieceAt H₀.l.task H₀.l.party (.packed n)] (bytes u.val)).isSome ∧
      (tailed H' y).received = H₀.l.task.receives (n - 1) H.received fun b _ => placed H₀.l.task H₀.l.party n (bytes u.val) b := by
  obtain ⟨kept, common, private', l, e1, e2, e3, e4, hL, -, hp, hc, -⟩ := hF.reads hS h
  have c := h.count
  obtain ⟨pre, post, ef, hpre, ec, lp⟩ : ∃ pre post, l.fields = pre ++ .packed n :: post ∧ (∀ f ∈ pre, f.sources l.task l.party = []) ∧
      (codeFields l.fields).take (giveAt n + 1) = pre ++ [.packed n] ∧ pre.length = giveAt n := by
    rw [e3, rounds_pk hS.packed.packed]
    obtain ⟨c1, c2⟩ := c
    interval_cases n <;> first
      | exact ⟨[], _, rfl, by simp, rfl, rfl⟩
      | exact ⟨[_], _, rfl, by simp [Field.sources, Field.targets], rfl, rfl⟩
  obtain ⟨p1, p2, p3⟩ := cut_packed hc (e1 ▸ hS.packed.packed) ef hpre
  rw [e1, e2] at p1 p2 p3 hpre
  have nil : formsOf (privateForms H₀.l.task H₀.l.party) pre = [] :=
    List.flatMap_eq_nil_iff.2 fun f m => by rw [privateForms, hpre f m]; rfl
  have lt : a.val < (codeFields l.fields).length := by have := congrArg List.length ec; simp at this; omega
  have e5 : (codeFields l.fields).take a.val = pre := by
    have := congrArg (List.take a.val) ec
    rwa [List.take_take, min_eq_left (by omega), List.take_left' (by omega)] at this
  have e6 : (codeFields l.fields)[a.val]? = some (.packed n) := by
    have := congrArg (·[a.val]?) ec
    simp only [List.getElem?_take, if_pos (show a.val < giveAt n + 1 by omega)] at this
    rw [this, List.getElem?_append_right (by omega)]; simp [lp, ha]
  obtain ⟨u, eu, hu⟩ := spec_imp_exists (private_upto hL hp a lt (by
    rw [ha, ec, formsOf, List.flatMap_append, show pre.flatMap _ = [] from nil]; exact p1))
  rw [bytesOf, e5, nil, fieldForms, e6] at hu
  refine ⟨u, eu, by rw [hu]; exact p2, ?_⟩
  have en : y.n = n - 1 := by rw [hF.frame.n]; omega
  show H'.l.task.receives y.n H'.received (H'.l.received y.x) = _
  rw [← e4, p3, hu, en, hF.frame.received, hF.frame.t, h.frame.t]; rfl
omit X in
theorem held_nil {t : MoulinMajority.Task G} {m kept F c p} (hL : LandedAt ld t m kept F c p) (he : ∀ e ∈ ld.held.val, e.val = []) (a : Usize)
    (ha : a.val < F.length) : ∃ u, link.received.Received.impl.held ld a = ok u ∧ u.val = [] := by
  obtain ⟨u, e, hu⟩ := spec_imp_exists (landed_held_spec ld a (ha.trans_le hL.held))
  exact ⟨u, e, hu.trans (he _ (List.getElem_mem _))⟩
omit X in
theorem plain_of {t : MoulinMajority.Task G} {m kept F c p} (hL : LandedAt ld t m kept (codeFields F) c p) (hc : CommonFitsAt t (codeFields F) c)
    (e : codeFields F = F) (np : Field.packed 11 ∉ F) : LandedIs ld t m kept F c p ∧ CommonFits t F c := by
  rw [e] at hL hc
  exact ⟨⟨hL, np⟩, by rw [CommonFits, formsOf, ← flatMap_commonAt np]; exact hc⟩
omit X in
theorem word_at {t : MoulinMajority.Task G} {l : Link G} {m kept c p b} {z : Cut G} (e1 : l.task = t) (hL : LandedAt ld t m kept (codeFields l.fields) c p)
    (hc : CommonFitsAt t (codeFields l.fields) c) (hz : cutAt b l c p = some z) (e : codeFields l.fields = l.fields)
    (np : Field.packed 11 ∉ l.fields) (i : Usize) (hi : i.val < l.fields.length)
    (h0 : ∀ i' (h : i' < l.fields.length), i' < i.val → ∀ k, l.fields[i'] ≠ .word k) (hw : l.fields[i.val] = .word 64) :
    ∃ u, ld.common i = ok u ∧ bytes u.val = z.word ∧ u.val.length = 64 := by
  obtain ⟨hI, hc'⟩ := plain_of hL hc e np
  obtain ⟨u, eu, hu⟩ := spec_imp_exists (landed_common_spec hI hc' i hi)
  have := cut_find hz (p := fun | .word n => some n | _ => none) i.val hi (v := 64) (z := ([], 64))
    (fun i' h l' => by have := h0 i' h l'; split; exacts [absurd ‹_› (this _), rfl]) (by rw [hw]) (by rw [hw]; rfl)
  refine ⟨u, eu, by rw [hu, Cut.word]; erw [this]; rw [e1]; rfl, ?_⟩
  have a := formsSize_take_succ (·.common t) l.fields i.val hi
  have b := formsSize_take_le (·.common t) l.fields (i.val + 1)
  rw [hc'] at b
  rw [← bytes_length, hu, bytesOf, fieldForms_eq _ _ _ hi, List.length_take, List.length_drop]
  rw [hw] at a ⊢
  have : formsSize ((Field.word 64 : MoulinMajority.Field G).common t) = 64 := rfl
  omega

theorem Staged.lands (hS : Start x₀ H₀) (h : At x₀ H₀ n x H) (hF : Staged fs H ld y H') (h3 : 3 ≤ n) (h11 : n ≤ 11) :
    LandsAt true H₀.l.task H₀.l.party (partyViews G) n ld y.r H.own (tailed H' y).own (tailed H' y) := by
  have ht := hS.packed
  obtain ⟨kept, common, private', l, e1, e2, e3, -, hL, hcf, -, hc, w, a₀, c₀, er⟩ := hF.reads hS h
  have c := h.count
  have et := hF.frame.t.trans h.frame.t
  have pk : (codeFields l.fields)[giveAt n]? = some (.packed n) := by
    rw [e3, rounds_pk ht.packed]; clear * - h3 h11; interval_cases n <;> rfl
  have lt (a : Usize) (ha : a.val = giveAt n) : a.val < (codeFields l.fields).length := ha ▸ (List.getElem?_eq_some_iff.1 pk).1
  refine ⟨fun _ a ha => ?_, nofun, fun a ha => ?_, fun a ha => ?_, ?_, ?_⟩
  · obtain ⟨u, e, f, g⟩ := hF.given hS h h11 a ha
    refine ⟨u, e, f, ?_⟩
    simp only [Here.own, g]
    simp only [tailed, hF.frame.named, hF.frame.dither, if_neg (show y.n ≠ 1 by rw [hF.frame.n]; omega)]
  · split
    · next e =>
      subst e
      obtain rfl : a = 0#usize := UScalar.eq_of_val_eq ha
      rw [rounds_pk ht.packed] at e3
      replace e3 : l.fields = [.packed 11, .clear (H₀.l.task.slots * openedIn H₀.l.task 11), .echo "held" H₀.l.task.partyList (holders H₀.l.task true)] := e3
      have ec : codeFields l.fields = [.packed 11, .echo "held" H₀.l.task.partyList (holders H₀.l.task true)] := by rw [e3]; rfl
      have one : commonAt H₀.l.task (.packed 11) = [([(false, H₀.l.task.slots * openedIn H₀.l.task 11)], 0)] := if_pos rfl
      refine spec_mono (landed_values_p_at hL hcf _ (lt _ rfl) (m := H₀.l.task.slots * openedIn H₀.l.task 11) (by rw [ec]; exact one)) fun r hr => ?_
      have := cut_find hc (p := fun | .image n => some (true, n) | .clear n => some (false, n) | _ => none) 1 (by rw [e3]; simp)
        (v := (false, H₀.l.task.slots * openedIn H₀.l.task 11)) (z := _) (fun i' _ _ => by interval_cases i'; simp only [e3]; rfl)
        (by simp only [e3]; rfl) (by simp only [e3]; rfl)
      rw [er]
      simp only [Link.common]
      erw [this]
      refine (Check.holdsP_tab.1 hr).congr fun j _ => ?_
      have f0 : fieldForms (commonAt H₀.l.task) [.packed 11, .echo "held" H₀.l.task.partyList (holders H₀.l.task true)] (0#usize : Usize).val = _ := one
      rw [ec, e3, e1, bytesOf, f0]; rfl
    · next e =>
      unfold link.received.Received.values
      refine spec_bind (landed_common_at hL hcf a (lt a ha)) fun s hs => ?_
      have : s.val.length = 0 := by
        rw [← bytes_length, hs, bytesOf, fieldForms, ha, pk]
        simp [commonAt, e, Field.common, formsSize]
      exact spec_mono (read_any hS.wide s (by omega)) fun r hr => (hr 0 (by rw [this]; rfl)).congr nofun
  · obtain ⟨u, e, hu⟩ := held_nil hL hF.held a (lt a ha)
    exact ⟨u, e, fun _ => hu, by rw [hu]; simp, nofun⟩
  · rintro rfl
    rw [rounds_pk ht.packed] at e3
    obtain ⟨b1, b2, b3⟩ := hF.sets.audit (by omega) (h.link.showing rfl).1
    obtain ⟨dr, edr, word, -⟩ := word_at e1 hL hcf hc (by rw [e3]; rfl) (by rw [e3]; simp) 3#usize (by rw [e3]; simp)
      (fun i' _ hi => by have : i' < 3 := hi; interval_cases i' <;> simp only [e3] <;> nofun) (by simp only [e3]; rfl)
    obtain ⟨u, e, hu⟩ := held_nil hL hF.held 2#usize (by rw [e3]; simp [codeFields])
    rw [h.frame.t] at b2 b3
    exact ⟨(hF.reply h).symm, ⟨dr, edr, by rw [word]; exact served_packed ht b1, by rw [word]; exact b2, by rw [word]; exact b3⟩,
      u, e, by rw [hu]; rfl⟩
  · rintro rfl
    rw [rounds_pk ht.packed] at e3
    obtain ⟨hI, hc'⟩ := plain_of hL hcf (by rw [e3]; rfl) (by rw [e3]; simp)
    refine ⟨congrArg (·.word) (hF.reply h).symm, ?_, ?_⟩
    · refine spec_mono (landed_values_p_spec hI hc' _ (by rw [e3]; simp) (m := 256 * H₀.l.task.attempts) (by rw [e3]; rfl)) fun r hr => ?_
      have := cut_find hc (p := fun | .sum _ f => some f | _ => none) 0 (by rw [e3]; simp)
        (v := [(false, 256 * H₀.l.task.attempts)]) (z := _) (fun _ _ hi => by omega) (by simp only [e3]; rfl) (by simp only [e3]; rfl)
      rw [er]
      simp only [Link.common]
      erw [this]
      refine (Check.holdsP_tab.1 hr).congr fun j _ => ?_
      rw [e3, e1]; rfl
    · refine spec_mono (landed_values_q_spec hI hc' _ (by rw [e3]; simp) (m := 1536 * H₀.l.task.attempts) (by rw [e3]; rfl)) fun r hr => ?_
      have := cut_find hc (p := fun | .image n => some (true, n) | .clear n => some (false, n) | _ => none) 2 (by rw [e3]; simp)
        (v := (true, 1536 * H₀.l.task.attempts)) (z := _) (fun i' _ hi => by interval_cases i' <;> simp only [e3] <;> rfl)
        (by simp only [e3]; rfl) (by simp only [e3]; rfl)
      rw [er]
      simp only [Link.common]
      erw [this]
      refine (Check.holdsQ_tab.1 hr).congr fun j _ => ?_
      rw [e3, e1]; rfl

theorem entry_yields (hS : Start x₀ H₀) (h : At x₀ H₀ n x H) (h3 : 3 ≤ n) (h11 : n ≤ 11) (b : Message G) {f : MoulinMajority.Field G}
    (mf : f ∈ codeFields (H₀.l.task.rounds.getD (n - 1) [])) (hs : H₀.l.party ∈ f.senders H₀.l.task) :
    Yields X.toTables ((H.staged .other).entry b f) (entryAt true H₀.l.task H₀.l.party 0 (partyViews G) H b f) := by
  have c := h.count.1
  have pk (m) (hm : m ≠ 2) : Yields X.toTables ((H.staged .other).entry b (.packed m)) (MoulinMajority.pack [(false, openedIn H₀.l.task m)] b.covered) := by
    have : packing (H.staged .other).l.task (H.staged .other).l.party m b = [((false, openedIn H₀.l.task m), b.covered)] := by
      rw [packing, if_pos hm, show (H.staged .other).l.task = H₀.l.task from h.frame.t]
    simp only [Here.entry, this, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact gives_pure _ _
  have ec (w A B) : Yields X.toTables ((H.staged .other).entry b (.echo w A B)) [] := by
    simp only [Here.entry, Field.entry, ite_self, List.append_nil, MoulinMajority.pack]; exact gives_pure _ _
  unfold entryAt
  rw [if_pos rfl, if_pos hs]
  have mf := (codeFields_sub _).subset mf
  rw [rounds_pk hS.packed.packed] at mf
  interval_cases n <;> simp only [Nat.add_one_sub_one, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at mf
  · rcases mf with rfl | rfl | rfl | rfl
    exacts [pk _ (by omega), ec _ _ _, gives_pure _ _, absurd hs List.not_mem_nil]
  · rcases mf with rfl | rfl | rfl
    · exact pk _ (by omega)
    · simp only [Here.entry, show (H.staged .other).l.n = 3 by show H.l.n = 3; omega]; exact gives_pure _ _
    · exact gives_pure _ _
  · subst mf; exact pk _ (by omega)
  · subst mf; exact pk _ (by omega)
  · rcases mf with rfl | rfl | rfl
    exacts [gives_pure _ _, pk _ (by omega), absurd hs List.not_mem_nil]
  · subst mf; exact pk _ (by omega)
  · subst mf; exact pk _ (by omega)
  · subst mf; exact pk _ (by omega)
  · rcases mf with rfl | rfl | rfl
    exacts [pk _ (by omega), absurd hs List.not_mem_nil, ec _ _ _]

theorem carry_law (hS : Start x₀ H₀) (h : At x₀ H₀ n x H) (h3 : 3 ≤ n) (h11 : n ≤ 11) (γ : ℕ → Broadcast G) {g shows}
    {dt : alloc.vec.Vec (alloc.vec.Vec U8)} (hf : FieldsAre H₀.l.task n g shows fs.val)
    (hd : owned dt.val = (codeFields (H₀.l.task.rounds.getD (n - 1) [])).map
      (entryAt true H₀.l.task H₀.l.party 0 (partyViews G) H ((sentAt H₀.l.task γ H₀.l.party n).body H.own))) (w : Bool) :
    Meets X.toTables (·.line) endKind (x.exchange fs dt) ((sendOn (partyRole X.K) w (sentAt H₀.l.task γ H₀.l.party n)).run H) x.line
      fun r x' v => ∃ ld y, r = .Ok ld ∧ v.1 = .done y ∧ At x₀ H₀ (n + 1) x' v.2 ∧ (partyViews G).Keeps n H v.2 ∧
        LandsAt true H₀.l.task H₀.l.party (partyViews G) n ld y.1 H.own v.2.own v.2 := by
  obtain ⟨f1, f2, f3, f4⟩ := sent_flags H₀.l.task γ H₀.l.party (n := n) (by omega) h11
  have len : dt.val.length = fs.val.length := by
    have := congrArg List.length hd; rw [owned, List.length_map, List.length_map] at this; rw [this, hf.game.length_eq]
  rw [sendOn_party, f1, f2, f3]
  refine meets_weaken (send_party hS h (by omega) hf.game (fun c m => ⟨(hf.thin c m).1.trans (by omega), (hf.thin c m).2.1.trans (by omega)⟩) len
    (fun i hi f e m => ?_) (fun ⟨f, m, tg⟩ => f4 ?_) nofun) (fun _ _ a => a) ?_
  · have := congrArg (·[i]?) hd
    simp only [owned, List.getElem?_map, e, List.getElem?_eq_getElem (len ▸ hi), Option.map_some, Option.some.injEq] at this
    rw [this]; exact entry_yields hS h h3 h11 _ (List.mem_of_getElem? e) m
  · rw [rounds_pk hS.packed.packed] at m
    interval_cases n <;> first | omega | (simp at m; rcases m with rfl | rfl | rfl <;> cases tg)
  · rintro r x' ⟨_, _⟩ ⟨ld, y, H', rfl, rfl, rfl, a, b⟩
    exact ⟨ld, _, rfl, rfl, a, b.keeps h, b.lands hS h h3 h11⟩
end Refine.MoulinMajorityFull.PackedRun.Party
