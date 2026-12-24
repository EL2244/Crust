import Refine.MoulinMajorityFull.Proof.CoordinatorRoundForms
import Refine.MoulinMajorityFull.Proof.ReplayNext
open MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Again
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.ByteBlame.Road (Batch Fitted gots Same nonceAt differs)
variable {G : Setup} {X : Tables} {K : Kem} {t : MoulinMajority.Task G} {h : ByteBlame.RoundLog G} {i j : Party G} {parts : List Bytes}
  {n : ℕ} {l : Link G} {p : PreCommit G (PrepResult G)} {log : List Point} {I : Inquiry G}

def passed (X : Tables) (t : MoulinMajority.Task G) (h : ByteBlame.RoundLog G) (I : Inquiry G) (j : Party G) : ℕ :=
  (List.range' 1 (h.length - 1)).findIdx fun q => decide (¬ Meets X t h I j q)
theorem passed_spec (j : Party G) : (∀ q, 1 ≤ q → q ≤ passed X t h I j → Meets X t h I j q) ∧
    (passed X t h I j + 1 < h.length → ¬ Meets X t h I j (passed X t h I j + 1)) := by
  have le : passed X t h I j ≤ h.length - 1 := List.findIdx_le_length.trans (List.length_range' ..).le
  refine ⟨fun q a b => ?_, fun a => ?_⟩
  · have := List.not_of_lt_findIdx (i := q - 1) (show q - 1 < passed X t h I j by omega)
    simpa [show 1 + (q - 1) = q by omega] using this
  · have := List.findIdx_getElem (w := show passed X t h I j < (List.range' 1 (h.length - 1)).length by simp; omega)
    simpa [passed, add_comm] using this
variable (R : Replays X log t i parts h l p I)
include R
theorem differs_eq (hj : j ∈ t.parties) : differs t h (fun a => if a ∈ t.parties then I.own X t h a else ⟨0, 0, 0⟩) j = passed X t h I j := by
  have fly (n e) (u : h[n]? = some e) : ∃ s k, (t.plan.party t j).after (gots (h.take n)) = .send s k := by
    obtain ⟨-, -, -, s, k, fl⟩ := R.chron.each R.batch u
    have := (List.getElem?_eq_some_iff.1 u).1; have := R.most
    obtain ⟨s, k, fl, -⟩ := sends_round R.ok R.batch (Road.gots_eq ▸ fl) (by rw [List.length_map, List.length_take]; omega) j
    exact ⟨s, k, Road.gots_eq ▸ fl⟩
  have co (L : List Prop) : (L >>= fun a => pure (decide a) : List Bool) = L.map fun a => decide a := List.flatMap_pure_eq_map ..
  obtain ⟨h₀, y, rfl⟩ := (List.eq_nil_or_concat' h).resolve_left (by rintro rfl; cases R.three)
  obtain ⟨s₀, k₀, f₀⟩ := fly h₀.length y List.getElem?_concat_length
  rw [List.take_left' rfl] at f₀
  have e : gots h₀ = (h₀.map (·.2.2.2)).map fun r => (r, r.list) := by simp [gots]
  have len := PartySteps.length_sent_of_fly f₀
  rw [Road.differs_old hj, differs, List.map_append, List.map_singleton, replayed_eq (e ▸ f₀), ← e, passed]
  erw [co, ← List.findIdx_map _ (fun q => decide (¬ Meets X t (h₀ ++ [y]) I j q)) id]
  refine congrArg _ (List.ext_getElem (by simp [len, Road.gots_length]) fun q a b => ?_)
  have lt : q + 1 < (h₀ ++ [y]).length := by simp at b ⊢; omega
  obtain ⟨s, k, fl⟩ := fly _ _ (List.getElem?_eq_getElem lt)
  have s1 : ((t.plan.party t j).sent (gots h₀))[q + 1]? = some s := PartySteps.sent_get.2 ⟨by simp [Road.gots_length] at lt ⊢; omega, k, by
    rwa [List.take_append_of_le_length (by simp at lt; omega), gots, List.map_take] at fl⟩
  simp only [List.getElem_map, List.getElem_tail, List.getElem_zipWith, List.getElem_range', (List.getElem?_eq_some_iff.1 s1).2, one_mul,
    add_comm 1 q, decide_eq_decide]
  refine not_congr ⟨fun v e' u' s' k' fl' => ?_, fun v => v _ (List.getElem?_eq_getElem lt) s k fl⟩
  cases (List.getElem?_eq_getElem lt).symm.trans u'; cases fl.symm.trans fl'; exact v
theorem lead_follow (hj : j ∈ t.parties) : ∀ cnt n log', log <:+ log' → n ≠ 0 → n ≤ passed X t h I j → n + 1 + cnt ≤ h.length →
    Lead X log' (I.follow t K j cnt (n + 2) (tapeOf h j n) (if n = 1 then ownAt h j 1 else [])) fun _ r =>
      r = if passed X t h I j < n + cnt then some (passed X t h I j + 2) else none
  | 0, n, _, _, _, a, _ => lead_pure (if_neg (by omega)).symm
  | cnt + 1, n, log', hl, z, a, b => by
    obtain ⟨e, u⟩ : ∃ g, h[n + 1]? = some g := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨s1, s2⟩ := passed_spec (X := X) (t := t) (h := h) (I := I) j
    unfold Inquiry.follow
    refine (lead_next R hj (private_at R hj (by omega)) u (fun q x y => s1 q x (by omega)) hl).bind ?_
    rintro l₁ _ h₁ rfl
    by_cases m : Meets X t h I j (n + 1)
    · rw [if_pos m]
      have : n + 1 ≤ passed X t h I j := by_contra fun v => s2 (by omega) (by rwa [show passed X t h I j = n by omega])
      have := lead_follow hj cnt (n + 1) l₁ (hl.trans h₁) (by omega) this (by omega)
      rw [if_neg (by omega)] at this
      exact this.mono fun _ r _ v => by rw [v, show n + 1 + cnt = n + (cnt + 1) by omega]
    · rw [if_neg m]
      have : passed X t h I j = n := by_contra fun v => m (s1 _ (by omega) (by omega))
      exact lead_pure (by rw [this, if_pos (by omega)])
abbrev dealing (I : Inquiry G) : Board G := { fields := I.log.deal, n := 1, word := [], last := false, logged := true }
theorem deal_on {e} (u : h[1]? = some e) : (dealing I).On e.1 ∧
    (e.1.fields = [.deal false, .deal true, .octets t.partyList, .word 64] ∨ e.1.fields = [.packed 2, .octets t.partyList, .word 64]) := by
  obtain ⟨-, A, -⟩ := R.chron.each R.batch u
  have n : e.1.n = 1 := by rw [A.n, List.length_take]; have := R.three; omega
  have f : e.1.fields = t.rounds.getD 1 [] := by rw [fields_of A.attempts, A.t, n]
  refine ⟨⟨R.records.deal.trans f.symm, fun j f _ => by simp only [sentForm, bareLink, n]⟩, ?_⟩
  rw [f]
  obtain ⟨S, key, K, rfl⟩ | ⟨S, key, K, k, w, rfl⟩ := kinds R.batch
  exacts [.inl rfl, .inr rfl]
theorem lead_dealt {e} (u : h[1]? = some e) : ∀ (L : List (Party G)) F differ tapes log', log <:+ log' → L.Nodup → (∀ j ∈ L, j ∈ t.parties) →
    F.b = dealing I → (∀ j ∈ L, F.taken j = false) → Lead X log' (I.dealt t K L (F, differ, tapes)) fun _ r => ∃ F' tapes',
      r = some (F', differ ++ L.filter (passed X t h I · = 0), tapes') ∧ F'.b = dealing I ∧
      ∀ j, (j ∈ L → tapes' j = tapeOf h j 1 ∧ (passed X t h I j ≠ 0 → F'.got j = some (e.2.1 j))) ∧ (j ∉ L → tapes' j = tapes j ∧ F'.got j = F.got j)
  | [], F, differ, tapes, _, _, _, _, b, _ => lead_pure ⟨F, tapes, by simp, b, by simp⟩
  | j :: L, F, differ, tapes, log', hl, nd, old, b, tk => by
    obtain ⟨s1, s2⟩ := passed_spec (X := X) (t := t) (h := h) (I := I) j
    obtain ⟨nj, nd⟩ := List.nodup_cons.1 nd
    have hj := old j (by simp); have three := R.three
    unfold Inquiry.dealt
    refine (lead_next (n := 0) R hj (private_at (n := 0) R hj (by omega)) u (fun q x y => by omega) hl).bind ?_
    rintro l₁ _ h₁ rfl
    have up {β : Type} {f : Party G → β} {v a} (ha : a ∈ L) : Function.update f j v a = f a := Function.update_of_ne (by rintro rfl; exact nj ha) ..
    split_ifs with m
    · have ne : passed X t h I j ≠ 0 := fun z => s2 (by omega) (by rwa [z])
      obtain ⟨Fw, A, -⟩ := R.chron.each R.batch u
      obtain ⟨on, fs⟩ := deal_on R u
      have fm := Fw.fitted.formed (A.t ▸ hj : j ∈ e.1.task.parties)
      have fl : untagged (e.2.1 j) = Road.flat (e.2.1 j) := by
        rw [Road.flat, List.flatMap_def, List.flatten_flatten, List.map_map, ← List.flatMap_def]
        refine List.flatMap_congr fun x hx => ?_
        have : x.1 ∈ e.1.fields := fm.1 ▸ List.mem_map_of_mem hx
        obtain ⟨f, x⟩ := x
        rcases fs with fs | fs <;> simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at this
        · rcases this with rfl | rfl | rfl | rfl <;> rfl
        · rcases this with rfl | rfl | rfl <;> rfl
      have pa : F.b.parts t j (untagged (e.2.1 j)) = some (e.2.1 j) := by
        rw [b, ← A.t, Board.On.parts on, fl, Road.parts_of_formed fm]
      simp only [Round.take, tk j (by simp), Bool.false_eq_true, if_false, pa, Option.map_some]
      refine (lead_dealt u L _ _ _ l₁ (hl.trans h₁) nd (fun a c => old a (by simp [c])) (by exact b) fun a c => by exact (up c).trans (tk a (by simp [c]))).mono ?_
      rintro _ _ - ⟨F', tapes', rfl, b', v⟩
      refine ⟨F', tapes', by simp [ne], b', fun a => ⟨fun c => ?_, fun c => ?_⟩⟩
      · rcases List.mem_cons.1 c with rfl | c
        · simpa [ne] using (v a).2 nj
        · exact (v a).1 c
      · simp only [List.mem_cons, not_or] at c
        simpa [Function.update_of_ne c.1] using (v a).2 c.2
    · have z : passed X t h I j = 0 := by_contra fun v => m (s1 _ (by omega) (by omega))
      refine (lead_dealt u L _ _ _ l₁ (hl.trans h₁) nd (fun a c => old a (by simp [c])) b fun a c => tk a (by simp [c])).mono ?_
      rintro _ _ - ⟨F', tapes', rfl, b', v⟩
      refine ⟨F', tapes', by simp [z], b', fun a => ⟨fun c => ?_, fun c => ?_⟩⟩
      · rcases List.mem_cons.1 c with rfl | c
        · exact ⟨by simpa using ((v a).2 nj).1, fun c => (c z).elim⟩
        · exact (v a).1 c
      · simp only [List.mem_cons, not_or] at c
        simpa [Function.update_of_ne c.1] using (v a).2 c.2
theorem own_dealt {e} (u : h[1]? = some e) {F : Round G} (b : F.b = dealing I) (m : ∀ j ∈ t.parties, F.got j = some (e.2.1 j)) (j : Party G) :
    F.b.own t F.m j (· matches .deal _ | .packed _) = ownAt h j 1 := by
  obtain ⟨Fw, A, -⟩ := R.chron.each R.batch u
  obtain ⟨on, fs⟩ := deal_on R u
  obtain ⟨w, g, w1, w2, w3⟩ := Fw.word
  rw [ownAt, u, Option.elim_some, bareAt_eq (A.t ▸ R.batch) Fw.fitted w1 w2, w3 (by rw [A.n, List.length_take]; have := R.three; omega), b, A.t]
  have pc (a) (c : a ∈ t.parties) : F.m a = e.2.1 a := by simp only [Round.m, m a c, Option.getD_some]
  rcases fs with fs | fs
  · have (d : Bool) (n) : (((Field.deal d).sources t j).flatMap fun a => (pieceAt F.m a n).getD (((Field.deal d).targets t a).idxOf j) []) =
        ((Field.deal d).sources t j).flatMap fun a => (pieceAt e.2.1 a n).getD (((Field.deal d).targets t a).idxOf j) [] :=
      List.flatMap_congr fun a c => by
        simp only [pieceAt, pc a (Linking.Keep.mem_olds.1 (Linking.Keep.dealers_sub (List.mem_filter.1 c).1))]
    simp only [Board.own, bareOwn, fs, show I.log.deal = _ from on.fields.trans fs, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons,
      List.flatMap_nil, if_true, this]
    simp [Field.sources, Field.targets, A.t, pieceAt]
    congr 2 <;> funext a <;> simp [Road.pieceAt, Road.atN, Field.targets, A.t]
  · have gv (d) : outputs t (fun i => ((F.m i).body t i).deal d j) = outputs t fun i => ((e.2.1 i).body t i).deal d j := by
      funext x; exact sum_congr rfl fun a c => by dsimp only; rw [pc a c]
    simp only [Board.own, Board.gives, bareOwn, fs, show I.log.deal = _ from on.fields.trans fs, List.zipIdx_cons, List.zipIdx_nil,
      List.flatMap_cons, List.flatMap_nil, if_true, gv]
    simp [Field.sources, Field.targets, Road.pieceAt, A.t]
omit R in
theorem first_length (y : ℕ × List (Party G)) (j o) : (Inquiry.first y j o).2.length ≤ y.2.length + 1 := by
  cases o <;> simp only [Inquiry.first] <;> (try split_ifs) <;> simp
theorem lead_replay {log'} (hl : log <:+ log') : Lead X log' (I.replay t K) fun _ r =>
    (∀ j, j ∈ r ↔ j ∈ t.parties ∧ passed X t h I j + 1 < h.length ∧ ∀ a ∈ t.parties, passed X t h I j ≤ passed X t h I a) ∧ r.length ≤ t.partyList.length := by
  have three := R.three
  obtain ⟨e, u⟩ : ∃ g, h[1]? = some g := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have starts : ∀ (L : List (Party G)) l, (∀ j ∈ L, j ∈ t.parties) → Lead X l (forIn L PUnit.unit fun i _ => do
      if (← onTape (I.steps t K i) []).2.out = none then (failure : Mo PUnit) >>= fun _ => pure (ForInStep.yield PUnit.unit)
      else pure PUnit.unit >>= fun _ => pure (ForInStep.yield PUnit.unit)) fun _ _ => True := fun L => by
    induction L with
    | nil => exact fun _ _ => lead_pure trivial
    | cons j L ih =>
      intro l o
      rw [List.forIn_cons]
      refine ((lead_start R (o j (by simp))).bind (Q := fun _ y => y = .yield ⟨⟩) fun _ y _ v => ?_).bind ?_
      · rw [if_neg v]; exact lead_pure rfl
      · rintro l _ _ rfl; exact ih l fun a c => o a (by simp [c])
  have mo {j : Party G} : j ∈ t.partyList ↔ j ∈ t.parties := Linking.Keep.mem_olds
  unfold Inquiry.replay
  refine (starts t.partyList log' fun _ => mo.1).bind fun l₁ _ h₁ _ => ?_
  refine (lead_dealt R u t.partyList _ [] _ l₁ (hl.trans h₁) (sort_nodup ..) (fun _ => mo.1) rfl fun _ _ => rfl).bind ?_
  rintro l₂ _ h₂ ⟨F, tapes, rfl, b, v⟩
  dsimp only
  split_ifs with c
  · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ c
    simp only [List.nil_append, List.mem_filter, decide_eq_true_eq, mo] at ha
    refine lead_pure ⟨fun j => ?_, List.length_filter_le ..⟩
    simp only [List.nil_append, List.mem_filter, decide_eq_true_eq, mo]
    exact and_congr_right fun _ => ⟨fun z => by simp [z]; omega, fun z => by have := z.2 a ha.1; omega⟩
  have pos (j) (hj : j ∈ t.parties) : passed X t h I j ≠ 0 := fun z => c (List.ne_nil_of_mem (a := j) (by simp [mo, hj, z]))
  have fold : ∀ (L P : List (Party G)) y l, log <:+ l → (∀ j ∈ L, j ∈ t.parties) → y.2.length ≤ P.length → 2 ≤ y.1 ∧ y.1 ≤ h.length ∧ (∀ a ∈ P, y.1 ≤ passed X t h I a + 2) ∧
      (y.1 = h.length ∨ ∃ a ∈ P, passed X t h I a + 2 = y.1) ∧ (∀ a, a ∈ y.2 ↔ a ∈ P ∧ passed X t h I a + 2 = y.1) →
      Lead X l (L.foldlM (fun y i => Inquiry.first y i <$> I.follow t K i (y.1 - 2) 3 (tapes i) (F.b.own t F.m i (· matches .deal _ | .packed _))) y)
        fun _ y => y.2.length ≤ (P ++ L).length ∧ y.1 ≤ h.length ∧ (∀ a ∈ P ++ L, y.1 ≤ passed X t h I a + 2) ∧ (y.1 = h.length ∨ ∃ a ∈ P ++ L, passed X t h I a + 2 = y.1) ∧
          ∀ a, a ∈ y.2 ↔ a ∈ P ++ L ∧ passed X t h I a + 2 = y.1 := fun L => by
    induction L with
    | nil => exact fun P y l _ _ w₀ w => lead_pure ⟨by simpa using w₀, by simpa using w.2⟩
    | cons j L ih =>
      rintro P ⟨n, y⟩ l hl' o w₀ ⟨w1, w2, w3, w4, w5⟩
      have hj := o j (by simp); have := pos j hj
      rw [List.foldlM_cons, ((v j).1 (mo.2 hj)).1, own_dealt R u b (fun a c => ((v a).1 (mo.2 c)).2 (pos a c)), List.append_cons]
      dsimp only at *
      refine (Lead.map (Q := fun _ r => r = Inquiry.first (n, y) j (if passed X t h I j < 1 + (n - 2) then some (passed X t h I j + 2) else none))
        ((lead_follow R hj (n - 2) 1 l hl' one_ne_zero (by omega) (by omega)).mono fun _ _ _ w => by rw [w])).bind ?_
      rintro l' _ h' rfl
      refine ih _ _ l' (hl'.trans h') (fun a c => o a (by simp [c])) ((first_length ..).trans (by simpa using w₀)) ?_
      simp only [List.mem_append, List.mem_singleton]
      split_ifs with q
      · simp only [Inquiry.first]
        split_ifs with q1 q2
        · refine ⟨by omega, by omega, ?_, .inr ⟨j, .inr rfl, rfl⟩, fun a => ⟨fun c => ?_, fun c => ?_⟩⟩
          · rintro a (c | rfl); exacts [by have := w3 a c; omega, le_rfl]
          · obtain rfl := List.mem_singleton.1 c; exact ⟨.inr rfl, rfl⟩
          · rcases c with ⟨c | rfl, c'⟩; exacts [by have := w3 a c; omega, List.mem_singleton_self _]
        · refine ⟨by omega, by omega, ?_, .inr ⟨j, .inr rfl, rfl⟩, fun a => ?_⟩
          · rintro a (c | rfl); exacts [q2 ▸ w3 a c, le_rfl]
          · simp only [List.mem_append, List.mem_singleton, w5, q2]
            exact ⟨fun c => c.elim (fun c => ⟨.inl c.1, c.2⟩) fun c => ⟨.inr c, c ▸ q2⟩, fun c => c.1.elim (fun d => .inl ⟨d, c.2⟩) .inr⟩
        · omega
      · refine ⟨w1, w2, ?_, w4.imp_right fun ⟨a, c, d⟩ => ⟨a, .inl c, d⟩, fun a => (w5 a).trans ⟨fun c => ⟨.inl c.1, c.2⟩, ?_⟩⟩
        · rintro a (c | rfl); exacts [w3 a c, by show n ≤ _; omega]
        · rintro ⟨c | rfl, d⟩; exacts [⟨c, d⟩, by have : _ = n := d; omega]
  rw [R.records.sent.length_eq]
  refine Lead.map ((fold t.partyList [] _ l₂ (hl.trans (h₁.trans h₂)) (fun _ => mo.1) le_rfl ⟨by omega, le_rfl, nofun, .inl rfl, by simp⟩).mono ?_)
  rintro _ ⟨n, y⟩ - ⟨w₀, w2, w3, w4, w5⟩
  refine ⟨fun j => ?_, w₀⟩
  simp only [List.nil_append, mo] at *
  rw [w5]
  refine and_congr_right fun hj => ⟨fun z => ⟨by omega, fun a c => by have := w3 a c; omega⟩, fun z => ?_⟩
  have := w3 j hj
  rcases w4 with w4 | ⟨a, c, w4⟩
  · omega
  · have := z.2 a c; omega
end Refine.MoulinMajorityFull.Coordinator.Again
